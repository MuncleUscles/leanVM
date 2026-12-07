"""Replay existing Annex C exports with the exact binaries from the pinned build image."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

import verify


MANIFEST_SHA256 = "327f667976ba70a033ce43d6f4230140a3804be898bdeaf925d4e0f525f5d34d"
EXPORTS = {
    "packing": "fc680c3888e0ba860dec0c29c5f5be30bc368eb48070755367ea7677374be37b",
    "adaptive": "dadcb3f10f5349c7bcf4d36277eee434be4bc73f863858cae67cebfdf4dd8fbc",
    "extraction": "dcff37f6d354137f0f87a003224f79cba6a46697fbd0c1960f60d61310aec63d",
    "rows": "a1d0bc6458272c76583f478ce176eb8f87e8162693be4af093bd36f855c0e3e9",
    "height": "c14199ca985ca5ff22707efaf9a7b828c19e94fdc101128f3e7be29c198209f5",
    "guest": "f36d27347ac2566e5eeae6b4b8c9909707a96e02d822b80af6830df4407ee529",
    "exclusive": "9d329d4a517d5baa690d7796bc2c547b83e2ffe8fea4d3330662706a3e4d3bee",
}


def audit_runtime(image):
    """Hash the files actually present in the immutable replay image."""
    ident = subprocess.check_output(["docker", "create", image, "/opt/lean/bin/con-ron"],
                                    text=True).strip()
    files = {}
    manifest = None
    try:
        with subprocess.Popen(["docker", "export", ident], stdout=subprocess.PIPE) as proc:
            with tarfile.open(fileobj=proc.stdout, mode="r|*") as archive:
                for entry in archive:
                    if not entry.isfile():
                        continue
                    name = entry.name.removeprefix("./")
                    stream = archive.extractfile(entry)
                    if name == "pinned-kernel-hashes.json":
                        raw = stream.read()
                        if hashlib.sha256(raw).hexdigest() != MANIFEST_SHA256:
                            raise ValueError("unexpected kernel manifest")
                        manifest = json.loads(raw)
                    else:
                        files["/" + name] = hashlib.file_digest(stream, "sha256").hexdigest()
            if proc.wait():
                raise RuntimeError("could not export replay image")
    finally:
        subprocess.run(["docker", "rm", ident], stdout=subprocess.DEVNULL, check=True)
    if not manifest or manifest["source_image"] != verify.IMAGE:
        raise ValueError("unexpected source image")
    for path, digest in manifest["sha256"].items():
        if files.get(path) != digest:
            raise ValueError(f"replay image differs from the pinned build at {path}")
    return manifest


def replay(label, data, source_image, image):
    work = data / "checks" / label
    work.mkdir(parents=True, exist_ok=True)
    proof = work / "proof.ndjson"
    if not proof.exists():
        source = data / "exports" / f"{label}.ndjson"
        try:
            os.link(source, proof)
        except OSError:
            shutil.copyfile(source, proof)
    with proof.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != EXPORTS[label]:
        raise ValueError(f"unexpected {label} export")
    receipt = work / "receipt.json"
    if receipt.exists():
        old = json.loads(receipt.read_text())
        if old.get("export_sha256") == digest and old.get("runtime_image") == image and len(old["passed_kernels"]) == 6:
            print(f"{label} already passed all six checks", flush=True)
            return
    print(f"Checking {label}, {proof.stat().st_size} bytes, SHA-256 {digest}", flush=True)
    passed = verify.check_export(work, large_guest=label in {"rows", "guest", "extraction"}, serial_con_ron=True)
    record = dict(upstream_commit=verify.PIN, source_image=source_image, runtime_image=image,
                  runtime_manifest_sha256=MANIFEST_SHA256, export_sha256=digest,
                  export_bytes=proof.stat().st_size, permitted_axioms=verify.AXIOMS, passed_kernels=passed)
    temp = work / "receipt.tmp"
    temp.write_text(json.dumps(record, indent=2) + "\n")
    os.replace(temp, receipt)
    print(f"{label} passed all six checks", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--image", required=True, help="Local image containing the pinned runtime files")
    parser.add_argument("exports", choices=EXPORTS, nargs="+")
    args = parser.parse_args()
    image = subprocess.check_output(["docker", "image", "inspect", "--format", "{{.Id}}", args.image],
                                    text=True).strip()
    source_image = verify.IMAGE
    audit_runtime(image)
    print(f"Verified the runtime files from {source_image} in {image}", flush=True)
    verify.IMAGE = image
    failed = []
    for label in args.exports:
        try:
            replay(label, args.data, source_image, image)
        except subprocess.CalledProcessError as exc:
            failed.append(label)
            print(f"{label} failed during kernel replay: {exc}", flush=True)
    if failed:
        raise SystemExit("Failed exports: " + ", ".join(failed))
