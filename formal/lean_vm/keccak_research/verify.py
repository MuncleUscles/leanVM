"""Rebuild the proof from unmodified leanVM source and check its serialized declarations."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

PIN = "d3228718029c792de015f75f469624ba2ac8f080"
KECCAK_SHA256 = "500ba8d0139188a1286fd370b2964a784ef13e9e73015b86c2492a59d4e02390"
IMAGE = "sha256:ed38c58fa384f045ab5d7cbbb9e49a6996aa75bef766374aa55f1235793bfe45"
QUINTIC_SHA256 = "c11c904ced67686f67cb1b73c8356b712e3ec9701eb387009eaeaeaa6b57465c"
TARGETS = ["AnnexC.Trace.replay_sound_with", "AnnexC.Trace.replay_sound", "AnnexC.Trace.wrong_digest_has_bad_row",
           "AnnexC.Trace.replay_complete", "AnnexC.Trace.wrong_digest_has_bad_segment",
           "AnnexC.Trace.batch_error_count"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land "
    "Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce "
    "Nat String String.mk Char optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind"
).split()


def matching_table(rust, lean, rust_name, lean_name, length):
    r = re.search(rf"pub const {rust_name}: [^=]+?=\s*\[([^\]]+)\]", rust)
    l = re.search(rf"def {lean_name} : List [^:]+ :=\s*\[([^\]]+)\]", lean)
    if not r or not l:
        raise ValueError(f"Missing pinned table {rust_name} or {lean_name}")
    rust_words, lean_words = ([int(w.strip(), 0) for w in m[1].split(",") if w.strip()] for m in (r, l))
    if len(rust_words) != length or rust_words != lean_words:
        raise ValueError(f"Rust and Lean differ on {rust_name}")
    return rust_words


def check_packing(upstream):
    rust = upstream("crates/verifier/src/keccak.rs").decode()
    lean = upstream("formal/Statement/Verifier/Keccak.lean").decode()
    tables = []
    for rust_name, lean_name, width in [("RMFE_EMBED", "rmfeEmbed", 24),
                                         ("RMFE_PROJECT", "rmfeProject", 47)]:
        table = matching_table(rust, lean, rust_name, lean_name, 16)
        if max(table).bit_length() != width:
            raise ValueError(f"Packing table mismatch in {rust_name}")
        tables.append(table)
    embed, project = tables
    for i, a in enumerate(embed):
        for j, b in enumerate(embed):
            product = 0
            for bit in range(b.bit_length()):
                if b & (1 << bit):
                    product ^= a << bit
            result = sum(((product & mask).bit_count() % 2) << k for k, mask in enumerate(project))
            if result != ((1 << i) if i == j else 0):
                raise ValueError(f"RMFE basis identity fails at {i}, {j}")
    print("Rust and Lean RMFE masks agree; all 256 binary basis products project correctly.", flush=True)
    return embed, project


def check_parameters(upstream):
    hash_rust = "crates/verifier/src/hash.rs"
    hash_lean = "formal/Statement/Keccak.lean"
    pi = "i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)"
    patterns = {
        hash_rust: ["const RATE: usize = 136;", "pub const STATE_LANES: usize = 25;",
                    "pub const ROUNDS: usize = 24;", f"pi[i] = {pi};",
                    "block[tail.len()] ^= 0x01;", "block[RATE - 1] ^= 0x80;"],
        hash_lean: ["def rate : ℕ := 136", "def padFirst : UInt8 := 0x01",
                    "def padLast : UInt8 := 0x80", f"def keccakPi (i : ℕ) : ℕ := {pi}"],
        "crates/verifier/src/keccak.rs": ["const PACK_BITS: usize = 4;", "PACK: usize = 1 << PACK_BITS;",
            "EMBED_BITS: usize = 24;", "PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;",
            "BITS: usize = 64 * STATE_LANES;", "LOCAL_BITS: usize = 11;", "LANE_BITS: usize = 5;"],
        "crates/verifier/src/layout.rs": ["KECCAK_DEPTH: usize = 12;", "depth: KECCAK_DEPTH,",
                                          "KECCAK_MIN_STEPS_LOG: usize = 9;"],
        "formal/Statement/Verifier/Keccak.lean": ["def embedBits : ℕ := 24", "def productBits : ℕ := 2 * embedBits - 1"],
        "formal/Statement/Verifier/Layout.lean": ["def keccakDepth : ℕ := 12",
            "def keccakSegments : ℕ := 24 / keccakDepth", "def keccakMinStepsLog : ℕ := 9",
            "def keccakBits : ℕ := 1600", "def keccakLocalBits : ℕ := 11", "def keccakLaneBits : ℕ := 5"],
    }
    files = {path: upstream(path) for path in patterns}
    for path, required in patterns.items():
        if any(pattern not in files[path].decode() for pattern in required):
            raise ValueError(f"Pinned schedule or padding changed in {path}")
    for rust_name, lean_name, size in [("KECCAK_RC", "keccakRC", 24), ("KECCAK_RHO", "keccakRho", 25)]:
        matching_table(files[hash_rust].decode(), files[hash_lean].decode(), rust_name, lean_name, size)
    return {path: hashlib.sha256(source).hexdigest() for path, source in files.items()}


def docker(directory, args, *, build_dir=None, limits=(), image=IMAGE, **kwargs):
    build_mount = ["-v", f"{build_dir}:/tmp/build"] if build_dir is not None else []
    subprocess.run(
        ["docker", "run", "--platform=linux/amd64", "--rm", "--network=none", "--read-only", "--cap-drop=ALL",
         "--security-opt=no-new-privileges", "--tmpfs", "/tmp:rw,exec,size=2g",
         "-v", f"{directory}:/input:ro", *build_mount, *limits, image, *args], check=True, **kwargs
    )


def check_export(export, *, large_guest=False, serial_con_ron=False, image=IMAGE):
    cfg = {"use_stdin": False, "export_file_path": "/input/proof.ndjson",
           "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
           "num_threads": 2, "nat_extension": True, "string_extension": True}
    if large_guest:
        cfg.update(num_threads=1, stack_size_bytes=268435456)
    (export / "nanoda.json").write_text(json.dumps(cfg))
    proof = "/input/proof.ndjson"
    passed = []
    commands = [["leanchecker", "--silent", "--from-export", proof],
                ["leanchecker-paranoid", "--silent", "--from-export", proof],
                ["lean4lean", "--import", proof]]
    nanoda = ["nanoda_bin", "/input/nanoda.json"]
    con = [["con-leche", "--jobs=2", proof],
           ["con-ron", "--jobs=1" if large_guest or serial_con_ron else "--jobs=2", proof]]
    commands.extend([*con, nanoda] if large_guest else [nanoda, *con])
    for cmd in commands:
        limits = []
        if (large_guest and cmd[0] in {"con-leche", "con-ron"}) or (serial_con_ron and cmd[0] == "con-ron"):
            limits = ["--ulimit", "stack=134217728:134217728", "--env", "RUST_MIN_STACK=134217728"]
        if large_guest and cmd[0] == "nanoda_bin":
            limits = ["--ulimit", "stack=1073741824:1073741824", "--env", "RUST_MIN_STACK=268435456"]
        docker(export, ["/opt/lean/bin/" + cmd[0], *cmd[1:]], limits=limits, image=image)
        passed.append(cmd[0])
        print(f"{cmd[0]} passed", flush=True)
    return passed


def check_challenge(upstream):
    pairs = {
        "crates/verifier/src/transcript.rs": [
            "self.ground.take().unwrap_or_else(|| { self.duplex(); E::new(self.state[0], self.state[1]) })",
            "self.ground = Some(E::new(self.state[0], self.state[1])); self.state[2]"],
        "crates/verifier/src/field.rs": [
            "pub const fn new(c0: u64, c1: u64) -> Self { Self { c0, c1 } }"],
        "crates/verifier/src/wire.rs": [
            "out.extend(element.c0.to_le_bytes()); out.extend(element.c1.to_le_bytes());",
            "map(|[c0, c1]| E::new(c0.0, c1.0))"],
        "formal/Statement/Verifier/Transcript.lean": [
            "E.ofLimbs (K.ofLane (Keccak.lane state 0)) (K.ofLane (Keccak.lane state 1))",
            "| some c => pure (c, { sponge with ground := none })",
            "pure (challengeOf sponge.state, sponge)",
            "pure (Keccak.lane sponge.state 2, { sponge with ground := some (challengeOf sponge.state) })"],
    }
    for path, patterns in pairs.items():
        src = " ".join(upstream(path).decode().split())
        if any(pattern not in src for pattern in patterns):
            raise ValueError(f"Unexpected challenge extraction or lane order in {path}")


def quintic_source():
    artifact = (Path(__file__).parent / "prior-art/w3b-koalabear-quintic-irred.json").read_bytes()
    if hashlib.sha256(artifact).hexdigest() != QUINTIC_SHA256:
        raise ValueError("Credited KoalaBear certificate digest mismatch")
    record = json.loads(artifact)
    imports = "".join(f"public import {mod}\n" for mod in record["imports"])
    return "module\n" + imports + "\n@[expose] public section\n" + record["source"]


def compare_hashes(upstream):
    """Run the pinned Rust and Lean sponge for every tail length after 0, 1 or 2 full blocks."""
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        (root / "Statement").mkdir()
        (root / "Statement/Keccak.lean").write_bytes(upstream("formal/Statement/Keccak.lean"))
        for name in ("field", "hash"):
            (root / f"{name}.rs").write_bytes(upstream(f"crates/verifier/src/{name}.rs"))
        (root / "main.rs").write_text("""
mod field;
mod hash;
fn digest(data: &[u8]) {
    let [a,b,c,d] = hash::keccak_hash(data).words();
    println!("{a} {b} {c} {d}");
}
fn main() {
    digest(b"abc");
    for n in 0..408 {
        let data: Vec<u8> = (0..n).map(|i| (17*i + 31*n + i/7) as u8).collect();
        digest(&data);
    }
}
""")
        (root / "Main.lean").write_text("""
import Statement.Keccak
def digest (data : List UInt8) : IO Unit := do
  let words := (LeanVM.Protocol.KeccakHash.keccak256 data).toList
  IO.println (String.intercalate " " (words.map (fun x => toString x.toNat)))
def main : IO Unit := do
  digest [97,98,99]
  for n in List.range 408 do
    digest ((List.range n).map (fun i => (17*i + 31*n + i/7).toUInt8))
""")
        subprocess.run(["rustc", "--edition=2024", "-A", "dead_code", "-O", "main.rs", "-o", "hash-check"],
                       cwd=root, check=True)
        rust = subprocess.check_output([root / "hash-check"]).splitlines()
        script = """
set -eu
mkdir -p /tmp/build/Statement
LEAN_PATH=/tmp/build:/opt/full-lean/.lake/build/lib/lean
for lib in /opt/full-lean/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
export LEAN_PATH
lean --trust=0 --root=/input -o /tmp/build/Statement/Keccak.olean /input/Statement/Keccak.lean >&2
exec lean --trust=0 --run /input/Main.lean
"""
        output = root / "lean-output"
        with output.open("wb") as stream:
            docker(root, ["sh", "-ec", script], stdout=stream)
        lean = output.read_bytes().splitlines()
        if len(lean) != 409 or lean != rust:
            raise ValueError("Pinned Rust and Lean produced different Keccak-256 outputs")
        known = ("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
                 "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        for row, expected in zip(lean, known):
            if b"".join(int(w).to_bytes(8, "little") for w in row.split()).hex() != expected:
                raise ValueError("Pinned output disagrees with a known Ethereum Keccak-256 digest")
        digest = hashlib.sha256(output.read_bytes()).hexdigest()
        print(f"Rust and Lean agree on 409 digests; output SHA-256 {digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="leanVM checkout containing the pinned commit")
    parser.add_argument("--compile-only", action="store_true")
    parser.add_argument("--compare-hashes", action="store_true",
                        help="compare pinned executable Rust and Lean Keccak-256 outputs (requires rustc)")
    args = parser.parse_args()
    def upstream(path):
        return subprocess.check_output(["git", "-C", args.upstream, "show", f"{PIN}:{path}"])

    source = upstream("formal/Statement/Keccak.lean")
    if hashlib.sha256(source).hexdigest() != KECCAK_SHA256:
        raise ValueError("Pinned Keccak source digest mismatch")
    check_parameters(upstream)
    embed, project = check_packing(upstream)
    check_challenge(upstream)
    if args.compare_hashes:
        compare_hashes(upstream)
        return
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        inputs = root / "src"
        (inputs / "Statement").mkdir(parents=True)
        (inputs / "Statement/Keccak.lean").write_bytes(source)
        shutil.copy(Path(__file__).with_name("TraceBinding.lean"), inputs)
        shutil.copy(Path(__file__).with_name("PackingBridge.lean"), inputs)
        shutil.copy(Path(__file__).with_name("ProjectionDegree.lean"), inputs)
        shutil.copy(Path(__file__).with_name("ChallengeEncoding.lean"), inputs)
        (inputs / "CertifiedQuintic.lean").write_text(quintic_source())
        mask_source = ("module\n@[expose] public section\nnamespace AnnexC.Rmfe\n"
                       f"def embedMasks : List Nat := {embed}\n"
                       f"def projectMasks : List Nat := {project}\nend AnnexC.Rmfe\n")
        (inputs / "PackingMasks.lean").write_text(mask_source)
        (inputs / "Proofs.lean").write_text(
            "module\npublic import TraceBinding\npublic import ProjectionDegree\npublic import ChallengeEncoding\n")
        export = root / "export"
        export.mkdir()
        build = """
set -eu
mkdir -p /tmp/build/Statement
printf '%s\n' "$(lean --version)" >&2
LEAN_PATH=/tmp/build:/opt/full-lean/.lake/build/lib/lean
for lib in /opt/full-lean/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
export LEAN_PATH
lean --trust=0 --root=/input -o /tmp/build/Statement/Keccak.olean /input/Statement/Keccak.lean >&2
lean --trust=0 --root=/input -DwarningAsError=true -o /tmp/build/TraceBinding.olean /input/TraceBinding.lean >&2
for module in PackingMasks PackingBridge ProjectionDegree CertifiedQuintic ChallengeEncoding Proofs; do
  lean --trust=0 --root=/input -DwarningAsError=true -o "/tmp/build/$module.olean" "/input/$module.lean" >&2
done
if [ "$#" -gt 0 ]; then exec leanexport Proofs -- "$@"; fi
"""
        with (export / "proof.ndjson").open("wb") as stream:
            packing = ["AnnexC.Rmfe.packing_bits", "AnnexC.Rmfe.koalaBear_packing",
                       "AnnexC.Rmfe.native_projection_diagonal", "AnnexC.Rmfe.projection_one_coeff",
                       "AnnexC.Rmfe.koalaBear_projection_coeff",
                       "AnnexC.Rmfe.koalaBear_projection_degree", "AnnexC.Rmfe.koalaBear5_projection_degree"]
            challenges = ["AnnexC.Challenge." + name for name in
                          ["nativeRank_lanes", "encode_rank", "encodable_iff", "native_support_size",
                           "tape_event_count", "encoded_root_count", "linear_test_count", "no_binary_scalar_map"]]
            targets = [] if args.compile_only else TARGETS + packing + challenges + PRIMITIVES + AXIOMS
            docker(inputs, ["sh", "-ec", build, "sh", *targets], stdout=stream)
        if args.compile_only:
            return
        check_export(export)


if __name__ == "__main__":
    main()
