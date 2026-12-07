"""Replay the pinned recursive guest's weight block symbolically over GF(2)[X].

Pass the leanVM source tree and the DBG_PLACEHOLDERS dump from its guest-export.
Only the weight block is evaluated. Integer powers of two label distinct record
offsets; the separate Lean proof concerns the meaning of the actual memory loads.
"""
import argparse
import ast
import hashlib
from functools import reduce
from operator import xor
from pathlib import Path
import re
import textwrap


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{path.name} differs from the checked d3228718 input")
    return data.decode()


class Polynomial(int):
    """Bit i is the coefficient of X^i."""
    def __add__(self, other):
        return Polynomial(int(self) ^ int(other))

    __radd__ = __add__

    def __mul__(self, other):
        a, b = int(self), int(other)
        product = 0
        while b:
            if b & 1:
                product ^= a
            b >>= 1
            a <<= 1
        return Polynomial(product)

    __rmul__ = __mul__


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def check(tree, placeholders):
    guest = pinned(tree / "guests/lean_ethereum.py",
                   "e725911c37576175acd8b3c53a617ea5dabb25966e891c6381fd9d90e6c623e2")
    verifier = pinned(tree / "crates/verifier/src/keccak.rs",
                      "cb6b28d9889987495bd01592f2a3fb243ea9c120b023c21304a6d2403c538da4")
    dump = pinned(placeholders, "cdce62764a2bacc9ad2ab9969ec74a8755b9a119248343663383e4e4f1a345f6")
    data = {key: ast.literal_eval(value) for key, value in
            re.findall(r"^(KECCAK_(?:FAC_\w+|EMB_\w+|PACK))_PLACEHOLDER = (.+)$", dump, re.M)}
    for key in ("KC_KAPPA", "KC_MU"):
        data[key] = int(re.search(rf"^{key} = (\d+)$", guest, re.M)[1])

    # The source hash fixes this entire block before it is executed. Replace only
    # field and stack operations. The two specializations share these lines.
    block = textwrap.dedent("\n".join(guest.splitlines()[3057:3075]))
    out = {}
    data.update(s=Polynomial(2), out=out, GEN=2, StackBuf=lambda n: [None] * n,
                unroll=range, len=len, __builtins__={})
    exec(compile(block, "lean_ethereum.py:3058-3075", "exec"), data)

    table = re.search(r"pub const RMFE_EMBED: \[u32; PACK\] = \[([^\]]+)\]", verifier)[1]
    expected = [int(x.strip(), 0) for x in table.split(",") if x.strip()]
    offsets = {2 ** (6 + i): mask for i, mask in enumerate(expected)}
    kappa = out[2**1]
    if len(expected) != 16 or out != {**offsets, 2**1: kappa}:
        raise ValueError("the recursive guest's output record differs from the verifier masks")
    if not kappa or kappa != reduce(xor, expected, 0) or kappa != 0xb1b9b1:
        raise ValueError("the stored packing weight differs from the sum of the verifier masks")
    frobenius = Polynomial(2)
    for _ in range(128):
        frobenius = Polynomial(remainder(frobenius * frobenius, kappa))
    a, b = kappa, int(frobenius) ^ 2
    while b:
        a, b = b, remainder(a, b)
    if a != 1:
        raise ValueError("the guest's sum fails the pinned nonzero certificate")
    print(f"16 verifier masks reproduced; output weight {kappa:#x}; gcd with X^(2^128)-X = {a}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("placeholders", type=Path)
    args = parser.parse_args()
    check(args.tree, args.placeholders)
