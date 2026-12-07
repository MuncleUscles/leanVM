# Annex C verifier conformance

The parent of this research commit is leanEthereum/leanVM `d3228718029c792de015f75f469624ba2ac8f080`. `PortableVerifier.lean` contains the same source as the Keccak-track bundle after its two Mathlib imports. `PortableConformance.lean` imports the deployed protocol's formal verifier at that revision.

`AnnexC.PortableConformance.verifier_eq` identifies the whole program for every height, point and list of output values using the native extension field, scalar injection, instructions and column type. `native_terminal_replay` identifies the terminal 64-read check with the executable tape decoder. Its multiplier and folded row come from the preceding sumchecks. `AnnexCTranscript.opening_trace` describes the two returned opening points and the final read suffix in the transcribed program. The selected research theorem is `AnnexCTranscript.decode_opening_iff`.

Run from `formal/lean_vm` with the repository's pinned Lean 4.36 toolchain.

```sh
lake build +LeanVM.Protocol.Compile.Prog
lake env lean --trust=0 --root=keccak_research -o keccak_research/PortableVerifier.olean keccak_research/PortableVerifier.lean
lake env sh -c 'export LEAN_PATH="$PWD/keccak_research:$LEAN_PATH"; exec lean --trust=0 --root=keccak_research keccak_research/PortableConformance.lean'
```

This contribution establishes operational conformance. The end-to-end probability bound, the intended KoalaBear representation and maintainer sign-off remain open.
