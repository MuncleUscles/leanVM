# A sequential interactive bound for the padded Keccak reduction

The theorem `AnnexC.WorkerSequencedGame.bound` bounds acceptance of a wrong padded Keccak-256 digest by `(25P + 1026) / 2^128`, where `P = logSteps - 4`. Its game consumes fresh challenges in order. It samples the initial claim, runs twelve paired layers covering both twelve-round halves, opens the midpoint word over six slot challenges, then checks all 64 reported input slices after four channel and six slot challenges. Each prover message may depend on the previously sampled challenges available at that point.

The two states, round transitions, lane bits, padding and replay semantics come from the pinned leanVM distribution and the credited padding work. The proposed odd-field verifier uses KoalaBear to the fifth power. It uses signed interpolation, an injective word representation and graph-checked parity carries. The shipped leanVM verifier uses a binary field. This theorem establishes a conditional interactive bound for the adaptation. It does not certify the deployed system or correct a published constant. [Pinned verifier operations](https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/formal/Statement/Verifier/Keccak.lean#L191-L214) · [Pinned segment states](https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/formal/lean_vm/LeanVM/Protocol/Keccak/Candidate.lean#L49-L73)

## Reading the result

- `InputTables.boolean_total` identifies the scalar carried out of the twelfth layer with one ten-variable sum of 64 slice products. `folded_left` and `folded_right` identify the verifier's weight equation and the returned column point in low, pack, slot order.
- `AuthenticatedInput.bound` proves that a false input claim survives its opening with probability at most `20 / 2^128`. All 64 slices share ten challenges.
- `SequencedGame.bound` runs the two terminal checks in order. A falsely reported midpoint has to survive six fresh quadratic tests. A correctly reported midpoint allows the 12-layer error `(24P + 996) / 2^128` plus the final input-opening error. The initial address test adds `(P + 10) / 2^128`.
- The column and advertised table are fixed before sampling. The theorem assumes the layer's χ and θ auxiliary openings satisfy their stated graph constraints, and enforces exact equality to the committed midpoint and slice values at the terminal checks. Turning that equality into a cryptographic guarantee requires the commitment scheme. Fiat–Shamir security, concrete carry enforcement in a deployed verifier, and leanVM maintainer sign-off remain open.
- Prior work includes the terminal parser, the binary verifier's slot layout, padded replay, a fixed-tape bound, and an adaptive GKR composition for a different layer organization. PR 237 proves the ten-round bound in characteristic two and connects its companion to the pinned native inputs. The odd-field opening here uses a different linear coefficient in each packet. The addition here is their integration into one adaptive, odd-field, padded two-segment game with the real input cells and returned column point. [Terminal parser](https://github.com/MuncleUscles/keccak-proving/pull/236) · [Prior native opening bound](https://github.com/MuncleUscles/keccak-proving/pull/237) · [Slot layout](https://github.com/MuncleUscles/keccak-proving/pull/241) · [Pad/replay theorem](https://github.com/MuncleUscles/keccak-proving/pull/242) · [Fixed-tape bound](https://github.com/MuncleUscles/keccak-proving/pull/360) · [Prior adaptive GKR result](https://github.com/MuncleUscles/keccak-proving/pull/364)

The complete theorem uses the exact staged worker bundle for its final input-opening bound. The companion proves equality of the carried scalar, returned slice checks and adaptive transcript probabilities under specialization to the pinned column and the concrete KoalaBear quintic challenge map. `research/artifacts/annex-c-authenticated-input-slices.json` contains the worker source and its content-addressed dependency. The full native and worker-format receipts are distinct.

## Verification receipts

The cold build checked 340 modules with Lean 4.36.0 at trust level zero. The full declaration used only `propext`, `Classical.choice` and `Quot.sound`. All six pinned executables accepted its 126,655,636-byte serialized export. The export SHA-256 is `5b2dbd2523fd6513228d38536858bd5e82b8782a6db896ba44e42a696e20a5c6`.

The separate `pnp check ... --lean` receipt is in `pnp-check.json`. Its selected theorem is the input-opening bound in the artifact with hash `bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb`. The canonical statement is 32,679 bytes. It uses the credited single-round collision result from PR 88. `WorkerInputBridge.lean` invokes that exact artifact, and `WorkerTerminalOpening.lean` uses its native specialization at the end of the layer game.

## Reproduction

The manifest records the pinned Lean and Mathlib revisions, the origin and digest of each Lean file, and the target declarations. The packager checked each included leanVM source file against git revision `d3228718029c792de015f75f469624ba2ac8f080`. On an amd64 Linux host with the pinned worker image, run the following command from the extracted directory.

```sh
docker run --rm --platform linux/amd64 --network=none --entrypoint python3 \
  -v "$PWD:/input:ro" \
  ghcr.io/muncleuscles/open-math-full-lean-v7@sha256:feaf5a3f5b15b1828c6f096632a4b1bc97c04e12048f99a5459d85b3af2b6a10 \
  /input/verify.py --jobs 4
```

The verifier creates an empty build directory, checks source hashes, compiles each reachable module with Lean trust level zero, and prints the axioms used by every target theorem. The same script accepts paths to a matching Lean executable, Mathlib checkout and dependencies.

To repeat the independent kernel checks from a fresh build, pass `--kernel-report /tmp/kernels.json` to `verify.py`. Use a writeable destination in the container if you want to retain the new receipt. The archived original receipts are `kernels.json` and `rebuild.log`.
