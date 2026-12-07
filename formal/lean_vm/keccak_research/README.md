# Annex C verifier conformance and interactive soundness

The protocol revision is leanEthereum/leanVM `d3228718029c792de015f75f469624ba2ac8f080`. The first companion commit adds the verifier transcription and proves that it denotes the native verifier for every height, point and list of output values. PR #236 selected the exact terminal decoding theorem. Its signed proof passed the production checks and Studio awarded zero credit. The subsequent quantitative theorem uses the credited single-round bound from #88. [First companion commit](https://github.com/MuncleUscles/leanVM/commit/c6d1400768796fb38308e792f392e0dd100041a2) · [Research PR #236](https://github.com/MuncleUscles/keccak-proving/pull/236)

## Statements

| Theorem | Event or equality |
| --- | --- |
| `PortableConformance.verifier_eq` | Instantiating the transcription with leanVM's native instructions and field gives the pinned verifier program for every input. |
| `OpeningTables.opening_soundness` | From a false Boolean-cube sum of two fixed 64-lane tables, the probability of passing all ten adaptive compressed rounds with truthful right-table slices is at most `20/|F|`. The proof constructs all honest quadratic round polynomials. |
| `NativeOpeningTables.target_eq`, `guard_weight`, `returned_slice`, `native_bound` | The fixed tables come from the pinned claim and column. Their remaining sum agrees with the actual protocol at every prefix. Their entries give the native guard coefficients and accepted true bit slices. At the pinned field the bound specializes to `20/2^128`. |
| `NativeOpeningTrace.native_success_bound` | From a false, well-shaped claim, the native program returns the expected opening point and truthful slices of a fixed column with probability at most `20/2^128`. Each of the two transmitted coefficients in each of ten rounds may depend on earlier draws. All 64 terminal answers may depend on the complete challenge vector. |
| `TablePoint.execution_equations` | For a fixed column, the probability of a return at height `h = P+4` with truthful openings and a false Annex C equation is at most `(25h + 938)/2^128`. The table sumcheck supplies the point and the prover supplies the 25 lane evaluations. |
| `OpeningReduction.padded_digest` | Fix a path through the input and output rows that produces a wrong Ethereum Keccak-256 digest. The same bound applies when the actual output evaluations agree with the reported table and the openings are true. This covers the 136-byte rate, terminal padding block, all 24 rounds and paired-layer packing. |
| `OpeningReduction.forget_eq` | Erasing the recorded height and opening results gives the pinned seven-phase `verifyExecution` program. |

`NativeOpeningTables.native_return_bound` derives the bound for leanVM's actual `inputTail` return event directly from the scored fixed-table theorem in PR #237. It permits arbitrary compressed messages chosen after prior challenges and slice answers chosen after the tenth draw. All six pinned kernels checked the 117,102,356-byte proof export with SHA-256 `2924ba35c35c1e7aa0f4c3d750c48fc81b7bfa829a64b44640d15b921225bc25`. [Scored PR #237](https://github.com/MuncleUscles/keccak-proving/pull/237) · [Native return theorem](NativeOpeningTables.lean#L170) · [Six-kernel receipt](opening-table-return-check.json)

The theorems are in the `AnnexC` namespace. The native opening proof uses the upstream honest polynomials on the four instance coordinates and six slot coordinates, and leanVM's `VerifierProgram.after` for the transcript. It instantiates the adaptive induction in `OpeningSumcheck.lean` using the single-round root count from PR #88 and the terminal decoder from PR #236. [Pinned input opening and final relation](https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/formal/lean_vm/LeanVM/Protocol/Keccak/Gkr.lean#L713-L752) · [Single-round theorem](https://github.com/MuncleUscles/keccak-proving/pull/88)

The full-program result uses the native 128-bit binary challenge distribution, a column fixed before sampling and truthful returned openings. The KoalaBear quintic construction represents binary arithmetic with constrained signed bits. Proof that a deployed commitment enforces the opening hypotheses and confirmation from leanVM that it recognizes the representation remain open. At height 17 the bound is `1363/2^128`, about 117.6 bits for the stated event. PR #96 previously derived the normalized numerator and PR #159 analyzed a 24-round schedule. This companion binds the probability to the actual verifier transcript and padded input path. [Annex C soundness section](https://github.com/leanEthereum/leanVM/blob/d3228718029c792de015f75f469624ba2ac8f080/doc/leanvm/body/c-keccak-gkr.tex#L142-L156) · [Prior accounting](https://github.com/MuncleUscles/keccak-proving/pull/96) · [Prior schedule proof](https://github.com/MuncleUscles/keccak-proving/pull/159)

## How the submitted theorem enters the full proof

The clean build checks the hash of PR #237’s bundle and compiles its exact source under that hash. `SubmittedTransfer.result` transports its selected theorem to the native table definitions. `OpeningStrategy.input_budget` then proves the input-opening guarantee for leanVM’s own prover strategy from any prior transcript. The second coefficient sees the first read, and each of the 64 final scalar reads sees the preceding reads. [Signed bundle](https://github.com/MuncleUscles/keccak-proving/blob/da3fe557ee35f8b707e3e320e165fa83d80626c4/research/artifacts/annex-c-folded-input-opening.json) · [Native strategy proof](OpeningStrategy.lean)

`ChainedExecution.equations` and `ChainedExecution.padded_digest` use this opening guarantee in the complete run. The exported declarations include the theorem from the signed bundle, the credited single-round theorem from #88, the original 24-round permutation and the pinned verifier. The false-equation event requires two truthful openings of one column fixed before sampling. The padded-digest event also requires the reported output values to agree with the fixed output table at the sampled point. [Full theorems](ChainedExecution.lean) · [Kernel receipt](opening-signed-execution-check.json)

## Reproduction

Run from the root of this checkout. The driver requires Python 3.11 or later, Git, Docker and the pinned six-kernel verifier image identified in `verify.py`. It reads the exact protocol revision from Git, fetches the dependency revisions from its lockfile, checks the Rust and Lean constants, and runs proof compilation and kernel checks offline. Use `--package-checkouts DIRECTORY` to reuse local pinned checkouts.

```sh
python3 formal/lean_vm/keccak_research/verify_native.py . --opening tables --receipt /tmp/annex-c-tables.json
python3 formal/lean_vm/keccak_research/verify_native.py . --opening trace --receipt /tmp/annex-c-opening.json
python3 formal/lean_vm/keccak_research/verify_native.py . --public-statement --receipt /tmp/annex-c-table.json
python3 formal/lean_vm/keccak_research/verify_native.py . --opening execution --receipt /tmp/annex-c-execution.json
python3 formal/lean_vm/keccak_research/verify_native.py . --opening chained --receipt /tmp/annex-c-signed-execution.json
```

The driver audits the selected Lean declarations in the proof export. Each success receipt records the export hash, source hashes and six independent kernel results. The track evaluates scored bundles separately. The [maintainer review questions](REVIEW.md) identify the field, commitment and public-statement choices requiring upstream confirmation.

## Any wrong padded replay on one candidate stack

The pinned verifier derives each of the 25 output lanes from the second twelve rounds on the committed middle state. For a fixed native candidate stack at height `h = P+4`, `DerivedDigest.any_wrong_digest` bounds the joint probability that execution returns at that height with truthful Keccak openings and **there exists** a byte string and a complete row path whose padded replay returns a wrong digest. The bound is `(25h+938)/2^128`. All messages and paths use the same fixed stack. The table prover may choose its reported output values from the transcript. The theorem uses the native public input digest and bytecode for the given program. Binding the application’s choice of hash calls to those paths and authenticating the candidate stack remain separate obligations.

Run `python3 verify_native.py /path/to/leanVM --opening derived` from this directory. The clean build imports the exact #237 opening theorem, the pinned candidate-column definitions and the actual execution verifier. All six kernels accepted the 281,018,166-byte export. [Theorem](DerivedDigest.lean) · [Receipt](derived-padded-digest-check.json)

## Detecting an incorrect consumed middle lane

The quantitative proof fixes one lane before the instance challenges. If a completed 136-byte domain-1 padded trace gives a wrong digest, some row the trace consumed disagrees with the computed middle state in this lane. On the full native field, at least `(2^128−1)^h` of the `(2^128)^h` ordered challenge tuples make the native multilinear difference nonzero. Each such value fails leanVM’s `midAgree` test. `DerivedRoundCompat.permutation` proves PR #31’s word permutation agrees with leanVM for every input; `NativeMiddle.all_challenges` applies the portable quantitative theorem at its exact bundle hash. The claim concerns a fixed candidate and the middle-state comparison. Run `python3 verify_native.py /path/to/leanVM --opening middle`. [Native count](NativeMiddle.lean) · [Round correspondence](DerivedRoundCompat.lean) · [Six-kernel receipt](native-middle-distance-check.json) · [Credited sponge proof](https://github.com/MuncleUscles/keccak-proving/pull/31)
