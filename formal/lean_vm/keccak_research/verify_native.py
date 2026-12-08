"""Rebuild the native Annex C GKR certificate from the bounty pin and verify its export."""

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PACKAGES = {
    "CompPoly": "Verified-zkEVM/CompPoly",
    "Arklib": "Verified-zkEVM/ArkLib",
    "VCVio": "Verified-zkEVM/VCVio",
    "PolyFun": "Verified-zkEVM/PolyFun",
    "cslib": "leanprover/cslib",
}
TARGETS = ["AnnexC.Native." + name for name in
           ("wrong_digest_native_gkr", "wrong_digest_first_claim", "zero_test",
            "sampler_lanes", "native_field_map_impossible")]
TARGETS.extend("AnnexC.PackedEvaluation." + name for name in
               ("canonical_iff", "mul_correct", "horner_correct", "constrained_packed_escape"))
TARGETS.extend("AnnexC.NativeSumcheck." + name for name in
               ("all_challenges_iff", "honest_linear_round", "native_return",
                "native_pack_soundness", "packed_through_sumcheck"))
TARGETS += [
    "AnnexC.Interactive.deterministic_evaluate",
    "AnnexC.LayerBound.layer_budget",
    "AnnexC.LayerBound.all_layers_soundness",
    "AnnexC.VerifierBound.verifier_budget",
    "AnnexC.VerifierBound.wrong_digest_bound",
    "AnnexC.SignedRounds.readRound_eq", "AnnexC.SignedRounds.rounds_eq",
    "AnnexC.SignedRounds.verifier_eq", "AnnexC.SignedRounds.shared_table_bound",
    "AnnexC.SignedVerifier.layer_eq", "AnnexC.SignedVerifier.open_eq",
    "AnnexC.SignedVerifier.verifier_eq", "AnnexC.SignedVerifier.checkedVerifier_eq",
    "AnnexC.SignedVerifier.raw_exact", "AnnexC.SignedVerifier.constrained_table_bound",
    "AnnexC.Substitution.phase_eq", "AnnexC.Substitution.execution_eq",
    "AnnexC.Substitution.fullVerifier_eq", "AnnexC.Substitution.deferred_eq",
    "AnnexC.Substitution.experiment_eq", "AnnexC.Substitution.knowledge_iff",
    "AnnexC.HonestTable.padded_witness",
    "AnnexC.ProverColumns.build_rows", "AnnexC.ProverColumns.witness_replay",
    "AnnexC.VerifierFiles.decoded_eq", "AnnexC.VerifierFiles.wire_eq",
    "AnnexC.VerifierFiles.structured_eq",
]
NATIVE_DECLARATIONS = {
    "LeanVM.Protocol.KeccakHash.padBlock", "LeanVM.Semantics.keccakF1600",
    "LeanVM.Protocol.Verifier.verifyKeccak", "LeanVM.Protocol.Verifier.rmfeProject",
    "LeanVM.Protocol.Compile.grindingBits_discount", "LeanVM.Protocol.KeccakGkr.projE_bilin",
    "LeanVM.Protocol.KeccakGkr.layerSpec", "LeanVM.Protocol.KeccakGkr.inputSpec",
    "LeanVM.Protocol.KeccakGkr.midSpec", "LeanVM.Protocol.KeccakGkr.gkrSpec",
    "LeanVM.Protocol.KeccakGkr.Gpoly", "LeanVM.Protocol.KeccakGkr.s_escape",
    "LeanVM.Protocol.Verifier.polyEval",
    "LeanVM.Protocol.Verifier.sumcheck", "LeanVM.Protocol.Verifier.sumcheckRoundPoly",
    "LeanVM.Protocol.KeccakGkr.FP_eqFamily", "LeanVM.Protocol.Compile.VerifierProgram.after",
    "LeanVM.Protocol.Compile.Strategy.runFrom", "LeanVM.Protocol.Verifier.verifyKeccakLayer",
    "LeanVM.Protocol.Verifier.keccakLayers", "LeanVM.Protocol.Verifier.keccakOpen",
    "LeanVM.Protocol.KeccakGkr.FX_plainFamily", "LeanVM.Protocol.KeccakGkr.final_in",
    "LeanVM.Protocol.KeccakGkr.final_out", "LeanVM.Protocol.KeccakGkr.zeroOn_of_first",
    "LeanVM.Protocol.Verifier.keccakLinearTranspose", "LeanVM.Protocol.Verifier.keccakSlotWeights",
    "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.tablePhase",
    "LeanVM.Protocol.Verifier.ringSwitch", "LeanVM.Protocol.Verifier.verifyStackedOpening",
    "LeanVM.Protocol.Compile.runProof", "LeanVM.Protocol.Verifier.verifyWith",
    "LeanVM.Protocol.Verifier.verifyDeferredWith", "LeanVM.knowledgeSoundnessExperiment",
    "LeanVM.Protocol.KeccakGkr.follows_keccak",
    "LeanVM.Prover.witness?", "LeanVM.Prover.buildWitness", "LeanVM.Prover.colsOf",
    "LeanVM.Prover.qkeccakColumn", "LeanVM.Prover.midStates", "LeanVM.Prover.outStates",
    "LeanvmVerify.verifyWire", "LeanvmVerify.verifyStructured", "LeanvmVerify.readPhasesFile",
    "LeanVM.Protocol.Verifier.verify", "LeanVM.Protocol.Compile.Proof.fromBytes",
}


GUEST_TARGETS = ["AnnexC.GuestSecurity.signed_knowledge", "AnnexC.GuestSecurity.signature_claims_bound",
                 "AnnexC.GuestSecurity.estimate_floor"]
GUEST_DECLARATIONS = {
    "LeanVM.knowledgeSoundness_holds", "LeanVM.transcriptExtractor",
    "LeanVM.knowledgeSoundnessBound", "LeanVM.Node.SignatureClaimsHeld", "LeanVM.Node.AggregateSound",
    "LeanVM.Guest.guestProgram", "AnnexC.Substitution.experiment_eq",
}
EXTRACTOR_TARGETS = ["AnnexC.GuestSecurity.signed_knowledge", "AnnexC.GuestSecurity.estimate_floor"]
EXTRACTOR_DECLARATIONS = {"LeanVM.knowledgeSoundness_holds", "LeanVM.transcriptExtractor",
                          "LeanVM.knowledgeSoundnessBound", "AnnexC.Substitution.experiment_eq"}
DA_VISIT_DECLARATIONS = {"AnnexC.MainDaHash.fetched", "AnnexC.MainDaHash.hash_at_call",
                         "AnnexC.MainDaHash.stores_digest", "LeanVM.Guest.guestProgram",
                         "LeanVM.Guest.Data.f1c0", "LeanVM.Guest.Value.Keccak.keccak_one",
                         "LeanVM.Semantics.execute_keccak_eq_some_iff"}
GUEST_SCOPES = {
    "all": (GUEST_TARGETS, GUEST_DECLARATIONS),
    "extractor": (EXTRACTOR_TARGETS, EXTRACTOR_DECLARATIONS),
    "signatures": (["AnnexC.GuestSecurity.signature_claims_bound"],
                   {"LeanVM.Node.SignatureClaimsHeld", "LeanVM.Node.AggregateSound", "LeanVM.Guest.guestProgram",
                    "LeanVM.knowledgeSoundnessBound", "AnnexC.Substitution.experiment_eq"}),
    "estimate": (["AnnexC.GuestSecurity.estimate_floor"], {"LeanVM.knowledgeSoundnessBound"}),
    "da-visits": (["AnnexC.MainDaHash.valid_binds"], DA_VISIT_DECLARATIONS),
    "da-extractor": (["AnnexC.MainDaHash.extracted_da_bound"], DA_VISIT_DECLARATIONS | EXTRACTOR_DECLARATIONS),
}
ROUND_BUNDLE = "430f23ffaed4acd191f1798bb333ac894540425d00151a3a0544828d8f88c835"
ROUND_THEOREM = f"B_{ROUND_BUNDLE}.Contribution.result"
FOLDED_BUNDLE = "282cbefd0f7b3cb128c13454cc12523c75e3ab3a6cad4a7939fc68ab1899604d"
FOLDED_THEOREM = f"B_{FOLDED_BUNDLE}.AnnexC.OpeningTables.opening_soundness"
SLICES_BUNDLE = "ed852f45707ffa2000897ddb22cd2f6c287f2c9387af071afb2526075715bd2b"
PRODUCER_SOURCES = {
    "crates/stable_prover/keccak_gkr/src/open.rs": "f213df03aff872bc0cce5ff54ab41ec286537940a75e61effdcffbda54b0bee5",
    "crates/stable_prover/keccak_gkr/src/witness.rs": "3a79da95f14e21c67401d92f55fc97e4e62f46b6176e5098cf82af215459dd59",
    "crates/stable_prover/primitives/src/bit_fold.rs": "344e2fbf5f5b04983ada0d2c255bc3a46f68278dd9a771a8c115790606113611",
}
PADDING_BUNDLE = "40a6882ca36d74527677f309b2d217b48d658d50bcc7a0076bcfb2e21ff53290"
MIDDLE_BUNDLE = "63b995bac3fdf6b5d5277fe397324cba5814f283c1537d34f9bca78f54166145"
RING_FIBERS_BUNDLE = "2586350b02413d3921ac18f3beecc14aa21d6f79df7d3ee9c31604a63cb5dd71"
WHIR_GROUP_BUNDLE = "c6a7777509c30a5cc49f5aa6a1abce267a5addbf13b7bed7b0381991cbb81ed9"
COMMITTED_SCOPES = {"row-commitment", "extracted-commitments", "committed-soundness", "reachable-batch"}
EXTRACTED_SCOPES = {"whir-group-certificate", *COMMITTED_SCOPES}
PACKING_WEIGHT_BUNDLE = "0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211"
PACK_ROWS_BUNDLE = "beabb5b2edb4ea7ecb8855b07427d8493189b9d766d6eff582dd5d772b2c2285"
CREDITED_SCHEDULE_BUNDLE = "53e15cf089540f8185c55e2de656ab08973b0641459bd2f5874e54a10322c1c8"
PROVER_TABLE_BUNDLE = "e3933f4c52bb99897314b41c8f98eb9fee3eb1ab3b0050ed48dedefd00960a55"
PACK_SURVIVAL_BUNDLE = "817ee1f67ddfe5d23de71352ea2e96846337c35306ae9d136f15ce526bc096b7"
PACK_QUADRATICS_BUNDLE = "901c4aaf256b7da92eb24c30c5ee973f8c9f6a39e80a69e7b759d75c2af94aec"
WEIGHTED_PACK_BUNDLE = "81c97b54e74721ab0ca8b4f12eba490bce15c9f34dd1ae1f294bccf923553b3b"
PACK_SEPARATION_BUNDLE = "a52af8f2b83896b56cc2f6598a687dd302b5e2ee09f953d8f7a39ad43c5adb68"
KECCAK_ROWS_BUNDLE = "be674dcfd18dccf8df0e8af7116f69897372e17e10fcf4538f932f0459f64718"
EXTRACTION_BUDGET_BUNDLE = "14600851bdf4d4d2537812da3ba8d9851fa1c2e4758506dae75618e62e67fd1a"
ROW_SCOPES = {"executed-keccak-rows", "extraction-budget", "query-soundness", "query-budget"}
PERMUTATION_SCOPES = {"agreement-permutation", *ROW_SCOPES}
TRANSCRIPT_SCOPES = {"logged-digest", *PERMUTATION_SCOPES}
ROOT_SCOPES = {"root-soundness", "announced-soundness", "weighted-execution", *EXTRACTED_SCOPES}
ADAPTIVE_SCOPES = {"row-commitment", "row-execution", "adaptive-survival", "stack-survival", "committed-soundness", "reachable-batch", "printed-statement"}
OPENING_SCOPES = {
    "koala-packing": ("NativeKoalaProjection", ['AnnexC.PinnedKoalaProjection.tables', 'AnnexC.PinnedKoalaProjection.channels'], {'AnnexC.PinnedKoalaProjection.channels', 'AnnexC.PinnedKoalaProjection.tables', 'B_8ea73dbb76bf6d5bafd7c657bcb1c1d3d2566111fae1632f8c6f058d06ccf50e.LeanVmRmfe.result', 'B_96d9408c511941fde6b3bff7a3e34611928f5c3e8ccddb6be2f33839d3a29442.AnnexC.KoalaPacking.wire_classification', 'LeanVM.Protocol.KeccakGkr.projE_bilin', 'LeanVM.Protocol.Verifier.rmfeEmbed', 'LeanVM.Protocol.Verifier.rmfeProject'}),
    "printed-statement": (
        "NativeAnnexCStatement", ["AnnexC.PrintedStatement.soundness", "AnnexC.PrintedStatement.erasure"],
        {"AnnexC.AdaptiveSurvival.equations", "AnnexC.AdaptiveSurvival.estimate_window",
         "AnnexC.KeccakHeight.height_range", "AnnexC.PublicStatement.holds",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "duplex-count": (
        "NativeDuplexCount", ["AnnexC.NativeDuplexCount.successful", "AnnexC.NativeDuplexCount.height_sixteen"],
        {"LeanVM.Protocol.Verifier.verifyKeccak", "LeanVM.Protocol.Compile.run", "LeanVM.Protocol.Compile.absorb",
         "LeanVM.Protocol.Compile.squeeze", "LeanVM.Protocol.Compile.absorbNonce",
         "LeanVM.Protocol.EndToEnd.Sound.skel_verifyKeccak", "LeanVM.Protocol.Verifier.sumcheckRoundPoly",
         "AnnexC.NativeDuplexCount.counted_history", "AnnexC.NativeDuplexCount.skeleton_count"}),
    "query-budget": (
        "NativeQueryThreshold",
        ["AnnexC.NativeQueryBudget.queryBound", "AnnexC.NativeQueryBudget.cost_comparison",
         "AnnexC.NativeQueryThreshold.native_cutoff"],
        {"LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.sumcheckRoundPoly", "LeanVM.Protocol.Compile.grindingBits"}),
    "query-soundness": (
        "NativeQueryThreshold",
        ["AnnexC.NativeQueryBudget.queryBound", "AnnexC.NativeQueryBudget.cost_comparison",
         "AnnexC.NativeQueryThreshold.native_cutoff", "AnnexC.NativeQueryThreshold.row_thresholds"],
        {"LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.sumcheckRoundPoly", "LeanVM.Protocol.Compile.grindingBits",
         "LeanVM.Semantics.keccakF1600", "LeanVM.Protocol.KeccakHash.padBlock",
         "Common.keccak256_transfer2", "AnnexC.NativeQuerySoundness.assigned_rows",
         "AnnexC.NativeQuerySoundness.selected_oracle", "AnnexC.NativeQuerySoundness.weightedVerifier",
         "AnnexC.NativeKeccakRowAssignment.lacksAssignment"}),
    "reachable-batch": (
        "NativeReachableBatch",
        ["AnnexC.NativeReachableBatch.signed_all", "AnnexC.NativeReachableBatch.width",
         "AnnexC.RootSoundness.erase_observed"],
        {"LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyStackedOpening",
         "LeanVM.Protocol.Verifier.Claims.lanes_eq", "LeanVM.Protocol.Verifier.Claims.filterMap_onStack",
         "LeanVM.Semantics.keccakF1600", "LeanVM.Protocol.KeccakHash.padBlock",
         "AnnexC.WhirCharge.weighted_budget", "AnnexC.NativeReachableBatch.batching"}),
    "committed-soundness": (
        "NativeCommittedSoundness",
        ["AnnexC.CommittedSoundness." + name for name in
         ("list_limit", "attained_list", "separation", "batching", "signed_all")]
        + ["AnnexC.RootSoundness.erase_observed"],
        {"AnnexC.RootSoundness.from_root_of_stages", "AnnexC.CommitmentSelection.after_commit_of_stages",
         "AnnexC.StackSurvival.stages", "AnnexC.DerivedDigest.invalid_of_wrong_replay",
         "AnnexC.WhirCharge.weighted_budget",
         "AnnexC.WhirSchedule.certified_with_batch", "AnnexC.ExtractedCommitments.valid",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.verifyStackedOpening", "LeanVM.Protocol.Whir.Params.listMax₀"}),
    "stack-survival": (
        "NativeStackSurvival",
        ["AnnexC.StackSurvival.stages", "AnnexC.StackSurvival.admitted_cap", "AnnexC.StackSurvival.committed_cap",
         "AnnexC.RingOpening.forget_eq", "AnnexC.CommitmentSelection.whole"],
        {"AnnexC.CommitmentSelection.committed_digest_of_stages", "AnnexC.CommitmentSelection.selected_of_stages",
         "AnnexC.RingOpening.false_slices", "AnnexC.RingOpening.keccak_stack_bound_of",
         "AnnexC.RingOpening.stages_bound_of", "AnnexC.LayerSurvival.verifier",
         "AnnexC.AdaptiveSurvival.verifier_rate_le", "AnnexC.DerivedDigest.invalid_of_wrong_replay",
         "AnnexC.KeccakHeight.height_range", "LeanVM.Protocol.Verifier.verifyStackedOpening",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "guest-packing-weight": (
        "NativeGuestPackingWeight", ["AnnexC.GuestPackingWeight.successful_layer"],
        {"LeanVM.Guest.B1.VerifySub.rmfeBlock_holds", "LeanVM.Guest.B1.VerifySub.layer_body264",
         "LeanVM.Guest.B1.VerifySub.layer_body265", "LeanVM.Guest.Core.Program.Rel",
         "LeanVM.Protocol.Verifier.keccakInstanceWeights", "AnnexC.NativePackingWeight.weight_sum_ne_zero",
         "AnnexC.NativePackingWeight.unique_signed_inverse",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed"}),
    "adaptive-survival": (
        "NativeAdaptiveSurvival",
        ["AnnexC.AdaptiveSurvival." + name for name in
         ("equations", "closed", "estimate_window", "padded_execution", "admitted_cap")]
        + ["AnnexC.OpeningReduction.forget_eq"],
        {"AnnexC.TablePoint.marginal", "AnnexC.TablePoint.stages_with_survival",
         "AnnexC.ExactZero.zero_test", "AnnexC.TablePoint.execution_bound",
         "AnnexC.VerifierBound.exclusive_closing_budget", "AnnexC.LayerSurvival.paired",
         "AnnexC.DerivedDigest.invalid_of_wrong_replay", "AnnexC.KeccakHeight.height_range",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "layer-survival": (
        "NativeLayerSurvival",
        ["AnnexC.LayerSurvival." + name for name in
         ("paired", "verifier", "padded_bound", "after_header")],
        {"AnnexC.LayerBound.layer_budget", "AnnexC.VerifierBound.exclusive_closing_budget",
         "AnnexC.KeccakHeight.height_range", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.verifyKeccakLayer", "AnnexC.SignedRounds.badPath",
         "LeanVM.Protocol.Verifier.readAnnouncedSizes", "LeanVM.Protocol.Verifier.keccakLayers"}),
    "keccak-height": (
        "NativeKeccakHeight",
        ["AnnexC.KeccakHeight." + name for name in
         ("fits", "height_range", "attainable", "accepted_header", "after_header", "certified_bits")],
        {"LeanVM.Protocol.Verifier.stackLog_columnKappas", "LeanVM.Protocol.Verifier.readAnnouncedSizes",
         "LeanVM.Protocol.EndToEnd.Front.readSizes_ret_sizes",
         "LeanVM.Protocol.EndToEnd.Complete.follows_readSizes",
         "LeanVM.Protocol.Verifier.verifyKeccak", "AnnexC.NativePackingWeight.padded_path_bound",
         "AnnexC.SignedRounds.badPath"}),
    "honest-schedule": (
        "NativeHonestSchedule",
        ["AnnexC.HonestSchedule.finite_tape_iff", "AnnexC.HonestSchedule.schedule_bound",
         "AnnexC.HonestSchedule.universal_tape", "AnnexC.NativeHonestSchedule.honest_native_pack",
         "AnnexC.NativeHonestSchedule.six_coordinates", "AnnexC.NativeHonestSchedule.honest_fraction"],
        {f"B_{CREDITED_SCHEDULE_BUNDLE}.Contribution.result", f"B_{PROVER_TABLE_BUNDLE}.Kt.tail_rounds",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed", "LeanVM.Protocol.Verifier.sumcheckRoundPoly",
         "LeanVM.Protocol.Verifier.sumcheck", "LeanVM.Protocol.KeccakGkr.Shat0", "LeanVM.Protocol.KeccakGkr.Gpoly",
         "LeanVM.Protocol.Verifier.keccakLinearTranspose"}),
    "whir-search-binding": ('NativeWhirSearchBinding', ['AnnexC.GkrTransfer.Pow.WhirSearchBinding.length_bound', 'AnnexC.GkrTransfer.Pow.WhirSearchBinding.search', 'AnnexC.GkrTransfer.Pow.WhirSearchBinding.verifier_search', 'AnnexC.GkrTransfer.Pow.RootLeaf.hash_injective', 'AnnexC.GkrTransfer.Pow.RootLeaf.native_hash', 'AnnexC.GkrTransfer.Pow.RootLeaf.bound_leaf', 'AnnexC.GkrTransfer.Pow.RootSeparation.separated', 'AnnexC.GkrTransfer.Pow.RootSeparation.chance', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_separated', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_openings', 'AnnexC.GkrTransfer.Pow.Authenticated.one_attempt', 'AnnexC.GkrTransfer.Pow.LeafDecode.row', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Authenticated.one_attempt', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.FinalWord.wrong', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.LeafDecode.row', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.RootBoundary.capacity', 'AnnexC.GkrTransfer.Pow.RootBoundary.charge', 'AnnexC.GkrTransfer.Pow.RootBoundary.children', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.noHit', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.targets', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootLeaf.Separated', 'AnnexC.GkrTransfer.Pow.RootLeaf.bound_leaf', 'AnnexC.GkrTransfer.Pow.RootLeaf.hash_injective', 'AnnexC.GkrTransfer.Pow.RootLeaf.native_hash', 'AnnexC.GkrTransfer.Pow.RootOpening.disagrees', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_openings', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_separated', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.intact', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.RootSeparation.Safe', 'AnnexC.GkrTransfer.Pow.RootSeparation.chance', 'AnnexC.GkrTransfer.Pow.RootSeparation.charge', 'AnnexC.GkrTransfer.Pow.RootSeparation.separated', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.raw', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.extracted', 'AnnexC.GkrTransfer.Pow.RootWord.hashAt', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirSearchBinding.length_bound', 'AnnexC.GkrTransfer.Pow.WhirSearchBinding.mismatch', 'AnnexC.GkrTransfer.Pow.WhirSearchBinding.search', 'AnnexC.GkrTransfer.Pow.WhirSearchBinding.verifier_search', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.queryBound', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.isWeightBound_simulateQ', 'Common.keccak256With', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.Rom.extract', 'LeanVM.Protocol.Compile.Rom.nodeInput', 'LeanVM.Protocol.Compile.Rom.openOne_eq_some_true_iff', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openAllWithHash', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.openPhaseWithHash', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.absorbWith', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Rpm.keccak256With_rpm', 'LeanVM.Semantics.keccakF1600', 'LeanVM.Wire.lanes_flatMap_wordBytes'}),
    "authenticated-root-rows": ('NativeGkrAuthenticated', ['AnnexC.GkrTransfer.Pow.RootLeaf.hash_injective', 'AnnexC.GkrTransfer.Pow.RootLeaf.native_hash', 'AnnexC.GkrTransfer.Pow.RootLeaf.bound_leaf', 'AnnexC.GkrTransfer.Pow.RootSeparation.separated', 'AnnexC.GkrTransfer.Pow.RootSeparation.chance', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_separated', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_openings', 'AnnexC.GkrTransfer.Pow.Authenticated.one_attempt', 'AnnexC.GkrTransfer.Pow.LeafDecode.row', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Authenticated.one_attempt', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.FinalWord.wrong', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.LeafDecode.row', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.RootBoundary.capacity', 'AnnexC.GkrTransfer.Pow.RootBoundary.charge', 'AnnexC.GkrTransfer.Pow.RootBoundary.children', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.noHit', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.targets', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootLeaf.Separated', 'AnnexC.GkrTransfer.Pow.RootLeaf.bound_leaf', 'AnnexC.GkrTransfer.Pow.RootLeaf.hash_injective', 'AnnexC.GkrTransfer.Pow.RootLeaf.native_hash', 'AnnexC.GkrTransfer.Pow.RootOpening.disagrees', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_openings', 'AnnexC.GkrTransfer.Pow.RootOpening.verifier_separated', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.intact', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.RootSeparation.Safe', 'AnnexC.GkrTransfer.Pow.RootSeparation.chance', 'AnnexC.GkrTransfer.Pow.RootSeparation.charge', 'AnnexC.GkrTransfer.Pow.RootSeparation.separated', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.raw', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.extracted', 'AnnexC.GkrTransfer.Pow.RootWord.hashAt', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.queryBound', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.isWeightBound_simulateQ', 'Common.keccak256With', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.Rom.extract', 'LeanVM.Protocol.Compile.Rom.nodeInput', 'LeanVM.Protocol.Compile.Rom.openOne_eq_some_true_iff', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.absorbWith', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Rpm.keccak256With_rpm', 'LeanVM.Semantics.keccakF1600', 'LeanVM.Wire.lanes_flatMap_wordBytes'}),
    "whir-batched-keccak": ('NativeGkrWhirBatch', ['AnnexC.GkrTransfer.Pow.WhirBatch.erase', 'AnnexC.GkrTransfer.Pow.WhirBatch.chance', 'AnnexC.GkrTransfer.Pow.WhirBatch.draw_error', 'AnnexC.GkrTransfer.Pow.WhirBatch.from_commitment', 'AnnexC.GkrTransfer.Pow.WhirBatch.observed_pay', 'AnnexC.GkrTransfer.Pow.WhirBatch.final_batch', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.FinalWord.wrong', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.RootBoundary.capacity', 'AnnexC.GkrTransfer.Pow.RootBoundary.charge', 'AnnexC.GkrTransfer.Pow.RootBoundary.children', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.noHit', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.targets', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.intact', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.raw', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.extracted', 'AnnexC.GkrTransfer.Pow.RootWord.hashAt', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirBatch.chance', 'AnnexC.GkrTransfer.Pow.WhirBatch.combined', 'AnnexC.GkrTransfer.Pow.WhirBatch.draw_error', 'AnnexC.GkrTransfer.Pow.WhirBatch.erase', 'AnnexC.GkrTransfer.Pow.WhirBatch.final_batch', 'AnnexC.GkrTransfer.Pow.WhirBatch.from_commitment', 'AnnexC.GkrTransfer.Pow.WhirBatch.hidden', 'AnnexC.GkrTransfer.Pow.WhirBatch.observed', 'AnnexC.GkrTransfer.Pow.WhirBatch.observed_pay', 'AnnexC.GkrTransfer.Pow.WhirBatch.throughBatch', 'AnnexC.GkrTransfer.Pow.WhirBatch.wrong', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.queryBound', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.isWeightBound_simulateQ', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.Rom.extract', 'LeanVM.Protocol.Compile.Rom.nodeInput', 'LeanVM.Protocol.Compile.Rom.openOne_eq_some_true_iff', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.absorbWith', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWhir', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Protocol.Whir.Sound.card_batch_bad_le', 'LeanVM.Semantics.keccakF1600'}),
    "final-log-whir": ('NativeGkrFinalWord', ['AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.FinalWord.final_word', 'AnnexC.GkrTransfer.Pow.FinalWord.wrong', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.RootBoundary.capacity', 'AnnexC.GkrTransfer.Pow.RootBoundary.charge', 'AnnexC.GkrTransfer.Pow.RootBoundary.children', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.noHit', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.targets', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.intact', 'AnnexC.GkrTransfer.Pow.RootReplay.header_cached', 'AnnexC.GkrTransfer.Pow.RootReplay.replay', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_log', 'AnnexC.GkrTransfer.Pow.RootReplay.suffix_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.raw', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.extracted', 'AnnexC.GkrTransfer.Pow.RootWord.hashAt', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.queryBound', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.isWeightBound_simulateQ', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.Rom.extract', 'LeanVM.Protocol.Compile.Rom.nodeInput', 'LeanVM.Protocol.Compile.Rom.openOne_eq_some_true_iff', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.absorbWith', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "merkle-word-stability": ('NativeGkrRootVerifier', ['AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.RootBoundary.capacity', 'AnnexC.GkrTransfer.Pow.RootBoundary.charge', 'AnnexC.GkrTransfer.Pow.RootBoundary.children', 'AnnexC.GkrTransfer.Pow.RootBoundary.fresh_mark', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked', 'AnnexC.GkrTransfer.Pow.RootBoundary.marked_mass', 'AnnexC.GkrTransfer.Pow.RootBoundary.noHit', 'AnnexC.GkrTransfer.Pow.RootBoundary.opening_back', 'AnnexC.GkrTransfer.Pow.RootBoundary.target_count', 'AnnexC.GkrTransfer.Pow.RootBoundary.targets', 'AnnexC.GkrTransfer.Pow.RootBoundary.word_stable', 'AnnexC.GkrTransfer.Pow.RootQueries.changed_word', 'AnnexC.GkrTransfer.Pow.RootQueries.extension_risk', 'AnnexC.GkrTransfer.Pow.RootQueries.intact', 'AnnexC.GkrTransfer.Pow.RootVerifier.header_length', 'AnnexC.GkrTransfer.Pow.RootVerifier.native_run', 'AnnexC.GkrTransfer.Pow.RootVerifier.raw', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_budget', 'AnnexC.GkrTransfer.Pow.RootVerifier.verifier_word', 'AnnexC.GkrTransfer.Pow.RootWord.extracted', 'AnnexC.GkrTransfer.Pow.RootWord.hashAt', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.queryBound', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.isWeightBound_simulateQ', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.Rom.extract', 'LeanVM.Protocol.Compile.Rom.nodeInput', 'LeanVM.Protocol.Compile.Rom.openOne_eq_some_true_iff', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.absorbWith', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "extracted-root-whir": ('NativeGkrRootWord', ['AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.RootWord.extracted', 'AnnexC.GkrTransfer.Pow.RootWord.hashAt', 'AnnexC.GkrTransfer.Pow.RootWord.hash_extends', 'AnnexC.GkrTransfer.Pow.RootWord.selected_root', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.Rom.extract', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "signed-whir-claim-soundness": ('NativeGkrSignedWhir', ['AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.SignedWhir.afterRoot', 'AnnexC.GkrTransfer.Pow.SignedWhir.same_claims', 'AnnexC.GkrTransfer.Pow.SignedWhir.selected_after_header', 'AnnexC.GkrTransfer.Pow.SignedWhir.signed_at_header', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.SignedVerifier.checkedVerifier', 'AnnexC.SignedVerifier.verifier_eq', 'AnnexC.Substitution.fullVerifier_eq', 'AnnexC.Substitution.phase', 'AnnexC.Substitution.phase_eq', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "whir-claim-soundness": ('NativeGkrWhirClaims', ['AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.floor', 'AnnexC.GkrTransfer.Pow.RingPrefix.from_commitment', 'AnnexC.GkrTransfer.Pow.RingPrefix.keccakClaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.stage_error', 'AnnexC.GkrTransfer.Pow.RingPrefix.subclaims', 'AnnexC.GkrTransfer.Pow.RingPrefix.throughRing', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WhirClaims.afterRoot', 'AnnexC.GkrTransfer.Pow.WhirClaims.capture', 'AnnexC.GkrTransfer.Pow.WhirClaims.claims', 'AnnexC.GkrTransfer.Pow.WhirClaims.native_at_header', 'AnnexC.GkrTransfer.Pow.WhirClaims.projection', 'AnnexC.GkrTransfer.Pow.WhirClaims.root_bound', 'AnnexC.GkrTransfer.Pow.WhirClaims.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.after_header_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "keccak-ring-binding": ('NativeGkrRingBinding', ['AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.scaled', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.RingBinding.candidate_openings', 'AnnexC.GkrTransfer.Pow.RingBinding.columns_of_stack', 'AnnexC.GkrTransfer.Pow.RingBinding.ended', 'AnnexC.GkrTransfer.Pow.RingBinding.ending_le', 'AnnexC.GkrTransfer.Pow.RingBinding.false_opening', 'AnnexC.GkrTransfer.Pow.RingBinding.false_slices', 'AnnexC.GkrTransfer.Pow.RingBinding.ring_floor', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.RingOpening.allHold', 'AnnexC.RingOpening.false_slices', 'AnnexC.RingOpening.finish', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'AnnexC.WhirOpening.claims', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.ringSwitch', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "commitment-history-candidates": ('NativeGkrWordHistory', ['AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot', 'AnnexC.GkrTransfer.Pow.WordHistory.afterRoot_le', 'AnnexC.GkrTransfer.Pow.WordHistory.drawHeader', 'AnnexC.GkrTransfer.Pow.WordHistory.list_from_root', 'AnnexC.GkrTransfer.Pow.WordHistory.native_at_header', 'AnnexC.GkrTransfer.Pow.WordHistory.selected_after_header', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "accepted-keccak-candidates": ('NativeGkrCandidates', ['AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.CommittedSoundness.list_limit', 'AnnexC.DerivedDigest.invalid_of_wrong_replay', 'AnnexC.DerivedDigest.wrongReplay', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Candidates.any_wrong_replay', 'AnnexC.GkrTransfer.Pow.Candidates.equations', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.EndToEnd.Candidates', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Protocol.Whir.Params.candidates_facts', 'LeanVM.Semantics.keccakF1600'}),
    "accepted-keccak-transcript": ('NativeGkrAccepted', ['AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.GkrTransfer.Pow.Accepted.acceptance_le', 'AnnexC.GkrTransfer.Pow.Accepted.exact_verdict', 'AnnexC.GkrTransfer.Pow.Accepted.padded_digest', 'AnnexC.GkrTransfer.Pow.Accepted.run_seq', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.of_interactive', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.PostCommit.padded_digest', 'AnnexC.GkrTransfer.Pow.PostCommit.projection', 'AnnexC.GkrTransfer.Pow.PostCommit.transfer', 'AnnexC.GkrTransfer.Pow.PostCommit.verifier_factorization', 'AnnexC.GkrTransfer.Pow.Seeded.from_program', 'AnnexC.GkrTransfer.Pow.Seeded.padded_digest', 'AnnexC.GkrTransfer.Pow.Seeded.run_exact', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_digest', 'AnnexC.GkrTransfer.Pow.Table.compiled_table_equations', 'AnnexC.GkrTransfer.Pow.Table.stages_cost', 'AnnexC.GkrTransfer.Pow.Table.stages_floor', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.HeaderRisk.bounded_walk', 'AnnexC.Interactive.evaluate', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.TablePoint.native_digest', 'AnnexC.TablePoint.native_equations', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.openPhase', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.runProof', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.commitStack', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.keccakPhase', 'LeanVM.Protocol.Verifier.publicInputPhase', 'LeanVM.Protocol.Verifier.readAnnouncedSizes', 'LeanVM.Protocol.Verifier.readOod', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.tablePhase', 'LeanVM.Protocol.Verifier.verifyBusBalance', 'LeanVM.Protocol.Verifier.verifyExecution', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Protocol.Verifier.verifyStackedOpening', 'LeanVM.Protocol.Verifier.verifyWith', 'LeanVM.Semantics.keccakF1600'}),
    "padded-keccak-bundle": ('NativeGkrPowMirror', ['AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.Mirror.charged_eq', 'AnnexC.GkrTransfer.Pow.Mirror.native_bundle_bound', 'AnnexC.GkrTransfer.Pow.Mirror.tree', 'AnnexC.GkrTransfer.Pow.Mirror.tree_floor', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.Interactive.evaluate', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.twelve_layer_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Semantics.keccakF1600'}),
    "padded-keccak-grinds": ('NativeGkrPowCharged', ['AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.GkrTransfer.Pow.Charged.wrong_padded_digest_36', 'AnnexC.GkrTransfer.Pow.GrindFloor', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.keccak_floor', 'AnnexC.GkrTransfer.Pow.layer_floor', 'AnnexC.GkrTransfer.Pow.layers_floor', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.Interactive.evaluate', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.rmfeProject', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer', 'LeanVM.Semantics.keccakF1600'}),
    "padded-keccak": ('NativeGkrPowSound', ['AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.BusBeta.weightsPrefix', 'AnnexC.BusWalk.opening_risk', 'AnnexC.GkrTransfer.Pow.compare', 'AnnexC.GkrTransfer.Pow.false_equation', 'AnnexC.GkrTransfer.Pow.verify_keccak', 'AnnexC.GkrTransfer.Pow.wrong_padded_digest', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.grind_run', 'AnnexC.GkrTransfer.guarded_bound', 'AnnexC.GkrTransfer.idealPow', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.Interactive.evaluate', 'AnnexC.Native.fixed_bad_lane', 'AnnexC.NativeQueryBudget.verifyReduction', 'AnnexC.Trace.replay', 'AnnexC.VerifierBound.wrong_digest_bound', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.keccakLayers', 'LeanVM.Protocol.Verifier.keccakOpen', 'LeanVM.Protocol.Verifier.keccakPackRounds', 'LeanVM.Protocol.Verifier.sumcheck', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.Verifier.verifyKeccakLayer'}),
    "grand-products": ('NativeGkrInteractive', ['AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost'], {'AnnexC.GkrTransfer.opening_through_gkr', 'AnnexC.GkrTransfer.deployed_interactive', 'AnnexC.GkrTransfer.pinned_cost', 'AnnexC.GkrTransfer.bus_through_gkr', 'AnnexC.GkrTransfer.deployed_grand_products', 'AnnexC.GkrTransfer.scalar_compare', 'AnnexC.GkrTransfer.scalar_gkr', 'AnnexC.GkrTransfer.step_bound', 'AnnexC.GkrTransfer.ideal_is_interactive', 'AnnexC.Interactive.evaluate', 'Common.lazyRandomPermutation', 'LeanVM.Protocol.Compile.run', 'LeanVM.Protocol.Compile.squeeze', 'LeanVM.Protocol.Compile.absorb', 'LeanVM.Protocol.Verifier.verifyGkrGrandProducts', 'LeanVM.Protocol.Verifier.gkrLayers', 'LeanVM.Protocol.Verifier.gkrStep', 'LeanVM.Protocol.Verifier.sumcheck', 'AnnexC.BusWalk.opening_risk', 'AnnexC.BusBeta.weightsPrefix'}),
    "iv-seed-reuse": ("NativeIvTightRoot", ['AnnexC.IvFinal.from_program_tight', 'AnnexC.IvDistribution.native_seed225', 'AnnexC.BusBeta.beta_grid'], {'AnnexC.IvFinal.from_program_tight', 'B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.firstRepeat', 'Common.lazyRandomPermutation', 'AnnexC.IvDistribution.walk_transfer', 'LeanVM.Protocol.Compile.seedInput', 'AnnexC.BusPrehistory.with_prior_log', 'LeanVM.Protocol.Verifier.verifyKeccak', 'LeanVM.Protocol.KeccakHash.padBlock', 'AnnexC.IvDistribution.fresh_average', 'AnnexC.BusBeta.beta_grid', 'Common.prEvent_uniformAvoiding', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'AnnexC.IvDistribution.native_seed225', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.bytecode_seed_bound', 'B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.walk_bound'}),
    "hashed-iv-bus": ("NativeIvRoot", ["AnnexC.IvHash.from_program", "AnnexC.BusBeta.beta_grid"],
        {'LeanVM.Protocol.KeccakHash.padBlock', 'LeanVM.Protocol.Compile.seedInput', 'LeanVM.Protocol.KeccakHash.keccak256With', 'AnnexC.IvHash.fresh_step', 'AnnexC.IvHash.from_hashed_bytecode', 'AnnexC.IvHash.whole_blocks', 'LeanVM.Protocol.Verifier.spongeSeedWith', 'Common.lazyRandomPermutation', 'AnnexC.BusPrehistory.with_prior_log', 'LeanVM.Protocol.Verifier.fiatShamirIvWith', 'LeanVM.Protocol.Verifier.verifyKeccak', 'AnnexC.IvHash.iv_exact', 'AnnexC.IvHash.numeric_iv', 'AnnexC.IvHash.iv_seed_risk', 'LeanVM.Protocol.Compile.run'}),
    "bus-prehistory": ("NativeBusPrehistory", ["AnnexC.BusPrehistory.with_prior_log", "AnnexC.BusBeta.beta_grid"],
        {"AnnexC.HeaderRisk.header_nonce_hit", "AnnexC.HeaderRisk.bounded_walk", "AnnexC.BusAdaptiveHeader.exact_stage",
         "AnnexC.BusBeta.vector_step", "AnnexC.BusPrehistory.numeric_plus_header", "AnnexC.BusVector.block_bound",
         "AnnexC.FreshOod.interpreted_commitment", "Common.lazyRandomPermutation", "LeanVM.Protocol.Compile.run",
         "LeanVM.Protocol.Verifier.readAnnouncedSizes", "LeanVM.Protocol.Verifier.commitStack", "LeanVM.Protocol.Verifier.verifyBusBalance",
         "LeanVM.Protocol.Verifier.verifyKeccak", "LeanVM.Protocol.Verifier.verifyGkrGrandProducts"}),
    "adaptive-bus-beta": ("NativeBusAdaptiveBoth", ["AnnexC.BusAdaptiveHeader.adaptive_through_beta", "AnnexC.BusBeta.beta_grid"],
        {"AnnexC.BusAdaptiveHeader.exact_stage", "AnnexC.BusAdaptiveHeader.seededStage", "AnnexC.BusBeta.vector_step",
         "AnnexC.BusBeta.numeric_vector", "AnnexC.BusVector.block_bound", "AnnexC.FreshOod.interpreted_commitment",
         "Common.lazyRandomPermutation", "LeanVM.Protocol.Compile.run", "LeanVM.Protocol.Verifier.readAnnouncedSizes",
         "LeanVM.Protocol.Verifier.commitStack", "LeanVM.Protocol.Verifier.verifyBusBalance", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "bus-beta": ("NativeBusBetaThrough", ["AnnexC.BusBeta.seeded_through_beta", "AnnexC.BusBeta.beta_grid"],
        {"AnnexC.BusBeta.vector_step", "AnnexC.BusBeta.uniform_bus", "AnnexC.BusBeta.pay_bound", "AnnexC.BusBeta.pay_eq",
         "AnnexC.BusBeta.samples_snoc", "AnnexC.BusVector.block_bound", "AnnexC.BusVector.width_attempt", "AnnexC.BusBeta.numeric_vector",
         "AnnexC.FreshOod.interpreted_commitment", "Common.lazyRandomPermutation", "LeanVM.Protocol.Compile.run",
         "LeanVM.Protocol.Verifier.verifyBusBalance", "LeanVM.Protocol.Verifier.verifyGkrGrandProducts", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "bus-weights": ("NativeBusVectorConcrete", ["AnnexC.BusVector.seeded_bus_weights", "AnnexC.BusVector.bus_grid"],
        {"AnnexC.BusVector.vector_step", "AnnexC.BusVector.uniform_bus", "AnnexC.BusVector.pay_bound", "AnnexC.BusVector.pay_eq",
         "AnnexC.BusVector.block_bound", "AnnexC.BusVector.width_attempt", "AnnexC.BusVector.numeric_vector",
         "AnnexC.FreshOod.interpreted_commitment", "Common.lazyRandomPermutation", "LeanVM.Protocol.Compile.run",
         "LeanVM.Protocol.Verifier.verifyBusBalance", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "observed-bus": ("NativeBusObservedNonce", ["AnnexC.BusWalk.observed_two_grinds"],
        {"AnnexC.BusWalk.observed_step", "AnnexC.BusWalk.observedPay", "AnnexC.BusWalk.native_paid",
         "AnnexC.BusWalk.opening_risk", "AnnexC.BusWalk.numeric_bus", "AnnexC.FreshOod.interpreted_commitment",
         "Common.lazyRandomPermutation", "LeanVM.Protocol.Compile.run", "LeanVM.Protocol.Verifier.verifyKeccak"}),
    "bus-fiber": ("NativeBusFiber", ['AnnexC.BusFiberBridge.fresh_bus_probability'], {'AnnexC.BusFloor.busInput', 'B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.eligible_card', 'LeanVM.Protocol.Compile.Rom.capOf', 'LeanVM.Protocol.Compile.duplexInput', 'B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.adaptive_fresh_count', 'Common.prEvent_uniformAvoiding', 'Common.lazyRandomPermutation'}),
    "bus-weight": (
        "NativeBusConcrete", ['AnnexC.BusWalk.seeded_two_grinds', 'AnnexC.BusWalk.bus_cut', 'AnnexC.OodEntry.prefix_in_verifyExecution', 'AnnexC.BusFloor.before_bus'],
        {
            "AnnexC.BusWalk.joint_step",
            "AnnexC.BusWalk.bus_run",
            "AnnexC.BusWalk.opening_run",
            "AnnexC.BusWalk.opening_risk",
            "AnnexC.BusWalk.last_collision",
            "AnnexC.BusWalk.fresh_cap",
            "AnnexC.BusWalk.avg_after_bus",
            "AnnexC.BusWalk.native_paid",
            "AnnexC.BusWalk.numeric_bus",
            "AnnexC.BusFloor.bus_grind",
            "LeanVM.Protocol.Verifier.verifyBusBalance",
            "AnnexC.OodEntry.numeric_120",
            "AnnexC.OodEntry.state_count",
            "AnnexC.OodEntry.run_header",
            "AnnexC.OodEntry.seeded_log",
            "AnnexC.OodEntry.forward_log",
            "AnnexC.OodEntry.root_shape",
            "AnnexC.FreshOod.interpreted_commitment",
            "LeanVM.Protocol.Verifier.verifyExecution",
            "LeanVM.Protocol.Verifier.readAnnouncedSizes",
            "LeanVM.Protocol.Verifier.commitStack",
            "LeanVM.Protocol.Compile.Rom.extract",
            "AnnexC.FreshOod.interpreted_attempt", "AnnexC.FreshOod.committed_nonce",
            "LeanVM.Protocol.Compile.run", "LeanVM.Protocol.Verifier.readOod",
            "AnnexC.FreshOod.source_group",
            "AnnexC.FreshOod.block_with_repeats",
            "AnnexC.FreshOod.next_repeat",
            "AnnexC.FreshOod.native_ood_transfer",
            "AnnexC.FreshOod.repeat_bound",
            "Common.lazyRandomPermutation",
            "LeanVM.Protocol.Compile.absorbNonce",
            "LeanVM.Protocol.Compile.squeeze",
            "LeanVM.Protocol.Verifier.verifyKeccak",
            "LeanVM.Protocol.Verifier.verifyStackedOpening",
            "LeanVM.Protocol.KeccakHash.padBlock",
            "LeanVM.Semantics.keccakF1600",
            "AnnexC.OccupancyCommitment.integrated_occupancy",
            "B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.adaptive_opening",
        }),
    "ood-header": (
        "NativeOodConcrete", ['AnnexC.OodEntry.seeded_120', 'AnnexC.OodEntry.prefix_in_verifyExecution', 'AnnexC.OodEntry.seeded_empty_entry'],
        {
            "AnnexC.OodEntry.seeded_commitment",
            "AnnexC.OodEntry.numeric_120",
            "AnnexC.OodEntry.state_count",
            "AnnexC.OodEntry.run_header",
            "AnnexC.OodEntry.seeded_log",
            "AnnexC.OodEntry.forward_log",
            "AnnexC.OodEntry.root_shape",
            "AnnexC.FreshOod.interpreted_commitment",
            "LeanVM.Protocol.Verifier.verifyExecution",
            "LeanVM.Protocol.Verifier.readAnnouncedSizes",
            "LeanVM.Protocol.Verifier.commitStack",
            "LeanVM.Protocol.Compile.Rom.extract",
            "AnnexC.FreshOod.interpreted_attempt", "AnnexC.FreshOod.committed_nonce",
            "LeanVM.Protocol.Compile.run", "LeanVM.Protocol.Verifier.readOod",
            "AnnexC.FreshOod.source_group",
            "AnnexC.FreshOod.block_with_repeats",
            "AnnexC.FreshOod.next_repeat",
            "AnnexC.FreshOod.native_ood_transfer",
            "AnnexC.FreshOod.repeat_bound",
            "Common.lazyRandomPermutation",
            "LeanVM.Protocol.Compile.absorbNonce",
            "LeanVM.Protocol.Compile.squeeze",
            "LeanVM.Protocol.Verifier.verifyKeccak",
            "LeanVM.Protocol.Verifier.verifyStackedOpening",
            "LeanVM.Protocol.KeccakHash.padBlock",
            "LeanVM.Semantics.keccakF1600",
            "AnnexC.OccupancyCommitment.integrated_occupancy",
            "B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.adaptive_opening",
        }),
    "ood-interpreter": (
        "NativeOodInterpreter", ["AnnexC.FreshOod.interpreted_commitment", "AnnexC.FreshOod.prefix_in_readOod"],
        {
            "AnnexC.FreshOod.interpreted_attempt", "AnnexC.FreshOod.committed_nonce",
            "LeanVM.Protocol.Compile.run", "LeanVM.Protocol.Verifier.readOod",
            "AnnexC.FreshOod.source_group",
            "AnnexC.FreshOod.block_with_repeats",
            "AnnexC.FreshOod.next_repeat",
            "AnnexC.FreshOod.native_ood_transfer",
            "AnnexC.FreshOod.repeat_bound",
            "Common.lazyRandomPermutation",
            "LeanVM.Protocol.Compile.absorbNonce",
            "LeanVM.Protocol.Compile.squeeze",
            "LeanVM.Protocol.Verifier.verifyKeccak",
            "LeanVM.Protocol.Verifier.verifyStackedOpening",
            "LeanVM.Protocol.KeccakHash.padBlock",
            "LeanVM.Semantics.keccakF1600",
            "AnnexC.OccupancyCommitment.integrated_occupancy",
            "B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.adaptive_opening",
        }),
    "ood-permutation": (
        "NativeOodCommitment", ["AnnexC.FreshOod.committed_nonce", "AnnexC.FreshOod.entry_zero"],
        {
            "AnnexC.FreshOod.source_group",
            "AnnexC.FreshOod.block_with_repeats",
            "AnnexC.FreshOod.next_repeat",
            "AnnexC.FreshOod.native_ood_transfer",
            "AnnexC.FreshOod.repeat_bound",
            "Common.lazyRandomPermutation",
            "LeanVM.Protocol.Compile.absorbNonce",
            "LeanVM.Protocol.Compile.squeeze",
            "LeanVM.Protocol.Verifier.verifyKeccak",
            "LeanVM.Protocol.Verifier.verifyStackedOpening",
            "LeanVM.Protocol.KeccakHash.padBlock",
            "LeanVM.Semantics.keccakF1600",
            "AnnexC.OccupancyCommitment.integrated_occupancy",
            "B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.adaptive_opening",
        }),
    "adaptive-occupancy": (
        "OccupancyCommitment", ["AnnexC.OccupancyCommitment.signed_all"],
        {"B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.adaptive_opening",
         "AnnexC.NativeOodOccupancy.after_commit", "AnnexC.NativeOodOccupancy.stages_fiber",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.verifyStackedOpening", "LeanVM.Protocol.KeccakHash.padBlock",
         "LeanVM.Semantics.keccakF1600"}),
    "row-commitment": (
        "NativeRowCommitment", ["AnnexC.RowCommitment.signed_all"],
        {"AnnexC.RowCommitment.committed_root", "AnnexC.RowComposition.pack_bound",
         "AnnexC.NativeReachableBatch.from_width", "AnnexC.NativeReachableBatch.opening",
         "AnnexC.DerivedDigest.invalid_of_wrong_replay", "AnnexC.ExtractedCommitments.valid",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.verifyStackedOpening", "LeanVM.Semantics.keccakF1600",
         "LeanVM.Protocol.KeccakHash.padBlock", f"B_{PACK_ROWS_BUNDLE}.AnnexC.PackRows.survival",
         f"B_{PROVER_TABLE_BUNDLE}.Kt.tail_rounds", f"B_{ROUND_BUNDLE}.Contribution.result",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed"}),
    "row-execution": (
        "NativeRowExecution", ["AnnexC.RowComposition.padded_execution"],
        {"AnnexC.RowComposition.pack_bound", "AnnexC.RowComposition.expect_tape", "AnnexC.RowComposition.layer",
         "AnnexC.NativeProverTableSurvival.verifier_pack_rounds", "AnnexC.DerivedDigest.invalid_of_wrong_replay",
         "AnnexC.TablePoint.observedExecution", "LeanVM.Protocol.Verifier.verifyKeccak",
         "LeanVM.Protocol.Verifier.verifyKeccakLayer", "LeanVM.Protocol.Verifier.sumcheck",
         "LeanVM.Semantics.keccakF1600", "LeanVM.Protocol.KeccakHash.padBlock",
         f"B_{PACK_ROWS_BUNDLE}.AnnexC.PackRows.survival", f"B_{PROVER_TABLE_BUNDLE}.Kt.tail_rounds",
         f"B_{ROUND_BUNDLE}.Contribution.result", f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed"}),
    "prover-table-survival": (
        "NativeProverTableSurvival", ["AnnexC.NativeProverTableSurvival.verifier_pack_rounds"],
        {"LeanVM.Protocol.Verifier.sumcheck", "LeanVM.Protocol.KeccakGkr.Gpoly",
         "LeanVM.Protocol.KeccakGkr.Shat", "AnnexC.NativeSumcheck.native_return",
         f"B_{PACK_ROWS_BUNDLE}.AnnexC.PackRows.survival",
         f"B_{PROVER_TABLE_BUNDLE}.Kt.tail_rounds", f"B_{ROUND_BUNDLE}.Contribution.result",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed"}),
    "pack-survival": (
        "NativePackSurvival", ["AnnexC.NativePackSurvival.verifier_pack_rounds"],
        {"LeanVM.Protocol.Verifier.sumcheck", "LeanVM.Protocol.KeccakGkr.Gpoly",
         "LeanVM.Protocol.KeccakGkr.Shat", "AnnexC.NativeSumcheck.native_return",
         "AnnexC.NativePackQuadratics.normalizedAt",
         f"B_{PACK_SURVIVAL_BUNDLE}.AnnexC.WeightedPackSurvival.pack_rounds",
         f"B_{PACK_QUADRATICS_BUNDLE}.AnnexC.WeightedPack.partial_quadratic",
         f"B_{ROUND_BUNDLE}.Contribution.result"}),
    "pack-quadratics": (
        "NativePackQuadratics", ["AnnexC.NativePackQuadratics.native"],
        {"LeanVM.Protocol.KeccakGkr.FP", "LeanVM.Protocol.KeccakGkr.FP_eqFamily",
         "LeanVM.Protocol.KeccakGkr.Shat", "LeanVM.Protocol.Verifier.keccakInstanceWeights",
         f"B_{PACK_QUADRATICS_BUNDLE}.AnnexC.WeightedPack.partial_quadratic",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed"}),
    "weighted-pack-rounds": (
        "NativeWeightedPack", ["AnnexC.NativeWeightedPack.verifier_pack_rounds"],
        {"LeanVM.Protocol.Verifier.sumcheck", "LeanVM.Protocol.KeccakGkr.Gpoly",
         "LeanVM.Protocol.KeccakGkr.FP_eqFamily", "AnnexC.NativeSumcheck.native_return",
         f"B_{WEIGHTED_PACK_BUNDLE}.AnnexC.WeightedPack.pack_rounds",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed",
         f"B_{ROUND_BUNDLE}.Contribution.result"}),
    "pack-separation": (
        "NativePackChallengeBinding", ["AnnexC.NativePackChallengeBinding.native"],
        {"AnnexC.NativePackChallengeBinding.binding", "AnnexC.NativePackChallengeBinding.normalized_binding",
         "AnnexC.NativePackingWeight.transcription",
         "LeanVM.Protocol.Verifier.keccakInstanceWeights",
         f"B_{PACK_SEPARATION_BUNDLE}.AnnexC.PackChallenge.verifier_pack_separation",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.code_eq",
         f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed"}),
    "packing-weight": (
        "PackingWeightWires",
        ["AnnexC.NativePackingWeight.verifier_eq", "AnnexC.NativePackingWeight.padded_path_bound",
         "AnnexC.NativePackingWeight.unique_signed_inverse", "AnnexC.NativePackingWeight.transcription",
         "AnnexC.PackingWeightWires.eliminate"],
        {f"B_{PACKING_WEIGHT_BUNDLE}.AnnexC.PackingWeight.deployed",
         "LeanVM.Protocol.Verifier.verifyKeccak", "LeanVM.Protocol.Verifier.keccakInstanceWeights",
         "AnnexC.NativePackingWeight.layer_eq", "AnnexC.PackedEvaluation.mulWords",
         "AnnexC.SignedVerifier.shared_table_bound"}),
    "extraction-budget": (
        "NativeExtractionBudget",
        ["AnnexC.NativeExtractionBudget.assigned_rows", "AnnexC.NativeExtractionBudget.native_cutoff",
         "AnnexC.NativeExtractionBudget.native_value", "AnnexC.NativeExtractionBudget.row_thresholds"],
        {f"B_{EXTRACTION_BUDGET_BUNDLE}.AnnexC.ExtractionBudget.real_cutoff", "AnnexC.NativeKeccakRowAssignment.assigned_of_m3",
         "AnnexC.AgreementStack.permutation_bound_coins", "LeanVM.transcriptExtractor",
         "LeanVM.soundnessErrorAS", "LeanVM.rpmError", "LeanVM.Protocol.Verifier.verifyExecution",
         "LeanVM.Semantics.keccakF1600"}),
    "executed-keccak-rows": (
        "NativeKeccakRowAssignment",
        ["AnnexC.NativeKeccakRowAssignment.signed_bound", "AnnexC.NativeKeccakRowAssignment.signed_105",
         "AnnexC.NativeKeccakRowAssignment.assigned_of_m3", "AnnexC.NativeKeccakRowAssignment.covered"],
        {f"B_{KECCAK_ROWS_BUNDLE}.AnnexC.KeccakRowAssignment.checkedTable",
         "AnnexC.CommittedRows.bindings", "AnnexC.CommittedRows.covers_of_m3",
         "AnnexC.AgreementStack.select_good", "LeanVM.transcriptExtractor",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "agreement-permutation": (
        "AgreementPermutation",
        ["AnnexC.AgreementStack.signed_bound", "AnnexC.AgreementStack.signed_105",
         "AnnexC.AgreementStack.production", "AnnexC.AgreementStack.project"],
        {"AnnexC.AgreementStack.select_good", "AnnexC.AgreementStack.selected_near",
         "AnnexC.AgreementStack.represented", "AnnexC.AgreementStack.simulator_transfer",
         "LeanVM.Protocol.Whir.Sound.descendTrace_of_traceGood", "LeanVM.transcriptExtractor",
         "LeanVM.Protocol.Compile.Rom.romSound_logG", "Common.keccak256_transfer2",
         "AnnexC.MainDaHash.valid_binds", "AnnexC.DerivedDigest.valid_rows",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "logged-digest": (
        "LoggedDigest",
        ["AnnexC.LoggedDigest.signed_bound", "AnnexC.LoggedDigest.signed_105",
         "AnnexC.LoggedDigest.from_good", "AnnexC.LoggedDigest.signed_program_eq"],
        {"LeanVM.Protocol.Compile.Rom.romSound_logG", "LeanVM.Protocol.EndToEnd.Sound.goodRun_cand",
         "LeanVM.Protocol.EndToEnd.execution_of_extracted", "AnnexC.MainDaHash.valid_binds",
         "AnnexC.DerivedDigest.valid_rows", "AnnexC.Substitution.execution_eq",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "extracted-commitments": (
        "ExtractedCommitments",
        ["AnnexC.ExtractedCommitments.signed_all", "AnnexC.ExtractedCommitments.compiled_commit",
         "AnnexC.ExtractedCommitments.opened_rows", "AnnexC.RootSoundness.erase_observed"],
        {"LeanVM.Protocol.Compile.Rom.xrun", "LeanVM.Protocol.Compile.Rom.extract",
         "LeanVM.Protocol.Compile.Rom.wellShaped_extract", "LeanVM.Protocol.Compile.Rom.rows_of_openPhase",
         "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Whir.Params.deployedStackedSpec",
         f"B_{WHIR_GROUP_BUNDLE}.AnnexC.WhirGroupCertificate.opening"}),
    "whir-group-certificate": (
        "NativeWhirGroupCertificate",
        ["AnnexC.NativeWhirGroupCertificate.signed_all", "AnnexC.NativeWhirGroupCertificate.certified",
         "AnnexC.NativeWhirGroupCertificate.tree", "AnnexC.NativeWhirGroupCertificate.stacked_cost",
         "AnnexC.RootSoundness.erase_observed"],
        {f"B_{WHIR_GROUP_BUNDLE}.AnnexC.WhirGroupCertificate.opening",
         f"B_{WHIR_GROUP_BUNDLE}.AnnexC.WhirGroupCertificate.integrate",
         "LeanVM.Protocol.Whir.Params.deployedStackedSpec", "LeanVM.Protocol.Verifier.verifyStackedOpening",
         "LeanVM.Protocol.Verifier.whirLevels", "LeanVM.Protocol.Verifier.verifyExecution",
         "LeanVM.Semantics.keccakF1600", ROUND_THEOREM, FOLDED_THEOREM}),
    "weighted-execution": ("WeightedExecution",
                           ["AnnexC.WeightedExecution.signed_all", "AnnexC.WeightedExecution.uniform_bound",
                            "AnnexC.WhirSchedule.certified_opening", "AnnexC.WhirSchedule.stacked_charge",
                            "AnnexC.WhirSchedule.deployed", "AnnexC.RootSoundness.erase_observed"],
                           {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.WhirCharge.weighted_budget",
                            "AnnexC.WhirSchedule.levels", "AnnexC.RootSoundness.from_root_of_bound",
                            "LeanVM.Protocol.Whir.Params.deployedStackedSpec",
                            "LeanVM.Protocol.Whir.Params.ood_row", "LeanVM.Protocol.Verifier.verifyExecution",
                            "LeanVM.Protocol.Verifier.whirLevels", "LeanVM.Semantics.keccakF1600"}),
    "announced-soundness": ("AnnouncedSoundness",
                           ["AnnexC.AnnouncedSoundness.signed_all", "AnnexC.AnnouncedSoundness.uniform_bound",
                            "AnnexC.RootSoundness.erase_observed"],
                           {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.RootSoundness.from_root",
                            "AnnexC.WhirProbability.real_opening", "LeanVM.Protocol.Whir.Params.ood_row",
                            "LeanVM.Protocol.EndToEnd.Front.readSizes_ret_sizes",
                            "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "root-soundness": ("RootSoundness",
                       ["AnnexC.RootSoundness." + name for name in
                        ("front_split", "integrated", "from_root", "erase_observed", "signed_execution")] +
                       ["AnnexC.WhirProbability." + name for name in
                        ("budget", "opening_cost", "opening_grind", "real_opening")],
                       {ROUND_THEOREM, FOLDED_THEOREM, "LeanVM.Protocol.Verifier.verifyExecution",
                        "LeanVM.Protocol.Whir.Params.deployedStackedSpec", "LeanVM.Protocol.Whir.Params.shape_commitStack",
                        "LeanVM.Protocol.Verifier.costs_verifyStackedOpening", "AnnexC.CommitmentSelection.after_commit_bound",
                        "AnnexC.RingOpening.stages_bound", "LeanVM.Semantics.keccakF1600"}),
    "whir-opening": ("WhirOpening", ["AnnexC.WhirOpening." + name for name in
                     ("weights", "finish_eq", "witness", "group_budget", "execution_projection", "execution_eq_verifier")] +
                     ["AnnexC.CommitmentSelection.committed_digest"],
                     {"AnnexC.WhirOpening.closing_spec", "LeanVM.Protocol.Whir.Params.deployedStackedSpec",
                      "LeanVM.Protocol.Whir.Params.traceGood_cands", "LeanVM.Protocol.Verifier.verifyExecution",
                      "LeanVM.Protocol.Whir.Sound.verifyStackedOpeningG_unit", "LeanVM.Protocol.Verifier.verifyStackedOpening",
                      "LeanVM.Protocol.EndToEnd.Sound.ringSwitch_multilinear", "LeanVM.Protocol.Whir.Params.candidates_facts",
                      "LeanVM.Protocol.Compile.securityBits", "LeanVM.Semantics.keccakF1600", ROUND_THEOREM, FOLDED_THEOREM}),
    "selected-stack": ("CommitmentSelection", ["AnnexC.CommitmentSelection." + name for name in
                       ("returned_ood", "selected", "after_commit_bound", "whole", "commit_expect", "committed_digest")] +
                       ["AnnexC.RingOpening.forget_eq", "AnnexC.RingOpening.padded_digest"],
                       {ROUND_THEOREM, FOLDED_THEOREM, "LeanVM.Protocol.Whir.Params.candidates_facts",
                        "LeanVM.Protocol.EndToEnd.Front.escRet_oodSep_le", "LeanVM.Protocol.EndToEnd.Front.mem_oodCands_of_sep",
                        "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyStackedOpening",
                        "LeanVM.Protocol.Verifier.commitStack", "LeanVM.Semantics.keccakF1600",
                        "AnnexC.OpeningStrategy.input_budget", "AnnexC.RingOpening.stages_bound"}),
    "ring-fibers": ("NativeRingFibers", ["AnnexC.NativeRingFibers." + name for name in
                    ("eval_target", "tapes", "native_count", "actual_stack")],
                    {"AnnexC.RingFibers.certificate", "LeanVM.Protocol.Ring.ringTarget_eq",
                     "LeanVM.Protocol.Ring.exists_frobPair_ne", "LeanVM.Protocol.EndToEnd.Front.ringClaim_holds_iff",
                     "LeanVM.Protocol.EndToEnd.Front.ringLayoutHyp_verifierLayout", "LeanVM.Protocol.Ring.RingBad"}),
    "ring-stack": ("RingOpening", ["AnnexC.RingOpening." + name for name in
                   ("false_slices", "keccak_stack_bound", "forget_eq", "execution_bound", "padded_digest")] +
                   ["AnnexC.ExactZero.loss_closed", "AnnexC.ExactZero.native_rate"],
                   {ROUND_THEOREM, FOLDED_THEOREM, "LeanVM.Protocol.EndToEnd.Front.escRet_ring_le",
                    "LeanVM.Protocol.EndToEnd.Front.qkHolds_iff", "LeanVM.Protocol.EndToEnd.Front.ringClaimBad_stack",
                    "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Protocol.Verifier.verifyStackedOpening",
                    "LeanVM.Protocol.Verifier.ringSwitch", "LeanVM.Semantics.keccakF1600",
                    "AnnexC.ExactZero.zero_test", "AnnexC.OpeningStrategy.input_budget"}),
    "guest-hash": ("GuestHashRows", ["AnnexC.GuestHashRows." + name for name in
                   ("prefix_state", "final_digest", "command_digest", "execution_bound")] +
                   ["AnnexC.ExactZero.normalized", "AnnexC.OpeningReduction.forget_eq"],
                   {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.SharpExecution.equations", "AnnexC.DerivedDigest.valid_rows",
                    "LeanVM.Guest.Ref.satList_sponge", "LeanVM.Guest.Value.Keccak.keccak_final_digest",
                    "LeanVM.Guest.Value.Keccak.keccak_whole", "LeanVM.Semantics.KeccakCellsRelation",
                    "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "producer": ("ProducerSlices", ["AnnexC.ProducerSlices.responses_iff", "AnnexC.ProducerSlices.native_return_bound"],
                 {ROUND_THEOREM, FOLDED_THEOREM, f"B_{SLICES_BUNDLE}.Ko.slices_spec",
                  "AnnexC.NativeOpeningTables.native_return_bound", "LeanVM.Protocol.KeccakGkr.inputTail",
                  "LeanVM.Protocol.KeccakGkr.slicesTrue", "LeanVM.Protocol.Compile.VerifierProgram.after"}),
    "sharp": ("SharpExecution", ["AnnexC.SharpExecution.equations", "AnnexC.SharpExecution.any_wrong_digest",
               "AnnexC.ExactZero.normalized", "AnnexC.ExactZero.loss_le_union", "AnnexC.OpeningReduction.forget_eq"],
              {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.ExactZero.zero_test", "AnnexC.ExactZero.complement",
               "AnnexC.NativeOpeningTables.native_return_bound", "AnnexC.OpeningStrategy.input_budget",
               "AnnexC.TablePoint.stages_with_zero_test", "LeanVM.Protocol.KeccakGkr.zeroOn_escape",
               "LeanVM.Protocol.EndToEnd.Front.outCol_getD", "LeanVM.Protocol.EndToEnd.Front.state_eq_inState",
               "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "consumed": ("StackMiddle", ["AnnexC.StackMiddle.detection", "AnnexC.NativeMiddle.detected_fails"],
                 {f"B_{MIDDLE_BUNDLE}.AnnexC.PaddedRows.touched_distance", f"B_{PADDING_BUNDLE}.Contribution.result",
                  "AnnexC.NativeBytes.digest_bytes", "AnnexC.NativeBytes.digest_injective",
                  "LeanVM.Protocol.KeccakHash.wordBytes_injective", "AnnexC.ConsumedRows.witness",
                  "AnnexC.DerivedRoundCompat.round_eq",
                  "LeanVM.Protocol.KeccakHash.absorbWith", "LeanVM.Protocol.KeccakHash.padBlock",
                  "LeanVM.Protocol.KeccakHash.keccak256", "LeanVM.Protocol.KeccakGkr.foldT_snoc",
                  "LeanVM.Protocol.KeccakGkr.midAgree", "LeanVM.Protocol.EndToEnd.Front.outCol_getD",
                  "LeanVM.Protocol.EndToEnd.Front.state_eq_inState", "LeanVM.Semantics.keccakF1600"}),
    "middle": ("NativeMiddle", ["AnnexC.NativeMiddle.all_challenges", "AnnexC.NativeMiddle.detected_fails",
               "AnnexC.DerivedRoundCompat.segments", "AnnexC.DerivedRoundCompat.permutation"],
               {f"B_{MIDDLE_BUNDLE}.AnnexC.PaddedRows.touched_distance", f"B_{PADDING_BUNDLE}.Contribution.result",
                "AnnexC.DerivedRoundCompat.round_eq", "LeanVM.Protocol.KeccakGkr.foldT_snoc",
                "LeanVM.Protocol.KeccakGkr.inState", "LeanVM.Protocol.KeccakGkr.midAgree",
                "LeanVM.Protocol.KeccakGkr.roundsFrom", "LeanVM.Semantics.keccakF1600"}),
    "adaptive": ("OpeningSumcheck", ["AnnexC.OpeningSumcheck.input_opening_bound"],
                 {ROUND_THEOREM, "AnnexCTranscript.decode_opening_iff", "AnnexCTranscript.polyEval"}),
    "native": ("NativeOpeningSumcheck", ["AnnexC.NativeOpeningSumcheck.native_bound"],
               {ROUND_THEOREM, "AnnexCTranscript.decode_opening_iff", "LeanVM.Protocol.KeccakGkr.final_in",
                "LeanVM.Protocol.KeccakGkr.Fl_plainFamily", "LeanVM.Protocol.KeccakGkr.Fs_plainFamily"}),
    "trace": ("NativeOpeningTrace", ["AnnexC.NativeOpeningTrace.native_success_bound"],
              {ROUND_THEOREM, "AnnexCTranscript.decode_opening_iff",
               "AnnexC.NativeOpeningSumcheck.native_bound", "LeanVM.Protocol.KeccakGkr.inputTail",
               "LeanVM.Protocol.KeccakGkr.final_in", "LeanVM.Protocol.Compile.VerifierProgram.after"}),
    "tables": ("NativeOpeningTables", ["AnnexC.NativeOpeningTables." + name for name in
               ("left_fold", "right_fold", "target_eq", "returned_slice", "guard_weight", "native_bound",
                "native_return_bound")],
               {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.SubmittedTransfer.result", "AnnexC.NativeOpeningSumcheck.target",
                "LeanVM.Protocol.KeccakGkr.slicesTrue", "LeanVM.Protocol.KeccakGkr.fold_in",
                "LeanVM.Protocol.KeccakGkr.Fl_plainFamily", "LeanVM.Protocol.KeccakGkr.Fs_plainFamily",
                "LeanVM.Protocol.KeccakGkr.inputTail", "LeanVM.Protocol.Compile.VerifierProgram.after"}),
    "chained": ("ChainedExecution", ["AnnexC.ChainedExecution.equations", "AnnexC.ChainedExecution.padded_digest",
               "AnnexC.OpeningReduction.forget_eq"],
               {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.SubmittedTransfer.result",
                "AnnexC.NativeOpeningTables.native_return_bound", "AnnexC.OpeningStrategy.experiment",
                "AnnexC.OpeningStrategy.input_budget", "AnnexC.VerifierBound.verifier_budget_with_input",
                "AnnexC.TablePoint.execution_equations", "AnnexC.TablePoint.execution_digest",
                "AnnexC.OpeningReduction.table_phase_eq", "LeanVM.Protocol.KeccakGkr.inputTail",
                "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "derived": ("DerivedDigest", ["AnnexC.DerivedDigest.any_wrong_digest", "AnnexC.OpeningReduction.forget_eq"],
               {ROUND_THEOREM, FOLDED_THEOREM, "AnnexC.ChainedExecution.equations", "AnnexC.Trace.replay_sound",
                "LeanVM.Protocol.EndToEnd.Front.outCol_getD", "LeanVM.Protocol.EndToEnd.Front.state_eq_inState",
                "LeanVM.Protocol.Verifier.verifyExecution", "LeanVM.Semantics.keccakF1600"}),
    "execution": ("OpeningReduction", ["AnnexC.OpeningReduction." + name for name in
                  ("conditional_soundness", "forget_eq", "equations", "padded_digest")],
                  {"AnnexCTranscript.decode_opening_iff", "AnnexC.TablePoint.execution_equations",
                   "AnnexC.TablePoint.execution_digest", "LeanVM.Protocol.Verifier.verifyExecution"}),
}

PUBLIC_TARGETS = ["AnnexC.PublicStatement.native_equations", "AnnexC.PublicStatement.wire_equations"]
PUBLIC_TARGETS += ["AnnexC.TablePoint." + name for name in
                   ("marginal", "native_equations", "wire_equations", "native_digest", "wire_digest",
                    "bus_forms", "forget_eq", "execution_equations", "execution_digest")]
PUBLIC_DECLARATIONS = {
    "AnnexC.TablePoint.observedExecution", "AnnexC.TablePoint.completed", "AnnexC.TablePoint.stages",
    "AnnexC.Native.fixed_bad_lane", "AnnexC.Trace.replay",
    "LeanVM.Protocol.KeccakHash.padBlock", "LeanVM.Protocol.Verifier.readAnnouncedSizes",
    "LeanVM.Protocol.Verifier.verifyBusBalance", "LeanVM.Protocol.Verifier.tablePhase",
    "LeanVM.Protocol.Verifier.tableSumcheck", "LeanVM.Protocol.Verifier.tableTerms",
    "LeanVM.Protocol.Verifier.sumcheck", "LeanVM.Protocol.Verifier.publicInputPhase",
    "LeanVM.Protocol.Verifier.keccakPhase", "LeanVM.Protocol.Verifier.verifyExecution",
    "LeanVM.Protocol.Verifier.ringSwitch", "LeanVM.Protocol.Verifier.verifyStackedOpening",
    "AnnexC.PublicStatement.holds", "AnnexC.PublicStatement.withPoint",
    "AnnexC.SignedVerifier.checkedVerifier", "AnnexC.SignedVerifier.rawExpect",
    "AnnexC.VerifierBound.verifier_budget", "AnnexC.VerifierBound.openings",
    "LeanVM.Protocol.Verifier.verifyKeccak", "LeanVM.Semantics.keccakF1600",
    "LeanVM.Protocol.KeccakGkr.RegionValid", "LeanVM.Protocol.KeccakGkr.outClaimsTrue",
    "LeanVM.Protocol.KeccakGkr.midAgree", "LeanVM.Protocol.KeccakGkr.outClaimsTrueMid",
}


def exported_dependencies(proof, required=None):
    """Audit the declarations actually serialized, including the native packed-layer proof."""
    names = {0: ""}
    found = set()
    if required is None:
        required = NATIVE_DECLARATIONS | set(TARGETS)
    with proof.open("rb") as stream:
        for line in stream:
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                part = data.get("str") or data.get("num")
                if part:
                    suffix = part["str"] if "str" in part else str(part["i"])
                    parent = names[part["pre"]]
                    names[data["in"]] = f"{parent}.{suffix}" if parent else suffix
            elif line.startswith(b'{"inductive":'):
                for decl in json.loads(line)["inductive"]["types"]:
                    name = names[decl["name"]]
                    if name in required:
                        found.add(name)
            elif line.startswith((b'{"def":', b'{"thm":', b'{"theorem":', b'{"opaque":')):
                decl = next(iter(json.loads(line).values()))
                name = names[decl["name"]]
                if name in required:
                    found.add(name)
    if found != required:
        raise ValueError(f"Native proof export is missing {sorted(required - found)}")
    return sorted(found)


def git_tree(repo, pin, dest, *paths):
    dest.mkdir(parents=True, exist_ok=True)
    with subprocess.Popen(["git", "-C", repo, "archive", pin, *paths], stdout=subprocess.PIPE) as archive:
        subprocess.run(["tar", "-xf", "-", "-C", dest], stdin=archive.stdout, check=True)
        if archive.wait():
            raise RuntimeError(f"Could not read the pinned tree {pin} from {repo}")


def prepare_round_dependency(base, extra):
    raw = (base / "prior-art/single-round-sumcheck-sz.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != ROUND_BUNDLE:
        raise ValueError("Credited single-round bound digest mismatch")
    record = json.loads(raw)
    imports = "".join(f"import {m}\n" for m in record["imports"])
    namespace = f"B_{ROUND_BUNDLE}"
    (extra / "CreditedRound.lean").write_text(
        f"{imports}namespace {namespace}\n{record['source']}\nend {namespace}\n")


def prepare_packing_weight(base, extra):
    raw = (base / "research/artifacts/annex-c-packing-weight-nonzero.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != PACKING_WEIGHT_BUNDLE:
        raise ValueError("Pinned packing-weight artifact differs from the submitted bytes")
    bundle = json.loads(raw)
    imports = "".join(f"import {m}\n" for m in bundle["imports"])
    if (base / "PackingWeight.lean").read_text() != imports + "\n" + bundle["source"]:
        raise ValueError("Packing-weight transcription differs from the portable artifact")
    (extra / "SubmittedPackingWeight.lean").write_text(
        f"{imports}namespace B_{PACKING_WEIGHT_BUNDLE}\n{bundle['source']}\nend B_{PACKING_WEIGHT_BUNDLE}\n")
    for module in ("NativePackingWeight", "PackingWeightWires"):
        shutil.copy(base / f"{module}.lean", extra)


def prepare_prover_rows(base, extra):
    row_imports = "import CreditedTail\nimport CreditedRound\nimport SubmittedPackingWeight\n"
    for path, digest, module, header in [
        ("prior-art/keccak-gkr-prover-tail.json", PROVER_TABLE_BUNDLE, "CreditedTail", ""),
        ("research/artifacts/annex-c-compressed-prover-table-survival.json",
         PACK_ROWS_BUNDLE, "SubmittedPackRows", row_imports),
    ]:
        raw = (base / path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unexpected prover-table bundle digest at {path}")
        bundle = json.loads(raw)
        imports = "".join(f"import {m}\n" for m in bundle["imports"])
        gap = "\n" if module == "SubmittedPackRows" else ""
        (extra / f"{module}.lean").write_text(
            f"{header}{imports}{gap}namespace B_{digest}\n{bundle['source']}\nend B_{digest}\n")
    shutil.copy(base / "NativeProverTableSurvival.lean", extra)


def prepare(inputs, upstream, revision, checkouts, downloads, guest=False, public_statement=False, opening=None):
    from verify import quintic_source

    if opening == "hashed-iv-bus":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="bus-prehistory")
        extra = inputs / "extra"
        for name in ('NativeIvFiber', 'NativeIvAbsorption', 'NativeIvBound', 'NativeIvRoot'):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeIvRoot\n")
        return pins

    if opening == "bus-prehistory":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="adaptive-bus-beta")
        extra = inputs / "extra"
        for name in ("NativeBusHeaderRisk", "NativeBusPrehistory"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusPrehistory\n")
        return pins

    if opening == "adaptive-bus-beta":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="bus-beta")
        extra = inputs / "extra"
        for name in ("NativeBusAdaptiveHeader", "NativeBusAdaptiveBoth"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusAdaptiveBoth\n")
        return pins

    if opening == "bus-beta":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="bus-weights")
        extra = inputs / "extra"
        for name in ("NativeBusBetaCut", "NativeBusBetaThrough"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusBetaThrough\n")
        return pins

    if opening == "bus-weights":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="observed-bus")
        extra = inputs / "extra"
        for name in ("Kernel", "Interp", "Pay", "Joint", "Concrete"):
            shutil.copy(Path(__file__).with_name("NativeBusVector" + name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusVectorConcrete\n")
        return pins

    if opening == "observed-bus":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="bus-weight")
        extra = inputs / "extra"
        shutil.copy(Path(__file__).with_name("NativeBusObservedNonce.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusObservedNonce\n")
        return pins

    if opening == "whir-search-binding":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="authenticated-root-rows")
        extra = inputs / "extra"
        for name in ['NativeWhirSearchBinding']:
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeWhirSearchBinding\n")
        return pins

    if opening == "authenticated-root-rows":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="final-log-whir")
        extra = inputs / "extra"
        for name in ['NativeGkrLeafDecode', 'NativeGkrRootLeaf', 'NativeGkrRootSeparation', 'NativeGkrRootOpening', 'NativeGkrAuthenticated']:
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrAuthenticated\n")
        return pins

    if opening == "whir-batched-keccak":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="final-log-whir")
        extra = inputs / "extra"
        for name in ['NativeGkrWhirBatch']:
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrWhirBatch\n")
        return pins

    if opening == "final-log-whir":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="merkle-word-stability")
        extra = inputs / "extra"
        for name in ['NativeGkrRootReplay', 'NativeGkrFinalWord']:
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrFinalWord\n")
        return pins

    if opening == "merkle-word-stability":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="extracted-root-whir")
        extra = inputs / "extra"
        for name in ['NativeGkrRootBoundary', 'NativeGkrRootQueries', 'NativeGkrRootVerifier']:
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrRootVerifier\n")
        return pins

    if opening == "extracted-root-whir":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="signed-whir-claim-soundness")
        extra = inputs / "extra"
        shutil.copy(Path(__file__).with_name("NativeGkrRootWord.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrRootWord\n")
        return pins

    if opening == "signed-whir-claim-soundness":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="whir-claim-soundness")
        extra = inputs / "extra"
        shutil.copy(Path(__file__).with_name("NativeGkrSignedWhir.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrSignedWhir\n")
        return pins

    if opening == "whir-claim-soundness":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="keccak-ring-binding")
        extra = inputs / "extra"
        for name in ("NativeGkrWordHistory", "NativeGkrRingPrefix", "NativeGkrWhirClaims"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrWhirClaims\n")
        return pins

    if opening == "keccak-ring-binding":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="commitment-history-candidates")
        extra = inputs / "extra"
        for name in ("NativeGkrPowMirror", "NativeGkrRingBinding"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrRingBinding\n")
        return pins

    if opening == "commitment-history-candidates":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="accepted-keccak-candidates")
        extra = inputs / "extra"
        for name in ("NativeGkrCandidates", "NativeGkrWordHistory"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrWordHistory\n")
        return pins

    if opening == "accepted-keccak-candidates":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="accepted-keccak-transcript")
        extra = inputs / "extra"
        shutil.copy(Path(__file__).with_name("NativeGkrCandidates.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrCandidates\n")
        return pins

    if opening == "accepted-keccak-transcript":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="padded-keccak-bundle")
        extra = inputs / "extra"
        for name in ("NativeGkrTableContract", "NativeGkrTableStages", "NativeGkrPostCommit", "NativeGkrSeededStages", "NativeGkrAccepted"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrAccepted\n")
        return pins

    if opening == "padded-keccak-bundle":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="padded-keccak-grinds")
        extra = inputs / "extra"
        raw = Path(__file__).with_name("annex-c-twelve-paid-grinds.json").read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != "ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64":
            raise ValueError("Twelve-grind artifact differs from its pinned SHA-256")
        bundle = json.loads(raw)
        imports = "".join(f"import {name}\n" for name in bundle["imports"])
        (extra / "SubmittedGrind.lean").write_text(
            f"{imports}\nnamespace B_{digest}\n{bundle['source']}end B_{digest}\n")
        shutil.copy(Path(__file__).with_name("NativeGkrPowMirror.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrPowMirror\n")
        return pins

    if opening == "padded-keccak-grinds":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="padded-keccak")
        extra = inputs / "extra"
        for name in ("NativeGkrPowFloor", "NativeGkrPowCharged"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrPowCharged\n")
        return pins

    if opening == "padded-keccak":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="grand-products")
        # Wire.Honest imports the genuine guest witness and its generated bytecode.
        git_tree(upstream, revision, inputs)
        subprocess.run(["cargo", "+1.100.1", "run", "--release", "--locked", "--manifest-path",
                        "scripts/guest-export/Cargo.toml", "--", "."],
                       cwd=inputs / "formal/lean_vm", check=True)
        extra = inputs / "extra"
        for name in ("NativeQueryBudget", "NativeGkrPow", "NativeGkrPowTransfer", "NativeGkrKeccak", "NativeGkrPowSound"):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrPowSound\n")
        return pins

    if opening == "grand-products":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="iv-seed-reuse")
        extra = inputs / "extra"
        for name in ("Scalar", "Transfer", "Concrete", "Bus", "Opening", "Interactive"):
            shutil.copy(Path(__file__).with_name("NativeGkr" + name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeGkrInteractive\n")
        return pins

    if opening == "iv-seed-reuse":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="hashed-iv-bus")
        extra = inputs / "extra"
        raw = Path(__file__).with_name("annex-c-bytecode-seed-reuse.json").read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != "7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f":
            raise ValueError("Bytecode IV artifact differs from its pinned SHA-256")
        bundle = json.loads(raw)
        imports = "\n".join("import " + module for module in sorted(bundle["imports"]))
        (extra / "SubmittedIvWalk.lean").write_text(imports + "\nnamespace B_" + digest + "\n" +
            bundle["source"] + "\nend B_" + digest + "\n")
        for name in ('NativeIvFreshMass', 'NativeIvRepeatLaw', 'NativeIvSeed225', 'NativeIvTightRoot'):
            shutil.copy(Path(__file__).with_name(name + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeIvTightRoot\n")
        return pins

    if opening == "bus-fiber":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="bus-weight")
        extra = inputs / "extra"
        raw = Path(__file__).with_name("annex-c-fresh-capacity-fibers.json").read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != "d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e":
            raise ValueError("Bus-fiber bundle differs from the signed PR revision")
        bundle = json.loads(raw)
        imports = "\n".join("import " + module for module in sorted(bundle["imports"]))
        (extra / "SubmittedBusFiber.lean").write_text(imports + "\nnamespace B_" + digest + "\n" +
            bundle["source"] + "\nend B_" + digest + "\n")
        shutil.copy(Path(__file__).with_name("NativeBusFiber.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusFiber\n")
        return pins

    if opening == "bus-weight":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="ood-header")
        extra = inputs / "extra"
        modules = ("NativeBusGrindFloor", "NativeBusNonceLookup", "NativeBusWalk", "NativeBusCollision",
                   "NativeBusWeight", "NativeBusRisk", "NativeBusJoint", "NativeBusConcrete")
        for module in modules:
            shutil.copy(Path(__file__).with_name(module + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeBusConcrete\n")
        return pins

    if opening == "ood-header":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="ood-interpreter")
        extra = inputs / "extra"
        for module in ("NativeOodHeader", "NativeOodExecution", "NativeOodBound", "NativeOodConcrete"):
            shutil.copy(Path(__file__).with_name(module + ".lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeOodConcrete\n")
        return pins

    if opening == "ood-interpreter":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="ood-permutation")
        extra = inputs / "extra"
        shutil.copy(Path(__file__).with_name("NativeOodInterpreter.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeOodInterpreter\n")
        return pins

    if opening == "ood-permutation":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="adaptive-occupancy")
        base = Path(__file__).parent
        extra = inputs / "extra"
        for module in ("NativeFreshOod", "NativeFreshGroup", "NativeFreshOpening", "NativeCapacityRepeat",
                       "NativeOodSampler", "NativeOodTransfer", "NativeOodCommitment"):
            shutil.copy(base / f"{module}.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeOodCommitment\n")
        return pins

    if opening == "adaptive-occupancy":
        pins = prepare(inputs, upstream, revision, checkouts, downloads, opening="row-commitment")
        base = Path(__file__).parent
        extra = inputs / "extra"
        raw = (base / "research/artifacts/annex-c-adaptive-stack-occupancy.json").read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != "024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b":
            raise ValueError("Unexpected adaptive-opening bundle digest")
        bundle = json.loads(raw)
        imports = "".join(f"import {m}\n" for m in bundle["imports"])
        (extra / "SubmittedOccupancy.lean").write_text(
            f"{imports}\nnamespace B_{digest}\n{bundle['source']}end B_{digest}\n")
        for module in ("NativeOodOccupancy", "OccupancyCommitment"):
            shutil.copy(base / f"{module}.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text("import OccupancyCommitment\n")
        return pins

    if guest or opening in {"guest-hash", "guest-packing-weight", *TRANSCRIPT_SCOPES}:
        git_tree(upstream, revision, inputs)
        cargo_env = os.environ.copy()
        if opening == "guest-packing-weight":
            cargo_env["DBG_PLACEHOLDERS"] = str(inputs / "guest-constants.txt")
        subprocess.run(["cargo", "+1.100.1", "run", "--release", "--locked", "--manifest-path",
                        "scripts/guest-export/Cargo.toml", "--", "."],
                       cwd=inputs / "formal/lean_vm", env=cargo_env, check=True)
    else:
        git_tree(upstream, revision, inputs, "formal")
    manifest = json.loads((inputs / "formal/lean_vm/lake-manifest.json").read_bytes())
    lock = {p["name"]: p for p in manifest["packages"]}
    pins = {}
    packages = PACKAGES
    if guest or opening in {"duplex-count", "derived", "consumed", "sharp", *ADAPTIVE_SCOPES, "guest-hash", *TRANSCRIPT_SCOPES, "ring-stack", "ring-fibers", "selected-stack", "whir-opening", *ROOT_SCOPES}:
        packages = packages | {"Clean": "Verified-zkEVM/clean"}
    for package, origin in packages.items():
        name = origin.split("/")[-1]
        entry = lock[package]
        url = f"https://github.com/{origin}"
        pin = entry["rev"]
        if entry["url"].removesuffix(".git") != url or not re.fullmatch("[0-9a-f]{40}", pin):
            raise ValueError(f"Unexpected dependency in the pinned manifest: {package}")
        if checkouts is None:
            repo = downloads / name
            subprocess.run(["git", "init", "-q", repo], check=True)
            subprocess.run(["git", "-C", repo, "fetch", "--depth=1", "--no-tags", url, pin], check=True)
        else:
            repo = checkouts / name
            if not repo.is_dir():
                repo = checkouts / package
        git_tree(repo, pin, inputs / name)
        pins[name] = pin
    extra = inputs / "extra"
    extra.mkdir()
    for name in ["NativeBinding.lean", "PackedEvaluation.lean", "NativeSumcheck.lean",
                 "TraceBinding.lean", "ChallengeEncoding.lean", "InteractiveBudget.lean",
                 "LayerBound.lean", "VerifierBound.lean", "SignedRounds.lean",
                 "SignedArithmetic.lean", "SignedVerifier.lean", "VerifierSubstitution.lean",
                 "HonestTable.lean", "ProverColumns.lean", "VerifierFiles.lean"]:
        shutil.copy(Path(__file__).with_name(name), extra / name)
    if guest:
        shutil.copy(Path(__file__).with_name("GuestSecurity.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import GuestSecurity\n")
    elif opening == "koala-packing":
        base = Path(__file__).parent
        for label, digest, module, header in (
            ("koala-packing-binary.json", '8ea73dbb76bf6d5bafd7c657bcb1c1d3d2566111fae1632f8c6f058d06ccf50e', "KoalaDependency", ""),
            ("koala-packing-bundle.json", '96d9408c511941fde6b3bff7a3e34611928f5c3e8ccddb6be2f33839d3a29442', "SubmittedKoalaPacking", "import KoalaDependency\n"),
        ):
            raw = (base / label).read_bytes()
            if hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError(f"Unexpected {label} digest")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / (module + ".lean")).write_text(
                header + imports + ("\n" if module == "KoalaDependency" else "") + f"namespace B_{digest}\n" + bundle["source"] + f"\nend B_{digest}\n"
            )
        shutil.copy(base / "NativeKoalaProjection.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeKoalaProjection\n")
    elif opening in {"packing-weight", "pack-separation", "weighted-pack-rounds", "pack-quadratics", "pack-survival", "prover-table-survival", "honest-schedule", "keccak-height", "layer-survival", "guest-packing-weight"}:
        base = Path(__file__).parent
        prepare_packing_weight(base, extra)
        if opening in {"pack-quadratics", "pack-survival"}:
            raw = (base / "research/artifacts/annex-c-normalized-pack-quadratics.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != PACK_QUADRATICS_BUNDLE:
                raise ValueError("Unexpected partial pack quadratic artifact digest")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / "SubmittedPackQuadratics.lean").write_text(
                f"import SubmittedPackingWeight\n{imports}namespace B_{PACK_QUADRATICS_BUNDLE}\n"
                f"{bundle['source']}\nend B_{PACK_QUADRATICS_BUNDLE}\n")
            shutil.copy(base / "NativePackQuadratics.lean", extra)
        if opening in {"prover-table-survival", "honest-schedule"}:
            prepare_round_dependency(base, extra)
            prepare_prover_rows(base, extra)
        if opening == "honest-schedule":
            raw = (base / "prior-art/id-sumcheck-soundness.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != CREDITED_SCHEDULE_BUNDLE:
                raise ValueError("Credited PR 159 schedule artifact digest changed")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            name = f"B_{CREDITED_SCHEDULE_BUNDLE}"
            (extra / "Credited159.lean").write_text(
                f"{imports}namespace {name}\n{bundle['source']}\nend {name}\n")
            for module in ("HonestSchedule", "NativeHonestSchedule"):
                shutil.copy(base / f"{module}.lean", extra)
        if opening == "pack-survival":
            prepare_round_dependency(base, extra)
            raw = (base / "research/artifacts/annex-c-normalized-pack-survival.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != PACK_SURVIVAL_BUNDLE:
                raise ValueError("Unexpected multiplicative pack soundness artifact digest")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / "SubmittedPackSurvival.lean").write_text(
                f"import CreditedRound\nimport SubmittedPackQuadratics\n{imports}namespace B_{PACK_SURVIVAL_BUNDLE}\n"
                f"{bundle['source']}\nend B_{PACK_SURVIVAL_BUNDLE}\n")
            shutil.copy(base / "NativePackSurvival.lean", extra)
        if opening == "weighted-pack-rounds":
            prepare_round_dependency(base, extra)
            raw = (base / "research/artifacts/annex-c-weighted-pack-sumcheck.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != WEIGHTED_PACK_BUNDLE:
                raise ValueError("Unexpected weighted pack sumcheck artifact digest")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / "SubmittedWeightedPack.lean").write_text(
                f"import CreditedRound\nimport SubmittedPackingWeight\n{imports}namespace B_{WEIGHTED_PACK_BUNDLE}\n"
                f"{bundle['source']}\nend B_{WEIGHTED_PACK_BUNDLE}\n")
            shutil.copy(base / "NativeWeightedPack.lean", extra)
        if opening == "pack-separation":
            raw = (base / "research/artifacts/annex-c-boolean-pack-separation.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != PACK_SEPARATION_BUNDLE:
                raise ValueError("Unexpected Boolean pack separation artifact digest")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / "SubmittedPackSeparation.lean").write_text(
                f"import SubmittedPackingWeight\n{imports}namespace B_{PACK_SEPARATION_BUNDLE}\n"
                f"{bundle['source']}\nend B_{PACK_SEPARATION_BUNDLE}\n")
            shutil.copy(base / "NativePackChallengeBinding.lean", extra)
        if opening == "guest-packing-weight":
            from check_guest_weights import check
            check(inputs, inputs / "guest-constants.txt")
            shutil.copy(base / "NativeGuestPackingWeight.lean", extra)
        if opening in {"keccak-height", "layer-survival"}:
            shutil.copy(base / "NativeKeccakHeight.lean", extra)
        if opening == "layer-survival":
            shutil.copy(base / "NativeLayerSurvival.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text(f"import {OPENING_SCOPES[opening][0]}\n")
    elif opening == "duplex-count":
        for name in ("DuplexPrimitives.lean", "DuplexRuns.lean", "NativeDuplexCount.lean"):
            shutil.copy(Path(__file__).with_name(name), extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeDuplexCount\n")
    elif opening == "ring-fibers":
        base = Path(__file__).parent
        raw = (base / "research/artifacts/annex-c-ring-fiber-count.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != RING_FIBERS_BUNDLE:
            raise ValueError("Unexpected portable ring-count proof digest")
        bundle = json.loads(raw)
        imports = "".join(f"import {m}\n" for m in bundle["imports"])
        (extra / "RingFibers.lean").write_text(imports + "\n" + bundle["source"])
        shutil.copy(base / "NativeRingFibers.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text("import NativeRingFibers\n")
    elif opening in {"middle", "consumed"}:
        base = Path(__file__).parent
        for path, digest, module, imports in [
            ("prior-art/keccak-256-padding.json", PADDING_BUNDLE, "CreditedPadding", ""),
            ("research/artifacts/annex-c-padded-lane-distance.json", MIDDLE_BUNDLE, "ProposedLane",
             "import CreditedPadding\n"),
        ]:
            raw = (base / path).read_bytes()
            if hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError(f"Unexpected proof bundle digest at {path}")
            spec = json.loads(raw)
            imports += "".join(f"import {m}\n" for m in spec["imports"])
            (extra / f"{module}.lean").write_text(
                f"{imports}namespace B_{digest}\n{spec['source']}\nend B_{digest}\n")
        for module in ("NativeMiddle", "DerivedRoundCompat"):
            shutil.copy(base / f"{module}.lean", extra)
        if opening == "consumed":
            for module in ("NativeBytes", "ConsumedRows", "StackMiddle"):
                shutil.copy(base / f"{module}.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text(f"import {OPENING_SCOPES[opening][0]}\n")
    elif opening:
        # Keep the scored artifact and the companion's stand-alone source in sync.
        base = Path(__file__).parent
        # The guest result applies the full sharp execution bound to its command semantics.
        opening_core = "sharp" if opening in {*ADAPTIVE_SCOPES, "guest-hash", "ring-stack", "selected-stack", "whir-opening", *ROOT_SCOPES} else opening
        if opening in ADAPTIVE_SCOPES:
            prepare_packing_weight(base, extra)
            for module in ("NativeKeccakHeight", "NativeLayerSurvival", "NativeAdaptiveSurvival"):
                shutil.copy(base / f"{module}.lean", extra)
        if opening in {"row-execution", "row-commitment"}:
            prepare_prover_rows(base, extra)
            for module in ("NativeRowComposition", "NativeRowExecution"):
                shutil.copy(base / f"{module}.lean", extra)
        if opening == "printed-statement":
            shutil.copy(base / "NativeAnnexCStatement.lean", extra)
        if opening in {"stack-survival", "committed-soundness", "reachable-batch", "row-commitment"}:
            shutil.copy(base / "NativeStackSurvival.lean", extra)
        if opening in TRANSCRIPT_SCOPES:
            opening_core = "derived"
            for name in ("GuestSecurity.lean", "MainDaHash.lean", "MainDaExecution.lean", "LoggedDigest.lean"):
                shutil.copy(base / name, extra)
            if opening in PERMUTATION_SCOPES:
                for name in ("AgreementStack.lean", "AgreementPermutation.lean"):
                    shutil.copy(base / name, extra)
            if opening in ROW_SCOPES:
                raw = (base / "research/artifacts/annex-c-executed-keccak-rows.json").read_bytes()
                if hashlib.sha256(raw).hexdigest() != KECCAK_ROWS_BUNDLE:
                    raise ValueError("Unexpected portable Keccak row assignment digest")
                bundle = json.loads(raw)
                imports = "".join(f"import {m}\n" for m in bundle["imports"])
                if (base / "KeccakRowAssignment.lean").read_text() != imports + "\n" + bundle["source"]:
                    raise ValueError("Keccak row assignment source differs from the submitted artifact")
                (extra / "ScoredKeccakRows.lean").write_text(
                    f"{imports}namespace B_{KECCAK_ROWS_BUNDLE}\n{bundle['source']}\nend B_{KECCAK_ROWS_BUNDLE}\n")
                for name in ("CommittedRows.lean", "NativeKeccakRowAssignment.lean"):
                    shutil.copy(base / name, extra)
            if opening in {"query-soundness", "query-budget"}:
                for name in ("NativeQueryBudget.lean", "NativeQuerySoundness.lean", "NativeQueryThreshold.lean"):
                    shutil.copy(base / name, extra)
            if opening == "extraction-budget":
                raw = (base / "research/artifacts/annex-c-extraction-query-cutoff.json").read_bytes()
                if hashlib.sha256(raw).hexdigest() != EXTRACTION_BUDGET_BUNDLE:
                    raise ValueError("Unexpected portable query cutoff digest")
                bundle = json.loads(raw)
                imports = "".join(f"import {m}\n" for m in bundle["imports"])
                if (base / "ExtractionBudget.lean").read_text() != imports + "\n" + bundle["source"]:
                    raise ValueError("Query cutoff source differs from the verified artifact")
                (extra / "ScoredExtractionBudget.lean").write_text(
                    f"{imports}namespace B_{EXTRACTION_BUDGET_BUNDLE}\n{bundle['source']}\nend B_{EXTRACTION_BUDGET_BUNDLE}\n")
                shutil.copy(base / "NativeExtractionBudget.lean", extra)
        opening_bundle = (base / "research/artifacts/annex-c-verifier-opening-trace.json").read_bytes()
        if hashlib.sha256(opening_bundle).hexdigest() != "22adc81654cde649cb1644973bea69471f8a9fd076ec826783ef7e6f5e5fd2e0":
            raise ValueError("Pinned verifier bundle digest mismatch")
        spec = json.loads(opening_bundle)
        portable = (base / "PortableVerifier.lean").read_text()
        if portable != "".join(f"import {m}\n" for m in spec["imports"]) + "\n" + spec["source"]:
            raise ValueError("Companion source differs from the submitted verifier bundle")
        prepare_round_dependency(base, extra)
        for name in ("PublicStatement", "TablePoint", "PortableVerifier", "PortableConformance",
                     "OpeningReduction", "OpeningSumcheck", "NativeOpeningSumcheck"):
            shutil.copy(base / f"{name}.lean", extra)
        if opening_core in {"trace", "tables", "chained", "derived", "sharp", "producer"}:
            shutil.copy(base / "NativeOpeningTrace.lean", extra)
        if opening_core in {"tables", "chained", "derived", "sharp", "producer"}:
            raw = (base / "research/artifacts/annex-c-folded-input-opening.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != FOLDED_BUNDLE:
                raise ValueError("Fixed-table bundle digest mismatch")
            bundle = json.loads(raw)
            source = bundle["source"]
            signed_imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / "SubmittedOpening.lean").write_text(
                f"import CreditedRound\n{signed_imports}namespace B_{FOLDED_BUNDLE}\n{source}\nend B_{FOLDED_BUNDLE}\n")
            adaptive = (base / "OpeningSumcheck.lean").read_text().split("/-!", 1)[1]
            adaptive = "/-!" + adaptive.replace("    B_" + ROUND_BUNDLE, "    _root_.B_" + ROUND_BUNDLE)
            table = (base / "OpeningTables.lean").read_text().split("/-!", 1)[1]
            if not source.endswith(adaptive + "\n/-!" + table):
                raise ValueError("Native induction or table definitions differ from the scored source")
            for name in ("OpeningTables", "SubmittedTransfer", "NativeOpeningTables"):
                shutil.copy(base / f"{name}.lean", extra)
        if opening == "producer":
            raw = (base / "prior-art/keccak-gkr-prover-slices.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != SLICES_BUNDLE:
                raise ValueError("Credited Rust slice bundle digest mismatch")
            slices = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in slices["imports"])
            (extra / "CreditedSlices.lean").write_text(
                f"{imports}namespace B_{SLICES_BUNDLE}\n{slices['source']}\nend B_{SLICES_BUNDLE}\n")
            shutil.copy(base / "ProducerSlices.lean", extra)
        if opening_core in {"chained", "derived", "sharp"}:
            for name in ("OpeningStrategy", "ChainedExecution"):
                shutil.copy(base / f"{name}.lean", extra)
        if opening_core in {"derived", "sharp"}:
            shutil.copy(base / "DerivedDigest.lean", extra)
        if opening_core == "sharp":
            for module in ("ExactZero", "SharpExecution"):
                shutil.copy(base / f"{module}.lean", extra)
        if opening in {"stack-survival", "ring-stack", "selected-stack", "whir-opening", *ROOT_SCOPES}:
            shutil.copy(base / "RingOpening.lean", extra)
        if opening in {"stack-survival", "selected-stack", "whir-opening", *ROOT_SCOPES}:
            shutil.copy(base / "CommitmentSelection.lean", extra)
        if opening in {"whir-opening", *ROOT_SCOPES}:
            shutil.copy(base / "WhirOpening.lean", extra)
        if opening in ROOT_SCOPES:
            for module in ("WhirProbability", "RootSoundness"):
                shutil.copy(base / f"{module}.lean", extra)
        if opening in {"announced-soundness", "weighted-execution", *EXTRACTED_SCOPES}:
            shutil.copy(base / "AnnouncedSoundness.lean", extra)
        if opening in {"weighted-execution", *EXTRACTED_SCOPES}:
            for module in ("WhirCharge", "WhirSchedule", "WeightedExecution"):
                shutil.copy(base / f"{module}.lean", extra)
        if opening in EXTRACTED_SCOPES:
            raw = (base / "research/artifacts/annex-c-whir-group-certificate.json").read_bytes()
            if hashlib.sha256(raw).hexdigest() != WHIR_GROUP_BUNDLE:
                raise ValueError("Unexpected portable WHIR certificate digest")
            bundle = json.loads(raw)
            imports = "".join(f"import {m}\n" for m in bundle["imports"])
            (extra / "SubmittedWhirGroup.lean").write_text(
                f"{imports}namespace B_{WHIR_GROUP_BUNDLE}\n{bundle['source']}\nend B_{WHIR_GROUP_BUNDLE}\n")
            shutil.copy(base / "NativeWhirGroupCertificate.lean", extra)
        if opening in COMMITTED_SCOPES:
            shutil.copy(base / "ExtractedCommitments.lean", extra)
        if opening in {"committed-soundness", "reachable-batch", "row-commitment"}:
            shutil.copy(base / "NativeCommittedSoundness.lean", extra)
        if opening in {"reachable-batch","row-commitment"}:
            shutil.copy(base / "NativeReachableBatch.lean", extra)
        if opening == "row-commitment":
            shutil.copy(base / "NativeRowCommitment.lean", extra)
        if opening == "guest-hash":
            shutil.copy(base / "GuestHashRows.lean", extra)
        (extra / "AnnexCCertificates.lean").write_text(f"import {OPENING_SCOPES[opening][0]}\n")
    elif public_statement:
        shutil.copy(Path(__file__).with_name("PublicStatement.lean"), extra)
        shutil.copy(Path(__file__).with_name("TablePoint.lean"), extra)
        (extra / "AnnexCCertificates.lean").write_text("import TablePoint\n")
    else:
        (extra / "AnnexCCertificates.lean").write_text(
            "import NativeSumcheck\nimport VerifierFiles\nimport ProverColumns\n")
    (extra / "CertifiedQuintic.lean").write_text(quintic_source())
    shutil.copy(__file__, inputs)
    (inputs / "mathlib-revision").write_text(lock["mathlib"]["rev"])
    return pins


def build_inside(generate_guest=False):
    from graphlib import TopologicalSorter

    src = Path("/input")
    build = Path("/tmp/build")
    build.mkdir(exist_ok=True)
    lib = Path("/opt/full-lean")
    mathlib = lib / ".lake/packages/mathlib"
    if not mathlib.is_dir():
        mathlib = lib
    revision = subprocess.check_output(
        ["git", "-c", f"safe.directory={mathlib}", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    if revision != (src / "mathlib-revision").read_text():
        raise ValueError("The verifier image and leanVM pin require different Mathlib revisions")
    installed = [lib / ".lake/build/lib/lean", *lib.glob(".lake/packages/*/.lake/build/lib/lean"),
                 Path("/opt/lean/lib/lean")]
    os.environ["LEAN_PATH"] = ":".join(str(d) for d in [build, *installed])
    formal = src / "formal"
    roots = [src / "extra", formal, formal / "lean_vm", formal / "lean_vm/cli", formal / "common", formal / "fast_fields",
             src / "clean", *(src / origin.split("/")[-1] for origin in PACKAGES.values())]
    if any((src / "extra" / name).is_file() for name in
           ("GuestHashRows.lean", "MainDaHash.lean", "NativeGuestPackingWeight.lean")):
        roots.extend((formal / "lean_da", formal / "lean_xmss"))
    sources = {}
    graph = TopologicalSorter()
    imports = re.compile(r"^(?:(?:public|meta|private) +)*import (?:all )?([^\s]+)", re.M)

    def visit(name):
        rel = Path(*name.replace("«", "").replace("»", "").split(".")).with_suffix(".lean")
        root = next((r for r in roots if (r / rel).is_file()), None)
        if root is None:
            if not any((d / rel.with_suffix(".olean")).is_file() for d in installed):
                raise ValueError(f"Missing pinned import {name}")
            return False
        if name not in sources:
            sources[name] = (root, rel)
            source = (root / rel).read_text()
            if name in {"GuestCore", "GuestCert"}:
                # These generators contain quoted Lean imports in their output templates.
                source = source.split("/-!", 1)[0]
            deps = imports.findall(source)
            graph.add(name, *(d for d in deps if visit(d)))
        return True

    if generate_guest:
        visit("GuestCore")
        visit("GuestCert")
    else:
        visit("AnnexCCertificates")
    graph.prepare()

    def compile_one(name):
        root, rel = sources[name]
        output = (build / rel).with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        opts = ["--trust=0", f"--root={root}"]
        if root == formal or root.parent == formal or root == src / "extra":
            opts += ["-DwarningAsError=true"]
        if name in {"PortableVerifier", "SubmittedOpening", "CreditedPadding", "CreditedTail"}:
            # Preserve the original bundle bytes, including redundant simp arguments.
            opts.append("-Dlinter.unusedSimpArgs=false")
        if name == "Credited159":
            # The digest-pinned 800-point predecessor uses older tactic spellings.
            opts.append("-DwarningAsError=false")
        if name == "CreditedSlices":
            # The signed #174 source uses the older name for ite_eq_left.
            opts.append("-Dlinter.deprecated=false")
        if root == formal or root.parent == formal or root.name in {"VCVio", "PolyFun", "clean"}:
            opts += ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        elif root.name == "ArkLib":
            opts.append("-DautoImplicit=false")
        subprocess.run(["lean", *opts, "-o", output, root / rel], stdout=sys.stderr, check=True)

    print(f"Compiling {len(sources)} source modules on the pinned Mathlib", file=sys.stderr, flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        running = {}
        while graph.is_active():
            for name in graph.get_ready():
                running[pool.submit(compile_one, name)] = name
            completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in completed:
                future.result()
                graph.done(running.pop(future))
    if generate_guest:
        checkout = Path("/guest")
        tool = ["lean", "--run", str(checkout / "cli/GuestCore.lean")]
        subprocess.run(tool, cwd=checkout, check=True)
        names = build / "guest-names.txt"
        with names.open("w") as stream:
            subprocess.run([*tool, "--names"], cwd=checkout, stdout=stream, check=True)
        subprocess.run(["python3", "-I", "scripts/val-names/gen.py", "--dump", names],
                       cwd=checkout, check=True)
        # Only the power table is needed by the two layer functions. Use the
        # certificate generator's own renderer and its generated-source marker.
        generator = build / "MakeGTab.lean"
        generator.write_text('import GuestCert\n#eval IO.FS.writeFile "LeanVM/Guest/Data/GTab.lean" '
                             '(LeanVM.Generated.mark GuestCert.gtabFile)\n')
        subprocess.run(["lean", "--trust=0", generator], cwd=checkout, check=True)
        return
    subprocess.run(["leanexport", (src / "export-module").read_text(), "--",
                    *json.loads((src / "export-targets").read_text()),
                    *json.loads((src / "export-primitives").read_text())], check=True)


def main():
    from verify import AXIOMS, IMAGE, PIN, PRIMITIVES, check_challenge, check_export, check_packing, check_parameters, docker

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="leanVM checkout containing the bounty revision")
    parser.add_argument("--revision", default=PIN, help="full leanVM commit to check (default: the I-D pin)")
    parser.add_argument("--package-checkouts", type=Path,
                        help="use local pinned dependency checkouts instead of fetching them")
    parser.add_argument("--receipt", type=Path, help="save a JSON receipt after all six kernels accept")
    parser.add_argument("--export-dir", type=Path,
                        help="keep the exact proof and kernel configuration in a new directory for rechecking")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--guest-security", nargs="?", const="all", choices=GUEST_SCOPES,
                       help="regenerate the deployed guest and select the security theorems to export")
    scope.add_argument("--public-statement", action="store_true",
                       help="check the Annex C equations and padded-digest bound on the actual table transcript")
    scope.add_argument("--opening", choices=OPENING_SCOPES,
                       help="check the adaptive opening bound, its native specialization, native transcript, or full execution")
    args = parser.parse_args()
    image = IMAGE
    if args.opening in {"koala-packing", "whir-search-binding", "authenticated-root-rows", "whir-batched-keccak", "final-log-whir", "merkle-word-stability", "extracted-root-whir", "signed-whir-claim-soundness", "whir-claim-soundness", "keccak-ring-binding", "commitment-history-candidates", "accepted-keccak-candidates", "accepted-keccak-transcript", "padded-keccak-bundle", "padded-keccak-grinds", "padded-keccak", "grand-products", "iv-seed-reuse", "hashed-iv-bus", "bus-prehistory", "adaptive-bus-beta", "bus-beta", "bus-weights", "observed-bus", "bus-fiber", "bus-weight", "ood-header", "ood-interpreter", "ood-permutation", "adaptive-occupancy", "row-commitment", "row-execution", "weighted-pack-rounds", "pack-quadratics", "pack-survival", "prover-table-survival", "honest-schedule", "printed-statement", "committed-soundness", "reachable-batch", "query-soundness", "duplex-count", "query-budget"}:
        image = "ghcr.io/muncleuscles/open-math-full-lean-v7@sha256:feaf5a3f5b15b1828c6f096632a4b1bc97c04e12048f99a5459d85b3af2b6a10"
    if not re.fullmatch(r"[0-9a-f]{40}", args.revision):
        parser.error("--revision requires a full lowercase 40-character Git commit")

    def upstream(path):
        return subprocess.check_output(["git", "-C", args.upstream, "show", f"{args.revision}:{path}"])

    source_hashes = check_parameters(upstream)
    if args.opening in {"whir-search-binding", "authenticated-root-rows", "whir-batched-keccak", "final-log-whir", "merkle-word-stability", "extracted-root-whir", "signed-whir-claim-soundness", "whir-claim-soundness", "keccak-ring-binding", "commitment-history-candidates", "accepted-keccak-candidates", "accepted-keccak-transcript", "padded-keccak-bundle", "padded-keccak-grinds", "padded-keccak", "grand-products", "iv-seed-reuse", "hashed-iv-bus", "bus-prehistory", "adaptive-bus-beta", "bus-beta", "bus-weights", "observed-bus", "bus-fiber", "bus-weight"}:
        for path in ("formal/Statement/Verifier/Bus.lean", "formal/Statement/Verifier/Layout.lean",
                     "formal/Statement/LeanVmVerifier.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Complete/BusLayout.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"ood-permutation", "ood-interpreter", "ood-header", "bus-weight", "whir-search-binding", "authenticated-root-rows", "whir-batched-keccak", "final-log-whir", "merkle-word-stability", "extracted-root-whir", "signed-whir-claim-soundness", "whir-claim-soundness", "keccak-ring-binding", "commitment-history-candidates", "accepted-keccak-candidates", "accepted-keccak-transcript", "padded-keccak-bundle", "padded-keccak-grinds", "padded-keccak", "grand-products", "iv-seed-reuse", "hashed-iv-bus", "bus-prehistory", "adaptive-bus-beta", "bus-beta", "bus-weights", "observed-bus", "bus-fiber"}:
        for path in ("formal/Statement/RandomPermutation.lean", "formal/Statement/Verifier/Transcript.lean",
                     "formal/common/Common/Sponge.lean", "formal/lean_vm/LeanVM/Protocol/Compile/Rom/Encoding.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"adaptive-occupancy", "ood-permutation", "ood-interpreter", "ood-header", "bus-weight", "whir-search-binding", "authenticated-root-rows", "whir-batched-keccak", "final-log-whir", "merkle-word-stability", "extracted-root-whir", "signed-whir-claim-soundness", "whir-claim-soundness", "keccak-ring-binding", "commitment-history-candidates", "accepted-keccak-candidates", "accepted-keccak-transcript", "padded-keccak-bundle", "padded-keccak-grinds", "padded-keccak", "grand-products", "iv-seed-reuse", "hashed-iv-bus", "bus-prehistory", "adaptive-bus-beta", "bus-beta", "bus-weights", "observed-bus", "bus-fiber"}:
        for path in ("formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/OodBind.lean",
                     "formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean",
                     "formal/Statement/Verifier/Lib.lean", "formal/Statement/Verifier/Keccak.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening == "duplex-count":
        for path in ("crates/verifier/src/keccak.rs", "crates/verifier/src/transcript.rs",
                     "formal/Statement/Verifier/Transcript.lean", "formal/Statement/Verifier/Keccak.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Sound/SkelDecode.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"honest-schedule", "row-execution", "row-commitment"}:
        for path in ("formal/Statement/Verifier/Bus.lean", "formal/Statement/Verifier/Keccak.lean",
                     "formal/Statement/Verifier/Layout.lean", "formal/lean_vm/LeanVM/Protocol/Keccak/LayerSum.lean",
                     "crates/stable_prover/keccak_gkr/src/table.rs", "crates/stable_prover/keccak_gkr/src/layer.rs"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"query-soundness", "query-budget"}:
        for path in ("formal/Statement/Verifier/Transcript.lean", "formal/Statement/Verifier/Bus.lean",
                     "formal/Statement/Verifier/Keccak.lean", "formal/Statement/LeanVmVerifier.lean",
                     "formal/lean_vm/LeanVM/Protocol/Verifier/Cost.lean",
                     "formal/lean_vm/LeanVM/Protocol/Compile/Cost.lean",
                     "formal/lean_vm/LeanVM/Protocol/LeanVMSoundAS.lean",
                     "formal/lean_vm/LeanVM/Protocol/Rpm/Cost.lean",
                     "formal/lean_vm/LeanVM/Protocol/LeanVMRpm.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"whir-search-binding", "authenticated-root-rows", "whir-batched-keccak", "final-log-whir", "merkle-word-stability", "extracted-root-whir", "signed-whir-claim-soundness", "whir-claim-soundness", "keccak-ring-binding", "commitment-history-candidates", "accepted-keccak-candidates", "accepted-keccak-transcript", "padded-keccak-bundle", "padded-keccak-grinds", "padded-keccak", "grand-products", "iv-seed-reuse", "hashed-iv-bus", "bus-prehistory", "adaptive-bus-beta", "bus-beta", "bus-weights", "observed-bus", "bus-fiber", "bus-weight", "ood-header", "ood-interpreter", "ood-permutation", "adaptive-occupancy","reachable-batch","row-commitment"}:
        for path in ("formal/lean_vm/LeanVM/Protocol/Verifier/Claims.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Sound/Returns.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/KeccakBridge.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in COMMITTED_SCOPES:
        for path in ("formal/lean_vm/LeanVM/Protocol/Compile/Rom/History.lean",
                     "formal/lean_vm/LeanVM/Protocol/Compile/Rom/Extract.lean",
                     "formal/lean_vm/LeanVM/Protocol/RunWithHash.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in PERMUTATION_SCOPES:
        for path in ("formal/Statement/LeanVm.lean",
                     "formal/lean_vm/LeanVM/Protocol/KnowledgeSoundness.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Sound/AgreementExtractor.lean",
                     "formal/lean_vm/LeanVM/Protocol/LeanVMSoundAS.lean",
                     "formal/lean_vm/LeanVM/Protocol/LeanVMRpmAS.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in ROW_SCOPES:
        for path in ("Arithmetization/Soundness/Rows", "Arithmetization/Soundness/StateWalk",
                     "Arithmetization/Soundness/BytecodeChannel", "Arithmetization/Tables/Keccak",
                     "Protocol/LeanIsa/Sound"):
            path = f"formal/lean_vm/LeanVM/{path}.lean"
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"keccak-height", "layer-survival", *ADAPTIVE_SCOPES}:
        for path in ("crates/verifier/src/layout.rs", "crates/verifier/src/lib.rs",
                     "formal/Statement/Verifier/Layout.lean", "formal/Statement/Verifier/Lib.lean",
                     "formal/lean_vm/LeanVM/Facts/Layout.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/LayoutSizes.lean",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Complete/Sizes.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in ADAPTIVE_SCOPES:
        for path in ("crates/verifier/src/bus.rs", "formal/Statement/Keccak.lean",
                     "formal/Statement/Verifier/Keccak.lean", "doc/leanvm/body/c-keccak-gkr.tex",
                     "formal/lean_vm/LeanVM/Protocol/EndToEnd/Complete/TableMath.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening == "extraction-budget":
        for path in ("Protocol/Errors", "Protocol/Verifier/Cost"):
            path = f"formal/lean_vm/LeanVM/{path}.lean"
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    da_visits = args.guest_security in {"da-visits", "da-extractor"}
    if da_visits or args.opening in TRANSCRIPT_SCOPES:
        for path in ("guests/lean_ethereum.py", "crates/zkdsl_compiler/src/lower/builtins.rs",
                     "formal/Statement/LeanIsa.lean", "formal/Statement/LeanVmGuest.lean",
                     "formal/lean_vm/LeanVM/Guest/Value/KeccakSponge.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening == "guest-hash":
        for path in ("crates/zkdsl_compiler/src/lower/builtins.rs", "formal/lean_vm/LeanVM/Guest/Ref/Keccak.lean",
                     "formal/lean_vm/LeanVM/Guest/Value/KeccakSponge.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening in {"stack-survival", "ring-stack", "ring-fibers", "selected-stack", "whir-opening", *ROOT_SCOPES}:
        for path in ("crates/verifier/src/ring_switch.rs", "crates/verifier/src/lib.rs",
                     "formal/Statement/Verifier/Lib.lean", "formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/RingFidelity.lean"):
            source_hashes[path] = hashlib.sha256(upstream(path)).hexdigest()
    if args.opening == "producer":
        for path, digest in PRODUCER_SOURCES.items():
            if hashlib.sha256(upstream(path)).hexdigest() != digest:
                raise ValueError(f"Stable prover source differs from the checked revision: {path}")
        source_hashes.update(PRODUCER_SOURCES)
    check_packing(upstream)
    check_challenge(upstream)
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        inputs = tmp / "inputs"
        downloads = tmp / "downloads"
        downloads.mkdir()
        guest = args.guest_security is not None
        pins = prepare(inputs, args.upstream, args.revision, args.package_checkouts, downloads, guest,
                       args.public_statement, args.opening)
        targets, audited = GUEST_SCOPES[args.guest_security] if guest else (TARGETS, NATIVE_DECLARATIONS)
        if args.public_statement:
            targets, audited = PUBLIC_TARGETS, PUBLIC_DECLARATIONS
        export_module = "GuestSecurity" if guest and args.guest_security != "all" else "AnnexCCertificates"
        if da_visits:
            for name in ("MainDaHash.lean", "MainDaExecution.lean"):
                shutil.copy(Path(__file__).with_name(name), inputs / "extra" / name)
            export_module = "MainDaExecution"
            (inputs / "extra/AnnexCCertificates.lean").write_text("import MainDaExecution\n")
        if args.opening:
            export_module, targets, audited = OPENING_SCOPES[args.opening]
        (inputs / "export-module").write_text(export_module)
        (inputs / "export-targets").write_text(json.dumps(targets))
        (inputs / "export-primitives").write_text(json.dumps(PRIMITIVES + AXIOMS))
        export = args.export_dir.resolve() if args.export_dir else tmp / "export"
        export.mkdir()
        proof = export / "proof.ndjson"
        build_dir = None
        if guest or args.opening in {"ood-interpreter", "ood-permutation", "adaptive-occupancy", "guest-packing-weight", "derived", "consumed", "sharp", *ADAPTIVE_SCOPES, "guest-hash", *TRANSCRIPT_SCOPES, "ring-stack", "ring-fibers", "selected-stack", "whir-opening", *ROOT_SCOPES}:
            build_dir = tmp / "build"
            build_dir.mkdir()
        if args.opening == "guest-packing-weight":
            guest_root = inputs / "formal/lean_vm"
            docker(inputs, ["python3", "/input/verify_native.py", "--generate-guest-core"],
                   build_dir=build_dir, limits=["-v", f"{guest_root}:/guest"])
        with proof.open("wb") as stream:
            docker(inputs, ["python3", "/input/verify_native.py", "--in-image"], build_dir=build_dir, stdout=stream, image=image)
        declarations = exported_dependencies(proof, audited | set(targets))
        with proof.open("rb") as stream:
            sha = hashlib.file_digest(stream, "sha256").hexdigest()
        print(f"Exported {proof.stat().st_size} bytes, SHA-256 {sha}", flush=True)
        large_export = (guest and args.guest_security != "estimate") or args.opening in {
            "guest-packing-weight", "adaptive-occupancy", "ood-permutation", "whir-search-binding", "authenticated-root-rows", "whir-batched-keccak", "final-log-whir", "merkle-word-stability", "extracted-root-whir", "signed-whir-claim-soundness", "whir-claim-soundness", "keccak-ring-binding", "commitment-history-candidates", "accepted-keccak-candidates", "accepted-keccak-transcript", "padded-keccak-bundle", "padded-keccak-grinds", "padded-keccak", "grand-products", "iv-seed-reuse", "hashed-iv-bus", "bus-prehistory", "adaptive-bus-beta", "bus-beta", "bus-weights", "observed-bus", "bus-fiber", "bus-weight", "ood-header", "ood-interpreter",
            *COMMITTED_SCOPES, *TRANSCRIPT_SCOPES}
        passed = check_export(export, image=image, large_guest=large_export,
                              serial_con_ron=args.public_statement or args.opening in {"packing-weight", "keccak-height", "layer-survival", "execution", "chained", "derived", "consumed", "sharp", *ADAPTIVE_SCOPES, "guest-hash", "ring-stack", "ring-fibers", "selected-stack", "whir-opening", *ROOT_SCOPES})
        receipt = {"verification": "local independent kernels", "upstream_commit": args.revision, "image": image,
                   "mathlib": (inputs / "mathlib-revision").read_text(), "dependency_revisions": pins,
                   "verifier_source_sha256": source_hashes,
                   "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                     for p in sorted((inputs / "extra").glob("*.lean"))},
                   "theorems": targets, "checked_declarations": declarations,
                   "permitted_axioms": AXIOMS, "export_bytes": proof.stat().st_size,
                   "export_sha256": sha, "passed_kernels": passed}
        if guest or args.opening in TRANSCRIPT_SCOPES:
            data = inputs / "formal/Statement/Data"
            receipt["generated_guest_sources_sha256"] = {
                p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(data.glob("*.lean"))}
        if args.opening == "guest-packing-weight":
            generated = inputs / "formal/lean_vm/LeanVM/Guest"
            receipt["generated_guest_sources_sha256"] = {
                path.relative_to(inputs).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in [inputs / "guest-constants.txt", generated / "Data/Source.lean",
                             generated / "Data/Core.lean", generated / "Data/Names.lean", generated / "Data/GTab.lean",
                             generated / "Data/ValNames/keccak_layer__L.lean",
                             generated / "Pack/P36/Core.lean", generated / "Pack/P55/Core.lean"]}
        if args.opening == "guest-hash":
            path = "formal/lean_vm/LeanVM/Guest/Data/Consts.lean"
            receipt["generated_guest_sources_sha256"] = {path: hashlib.sha256((inputs / path).read_bytes()).hexdigest()}
        if args.receipt:
            with tempfile.NamedTemporaryFile("w", dir=args.receipt.parent, delete=False) as receipt_file:
                json.dump(receipt, receipt_file, indent=2)
                receipt_file.write("\n")
            os.replace(receipt_file.name, args.receipt)
        print(f"Verified the pinned native GKR certificate, export SHA-256 {sha}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--in-image"]:
        build_inside()
    elif sys.argv[1:] == ["--generate-guest-core"]:
        build_inside(generate_guest=True)
    else:
        main()
