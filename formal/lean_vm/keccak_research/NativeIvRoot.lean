import NativeIvBound
import Common.ByteArray
namespace AnnexC.IvHash
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.BusBeta AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open AnnexC.BusAdaptiveHeader AnnexC.HeaderRisk
open AnnexC.BusPrehistory
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- The version tag and the actual little-endian program encoding fit the hash budget for every typed program. -/
theorem whole_blocks (prog : LeanIsaProgram) : (ivData (bytecodeWords prog)).length / KeccakHash.rate ≤ 2^30 := by
  have bytes (code : List K) : (code.flatMap K.toBytes).length = 8*code.length := by
    induction code with
    | nil => rfl
    | cons w ws ih =>
      have size : w.toBytes.length = 8 := by simp [K.toBytes,wordBytes]
      simp only [List.flatMap_cons,List.length_append,size,ih,List.length_cons]
      omega
  have tag : versionTag.length = 9 := by
    rw [versionTag,String.length_toList_toUTF8]
    decide
  have cap : prog.logSize ≤ 30 := prog.logSize_le
  have count : 2^(prog.logSize+4) ≤ 2^34 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [ivData,List.length_append,tag,bytes,length_bytecodeWords,KeccakHash.rate]
  omega

noncomputable def bytecodeStage (code : List K) (d : Digest256) (a b : Four) (lo hi : E)
    (rest : List E) (os : List (List Opening)) := do
  let seed ← spongeSeedWith perm code d
  Compile.run perm (rootStage code) ⟨⟨seed,[],none⟩,a.words++b.words++lo::hi::rest,os,[]⟩

theorem bytecode_stage_eq (code : List K) (d : Digest256) (a b : Four) (lo hi : E)
    (rest : List E) (os : List (List Opening)) :
    bytecodeStage code d a b lo hi rest os = (fiatShamirIvWith perm code >>=
      fun iv => seededStage code iv d a b lo hi rest os) := by
  simp only [bytecodeStage,spongeSeedWith,seededStage,bind_assoc]

theorem from_program (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (a b : Four) (lo hi : E) (firstNonce : KeccakState → Edges → E) (busNonce : List E → KeccakState → Edges → E)
    (rest : List E) (os : List (List Opening)) (rootShape : Nat × Nat)
    (hashes : Bytes → Option Digest256) (S : Strategy)
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S
      (rootHistory a b lo hi rootShape hashes))
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog s,rate))
    (valid : commitShapeOf (verifierLayout prog s).stackLog rate = some rootShape) :
    let l := verifierLayout prog s
    let d := publicInputDigest input
    let h := rootHistory a b lo hi rootShape hashes
    let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    mean ((bytecodeStage (bytecodeWords prog) d a b lo hi rest os).run []) (fun p =>
      p.1.elim 0 fun r =>
        let nonce := firstNonce r.2.sponge.state p.2
        mean ((Compile.run perm (prefixProgram r.1.1.stackLog) {r.2 with stream:=nonce::r.2.stream}).run p.2)
          (vectorPay l rate d S h busNonce bad)) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 + (2:ℝ≥0∞)⁻¹ ^ 140 := by
  dsimp only
  rw [bytecode_stage_eq,StateT.run_bind,mean_seq]
  apply from_hashed_bytecode prog s ha rate n adm height input a b lo hi firstNonce busNonce rest os rootShape
    hashes S words sizes valid [] rfl
  have blocks := whole_blocks prog
  simp only [List.length_nil,Nat.zero_add]
  omega
end AnnexC.IvHash
