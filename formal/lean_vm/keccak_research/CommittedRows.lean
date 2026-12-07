import AgreementPermutation
import LeanVM.Protocol.LeanIsa.Sound

/-! At the bounty revision the executed table has 92 columns. The canonical
Keccak region also contains unused rows up to a power of two. This connects
the rows of the actual AIR witness, in order, to that region. -/
namespace AnnexC.CommittedRows

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash

def typedRow (r : KeccakRow K) : Trace.Row := (laneState r.inLanes,laneState r.outLanes)

def rawAt (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (x : Fin (s.rows 5)) : Array K :=
  Array.ofFn ((leanIsaInstance prog s).row q (opIdx 5) (Fin.castLE (s.rows_le 5) x))

theorem raw_table (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (hs : s.Admissible prog) :
    keccakRows (witnessOf prog s q) = List.ofFn (rawAt prog s q) := by
  rw [keccakRows,witnessOf_table]
  exact opTableOf_table prog s q (hs.rows_le_size 5)

set_option maxHeartbeats 1200000 in
theorem table (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (hs : s.Admissible prog) :
    (keccakRows (witnessOf prog s q)).map (fun r => typedRow (keccakRowAt (witnessOf prog s q) r)) =
      List.ofFn (fun x : Fin (s.rows 5) =>
        DerivedDigest.stackRow prog s (fromI prog s q) (Fin.castLE (s.rows_le 5) x)) := by
  have hop : keccakRows (witnessOf prog s q) = opcodeRows prog s q 5 := by
    rw [keccakRows,witnessOf_table]
    exact opTableOf_table prog s q (hs.rows_le_size 5)
  rw [hop,opcodeRows,List.map_ofFn]
  apply congrArg List.ofFn
  funext x
  let j := Fin.castLE (s.rows_le 5) x
  let raw := Array.ofFn ((leanIsaInstance prog s).row q (opIdx 5) j)
  let row := keccakRowAt (witnessOf prog s q) raw
  have width : (92 : Nat) ≤ (shape prog s).width (opIdx 5) := width_keccak.ge
  have hin (l : Fin 25) : row.inLanes l = ((leanIsaInstance prog s).column q (inCol l)).values.get j := by
    change (keccakRowAt _ raw).lin[l] = _
    rw [keccakRowAt_lin,getElem?_pos _ _ (by dsimp only [raw]; rw [Array.size_ofFn]; omega),Option.getD_some]
    dsimp only [raw]
    rw [Array.getElem_ofFn]
    rfl
  have hout (l : Fin 25) : row.outLanes l = ((leanIsaInstance prog s).column q (outCol l)).values.get j := by
    change (keccakRowAt _ raw).lout[l] = _
    rw [keccakRowAt_lout,getElem?_pos _ _ (by dsimp only [raw]; rw [Array.size_ofFn]; omega),Option.getD_some]
    dsimp only [raw]
    rw [Array.getElem_ofFn]
    rfl
  change typedRow row = DerivedDigest.stackRow prog s (fromI prog s q) j
  simp only [typedRow,DerivedDigest.stackRow,toI_fromI,Prod.mk.injEq]
  constructor
  · simp only [KeccakRegion.state,Nat.zero_add]
    exact congrArg laneState (funext fun l => (hin l).trans (column_inCol prog s q l j))
  · apply Vector.ext
    intro i hi
    simp only [laneState,Vector.getElem_ofFn]
    rw [hout]
    rw [Vector.getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; exact j.isLt), Option.getD_some]
    rfl

/-- Every executed instruction has a row in the same witness whose authenticated
bytecode coordinates are its actual decoded instruction. The choice of row
records works for the entire execution. -/
def records {prog : LeanIsaProgram} {κ : Nat}
    (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)) (t : Execution prog) : Prop :=
  ∃ f, OpRecs w f ∧ ∀ (j : Nat) (r : Registers K) (ins : LeanIsaInstruction),
    j < t.stepCount → run prog t.memory j Registers.initial = some r →
    prog.fetch r.pc = some ins → ∃ p ∈ opPairs w, (f p).src = r ∧ (f p).e = busEntry ins ∧
      run prog t.memory (j+1) Registers.initial = some (f p).next

theorem records_of_satisfied {prog : LeanIsaProgram} {input : PublicInput} {κ : Nat}
    {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)} {t : Execution prog}
    (satisfied : SatisfiedBy prog input w) (rep : AssignmentRepresents w t)
    (valid : ValidExecution prog input t) : records w t := by
  have e : imageOf w.data = ⟨t.logMemorySize,t.memory⟩ := by
    apply image_sigma_eq rep.κ_eq
    intro i
    exact rep.image_eq _ _
  obtain ⟨f,hf,n,hn,walk⟩ := exists_walk satisfied
  rw [e] at hn walk
  obtain rfl : n = t.stepCount := Halting.run_final_unique hn valid.2
  refine ⟨f,hf,?_⟩
  intro j r ins hj visit fetch
  obtain ⟨p,hp,src,next⟩ := walk j hj
  have eq : (f p).src = r := Option.some.inj (src.symm.trans visit)
  obtain ⟨k,pc,entry⟩ := opRecs_bc_sound satisfied.toB hf hp
  have eqpc : r.pc = addressOfIndex k := (congrArg Registers.pc eq.symm).trans pc
  rw [eqpc,LeanIsaProgram.fetch_gpow] at fetch
  exact ⟨p,hp,eq,entry.trans (congrArg busEntry (Option.some.inj fetch)),next⟩


private def tag (xs : List (String × Array K)) : K := (xs.getD 2 default).2.getD 2 0

private def opcodeAt : Fin 6 → Opcode := ![.xor,.mulNative,.setConstant,.deref,.jump,.keccak]

private theorem table_tag {prog : LeanIsaProgram} {κ : Nat}
    (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)) (j : Fin 6) (env : Environment K) :
    tag (rowSends (opTable w j).component env) = (opcodeAt j).busCode := by
  rw [LeanIsa.opTable,tableAt_component]
  fin_cases j
  · change tag (rowSends (Arithmetization.opcodeComponent xorTable) env) = Opcode.xor.busCode
    rw [rowSends_mk,xor_sends_gen _ env _ _ rfl]
    rfl
  · change tag (rowSends (Arithmetization.opcodeComponent mulTable) env) = Opcode.mulNative.busCode
    rw [rowSends_mk,mul_sends_gen _ env _ _ rfl]
    rfl
  · change tag (rowSends (Arithmetization.opcodeComponent setTable) env) = Opcode.setConstant.busCode
    rw [rowSends_mk,set_sends_gen _ env _ _ rfl]
    rfl
  · change tag (rowSends (Arithmetization.opcodeComponent derefTable) env) = Opcode.deref.busCode
    rw [rowSends_mk,deref_sends_gen _ env _ _ rfl]
    rfl
  · change tag (rowSends (Arithmetization.opcodeComponent jumpTable) env) = Opcode.jump.busCode
    rw [rowSends_mk,jump_sends_gen _ env _ _ rfl _ rfl]
    rfl
  · change tag (rowSends (Arithmetization.opcodeComponent keccakTable) env) = Opcode.keccak.busCode
    rw [rowSends_mk,keccak_sends_gen _ env _ _ rfl]
    rfl

/-- A decoded Keccak instruction in one of the authenticated records actually
occurs in table five. This determines the concrete raw row, independently of
whether unrelated instructions have the same register transition. -/
theorem keccak_table_of_entry {prog : LeanIsaProgram} {κ : Nat}
    {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)} {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w)
    (code : (f p).e[0] = Opcode.keccak.busCode) : p.1 = opTable w 5 ∧ p.2 ∈ keccakRows w := by
  obtain ⟨tab,raw⟩ := mem_opPairs hp
  obtain ⟨j,hj,hjtab⟩ := mem_take_six tab
  let i : Fin 6 := ⟨j,hj⟩
  have ht : opTable w i = p.1 := hjtab
  have tags := table_tag w i (p.1.environment p.2)
  rw [ht,(hf p hp).1] at tags
  change (f p).e[0] = _ at tags
  have eq : opcodeAt i = .keccak := by
    have := congrArg opcode? (tags.symm.trans code)
    simpa only [opcode?_code,Option.some.injEq] using this
  have index : i = 5 := by revert eq; generalize i = z; fin_cases z <;> decide
  rw [index] at ht
  exact ⟨ht.symm,by rw [← ht] at raw; exact raw⟩

private def srcOf (xs : List (String × Array K)) : Registers K :=
  let a := (xs.getD 0 default).2
  ⟨a.getD 0 0,a.getD 1 0⟩

set_option maxHeartbeats 1800000 in
/-- In the actual Keccak table the authenticated bytecode entry decodes the
operands and both layouts of the typed row. Its lanes are bound to the memory
image represented by the same witness. -/
theorem bindings {prog : LeanIsaProgram} {input : PublicInput} {κ : Nat}
    {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)} {f : Air.Flat.Table K × Array K → RowRec}
    (sat : SatisfiedBy prog input w) (hf : OpRecs w f) {p : Air.Flat.Table K × Array K}
    (hp : p ∈ opPairs w) (code : (f p).e[0] = Opcode.keccak.busCode) :
    let r := keccakRowAt w p.2
    r.pc = (f p).pc ∧ r.fp = (f p).fp ∧ ∃ i o oc,
      (f p).e = busEntry (.keccak r.oms r.otail r.ob8 r.ocap r.oout i o oc) ∧
      KeccakBindings (imageOf w.data).2 r i o oc := by
  have ht := (keccak_table_of_entry hf hp code).1
  obtain ⟨hmem,hr⟩ := mem_opPairs hp
  have mem := List.mem_of_mem_take hmem
  let env := p.1.environment p.2
  let C := Arithmetization.opcodeComponent keccakTable
  have hc : p.1.component = C := by rw [ht,LeanIsa.opTable,tableAt_component]; rfl
  have ha := p.1.circuitAssumptions_of_assumptions (assumptions_of_keccakRowsValid sat.keccak_valid _ mem) _ hr
  have cons := sat.constraints _ mem _ hr
  have guar := opRecs_guarantees sat.toB hf hp
  rw [hc] at ha cons guar
  have sem := (Air.Flat.Component.weakSoundness ha cons guar).1
  let r := C.rowInput env
  have ref : KeccakRefines (imageOf env.data).2 r (C.rowOutput env) := sem
  obtain ⟨i,o,oc,⟨b₁,b₂,b₃,b₄⟩,bound,-⟩ := ref
  have data : p.1.data = w.data := environment_data mem p.2
  have he : env = Environment.fromArray p.2 w.data := by
    dsimp only [env,Air.Flat.Table.environment]
    rw [data]
  have row : r = keccakRowAt w p.2 := by change valueFromOffset KeccakRow 0 env = _; rw [he]; rfl
  have sends := (hf p hp).1
  change rowSends p.1.component env = _ at sends
  rw [hc,rowSends_mk,keccak_sends_gen _ env _ r (eval_varFromOffset_valueFromOffset ..)] at sends
  have src := congrArg srcOf sends
  change (⟨r.pc,r.fp⟩ : Registers K) = (f p).src at src
  have msg := congrArg (fun xs : List (String × Array K) => (xs.getD 2 default).2) sends
  have eqMsg : bcMsgOfTriple (r.pc,r.rbc,(keccakRecOf r).e) =
      bcMsgOfTriple ((f p).pc,(f p).rbc,(f p).e) := msg
  have en := congrArg (fun x : K × K × Vector K 13 => x.2.2) (bcMsgOfTriple_injective eqMsg)
  change (keccakRecOf r).e = (f p).e at en
  dsimp only
  rw [← row]
  refine ⟨congrArg Registers.pc src,congrArg Registers.fp src,i,o,oc,?_,?_⟩
  · rw [← en]
    simp [keccakRecOf,busEntry,b₁,b₂,b₃,b₄,KeccakRow.oms]
  · rw [show env.data = w.data from environment_data mem p.2] at bound
    exact bound

/-- Every executed KECCAK in the represented computation occurs at an executed
index of the committed stack's table. The indexed in/out pair is the raw AIR
row's pair, and the instruction's actual addresses and output-width flag bind
that pair to the memory of the very same execution. -/
def covers {prog : LeanIsaProgram} (s : Sizes) (q : Column (leanIsaμ prog s))
    (t : Execution prog) : Prop :=
  ∀ (j : Nat) (reg : Registers K) (om : Fin 4 → K) (tail b cap out : K)
      (i o : Bool) (oc : KeccakOutputCells), j < t.stepCount →
    run prog t.memory j Registers.initial = some reg →
    prog.fetch reg.pc = some (.keccak om tail b cap out i o oc) →
    ∃ x : Fin (s.rows 5),
      let r := keccakRowAt (witnessOf prog s q) (rawAt prog s q x)
      typedRow r = DerivedDigest.stackRow prog s (fromI prog s q) (Fin.castLE (s.rows_le 5) x) ∧
      r.pc = reg.pc ∧ r.fp = reg.fp ∧ r.oms = om ∧ r.otail = tail ∧ r.ob8 = b ∧
      r.ocap = cap ∧ r.oout = out ∧ KeccakBindings t.memory r i o oc

theorem covers_of_m3 {prog : LeanIsaProgram} {input : PublicInput} {s : Sizes}
    {q : Column (leanIsaμ prog s)} {t : Execution prog} (hs : s.Admissible prog)
    (hm : M3Holds (leanIsaInstance prog s) input q)
    (rep : AssignmentRepresents (witnessOf prog s q) t) (valid : ValidExecution prog input t) :
    covers s q t := by
  let w := witnessOf prog s q
  have sat := satisfiedBy_witnessOf prog s q hs hm
  obtain ⟨f,hf,rows⟩ := records_of_satisfied sat rep valid
  intro j reg om tail b cap out i o oc hj visit fetch
  obtain ⟨p,hp,src,bc,-⟩ := rows _ _ _ hj visit fetch
  have code : (f p).e[0] = Opcode.keccak.busCode := by rw [bc]; rfl
  obtain ⟨_,raw⟩ := keccak_table_of_entry hf hp code
  obtain ⟨pc,fp,i',o',oc',entry,bound⟩ := bindings sat hf hp code
  have instr := entry_injective (entry.symm.trans bc)
  have image : imageOf w.data = ⟨t.logMemorySize,t.memory⟩ := by
    apply image_sigma_eq rep.κ_eq
    intro a
    exact rep.image_eq _ _
  change KeccakBindings (imageOf w.data).2 _ _ _ _ at bound
  rw [image] at bound
  rw [raw_table prog s q hs,List.mem_ofFn] at raw
  obtain ⟨x,raw⟩ := raw
  have tab := table prog s q hs
  rw [raw_table prog s q hs,List.map_ofFn,List.ofFn_inj] at tab
  have lanes := congrFun tab x
  obtain ⟨args,t₁,t₂,t₃,t₄,rfl,rfl,rfl⟩ := LeanIsaInstruction.keccak.inj instr
  refine ⟨x,lanes,?_⟩
  rw [raw]
  exact ⟨pc.trans (congrArg Registers.pc src),fp.trans (congrArg Registers.fp src),
    args,t₁,t₂,t₃,t₄,bound⟩

open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params AgreementStack OracleComp OracleSpec
open scoped ENNReal

/-- In a single acceptance event, keep the same selected stack, production
execution, padded digest condition, and the typed row and memory bindings of
every KECCAK instruction that execution actually reaches. -/
def lacksRows (z : ExperimentOutcome) : Prop :=
  z.accepted ∧ ¬ ∃ (x : Selection) (s : Sizes) (q : Column (leanIsaμ z.program s))
      (t : Execution z.program), transcriptSelection newtonNearDecoder z.program z.input
        (permutationQueries z.transcript) z.proof = some x ∧
      x.stack ∈ Candidates x.layout.stackLog x.rate (thr0Of x.layout.stackLog x.rate) x.word ∧
      s.Admissible z.program ∧ (∃ h : x.layout = verifierLayout z.program s,
        q = toI z.program s (h ▸ x.stack)) ∧ M3Holds (leanIsaInstance z.program s) z.input q ∧
      ¬ DerivedDigest.wrongReplay z.program s (fromI z.program s q) ∧
      execution z.program z.input x = some t ∧
      transcriptExtractor z.program z.input z.transcript z.proof = some t ∧
      AssignmentRepresents (witnessOf z.program s q) t ∧ ValidExecution z.program z.input t ∧
      covers s q t ∧ (z.program = Guest.guestProgram → MainDaHash.BindsVisits t)

theorem absent_of_lacks {z : ExperimentOutcome} (bad : lacksRows z) : AgreementStack.absent z := by
  refine ⟨bad.1,?_⟩
  rintro ⟨x,sel,⟨near,s,hs,h,q,hq,m3,rows,t,run,rep,valid,da⟩,t',run',prod⟩
  obtain rfl : t = t' := Option.some.inj (run.symm.trans run')
  exact bad.2 ⟨x,s,q,_,sel,near,hs,⟨h,hq⟩,m3,rows,run,prod,rep,valid,covers_of_m3 hs m3 rep valid,da⟩

theorem signed_bound (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[lacksRows z] ≤ knowledgeSoundnessBound Q :=
  (prEvent_mono _ _ _ (fun _ => absent_of_lacks)).trans (AgreementStack.signed_bound A Q budget)

theorem signed_105 (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) (limit : Q ≤ 1032191) :
    Pr{let z ← Substitution.experiment A}[lacksRows z] ≤ ((2 : ℝ≥0∞)⁻¹)^105 :=
  (prEvent_mono _ _ _ (fun _ => absent_of_lacks)).trans (AgreementStack.signed_105 A Q budget limit)

end AnnexC.CommittedRows
