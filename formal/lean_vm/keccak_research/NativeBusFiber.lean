import SubmittedBusFiber
import NativeBusRisk
namespace AnnexC.BusFiberBridge
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier AnnexC.BusFloor AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod
open OracleComp OracleSpec MeasureTheory Finset
open scoped ENNReal
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
local notation "Pover" => B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.overwrite
local notation "Phits" => B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.hits
local notation "Pcap" => B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.Rom.capOf
local notation "Peligible" => B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.eligible

def busRate (u : KeccakState) (a b : E) (i : Fin 16) : UInt64 := (busInput u a b)[i.val]'(by omega)

theorem bus_eq (u : KeccakState) (a b : E) : Pover u (busRate u a b) = busInput u a b := by
  apply Vector.ext
  intro i hi
  by_cases rate : i < 16 <;> simp [B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.overwrite,busRate,busInput,duplexInput,rate,B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.Keccak.lane,Keccak.lane]

private theorem cached_input {A : Type} [DecidableEq A] (log : List (A × A)) (x : A)
    (cached : Common.forwardLookup log x ≠ none) : x ∈ log.map Prod.fst := by
  induction log with
  | nil => exact False.elim (cached rfl)
  | cons e l ih =>
    by_cases same : e.1 = x
    · simp [same]
    · have h : Common.forwardLookup l x ≠ none := by simpa [Common.forwardLookup,same] using cached
      exact List.mem_cons_of_mem _ (ih h)

private theorem same_ratio (a d₁ d₂ : Finset KeccakState) (N : Nat) (b d : Finset KeccakState)
    (ha : a = b) (h₁ : d₁ = d) (h₂ : d₂ = d) (le : (b.card:ℝ≥0∞) / d.card ≤ (N:ℝ≥0∞) / d.card) :
    (a.card:ℝ≥0∞) / d₁.card ≤ (N:ℝ≥0∞) / d₂.card := by rwa [ha,h₁,h₂]

set_option linter.constructorNameAsVariable false in
/-- Fresh draw followed by the pinned bus overwrite. Duplicate capacities and
already assigned outputs in eligible fibers reduce the numerator separately. -/
theorem fresh_bus_probability (log : Edges) (x : KeccakState) (answer nonce : KeccakState → E)
    (fresh : Common.forwardLookup log x = none) (room : ∃ y : KeccakState, y ∉ log.map Prod.snd) :
    let keys := (x :: log.map Prod.fst).toFinset
    let used := (log.map Prod.snd).toFinset
    let eligible := univ.filter (fun u : KeccakState => Rom.capOf u ∈ keys.image Rom.capOf)
    Pr{let p ← (perm x).run log}[Common.forwardLookup p.2 (busInput p.1 (answer p.1) (nonce p.1)) ≠ none] ≤
      (((2^1024 * (keys.image Rom.capOf).card - (eligible ∩ used).card : Nat):ℝ≥0∞) /
      ((univ.filter (fun y : KeccakState => y ∉ log.map Prod.snd)).card:ℝ≥0∞)) := by
  classical
  intro keys used eligible
  let r := fun u => busRate u (answer u) (nonce u)
  have cap := B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.adaptive_fresh_count keys used r
  let proposed := fun u => busInput u (answer u) (nonce u)
  have sub : (univ.filter (fun u : KeccakState => u ∉ log.map Prod.snd ∧
      Common.forwardLookup ((x,u)::log) (proposed u) ≠ none)) ⊆ Phits keys used r := by
    intro u hu
    simp only [mem_filter,mem_univ,true_and] at hu
    simp only [B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.hits,mem_filter,mem_sdiff,mem_univ,true_and,r,bus_eq]
    exact ⟨by simpa [used] using hu.1, by simpa [keys] using cached_input ((x,u)::log) (proposed u) hu.2⟩
  have run : (perm x).run log = (fun u => (u,(x,u)::log)) <$> Common.uniformAvoiding (log.map Prod.snd) := by
    simp only [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,fresh]
  rw [run,prEvent_map,Common.prEvent_uniformAvoiding room]
  let event := univ.filter (fun u : KeccakState => u ∉ log.map Prod.snd ∧ Common.forwardLookup ((x,u)::log) (proposed u) ≠ none)
  have count : event.card ≤ 2^1024 * (keys.image Pcap).card - (Peligible keys ∩ used).card :=
    Nat.le_sub_of_add_le ((Nat.add_le_add_right (card_le_card sub) _).trans cap)
  have capacities : Pcap = Rom.capOf := rfl
  have sameEligible : Peligible keys = eligible := by
    ext u
    simp only [B_d5dc381bf7f839156e9c11756dcf9d55f24264636e713955d1f40935f3c1463e.AnnexC.BusCache.eligible, eligible, mem_filter, mem_univ, true_and,capacities]
  rw [sameEligible,capacities] at count
  have ratio : (event.card : ℝ≥0∞) / _ ≤ (((2^1024 * (keys.image Rom.capOf).card - (eligible ∩ used).card : Nat):ℝ≥0∞) / _) :=  ENNReal.div_le_div_right (Nat.cast_le.mpr count : (event.card : ℝ≥0∞) ≤ _) (((univ.filter (fun y : KeccakState => y ∉ log.map Prod.snd)).card):ℝ≥0∞)
  refine same_ratio _ _ _ _ event (univ.filter (fun y : KeccakState => y ∉ log.map Prod.snd)) ?_ ?_ ?_ ratio
  all_goals ext u; simp [event,proposed]

end AnnexC.BusFiberBridge
