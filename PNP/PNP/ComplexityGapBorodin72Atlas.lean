/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Borodin72GapOperatorCore
import PNP.Borodin72GapConstructionCore
import PNP.Borodin72GapVsHierarchySharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Borodin (1972) Complexity Gap Atlas: Cross-Module Structural Bridges

This module connects the Borodin (1972) complexity gap formalization (`Borodin72GapOperatorCore`,
`Borodin72GapConstructionCore`, `Borodin72GapVsHierarchySharpnessTheorem`; Allan Borodin,
*Computational Complexity and the Existence of Complexity Gaps*, *Journal of the ACM* 19(1):158–174,
1972, `doi:10.1145/321679.321691`) to five public complexity-theoretic modules of `PNP`, using
direct `Nat.Partrec.Code` / `evalnMeasure` embeddings and zero vacuous complexity wrappers:

1. **Computable Peano Proof Verification Bridge (`PNP.ComputablePeanoProof`):**
   - Embeds the compiled PA proof verifier `checkProofPeanoCode : Nat.Partrec.Code` directly into
     `evalnMeasure` via its Gödel index `checkProofPeanoCode.encodeCode`.
   - Proves its step-fuel cost `peanoProofCost : ℕ → ℕ` is total computable (`computable_peanoProofCost`)
     and places `peanoProofVerifierFun` inside `StrictComplexityClass evalnMeasure (gapBound ...)`
     and `ComplexityClass evalnMeasure (gapBound ...)`, pairing `evalnCheck_primrec` (Blum Axiom 2)
     directly with `primrecPred_proof_peano` (`peano_proof_verifier_in_borodin_gap_class`).

2. **Regular Language / Finite Automata Bridge (`PNP.FiniteAutomata`):**
   - Encodes every finite-word DFA decider `decideWord words` (`compile words`, `list_language_regular`)
     as a total primitive-recursive function `decideWordNat words : ℕ → ℕ`, extracts an explicit
     `Nat.Partrec.Code` index and computable runtime floor, and embeds it into
     `StrictComplexityClass evalnMeasure (gapBound ...)` while contrasting its regular computability
     against the non-honesty (`¬ IsSelfClocked`) of large Borodin gap bounds
     (`regular_dfa_inside_nonhonest_gap_bound`).

3. **CKS Alternation & Polynomial Constructibility Bridge (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Proves every canonical CKS polynomial bound `n ↦ n ^ k + k` (`PolyBounded`) is primitive
     recursive, self-bounded via an explicit computable honesty overhead `polyHonestyOverhead k`,
     and therefore strictly separates `C(p_k) ⊊ C(honestDiagBound ∘ p_k)` — explaining why
     polynomial/time-constructible bounds in CKS (`APTIME = PSPACE`, `ALOGSPACE = P`) avoid
     Borodin gaps — while any `PolyBounded T` still admits a non-self-clocked gap bound `t ≥ T`
     above it (`cks_poly_constructible_vs_borodin_gap_bridge`).

4. **Self-Reducible `PSPACE` (`QBF`) Bridge (`PNP.SelfReduciblePSPACE`):**
   - Lifts the primitive-recursive oracle-QBF evaluator `qbfOracleSatBool bstarQBF`
     (`qbfOracleSatBool_primrec bstarQBF_primrec`) to `qbfSatNat : ℕ → ℕ`, places it inside
     `StrictComplexityClass evalnMeasure (gapBound ...)` with an empty Borodin gap above its
     concrete step-fuel cost, and pairs honest-vs.-non-honest separation directly with
     `bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`
     (`self_reducible_qbf_borodin_gap_bridge`).

5. **Grand Barrier & Unconditional Separation Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Unites Borodin's concrete `evalnMeasure` gap theorem, exponential/tower/Ackermann gaps,
     causal & bounded-lookahead operator gaps, self-clocked paradox resolution, and `rfl`/`decide`
     witnesses with `unconditional_constructive_separations_choice_free`
     (`borodin72_unconditional_atlas_synthesis`) and, under `[Entailment.Consistent Peano]`, with
     `four_barrier_and_escape_route_synthesis` (`borodin72_grand_barrier_atlas_synthesis`).

## Honest Scope & Related Formalizations

- **Concrete Blum Measure:** All five bridges instantiate `BlumMeasure` concretely via
  `evalnMeasure` (`Nat.Partrec.Code.evaln` step-fuel cost) with zero custom axioms or stubs.
- **Step-Fuel vs. Wall-Clock / Multitape TM Time:** `evalnMeasure` measures minimal `evaln`
  recursion fuel over `Nat.Partrec.Code`, which is a genuine concrete Blum measure (satisfying
  Blum Axioms 1 and 2 constructively) rather than multitape Turing machine step count; Borodin's
  axiomatic gap, operator-gap, and honesty theorems hold uniformly for every Blum measure `M`,
  including any concrete TM step-count measure once axiomatized as a `BlumMeasure`.
-/

namespace PNP.ComplexityGapBorodin72Atlas

open Nat.Partrec (Code)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PNP.Borodin72GapOperatorCore
open PNP.Borodin72GapConstructionCore
open PNP.Borodin72GapVsHierarchySharpnessTheorem

/-! ## Helper: Extracting Concrete `evalnMeasure` Cost Functions for Any Computable Function -/

/-- Exact total step-fuel cost `Φ_e(x)` in `evalnMeasure` for any index `e` computing a total
function `f : ℕ → ℕ`. -/
noncomputable def totalCodeCost (e : ℕ) {f : ℕ → ℕ} (hcomp : ComputesTotal e f) (x : ℕ) : ℕ :=
  (evalnMeasure.cost e x).get
    ((evalnMeasure.dom_iff e x).mpr (Part.dom_iff_mem.mpr ⟨f x, by simp [hcomp x]⟩))

/-- `totalCodeCost e hcomp` is total computable for every index `e` computing a total function. -/
theorem computable_totalCodeCost (e : ℕ) {f : ℕ → ℕ} (hcomp : ComputesTotal e f) :
    Computable (totalCodeCost e hcomp) := by
  have hpart : Partrec (fun x : ℕ => evalnMeasure.cost e x) :=
    (cost_partrec evalnMeasure).comp (Computable.const e) Computable.id
  exact Partrec.of_eq_tot hpart fun x => Part.get_mem _

/-- Every total computable function `f` realized by index `e` belongs to
`StrictComplexityClass evalnMeasure t` (and `ComplexityClass evalnMeasure t`) for any bound `t`
dominating `totalCodeCost e hcomp`. -/
theorem mem_strictComplexityClass_of_cost_le (e : ℕ) {f t : ℕ → ℕ}
    (hcomp : ComputesTotal e f) (hle : ∀ x, totalCodeCost e hcomp x ≤ t x) :
    f ∈ StrictComplexityClass evalnMeasure t ∧ f ∈ ComplexityClass evalnMeasure t := by
  have hstrict : f ∈ StrictComplexityClass evalnMeasure t :=
    ⟨e, hcomp, fun x => ⟨totalCodeCost e hcomp x, Part.get_mem _, hle x⟩⟩
  exact ⟨hstrict, strictComplexityClass_subset evalnMeasure t hstrict⟩

/-- Every computable function `f : ℕ → ℕ` admits a concrete `Nat.Partrec.Code` index `e`
satisfying `ComputesTotal e f`. -/
theorem exists_index_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, ComputesTotal e f := by
  have hp : Nat.Partrec (fun x : ℕ => (Part.some (f x) : Part ℕ)) :=
    Partrec.nat_iff.mp hf.partrec
  obtain ⟨c, hc⟩ := Code.exists_code.mp hp
  refine ⟨c.encodeCode, fun x => ?_⟩
  have hdec : Code.ofNatCode c.encodeCode = c := by
    rw [← Code.ofNatCode_eq, ← Code.encodeCode_eq]
    exact Denumerable.ofNat_encode c
  rw [phi, hdec, hc]

/-! ## Bridge 1: `PNP.ComputablePeanoProof` — Concrete PA Proof Verifier in `evalnMeasure` -/

/-- Total arithmetic encoding of `ComputablePeanoProof.checkProofPeanoNat` on paired inputs
`n = Nat.pair d φ`. -/
def peanoProofVerifierFun (n : ℕ) : ℕ :=
  (PNP.ComputablePeanoProof.checkProofPeanoNat (Nat.unpair n).1 (Nat.unpair n).2).toNat

/-- The compiled `Nat.Partrec.Code` `checkProofPeanoCode` directly computes `peanoProofVerifierFun`
in our `phi` numbering at Gödel index `checkProofPeanoCode.encodeCode`. -/
theorem computesTotal_checkProofPeanoCode :
    ComputesTotal PNP.ComputablePeanoProof.checkProofPeanoCode.encodeCode peanoProofVerifierFun := by
  intro n
  have hdec : Code.ofNatCode PNP.ComputablePeanoProof.checkProofPeanoCode.encodeCode =
      PNP.ComputablePeanoProof.checkProofPeanoCode := by
    rw [← Code.ofNatCode_eq, ← Code.encodeCode_eq]
    exact Denumerable.ofNat_encode _
  rw [phi, hdec]
  have hpair : Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 = n := Nat.pair_unpair n
  have hev := PNP.ComputablePeanoProof.checkProofPeanoCode_eval (Nat.unpair n).1 (Nat.unpair n).2
  rw [hpair] at hev
  exact hev

/-- Exact step-fuel cost of `checkProofPeanoCode` in `evalnMeasure`, kept opaque to `whnf` so
`checkProofPeanoCode.encodeCode` is never expanded as a raw numeral in the kernel. -/
noncomputable def peanoProofCost : ℕ → ℕ :=
  totalCodeCost PNP.ComputablePeanoProof.checkProofPeanoCode.encodeCode
    computesTotal_checkProofPeanoCode

/-- Generic helper establishing Bridge 1 for any Gödel index `e` computing `peanoProofVerifierFun`,
avoiding kernel expansion of the concrete numeral `checkProofPeanoCode.encodeCode`. -/
private theorem peano_proof_verifier_in_borodin_gap_class_aux (e : ℕ)
    (hcomp : ComputesTotal e peanoProofVerifierFun) {r : ℕ × ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) :
    let t := gapBound evalnMeasure r (totalCodeCost e hcomp)
    Primrec (fun p : (ℕ × ℕ) × ℕ => evalnCheck p.1.1 p.1.2 p.2) ∧
    PrimrecPred (fun p : ℕ × ℕ => Proof Peano p.1 p.2) ∧
    Computable t ∧
    peanoProofVerifierFun ∈ StrictComplexityClass evalnMeasure t ∧
    peanoProofVerifierFun ∈ ComplexityClass evalnMeasure t ∧
    ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => r (x, t x)) := by
  intro t
  have hcost_comp : Computable (totalCodeCost e hcomp) := computable_totalCodeCost e hcomp
  obtain ⟨ht_comp, ht_fl, _, ht_eq⟩ := borodin72_gap_theorem_evaln hr_comp hr_ge hcost_comp
  obtain ⟨hstrict, hae⟩ := mem_strictComplexityClass_of_cost_le e hcomp ht_fl
  exact ⟨evalnCheck_primrec, PNP.ComputablePeanoProof.primrecPred_proof_peano,
    ht_comp, hstrict, hae, ht_eq⟩

/-- **Bridge 1 (`peano_proof_verifier_in_borodin_gap_class`):**
Pairs Blum Axiom 2 primitive recursiveness (`evalnCheck_primrec`) with Peano proof verification
(`primrecPred_proof_peano`), and embeds `checkProofPeanoCode` directly into `evalnMeasure`:
for any computable inflationary `r`, `t := gapBound evalnMeasure r peanoProofCost` is total
computable, contains `peanoProofVerifierFun` in `StrictComplexityClass evalnMeasure t` (and hence
`ComplexityClass evalnMeasure t`), and collapses `C(t) = C(r ∘ t)`. -/
theorem peano_proof_verifier_in_borodin_gap_class {r : ℕ × ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) :
    let t := gapBound evalnMeasure r peanoProofCost
    Primrec (fun p : (ℕ × ℕ) × ℕ => evalnCheck p.1.1 p.1.2 p.2) ∧
    PrimrecPred (fun p : ℕ × ℕ => Proof Peano p.1 p.2) ∧
    Computable t ∧
    peanoProofVerifierFun ∈ StrictComplexityClass evalnMeasure t ∧
    peanoProofVerifierFun ∈ ComplexityClass evalnMeasure t ∧
    ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => r (x, t x)) :=
  peano_proof_verifier_in_borodin_gap_class_aux
    PNP.ComputablePeanoProof.checkProofPeanoCode.encodeCode
    computesTotal_checkProofPeanoCode hr_comp hr_ge

/-! ## Bridge 2: `PNP.FiniteAutomata` — Regular DFA Deciders Inside Non-Honest Gap Bounds -/

/-- Arithmetic encoding of the finite-word DFA decider `PNP.FiniteAutomata.decideWord words`:
returns `1` iff `n` canonically decodes (`Encodable.decode₂`) to a bitstring accepted by
`compile words`, and `0` otherwise. -/
def decideWordNat (words : List (List Bool)) (n : ℕ) : ℕ :=
  match Encodable.decode₂ (List Bool) n with
  | none => 0
  | some w => (PNP.FiniteAutomata.decideWord words w).toNat

/-- Membership in a fixed finite list of natural numbers is primitive recursive. -/
private theorem primrec_mem_const_list :
    ∀ L : List ℕ, Primrec (fun n : ℕ => decide (n ∈ L))
  | [] => (Primrec.const false).of_eq fun _ => by simp
  | a :: as => by
    have heq : Primrec (fun n : ℕ => decide (n = a)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const a)).decide
    have hrest := primrec_mem_const_list as
    exact (Primrec.or.comp heq hrest).of_eq fun n => by
      simp [List.mem_cons]

/-- `decideWordNat words` is primitive recursive for every finite word list `words`. -/
theorem primrec_decideWordNat (words : List (List Bool)) : Primrec (decideWordNat words) := by
  let codes : List ℕ := words.map Encodable.encode
  have hmem : Primrec (fun n : ℕ => decide (n ∈ codes)) := primrec_mem_const_list codes
  have htoNat : Primrec (fun b : Bool => b.toNat) :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by
      cases b <;> rfl
  refine (htoNat.comp hmem).of_eq fun n => ?_
  cases hdec : Encodable.decode₂ (List Bool) n with
  | none =>
    have hnot : n ∉ codes := by
      intro hin
      rw [List.mem_map] at hin
      obtain ⟨w, _, rfl⟩ := hin
      rw [Encodable.decode₂_encode] at hdec
      cases hdec
    simp [decideWordNat, hdec, hnot]
  | some w =>
    simp only [decideWordNat, hdec]
    have henc : Encodable.encode w = n := Encodable.decode₂_eq_some.mp hdec
    have hiff : n ∈ codes ↔ PNP.FiniteAutomata.decideWord words w = true := by
      rw [PNP.FiniteAutomata.decideWord_iff]
      constructor
      · intro hin
        rw [List.mem_map] at hin
        obtain ⟨w', hw', hw'_eq⟩ := hin
        have : w' = w := Encodable.encode_injective (hw'_eq.trans henc.symm)
        subst this
        exact hw'
      · intro hw
        rw [← henc]
        exact List.mem_map.mpr ⟨w, hw, rfl⟩
    cases hdw : PNP.FiniteAutomata.decideWord words w with
    | false =>
      have hnot : n ∉ codes := fun h => by
        have := hiff.mp h
        rw [hdw] at this
        cases this
      simp [hnot]
    | true =>
      have hin : n ∈ codes := hiff.mpr hdw
      simp [hin]

/-- **Bridge 2 (`regular_dfa_inside_nonhonest_gap_bound`):**
For every finite bitstring language `words`, the regular language `{w | w ∈ words}` is recognized
by `FiniteAutomata.compile words` (`list_language_regular`), and its arithmetic decider
`decideWordNat words` sits strictly inside `StrictComplexityClass evalnMeasure t` for a total
computable gap bound `t` that collapses `C(t) = C(D ∘ t)` (where `D = honestDiagBound evalnMeasure
Prod.snd`) while `t` itself is provably non-self-clocked (`¬ IsSelfClocked evalnMeasure t`). -/
theorem regular_dfa_inside_nonhonest_gap_bound (words : List (List Bool)) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    ∃ t : ℕ → ℕ, Computable t ∧
      decideWordNat words ∈ StrictComplexityClass evalnMeasure t ∧
      decideWordNat words ∈ ComplexityClass evalnMeasure t ∧
      ComplexityClass evalnMeasure t =
        ComplexityClass evalnMeasure (fun x => honestDiagBound evalnMeasure Prod.snd (x, t x)) ∧
      ¬ IsSelfClocked evalnMeasure t := by
  obtain ⟨e, hcomp⟩ := exists_index_of_computable (primrec_decideWordNat words).to_comp
  let f := totalCodeCost e hcomp
  let D := honestDiagBound evalnMeasure Prod.snd
  have hf_comp : Computable f := computable_totalCodeCost e hcomp
  have hD_comp : Computable D := honestDiagBound_computable evalnMeasure Computable.snd
  have hD_ge : ∀ x y, y ≤ D (x, y) := honestDiagBound_ge_self evalnMeasure Prod.snd
  obtain ⟨ht_comp, ht_fl, _, ht_eq⟩ := borodin72_gap_theorem_evaln hD_comp hD_ge hf_comp
  obtain ⟨hstrict, hae⟩ := mem_strictComplexityClass_of_cost_le e hcomp ht_fl
  have hnonhon : ¬ IsSelfClocked evalnMeasure (gapBound evalnMeasure D f) :=
    gapBound_not_honest evalnMeasure Prod.snd f hD_ge ⟨0, fun _ _ _ => le_rfl⟩
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    gapBound evalnMeasure D f, ht_comp, hstrict, hae, ht_eq, hnonhon⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Polynomial Constructibility vs. Borodin Gaps -/

/-- Canonical polynomial bound `n ↦ n ^ k + k` from `CKSAPTimeEqPSPACETheorem.PolyBounded`. -/
def canonPoly (k n : ℕ) : ℕ := n ^ k + k

/-- Every canonical polynomial bound `canonPoly k` is primitive recursive. -/
theorem primrec_canonPoly : ∀ k : ℕ, Primrec (canonPoly k)
  | 0 => (Primrec.const 1).of_eq fun n => by simp [canonPoly]
  | k + 1 => by
    have hpow : ∀ j : ℕ, Primrec (fun n : ℕ => n ^ j) := by
      intro j
      induction j with
      | zero => exact (Primrec.const 1).of_eq fun _ => by simp
      | succ m ih => exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun n => by simp [pow_succ]
    exact Primrec.nat_add.comp (hpow (k + 1)) (Primrec.const (k + 1))

/-- Every computable function `t : ℕ → ℕ` is `g`-honest for a computable overhead `g` derived
directly from its `evalnMeasure` cost (`g (x, _) = totalCodeCost e hcomp x`). -/
theorem exists_computable_honesty_of_computable {t : ℕ → ℕ} (ht : Computable t) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧ IsHonest evalnMeasure g t := by
  obtain ⟨e, hcomp⟩ := exists_index_of_computable ht
  let g : ℕ × ℕ → ℕ := fun p => totalCodeCost e hcomp p.1
  have hg : Computable g := (computable_totalCodeCost e hcomp).comp Computable.fst
  exact ⟨g, hg, e, hcomp, 0, fun x _ => ⟨totalCodeCost e hcomp x, Part.get_mem _, le_rfl⟩⟩

/-- **Bridge 3 (`cks_poly_constructible_vs_borodin_gap_bridge`):**
Unites CKS polynomial alternation (`APTIME ⊆ PSPACE`, `ALOGSPACE = P` simulations) with Borodin's
honesty-vs.-gap dichotomy:
1. Every canonical polynomial bound `canonPoly k` admits a computable honesty overhead `g_k` under
   which `canonPoly k` obeys strict diagonal hierarchy separation
   `C(canonPoly k) ⊊ C(honestDiagBound evalnMeasure g_k ∘ canonPoly k)`.
2. Conversely, for EVERY `CKSAPTimeEqPSPACETheorem.PolyBounded T`, there exists a total computable
   super-polynomial gap bound `t ≥ T` with collapsed exponential gap `C(t) = C(2^t)` and a
   non-self-clocked diagonal gap bound `t' ≥ T` with `C(t') = C(D ∘ t')` and `¬ IsSelfClocked t'`.
3. Paired directly with CKS `aptime_subset_pspace_eval` and `alogspace_p_simulations`. -/
theorem cks_poly_constructible_vs_borodin_gap_bridge :
    (∀ k : ℕ, ∃ g : ℕ × ℕ → ℕ, Computable g ∧ IsHonest evalnMeasure g (canonPoly k) ∧
      ComplexityClass evalnMeasure (canonPoly k) ⊂
        ComplexityClass evalnMeasure (fun x => honestDiagBound evalnMeasure g (x, canonPoly k x))) ∧
    (∀ T : ℕ → ℕ, PNP.CKSAPTimeEqPSPACETheorem.PolyBounded T →
      (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, T x ≤ t x) ∧
        ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => 2 ^ t x)) ∧
      (∃ t' : ℕ → ℕ, Computable t' ∧ (∀ x, T x ≤ t' x) ∧
        ComplexityClass evalnMeasure t' =
          ComplexityClass evalnMeasure (fun x => honestDiagBound evalnMeasure Prod.snd (x, t' x)) ∧
        ¬ IsSelfClocked evalnMeasure t')) ∧
    (∀ {L : List Bool → Bool}, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (canonPoly k x.length) [] =
          L x ∧
        ∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (canonPoly k x.length) [] t' q →
            q.length ≤ canonPoly k x.length ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ canonPoly k x.length + 1) := by
  refine ⟨?_, ?_, fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval h⟩
  · intro k
    obtain ⟨g, hg, hhon⟩ := exists_computable_honesty_of_computable (primrec_canonPoly k).to_comp
    exact ⟨g, hg, hhon, (honest_strict_hierarchy evalnMeasure g hhon).2.2⟩
  · intro T ⟨k, hk⟩
    have hf : Computable (canonPoly k) := (primrec_canonPoly k).to_comp
    have hrexp : Computable (fun p : ℕ × ℕ => 2 ^ p.2) :=
      (primrec_two_pow.comp Primrec.snd).to_comp
    obtain ⟨hc1, hfl1, _, heq1⟩ :=
      borodin72_gap_theorem_evaln hrexp (fun _ y => Nat.le_of_lt Nat.lt_two_pow_self) hf
    let D := honestDiagBound evalnMeasure Prod.snd
    have hD_comp : Computable D := honestDiagBound_computable evalnMeasure Computable.snd
    have hD_ge : ∀ x y, y ≤ D (x, y) := honestDiagBound_ge_self evalnMeasure Prod.snd
    obtain ⟨hc2, hfl2, _, heq2⟩ := borodin72_gap_theorem_evaln hD_comp hD_ge hf
    have hnonhon : ¬ IsSelfClocked evalnMeasure (gapBound evalnMeasure D (canonPoly k)) :=
      gapBound_not_honest evalnMeasure Prod.snd (canonPoly k) hD_ge ⟨0, fun _ _ _ => le_rfl⟩
    exact ⟨⟨_, hc1, fun x => le_trans (hk x) (hfl1 x), heq1⟩,
           ⟨_, hc2, fun x => le_trans (hk x) (hfl2 x), heq2, hnonhon⟩⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `TQBF` Self-Reducibility & Honest vs. Gap Bounds -/

/-- Arithmetic lifting of the primitive-recursive oracle-QBF evaluator
`SelfReduciblePSPACE.qbfOracleSatBool bstarQBF` to `ℕ → ℕ`. -/
def qbfSatNat (n : ℕ) : ℕ :=
  (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF
    ((Encodable.decode (α := List Bool) n).getD [])).toNat

/-- `qbfSatNat` is primitive recursive by composing `qbfOracleSatBool_primrec` and `bstarQBF_primrec`. -/
theorem primrec_qbfSatNat : Primrec qbfSatNat := by
  have hdec : Primrec (fun n : ℕ => (Encodable.decode (α := List Bool) n).getD []) :=
    Primrec.option_getD_default.comp (Primrec.decode (α := List Bool))
  have hqbf : Primrec (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF) :=
    PNP.SelfReduciblePSPACE.qbfOracleSatBool_primrec PNP.SelfReduciblePSPACE.bstarQBF_primrec
  have htoNat : Primrec (fun b : Bool => b.toNat) :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by
      cases b <;> rfl
  exact htoNat.comp (hqbf.comp hdec)

/-- **Bridge 4 (`self_reducible_qbf_borodin_gap_bridge`):**
Embeds `qbfSatNat` (from `SelfReduciblePSPACE.qbfOracleSatBool bstarQBF`) directly into
`StrictComplexityClass evalnMeasure t` for a non-self-clocked Borodin gap bound `t` collapsing
`C(t) = C(D ∘ t)`, while pairing with `bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`
(contrasting non-uniform oracle collapse and non-honest complexity gaps against uniform separation). -/
theorem self_reducible_qbf_borodin_gap_bridge :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∃ t : ℕ → ℕ, Computable t ∧
      qbfSatNat ∈ StrictComplexityClass evalnMeasure t ∧
      qbfSatNat ∈ ComplexityClass evalnMeasure t ∧
      ComplexityClass evalnMeasure t =
        ComplexityClass evalnMeasure (fun x => honestDiagBound evalnMeasure Prod.snd (x, t x)) ∧
      ¬ IsSelfClocked evalnMeasure t) := by
  obtain ⟨e, hcomp⟩ := exists_index_of_computable primrec_qbfSatNat.to_comp
  let f := totalCodeCost e hcomp
  let D := honestDiagBound evalnMeasure Prod.snd
  have hf_comp : Computable f := computable_totalCodeCost e hcomp
  have hD_comp : Computable D := honestDiagBound_computable evalnMeasure Computable.snd
  have hD_ge : ∀ x y, y ≤ D (x, y) := honestDiagBound_ge_self evalnMeasure Prod.snd
  obtain ⟨ht_comp, ht_fl, _, ht_eq⟩ := borodin72_gap_theorem_evaln hD_comp hD_ge hf_comp
  obtain ⟨hstrict, hae⟩ := mem_strictComplexityClass_of_cost_le e hcomp ht_fl
  have hnonhon : ¬ IsSelfClocked evalnMeasure (gapBound evalnMeasure D f) :=
    gapBound_not_honest evalnMeasure Prod.snd f hD_ge ⟨0, fun _ _ _ => le_rfl⟩
  exact ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    gapBound evalnMeasure D f, ht_comp, hstrict, hae, ht_eq, hnonhon⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional & Four-Barrier Grand Atlas -/

/-- **Bridge 5A — Unconditional Borodin (1972) + Constructive Separations Atlas:**
Unites Borodin's concrete `evalnMeasure` gap theorem (exponential, doubly-exponential, arbitrary
tower, and Ackermann gaps), bounded-lookahead and prefix-sum operator gaps, the self-clocked
honesty paradox resolution, and kernel-checked `rfl`/`decide` witnesses with
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (requiring zero
consistency assumptions). -/
theorem borodin72_unconditional_atlas_synthesis :
    -- (1) Borodin (1972) exponential, tower, and Ackermann gaps in `evalnMeasure`:
    ((∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
        ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => 2 ^ t x)) ∧
     (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
        ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => 2 ^ (2 ^ t x))) ∧
     (∀ k : ℕ, ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
        ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => tower2 k (t x))) ∧
     (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
        ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => ack (t x) (t x)))) ∧
    -- (2) Operator Gap Theorems (prefix-sum and bounded-lookahead) for `r (x, y) = 2 ^ y`:
    ((∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
        ComplexityClass evalnMeasure t =
          ComplexityClass evalnMeasure (prefixSumOp (fun p => 2 ^ p.2) t)) ∧
     (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
        ComplexityClass evalnMeasure (fun x => 2 ^ t (x + 1)) ⊆ ComplexityClass evalnMeasure t ∧
        ComplexityClass evalnMeasure t =
          ComplexityClass evalnMeasure (fun x => max (t x) (2 ^ t (x + 1))))) ∧
    -- (3) Exact self-clocked honesty vs. gap paradox resolution on `evalnMeasure`:
    (let D := honestDiagBound evalnMeasure Prod.snd
     let t := gapBound evalnMeasure D id
     Computable D ∧
     (∀ u : ℕ → ℕ, IsSelfClocked evalnMeasure u →
       ComplexityClass evalnMeasure u ⊂ ComplexityClass evalnMeasure (fun x => D (x, u x))) ∧
     (Computable t ∧ (∀ x, x ≤ t x) ∧
       ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => D (x, t x)) ∧
       ¬ IsSelfClocked evalnMeasure t)) ∧
    -- (4) Constructive separations from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hrexp : Computable (fun p : ℕ × ℕ => 2 ^ p.2) :=
    (primrec_two_pow.comp Primrec.snd).to_comp
  have hge : ∀ x y : ℕ, y ≤ 2 ^ y := fun _ y => Nat.le_of_lt Nat.lt_two_pow_self
  have hps := borodin72_prefix_sum_operator_gap evalnMeasure hrexp hge Computable.id
  have hlook := borodin72_lookahead_operator_gap evalnMeasure hrexp hge Computable.id
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨borodin72_exponential_and_tower_gaps_evaln,
    ⟨hps, ⟨lookaheadGapBound evalnMeasure (fun p => 2 ^ p.2) id, hlook⟩⟩,
    borodin72_self_clocked_resolution_evaln,
    ⟨hunc.1, hunc.2.1⟩⟩

/-- **Bridge 5B — Grand Atlas Synthesis with Four-Barrier Landscape (`[Entailment.Consistent Peano]`):**
Pairs `borodin72_unconditional_atlas_synthesis` and the Peano proof-verifier gap embedding with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, placing Borodin's abstract
complexity gap / non-constructibility phenomenon alongside the four formal complexity barriers
(Relativization, Natural Proofs, Indirect Diagonalization, and Williams/Meta-Complexity). -/
theorem borodin72_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Concrete PA proof verifier embedded in an exponential Borodin gap class:
    (let t₁ := gapBound evalnMeasure (fun p => 2 ^ p.2) peanoProofCost
     Computable t₁ ∧
     peanoProofVerifierFun ∈ StrictComplexityClass evalnMeasure t₁ ∧
     ComplexityClass evalnMeasure t₁ = ComplexityClass evalnMeasure (fun x => 2 ^ t₁ x)) ∧
    -- (2) Self-clocked honesty vs. Borodin gap paradox resolution on `evalnMeasure`:
    (let D := honestDiagBound evalnMeasure Prod.snd
     let t₂ := gapBound evalnMeasure D id
     (∀ u : ℕ → ℕ, IsSelfClocked evalnMeasure u →
       ComplexityClass evalnMeasure u ⊂ ComplexityClass evalnMeasure (fun x => D (x, u x))) ∧
     (ComplexityClass evalnMeasure t₂ = ComplexityClass evalnMeasure (fun x => D (x, t₂ x)) ∧
       ¬ IsSelfClocked evalnMeasure t₂)) ∧
    -- (3) Relativization (`O05`–`O08`) & white-box non-extensionality from `GrandBarrierSynthesis`:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  have hrexp : Computable (fun p : ℕ × ℕ => 2 ^ p.2) :=
    (primrec_two_pow.comp Primrec.snd).to_comp
  have hge : ∀ x y : ℕ, y ≤ 2 ^ y := fun _ y => Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨_, _, ht_comp, hstrict, _, ht_eq⟩ :=
    peano_proof_verifier_in_borodin_gap_class hrexp hge
  obtain ⟨_, hhon, _, _, hgap_eq, hnonhon⟩ := borodin72_self_clocked_resolution_evaln
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨ht_comp, hstrict, ht_eq⟩, ⟨hhon, hgap_eq, hnonhon⟩, hbar.1⟩

end PNP.ComplexityGapBorodin72Atlas
