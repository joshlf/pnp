/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AsymmetricProverDelayerCore
import PNP.AlekhnovichRazborovWPHardness
import PNP.CuttingPlanesVerifierCore
import PNP.BussFregePHPPolyProof

/-!
# Parameterized Proof Systems Core: Weight-`k` Contradictions, Cook–Reckhow, and `FPT` Hierarchy

Formalizes the foundational definitions and characterizations of Parameterized Proof Complexity
following Dantchev–Martin–Szeider (*FOCS 2007*, founding parameterized proof complexity),
Dantchev–Martin–Rhodes (*Theoret. Comput. Sci.* 410(21–23):2054–2066, 2009, *"Cutting planes
and resolution in parameterized proof complexity"*), Beyersdorff–Galesi–Lauria (*ICALP 2010* /
*ACM Trans. Comput. Logic* 14(3):20, 2013), and Beyersdorff–Galesi–Lauria–Razborov
(*ACM Trans. Comput. Logic* 13(4):30, 2012):

1. **Weight-Bounded Unsatisfiability & Syntactic Weight-`k` Augmentations (Section 1):**
   - `listWeight α` (computable Hamming weight matching `AlekhnovichRazborovWPHardness.weight`)
     and `WeightBoundedUnsat F k` asserting that no assignment of Hamming weight `≤ k` satisfies
     `F` (alongside `WeightBoundedSat F k` and dual `WeightAtLeastUnsat F k`).
   - Exact equivalence between `WeightBoundedUnsat F k`, the explicit `(k + 1)`-blocking clause
     augmentation `F ++ weightAtMostKAxioms n k` (`weightBoundedUnsat_iff_augmented_unsat`),
     computable recognition of blocking clauses (`isStrictWeightClause_iff_mem_weightAtMostKAxioms`),
     and the compact `O(k · n)` auxiliary sequential-counter encoding `weightCounterCNF n k`
     (`weightBoundedUnsat_iff_counter_unsat`).

2. **Parameterized Cook–Reckhow Theorem (`co-W[SAT]` & `co-W[P]`) (Section 2):**
   - `InParaNP`, `FPTBoundedFor`, `FPTProofSystem`, and `FPTAutomatable` over clocked
     `BinaryMachine` verifiers.
   - Proves `inParaNP_iff_exists_fptBounded_verifier` (`InParaNP P ↔ ∃ V : ClockedVerifierFor
     P.lang, FPTBoundedFor P.param V`) and `inParaNP_iff_exists_fptProofSystem`, plus
     instantiations `exists_fptProofSystem_for_weightedUnsat_iff` (for `weightedUnsatParamLang`,
     canonical `co-W[SAT]`) and `exists_fptProofSystem_for_wmcUnsat_iff` (for `wmcUnsatParamLang`,
     canonical `co-W[P]`), as well as `inFPT_weightedUnsat_iff_wsat`.

3. **Concrete Parameterized Systems `FPTTreeRes`, `FPTDAGRes`, `FPTCP` & Simulations (Section 3):**
   - `WeightedTreeResProof F k` (soundness `WeightedTreeResProof.sound` and leaf-preserving
     equivalence `weightedTreeRes_dpll_equivalence` with `WeightedDPLLRefutation F k`).
   - `WeightedDAGResProof F k` (soundness and linear embedding `weightedTreeRes_embeds_in_weightedDAGRes`).
   - `WeightCPProof F k` (Cutting Planes augmented with the single linear weight inequality
     `∑ x_i ≤ k`, soundness `WeightCPProof.sound`, and polynomial simulation
     `weightCP_p_simulates_weightedDAGRes` of size `≤ (7 * n + 3) * π.size + 3`).
   - Parameterized CNF proof-system hierarchy `FPTTreeRes ≤_fpt FPTDAGRes ≤_fpt FPTCP`
     (`ParamCNFFamily`, `InFPTTreeRes`, `InFPTDAGRes`, `InFPTCP`, `FPTCNFProofSystem`,
     `FPTPSimulates`, `StrictlyFPTDominates`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ParameterizedProofSystemsCore

open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionWordCore
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.AlekhnovichRazborovWPHardness
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.FiniteSearch (Assignment)
open PNP.BussFregePHP (cnfSize)
open PNP.CuttingPlanesWordArith (core_headBool_of pairWord_of_unpair_isSome)

/-! ## Section 1: Weight-Bounded Unsatisfiability & Syntactic Weight-`k` Augmentations -/

/-- Computable Hamming weight of an assignment `α : Assignment n` over `List.finRange n`. -/
def listWeight {n : Nat} (α : Assignment n) : Nat :=
  (List.finRange n).countP (fun v => α v)

/-- `listWeight α` equals `AlekhnovichRazborovWPHardness.weight α`. -/
theorem listWeight_eq_weight {n : Nat} (α : Assignment n) : listWeight α = weight α := by
  classical
  dsimp only [listWeight, weight]
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter (fun v => α v)).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp

/-- Weight of `α` is at most `n`. -/
theorem listWeight_le {n : Nat} (α : Assignment n) : listWeight α ≤ n := by
  dsimp only [listWeight]
  exact Nat.le_trans (List.countP_le_length) (by rw [List.length_finRange])

/-- Weight-bounded unsatisfiability `(F, k)`: no Boolean assignment of Hamming weight `≤ k`
satisfies `F`. -/
def WeightBoundedUnsat {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  ∀ α : Assignment n, listWeight α ≤ k → F.eval α = false

/-- Weight-bounded satisfiability `(F, k)`: some Boolean assignment of Hamming weight `≤ k`
satisfies `F`. -/
def WeightBoundedSat {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  ∃ α : Assignment n, listWeight α ≤ k ∧ F.eval α = true

/-- Dual lower-weight unsatisfiability: no Boolean assignment of Hamming weight `≥ k`
satisfies `F`. -/
def WeightAtLeastUnsat {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  ∀ α : Assignment n, k ≤ listWeight α → F.eval α = false

/-- `WeightBoundedUnsat F k` holds iff `∀ α, weight α ≤ k → F.eval α = false`. -/
theorem weightBoundedUnsat_iff_weight {n : Nat} (F : CNF n) (k : Nat) :
    WeightBoundedUnsat F k ↔ ∀ α : Assignment n, weight α ≤ k → F.eval α = false := by
  constructor
  · intro h α hw
    exact h α (by rwa [listWeight_eq_weight])
  · intro h α hw
    exact h α (by rwa [← listWeight_eq_weight])

/-- `WeightBoundedUnsat F k` is equivalent to `¬ WeightBoundedSat F k`. -/
theorem weightBoundedUnsat_iff_not_sat {n : Nat} (F : CNF n) (k : Nat) :
    WeightBoundedUnsat F k ↔ ¬ WeightBoundedSat F k := by
  constructor
  · rintro h ⟨α, hw, hev⟩
    have hf := h α hw
    rw [hf] at hev
    cases hev
  · intro h α hw
    cases hev : F.eval α with
    | false => rfl
    | true => exact False.elim (h ⟨α, hw, hev⟩)

/-- Every plain unsatisfiable CNF is weight-bounded unsatisfiable for every `k`. -/
theorem weightBoundedUnsat_of_unsat {n : Nat} {F : CNF n} (h : CNF.Unsatisfiable F) (k : Nat) :
    WeightBoundedUnsat F k :=
  fun α _ => h α

/-- Monotonicity of `WeightBoundedUnsat` downward in the weight bound `k`. -/
theorem WeightBoundedUnsat.mono {n : Nat} {F : CNF n} {k₁ k₂ : Nat}
    (h : WeightBoundedUnsat F k₂) (hle : k₁ ≤ k₂) : WeightBoundedUnsat F k₁ :=
  fun α hw => h α (Nat.le_trans hw hle)

/-- Helper: count of `true` assignments in a strictly increasing list of variables. -/
private theorem countP_sublist_le_total {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.countP p ≤ ys.countP p := by
  intro xs ys hnd hsub
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_mem : x ∈ ys := hsub x List.mem_cons_self
      have hsub_rest : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
        (List.mem_erase_of_ne (by intro hzx; subst hzx; exact hx_nin hz)).mpr
          (hsub z (List.mem_cons_of_mem _ hz))
      have hih := ih hxs_nd hsub_rest
      have hys_count : ys.countP p = (if p x then 1 else 0) + (ys.erase x).countP p := by
        clear hih hsub_rest hxs_nd hx_nin hsub hnd
        induction ys with
        | nil => cases hx_mem
        | cons y ys' ihy =>
            by_cases hyx : y = x
            · subst hyx
              simp [List.erase_cons_head, List.countP_cons]
              omega
            · have hx_in_ys' : x ∈ ys' := by
                rcases List.mem_cons.mp hx_mem with rfl | h
                · exact False.elim (hyx rfl)
                · exact h
              have hne : ¬ (y == x) = true := by simp [hyx]
              rw [List.erase_cons_tail hne, List.countP_cons,
                List.countP_cons, ihy hx_in_ys']
              omega
      rw [List.countP_cons, hys_count]
      cases p x <;> simp <;> omega

private theorem countP_eq_length_of_all {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true) → xs.countP p = xs.length
  | [], _ => rfl
  | x :: xs, h => by
      simp [List.countP_cons, h x List.mem_cons_self,
        countP_eq_length_of_all p xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Decidable check that a clause is a negative weight-`k` blocking clause of width `≥ k + 1`
with pairwise distinct variables. -/
def isWeightBlockingClause {n : Nat} (k : Nat) (c : Clause n) : Bool :=
  decide (k + 1 ≤ c.length) &&
  c.all (fun l => !l.sign) &&
  decide ((c.map Lit.var).Nodup)

/-- Computable strict check that `c` is a strictly increasing list of `k + 1` negative
literals `¬x_{i_0} ∨ ⋯ ∨ ¬x_{i_k}` (`i_0 < i_1 < ⋯ < i_k`). -/
def isStrictlyIncreasingLits {n : Nat} : List (Lit n) → Bool
  | [] => true
  | [l] => !l.sign
  | l₁ :: l₂ :: ls => !l₁.sign && decide (l₁.var.val < l₂.var.val) && isStrictlyIncreasingLits (l₂ :: ls)

/-- Computable strict recognizer for canonical weight-`(k + 1)` negative blocking clauses. -/
def isStrictWeightClause {n : Nat} (k : Nat) (c : Clause n) : Bool :=
  decide (c.length = k + 1) && isStrictlyIncreasingLits c

private theorem strictlyIncreasing_all_neg {n : Nat} :
    ∀ (c : Clause n), isStrictlyIncreasingLits c = true → ∀ l ∈ c, l.sign = false
  | [], _, _, h => by cases h
  | [l], hc, x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      dsimp only [isStrictlyIncreasingLits] at hc
      cases hs : x.sign <;> simp_all
  | l₁ :: l₂ :: ls, hc, x, hx => by
      simp only [isStrictlyIncreasingLits, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases List.mem_cons.mp hx with rfl | hmem
      · cases hs : x.sign <;> simp_all
      · exact strictlyIncreasing_all_neg (l₂ :: ls) hc.2 x hmem

private theorem strictlyIncreasing_head_lt {n : Nat} :
    ∀ (l₁ : Lit n) (rest : List (Lit n)),
      isStrictlyIncreasingLits (l₁ :: rest) = true →
      ∀ l ∈ rest, l₁.var.val < l.var.val
  | _, [], _, _, h => by cases h
  | l₁, l₂ :: ls, hc, x, hx => by
      simp only [isStrictlyIncreasingLits, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hc.1.2
      · exact Nat.lt_trans hc.1.2 (strictlyIncreasing_head_lt l₂ ls hc.2 x hmem)

private theorem strictlyIncreasing_nodup {n : Nat} :
    ∀ (c : Clause n), isStrictlyIncreasingLits c = true → (c.map Lit.var).Nodup
  | [], _ => List.nodup_nil
  | l :: rest, hc => by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
        have hlt := strictlyIncreasing_head_lt l rest hc x hx
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      · cases rest with
        | nil => exact List.nodup_nil
        | cons l₂ ls =>
            simp only [isStrictlyIncreasingLits, Bool.and_eq_true] at hc
            exact strictlyIncreasing_nodup (l₂ :: ls) hc.2

/-- Every strict weight clause is a weight-blocking clause. -/
theorem isWeightBlockingClause_of_strict {n : Nat} {k : Nat} {c : Clause n}
    (hc : isStrictWeightClause k c = true) : isWeightBlockingClause k c = true := by
  simp only [isStrictWeightClause, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [isWeightBlockingClause, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨by omega, fun l hl => ?_⟩, strictlyIncreasing_nodup c hc.2⟩
  rw [strictlyIncreasing_all_neg c hc.2 l hl]
  rfl

/-- Soundness of any weight-blocking clause under assignments of weight `≤ k`:
if `isWeightBlockingClause k c = true` and `listWeight α ≤ k`, then `c.eval α = true`. -/
theorem isWeightBlockingClause_sound {n : Nat} {k : Nat} {c : Clause n}
    (hc : isWeightBlockingClause k c = true) {α : Assignment n} (hw : listWeight α ≤ k) :
    c.eval α = true := by
  simp only [isWeightBlockingClause, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hlen, hneg⟩, hnd⟩ := hc
  by_contra hfalse
  have hfal : ∀ l ∈ c, l.eval α = false := by
    intro l hl
    cases hle : l.eval α with
    | false => rfl
    | true => exact False.elim (hfalse ((Clause.eval_eq_true_iff c α).mpr ⟨l, hl, hle⟩))
  have hallTrue : ∀ v ∈ c.map Lit.var, α v = true := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hns : l.sign = false := by
      have hn := hneg l hl
      cases hs : l.sign <;> simp_all
    have hf := hfal l hl
    dsimp only [Lit.eval] at hf
    rw [hns] at hf
    cases hav : α l.var with
    | true => rfl
    | false => simp [hav] at hf
  have hcp := countP_sublist_le_total (fun v => α v) hnd (fun v _ => List.mem_finRange v)
  have heq_len := countP_eq_length_of_all (fun v => α v) (c.map Lit.var) hallTrue
  rw [heq_len, List.length_map] at hcp
  change c.length ≤ listWeight α at hcp
  omega

/-- Soundness of strict weight clauses under assignments of weight `≤ k`. -/
theorem isStrictWeightClause_sound {n : Nat} {k : Nat} {c : Clause n}
    (hc : isStrictWeightClause k c = true) {α : Assignment n} (hw : listWeight α ≤ k) :
    c.eval α = true :=
  isWeightBlockingClause_sound (isWeightBlockingClause_of_strict hc) hw

/-- Generate all strictly increasing lists of length `m` drawn from a suffix `xs` of variables. -/
def increasingSublists {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, m + 1 =>
      (increasingSublists xs m).map (x :: ·) ++ increasingSublists xs (m + 1)

/-- Canonical explicit weight-`(≤ k)` axioms over `n` variables: all strictly increasing
`(k + 1)`-literal negative clauses `¬x_{i_0} ∨ ⋯ ∨ ¬x_{i_k}`. -/
def weightAtMostKAxioms (n k : Nat) : CNF n :=
  (increasingSublists (List.finRange n) (k + 1)).map (fun vs => vs.map fun v => ⟨v, false⟩)

private theorem increasingSublists_spec {n : Nat} :
    ∀ (xs : List (Fin n)) (_hpw : xs.Pairwise (fun a b => a.val < b.val)) (m : Nat)
      (vs : List (Fin n)),
      vs ∈ increasingSublists xs m ↔
        vs.length = m ∧ (∀ v ∈ vs, v ∈ xs) ∧ vs.Pairwise (fun a b => a.val < b.val) := by
  intro xs hpw m
  induction xs generalizing m with
  | nil =>
      intro vs
      cases m with
      | zero =>
          simp only [increasingSublists, List.mem_singleton, List.length_eq_zero_iff]
          constructor
          · rintro rfl; exact ⟨rfl, ⟨fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩⟩
          · rintro ⟨rfl, _⟩; rfl
      | succ m =>
          simp only [increasingSublists, List.not_mem_nil, false_iff, not_and]
          intro hlen hsub
          cases vs with
          | nil => simp at hlen
          | cons v _ => exact False.elim (hsub v List.mem_cons_self)
  | cons x xs ih =>
      obtain ⟨hx_pw, hxs_pw⟩ := List.pairwise_cons.mp hpw
      intro vs
      cases m with
      | zero =>
          simp only [increasingSublists, List.mem_singleton, List.length_eq_zero_iff]
          constructor
          · rintro rfl; exact ⟨rfl, ⟨fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩⟩
          · rintro ⟨rfl, _⟩; rfl
      | succ m =>
          simp only [increasingSublists, List.mem_append, List.mem_map]
          constructor
          · rintro (⟨ts, hts, rfl⟩ | htail)
            · obtain ⟨hlen, hsub, htpw⟩ := (ih hxs_pw m ts).mp hts
              refine ⟨by simp [hlen], fun v hv => ?_, ?_⟩
              · rcases List.mem_cons.mp hv with rfl | hv'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hsub v hv')
              · exact List.pairwise_cons.mpr ⟨fun y hy => hx_pw y (hsub y hy), htpw⟩
            · obtain ⟨hlen, hsub, htpw⟩ := (ih hxs_pw (m + 1) vs).mp htail
              exact ⟨hlen, fun v hv => List.mem_cons_of_mem _ (hsub v hv), htpw⟩
          · rintro ⟨hlen, hsub, htpw⟩
            cases vs with
            | nil => simp at hlen
            | cons y ys =>
                obtain ⟨hy_pw, hys_pw⟩ := List.pairwise_cons.mp htpw
                rcases List.mem_cons.mp (hsub y List.mem_cons_self) with rfl | hy_xs
                · left
                  refine ⟨ys, (ih hxs_pw m ys).mpr ⟨by simp at hlen; exact hlen, ?_, hys_pw⟩, rfl⟩
                  intro z hz
                  rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem _ hz)) with rfl | hz_xs
                  · exact False.elim (Nat.lt_irrefl _ (hy_pw z hz))
                  · exact hz_xs
                · right
                  refine (ih hxs_pw (m + 1) (y :: ys)).mpr ⟨hlen, fun z hz => ?_, htpw⟩
                  rcases List.mem_cons.mp (hsub z hz) with rfl | hz_xs
                  · exfalso
                    rcases List.mem_cons.mp hz with hzx | hzx
                    · exact Nat.lt_irrefl _ (hzx ▸ hx_pw y hy_xs)
                    · exact Nat.lt_irrefl _ (Nat.lt_trans (hx_pw y hy_xs) (hy_pw z hzx))
                  · exact hz_xs

private theorem pairwise_lt_finRange (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private theorem pairwise_iff_strictlyIncreasing {n : Nat} (vs : List (Fin n)) :
    vs.Pairwise (fun a b => a.val < b.val) ↔
      isStrictlyIncreasingLits (vs.map fun v => ⟨v, false⟩) = true := by
  induction vs with
  | nil => simp [isStrictlyIncreasingLits]
  | cons a rest ih =>
      cases rest with
      | nil => simp [isStrictlyIncreasingLits]
      | cons b bs =>
          simp only [List.map_cons, isStrictlyIncreasingLits, Bool.not_false, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          rw [List.pairwise_cons]
          constructor
          · rintro ⟨ha, hpw⟩
            exact ⟨ha b List.mem_cons_self, (ih).mp hpw⟩
          · rintro ⟨hab, hinc⟩
            have hpw := (ih).mpr hinc
            refine ⟨fun x hx => ?_, hpw⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hab
            · exact Nat.lt_trans hab ((List.pairwise_cons.mp hpw).1 x hx')

/-- **Exact Characterization of `weightAtMostKAxioms n k`:**
a clause `c : Clause n` belongs to `weightAtMostKAxioms n k` iff `isStrictWeightClause k c = true`. -/
theorem isStrictWeightClause_iff_mem_weightAtMostKAxioms {n k : Nat} (c : Clause n) :
    isStrictWeightClause k c = true ↔ c ∈ weightAtMostKAxioms n k := by
  dsimp only [weightAtMostKAxioms, isStrictWeightClause]
  rw [Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨hlen, hinc⟩
    let vs := c.map Lit.var
    have hc_eq : c = vs.map (fun v => ⟨v, false⟩) := by
      have hall := strictlyIncreasing_all_neg c hinc
      clear hlen hinc
      induction c with
      | nil => rfl
      | cons l ls ih =>
          have hl := hall l List.mem_cons_self
          have hls := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          cases l with
          | mk v s =>
              dsimp only at hl
              subst hl
              dsimp only [vs, List.map_cons]
              exact congrArg (Lit.mk v false :: ·) hls
    refine ⟨vs, (increasingSublists_spec (List.finRange n) (pairwise_lt_finRange n) (k + 1) vs).mpr
      ⟨by simp [vs, hlen], fun v _ => List.mem_finRange v, ?_⟩, hc_eq.symm⟩
    rw [pairwise_iff_strictlyIncreasing, ← hc_eq]
    exact hinc
  · rintro ⟨vs, hvs, rfl⟩
    obtain ⟨hlen, _, hpw⟩ :=
      (increasingSublists_spec (List.finRange n) (pairwise_lt_finRange n) (k + 1) vs).mp hvs
    exact ⟨by simp [hlen], (pairwise_iff_strictlyIncreasing vs).mp hpw⟩

/-- **Exact Semantic Equivalence of `weightAtMostKAxioms n k`:**
`weightAtMostKAxioms n k` evaluates to `true` under `α` iff `listWeight α ≤ k`. -/
theorem weightAtMostKAxioms_eval_true_iff {n k : Nat} (α : Assignment n) :
    (weightAtMostKAxioms n k).eval α = true ↔ listWeight α ≤ k := by
  constructor
  · intro hev
    rw [CNF.eval_eq_true_iff] at hev
    by_contra hgt
    have hk1 : k + 1 ≤ listWeight α := by omega
    let trueVars := (List.finRange n).filter (fun v => α v)
    have hlen : k + 1 ≤ trueVars.length := by
      simpa only [listWeight, List.countP_eq_length_filter] using hk1
    let vs := trueVars.take (k + 1)
    have hvs_len : vs.length = k + 1 := List.length_take_of_le hlen
    have hvs_sub : ∀ v ∈ vs, v ∈ List.finRange n := fun v _ => List.mem_finRange v
    have htrue_pw : trueVars.Pairwise (fun a b => a.val < b.val) :=
      (pairwise_lt_finRange n).filter _
    have hvs_pw : vs.Pairwise (fun a b => a.val < b.val) :=
      htrue_pw.sublist (List.take_sublist _ _)
    let c : Clause n := vs.map fun v => ⟨v, false⟩
    have hc_mem : c ∈ weightAtMostKAxioms n k :=
      List.mem_map.mpr ⟨vs, (increasingSublists_spec (List.finRange n) (pairwise_lt_finRange n)
        (k + 1) vs).mpr ⟨hvs_len, hvs_sub, hvs_pw⟩, rfl⟩
    obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c α).mp (hev c hc_mem)
    obtain ⟨v, hv_vs, rfl⟩ := List.mem_map.mp hl
    have hv_true : α v = true := by
      have hv_in : v ∈ trueVars := List.mem_of_mem_take hv_vs
      exact of_decide_eq_true (by simpa [trueVars] using (List.mem_filter.mp hv_in).2)
    simp [Lit.eval, hv_true] at hlev
  · intro hw
    rw [CNF.eval_eq_true_iff]
    intro c hc
    exact isStrictWeightClause_sound ((isStrictWeightClause_iff_mem_weightAtMostKAxioms c).mpr hc) hw

/-- **Syntactic Weight-`k` Augmentation Equivalence:**
`(F, k)` is weight-bounded unsatisfiable iff `F ++ weightAtMostKAxioms n k` is unsatisfiable. -/
theorem weightBoundedUnsat_iff_augmented_unsat {n : Nat} (F : CNF n) (k : Nat) :
    WeightBoundedUnsat F k ↔ (F ++ weightAtMostKAxioms n k).Unsatisfiable := by
  constructor
  · intro h α
    cases hw : decide (listWeight α ≤ k) with
    | true =>
        have hle := of_decide_eq_true hw
        rw [cnf_eval_append, h α hle, Bool.false_and]
    | false =>
        have hgt : ¬ (listWeight α ≤ k) := of_decide_eq_false hw
        have hax : (weightAtMostKAxioms n k).eval α = false := by
          cases hev : (weightAtMostKAxioms n k).eval α with
          | false => rfl
          | true => exact False.elim (hgt ((weightAtMostKAxioms_eval_true_iff α).mp hev))
        rw [cnf_eval_append, hax, Bool.and_false]
  · intro h α hw
    have ha := h α
    rw [cnf_eval_append, (weightAtMostKAxioms_eval_true_iff α).mpr hw, Bool.and_true] at ha
    exact ha

/-! ### Compact `O(k · n)` Auxiliary Sequential-Counter Encoding (`weightCounterCNF`) -/

/-- Total variable count for the `O(k · n)` sequential-counter weight encoding:
`n` primary variables followed by `(n + 1) * (k + 2)` counter variables `s_{i, j}` (`i ≤ n, j ≤ k + 1`). -/
abbrev counterTotalVars (n k : Nat) : Nat :=
  n + (n + 1) * (k + 2)

/-- Lift a primary variable `v : Fin n` into `Fin (counterTotalVars n k)`. -/
def counterPrimVar (n k : Nat) (v : Fin n) : Fin (counterTotalVars n k) :=
  ⟨v.val, by
    dsimp only [counterTotalVars]
    have hv : v.val < n := v.isLt
    have hpos : 0 < (n + 1) * (k + 2) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (k + 1))
    omega⟩

/-- Counter variable `s_{i, j}` (`i < n + 1`, `j < k + 2`) asserting that at least `j` of the
first `i` primary variables `x_0, ..., x_{i - 1}` are `true`. -/
def counterStateVar (n k : Nat) (i : Fin (n + 1)) (j : Fin (k + 2)) : Fin (counterTotalVars n k) :=
  ⟨n + i.val * (k + 2) + j.val, by
    dsimp only [counterTotalVars]
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < k + 2 := j.isLt
    have hmul : i.val * (k + 2) ≤ n * (k + 2) := Nat.mul_le_mul_right (k + 2) hi
    have hmul' : (n + 1) * (k + 2) = n * (k + 2) + (k + 2) := by rw [Nat.add_mul, Nat.one_mul]
    omega⟩

private theorem counterPrimVar_ne_stateVar (n k : Nat) (v : Fin n) (i : Fin (n + 1))
    (j : Fin (k + 2)) : counterPrimVar n k v ≠ counterStateVar n k i j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [counterPrimVar, counterStateVar] at hv
  omega

private theorem counterStateVar_inj {n k : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin (k + 2)}
    (h : counterStateVar n k i₁ j₁ = counterStateVar n k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [counterStateVar] at hv
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have hle : (i₁.val + 1) * (k + 2) ≤ i₂.val * (k + 2) :=
        Nat.mul_le_mul_right (k + 2) hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    · exact heq
    · have hle : (i₂.val + 1) * (k + 2) ≤ i₁.val * (k + 2) :=
        Nat.mul_le_mul_right (k + 2) hgt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Lift a primary literal into `Fin (counterTotalVars n k)`. -/
def liftCounterLit (n k : Nat) (l : Lit n) : Lit (counterTotalVars n k) :=
  ⟨counterPrimVar n k l.var, l.sign⟩

/-- Lift a primary CNF `F` into `CNF (counterTotalVars n k)`. -/
def liftCounterCNF (n k : Nat) (F : CNF n) : CNF (counterTotalVars n k) :=
  F.map (fun c => c.map (liftCounterLit n k))

/-- Compact `O(k · n)` sequential-counter clauses enforcing `∑_{i < n} x_i ≤ k`:
1. Base `s_{0, 0} = true` (`[⟨s_{0, 0}, true⟩]`).
2. Step monotonicity `s_{i, j} → s_{i + 1, j}` for `i < n, j < k + 2`.
3. Step increment `x_i ∧ s_{i, j} → s_{i + 1, j + 1}` for `i < n, j < k + 1`.
4. Overflow prohibition `¬s_{n, k + 1}`. -/
def weightCounterCNF (n k : Nat) : CNF (counterTotalVars n k) :=
  let base : Clause (counterTotalVars n k) :=
    [⟨counterStateVar n k ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ (k + 1)⟩, true⟩]
  let monoClauses : CNF (counterTotalVars n k) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange (k + 2)).map fun j =>
        [⟨counterStateVar n k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j, false⟩,
         ⟨counterStateVar n k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j, true⟩]
  let incClauses : CNF (counterTotalVars n k) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange (k + 1)).map fun j =>
        [⟨counterPrimVar n k i, false⟩,
         ⟨counterStateVar n k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
         ⟨counterStateVar n k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]
  let cap : Clause (counterTotalVars n k) :=
    [⟨counterStateVar n k ⟨n, Nat.lt_succ_self n⟩ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩, false⟩]
  [base, cap] ++ monoClauses ++ incClauses

private theorem length_flatMap_le_const {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB x List.mem_cons_self
      have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
      omega

/-- Clause-count bound for `weightCounterCNF n k`: at most `2 * n * (k + 2) + 2` (`O(k · n)`). -/
theorem weightCounterCNF_length_le (n k : Nat) :
    (weightCounterCNF n k).length ≤ 2 * n * (k + 2) + 2 := by
  dsimp only [weightCounterCNF]
  have h1 : ((List.finRange n).flatMap fun i =>
      (List.finRange (k + 2)).map fun j =>
        ([⟨counterStateVar n k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j, false⟩,
          ⟨counterStateVar n k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j, true⟩] :
          Clause (counterTotalVars n k))).length ≤ n * (k + 2) := by
    have hm := length_flatMap_le_const (List.finRange n)
      (fun i => (List.finRange (k + 2)).map fun j =>
        ([⟨counterStateVar n k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j, false⟩,
          ⟨counterStateVar n k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j, true⟩] :
          Clause (counterTotalVars n k)))
      (k + 2) (fun _ _ => by simp)
    rw [List.length_finRange] at hm
    exact hm
  have h2 : ((List.finRange n).flatMap fun i =>
      (List.finRange (k + 1)).map fun j =>
        ([⟨counterPrimVar n k i, false⟩,
          ⟨counterStateVar n k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
          ⟨counterStateVar n k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] :
          Clause (counterTotalVars n k))).length ≤ n * (k + 2) := by
    have hm := length_flatMap_le_const (List.finRange n)
      (fun i => (List.finRange (k + 1)).map fun j =>
        ([⟨counterPrimVar n k i, false⟩,
          ⟨counterStateVar n k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
          ⟨counterStateVar n k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] :
          Clause (counterTotalVars n k)))
      (k + 2) (fun _ _ => by simp)
    rw [List.length_finRange] at hm
    exact hm
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hadd : n * (k + 2) + n * (k + 2) = 2 * n * (k + 2) := by ring
  omega

/-- Prefix weight of `α : Assignment n` over indices `< i`. -/
def prefixWeight {n : Nat} (α : Assignment n) (i : Nat) : Nat :=
  ((List.finRange n).take i).countP (fun v => α v)

private theorem prefixWeight_zero {n : Nat} (α : Assignment n) : prefixWeight α 0 = 0 := rfl

private theorem prefixWeight_all {n : Nat} (α : Assignment n) : prefixWeight α n = listWeight α := by
  dsimp only [prefixWeight, listWeight]
  rw [List.take_of_length_le (by rw [List.length_finRange])]

private theorem prefixWeight_succ {n : Nat} (α : Assignment n) (i : Nat) (hi : i < n) :
    prefixWeight α (i + 1) = prefixWeight α i + if α ⟨i, hi⟩ then 1 else 0 := by
  dsimp only [prefixWeight]
  have hlt : i < (List.finRange n).length := by rw [List.length_finRange]; exact hi
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.getElem_finRange]
  simp only [Option.toList_some, List.countP_append, List.countP_cons, List.countP_nil,
    Nat.add_zero]
  cases hα : α ⟨i, hi⟩ <;> simp [hα]

/-- Canonical extension of `α : Assignment n` to `Assignment (counterTotalVars n k)`. -/
def extendCounterAssign {n : Nat} (k : Nat) (α : Assignment n) : Assignment (counterTotalVars n k) :=
  fun w =>
    if hw : w.val < n then α ⟨w.val, hw⟩
    else
      let rem := w.val - n
      let i := rem / (k + 2)
      let j := rem % (k + 2)
      decide (j ≤ prefixWeight α i)

private theorem extendCounterAssign_prim {n : Nat} (k : Nat) (α : Assignment n) (v : Fin n) :
    extendCounterAssign k α (counterPrimVar n k v) = α v := by
  dsimp only [extendCounterAssign, counterPrimVar]
  simp [v.isLt]

private theorem extendCounterAssign_state {n : Nat} (k : Nat) (α : Assignment n)
    (i : Fin (n + 1)) (j : Fin (k + 2)) :
    extendCounterAssign k α (counterStateVar n k i j) = decide (j.val ≤ prefixWeight α i.val) := by
  dsimp only [extendCounterAssign, counterStateVar]
  have hn : ¬ (n + i.val * (k + 2) + j.val < n) := by omega
  simp only [hn, ↓reduceDIte]
  have hrem : n + i.val * (k + 2) + j.val - n = j.val + (k + 2) * i.val := by
    rw [Nat.mul_comm (k + 2) i.val]; omega
  rw [hrem, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem liftCounterCNF_eval {n : Nat} (k : Nat) (F : CNF n) (α : Assignment n) :
    (liftCounterCNF n k F).eval (extendCounterAssign k α) = F.eval α := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [liftCounterCNF, List.map_cons, CNF.eval, List.all_cons] at ih ⊢
      have hc : Clause.eval (c.map (liftCounterLit n k)) (extendCounterAssign k α) =
          Clause.eval c α := by
        induction c with
        | nil => rfl
        | cons l ls ihc =>
            simp only [List.map_cons, Clause.eval_cons, ihc]
            congr 1
            simp only [Lit.eval, liftCounterLit, extendCounterAssign_prim]
      rw [hc, ih]

private theorem liftCounterCNF_eval_restrict {n : Nat} (k : Nat) (F : CNF n)
    (β : Assignment (counterTotalVars n k)) :
    (liftCounterCNF n k F).eval β = F.eval (fun v => β (counterPrimVar n k v)) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [liftCounterCNF, List.map_cons, CNF.eval, List.all_cons] at ih ⊢
      have hc : Clause.eval (c.map (liftCounterLit n k)) β =
          Clause.eval c (fun v => β (counterPrimVar n k v)) := by
        induction c with
        | nil => rfl
        | cons l ls ihc =>
            simp only [List.map_cons, Clause.eval_cons, ihc]
            rfl
      rw [hc, ih]

/-- **Compact `O(k · n)` Counter Equivalence:**
`(F, k)` is weight-bounded unsatisfiable iff `liftCounterCNF n k F ++ weightCounterCNF n k` is
unsatisfiable. -/
theorem weightBoundedUnsat_iff_counter_unsat {n : Nat} (F : CNF n) (k : Nat) :
    WeightBoundedUnsat F k ↔ (liftCounterCNF n k F ++ weightCounterCNF n k).Unsatisfiable := by
  constructor
  · intro hunsat β
    cases hev : (liftCounterCNF n k F ++ weightCounterCNF n k).eval β with
    | false => rfl
    | true =>
        exfalso
        rw [cnf_eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff] at hev
        obtain ⟨hF_lift, hcnt⟩ := hev
        rw [CNF.eval_eq_true_iff] at hcnt
        let α : Assignment n := fun v => β (counterPrimVar n k v)
        have hF_true : F.eval α = true := by
          rw [← liftCounterCNF_eval_restrict k F β]
          exact (CNF.eval_eq_true_iff _ _).mpr hF_lift
        have hstep : ∀ i : Nat, (hi : i < n + 1) → ∀ j : Nat, (hj : j < k + 2) →
            j ≤ prefixWeight α i → β (counterStateVar n k ⟨i, hi⟩ ⟨j, hj⟩) = true := by
          intro i
          induction i with
          | zero =>
              intro hi j hj hle
              rw [prefixWeight_zero] at hle
              have hj0 : j = 0 := by omega
              subst hj0
              have hbase :
                  [⟨counterStateVar n k ⟨0, Nat.zero_lt_succ n⟩
                    ⟨0, Nat.zero_lt_succ (k + 1)⟩, true⟩] ∈ weightCounterCNF n k := by
                simp [weightCounterCNF]
              have hc := hcnt _ hbase
              simpa [Clause.eval, Lit.eval] using hc
          | succ i ih =>
              intro hi j hj hle
              have hi_lt : i < n := by omega
              rw [prefixWeight_succ α i hi_lt] at hle
              by_cases hj_le_prev : j ≤ prefixWeight α i
              · have hmono :
                    [⟨counterStateVar n k ⟨i, Nat.lt_succ_of_lt hi_lt⟩ ⟨j, hj⟩, false⟩,
                     ⟨counterStateVar n k ⟨i + 1, hi⟩ ⟨j, hj⟩, true⟩] ∈ weightCounterCNF n k := by
                  simp only [weightCounterCNF, List.mem_append, List.mem_flatMap, List.mem_map,
                    List.mem_finRange, true_and]
                  left; right
                  exact ⟨⟨i, hi_lt⟩, ⟨j, hj⟩, rfl⟩
                have hc := hcnt _ hmono
                simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
                  Lit.eval] at hc
                have hprev := ih (Nat.lt_succ_of_lt hi_lt) j hj hj_le_prev
                rcases hc with hc | hc
                · rw [hprev] at hc; cases hc
                · simpa using hc
              · have hα_true : α ⟨i, hi_lt⟩ = true := by
                  cases hα : α ⟨i, hi_lt⟩
                  · exfalso; apply hj_le_prev; simpa [hα] using hle
                  · rfl
                rw [hα_true] at hle
                simp only [↓reduceIte] at hle
                have hj_pos : 1 ≤ j := by omega
                let j' := j - 1
                have hj'_lt : j' < k + 1 := by omega
                have hj'_le : j' ≤ prefixWeight α i := by omega
                have hprev := ih (Nat.lt_succ_of_lt hi_lt) j' (by omega) hj'_le
                have hinc :
                    [⟨counterPrimVar n k ⟨i, hi_lt⟩, false⟩,
                     ⟨counterStateVar n k ⟨i, Nat.lt_succ_of_lt hi_lt⟩
                       ⟨j', Nat.lt_succ_of_lt hj'_lt⟩, false⟩,
                     ⟨counterStateVar n k ⟨i + 1, hi⟩ ⟨j' + 1, Nat.succ_lt_succ hj'_lt⟩, true⟩] ∈
                      weightCounterCNF n k := by
                  simp only [weightCounterCNF, List.mem_append, List.mem_flatMap, List.mem_map,
                    List.mem_finRange, true_and]
                  right
                  exact ⟨⟨i, hi_lt⟩, ⟨j', hj'_lt⟩, rfl⟩
                have hc := hcnt _ hinc
                simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
                  Lit.eval] at hc
                have hj_eq : (⟨j' + 1, Nat.succ_lt_succ hj'_lt⟩ : Fin (k + 2)) = ⟨j, hj⟩ :=
                  Fin.ext (by dsimp only [j']; omega)
                rw [hj_eq] at hc
                rcases hc with hc | hc | hc
                · dsimp only [α] at hα_true
                  simp [hα_true] at hc
                · rw [hprev] at hc; cases hc
                · simpa using hc
        have hw_le : listWeight α ≤ k := by
          by_contra hgt
          have hk1 : k + 1 ≤ prefixWeight α n := by rw [prefixWeight_all]; omega
          have htrue := hstep n (Nat.lt_succ_self n) (k + 1) (Nat.lt_succ_self (k + 1)) hk1
          have hcap :
              [⟨counterStateVar n k ⟨n, Nat.lt_succ_self n⟩
                ⟨k + 1, Nat.lt_succ_self (k + 1)⟩, false⟩] ∈ weightCounterCNF n k := by
            simp [weightCounterCNF]
          have hc := hcnt _ hcap
          simp [Clause.eval, Lit.eval, htrue] at hc
        have hfalse := hunsat α hw_le
        rw [hfalse] at hF_true
        cases hF_true
  · intro h α hw
    cases hev : F.eval α with
    | false => rfl
    | true =>
        exfalso
        let β := extendCounterAssign k α
        have hF_lift : (liftCounterCNF n k F).eval β = true := by
          rw [liftCounterCNF_eval]; exact hev
        have hcnt : (weightCounterCNF n k).eval β = true := by
          rw [CNF.eval_eq_true_iff]
          intro c hc
          simp only [weightCounterCNF, List.mem_append, List.mem_cons, List.mem_nil_iff,
            or_false, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with ((rfl | rfl) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
          · simp [Clause.eval, Lit.eval, β, extendCounterAssign_state, prefixWeight_zero]
          · have hnot : ¬ (k + 1 ≤ prefixWeight α n) := by rw [prefixWeight_all]; omega
            simp [Clause.eval, Lit.eval, β, extendCounterAssign_state, hnot]
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
              Lit.eval, β, extendCounterAssign_state]
            by_cases hj : j.val ≤ prefixWeight α i.val
            · right
              have hle : j.val ≤ prefixWeight α (i.val + 1) := by
                rw [prefixWeight_succ α i.val i.isLt]; omega
              simp [hle]
            · left; simp [hj]
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
              Lit.eval, β, extendCounterAssign_prim, extendCounterAssign_state]
            by_cases hα : α i = true
            · by_cases hj : j.val ≤ prefixWeight α i.val
              · right; right
                have hle : j.val + 1 ≤ prefixWeight α (i.val + 1) := by
                  rw [prefixWeight_succ α i.val i.isLt, hα]; simp; omega
                simp [hle]
              · right; left; simp [hj]
            · left
              cases hα' : α i with
              | false => rfl
              | true => exact False.elim (hα hα')
        have ha := h β
        rw [cnf_eval_append, hF_lift, hcnt] at ha
        cases ha

/-! ## Section 2: Parameterized Proof Systems & Parameterized Cook–Reckhow Theorem -/

/-- Nondeterministic fixed-parameter tractability (`para-NP`) on `BinaryMachine`:
`P.lang x = true` iff there exists a proof/witness word `w` of `FPT`-bounded length
`≤ f_w (P.param x) * (x.length + 1) ^ c_w` accepted by `p` within `FPT` time
`f_t (P.param x) * (x.length + 1) ^ c_t`, with soundness holding for all witnesses and fuel. -/
def InParaNP (P : ParamLang) : Prop :=
  ∃ (p : BinaryMachine.Program) (f_w f_t : Nat → Nat) (c_w c_t : Nat),
    (∀ (x w : BWord) (t : Nat),
      BinaryMachine.evaluate p (pairProof x w) t = some true → P.lang x = true) ∧
    (∀ x : BWord, P.lang x = true →
      ∃ w : BWord,
        w.length ≤ f_w (P.param x) * (x.length + 1) ^ c_w ∧
        BinaryMachine.evaluate p (pairProof x w)
          (f_t (P.param x) * (x.length + 1) ^ c_t) = some true)

/-- An `FPT`-bounded proof verifier for parameterized language `P`: a polynomial-time
clocked `BinaryMachine` verifier `V` whose accepting witnesses have length bounded by
`f (param x) * (|x| + 1) ^ c`. -/
def FPTBoundedFor {L : BWord → Bool} (param : BWord → Nat) (V : ClockedVerifierFor L) : Prop :=
  ∃ (f : Nat → Nat) (c : Nat), ∀ x : BWord, L x = true →
    ∃ pf : BWord, pf.length ≤ f (param x) * (x.length + 1) ^ c ∧ V.accepts x pf = true

/-- A parameterized proof system (Dantchev–Martin–Rhodes / Beyersdorff–Galesi–Lauria) for `P`:
a `BinaryMachine` verifier `prog` clocked by an `FPT` bound `f_ver (P.param x) * (|pairProof x pf| + 1) ^ c_ver`,
that is total, sound, and complete for `P.lang`. -/
structure FPTProofSystem (P : ParamLang) where
  -- Underlying `BinaryMachine` verification program.
  prog : BinaryMachine.Program
  -- Parameter-dependent multiplier of the verifier's `FPT` time clock.
  f_ver : Nat → Nat
  -- Polynomial exponent of the verifier's `FPT` time clock.
  c_ver : Nat
  -- Totality of the verifier on all `(x, pf)` within its `FPT` time bound.
  total : ∀ (x pf : BWord), ∃ b : Bool,
    BinaryMachine.evaluate prog (pairProof x pf)
      (f_ver (P.param x) * ((pairProof x pf).length + 1) ^ c_ver) = some b
  -- Soundness: every accepted witness certifies `P.lang x = true`.
  sound : ∀ (x pf : BWord),
    BinaryMachine.evaluate prog (pairProof x pf)
      (f_ver (P.param x) * ((pairProof x pf).length + 1) ^ c_ver) = some true →
    P.lang x = true
  -- Completeness: every `x` with `P.lang x = true` admits at least one accepted proof `pf`.
  complete : ∀ (x : BWord), P.lang x = true →
    ∃ pf : BWord,
      BinaryMachine.evaluate prog (pairProof x pf)
        (f_ver (P.param x) * ((pairProof x pf).length + 1) ^ c_ver) = some true

/-- Acceptance predicate of an `FPTProofSystem P` on instance `x` and proof `pf`. -/
def FPTProofSystem.accepts {P : ParamLang} (S : FPTProofSystem P) (x pf : BWord) : Bool :=
  BinaryMachine.evaluate S.prog (pairProof x pf)
    (S.f_ver (P.param x) * ((pairProof x pf).length + 1) ^ S.c_ver) == some true

/-- `S.accepts x pf = true` iff `S.prog` evaluates `pairProof x pf` to `some true` in `FPT` time. -/
@[simp] theorem FPTProofSystem.accepts_eq_true_iff {P : ParamLang} (S : FPTProofSystem P)
    (x pf : BWord) :
    S.accepts x pf = true ↔
      BinaryMachine.evaluate S.prog (pairProof x pf)
        (S.f_ver (P.param x) * ((pairProof x pf).length + 1) ^ S.c_ver) = some true := by
  simp [FPTProofSystem.accepts]

/-- An `FPTProofSystem P` is `FPT`-bounded when every positive instance admits a proof
of length `≤ f (P.param x) * (x.length + 1) ^ c`. -/
def FPTProofSystem.IsFPTBounded {P : ParamLang} (S : FPTProofSystem P) : Prop :=
  ∃ (f : Nat → Nat) (c : Nat), ∀ x : BWord, P.lang x = true →
    ∃ pf : BWord, pf.length ≤ f (P.param x) * (x.length + 1) ^ c ∧ S.accepts x pf = true

/-- Lift a complete polynomial-time `ClockedVerifierFor P.lang` into an `FPTProofSystem P`. -/
def FPTProofSystem.ofCompleteClockedVerifier (P : ParamLang) (V : ClockedVerifierFor P.lang) :
    FPTProofSystem P where
  prog := V.prog
  f_ver := fun _ => V.c
  c_ver := V.k
  total := fun x pf => V.total (pairProof x pf)
  sound := fun x pf h => V.sound x pf h
  complete := fun x hx => V.complete x hx

/-- Fixed-parameter automatability of a verifier `V` for `P.lang`: some `FPT`-clocked
transducer outputs an accepted proof `pf` whenever `P.lang x = true`. -/
def FPTAutomatable (P : ParamLang) (V : ClockedVerifierFor P.lang) : Prop :=
  ∃ (A : BinaryMachine.Program) (f_t f_w : Nat → Nat) (c_t c_w : Nat),
    ∀ x : BWord, P.lang x = true →
      ∃ pf : BWord,
        evalTransducer A x (f_t (P.param x) * (x.length + 1) ^ c_t) = some pf ∧
        pf.length ≤ f_w (P.param x) * (x.length + 1) ^ c_w ∧
        V.accepts x pf = true

/-- Any `FPTAutomatable` verifier is in particular `FPTBoundedFor P.param`. -/
theorem fptBounded_of_fptAutomatable {P : ParamLang} {V : ClockedVerifierFor P.lang}
    (h : FPTAutomatable P V) : FPTBoundedFor P.param V := by
  rcases h with ⟨_, _, f_w, _, c_w, hA⟩
  exact ⟨f_w, c_w, fun x hx =>
    let ⟨pf, _, hlen, hacc⟩ := hA x hx
    ⟨pf, hlen, hacc⟩⟩

private theorem haltWordOutput_headD_eq_true_iff (p : BinaryMachine.Program)
    (c : BinaryMachine.Config) :
    ((haltWordOutput p c).getD []).headD false = true ↔
      BinaryMachine.haltOutput p c = some true := by
  unfold haltWordOutput isHaltConfig BinaryMachine.haltOutput
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp
  | some ins =>
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.bind_some, Option.getD_some]
        cases hcell : c.2.2.1 with
        | none =>
            simp [tapeWord, readTapePrefix, hcell]
        | some b =>
            cases b <;> simp [tapeWord, readTapePrefix, hcell]
      · simp [ho]

private theorem evalTransducer_headBool_eq_true_iff (p : BinaryMachine.Program)
    (input : BWord) (fuel : Nat) :
    ((evalTransducer p input fuel).getD []).headD false = true ↔
      BinaryMachine.evaluate p input fuel = some true := by
  simpa [evalTransducer, BinaryMachine.evaluate] using
    haltWordOutput_headD_eq_true_iff p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial input)).1

private def paraNPVerifierDec (p : BinaryMachine.Program) (z : BWord) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pf) =>
      match unpackPairProof pf with
      | none => false
      | some (w, pad) =>
          ((evalTransducer p (pairProof x w) (pad.length + 1)).getD []).headD false

private theorem core_paraNPVerifierDec (p : BinaryMachine.Program) :
    CorePolyTimeFn (fun z => [paraNPVerifierDec p z]) := by
  have fx := core_unpackPair_fst core_id
  have fpf := core_unpackPair_snd core_id
  have fw := core_unpackPair_fst fpf
  have fpad := core_unpackPair_snd fpf
  have hin := core_pairProof_of fx fw
  have hev := core_evalTransducerBounded fpad hin p
  have hhd := core_headBool_of hev
  have hok1 := core_unpackPair_ok core_id
  have hok2 := core_unpackPair_ok fpf
  refine (core_andW hok1 (core_andW hok2 hhd)).of_eq fun z => ?_
  dsimp only [paraNPVerifierDec]
  cases hu1 : unpackPairProof z with
  | none => simp
  | some p1 =>
      obtain ⟨x, pf⟩ := p1
      simp only [Option.isSome_some, Bool.true_and]
      cases hu2 : unpackPairProof pf with
      | none => simp
      | some p2 =>
          obtain ⟨w, pad⟩ := p2
          simp

private theorem pairProof_poly_fpt_fuel {x pf : BWord} {fp cp Vc Vk : Nat}
    (hpf : pf.length ≤ fp * (x.length + 1) ^ cp) :
    Vc * ((pairProof x pf).length + 1) ^ Vk ≤
      (Vc * (2 + fp) ^ Vk) * (x.length + 1) ^ (max 1 cp * Vk) := by
  have h1 : 1 ≤ x.length + 1 := by omega
  have hlen : (pairProof x pf).length + 1 ≤ (2 + fp) * (x.length + 1) ^ (max 1 cp) := by
    simp only [pairProof_length]
    have hx : x.length + 1 ≤ (x.length + 1) ^ (max 1 cp) := by
      calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (x.length + 1) ^ (max 1 cp) := Nat.pow_le_pow_right h1 (Nat.le_max_left 1 cp)
    have hpf' : pf.length ≤ fp * (x.length + 1) ^ (max 1 cp) :=
      Nat.le_trans hpf (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (Nat.le_max_right 1 cp)))
    rw [Nat.add_mul]
    omega
  have hpow := Nat.pow_le_pow_left hlen Vk
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul := Nat.mul_le_mul_left Vc hpow
  rwa [← Nat.mul_assoc] at hmul

/-- Any language in `InNP` belongs to `InParaNP` for every parameter function `P.param`. -/
theorem inParaNP_of_inNP {P : ParamLang} (h : SATCertificate.InNP P.lang) : InParaNP P := by
  obtain ⟨V, cp, kp, hpoly⟩ := (inNP_iff_exists_polyBounded_verifier P.lang).mp h
  refine ⟨V.prog, fun _ => cp, fun _ => V.c * (2 + cp) ^ V.k, kp, max 1 kp * V.k, ?_, ?_⟩
  · intro x w t ht
    obtain ⟨b, hb⟩ := V.total (pairProof x w)
    have hbeq : b = true := by
      have heq := evaluate_eq_of_some hb ht
      cases heq
      rfl
    subst hbeq
    exact V.sound x w hb
  · intro x hx
    obtain ⟨pf, hlen, hacc⟩ := hpoly x hx
    have hev := (V.accepts_eq_true_iff x pf).mp hacc
    exact ⟨pf, hlen, evaluate_mono_fuel (pairProof_poly_fpt_fuel hlen) hev⟩

/-- **Parameterized Cook–Reckhow Theorem (Cook–Reckhow Verifier Form):**
a parameterized language `P` belongs to `InParaNP` iff `P.lang` admits a polynomial-time
`ClockedVerifierFor P.lang` whose proofs have `FPT`-bounded length (`FPTBoundedFor P.param V`). -/
theorem inParaNP_iff_exists_fptBounded_verifier (P : ParamLang) :
    InParaNP P ↔ ∃ V : ClockedVerifierFor P.lang, FPTBoundedFor P.param V := by
  constructor
  · rintro ⟨p, f_w, f_t, c_w, c_t, hsound, hcomp⟩
    obtain ⟨prog, c, k, heval⟩ := corePolyTimeFn_bool_to_inP (core_paraNPVerifierDec p)
    have hwitness : ∀ x : BWord, P.lang x = true →
        ∃ pf : BWord,
          pf.length ≤ (2 * f_w (P.param x) + f_t (P.param x) + 1) *
            (x.length + 1) ^ (max c_w c_t) ∧
          BinaryMachine.evaluate prog (pairProof x pf)
            (c * ((pairProof x pf).length + 1) ^ k) = some true := by
      intro x hx
      obtain ⟨w, hw_len, hw_eval⟩ := hcomp x hx
      let pad : BWord := List.replicate (f_t (P.param x) * (x.length + 1) ^ c_t) false
      let pf : BWord := pairProof w pad
      have h1 : 1 ≤ x.length + 1 := by omega
      have hpf_len : pf.length ≤ (2 * f_w (P.param x) + f_t (P.param x) + 1) *
          (x.length + 1) ^ (max c_w c_t) := by
        simp only [pf, pairProof_length, pad, List.length_replicate]
        have hw' : w.length ≤ f_w (P.param x) * (x.length + 1) ^ (max c_w c_t) :=
          Nat.le_trans hw_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (Nat.le_max_left c_w c_t)))
        have ht' : f_t (P.param x) * (x.length + 1) ^ c_t ≤
            f_t (P.param x) * (x.length + 1) ^ (max c_w c_t) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (Nat.le_max_right c_w c_t))
        have hpow : 1 ≤ (x.length + 1) ^ (max c_w c_t) := Nat.one_le_pow _ _ h1
        have h2w : 2 * w.length ≤ (2 * f_w (P.param x)) * (x.length + 1) ^ (max c_w c_t) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hw'
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have hev_p : BinaryMachine.evaluate p (pairProof x w) (pad.length + 1) = some true := by
        have hle : f_t (P.param x) * (x.length + 1) ^ c_t ≤ pad.length + 1 := by
          dsimp only [pad]
          rw [List.length_replicate]
          exact Nat.le_succ _
        exact evaluate_mono_fuel hle hw_eval
      have hdec : paraNPVerifierDec p (pairProof x pf) = true := by
        dsimp only [paraNPVerifierDec]
        rw [unpackPairProof_pairProof]
        dsimp only [pf]
        rw [unpackPairProof_pairProof]
        exact (evalTransducer_headBool_eq_true_iff p (pairProof x w) (pad.length + 1)).mpr hev_p
      have hev_prog : BinaryMachine.evaluate prog (pairProof x pf)
          (c * ((pairProof x pf).length + 1) ^ k) = some true := by
        have h1 := heval (pairProof x pf)
        rwa [hdec] at h1
      exact ⟨pf, hpf_len, hev_prog⟩
    let V : ClockedVerifierFor P.lang :=
      { prog := prog
        c := c
        k := k
        total := fun z => ⟨paraNPVerifierDec p z, heval z⟩
        sound := fun x pf hacc => by
          have hdec : paraNPVerifierDec p (pairProof x pf) = true := by
            have h1 := heval (pairProof x pf)
            rw [hacc] at h1
            injection h1 with h2
            exact h2.symm
          dsimp only [paraNPVerifierDec] at hdec
          rw [unpackPairProof_pairProof] at hdec
          cases hu2 : unpackPairProof pf with
          | none => simp [hu2] at hdec
          | some p2 =>
              obtain ⟨w, pad⟩ := p2
              simp only [hu2] at hdec
              have hev_p := (evalTransducer_headBool_eq_true_iff p (pairProof x w) (pad.length + 1)).mp hdec
              exact hsound x w (pad.length + 1) hev_p
        complete := fun x hx =>
          let ⟨pf, _, hev⟩ := hwitness x hx
          ⟨pf, hev⟩ }
    refine ⟨V, fun k => 2 * f_w k + f_t k + 1, max c_w c_t, fun x hx => ?_⟩
    obtain ⟨pf, hlen, hev⟩ := hwitness x hx
    exact ⟨pf, hlen, (V.accepts_eq_true_iff x pf).mpr hev⟩
  · rintro ⟨V, f_p, c_p, hbound⟩
    refine ⟨V.prog, f_p, fun k => V.c * (2 + f_p k) ^ V.k, c_p, max 1 c_p * V.k, ?_, ?_⟩
    · intro x w t ht
      obtain ⟨b, hb⟩ := V.total (pairProof x w)
      have hbeq : b = true := by
        have heq := evaluate_eq_of_some hb ht
        cases heq
        rfl
      subst hbeq
      exact V.sound x w hb
    · intro x hx
      obtain ⟨pf, hlen, hacc⟩ := hbound x hx
      have hev := (V.accepts_eq_true_iff x pf).mp hacc
      exact ⟨pf, hlen, evaluate_mono_fuel (pairProof_poly_fpt_fuel hlen) hev⟩

/-- **Parameterized Cook–Reckhow Theorem (`FPT`-Clocked Proof System Form):**
`InParaNP P` holds iff `P` admits an `FPTProofSystem P` with `FPT`-bounded proofs (`S.IsFPTBounded`). -/
theorem inParaNP_iff_exists_fptProofSystem (P : ParamLang) :
    InParaNP P ↔ ∃ S : FPTProofSystem P, S.IsFPTBounded := by
  constructor
  · intro h
    obtain ⟨V, f_p, c_p, hbound⟩ := (inParaNP_iff_exists_fptBounded_verifier P).mp h
    let S : FPTProofSystem P :=
      { prog := V.prog
        f_ver := fun _ => V.c
        c_ver := V.k
        total := fun x pf => V.total (pairProof x pf)
        sound := fun x pf hacc => V.sound x pf hacc
        complete := fun x hx => V.complete x hx }
    refine ⟨S, f_p, c_p, fun x hx => ?_⟩
    obtain ⟨pf, hlen, hacc⟩ := hbound x hx
    exact ⟨pf, hlen, (S.accepts_eq_true_iff x pf).mpr ((V.accepts_eq_true_iff x pf).mp hacc)⟩
  · rintro ⟨S, f_p, c_p, hbound⟩
    refine ⟨S.prog, f_p, fun k => S.f_ver k * (2 + f_p k) ^ S.c_ver, c_p, max 1 c_p * S.c_ver,
      ?_, ?_⟩
    · intro x w t ht
      obtain ⟨b, hb⟩ := S.total x w
      have hbeq : b = true := by
        have heq := evaluate_eq_of_some hb ht
        cases heq
        rfl
      subst hbeq
      exact S.sound x w hb
    · intro x hx
      obtain ⟨pf, hlen, hacc⟩ := hbound x hx
      have hev := (S.accepts_eq_true_iff x pf).mp hacc
      exact ⟨pf, hlen, evaluate_mono_fuel (pairProof_poly_fpt_fuel hlen) hev⟩

/-- `InFPT` is closed under complementation via `OptimalProofSystems.invertProgram`. -/
theorem inFPT_complement_iff (L : BWord → Bool) (param : BWord → Nat) :
    InFPT ⟨fun x => !L x, param⟩ ↔ InFPT ⟨L, param⟩ := by
  constructor <;> rintro ⟨p, f, c, hp⟩
  · refine ⟨invertProgram p, fun k => f k + 1, c, fun x => ?_⟩
    have h1 : 1 ≤ (x.length + 1) ^ c := Nat.one_le_pow c (x.length + 1) (by omega)
    have hlen : (f (param x) + 1) * (x.length + 1) ^ c =
        (f (param x) * (x.length + 1) ^ c + ((x.length + 1) ^ c - 1)) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hlen]
    have hmono := evaluate_mono_fuel (Nat.le_add_right _ ((x.length + 1) ^ c - 1)) (hp x)
    exact (evaluate_invertProgram_succ p x _ (L x)).mpr (by simpa [Bool.not_not] using hmono)
  · refine ⟨invertProgram p, fun k => f k + 1, c, fun x => ?_⟩
    have h1 : 1 ≤ (x.length + 1) ^ c := Nat.one_le_pow c (x.length + 1) (by omega)
    have hlen : (f (param x) + 1) * (x.length + 1) ^ c =
        (f (param x) * (x.length + 1) ^ c + ((x.length + 1) ^ c - 1)) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hlen]
    have hmono := evaluate_mono_fuel (Nat.le_add_right _ ((x.length + 1) ^ c - 1)) (hp x)
    exact (evaluate_invertProgram_succ p x _ (!L x)).mpr (by simpa [Bool.not_not] using hmono)

private def fptDeciderVerifierDec (p : BinaryMachine.Program) (z : BWord) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pad) => ((evalTransducer p x (pad.length + 1)).getD []).headD false

private theorem core_fptDeciderVerifierDec (p : BinaryMachine.Program) :
    CorePolyTimeFn (fun z => [fptDeciderVerifierDec p z]) := by
  have fx := core_unpackPair_fst core_id
  have fpad := core_unpackPair_snd core_id
  have hev := core_evalTransducerBounded fpad fx p
  have hhd := core_headBool_of hev
  have hok := core_unpackPair_ok core_id
  refine (core_andW hok hhd).of_eq fun z => ?_
  dsimp only [fptDeciderVerifierDec]
  cases hu : unpackPairProof z with
  | none => simp
  | some pr => obtain ⟨x, pad⟩ := pr; simp

/-- Every problem in `InFPT` admits a polynomial-time verifier with `FPT`-bounded proofs
(namely unary/padded time certificates). -/
theorem inFPT_implies_exists_fptBounded_verifier {P : ParamLang} (h : InFPT P) :
    ∃ V : ClockedVerifierFor P.lang, FPTBoundedFor P.param V := by
  rcases h with ⟨p, f, c, hp⟩
  obtain ⟨prog, cv, kv, heval⟩ := corePolyTimeFn_bool_to_inP (core_fptDeciderVerifierDec p)
  have hcomp : ∀ x : BWord, P.lang x = true →
      ∃ pad : BWord, pad.length ≤ f (P.param x) * (x.length + 1) ^ c ∧
        BinaryMachine.evaluate prog (pairProof x pad)
          (cv * ((pairProof x pad).length + 1) ^ kv) = some true := by
    intro x hx
    let pad : BWord := List.replicate (f (P.param x) * (x.length + 1) ^ c) false
    have hev_p : BinaryMachine.evaluate p x (pad.length + 1) = some true := by
      have hx' := hp x
      rw [hx] at hx'
      have hle : f (P.param x) * (x.length + 1) ^ c ≤ pad.length + 1 := by
        dsimp only [pad]; rw [List.length_replicate]; exact Nat.le_succ _
      exact evaluate_mono_fuel hle hx'
    have hdec : fptDeciderVerifierDec p (pairProof x pad) = true := by
      dsimp only [fptDeciderVerifierDec]
      rw [unpackPairProof_pairProof]
      exact (evalTransducer_headBool_eq_true_iff p x (pad.length + 1)).mpr hev_p
    have hev_prog : BinaryMachine.evaluate prog (pairProof x pad)
        (cv * ((pairProof x pad).length + 1) ^ kv) = some true := by
      have h1 := heval (pairProof x pad)
      rwa [hdec] at h1
    exact ⟨pad, by simp [pad], hev_prog⟩
  let V : ClockedVerifierFor P.lang :=
    { prog := prog
      c := cv
      k := kv
      total := fun z => ⟨fptDeciderVerifierDec p z, heval z⟩
      sound := fun x pad hacc => by
        have hdec : fptDeciderVerifierDec p (pairProof x pad) = true := by
          have h1 := heval (pairProof x pad)
          rw [hacc] at h1
          injection h1 with h2
          exact h2.symm
        dsimp only [fptDeciderVerifierDec] at hdec
        rw [unpackPairProof_pairProof] at hdec
        have hev_p := (evalTransducer_headBool_eq_true_iff p x (pad.length + 1)).mp hdec
        exact (evaluate_eq_of_some hev_p (hp x)).symm
      complete := fun x hx =>
        let ⟨pad, _, hev⟩ := hcomp x hx
        ⟨pad, hev⟩ }
  refine ⟨V, f, c, fun x hx => ?_⟩
  obtain ⟨pad, hlen, hev⟩ := hcomp x hx
  exact ⟨pad, hlen, (V.accepts_eq_true_iff x pad).mpr hev⟩

/-- Every `InFPT` problem belongs to `InParaNP`. -/
theorem inParaNP_of_inFPT {P : ParamLang} (h : InFPT P) : InParaNP P :=
  (inParaNP_iff_exists_fptBounded_verifier P).mpr (inFPT_implies_exists_fptBounded_verifier h)

/-! ### Canonical `co-W[SAT]` (`weightedUnsatParamLang`) and `co-W[P]` (`wmcUnsatParamLang`) -/

/-- A CNF formula paired with an explicit weight bound `k`. -/
structure WeightedCNFInstance where
  -- Number of propositional variables.
  n : Nat
  -- Target CNF formula over `Fin n`.
  clauses : CNF n
  -- Maximum allowed Hamming weight of a satisfying assignment.
  k : Nat

/-- Self-delimiting `BWord` encoding of a `WeightedCNFInstance`. -/
def encWeightedCNF (I : WeightedCNFInstance) : BWord :=
  pairWord (unary I.n) (pairWord (unary I.k) (encodeCNFW I.clauses))

private theorem unary_inj {a b : Nat} (h : unary a = unary b) : a = b := by
  have hu := congrArg (fun w => parseUnary (w ++ [])) h
  simp only [parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hu
  exact hu.1

private theorem pairWord_of_unpair {z a b : BWord} (hu : unpairWord z = some (a, b)) :
    pairWord a b = z := by
  have hp := pairWord_of_unpair_isSome (by rw [hu]; rfl)
  have hu' := congrArg unpairWord hp
  rw [hu, unpairWord_pairWord] at hu'
  injection hu' with hpair
  injection hpair with ha hb
  rw [ha, hb]
  exact hp.symm

private theorem encodeLitW_inj {n : Nat} {l₁ l₂ : Lit n}
    (h : encodeLitW l₁ = encodeLitW l₂) : l₁ = l₂ := by
  dsimp only [encodeLitW] at h
  have hu := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hu
  rcases hu with ⟨hs, hv⟩
  have hsign : l₁.sign = l₂.sign := by injection hs
  have hvar : l₁.var = l₂.var := Fin.ext (unary_inj hv)
  cases l₁; cases l₂; simp_all

private theorem encodeClauseW_inj {n : Nat} {c₁ c₂ : Clause n}
    (h : encodeClauseW c₁ = encodeClauseW c₂) : c₁ = c₂ := by
  dsimp only [encodeClauseW] at h
  have hd := congrArg decodePairList h
  simp only [decodePairList_encode, Option.some.injEq] at hd
  exact List.map_injective_iff.mpr (fun _ _ => encodeLitW_inj) hd

private theorem encodeCNFW_inj {n : Nat} {F₁ F₂ : CNF n}
    (h : encodeCNFW F₁ = encodeCNFW F₂) : F₁ = F₂ := by
  dsimp only [encodeCNFW] at h
  have hd := congrArg decodePairList h
  simp only [decodePairList_encode, Option.some.injEq] at hd
  exact List.map_injective_iff.mpr (fun _ _ => encodeClauseW_inj) hd

/-- `encWeightedCNF` is injective on `WeightedCNFInstance`. -/
theorem encWeightedCNF_inj {I J : WeightedCNFInstance} (h : encWeightedCNF I = encWeightedCNF J) :
    I = J := by
  obtain ⟨n₁, F₁, k₁⟩ := I
  obtain ⟨n₂, F₂, k₂⟩ := J
  dsimp only [encWeightedCNF] at h
  have h1 := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h1
  rcases h1 with ⟨hn, hrest⟩
  have hn_eq : n₁ = n₂ := unary_inj hn
  subst hn_eq
  have h2 := congrArg unpairWord hrest
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨hk, hc⟩
  have hk_eq : k₁ = k₂ := unary_inj hk
  have hc_eq : F₁ = F₂ := encodeCNFW_inj hc
  subst hk_eq; subst hc_eq; rfl

/-- Computable recognizer checking whether `x : BWord` is a well-formed `encWeightedCNF I` encoding. -/
def isValidEncWeightedCNF (x : BWord) : Bool :=
  match unpairWord x with
  | none => false
  | some (nW, r1) =>
      match unpairWord r1 with
      | none => false
      | some (kW, cnfW) => isUnaryWordBool kW && checkRawCNFW nW cnfW

/-- Exact characterization: `isValidEncWeightedCNF x = true` iff `x = encWeightedCNF I` for some `I`. -/
theorem isValidEncWeightedCNF_iff (x : BWord) :
    isValidEncWeightedCNF x = true ↔ ∃ I : WeightedCNFInstance, encWeightedCNF I = x := by
  constructor
  · intro h
    dsimp only [isValidEncWeightedCNF] at h
    cases hu1 : unpairWord x with
    | none => simp [hu1] at h
    | some p1 =>
        obtain ⟨nW, r1⟩ := p1
        simp only [hu1] at h
        cases hu2 : unpairWord r1 with
        | none => simp [hu2] at h
        | some p2 =>
            obtain ⟨kW, cnfW⟩ := p2
            simp only [hu2, Bool.and_eq_true] at h
            obtain ⟨hk, hcnf⟩ := h
            obtain ⟨k, rfl⟩ := (isUnaryWordBool_iff kW).mp hk
            obtain ⟨n, F, rfl, rfl⟩ := (checkRawCNFW_iff).mp hcnf
            refine ⟨⟨n, F, k⟩, ?_⟩
            dsimp only [encWeightedCNF]
            rw [pairWord_of_unpair hu2, pairWord_of_unpair hu1]
  · rintro ⟨I, rfl⟩
    dsimp only [isValidEncWeightedCNF, encWeightedCNF]
    simp only [unpairWord_pairWord, Bool.and_eq_true]
    exact ⟨(isUnaryWordBool_iff _).mpr ⟨I.k, rfl⟩, (checkRawCNFW_iff).mpr ⟨I.n, I.clauses, rfl, rfl⟩⟩

private theorem core_isValidEncWeightedCNF :
    CorePolyTimeFn (fun x => [isValidEncWeightedCNF x]) := by
  have h1 := core_unpair_isSome_of core_id
  have fnW := core_fst_of core_id
  have fr1 := core_snd_of core_id
  have h2 := core_unpair_isSome_of fr1
  have fkW := core_fst_of fr1
  have fcnfW := core_snd_of fr1
  have hk := core_comp core_isUnaryWordBool fkW
  have hcnf := core_comp core_checkRawCNFW (core_pair fnW fcnfW)
  refine (core_andW h1 (core_andW h2 (core_andW hk hcnf))).of_eq fun x => ?_
  dsimp only [isValidEncWeightedCNF]
  cases hu1 : unpairWord x with
  | none => simp
  | some p1 =>
      obtain ⟨nW, r1⟩ := p1
      have hfn : fstWord x = nW := by rw [← pairWord_of_unpair hu1, fstWord_pairWord]
      have hfr : sndWord x = r1 := by rw [← pairWord_of_unpair hu1, sndWord_pairWord]
      simp only [Option.isSome_some, Bool.true_and, hfr]
      cases hu2 : unpairWord r1 with
      | none => simp
      | some p2 =>
          obtain ⟨kW, cnfW⟩ := p2
          have hfk : fstWord r1 = kW := by rw [← pairWord_of_unpair hu2, fstWord_pairWord]
          have hfc : sndWord r1 = cnfW := by rw [← pairWord_of_unpair hu2, sndWord_pairWord]
          simp [hfn, hfk, hfc, fstWord_pairWord, sndWord_pairWord]

/-- Canonical parameterized problem `W[SAT]`: given `(F, k)`, decide whether `WeightBoundedSat F k`. -/
noncomputable def weightedSatParamLang : ParamLang :=
  open Classical in
  { lang := fun x =>
      if h : ∃ I : WeightedCNFInstance, encWeightedCNF I = x then
        decide (WeightBoundedSat h.choose.clauses h.choose.k)
      else false
    param := fun x =>
      if h : ∃ I : WeightedCNFInstance, encWeightedCNF I = x then
        h.choose.k
      else 0 }

/-- Complement of `weightedSatParamLang` (`co-W[SAT]` including malformed strings as `true`). -/
noncomputable def coWSatParamLang : ParamLang :=
  ⟨fun x => !weightedSatParamLang.lang x, weightedSatParamLang.param⟩

/-- Canonical `co-W[SAT]` restricted to well-formed `encWeightedCNF` instances (`WeightBoundedUnsat`). -/
noncomputable def weightedUnsatParamLang : ParamLang :=
  open Classical in
  { lang := fun x =>
      if h : ∃ I : WeightedCNFInstance, encWeightedCNF I = x then
        decide (WeightBoundedUnsat h.choose.clauses h.choose.k)
      else false
    param := fun x =>
      if h : ∃ I : WeightedCNFInstance, encWeightedCNF I = x then
        h.choose.k
      else 0 }

/-- Exact specification of `weightedSatParamLang` on `encWeightedCNF I`. -/
theorem weightedSatParamLang_lang_enc_iff (I : WeightedCNFInstance) :
    weightedSatParamLang.lang (encWeightedCNF I) = true ↔ WeightBoundedSat I.clauses I.k := by
  classical
  dsimp only [weightedSatParamLang]
  split_ifs with h
  · have hI : h.choose = I := encWeightedCNF_inj h.choose_spec
    rw [hI, decide_eq_true_eq]
  · exact False.elim (h ⟨I, rfl⟩)

/-- Exact specification of `weightedSatParamLang.param` on `encWeightedCNF I`. -/
@[simp] theorem weightedSatParamLang_param_enc (I : WeightedCNFInstance) :
    weightedSatParamLang.param (encWeightedCNF I) = I.k := by
  dsimp only [weightedSatParamLang]
  split_ifs with h
  · exact congrArg WeightedCNFInstance.k (encWeightedCNF_inj h.choose_spec)
  · exact False.elim (h ⟨I, rfl⟩)

/-- Exact specification of `weightedUnsatParamLang` on `encWeightedCNF I`. -/
theorem weightedUnsatParamLang_lang_enc_iff (I : WeightedCNFInstance) :
    weightedUnsatParamLang.lang (encWeightedCNF I) = true ↔ WeightBoundedUnsat I.clauses I.k := by
  classical
  dsimp only [weightedUnsatParamLang]
  split_ifs with h
  · have hI : h.choose = I := encWeightedCNF_inj h.choose_spec
    rw [hI, decide_eq_true_eq]
  · exact False.elim (h ⟨I, rfl⟩)

/-- Exact specification of `weightedUnsatParamLang.param` on `encWeightedCNF I`. -/
@[simp] theorem weightedUnsatParamLang_param_enc (I : WeightedCNFInstance) :
    weightedUnsatParamLang.param (encWeightedCNF I) = I.k := by
  dsimp only [weightedUnsatParamLang]
  split_ifs with h
  · exact congrArg WeightedCNFInstance.k (encWeightedCNF_inj h.choose_spec)
  · exact False.elim (h ⟨I, rfl⟩)

/-- On malformed words, `weightedUnsatParamLang.lang` evaluates to `false`. -/
theorem weightedUnsatParamLang_lang_of_not_enc {x : BWord}
    (h : ¬ ∃ I : WeightedCNFInstance, encWeightedCNF I = x) :
    weightedUnsatParamLang.lang x = false := by
  dsimp only [weightedUnsatParamLang]
  split_ifs
  rfl

private theorem weightedUnsat_eq_valid_and_coWSat (x : BWord) :
    weightedUnsatParamLang.lang x = (isValidEncWeightedCNF x && coWSatParamLang.lang x) := by
  by_cases hx : ∃ I : WeightedCNFInstance, encWeightedCNF I = x
  · obtain ⟨I, rfl⟩ := hx
    have hv : isValidEncWeightedCNF (encWeightedCNF I) = true :=
      (isValidEncWeightedCNF_iff _).mpr ⟨I, rfl⟩
    rw [hv, Bool.true_and]
    cases hu : weightedUnsatParamLang.lang (encWeightedCNF I) <;>
      cases hs : weightedSatParamLang.lang (encWeightedCNF I)
    · have h1 := (weightBoundedUnsat_iff_not_sat I.clauses I.k).mpr
        (fun hsat => by have := (weightedSatParamLang_lang_enc_iff I).mpr hsat; simp_all)
      have := (weightedUnsatParamLang_lang_enc_iff I).mpr h1
      simp_all
    · simp [coWSatParamLang, hs]
    · simp [coWSatParamLang, hs]
    · have hunsat := (weightedUnsatParamLang_lang_enc_iff I).mp hu
      have hsat := (weightedSatParamLang_lang_enc_iff I).mp hs
      exact False.elim (((weightBoundedUnsat_iff_not_sat I.clauses I.k).mp hunsat) hsat)
  · have hv : isValidEncWeightedCNF x = false := by
      cases hv' : isValidEncWeightedCNF x with
      | false => rfl
      | true => exact False.elim (hx ((isValidEncWeightedCNF_iff x).mp hv'))
    rw [weightedUnsatParamLang_lang_of_not_enc hx, hv, Bool.false_and]

private theorem weightedUnsat_param_eq (x : BWord) :
    weightedUnsatParamLang.param x = weightedSatParamLang.param x := rfl

/-- Canonical `co-W[P]` problem: complement of `wmcsatParamLang` (whether a monotone circuit
has no satisfying assignment of weight `≤ k`). -/
noncomputable def wmcUnsatParamLang : ParamLang :=
  ⟨fun x => !wmcsatParamLang.lang x, wmcsatParamLang.param⟩

/-- **Parameterized Cook–Reckhow Theorem for `co-W[SAT]` (`weightedUnsatParamLang`):**
`co-W[SAT]` admits an `FPT`-bounded proof system iff `weightedUnsatParamLang ∈ InParaNP`. -/
theorem exists_fptProofSystem_for_weightedUnsat_iff :
    (∃ S : FPTProofSystem weightedUnsatParamLang, S.IsFPTBounded) ↔
      InParaNP weightedUnsatParamLang :=
  (inParaNP_iff_exists_fptProofSystem weightedUnsatParamLang).symm

/-- **Parameterized Cook–Reckhow Theorem for `co-W[SAT]` (Clocked Verifier Form).** -/
theorem exists_fptVerifier_for_weightedUnsat_iff :
    (∃ V : ClockedVerifierFor weightedUnsatParamLang.lang,
        FPTBoundedFor weightedUnsatParamLang.param V) ↔
      InParaNP weightedUnsatParamLang :=
  (inParaNP_iff_exists_fptBounded_verifier weightedUnsatParamLang).symm

/-- **Parameterized Cook–Reckhow Theorem for `co-W[P]` (`wmcUnsatParamLang`):**
`co-W[P]` admits an `FPT`-bounded proof system iff `wmcUnsatParamLang ∈ InParaNP`. -/
theorem exists_fptProofSystem_for_wmcUnsat_iff :
    (∃ S : FPTProofSystem wmcUnsatParamLang, S.IsFPTBounded) ↔
      InParaNP wmcUnsatParamLang :=
  (inParaNP_iff_exists_fptProofSystem wmcUnsatParamLang).symm

/-- `coWSatParamLang` is in `InFPT` iff `weightedSatParamLang` is in `InFPT`. -/
theorem inFPT_weightedSat_iff_coWSat :
    InFPT coWSatParamLang ↔ InFPT weightedSatParamLang :=
  inFPT_complement_iff weightedSatParamLang.lang weightedSatParamLang.param

/-- `wmcUnsatParamLang` (`co-W[P]`) is in `InFPT` iff `wmcsatParamLang` (`W[P]`) is in `InFPT`. -/
theorem inFPT_wmcUnsat_iff_wmcsat :
    InFPT wmcUnsatParamLang ↔ InFPT wmcsatParamLang :=
  inFPT_complement_iff wmcsatParamLang.lang wmcsatParamLang.param

private def coWSatWithValidDec (p : BinaryMachine.Program) (z : BWord) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pad) =>
      isValidEncWeightedCNF x && ((evalTransducer p x (pad.length + 1)).getD []).headD false

private theorem core_coWSatWithValidDec (p : BinaryMachine.Program) :
    CorePolyTimeFn (fun z => [coWSatWithValidDec p z]) := by
  have fx := core_unpackPair_fst core_id
  have fpad := core_unpackPair_snd core_id
  have hval := core_comp core_isValidEncWeightedCNF fx
  have hhd := core_headBool_of (core_evalTransducerBounded fpad fx p)
  have hok := core_unpackPair_ok core_id
  refine (core_andW hok (core_andW hval hhd)).of_eq fun z => ?_
  dsimp only [coWSatWithValidDec]
  cases hu : unpackPairProof z with
  | none => simp
  | some pr => obtain ⟨x, pad⟩ := pr; simp

/-- If `weightedSatParamLang` (`W[SAT]`) is in `InFPT`, then `weightedUnsatParamLang` (`co-W[SAT]`)
belongs to `InParaNP` and hence admits an `FPT`-bounded proof system. -/
theorem inParaNP_weightedUnsat_of_inFPT_weightedSat (h : InFPT weightedSatParamLang) :
    InParaNP weightedUnsatParamLang := by
  obtain ⟨p, f, c, hp⟩ := inFPT_weightedSat_iff_coWSat.mpr h
  obtain ⟨prog, cv, kv, heval⟩ := corePolyTimeFn_bool_to_inP (core_coWSatWithValidDec p)
  have hcomp : ∀ x : BWord, weightedUnsatParamLang.lang x = true →
      ∃ pad : BWord,
        pad.length ≤ f (weightedUnsatParamLang.param x) * (x.length + 1) ^ c ∧
        BinaryMachine.evaluate prog (pairProof x pad)
          (cv * ((pairProof x pad).length + 1) ^ kv) = some true := by
    intro x hx
    rw [weightedUnsat_eq_valid_and_coWSat, Bool.and_eq_true] at hx
    let pad : BWord := List.replicate (f (weightedUnsatParamLang.param x) * (x.length + 1) ^ c) false
    have hco : coWSatParamLang.lang x = true := hx.2
    have hp_x := hp x
    change BinaryMachine.evaluate p x (f (weightedUnsatParamLang.param x) * (x.length + 1) ^ c) =
      some (coWSatParamLang.lang x) at hp_x
    rw [hco] at hp_x
    have hev_p : BinaryMachine.evaluate p x (pad.length + 1) = some true := by
      have hle : f (weightedUnsatParamLang.param x) * (x.length + 1) ^ c ≤ pad.length + 1 := by
        dsimp only [pad]; rw [List.length_replicate]; exact Nat.le_succ _
      exact evaluate_mono_fuel hle hp_x
    have hdec : coWSatWithValidDec p (pairProof x pad) = true := by
      dsimp only [coWSatWithValidDec]
      rw [unpackPairProof_pairProof]
      simp only [Bool.and_eq_true, hx.1, true_and]
      exact (evalTransducer_headBool_eq_true_iff p x (pad.length + 1)).mpr hev_p
    have hev_prog : BinaryMachine.evaluate prog (pairProof x pad)
        (cv * ((pairProof x pad).length + 1) ^ kv) = some true := by
      have h1 := heval (pairProof x pad)
      rwa [hdec] at h1
    exact ⟨pad, by simp [pad], hev_prog⟩
  let V : ClockedVerifierFor weightedUnsatParamLang.lang :=
    { prog := prog
      c := cv
      k := kv
      total := fun z => ⟨coWSatWithValidDec p z, heval z⟩
      sound := fun x pad hacc => by
        have hdec : coWSatWithValidDec p (pairProof x pad) = true := by
          have h1 := heval (pairProof x pad)
          rw [hacc] at h1
          injection h1 with h2
          exact h2.symm
        dsimp only [coWSatWithValidDec] at hdec
        rw [unpackPairProof_pairProof] at hdec
        simp only [Bool.and_eq_true] at hdec
        have hev_p := (evalTransducer_headBool_eq_true_iff p x (pad.length + 1)).mp hdec.2
        have heq := evaluate_eq_of_some hev_p (hp x)
        rw [weightedUnsat_eq_valid_and_coWSat, hdec.1, ← heq]
        rfl
      complete := fun x hx =>
        let ⟨pad, _, hev⟩ := hcomp x hx
        ⟨pad, hev⟩ }
  refine (inParaNP_iff_exists_fptBounded_verifier weightedUnsatParamLang).mpr ⟨V, f, c, fun x hx => ?_⟩
  obtain ⟨pad, hlen, hev⟩ := hcomp x hx
  exact ⟨pad, hlen, (V.accepts_eq_true_iff x pad).mpr hev⟩

/-! ## Section 3: Parameterized Proof Systems `FPTTreeRes`, `FPTDAGRes`, `FPTCP`, & Simulations -/

/-- A weight-`k` tree-like resolution refutation of `F`: a `TreeResTree` deriving `[]`
whose leaves lie in `F` or are weight-`(k + 1)` blocking clauses (`weightAtMostKAxioms n k`). -/
structure WeightedTreeResProof {n : Nat} (F : CNF n) (k : Nat) where
  -- Underlying resolution derivation tree.
  tree : TreeResTree n
  -- Validity of every leaf and internal resolution step against `F ++ weightAtMostKAxioms n k`.
  valid : tree.isValid (F ++ weightAtMostKAxioms n k) = true
  -- Root clause is the empty contradiction `[]`.
  root_nil : tree.rootClause = []

/-- Proof size (`t.tree.size`) of a `WeightedTreeResProof`. -/
def WeightedTreeResProof.size {n : Nat} {F : CNF n} {k : Nat} (t : WeightedTreeResProof F k) : Nat :=
  t.tree.size

/-- Number of leaves (`t.tree.leaves`) of a `WeightedTreeResProof`. -/
def WeightedTreeResProof.leaves {n : Nat} {F : CNF n} {k : Nat} (t : WeightedTreeResProof F k) : Nat :=
  t.tree.leaves

/-- View a `WeightedTreeResProof F k` directly as a `TreeResProof (F ++ weightAtMostKAxioms n k)`. -/
def WeightedTreeResProof.toTreeResProof {n : Nat} {F : CNF n} {k : Nat}
    (t : WeightedTreeResProof F k) : TreeResProof (F ++ weightAtMostKAxioms n k) where
  tree := t.tree
  valid := t.valid
  root_nil := t.root_nil

private theorem treeResTree_isValid_mono {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) :
    ∀ t : TreeResTree n, t.isValid cnf₁ = true → t.isValid cnf₂ = true
  | .leaf c, hv => decide_eq_true (hsub c (of_decide_eq_true hv))
  | .resolve v c l r, hv => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨⟨⟨⟨treeResTree_isValid_mono hsub l hv.1.1.1.1.1,
        treeResTree_isValid_mono hsub r hv.1.1.1.1.2⟩,
        hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩

/-- Lift an ordinary `TreeResProof F` to a `WeightedTreeResProof F k` of identical size. -/
def WeightedTreeResProof.ofTreeResProof {n : Nat} {F : CNF n} {k : Nat}
    (t : TreeResProof F) : WeightedTreeResProof F k where
  tree := t.tree
  valid := treeResTree_isValid_mono (fun _ hc => List.mem_append_left _ hc) t.tree t.valid
  root_nil := t.root_nil

/-- Soundness of `WeightedTreeResProof`: any refutation certifies `WeightBoundedUnsat F k`. -/
theorem WeightedTreeResProof.sound {n : Nat} {F : CNF n} {k : Nat}
    (t : WeightedTreeResProof F k) : WeightBoundedUnsat F k :=
  (weightBoundedUnsat_iff_augmented_unsat F k).mpr (treeRes_sound t.valid t.root_nil)

/-- A weight-`k` DPLL decision-tree refutation of `F`: a `DPLLTree` whose branches terminate
when falsifying a clause of `F` or falsifying a weight-`≤ k` blocking clause. -/
structure WeightedDPLLRefutation {n : Nat} (F : CNF n) (k : Nat) where
  -- Underlying DPLL backtracking tree.
  tree : DPLLTree n
  -- Validity starting from `emptyAssign n` against `F ++ weightAtMostKAxioms n k`.
  valid : tree.isValid (F ++ weightAtMostKAxioms n k) (emptyAssign n) = true

/-- Number of leaves (`d.tree.leaves`) of a `WeightedDPLLRefutation`. -/
def WeightedDPLLRefutation.leaves {n : Nat} {F : CNF n} {k : Nat}
    (d : WeightedDPLLRefutation F k) : Nat :=
  d.tree.leaves

/-- Soundness of `WeightedDPLLRefutation`: any DPLL refutation certifies `WeightBoundedUnsat F k`. -/
theorem WeightedDPLLRefutation.sound {n : Nat} {F : CNF n} {k : Nat}
    (d : WeightedDPLLRefutation F k) : WeightBoundedUnsat F k :=
  (weightBoundedUnsat_iff_augmented_unsat F k).mpr (dpll_sound d.valid)

/-- Whenever a partial assignment `ρ` sets at least `k + 1` variables to `true`, there exists
a strict weight-blocking clause `c` (`isStrictWeightClause k c = true`) falsified by `ρ`. -/
theorem exists_strictWeightClause_falsifiedBy_of_ge {n k : Nat} (ρ : PartialAssign n)
    (hk : k + 1 ≤ (List.finRange n).countP (fun v => ρ v == some true)) :
    ∃ c : Clause n, isStrictWeightClause k c = true ∧ c.falsifiedBy ρ = true := by
  let trueVars := (List.finRange n).filter (fun v => ρ v == some true)
  have hlen : k + 1 ≤ trueVars.length := by
    simpa only [List.countP_eq_length_filter] using hk
  let vs := trueVars.take (k + 1)
  have hvs_len : vs.length = k + 1 := List.length_take_of_le hlen
  have htrue_pw : trueVars.Pairwise (fun a b => a.val < b.val) :=
    (pairwise_lt_finRange n).filter _
  have hvs_pw : vs.Pairwise (fun a b => a.val < b.val) :=
    htrue_pw.sublist (List.take_sublist _ _)
  refine ⟨vs.map (fun v => ⟨v, false⟩), ?_, ?_⟩
  · dsimp only [isStrictWeightClause]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simp [hvs_len], (pairwise_iff_strictlyIncreasing vs).mp hvs_pw⟩
  · rw [Clause.falsifiedBy, List.all_eq_true]
    intro l hl
    obtain ⟨v, hv_vs, rfl⟩ := List.mem_map.mp hl
    have hv_in : v ∈ trueVars := List.mem_of_mem_take hv_vs
    have hρv : ρ v = some true := of_decide_eq_true (by simpa [trueVars] using (List.mem_filter.mp hv_in).2)
    simp [Lit.falsifiedBy, hρv]

/-- Leaf-preserving equivalence between `WeightedTreeResProof F k` and `WeightedDPLLRefutation F k`. -/
theorem weightedTreeRes_dpll_equivalence {n : Nat} (F : CNF n) (k : Nat) :
    (∀ p : WeightedTreeResProof F k, ∃ d : WeightedDPLLRefutation F k,
      d.leaves ≤ p.leaves ∧ d.leaves ≤ p.size) ∧
    (∀ d : WeightedDPLLRefutation F k, ∃ p : WeightedTreeResProof F k,
      p.leaves ≤ d.leaves) := by
  have h := treeRes_dpll_equivalence (F ++ weightAtMostKAxioms n k)
  constructor
  · intro p
    obtain ⟨d, hd1, hd2⟩ := h.1 p.toTreeResProof
    exact ⟨⟨d.tree, d.valid⟩, hd1, hd2⟩
  · intro d
    obtain ⟨p, hp⟩ := h.2 ⟨d.tree, d.valid⟩
    exact ⟨⟨p.tree, p.valid, p.root_nil⟩, hp⟩

/-- A weight-`k` DAG resolution refutation of `F`: a `DAGResProof` over `F ++ weightAtMostKAxioms n k`. -/
structure WeightedDAGResProof {n : Nat} (F : CNF n) (k : Nat) where
  -- Underlying DAG resolution proof over the weight-augmented CNF.
  proof : DAGResProof (F ++ weightAtMostKAxioms n k)

/-- Proof size (`π.proof.size`) of a `WeightedDAGResProof`. -/
def WeightedDAGResProof.size {n : Nat} {F : CNF n} {k : Nat} (π : WeightedDAGResProof F k) : Nat :=
  π.proof.size

/-- Soundness of `WeightedDAGResProof`: any refutation certifies `WeightBoundedUnsat F k`. -/
theorem WeightedDAGResProof.sound {n : Nat} {F : CNF n} {k : Nat}
    (π : WeightedDAGResProof F k) : WeightBoundedUnsat F k :=
  (weightBoundedUnsat_iff_augmented_unsat F k).mpr (dagRes_sound π.proof)

/-- Linear embedding of `WeightedTreeResProof F k` into `WeightedDAGResProof F k`. -/
theorem weightedTreeRes_embeds_in_weightedDAGRes {n : Nat} {F : CNF n} {k : Nat}
    (t : WeightedTreeResProof F k) :
    ∃ π : WeightedDAGResProof F k, π.size ≤ t.size := by
  obtain ⟨π, hle, _⟩ := treeRes_embeds_in_dagRes t.toTreeResProof
  exact ⟨⟨π⟩, hle⟩

/-- Monotonicity of `dagStepsValid` under axiom weakening `cnf₁ ⊆ cnf₂`. -/
theorem dagStepsValid_lift {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) :
    ∀ (prev : List (Clause n)) (steps : List (DAGResStep n)),
      dagStepsValid cnf₁ prev steps = true → dagStepsValid cnf₂ prev steps = true
  | _, [], hv => hv
  | prev, s :: ss, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
      have hs : s.isValid cnf₂ prev = true := by
        cases s with
        | axiomClause c =>
            exact decide_eq_true (hsub c (of_decide_eq_true hv.1))
        | weaken idx c => exact hv.1
        | resolve v iL iR c => exact hv.1
      exact ⟨hs, dagStepsValid_lift hsub (prev ++ [s.clause]) ss hv.2⟩

/-- Lift an ordinary `DAGResProof F` into `WeightedDAGResProof F k` of identical size. -/
def WeightedDAGResProof.ofDAGResProof {n : Nat} {F : CNF n} {k : Nat}
    (π : DAGResProof F) : WeightedDAGResProof F k where
  proof :=
    { steps := π.steps
      valid := dagStepsValid_lift (fun _ hc => List.mem_append_left _ hc) [] π.steps π.valid
      nonempty := π.nonempty
      last_nil := π.last_nil }

/-! ### Weight-`k` Cutting Planes (`WeightCPProof F k`) and Simulation of `WeightedDAGResProof` -/

/-- The single linear weight inequality `∑_{i=0}^{n-1} (-1) · x_i ≥ -k` encoding `wt(x) ≤ k`. -/
def weightLeCPLineq (n k : Nat) : CPLineq n :=
  ⟨fun _ => -1, -(k : Int)⟩

private theorem intSum_listWeight_neg {n : Nat} (α : Assignment n) :
    intSum (List.finRange n) (fun i => if α i then (-1 : Int) else 0) = -(listWeight α : Int) := by
  dsimp only [listWeight]
  induction (List.finRange n) with
  | nil => simp [intSum_nil]
  | cons v vs ih =>
      rw [intSum_cons, List.countP_cons, ih]
      cases hα : α v
      · simp [hα]
      · simp [hα]

/-- Exact semantic equivalence: `(weightLeCPLineq n k).eval α = true ↔ listWeight α ≤ k`. -/
theorem weightLeCPLineq_eval_true_iff {n k : Nat} (α : Assignment n) :
    (weightLeCPLineq n k).eval α = true ↔ listWeight α ≤ k := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs, weightLeCPLineq]
  rw [intSum_listWeight_neg α]
  omega

/-- Derivation step of weight-`k` Cutting Planes (`FPTCP`): standard Cutting Planes rules
plus the single linear weight axiom `axiomWeight` (`∑ x_i ≤ k`). -/
inductive WeightCPStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomClause (c : Clause n)
  | axiomWeight
  | add (i j : Nat)
  | scale (m : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)
  deriving DecidableEq, Repr

/-- Inequality derived by a single `WeightCPStep n` against weight bound `k` and prefix `prev`. -/
def WeightCPStep.ineq {n : Nat} (k : Nat) (prev : List (CPLineq n)) : WeightCPStep n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomClause c => clauseToCPLineq c
  | .axiomWeight => weightLeCPLineq n k
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale m i => (prev.getD i (.zero n)).scale m
  | .div d i => (prev.getD i (.zero n)).div d

/-- Sequential validity check for a single `WeightCPStep n`. -/
def WeightCPStep.isValid {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) : WeightCPStep n → Bool
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomClause c => decide (c ∈ cnf)
  | .axiomWeight => true
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .div d i =>
      decide (i < prev.length) && decide (0 < d) &&
      (List.finRange n).all (fun v => (prev.getD i (.zero n)).coeffs v % (d : Int) == 0)

/-- Execute a list of `WeightCPStep`s, accumulating all derived inequalities. -/
def weightCPRun {n : Nat} (k : Nat) (prev : List (CPLineq n)) : List (WeightCPStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => weightCPRun k (prev ++ [s.ineq k prev]) ss

/-- Sequential validity checker for a list of `WeightCPStep`s. -/
def weightCPStepsValid {n : Nat} (k : Nat) (cnf : CNF n) (prev : List (CPLineq n)) :
    List (WeightCPStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && weightCPStepsValid k cnf (prev ++ [s.ineq k prev]) ss

/-- Length of `weightCPRun k prev ss` equals `prev.length + ss.length`. -/
theorem weightCPRun_length {n : Nat} (k : Nat) (prev : List (CPLineq n)) (ss : List (WeightCPStep n)) :
    (weightCPRun k prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [weightCPRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix preservation of `weightCPRun k prev ss`. -/
theorem weightCPRun_getD_lt {n : Nat} (k : Nat) (prev : List (CPLineq n)) (ss : List (WeightCPStep n))
    {i : Nat} (hi : i < prev.length) :
    (weightCPRun k prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      rw [weightCPRun, ih (prev ++ [s.ineq k prev]) (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- `weightCPRun` distributes over append `s₁ ++ s₂`. -/
theorem weightCPRun_append {n : Nat} (k : Nat) (prev : List (CPLineq n))
    (s₁ s₂ : List (WeightCPStep n)) :
    weightCPRun k prev (s₁ ++ s₂) = weightCPRun k (weightCPRun k prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, weightCPRun, ih]

/-- `weightCPStepsValid` splits across append `s₁ ++ s₂`. -/
theorem weightCPStepsValid_append {n : Nat} (k : Nat) (cnf : CNF n) (prev : List (CPLineq n))
    (s₁ s₂ : List (WeightCPStep n)) :
    weightCPStepsValid k cnf prev (s₁ ++ s₂) =
      (weightCPStepsValid k cnf prev s₁ &&
        weightCPStepsValid k cnf (weightCPRun k prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, weightCPStepsValid, weightCPRun, ih, Bool.and_assoc]

/-- Bundled Weight-`k` Cutting Planes refutation of `(F, k)`. -/
structure WeightCPProof {n : Nat} (F : CNF n) (k : Nat) where
  -- Sequence of `WeightCPStep`s deriving `0 ≥ 1`.
  steps : List (WeightCPStep n)
  -- Every step is valid against `F` and preceding derived lines.
  valid : weightCPStepsValid k F [] steps = true
  -- At least one step is present.
  nonempty : steps ≠ []
  -- The final derived inequality is a syntactic contradiction `0 ≥ d` (`d ≥ 1`).
  last_contra : ((weightCPRun k [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Proof size (`π.steps.length`) of a `WeightCPProof`. -/
def WeightCPProof.size {n : Nat} {F : CNF n} {k : Nat} (π : WeightCPProof F k) : Nat :=
  π.steps.length

private theorem weightCPStep_sound {n : Nat} {F : CNF n} {k : Nat}
    {prev : List (CPLineq n)} {s : WeightCPStep n}
    (hs : s.isValid F prev = true) {α : Assignment n}
    (hF : F.eval α = true) (hw : listWeight α ≤ k)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).eval α = true) :
    (s.ineq k prev).eval α = true := by
  cases s with
  | axiomNonneg v =>
      change ((CPStep.axiomNonneg v : CPStep n).ineq prev).eval α = true
      exact CPStep.sound (cnf := F) (s := .axiomNonneg v) rfl hF hprev
  | axiomUpper v =>
      change ((CPStep.axiomUpper v : CPStep n).ineq prev).eval α = true
      exact CPStep.sound (cnf := F) (s := .axiomUpper v) rfl hF hprev
  | axiomClause c =>
      exact CPStep.sound (cnf := F) (s := .axiomClause c) hs hF hprev
  | axiomWeight =>
      exact (weightLeCPLineq_eval_true_iff α).mpr hw
  | add i j =>
      simp only [WeightCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact CPLineq.add_sound (hprev i hs.1) (hprev j hs.2)
  | scale m i =>
      exact CPLineq.scale_sound m (hprev i (of_decide_eq_true hs))
  | div d i =>
      simp only [WeightCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      exact CPLineq.div_sound hs.1.2 hs.2 (hprev i hs.1.1)

private theorem weightCPSteps_sound_inv {n : Nat} (k : Nat) (F : CNF n) (steps : List (WeightCPStep n)) :
    ∀ (prev : List (CPLineq n)) (α : Assignment n),
      F.eval α = true → listWeight α ≤ k →
      weightCPStepsValid k F prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).eval α = true) →
      ∀ i < (weightCPRun k prev steps).length,
        ((weightCPRun k prev steps).getD i (.zero n)).eval α = true := by
  induction steps with
  | nil => intro prev _ _ _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev α hF hw hv hprev i hi
      simp only [weightCPStepsValid, Bool.and_eq_true] at hv
      have hs_eval := weightCPStep_sound hv.1 hF hw hprev
      have hprev' : ∀ j < (prev ++ [s.ineq k prev]).length,
          ((prev ++ [s.ineq k prev]).getD j (.zero n)).eval α = true := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < prev.length
        · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hprev j hlt
        · have hj_eq : j = prev.length := by omega
          subst hj_eq
          simpa [List.getD_eq_getElem?_getD] using hs_eval
      exact ih (prev ++ [s.ineq k prev]) α hF hw hv.2 hprev' i hi

/-- Soundness of `WeightCPProof`: any refutation certifies `WeightBoundedUnsat F k`. -/
theorem WeightCPProof.sound {n : Nat} {F : CNF n} {k : Nat} (π : WeightCPProof F k) :
    WeightBoundedUnsat F k := by
  intro α hw
  cases hF : F.eval α with
  | false => rfl
  | true =>
      exfalso
      have hall := weightCPSteps_sound_inv k F π.steps [] α hF hw π.valid
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (weightCPRun k [] π.steps).length := by
        rw [weightCPRun_length, List.length_nil, Nat.zero_add]; omega
      have hev := hall (π.steps.length - 1) hlt
      rw [CPLineq.isContradiction_unsat π.last_contra α] at hev
      cases hev

/-- Map an ordinary `CPStep n` into `WeightCPStep n`. -/
def cpsToWeight {n : Nat} : CPStep n → WeightCPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add i j
  | .scale m i => .scale m i
  | .div d i => .div d i

private theorem cpRun_map_toWeight {n : Nat} (k : Nat) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      weightCPRun k prev (ss.map cpsToWeight) = cpRun prev ss
  | prev, [] => rfl
  | prev, s :: ss => by
      have hineq : (cpsToWeight s).ineq k prev = s.ineq prev := by
        cases s <;> rfl
      simp only [List.map_cons, weightCPRun, cpRun, hineq, cpRun_map_toWeight]

private theorem cpStepsValid_map_toWeight {n : Nat} (k : Nat) (F : CNF n) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      weightCPStepsValid k F prev (ss.map cpsToWeight) = cpStepsValid F prev ss
  | prev, [] => rfl
  | prev, s :: ss => by
      have hval : (cpsToWeight s).isValid F prev = s.isValid F prev := by
        cases s <;> rfl
      have hineq : (cpsToWeight s).ineq k prev = s.ineq prev := by
        cases s <;> rfl
      simp only [List.map_cons, weightCPStepsValid, cpStepsValid, hval, hineq,
        cpStepsValid_map_toWeight]

/-- Embed any ordinary `CPProof F` into `WeightCPProof F k` with identical proof size. -/
def WeightCPProof.ofCPProof {n : Nat} {F : CNF n} {k : Nat} (π : CPProof F) :
    WeightCPProof F k where
  steps := π.steps.map cpsToWeight
  valid := by rw [cpStepsValid_map_toWeight]; exact π.valid
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_contra := by
    rw [List.length_map, cpRun_map_toWeight]
    exact π.last_contra

/-- Extensionality for `CPLineq n`: equal coefficients and RHS imply equal inequalities. -/
theorem cpLineq_eq_of {n : Nat} {a b : CPLineq n}
    (hc : ∀ v : Fin n, a.coeffs v = b.coeffs v) (hr : a.rhs = b.rhs) : a = b := by
  cases a; cases b; congr; exact funext hc

private theorem clauseToCPLineq_strictWeight_eq {n k : Nat} {c : Clause n}
    (hc : isStrictWeightClause k c = true) :
    clauseToCPLineq c =
      ⟨fun v => if v ∈ c.map Lit.var then -1 else 0, -(k : Int)⟩ := by
  dsimp only [isStrictWeightClause] at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlen : c.length = k + 1 := hc.1
  have hinc : isStrictlyIncreasingLits c = true := hc.2
  have hneg := strictlyIncreasing_all_neg c hinc
  have hnd := strictlyIncreasing_nodup c hinc
  have hrhs : (clauseToCPLineq c).rhs = -(k : Int) := by
    dsimp only [clauseToCPLineq]
    have hsum : intSum c (fun l => if l.sign then (0 : Int) else 1) = (c.length : Int) := by
      clear hc hinc hnd hlen
      induction c with
      | nil => simp [intSum_nil]
      | cons l ls ih =>
          have hl := hneg l List.mem_cons_self
          have hls := ih (fun x hx => hneg x (List.mem_cons_of_mem _ hx))
          rw [intSum_cons, hl, hls, List.length_cons]
          simp; omega
    rw [hsum, hlen]; omega
  have hcoeffs : ∀ v : Fin n, (clauseToCPLineq c).coeffs v =
      if v ∈ c.map Lit.var then -1 else 0 := by
    intro v
    dsimp only [clauseToCPLineq]
    clear hc hinc hlen hrhs
    induction c with
    | nil => simp [intSum_nil]
    | cons l ls ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        have hl := hneg l List.mem_cons_self
        have hls := ih (fun x hx => hneg x (List.mem_cons_of_mem _ hx)) hnd.2
        rw [intSum_cons, hl, hls]
        simp only [List.map_cons, List.mem_cons]
        by_cases hv : l.var = v
        · have hv_not : ¬ (v ∈ ls.map Lit.var) := by simpa [hv] using hnd.1
          simp [hv, hv_not]
        · have hv_bne : (l.var == v) = false := beq_false_of_ne hv
          have hv_ne : v ≠ l.var := fun heq => hv heq.symm
          simp [hv_bne, hv_ne]
  cases hc_def : clauseToCPLineq c
  refine cpLineq_eq_of (fun v => ?_) ?_
  · have h := congrArg (fun l => l.coeffs v) hc_def.symm
    simpa [hcoeffs] using h
  · have h := congrArg CPLineq.rhs hc_def.symm
    simpa [hrhs] using h

private def addNonnegChain {n : Nat} (accIdx nextFree : Nat) :
    List (Fin n) → Nat × List (WeightCPStep n)
  | [] => (accIdx, [])
  | v :: vs =>
      let res := addNonnegChain (nextFree + 1) (nextFree + 2) vs
      (res.1, [.axiomNonneg v, .add accIdx nextFree] ++ res.2)

private theorem addNonnegChain_length {n : Nat} :
    ∀ (vs : List (Fin n)) (accIdx nextFree : Nat),
      (addNonnegChain accIdx nextFree vs).2.length = 2 * vs.length
  | [], _, _ => rfl
  | _ :: vs, accIdx, nextFree => by
      simp only [addNonnegChain, List.length_append, List.length_cons, List.length_nil,
        addNonnegChain_length vs (nextFree + 1) (nextFree + 2)]
      omega

private theorem addNonnegChain_spec {n : Nat} (k : Nat) (F : CNF n) :
    ∀ (vs : List (Fin n)), vs.Nodup →
      ∀ (prev : List (CPLineq n)) (accIdx nextFree : Nat),
        accIdx < prev.length →
        nextFree = prev.length →
        weightCPStepsValid k F prev (addNonnegChain accIdx nextFree vs).2 = true ∧
        (addNonnegChain accIdx nextFree vs).1 <
          (weightCPRun k prev (addNonnegChain accIdx nextFree vs).2).length ∧
        (weightCPRun k prev (addNonnegChain accIdx nextFree vs).2).getD
          (addNonnegChain accIdx nextFree vs).1 (.zero n) =
          ⟨fun w => (prev.getD accIdx (.zero n)).coeffs w + (if w ∈ vs then 1 else 0),
           (prev.getD accIdx (.zero n)).rhs⟩ ∧
        (accIdx + 1 = nextFree →
          (addNonnegChain accIdx nextFree vs).1 + 1 =
            prev.length + (addNonnegChain accIdx nextFree vs).2.length)
  | [], _, prev, accIdx, nextFree, hacc, hnext => by
      refine ⟨rfl, hacc, ?_, ?_⟩
      · refine cpLineq_eq_of (fun w => ?_) rfl
        simp [addNonnegChain, weightCPRun]
      · intro h
        simp [addNonnegChain]
        omega
  | v :: vs, hnd, prev, accIdx, nextFree, hacc, hnext => by
      rw [List.nodup_cons] at hnd
      let a_v : CPLineq n := ⟨fun w => if w == v then 1 else 0, 0⟩
      let sum_v : CPLineq n := (prev.getD accIdx (.zero n)).add a_v
      let prev1 := prev ++ [a_v]
      let prev2 := prev1 ++ [sum_v]
      have hlen1 : prev1.length = nextFree + 1 := by simp [prev1, hnext]
      have hlen2 : prev2.length = nextFree + 2 := by simp [prev2, hlen1]
      have hacc_nf : accIdx < nextFree := hnext ▸ hacc
      have hget_acc : prev1.getD accIdx (.zero n) = prev.getD accIdx (.zero n) := by
        simp [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hacc]
      have hget_av : prev1.getD nextFree (.zero n) = a_v := by
        simp [prev1, List.getD_eq_getElem?_getD, hnext]
      have hstep1_ineq : (WeightCPStep.axiomNonneg v).ineq k prev = a_v := rfl
      have hstep2_ineq : (WeightCPStep.add accIdx nextFree).ineq k prev1 = sum_v := by
        dsimp only [WeightCPStep.ineq]
        rw [hget_acc, hget_av]
      have hrun2 : weightCPRun k prev [.axiomNonneg v, .add accIdx nextFree] = prev2 := by
        simp only [weightCPRun, hstep1_ineq, hstep2_ineq, prev1, prev2]
      have hval2 : weightCPStepsValid k F prev [.axiomNonneg v, .add accIdx nextFree] = true := by
        simp only [weightCPStepsValid, WeightCPStep.isValid, hstep1_ineq, Bool.and_eq_true,
          decide_eq_true_eq, true_and, and_true]
        exact ⟨by rw [hlen1]; omega, by rw [hlen1]; omega⟩
      have hget_sum : prev2.getD (nextFree + 1) (.zero n) = sum_v := by
        simp [prev2, List.getD_eq_getElem?_getD, hlen1]
      have hrec := addNonnegChain_spec k F vs hnd.2 prev2 (nextFree + 1) (nextFree + 2)
        (by rw [hlen2]; omega) hlen2.symm
      rcases hrec with ⟨hv_rec, hlt_rec, heq_rec, hlast_rec⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [addNonnegChain, weightCPStepsValid_append, Bool.and_eq_true, hrun2, hval2, hv_rec,
          and_self]
      · dsimp only [addNonnegChain]
        rw [weightCPRun_append, hrun2]
        exact hlt_rec
      · dsimp only [addNonnegChain]
        rw [weightCPRun_append, hrun2, heq_rec, hget_sum]
        refine cpLineq_eq_of (fun w => ?_) ?_
        · dsimp only [sum_v, CPLineq.add, a_v]
          simp only [List.mem_cons]
          by_cases hwv : w = v
          · subst hwv
            have hvv : (w == w) = true := beq_self_eq_true w
            simp [hnd.1, hvv]
          · have hb : (w == v) = false := beq_false_of_ne hwv
            simp [hb, hwv]
        · dsimp only [sum_v, CPLineq.add, a_v]
          omega
      · intro _
        have hl := hlast_rec rfl
        simp only [addNonnegChain, List.length_append, List.length_cons, List.length_nil, hlen2,
          hnext] at hl ⊢
        omega

private def deriveStrictWeightClause {n : Nat} (nextFree : Nat) (c : Clause n) :
    Nat × List (WeightCPStep n) :=
  let vs := (List.finRange n).filter (fun w => !(w ∈ c.map Lit.var))
  let res := addNonnegChain nextFree (nextFree + 1) vs
  (res.1, .axiomWeight :: res.2)

private theorem deriveStrictWeightClause_length {n : Nat} (nextFree : Nat) (c : Clause n) :
    (deriveStrictWeightClause nextFree c).2.length ≤ 2 * n + 1 := by
  dsimp only [deriveStrictWeightClause]
  rw [List.length_cons, addNonnegChain_length]
  have hf : ((List.finRange n).filter (fun w => !(w ∈ c.map Lit.var))).length ≤ n := by
    calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  omega

private theorem deriveStrictWeightClause_spec {n : Nat} (k : Nat) (F : CNF n)
    (prev : List (CPLineq n)) {c : Clause n} (hc : isStrictWeightClause k c = true) :
    let res := deriveStrictWeightClause prev.length c
    weightCPStepsValid k F prev res.2 = true ∧
    res.1 < (weightCPRun k prev res.2).length ∧
    (weightCPRun k prev res.2).getD res.1 (.zero n) = clauseToCPLineq c ∧
    res.1 + 1 = prev.length + res.2.length := by
  dsimp only [deriveStrictWeightClause]
  let vs := (List.finRange n).filter (fun w => !(w ∈ c.map Lit.var))
  have hnd : vs.Nodup := (List.nodup_finRange n).filter _
  let prev1 := prev ++ [weightLeCPLineq n k]
  have hlen1 : prev1.length = prev.length + 1 := by simp [prev1]
  have hget1 : prev1.getD prev.length (.zero n) = weightLeCPLineq n k := by
    simp [prev1, List.getD_eq_getElem?_getD]
  have hrec := addNonnegChain_spec k F vs hnd prev1 prev.length (prev.length + 1)
    (by rw [hlen1]; omega) hlen1.symm
  rcases hrec with ⟨hv_rec, hlt_rec, heq_rec, hlast_rec⟩
  have hstep0 : (WeightCPStep.axiomWeight : WeightCPStep n).ineq k prev = weightLeCPLineq n k := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [weightCPStepsValid, WeightCPStep.isValid, Bool.true_and, hstep0]
    exact hv_rec
  · simp only [weightCPRun, hstep0]
    exact hlt_rec
  · simp only [weightCPRun, hstep0]
    rw [heq_rec, hget1, clauseToCPLineq_strictWeight_eq hc]
    refine cpLineq_eq_of (fun w => ?_) rfl
    dsimp only [weightLeCPLineq, vs]
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not]
    by_cases hw : w ∈ c.map Lit.var <;> simp [hw]
  · have hl := hlast_rec rfl
    dsimp only [vs] at hl
    rw [hlen1] at hl
    rw [List.length_cons]
    omega

private def translateCPStep {n : Nat} (F : CNF n) (nextFree : Nat) (idxMap : List Nat) :
    CPStep n → Nat × List (WeightCPStep n)
  | .axiomNonneg v => (nextFree, [.axiomNonneg v])
  | .axiomUpper v => (nextFree, [.axiomUpper v])
  | .axiomClause c =>
      if decide (c ∈ F) then (nextFree, [.axiomClause c])
      else deriveStrictWeightClause nextFree c
  | .add i j => (nextFree, [.add (idxMap.getD i 0) (idxMap.getD j 0)])
  | .scale m i => (nextFree, [.scale m (idxMap.getD i 0)])
  | .div d i => (nextFree, [.div d (idxMap.getD i 0)])

private theorem translateCPSteps_spec {n : Nat} (k : Nat) (F : CNF n) :
    ∀ (ss : List (CPStep n)) (prev wprev : List (CPLineq n)) (idxMap : List Nat),
      cpStepsValid (F ++ weightAtMostKAxioms n k) prev ss = true →
      idxMap.length = prev.length →
      (∀ i < prev.length,
        idxMap.getD i 0 < wprev.length ∧
        wprev.getD (idxMap.getD i 0) (.zero n) = prev.getD i (.zero n)) →
      ∃ (wsteps : List (WeightCPStep n)) (idxMap' : List Nat),
        wsteps.length ≤ (2 * n + 1) * ss.length ∧
        weightCPStepsValid k F wprev wsteps = true ∧
        idxMap'.length = prev.length + ss.length ∧
        (∀ i < (cpRun prev ss).length,
          idxMap'.getD i 0 < (weightCPRun k wprev wsteps).length ∧
          (weightCPRun k wprev wsteps).getD (idxMap'.getD i 0) (.zero n) =
            (cpRun prev ss).getD i (.zero n))
  | [], prev, wprev, idxMap, _, hlen, hinv => by
      refine ⟨[], idxMap, by simp, rfl, hlen, ?_⟩
      simpa [cpRun, weightCPRun] using hinv
  | s :: ss, prev, wprev, idxMap, hv, hlen, hinv => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hs_val, hss_val⟩ := hv
      let stepRes := translateCPStep F wprev.length idxMap s
      have hs_props :
          stepRes.2.length ≤ 2 * n + 1 ∧
          weightCPStepsValid k F wprev stepRes.2 = true ∧
          stepRes.1 < (weightCPRun k wprev stepRes.2).length ∧
          (weightCPRun k wprev stepRes.2).getD stepRes.1 (.zero n) = s.ineq prev := by
        cases s with
        | axiomNonneg v =>
            refine ⟨by simp [stepRes, translateCPStep],
              by simp [stepRes, translateCPStep, weightCPStepsValid, WeightCPStep.isValid],
              by simp [stepRes, translateCPStep, weightCPRun],
              by simp [stepRes, translateCPStep, weightCPRun, WeightCPStep.ineq, CPStep.ineq,
                   List.getD_eq_getElem?_getD]⟩
        | axiomUpper v =>
            refine ⟨by simp [stepRes, translateCPStep],
              by simp [stepRes, translateCPStep, weightCPStepsValid, WeightCPStep.isValid],
              by simp [stepRes, translateCPStep, weightCPRun],
              by simp [stepRes, translateCPStep, weightCPRun, WeightCPStep.ineq, CPStep.ineq,
                   List.getD_eq_getElem?_getD]⟩
        | axiomClause c =>
            by_cases hcF : c ∈ F
            · refine ⟨by simp [stepRes, translateCPStep, hcF],
                by simp [stepRes, translateCPStep, hcF, weightCPStepsValid, WeightCPStep.isValid],
                by simp [stepRes, translateCPStep, hcF, weightCPRun],
                by simp [stepRes, translateCPStep, hcF, weightCPRun, WeightCPStep.ineq, CPStep.ineq,
                     List.getD_eq_getElem?_getD]⟩
            · have hc_aug : c ∈ F ++ weightAtMostKAxioms n k := of_decide_eq_true hs_val
              have hc_ax : c ∈ weightAtMostKAxioms n k := by
                rcases List.mem_append.mp hc_aug with h | h
                · exact False.elim (hcF h)
                · exact h
              have hc_strict : isStrictWeightClause k c = true :=
                (isStrictWeightClause_iff_mem_weightAtMostKAxioms c).mpr hc_ax
              have hder := deriveStrictWeightClause_spec k F wprev hc_strict
              have hlen_le := deriveStrictWeightClause_length wprev.length c
              have hres_eq : stepRes = deriveStrictWeightClause wprev.length c := by
                simp [stepRes, translateCPStep, hcF]
              rw [hres_eq]
              exact ⟨hlen_le, hder.1, hder.2.1, hder.2.2.1⟩
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            have hi := hinv i hs_val.1
            have hj := hinv j hs_val.2
            refine ⟨by simp [stepRes, translateCPStep], ?_,
              by simp [stepRes, translateCPStep, weightCPRun], ?_⟩
            · simp only [stepRes, translateCPStep, weightCPStepsValid, WeightCPStep.isValid,
                Bool.and_eq_true, decide_eq_true_eq, hi.1, hj.1, and_self]
            · simp only [stepRes, translateCPStep, weightCPRun, WeightCPStep.ineq, CPStep.ineq]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hi.2, hj.2]
        | scale m i =>
            have hs_i : i < prev.length := of_decide_eq_true hs_val
            have hi := hinv i hs_i
            refine ⟨by simp [stepRes, translateCPStep], ?_,
              by simp [stepRes, translateCPStep, weightCPRun], ?_⟩
            · simp only [stepRes, translateCPStep, weightCPStepsValid, WeightCPStep.isValid,
                decide_eq_true_eq, hi.1, Bool.and_true]
            · simp only [stepRes, translateCPStep, weightCPRun, WeightCPStep.ineq, CPStep.ineq]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hi.2]
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              beq_iff_eq] at hs_val
            have hi := hinv i hs_val.1.1
            refine ⟨by simp [stepRes, translateCPStep], ?_,
              by simp [stepRes, translateCPStep, weightCPRun], ?_⟩
            · simp only [stepRes, translateCPStep, weightCPStepsValid, WeightCPStep.isValid,
                Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
              exact ⟨⟨⟨hi.1, hs_val.1.2⟩, fun v hv => by rw [hi.2]; exact hs_val.2 v hv⟩, trivial⟩
            · simp only [stepRes, translateCPStep, weightCPRun, WeightCPStep.ineq, CPStep.ineq]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hi.2]
      rcases hs_props with ⟨hlen1_le, hval1, hidx1_lt, hget1⟩
      let prev1 := prev ++ [s.ineq prev]
      let wprev1 := weightCPRun k wprev stepRes.2
      let idxMap1 := idxMap ++ [stepRes.1]
      have hlen1 : idxMap1.length = prev1.length := by simp [idxMap1, prev1, hlen]
      have hinv1 : ∀ i < prev1.length,
          idxMap1.getD i 0 < wprev1.length ∧
          wprev1.getD (idxMap1.getD i 0) (.zero n) = prev1.getD i (.zero n) := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prev.length
        · have hidx_eq : idxMap1.getD i 0 = idxMap.getD i 0 := by
            simp [idxMap1, List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          have hprev_eq : prev1.getD i (.zero n) = prev.getD i (.zero n) := by
            simp [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have ⟨ho_lt, ho_eq⟩ := hinv i hlt
          rw [hidx_eq, hprev_eq]
          refine ⟨?_, ?_⟩
          · rw [weightCPRun_length]; omega
          · rw [weightCPRun_getD_lt k wprev stepRes.2 ho_lt, ho_eq]
        · have hi_eq : i = prev.length := by omega
          subst hi_eq
          have hidx_eq : idxMap1.getD prev.length 0 = stepRes.1 := by
            simp [idxMap1, hlen, List.getD_eq_getElem?_getD]
          have hprev_eq : prev1.getD prev.length (.zero n) = s.ineq prev := by
            simp [prev1, List.getD_eq_getElem?_getD]
          rw [hidx_eq, hprev_eq]
          exact ⟨hidx1_lt, hget1⟩
      obtain ⟨wrest, idxMap', hlen_rest, hval_rest, hlen', hinv'⟩ :=
        translateCPSteps_spec k F ss prev1 wprev1 idxMap1 hss_val hlen1 hinv1
      refine ⟨stepRes.2 ++ wrest, idxMap', ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · rw [weightCPStepsValid_append, Bool.and_eq_true]
        exact ⟨hval1, hval_rest⟩
      · rw [hlen', List.length_cons]
        dsimp only [prev1]
        rw [List.length_append, List.length_singleton]
        omega
      · simp only [cpRun, weightCPRun_append]
        exact hinv'

/-- Polynomial simulation of `CPProof (F ++ weightAtMostKAxioms n k)` by `WeightCPProof F k`. -/
theorem weightCP_p_simulates_augmentedCP {n : Nat} {F : CNF n} {k : Nat}
    (π : CPProof (F ++ weightAtMostKAxioms n k)) :
    ∃ ρ : WeightCPProof F k, ρ.size ≤ (2 * n + 1) * π.size + 1 := by
  obtain ⟨wsteps, idxMap, hlen, hval, _, hinv⟩ :=
    translateCPSteps_spec k F π.steps [] [] [] π.valid rfl (fun _ h => by cases h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; omega
  obtain ⟨hidx_lt, hidx_eq⟩ := hinv (π.steps.length - 1) hlast_lt
  let lastIdx := idxMap.getD (π.steps.length - 1) 0
  have hidx_w : lastIdx < wsteps.length := by
    simpa [lastIdx, weightCPRun_length] using hidx_lt
  have hcontra : ((weightCPRun k [] wsteps).getD lastIdx (.zero n)).isContradiction = true := by
    dsimp only [lastIdx]
    rw [hidx_eq]
    exact π.last_contra
  let steps' := wsteps ++ [.scale 1 lastIdx]
  have hsteps_ne : steps' ≠ [] := by simp [steps']
  have hval' : weightCPStepsValid k F [] steps' = true := by
    rw [weightCPStepsValid_append, Bool.and_eq_true]
    have hidx_run : lastIdx < (weightCPRun k [] wsteps).length := hidx_lt
    exact ⟨hval, by simp [weightCPStepsValid, WeightCPStep.isValid, hidx_run]⟩
  have hlast_ineq : (weightCPRun k [] steps').getD (steps'.length - 1) (.zero n) =
      ((weightCPRun k [] wsteps).getD lastIdx (.zero n)).scale 1 := by
    dsimp only [steps']
    rw [weightCPRun_append, List.length_append, List.length_singleton]
    have hrun_len : (weightCPRun k [] wsteps).length = wsteps.length := by
      rw [weightCPRun_length, List.length_nil, Nat.zero_add]
    simp [weightCPRun, WeightCPStep.ineq, List.getD_eq_getElem?_getD, hrun_len]
  have hlast_contra : ((weightCPRun k [] steps').getD (steps'.length - 1) (.zero n)).isContradiction =
      true := by
    rw [hlast_ineq]
    set hl := (weightCPRun k [] wsteps).getD lastIdx (.zero n)
    have hc : hl.isContradiction = true := hcontra
    dsimp only [CPLineq.isContradiction, CPLineq.scale] at hc ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
    have hcast : (↑(1 : Nat) : Int) = 1 := rfl
    exact ⟨fun v hv => by rw [hcast, Int.one_mul]; exact hc.1 v hv,
      by rw [hcast, Int.one_mul]; exact hc.2⟩
  refine ⟨⟨steps', hval', hsteps_ne, hlast_contra⟩, ?_⟩
  change steps'.length ≤ (2 * n + 1) * π.steps.length + 1
  dsimp only [steps']
  rw [List.length_append, List.length_singleton]
  exact Nat.add_le_add_right hlen 1

/-- **Polynomial Simulation of Weight-`k` DAG Resolution by Weight-`k` Cutting Planes (`FPTDAGRes ≤_fpt FPTCP`):**
any `WeightedDAGResProof F k` simulates into a `WeightCPProof F k` of size at most
`(2 * n + 1) * ((6 * n + 2) * π.size + 3) + 1`. -/
theorem weightCP_p_simulates_weightedDAGRes {n : Nat} {F : CNF n} {k : Nat}
    (π : WeightedDAGResProof F k) :
    ∃ ρ : WeightCPProof F k, ρ.size ≤ (2 * n + 1) * ((6 * n + 2) * π.size + 3) + 1 := by
  obtain ⟨πcp, hcp⟩ := cp_p_simulates_dagRes π.proof
  obtain ⟨ρ, hρ⟩ := weightCP_p_simulates_augmentedCP πcp
  refine ⟨ρ, Nat.le_trans hρ ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * n + 1) hcp) 1

/-! ### Parameterized CNF Families and the `FPT` Proof-System Simulation Hierarchy -/

/-- A parameterized family of CNF instances indexed by `(n, k)` (e.g., `paramPHP n k` or
`paramCliqueCNF (turanGraph n (k - 1)) k`), together with a syntactic encoding bound. -/
structure ParamCNFFamily where
  -- Number of variables as a function of `(n, k)`.
  vars : Nat → Nat → Nat
  -- CNF formula at instance parameters `(n, k)`.
  cnf : (n k : Nat) → CNF (vars n k)
  -- Parameter mapping (typically `fun _ k => k`).
  param : Nat → Nat → Nat

/-- A parameterized CNF family `ℐ` has `FPT`-size proofs in `FPTTreeRes` when every `(n, k)`
admits a `WeightedTreeResProof (ℐ.cnf n k) (ℐ.param n k)` of size `≤ f (ℐ.param n k) * (n + vars + 2) ^ c`. -/
def InFPTTreeRes (ℐ : ParamCNFFamily) : Prop :=
  ∃ (f : Nat → Nat) (c : Nat), ∀ n k : Nat,
    ∃ π : WeightedTreeResProof (ℐ.cnf n k) (ℐ.param n k),
      π.size ≤ f (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ c

/-- A parameterized CNF family `ℐ` has `FPT`-size proofs in `FPTDAGRes` when every `(n, k)`
admits a `WeightedDAGResProof (ℐ.cnf n k) (ℐ.param n k)` of size `≤ f (ℐ.param n k) * (n + vars + 2) ^ c`. -/
def InFPTDAGRes (ℐ : ParamCNFFamily) : Prop :=
  ∃ (f : Nat → Nat) (c : Nat), ∀ n k : Nat,
    ∃ π : WeightedDAGResProof (ℐ.cnf n k) (ℐ.param n k),
      π.size ≤ f (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ c

/-- A parameterized CNF family `ℐ` has `FPT`-size proofs in `FPTCP` when every `(n, k)`
admits a `WeightCPProof (ℐ.cnf n k) (ℐ.param n k)` of size `≤ f (ℐ.param n k) * (n + vars + 2) ^ c`. -/
def InFPTCP (ℐ : ParamCNFFamily) : Prop :=
  ∃ (f : Nat → Nat) (c : Nat), ∀ n k : Nat,
    ∃ π : WeightCPProof (ℐ.cnf n k) (ℐ.param n k),
      π.size ≤ f (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ c

/-- Abstract parameterized CNF proof system over weight-bounded formulas `(F, k)`. -/
structure FPTCNFProofSystem where
  -- Proof type for CNF `F` under weight bound `k`.
  Proof : ∀ {n : Nat}, CNF n → Nat → Type
  -- Proof-size metric.
  size : ∀ {n : Nat} {F : CNF n} {k : Nat}, Proof F k → Nat
  -- Soundness: every valid proof certifies `WeightBoundedUnsat F k`.
  sound : ∀ {n : Nat} {F : CNF n} {k : Nat}, Proof F k → WeightBoundedUnsat F k

/-- Parameterized `FPT` p-simulation (`S ≤_fpt T`, written `FPTPSimulates S T` meaning `S` simulates `T`):
every `T`-proof `π` of `(F, k)` converts into an `S`-proof of `(F, k)` of size at most
`f k * (T.size π + cnfSize F + n + 2) ^ c`. -/
def FPTPSimulates (S T : FPTCNFProofSystem) : Prop :=
  ∃ (f : Nat → Nat) (c : Nat), ∀ {n : Nat} {F : CNF n} {k : Nat} (π : T.Proof F k),
    ∃ π' : S.Proof F k, S.size π' ≤ f k * (T.size π + cnfSize F + n + 2) ^ c

/-- Strict parameterized separation (`T ⊊_fpt S`): `S` `FPT`-simulates `T`, while `T` does not
`FPT`-simulate `S`. -/
def StrictlyFPTDominates (S T : FPTCNFProofSystem) : Prop :=
  FPTPSimulates S T ∧ ¬ FPTPSimulates T S

/-- `FPTTreeRes` packaged as an `FPTCNFProofSystem`. -/
def fptTreeResSystem : FPTCNFProofSystem where
  Proof := fun F k => WeightedTreeResProof F k
  size := fun π => π.size
  sound := fun π => π.sound

/-- `FPTDAGRes` packaged as an `FPTCNFProofSystem`. -/
def fptDAGResSystem : FPTCNFProofSystem where
  Proof := fun F k => WeightedDAGResProof F k
  size := fun π => π.size
  sound := fun π => π.sound

/-- `FPTCP` packaged as an `FPTCNFProofSystem`. -/
def fptCPSystem : FPTCNFProofSystem where
  Proof := fun F k => WeightCPProof F k
  size := fun π => π.size
  sound := fun π => π.sound

/-- `FPTPSimulates` is reflexive. -/
theorem fptPSimulates_refl (S : FPTCNFProofSystem) : FPTPSimulates S S :=
  ⟨fun _ => 1, 1, fun π => ⟨π, by rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- `FPTPSimulates` is transitive. -/
theorem fptPSimulates_trans {S T U : FPTCNFProofSystem}
    (hST : FPTPSimulates S T) (hTU : FPTPSimulates T U) : FPTPSimulates S U := by
  obtain ⟨f₁, c₁, h₁⟩ := hST
  obtain ⟨f₂, c₂, h₂⟩ := hTU
  refine ⟨fun k => f₁ k * (f₂ k + 1) ^ c₁, max 1 c₂ * c₁, ?_⟩
  intro n F k π
  obtain ⟨πT, hπT⟩ := h₂ π
  obtain ⟨πS, hπS⟩ := h₁ πT
  refine ⟨πS, Nat.le_trans hπS ?_⟩
  set B := U.size π + cnfSize F + n + 2
  have hB1 : 1 ≤ B := by omega
  have hBpow : B ≤ B ^ (max 1 c₂) := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ (max 1 c₂) := Nat.pow_le_pow_right hB1 (Nat.le_max_left 1 c₂)
  have hπT' : T.size πT ≤ f₂ k * B ^ (max 1 c₂) :=
    Nat.le_trans hπT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (Nat.le_max_right 1 c₂)))
  have hsum : T.size πT + cnfSize F + n + 2 ≤ (f₂ k + 1) * B ^ (max 1 c₂) := by
    rw [Nat.add_mul, Nat.one_mul]
    have hrest : cnfSize F + n + 2 ≤ B ^ (max 1 c₂) := by omega
    omega
  have hpow := Nat.pow_le_pow_left hsum c₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul := Nat.mul_le_mul_left (f₁ k) hpow
  rwa [← Nat.mul_assoc] at hmul

/-- `FPTDAGRes` `FPT`-simulates `FPTTreeRes` (`FPTTreeRes ≤_fpt FPTDAGRes`). -/
theorem fptDAGRes_fptSimulates_fptTreeRes : FPTPSimulates fptDAGResSystem fptTreeResSystem := by
  refine ⟨fun _ => 1, 1, fun π => ?_⟩
  obtain ⟨π', hle⟩ := weightedTreeRes_embeds_in_weightedDAGRes π
  refine ⟨π', ?_⟩
  change π'.size ≤ 1 * (π.size + cnfSize _ + _ + 2) ^ 1
  rw [Nat.one_mul, Nat.pow_one]
  omega

/-- When `k = n`, no clause of `n + 1` distinct variables exists, so `weightAtMostKAxioms n n = []`. -/
theorem weightAtMostKAxioms_self_eq_nil (n : Nat) : weightAtMostKAxioms n n = [] := by
  cases h : weightAtMostKAxioms n n with
  | nil => rfl
  | cons c cs =>
      exfalso
      have hmem : c ∈ weightAtMostKAxioms n n := by simp [h]
      have hstr : isStrictWeightClause n c = true :=
        (isStrictWeightClause_iff_mem_weightAtMostKAxioms c).mpr hmem
      dsimp only [isStrictWeightClause] at hstr
      rw [Bool.and_eq_true, decide_eq_true_eq] at hstr
      have hlen : c.length = n + 1 := hstr.1
      have hnd : (c.map Lit.var).Nodup :=
        strictlyIncreasing_nodup c hstr.2
      have hsub : ∀ v ∈ c.map Lit.var, v ∈ List.finRange n := fun v _ => List.mem_finRange v
      have hle : (c.map Lit.var).length ≤ (List.finRange n).length :=
        PNP.PigeonholeTreeResolution.nodup_length_le_of_subset (c.map Lit.var) (List.finRange n) hnd
          hsub
      simp only [List.length_map, List.length_finRange] at hle
      omega

private theorem weightCP_dagRes_cubic_bound (n s : Nat) :
    (2 * n + 1) * ((6 * n + 2) * s + 3) + 1 ≤ 20 * (s + n + 2) ^ 3 := by
  set B := s + n + 2
  have hB1 : 1 ≤ B := by omega
  have hnB : 2 * n + 1 ≤ 2 * B := by omega
  have h6 : 6 * n + 2 ≤ 6 * B := by omega
  have hsB : s ≤ B := by omega
  have hm1 : (6 * n + 2) * s + 3 ≤ 6 * B * B + 3 :=
    Nat.add_le_add_right (Nat.mul_le_mul h6 hsB) 3
  have hm2 : (2 * n + 1) * ((6 * n + 2) * s + 3) ≤ (2 * B) * (6 * B * B + 3) :=
    Nat.mul_le_mul hnB hm1
  have hB_le_cube : B ≤ B * B * B := by
    calc B = B * 1 * 1 := by omega
      _ ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul_left B hB1) hB1
  have h1_le_cube : 1 ≤ B * B * B := by
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul hB1 hB1) hB1
  have hexp : (2 * B) * (6 * B * B + 3) + 1 = 12 * (B * B * B) + 6 * B + 1 := by ring
  have hcube : B ^ 3 = B * B * B := by ring
  omega

/-- `FPTCP` `FPT`-simulates `FPTDAGRes` (`FPTDAGRes ≤_fpt FPTCP`). -/
theorem fptCP_fptSimulates_fptDAGRes : FPTPSimulates fptCPSystem fptDAGResSystem := by
  refine ⟨fun _ => 20, 3, fun {n F _} π => ?_⟩
  obtain ⟨ρ, hρ⟩ := weightCP_p_simulates_weightedDAGRes π
  refine ⟨ρ, Nat.le_trans hρ ?_⟩
  have hcb := weightCP_dagRes_cubic_bound n π.size
  have hpow : (π.size + n + 2) ^ 3 ≤ (π.size + cnfSize F + n + 2) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact Nat.le_trans hcb (Nat.mul_le_mul_left 20 hpow)

/-- `FPTCP` `FPT`-simulates `FPTTreeRes` (`FPTTreeRes ≤_fpt FPTCP`). -/
theorem fptCP_fptSimulates_fptTreeRes : FPTPSimulates fptCPSystem fptTreeResSystem :=
  fptPSimulates_trans fptCP_fptSimulates_fptDAGRes fptDAGRes_fptSimulates_fptTreeRes

/-- Combined `FPT` simulation chain `FPTTreeRes ≤_fpt FPTDAGRes ≤_fpt FPTCP` and membership
transfer across parameterized CNF families. -/
theorem fpt_simulation_chain :
    FPTPSimulates fptDAGResSystem fptTreeResSystem ∧
    FPTPSimulates fptCPSystem fptDAGResSystem ∧
    FPTPSimulates fptCPSystem fptTreeResSystem ∧
    (∀ ℐ : ParamCNFFamily, InFPTTreeRes ℐ → InFPTDAGRes ℐ) ∧
    (∀ ℐ : ParamCNFFamily, InFPTDAGRes ℐ → InFPTCP ℐ) := by
  refine ⟨fptDAGRes_fptSimulates_fptTreeRes, fptCP_fptSimulates_fptDAGRes,
    fptCP_fptSimulates_fptTreeRes, ?_, ?_⟩
  · rintro ℐ ⟨f, c, h⟩
    refine ⟨f, c, fun n k => ?_⟩
    obtain ⟨π, hπ⟩ := h n k
    obtain ⟨π', hπ'⟩ := weightedTreeRes_embeds_in_weightedDAGRes π
    exact ⟨π', Nat.le_trans hπ' hπ⟩
  · rintro ℐ ⟨f, c, h⟩
    refine ⟨fun k => 20 * (f k + 1) ^ 3, 3 * c + 3, fun n k => ?_⟩
    obtain ⟨π, hπ⟩ := h n k
    obtain ⟨ρ, hρ⟩ := weightCP_p_simulates_weightedDAGRes π
    refine ⟨ρ, Nat.le_trans hρ ?_⟩
    set B := n + ℐ.vars n k + 2
    have hB1 : 1 ≤ B := by omega
    have hv : ℐ.vars n k ≤ B := by omega
    have hπ' : π.size ≤ f (ℐ.param n k) * B ^ (c + 1) := by
      calc π.size ≤ f (ℐ.param n k) * B ^ c := hπ
        _ ≤ f (ℐ.param n k) * B ^ (c + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (Nat.le_succ c))
    have hB2 : B ≤ B ^ (c + 1) := by
      calc B = B ^ 1 := (Nat.pow_one B).symm
        _ ≤ B ^ (c + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have hsum : π.size + ℐ.vars n k + 2 ≤ (f (ℐ.param n k) + 1) * B ^ (c + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hquad : (2 * ℐ.vars n k + 1) * ((6 * ℐ.vars n k + 2) * π.size + 3) + 1 ≤
        20 * (π.size + ℐ.vars n k + 2) ^ 3 :=
      weightCP_dagRes_cubic_bound (ℐ.vars n k) π.size
    have hpow := Nat.pow_le_pow_left hsum 3
    rw [Nat.mul_pow, ← Nat.pow_mul, show (c + 1) * 3 = 3 * c + 3 by omega] at hpow
    have hmul := Nat.mul_le_mul_left 20 hpow
    rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans hquad hmul

/-- Any separating family `ℐ ∈ InFPT S` that has no `FPT`-bounded proofs in `T` falsifies
`FPTPSimulates T S` (whenever `cnfSize (ℐ.cnf n k)` is bounded by `g k * (n + vars + 2) ^ d`). -/
theorem not_fptPSimulates_of_separation {S T : FPTCNFProofSystem}
    (ℐ : ParamCNFFamily)
    (hupper : ∃ (f : Nat → Nat) (c : Nat), ∀ n k : Nat,
      ∃ π : S.Proof (ℐ.cnf n k) (ℐ.param n k),
        S.size π ≤ f (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ c)
    (hcnf : ∃ (g : Nat → Nat) (d : Nat), ∀ n k : Nat,
      cnfSize (ℐ.cnf n k) ≤ g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d)
    (hlower : ∀ (f : Nat → Nat) (c : Nat), ∃ n k : Nat,
      ∀ π : T.Proof (ℐ.cnf n k) (ℐ.param n k),
        f (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ c < T.size π) :
    ¬ FPTPSimulates T S := by
  rintro ⟨fsim, csim, hsim⟩
  obtain ⟨fS, cS, hS⟩ := hupper
  obtain ⟨gC, dC, hC⟩ := hcnf
  let deg := max 1 (max cS dC)
  let Ftot : Nat → Nat := fun k => fsim k * (fS k + gC k + 2) ^ csim
  let Ctot : Nat := deg * csim
  obtain ⟨n, k, hlb⟩ := hlower Ftot Ctot
  obtain ⟨πS, hπS⟩ := hS n k
  obtain ⟨πT, hπT⟩ := hsim πS
  set B := n + ℐ.vars n k + 2
  have hB1 : 1 ≤ B := by omega
  have hcS_deg : cS ≤ deg := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 1 _)
  have hdC_deg : dC ≤ deg := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _)
  have hπS' : S.size πS ≤ fS (ℐ.param n k) * B ^ deg :=
    Nat.le_trans hπS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 hcS_deg))
  have hC' : cnfSize (ℐ.cnf n k) ≤ gC (ℐ.param n k) * B ^ deg :=
    Nat.le_trans (hC n k) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 hdC_deg))
  have hrest : ℐ.vars n k + 2 ≤ 2 * B ^ deg := by
    have hBdeg : B ≤ B ^ deg := by
      calc B = B ^ 1 := (Nat.pow_one B).symm
        _ ≤ B ^ deg := Nat.pow_le_pow_right hB1 (Nat.le_max_left 1 _)
    omega
  have hsum : S.size πS + cnfSize (ℐ.cnf n k) + ℐ.vars n k + 2 ≤
      (fS (ℐ.param n k) + gC (ℐ.param n k) + 2) * B ^ deg := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hpow := Nat.pow_le_pow_left hsum csim
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hub : T.size πT ≤ Ftot (ℐ.param n k) * B ^ Ctot := by
    refine Nat.le_trans hπT ?_
    have hm := Nat.mul_le_mul_left (fsim (ℐ.param n k)) hpow
    simpa [Ftot, Ctot, Nat.mul_assoc] using hm
  exact Nat.not_lt_of_ge hub (hlb πT)

end PNP.ParameterizedProofSystemsCore


