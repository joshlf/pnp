/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore
import PNP.QBFLatticeCompleteSeparations
import PNP.PudlakCuttingPlanesLowerBound
import PNP.SemanticVsSyntacticCuttingPlanes
import PNP.FHL16SeparationAndKSemCP
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.TreeCPCommunicationCore

/-!
# Quantified Cutting Planes (`CP+∀red` & `semCP+∀red`), Normal Form, & `TC⁰` Strategy Extraction

This module formalizes the core proof systems, normal-form conversion, soundness and completeness,
and `TC⁰` strategy-extraction theorems of Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and
Anil Shukla (*Understanding Cutting Planes for QBFs*, *FSTTCS 2016*, LIPIcs 65, pp. 40:1–40:15,
`doi:10.4230/LIPIcs.FSTTCS.2016.40`). Relative simulations and separations (`QU-Res ≤_p CP+∀red`,
`∀Exp+Res`, `Frege+∀red`, `CP+∀red ⊊_p semCP+∀red`) and monotone real feasible interpolation on
`CliqueCoClique` are proved in `PNP.BCMS16QBFCPMonotoneInterpolation`:

1. **Quantified Linear Inequalities, `CP+∀red`, & `semCP+∀red` (Section 1):**
   - `QCPInstance n`: closed prenex quantified integer linear inequality systems
     `Q_0 x_0 ⋯ Q_{n-1} x_{n-1}. F` over `{0, 1}^n` with recursive game semantics `QCPInstance.eval`,
     causal universal and round-by-round strategies (`QCPUnivStrategy`, `QCPRoundStrategy`), and
     standard encoding `pcnfToQCP` preserving exact truth value (`pcnfToQCP_eval_eq`, **Proposition 3**).
   - `QCPProof` (`CP+∀red`, **Definitions 1 & 4**) and `SemQCPProof` (`semCP+∀red`, **Section 7**),
     their normal-form fragments (`NormalQCPProof`, `NormalSemQCPProof`), simulation
     `qcp_to_semQCP`, and polynomial-time normal-form conversions (`qcp_to_normal_form`,
     `semQCP_to_normal_form`, **Lemma 5**).
2. **`TC⁰` Strategy Extraction, Soundness, Completeness, & Conditional Lower Bounds (Section 2):**
   - **Theorem 8 & Corollary 21:** Downward-induction strategy extraction from any normal-form
     `semCP+∀red` (hence any `CP+∀red`) refutation into linear-threshold decision lists
     (`QCPThresholdDL`), compiled into constant-depth `TC⁰` circuits (`TC0Circuit` of depth `≤ 3`
     and size `O(n · |π|)`).
   - **Theorem 6 & Section 7:** Unconditional soundness (`semQCP_sound`, `qcp_sound`) via winning
     strategy extraction, paired with constructive completeness (`qcp_complete`,
     `qcp_sound_and_complete`).
   - **Corollary 9 & Corollary 21(1) (`semQCP_and_qcp_conditional_tc0_lb`):** Conditional
     superpolynomial lower bounds for `semCP+∀red` and `CP+∀red` whenever a QBF family uniquely
     forces a universal response function outside `TC⁰`.

## References

- Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and Anil Shukla, *Understanding Cutting Planes for
  QBFs*, FSTTCS 2016, LIPIcs 65, pp. 40:1–40:15, 2016, `doi:10.4230/LIPIcs.FSTTCS.2016.40`.
- Yuval Filmus, Pavel Hrubeš, and Massimo Lauria, *Semantic versus syntactic cutting planes*,
  STACS 2016, LIPIcs 47, pp. 35:1–35:13, 2016, `doi:10.4230/LIPIcs.STACS.2016.35`.
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  J. Symbolic Logic 62(3):981–998, 1997, `doi:10.2307/2275583`.
-/

set_option autoImplicit false

namespace PNP.BCMS16QBFExtendedCPForallRed

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.FHL16SeparationAndKSemCP
open PNP.QBFProofComplexityCore
open PNP.QBFLatticeCompleteSeparations
open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordAssignment wordsOfLen)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm intSum_nonneg intSum_le_intSum intSum_range_succ LTFGate TC0GateOp TC0Circuit
  tc0EvalGates tc0GateDepth tc0Depths ltfWireSum InTC0)

/-! ## Section 1: Quantified Linear Inequalities, `CP+∀red`, & `semCP+∀red` -/

private theorem intSum_zero {α : Type} (xs : List α) (f : α → Int) (hz : ∀ x ∈ xs, f x = 0) :
    intSum xs f = 0 := by
  have h0 : intSum xs (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← h0]; exact intSum_congr hz

private theorem intSum_single {α : Type} [DecidableEq α] (xs : List α) (f : α → Int) (u : α)
    (hnd : xs.Nodup) (hu : u ∈ xs) (hz : ∀ j ∈ xs, j ≠ u → f j = 0) : intSum xs f = f u := by
  induction xs with
  | nil => cases hu
  | cons x rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hrest⟩
      rw [intSum_cons]
      rcases List.mem_cons.mp hu with rfl | hmem
      · rw [intSum_zero rest f (fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun h => hxnot (h ▸ hw))),
          Int.add_zero]
      · rw [hz x List.mem_cons_self (fun h => hxnot (h ▸ hmem)), Int.zero_add]
        exact ih hrest hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

private theorem intSum_finRange_single {n : Nat} (f : Fin n → Int) (u : Fin n)
    (hz : ∀ j : Fin n, j ≠ u → f j = 0) : intSum (List.finRange n) f = f u :=
  intSum_single (List.finRange n) f u (List.nodup_finRange n) (List.mem_finRange u) (fun j _ => hz j)

/-- Closed prenex quantified system of integer linear inequalities `Q_0 x_0 ⋯ Q_{n-1} x_{n-1}. F`
over Boolean variables `Fin n` ordered from outermost (`0`) to innermost (`n - 1`). -/
structure QCPInstance (n : Nat) where
  -- Quantifier binding each variable `i : Fin n` (position `i.val` in the prefix).
  quant : Fin n → Quant
  -- Base integer linear inequalities (Boolean axioms `x_i ≥ 0, -x_i ≥ -1` are always admissible).
  ineqs : List (CPLineq n)

/-- Evaluate whether assignment `a : Assignment n` satisfies every inequality in `ineqs`. -/
def evalCPLineqList {n : Nat} (ineqs : List (CPLineq n)) (a : Assignment n) : Bool :=
  ineqs.all (fun l => l.eval a)

/-- `evalCPLineqList` holds iff every inequality in the list evaluates to `true`. -/
theorem evalCPLineqList_eq_true_iff {n : Nat} (ineqs : List (CPLineq n)) (a : Assignment n) :
    evalCPLineqList ineqs a = true ↔ ∀ l ∈ ineqs, l.eval a = true := by
  simp [evalCPLineqList]

/-- `evalCPLineqList` is `false` iff some inequality in the list evaluates to `false`. -/
theorem evalCPLineqList_eq_false_iff {n : Nat} (ineqs : List (CPLineq n)) (a : Assignment n) :
    evalCPLineqList ineqs a = false ↔ ∃ l ∈ ineqs, l.eval a = false := by
  cases h : evalCPLineqList ineqs a
  · simp only [true_iff]
    by_contra hall
    have ht : ∀ l ∈ ineqs, l.eval a = true := fun l hl => by
      cases hl' : l.eval a
      · exact False.elim (hall ⟨l, hl, hl'⟩)
      · rfl
    have := (evalCPLineqList_eq_true_iff ineqs a).mpr ht
    rw [h] at this; cases this
  · simp only [Bool.true_eq_false, false_iff]
    rintro ⟨l, hl, hf⟩
    have ht := (evalCPLineqList_eq_true_iff ineqs a).mp h l hl
    rw [hf] at ht; cases ht

/-- Update a Boolean assignment `a : Assignment n` at coordinate `u` with value `b`. -/
def updateAssign {n : Nat} (a : Assignment n) (u : Fin n) (b : Bool) : Assignment n :=
  fun i => if i = u then b else a i

/-- Recursive QBF game evaluation of `QCPInstance n` starting from prefix index `k`. -/
def QCPInstance.evalAux {n : Nat} (F : QCPInstance n) (k : Nat) (a : Assignment n) : Bool :=
  if hk : k < n then
    let v : Fin n := ⟨k, hk⟩
    match F.quant v with
    | .exist => F.evalAux (k + 1) (updateAssign a v false) || F.evalAux (k + 1) (updateAssign a v true)
    | .univ => F.evalAux (k + 1) (updateAssign a v false) && F.evalAux (k + 1) (updateAssign a v true)
  else
    evalCPLineqList F.ineqs a
termination_by n - k

/-- Semantic truth value of a closed quantified linear inequality system `F : QCPInstance n`. -/
def QCPInstance.eval {n : Nat} (F : QCPInstance n) : Bool :=
  F.evalAux 0 (fun _ => false)

/-- `QCPInstance.evalAux` depends only on coordinates `< k`. -/
theorem QCPInstance.evalAux_congr {n : Nat} (F : QCPInstance n) :
    ∀ (rem k : Nat), k + rem = n → ∀ (a₁ a₂ : Assignment n),
      (∀ i : Fin n, i.val < k → a₁ i = a₂ i) →
      F.evalAux k a₁ = F.evalAux k a₂ := by
  intro rem
  induction rem with
  | zero =>
      intro k hk a₁ a₂ hagree
      have hnot : ¬ k < n := by omega
      unfold QCPInstance.evalAux
      simp only [hnot, ↓reduceDIte]
      have ha : a₁ = a₂ := funext fun i => hagree i (by omega)
      rw [ha]
  | succ r ih =>
      intro k hk a₁ a₂ hagree
      have hklt : k < n := by omega
      unfold QCPInstance.evalAux
      simp only [hklt, ↓reduceDIte]
      have hstep : ∀ b : Bool,
          F.evalAux (k + 1) (updateAssign a₁ ⟨k, hklt⟩ b) =
            F.evalAux (k + 1) (updateAssign a₂ ⟨k, hklt⟩ b) := fun b =>
        ih (k + 1) (by omega) _ _ fun i hi => by
          dsimp only [updateAssign]
          by_cases heq : i = ⟨k, hklt⟩
          · simp [heq]
          · have hlt : i.val < k := by
              have hne : i.val ≠ k := fun h => heq (Fin.ext h)
              omega
            simp [heq, hagree i hlt]
      cases F.quant ⟨k, hklt⟩ <;> simp only [hstep]

/-- Causal universal countermodel strategy for `F : QCPInstance n`: each universal variable `u`
chooses a Boolean response depending only on strictly earlier existential variables (`x.val < u.val`). -/
structure QCPUnivStrategy {n : Nat} (F : QCPInstance n) where
  -- Response bit for each variable (used on universal variables).
  resp : Fin n → Assignment n → Bool
  -- Causality: `resp u` depends strictly on existential variables left of `u`.
  causal : ∀ (u : Fin n) (e₁ e₂ : Assignment n), F.quant u = .univ →
    (∀ x : Fin n, x.val < u.val → F.quant x = .exist → e₁ x = e₂ x) →
    resp u e₁ = resp u e₂

/-- Combined assignment induced by existential play `e` against universal strategy `S`. -/
def QCPUnivStrategy.playAssign {n : Nat} {F : QCPInstance n}
    (S : QCPUnivStrategy F) (e : Assignment n) : Assignment n :=
  fun i => if F.quant i = .exist then e i else S.resp i e

/-- Universal strategy `S` falsifies `F` if every existential play violates some inequality in `F`. -/
def QCPUnivStrategy.Falsifies {n : Nat} {F : QCPInstance n} (S : QCPUnivStrategy F) : Prop :=
  ∀ e : Assignment n, evalCPLineqList F.ineqs (S.playAssign e) = false

/-- A closed quantified inequality system `F` is semantically false if it admits a winning
universal strategy. -/
def QCPInstance.IsFalse {n : Nat} (F : QCPInstance n) : Prop :=
  ∃ S : QCPUnivStrategy F, S.Falsifies

/-- Round-by-round universal strategy for `F : QCPInstance n`: each universal variable `u` responds
as a function of all strictly earlier variables (`v.val < u.val`, both existential and universal). -/
structure QCPRoundStrategy {n : Nat} (F : QCPInstance n) where
  -- Response bit for each universal variable given the prefix assignment.
  resp : Fin n → Assignment n → Bool
  -- Prefix causality: `resp u` depends only on variables with index `< u.val`.
  causal : ∀ (u : Fin n) (a₁ a₂ : Assignment n), F.quant u = .univ →
    (∀ v : Fin n, v.val < u.val → a₁ v = a₂ v) →
    resp u a₁ = resp u a₂

/-- Execute a round-by-round strategy `R` against existential assignment `e` from index `k` up to `n`. -/
def QCPRoundStrategy.playAux {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) (e : Assignment n) (k : Nat) (acc : Assignment n) : Assignment n :=
  if hk : k < n then
    let v : Fin n := ⟨k, hk⟩
    let bit := match F.quant v with | .exist => e v | .univ => R.resp v acc
    R.playAux e (k + 1) (updateAssign acc v bit)
  else
    acc
termination_by n - k

/-- Full assignment produced by playing round-by-round strategy `R` against existential choices `e`. -/
def QCPRoundStrategy.playAssign {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) (e : Assignment n) : Assignment n :=
  R.playAux e 0 (fun _ => false)

/-- `playAux` never modifies coordinates `< k`. -/
theorem QCPRoundStrategy.playAux_lt {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) (e : Assignment n) :
    ∀ (rem k : Nat), k + rem = n → ∀ (acc : Assignment n) (i : Fin n),
      i.val < k → R.playAux e k acc i = acc i := by
  intro rem
  induction rem with
  | zero =>
      intro k hk acc i _
      unfold QCPRoundStrategy.playAux
      have hnot : ¬ k < n := by omega
      simp [hnot]
  | succ r ih =>
      intro k hk acc i hi
      have hklt : k < n := by omega
      unfold QCPRoundStrategy.playAux
      simp only [hklt, ↓reduceDIte]
      rw [ih (k + 1) (by omega) _ i (by omega)]
      have hne : i ≠ ⟨k, hklt⟩ := fun h => by subst h; simp at hi
      simp [updateAssign, hne]

/-- At each existential coordinate `i ≥ k`, `playAux` places `e i`; at each universal coordinate `i ≥ k`,
it places `R.resp i (R.playAux e k acc)`. -/
theorem QCPRoundStrategy.playAux_spec {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) (e : Assignment n) :
    ∀ (rem k : Nat), k + rem = n → ∀ (acc : Assignment n) (i : Fin n),
      k ≤ i.val →
      R.playAux e k acc i =
        match F.quant i with
        | .exist => e i
        | .univ => R.resp i (R.playAux e k acc) := by
  intro rem
  induction rem with
  | zero =>
      intro k hk _ i hi; omega
  | succ r ih =>
      intro k hk acc i hi
      have hklt : k < n := by omega
      unfold QCPRoundStrategy.playAux
      simp only [hklt, ↓reduceDIte]
      by_cases hik : i.val = k
      · have hieq : i = ⟨k, hklt⟩ := Fin.ext hik
        subst hieq
        let bit := match F.quant ⟨k, hklt⟩ with | .exist => e ⟨k, hklt⟩ | .univ => R.resp ⟨k, hklt⟩ acc
        have hlt := R.playAux_lt e r (k + 1) (by omega) (updateAssign acc ⟨k, hklt⟩ bit) ⟨k, hklt⟩ (by omega)
        have hres : R.playAux e (k + 1) (updateAssign acc ⟨k, hklt⟩ bit) ⟨k, hklt⟩ = bit := by
          rw [hlt]; simp [updateAssign]
        rw [hres]
        cases hq : F.quant ⟨k, hklt⟩
        · dsimp only [bit]; rw [hq]
        · dsimp only [bit]; rw [hq]
          apply R.causal ⟨k, hklt⟩ acc _ hq
          intro v hv
          rw [R.playAux_lt e r (k + 1) (by omega) _ v (by omega)]
          have hne : v ≠ ⟨k, hklt⟩ := fun h => by subst h; simp at hv
          simp [updateAssign, hne]
      · exact ih (k + 1) (by omega) _ i (by omega)

/-- `playAux` agrees on all coordinates `< m` whenever `acc₁, acc₂` agree `< k` and `e₁, e₂` agree
on existential coordinates in `[k, m)`. -/
theorem QCPRoundStrategy.playAux_congr {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) :
    ∀ (rem k : Nat), k + rem = n → ∀ (m : Nat) (e₁ e₂ acc₁ acc₂ : Assignment n),
      (∀ i : Fin n, i.val < k → acc₁ i = acc₂ i) →
      (∀ i : Fin n, k ≤ i.val → i.val < m → F.quant i = .exist → e₁ i = e₂ i) →
      ∀ i : Fin n, i.val < m → R.playAux e₁ k acc₁ i = R.playAux e₂ k acc₂ i := by
  intro rem
  induction rem with
  | zero =>
      intro k hk m e₁ e₂ acc₁ acc₂ hacc _ i _
      unfold QCPRoundStrategy.playAux
      have hnot : ¬ k < n := by omega
      simp only [hnot, ↓reduceDIte]
      exact hacc i (by omega)
  | succ r ih =>
      intro k hk m e₁ e₂ acc₁ acc₂ hacc he i him
      have hklt : k < n := by omega
      unfold QCPRoundStrategy.playAux
      simp only [hklt, ↓reduceDIte]
      by_cases hkm : k < m
      · have hbit :
            (match F.quant ⟨k, hklt⟩ with | .exist => e₁ ⟨k, hklt⟩ | .univ => R.resp ⟨k, hklt⟩ acc₁) =
            (match F.quant ⟨k, hklt⟩ with | .exist => e₂ ⟨k, hklt⟩ | .univ => R.resp ⟨k, hklt⟩ acc₂) := by
          cases hq : F.quant ⟨k, hklt⟩
          · exact he ⟨k, hklt⟩ (le_refl k) hkm hq
          · exact R.causal ⟨k, hklt⟩ acc₁ acc₂ hq hacc
        rw [hbit]
        apply ih (k + 1) (by omega) m e₁ e₂ _ _
        · intro j hj
          dsimp only [updateAssign]
          by_cases hjk : j = ⟨k, hklt⟩
          · simp [hjk]
          · have hlt : j.val < k := by have hne : j.val ≠ k := fun h => hjk (Fin.ext h); omega
            simp [hjk, hacc j hlt]
        · intro j hj1 hj2 hjq; exact he j (by omega) hj2 hjq
        · exact him
      · rw [R.playAux_lt e₁ r (k + 1) (by omega) _ i (by omega),
            R.playAux_lt e₂ r (k + 1) (by omega) _ i (by omega)]
        have hne : i ≠ ⟨k, hklt⟩ := fun h => by subst h; simp at him; omega
        simp [updateAssign, hne, hacc i (by omega)]

/-- Compile any round-by-round universal strategy `R` into a causal `QCPUnivStrategy F` inducing the
exact same play assignment on every existential play `e`. -/
def QCPRoundStrategy.toUnivStrategy {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) : QCPUnivStrategy F where
  resp := fun u e => R.playAssign e u
  causal := fun u e₁ e₂ huq hagree =>
    R.playAux_congr n 0 (Nat.zero_add n) (u.val + 1) e₁ e₂ _ _
      (fun _ h => (Nat.not_lt_zero _ h).elim)
      (fun x _ hlt hxq => by
        by_cases hxu : x.val < u.val
        · exact hagree x hxu hxq
        · exfalso
          have hxeq : x = u := Fin.ext (by omega)
          subst hxeq; rw [hxq] at huq; cases huq)
      u (Nat.lt_succ_self u.val)

/-- `R.toUnivStrategy.playAssign e = R.playAssign e` for every existential play `e`. -/
theorem QCPRoundStrategy.toUnivStrategy_playAssign {n : Nat} {F : QCPInstance n}
    (R : QCPRoundStrategy F) (e : Assignment n) :
    R.toUnivStrategy.playAssign e = R.playAssign e := by
  funext i
  dsimp only [QCPUnivStrategy.playAssign, QCPRoundStrategy.toUnivStrategy]
  have hsp := R.playAux_spec e n 0 (Nat.zero_add n) (fun _ => false) i (Nat.zero_le _)
  cases hq : F.quant i
  · rw [hq] at hsp; simp only [↓reduceIte]; exact hsp.symm
  · simp

/-- Winning condition for a round-by-round strategy `R`: falsifies `F.ineqs` for every existential play. -/
def QCPRoundStrategy.falsifies {n : Nat} {F : QCPInstance n} (R : QCPRoundStrategy F) : Prop :=
  ∀ e : Assignment n, evalCPLineqList F.ineqs (R.playAssign e) = false

/-- Existence of a winning universal strategy implies `F.eval = false`. -/
theorem QCPInstance.eval_eq_false_of_isFalse {n : Nat} {F : QCPInstance n}
    (hF : F.IsFalse) : F.eval = false := by
  rcases hF with ⟨S, hS⟩
  have haux : ∀ (rem k : Nat), k + rem = n → ∀ (e : Assignment n),
      F.evalAux k (S.playAssign e) = false := by
    intro rem
    induction rem with
    | zero =>
        intro k hk e
        unfold QCPInstance.evalAux
        have hnot : ¬ k < n := by omega
        simp only [hnot, ↓reduceDIte]
        exact hS e
    | succ r ih =>
        intro k hk e
        have hklt : k < n := by omega
        unfold QCPInstance.evalAux
        simp only [hklt, ↓reduceDIte]
        let v : Fin n := ⟨k, hklt⟩
        cases hq : F.quant v
        · -- Existential variable: both branches (`false` and `true`) falsify via `e[v ↦ b]`.
          have hbr : ∀ b : Bool, F.evalAux (k + 1) (updateAssign (S.playAssign e) v b) = false := by
            intro b
            have heq : F.evalAux (k + 1) (updateAssign (S.playAssign e) v b) =
                F.evalAux (k + 1) (S.playAssign (updateAssign e v b)) := by
              apply F.evalAux_congr r (k + 1) (by omega)
              intro i hi
              dsimp only [updateAssign, QCPUnivStrategy.playAssign]
              by_cases hiv : i = v
              · subst hiv; simp [hq]
              · simp only [hiv, ↓reduceIte]
                by_cases hiex : F.quant i = .exist
                · simp [hiex]
                · simp only [hiex, ↓reduceIte]
                  have hiu : F.quant i = .univ := by cases hqi : F.quant i <;> simp [hqi] at hiex ⊢
                  apply S.causal i e (updateAssign e v b) hiu
                  intro x hxi _
                  have hxv : x ≠ v := fun h => by
                    subst h
                    have hik : i.val ≠ k := fun h => hiv (Fin.ext h)
                    have : v.val = k := rfl
                    omega
                  simp [updateAssign, hxv]
            rw [heq]
            exact ih (k + 1) (by omega) (updateAssign e v b)
          dsimp only [v] at hbr
          simp [hbr false, hbr true]
        · -- Universal variable: the strategy's own bit `b = S.resp v e` matches `S.playAssign e`.
          let b := S.resp v e
          have hupd : updateAssign (S.playAssign e) v b = S.playAssign e := by
            funext i
            dsimp only [updateAssign, QCPUnivStrategy.playAssign]
            by_cases hiv : i = v
            · subst hiv; simp [hq, b]
            · simp [hiv]
          have hfalse : F.evalAux (k + 1) (updateAssign (S.playAssign e) v b) = false := by
            rw [hupd]; exact ih (k + 1) (by omega) e
          dsimp only [v] at hfalse
          cases hb : b <;> rw [hb] at hfalse <;> simp [hfalse]
  have h0 := haux n 0 (Nat.zero_add n) (fun _ => false)
  have hcongr := F.evalAux_congr n 0 (Nat.zero_add n) (fun _ => false) (S.playAssign (fun _ => false))
    (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  dsimp only [QCPInstance.eval]
  rw [hcongr, h0]

/-- Convert a `QClause` of a `PCNF Φ` into its standard Cutting Planes linear inequality
`∑_{pos} x_i + ∑_{neg} (1 - x_j) ≥ 1` indexed by prefix positions `Fin Φ.qprefix.length`
(BCMS Definition 2). -/
def qclauseToCPLineq (Φ : PCNF) (c : QClause) : CPLineq Φ.qprefix.length :=
  { coeffs := fun i =>
      intSum c (fun l => if l.var == (Φ.qprefix[i.val]'i.isLt).2 then (if l.sign then 1 else -1) else 0)
    rhs := 1 - intSum c (fun l => if l.sign then 0 else 1) }

/-- Convert a closed `PCNF Φ` into its standard quantified inequality system `QCPInstance`
(BCMS Definition 2). -/
def pcnfToQCP (Φ : PCNF) : QCPInstance Φ.qprefix.length where
  quant := fun i => (Φ.qprefix[i.val]'i.isLt).1
  ineqs := Φ.matrix.map (qclauseToCPLineq Φ)

/-- Closedness condition for `PCNF`: prefix variables are duplicate-free and cover every matrix
literal. -/
def IsClosedPCNF (Φ : PCNF) : Prop :=
  (prefixVars Φ.qprefix).Nodup ∧ ∀ c ∈ Φ.matrix, ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix

/-- Lift a prefix-indexed `Assignment Φ.qprefix.length` to a `QAssign` (`Nat → Bool`). -/
def liftPrefixAssign (Φ : PCNF) (a : Assignment Φ.qprefix.length) : QAssign :=
  fun v =>
    if h : levelOf Φ.qprefix v < Φ.qprefix.length then
      a ⟨levelOf Φ.qprefix v, h⟩
    else
      false

/-- Helper: looking up `levelOf P v` in `P` recovers variable `v`. -/
private theorem prefix_getElem_levelOf : ∀ (P : Prefix) (v : Nat) (h : levelOf P v < P.length),
    (P[levelOf P v]'h).2 = v
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | (q, w) :: tl, v, h => by
      dsimp only [levelOf] at h ⊢
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [hvw, ↓reduceIte] at h ⊢
        have hlt : levelOf tl v < tl.length := by simp at h; omega
        have hsucc : 1 + levelOf tl v = levelOf tl v + 1 := Nat.add_comm _ _
        simp only [hsucc, List.getElem_cons_succ]
        exact prefix_getElem_levelOf tl v hlt

/-- For a closed `PCNF Φ`, evaluating `qclauseToCPLineq Φ c` on `a` matches `c.eval (liftPrefixAssign Φ a)`
exactly (BCMS Definition 2). -/
theorem qclauseToCPLineq_eval_iff {Φ : PCNF} (hnd : (prefixVars Φ.qprefix).Nodup)
    {c : QClause} (hcov : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix)
    (a : Assignment Φ.qprefix.length) :
    (qclauseToCPLineq Φ c).eval a = c.eval (liftPrefixAssign Φ a) := by
  have hvar_eq : ∀ (l : QLit), l.var ∈ prefixVars Φ.qprefix →
      ∃! i : Fin Φ.qprefix.length, (Φ.qprefix[i.val]'i.isLt).2 = l.var := by
    intro l hl
    have hlt : levelOf Φ.qprefix l.var < Φ.qprefix.length :=
      levelOf_lt_length_iff_mem_vars.mpr hl
    have hget : (Φ.qprefix[levelOf Φ.qprefix l.var]'hlt).2 = l.var :=
      prefix_getElem_levelOf Φ.qprefix l.var hlt
    refine ⟨⟨levelOf Φ.qprefix l.var, hlt⟩, hget, fun j hj => ?_⟩
    apply Fin.ext
    have hnd_get := List.nodup_iff_injective_getElem.mp hnd
    let pvs := prefixVars Φ.qprefix
    have hlen : pvs.length = Φ.qprefix.length := List.length_map _
    have hlt1 : j.val < pvs.length := by omega
    have hlt2 : levelOf Φ.qprefix l.var < pvs.length := by omega
    have h1 : pvs[j.val]'hlt1 = pvs[levelOf Φ.qprefix l.var]'hlt2 := by
      simp only [pvs, prefixVars, List.getElem_map, hj, hget]
    exact congrArg (fun x : Fin pvs.length => x.val)
      (hnd_get (a₁ := ⟨j.val, hlt1⟩) (a₂ := ⟨levelOf Φ.qprefix l.var, hlt2⟩) h1)
  have hlhs : (qclauseToCPLineq Φ c).lhs a + intSum c (fun l => if l.sign then 0 else 1) =
      intSum c (fun l => if l.eval (liftPrefixAssign Φ a) then 1 else 0) := by
    have hlhs1 : (qclauseToCPLineq Φ c).lhs a =
        intSum c (fun l => if liftPrefixAssign Φ a l.var then (if l.sign then 1 else -1) else 0) := by
      dsimp only [CPLineq.lhs, qclauseToCPLineq]
      have hpush : intSum (List.finRange Φ.qprefix.length)
          (fun i => if a i then intSum c (fun l =>
            if l.var == (Φ.qprefix[i.val]'i.isLt).2 then (if l.sign then 1 else -1) else 0) else 0) =
          intSum (List.finRange Φ.qprefix.length) (fun i => intSum c (fun l =>
            if a i then (if l.var == (Φ.qprefix[i.val]'i.isLt).2 then (if l.sign then 1 else -1) else 0) else 0)) := by
        refine intSum_congr fun i _ => ?_
        cases a i
        · have hz : intSum c (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
          exact hz.symm
        · rfl
      rw [hpush, intSum_comm]
      refine intSum_congr fun l hl => ?_
      obtain ⟨i₀, hi₀_eq, hi₀_uniq⟩ := hvar_eq l (hcov l hl)
      have hlt_lvl : levelOf Φ.qprefix l.var < Φ.qprefix.length :=
        levelOf_lt_length_iff_mem_vars.mpr (hcov l hl)
      have hi₀_lvl : i₀ = ⟨levelOf Φ.qprefix l.var, hlt_lvl⟩ :=
        (hi₀_uniq ⟨levelOf Φ.qprefix l.var, hlt_lvl⟩ (prefix_getElem_levelOf Φ.qprefix l.var hlt_lvl)).symm
      rw [intSum_finRange_single _ i₀]
      · dsimp only [liftPrefixAssign]
        simp only [hlt_lvl, ↓reduceDIte, ← hi₀_lvl, hi₀_eq, beq_self_eq_true, ↓reduceIte]
      · intro j hjne
        have hne : (l.var == (Φ.qprefix[j.val]'j.isLt).2) = false :=
          decide_eq_false fun h => hjne (hi₀_uniq j h.symm)
        cases a j <;> simp [hne]
    rw [hlhs1, ← intSum_add]
    refine intSum_congr fun l _ => ?_
    cases hval : liftPrefixAssign Φ a l.var <;> cases hsg : l.sign <;>
      simp [QLit.eval, hval, hsg]
  have hiff : (1 : Int) ≤ intSum c (fun l => if l.eval (liftPrefixAssign Φ a) then 1 else 0) ↔
      c.eval (liftPrefixAssign Φ a) = true := by
    clear hlhs hcov
    induction c with
    | nil => simp [QClause.eval]
    | cons x xs ih =>
        rw [intSum_cons]
        have hx0 : (0 : Int) ≤ if x.eval (liftPrefixAssign Φ a) then 1 else 0 := by
          cases x.eval (liftPrefixAssign Φ a) <;> omega
        have hxs0 : (0 : Int) ≤ intSum xs (fun l => if l.eval (liftPrefixAssign Φ a) then 1 else 0) :=
          intSum_nonneg fun l _ => by cases l.eval (liftPrefixAssign Φ a) <;> omega
        have hcl : QClause.eval (x :: xs) (liftPrefixAssign Φ a) =
            (x.eval (liftPrefixAssign Φ a) || QClause.eval xs (liftPrefixAssign Φ a)) := rfl
        rw [hcl, Bool.or_eq_true]
        cases hx : x.eval (liftPrefixAssign Φ a)
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, false_or]
          exact ih
        · simp only [↓reduceIte, true_or, iff_true]; omega
  cases hev : c.eval (liftPrefixAssign Φ a)
  · have hlt : intSum c (fun l => if l.eval (liftPrefixAssign Φ a) then 1 else 0) < 1 := by
      by_contra hge
      have ht := hiff.mp (by omega)
      rw [hev] at ht; cases ht
    dsimp only [CPLineq.eval, qclauseToCPLineq] at hlhs ⊢
    exact decide_eq_false (by omega)
  · have hge := hiff.mpr hev
    rw [CPLineq.eval_eq_true_iff]
    dsimp only [qclauseToCPLineq] at hlhs ⊢
    omega

/-- **BCMS Proposition 3 (`pcnfToQCP_eval_eq`):**
For every closed prenex CNF `Φ`, its standard Cutting Planes encoding `pcnfToQCP Φ` has the
exact same QBF truth value (`(pcnfToQCP Φ).eval = evalPCNF Φ`). -/
theorem pcnfToQCP_eval_eq {Φ : PCNF} (hΦ : IsClosedPCNF Φ) :
    (pcnfToQCP Φ).eval = evalPCNF Φ := by
  have haux : ∀ (rem k : Nat), k + rem = Φ.qprefix.length →
      ∀ (a : Assignment Φ.qprefix.length) (qa : QAssign),
        (∀ i : Fin Φ.qprefix.length, i.val < k → qa (Φ.qprefix[i.val]'i.isLt).2 = a i) →
        (pcnfToQCP Φ).evalAux k a = evalPrefixAux (Φ.qprefix.drop k) Φ.matrix qa := by
    intro rem
    induction rem with
    | zero =>
        intro k hk a qa hagree
        have hnot : ¬ k < Φ.qprefix.length := by omega
        unfold QCPInstance.evalAux
        simp only [hnot, ↓reduceDIte]
        have hdrop : Φ.qprefix.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]
        dsimp only [evalPrefixAux, evalCPLineqList, pcnfToQCP, evalMatrix]
        rw [List.all_map]
        have hqa_eq : ∀ v ∈ prefixVars Φ.qprefix, qa v = liftPrefixAssign Φ a v := by
          intro v hv
          have hlt := levelOf_lt_length_iff_mem_vars.mpr hv
          have hget : (Φ.qprefix[levelOf Φ.qprefix v]'hlt).2 = v :=
            prefix_getElem_levelOf Φ.qprefix v hlt
          dsimp only [liftPrefixAssign]
          simp only [hlt, ↓reduceDIte]
          have := hagree ⟨levelOf Φ.qprefix v, hlt⟩ (by omega)
          rwa [hget] at this
        have hall_eq : ∀ cs : List QClause,
            (∀ c ∈ cs, ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) →
            cs.all (fun c => (qclauseToCPLineq Φ c).eval a) = cs.all (fun c => c.eval qa) := by
          intro cs
          induction cs with
          | nil => intro _; rfl
          | cons c rest ihc =>
              intro hcs
              simp only [List.all_cons]
              have hc := qclauseToCPLineq_eval_iff hΦ.1 (hcs c List.mem_cons_self) a
              have hcongr : c.eval (liftPrefixAssign Φ a) = c.eval qa :=
                QClause.eval_congr fun l hl => (hqa_eq l.var (hcs c List.mem_cons_self l hl)).symm
              rw [hc, hcongr, ihc (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))]
        exact hall_eq Φ.matrix hΦ.2
    | succ r ih =>
        intro k hk a qa hagree
        have hklt : k < Φ.qprefix.length := by omega
        unfold QCPInstance.evalAux
        simp only [hklt, ↓reduceDIte]
        have hdrop : Φ.qprefix.drop k = (Φ.qprefix[k]'hklt) :: Φ.qprefix.drop (k + 1) :=
          List.drop_eq_getElem_cons hklt
        rw [hdrop]
        have hbranch : ∀ b : Bool,
            (pcnfToQCP Φ).evalAux (k + 1) (updateAssign a ⟨k, hklt⟩ b) =
              evalPrefixAux (Φ.qprefix.drop (k + 1)) Φ.matrix
                (QBFProofComplexityCore.updateAssign qa (Φ.qprefix[k]'hklt).2 b) := by
          intro b
          apply ih (k + 1) (by omega)
          intro i hi
          by_cases hik : i.val = k
          · have hieq : i = ⟨k, hklt⟩ := Fin.ext hik
            subst hieq; simp [updateAssign, QBFProofComplexityCore.updateAssign]
          · have hlt : i.val < k := by omega
            have hne_i : i ≠ ⟨k, hklt⟩ := fun h => hik (congrArg Fin.val h)
            have hne_v : (Φ.qprefix[i.val]'i.isLt).2 ≠ (Φ.qprefix[k]'hklt).2 := by
              intro heq
              have hnd_get := List.nodup_iff_injective_getElem.mp hΦ.1
              let pvs := prefixVars Φ.qprefix
              have hlen : pvs.length = Φ.qprefix.length := List.length_map _
              have hlt1 : i.val < pvs.length := by omega
              have hlt2 : k < pvs.length := by omega
              have h1 : pvs[i.val]'hlt1 = pvs[k]'hlt2 := by
                simp only [pvs, prefixVars, List.getElem_map, heq]
              exact hik (congrArg (fun x : Fin pvs.length => x.val)
                (hnd_get (a₁ := ⟨i.val, hlt1⟩) (a₂ := ⟨k, hlt2⟩) h1))
            simp [updateAssign, QBFProofComplexityCore.updateAssign, hne_i, hne_v, hagree i hlt]
        rcases hhd : Φ.qprefix[k]'hklt with ⟨q, w⟩
        have hbranch' : ∀ b : Bool,
            (pcnfToQCP Φ).evalAux (k + 1) (updateAssign a ⟨k, hklt⟩ b) =
              evalPrefixAux (Φ.qprefix.drop (k + 1)) Φ.matrix
                (QBFProofComplexityCore.updateAssign qa w b) := by
          intro b; simpa [hhd] using hbranch b
        have hqeq : (pcnfToQCP Φ).quant ⟨k, hklt⟩ = q := by
          dsimp only [pcnfToQCP]; rw [hhd]
        rw [hqeq]
        cases q <;> dsimp only [evalPrefixAux] <;> rw [hbranch' false, hbranch' true]
  exact haux Φ.qprefix.length 0 (Nat.zero_add _) (fun _ => false) (fun _ => false)
    (fun _ h => (Nat.not_lt_zero _ h).elim)

/-- Universal reduction operator on a linear inequality `l` and universal variable `u`
(BCMS Definition 1, rule 4):
- if `l.coeffs u > 0`, substitute `x_u ↦ 0` (drop `u`, keep `rhs`);
- if `l.coeffs u < 0`, substitute `x_u ↦ 1` (drop `u`, update `rhs ↦ rhs - l.coeffs u`). -/
def cpUnivRed {n : Nat} (l : CPLineq n) (u : Fin n) : CPLineq n :=
  { coeffs := fun v => if v = u then 0 else l.coeffs v
    rhs := if l.coeffs u < 0 then l.rhs - l.coeffs u else l.rhs }

/-- Choosing the reducing bit `b_u := decide (l.coeffs u < 0)` satisfies
`(cpUnivRed l u).eval a = l.eval (updateAssign a u b_u)` for every assignment `a`. -/
theorem cpUnivRed_eval_eq {n : Nat} (l : CPLineq n) (u : Fin n) (a : Assignment n) :
    (cpUnivRed l u).eval a = l.eval (updateAssign a u (decide (l.coeffs u < 0))) := by
  have hlhs : (cpUnivRed l u).lhs a =
      l.lhs (updateAssign a u (decide (l.coeffs u < 0))) -
        (if l.coeffs u < 0 then l.coeffs u else 0) := by
    dsimp only [CPLineq.lhs, cpUnivRed]
    have hdiff : intSum (List.finRange n) (fun i =>
          if updateAssign a u (decide (l.coeffs u < 0)) i then l.coeffs i else 0) -
        intSum (List.finRange n) (fun i => if a i then (if i = u then 0 else l.coeffs i) else 0) =
        if l.coeffs u < 0 then l.coeffs u else 0 := by
      rw [← intSum_sub]
      rw [intSum_finRange_single _ u]
      · dsimp only [updateAssign]
        by_cases hneg : l.coeffs u < 0 <;> simp [hneg]
      · intro j hjne
        dsimp only [updateAssign]
        simp [hjne]
    omega
  dsimp only [CPLineq.eval, cpUnivRed] at hlhs ⊢
  by_cases hneg : l.coeffs u < 0
  · simp only [hneg, ↓reduceIte] at hlhs ⊢
    exact decide_eq_decide.mpr (by omega)
  · simp only [hneg, ↓reduceIte, Int.sub_zero] at hlhs ⊢
    exact decide_eq_decide.mpr (by omega)

/-- Single inference step in syntactic `CP+∀red` (BCMS Definition 1). -/
inductive QCPStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomIneq (l : CPLineq n)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)
  | univRed (i : Nat) (u : Fin n)

/-- Inequality derived by a `QCPStep` given previously derived lines `prev`. -/
def QCPStep.ineq {n : Nat} (prev : List (CPLineq n)) : QCPStep n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomIneq l => l
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale k i => (prev.getD i (.zero n)).scale k
  | .div d i => (prev.getD i (.zero n)).div d
  | .univRed i u => cpUnivRed (prev.getD i (.zero n)) u

/-- Validity of a `QCPStep` relative to `F : QCPInstance n`, `prev`, and `normal : Bool`
(requiring `u` to be rightmost among ALL nonzero-coefficient variables when `normal = true`,
or only rightmost of all existential variables when `normal = false`). -/
def QCPStep.Valid {n : Nat} (normal : Bool) (F : QCPInstance n)
    (prev : List (CPLineq n)) : QCPStep n → Prop
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomIneq l => l ∈ F.ineqs
  | .add i j => i < prev.length ∧ j < prev.length
  | .scale _ i => i < prev.length
  | .div d i =>
      i < prev.length ∧ 0 < d ∧ ∀ v : Fin n, (prev.getD i (.zero n)).coeffs v % (d : Int) = 0
  | .univRed i u =>
      i < prev.length ∧ F.quant u = .univ ∧
      (∀ x : Fin n, (prev.getD i (.zero n)).coeffs x ≠ 0 → F.quant x = .exist → x.val < u.val) ∧
      (normal = true → ∀ v : Fin n, (prev.getD i (.zero n)).coeffs v ≠ 0 → v.val ≤ u.val)

/-- Execute a list of `QCPStep`s, accumulating all derived inequalities. -/
def qcpRun {n : Nat} (prev : List (CPLineq n)) : List (QCPStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => qcpRun (prev ++ [s.ineq prev]) ss

/-- Sequential validity predicate for a list of `QCPStep`s. -/
def qcpStepsValid {n : Nat} (normal : Bool) (F : QCPInstance n)
    (prev : List (CPLineq n)) : List (QCPStep n) → Prop
  | [] => True
  | s :: ss => s.Valid normal F prev ∧ qcpStepsValid normal F (prev ++ [s.ineq prev]) ss

/-- Unrestricted `CP+∀red` refutation of `F : QCPInstance n` (BCMS Definitions 1 & 4). -/
structure QCPProof {n : Nat} (F : QCPInstance n) where
  steps : List (QCPStep n)
  valid : qcpStepsValid false F [] steps
  nonempty : steps ≠ []
  last_contra : ((qcpRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines (`|π|`) in a `QCPProof`. -/
def QCPProof.size {n : Nat} {F : QCPInstance n} (π : QCPProof F) : Nat :=
  π.steps.length

/-- Normal-form `CP+∀red` refutation (BCMS Lemma 5: every `∀-red` reduces the rightmost nonzero
variable of its premise). -/
structure NormalQCPProof {n : Nat} (F : QCPInstance n) where
  steps : List (QCPStep n)
  valid : qcpStepsValid true F [] steps
  nonempty : steps ≠ []
  last_contra : ((qcpRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines (`|π|`) in a `NormalQCPProof`. -/
def NormalQCPProof.size {n : Nat} {F : QCPInstance n} (π : NormalQCPProof F) : Nat :=
  π.steps.length

/-- Single inference step in Semantic Cutting Planes with universal reduction (`semCP+∀red`,
BCMS Section 7): Boolean axioms, base inequalities, sound 2-premise semantic inference, or `∀-red`. -/
inductive SemQCPStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomIneq (l : CPLineq n)
  | semInfer (i j : Nat) (concl : CPLineq n)
  | univRed (i : Nat) (u : Fin n)

/-- Inequality derived by a `SemQCPStep` given previously derived lines `prev`. -/
def SemQCPStep.ineq {n : Nat} (prev : List (CPLineq n)) : SemQCPStep n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomIneq l => l
  | .semInfer _ _ concl => concl
  | .univRed i u => cpUnivRed (prev.getD i (.zero n)) u

/-- Validity of a `SemQCPStep` relative to `normal`, `F`, and `prev`. -/
def SemQCPStep.Valid {n : Nat} (normal : Bool) (F : QCPInstance n)
    (prev : List (CPLineq n)) : SemQCPStep n → Prop
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomIneq l => l ∈ F.ineqs
  | .semInfer i j concl =>
      i < prev.length ∧ j < prev.length ∧
      ∀ a : Assignment n,
        (prev.getD i (.zero n)).eval a = true →
        (prev.getD j (.zero n)).eval a = true →
        concl.eval a = true
  | .univRed i u =>
      i < prev.length ∧ F.quant u = .univ ∧
      (∀ x : Fin n, (prev.getD i (.zero n)).coeffs x ≠ 0 → F.quant x = .exist → x.val < u.val) ∧
      (normal = true → ∀ v : Fin n, (prev.getD i (.zero n)).coeffs v ≠ 0 → v.val ≤ u.val)

/-- Execute a list of `SemQCPStep`s, accumulating all derived inequalities. -/
def semQCPRun {n : Nat} (prev : List (CPLineq n)) : List (SemQCPStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => semQCPRun (prev ++ [s.ineq prev]) ss

/-- Sequential validity predicate for a list of `SemQCPStep`s. -/
def semQCPStepsValid {n : Nat} (normal : Bool) (F : QCPInstance n)
    (prev : List (CPLineq n)) : List (SemQCPStep n) → Prop
  | [] => True
  | s :: ss => s.Valid normal F prev ∧ semQCPStepsValid normal F (prev ++ [s.ineq prev]) ss

/-- Unrestricted `semCP+∀red` refutation of `F : QCPInstance n` (BCMS Section 7). -/
structure SemQCPProof {n : Nat} (F : QCPInstance n) where
  steps : List (SemQCPStep n)
  valid : semQCPStepsValid false F [] steps
  nonempty : steps ≠ []
  last_contra : ((semQCPRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines (`|π|`) in a `SemQCPProof`. -/
def SemQCPProof.size {n : Nat} {F : QCPInstance n} (π : SemQCPProof F) : Nat :=
  π.steps.length

/-- Normal-form `semCP+∀red` refutation (BCMS Section 7). -/
structure NormalSemQCPProof {n : Nat} (F : QCPInstance n) where
  steps : List (SemQCPStep n)
  valid : semQCPStepsValid true F [] steps
  nonempty : steps ≠ []
  last_contra : ((semQCPRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines (`|π|`) in a `NormalSemQCPProof`. -/
def NormalSemQCPProof.size {n : Nat} {F : QCPInstance n} (π : NormalSemQCPProof F) : Nat :=
  π.steps.length

/-! ### Structural Lemmas for `qcpRun`, `semQCPRun`, & `CP+∀red ≤_p semCP+∀red` -/

/-- Length of `qcpRun prev ss` equals `prev.length + ss.length`. -/
theorem qcpRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (QCPStep n)) :
    (qcpRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih => rw [qcpRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- `qcpRun` distributes over step-list concatenation. -/
theorem qcpRun_append {n : Nat} (prev : List (CPLineq n)) (s₁ s₂ : List (QCPStep n)) :
    qcpRun prev (s₁ ++ s₂) = qcpRun (qcpRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, qcpRun, ih]

/-- `qcpStepsValid` splits across step-list concatenation. -/
theorem qcpStepsValid_append {n : Nat} (normal : Bool) (F : QCPInstance n)
    (prev : List (CPLineq n)) (s₁ s₂ : List (QCPStep n)) :
    qcpStepsValid normal F prev (s₁ ++ s₂) ↔
      qcpStepsValid normal F prev s₁ ∧ qcpStepsValid normal F (qcpRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [qcpStepsValid, qcpRun]
  | cons s ss ih => simp only [List.cons_append, qcpStepsValid, qcpRun, ih, and_assoc]

/-- Earlier derived lines (`i < prev.length`) are preserved unchanged by `qcpRun prev ss`. -/
theorem qcpRun_prefix_getD {n : Nat} (prev : List (CPLineq n)) (ss : List (QCPStep n))
    {i : Nat} (hi : i < prev.length) :
    (qcpRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [qcpRun, ih _ hi', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Length of `semQCPRun prev ss` equals `prev.length + ss.length`. -/
theorem semQCPRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (SemQCPStep n)) :
    (semQCPRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih => rw [semQCPRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- `semQCPRun` distributes over step-list concatenation. -/
theorem semQCPRun_append {n : Nat} (prev : List (CPLineq n)) (s₁ s₂ : List (SemQCPStep n)) :
    semQCPRun prev (s₁ ++ s₂) = semQCPRun (semQCPRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, semQCPRun, ih]

/-- `semQCPStepsValid` splits across step-list concatenation. -/
theorem semQCPStepsValid_append {n : Nat} (normal : Bool) (F : QCPInstance n)
    (prev : List (CPLineq n)) (s₁ s₂ : List (SemQCPStep n)) :
    semQCPStepsValid normal F prev (s₁ ++ s₂) ↔
      semQCPStepsValid normal F prev s₁ ∧ semQCPStepsValid normal F (semQCPRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [semQCPStepsValid, semQCPRun]
  | cons s ss ih => simp only [List.cons_append, semQCPStepsValid, semQCPRun, ih, and_assoc]

/-- Earlier derived lines (`i < prev.length`) are preserved unchanged by `semQCPRun prev ss`. -/
theorem semQCPRun_prefix_getD {n : Nat} (prev : List (CPLineq n)) (ss : List (SemQCPStep n))
    {i : Nat} (hi : i < prev.length) :
    (semQCPRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [semQCPRun, ih _ hi', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Boolean non-negativity axiom `x_v ≥ 0` holds under every Boolean assignment. -/
theorem axiomNonneg_eval_true {n : Nat} (v : Fin n) (a : Assignment n) :
    (⟨fun w => if w == v then (1 : Int) else 0, 0⟩ : CPLineq n).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs]
  exact intSum_nonneg fun w _ => by
    cases a w <;> cases (w == v) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Boolean upper-bound axiom `-x_v ≥ -1` holds under every Boolean assignment. -/
theorem axiomUpper_eval_true {n : Nat} (v : Fin n) (a : Assignment n) :
    (⟨fun w => if w == v then (-1 : Int) else 0, -1⟩ : CPLineq n).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs]
  rw [intSum_finRange_single _ v]
  · cases a v <;> simp
  · intro j hjne
    have hbf : (j == v) = false := decide_eq_false hjne
    cases a j <;> simp [hbf]

/-- Translate a syntactic `QCPStep` list into an equivalent `SemQCPStep` list of identical length. -/
def qcpStepsToSem {n : Nat} (prev : List (CPLineq n)) : List (QCPStep n) → List (SemQCPStep n)
  | [] => []
  | s :: ss =>
      let s' : SemQCPStep n := match s with
        | .axiomNonneg v => .axiomNonneg v
        | .axiomUpper v => .axiomUpper v
        | .axiomIneq l => .axiomIneq l
        | .add i j => .semInfer i j (s.ineq prev)
        | .scale _ i => .semInfer i i (s.ineq prev)
        | .div _ i => .semInfer i i (s.ineq prev)
        | .univRed i u => .univRed i u
      s' :: qcpStepsToSem (prev ++ [s.ineq prev]) ss

private theorem qcpStepsToSem_spec {n : Nat} (normal : Bool) (F : QCPInstance n) :
    ∀ (ss : List (QCPStep n)) (prev : List (CPLineq n)),
      qcpStepsValid normal F prev ss →
      (qcpStepsToSem prev ss).length = ss.length ∧
      semQCPStepsValid normal F prev (qcpStepsToSem prev ss) ∧
      semQCPRun prev (qcpStepsToSem prev ss) = qcpRun prev ss
  | [], _, _ => ⟨rfl, trivial, rfl⟩
  | s :: ss, prev, ⟨hs, hss⟩ => by
      have hih := qcpStepsToSem_spec normal F ss (prev ++ [s.ineq prev]) hss
      cases s with
      | axiomNonneg v =>
          exact ⟨by simp [qcpStepsToSem, hih.1], ⟨trivial, hih.2.1⟩, hih.2.2⟩
      | axiomUpper v =>
          exact ⟨by simp [qcpStepsToSem, hih.1], ⟨trivial, hih.2.1⟩, hih.2.2⟩
      | axiomIneq l =>
          exact ⟨by simp [qcpStepsToSem, hih.1], ⟨hs, hih.2.1⟩, hih.2.2⟩
      | add i j =>
          refine ⟨by simp [qcpStepsToSem, hih.1], ⟨⟨hs.1, hs.2, fun a h1 h2 =>
            CPLineq.add_sound h1 h2⟩, hih.2.1⟩, hih.2.2⟩
      | scale k i =>
          refine ⟨by simp [qcpStepsToSem, hih.1], ⟨⟨hs, hs, fun a h1 _ =>
            CPLineq.scale_sound k h1⟩, hih.2.1⟩, hih.2.2⟩
      | div d i =>
          refine ⟨by simp [qcpStepsToSem, hih.1], ⟨⟨hs.1, hs.1, fun a h1 _ =>
            CPLineq.div_sound hs.2.1 (fun v _ => hs.2.2 v) h1⟩, hih.2.1⟩, hih.2.2⟩
      | univRed i u =>
          exact ⟨by simp [qcpStepsToSem, hih.1], ⟨hs, hih.2.1⟩, hih.2.2⟩

/-- Every syntactic `CP+∀red` refutation embeds into `semCP+∀red` with identical length
(`CP+∀red ≤_p semCP+∀red`, BCMS Section 7). -/
def qcp_to_semQCP {n : Nat} {F : QCPInstance n} (π : QCPProof F) : SemQCPProof F :=
  have hsp := qcpStepsToSem_spec false F π.steps [] π.valid
  { steps := qcpStepsToSem [] π.steps
    valid := hsp.2.1
    nonempty := fun h => π.nonempty (by
      have hl := hsp.1; rw [h, List.length_nil] at hl; exact List.eq_nil_of_length_eq_zero hl.symm)
    last_contra := by rw [hsp.1, hsp.2.2]; exact π.last_contra }

/-- `qcp_to_semQCP` preserves exact proof size. -/
theorem qcp_to_semQCP_size {n : Nat} {F : QCPInstance n} (π : QCPProof F) :
    (qcp_to_semQCP π).size = π.size :=
  (qcpStepsToSem_spec false F π.steps [] π.valid).1

/-- Every normal-form syntactic `CP+∀red` refutation embeds into normal-form `semCP+∀red`
with identical length. -/
def normalQCP_to_normalSemQCP {n : Nat} {F : QCPInstance n} (π : NormalQCPProof F) :
    NormalSemQCPProof F :=
  have hsp := qcpStepsToSem_spec true F π.steps [] π.valid
  { steps := qcpStepsToSem [] π.steps
    valid := hsp.2.1
    nonempty := fun h => π.nonempty (by
      have hl := hsp.1; rw [h, List.length_nil] at hl; exact List.eq_nil_of_length_eq_zero hl.symm)
    last_contra := by rw [hsp.1, hsp.2.2]; exact π.last_contra }

/-- `normalQCP_to_normalSemQCP` preserves exact proof size. -/
theorem normalQCP_to_normalSemQCP_size {n : Nat} {F : QCPInstance n} (π : NormalQCPProof F) :
    (normalQCP_to_normalSemQCP π).size = π.size :=
  (qcpStepsToSem_spec true F π.steps [] π.valid).1

/-! ### BCMS Lemma 5: Polynomial Normal-Form Conversion for `CP+∀red` and `semCP+∀red` -/

/-- All variables strictly to the right of `u` (`u.val < w.val`), listed in descending order. -/
def varsRightOfDesc (n : Nat) (u : Fin n) : List (Fin n) :=
  ((List.finRange n).reverse).filter (fun w => decide (u.val < w.val))

private theorem varsRightOfDesc_spec (n : Nat) (u : Fin n) :
    let ws := varsRightOfDesc n u
    ws.Nodup ∧
    ws.length ≤ n ∧
    (∀ w : Fin n, w ∈ ws ↔ u.val < w.val) ∧
    (∀ i j : Nat, (hi : i < ws.length) → (hj : j < ws.length) → i < j →
      (ws[j]'hj).val < (ws[i]'hi).val) := by
  dsimp only [varsRightOfDesc]
  have hnd : ((List.finRange n).reverse.filter (fun w => decide (u.val < w.val))).Nodup :=
    (List.nodup_reverse.mpr (List.nodup_finRange n)).filter _
  have hlen : ((List.finRange n).reverse.filter (fun w => decide (u.val < w.val))).length ≤ n := by
    calc ((List.finRange n).reverse.filter (fun w => decide (u.val < w.val))).length
        ≤ (List.finRange n).reverse.length := List.length_filter_le _ _
      _ = n := by simp
  have hmem : ∀ w : Fin n,
      w ∈ (List.finRange n).reverse.filter (fun w => decide (u.val < w.val)) ↔ u.val < w.val := by
    intro w; simp [List.mem_filter, List.mem_reverse, List.mem_finRange]
  have hpw : ((List.finRange n).reverse.filter (fun w => decide (u.val < w.val))).Pairwise
      (fun a b : Fin n => b.val < a.val) :=
    (List.pairwise_reverse.mpr (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
      simp [List.getElem_finRange, hab])).filter _
  exact ⟨hnd, hlen, hmem, fun i j hi hj hij => (List.pairwise_iff_getElem.mp hpw) i j hi hj hij⟩

/-- Fold `cpUnivRed` over a list of variables `ws`. -/
def cpUnivRedList {n : Nat} (l : CPLineq n) : List (Fin n) → CPLineq n
  | [] => l
  | w :: ws => cpUnivRedList (cpUnivRed l w) ws

/-- Emit sequential `.univRed` steps reducing `ws` starting from line index `curIdx`. -/
def emitQCPUnivRed {n : Nat} (curIdx : Nat) : List (Fin n) → List (QCPStep n)
  | [] => []
  | w :: ws => .univRed curIdx w :: emitQCPUnivRed (curIdx + 1) ws

/-- Emit `QCPStep`s adding `δ v * (x_v ≥ 0)` (when `δ v > 0`) or `(-δ v) * (-x_v ≥ -1)`
(when `δ v < 0`) to line `curIdx` for each variable `v ∈ vs`. -/
def emitAdjustCoeffs {n : Nat} (δ : Fin n → Int) (curIdx : Nat) : List (Fin n) → List (QCPStep n)
  | [] => []
  | v :: vs =>
      let d := δ v
      if 0 < d then
        [.axiomNonneg v, .scale d.natAbs (curIdx + 1), .add curIdx (curIdx + 2)] ++
          emitAdjustCoeffs δ (curIdx + 3) vs
      else if d < 0 then
        [.axiomUpper v, .scale d.natAbs (curIdx + 1), .add curIdx (curIdx + 2)] ++
          emitAdjustCoeffs δ (curIdx + 3) vs
      else
        emitAdjustCoeffs δ curIdx vs

private theorem cpUnivRedList_spec {n : Nat} (l : CPLineq n) (ws : List (Fin n)) (hnd : ws.Nodup) :
    (∀ v : Fin n, (cpUnivRedList l ws).coeffs v = if v ∈ ws then 0 else l.coeffs v) ∧
    (cpUnivRedList l ws).rhs =
      l.rhs - intSum ws (fun w => if l.coeffs w < 0 then l.coeffs w else 0) := by
  induction ws generalizing l with
  | nil => simp [cpUnivRedList]
  | cons w rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hwnot, hnd'⟩
      obtain ⟨hc, hr⟩ := ih (cpUnivRed l w) hnd'
      constructor
      · intro v; dsimp only [cpUnivRedList]; rw [hc v]; dsimp only [cpUnivRed]
        by_cases hv : v ∈ rest
        · simp [hv]
        · by_cases hvw : v = w
          · subst hvw; simp [hv]
          · simp [hv, hvw]
      · dsimp only [cpUnivRedList]; rw [hr, intSum_cons]
        have hcongr : intSum rest (fun x => if (cpUnivRed l w).coeffs x < 0 then (cpUnivRed l w).coeffs x else 0) =
            intSum rest (fun x => if l.coeffs x < 0 then l.coeffs x else 0) := by
          refine intSum_congr fun x hx => ?_
          have hne : x ≠ w := fun h => hwnot (h ▸ hx)
          simp [cpUnivRed, hne]
        rw [hcongr]; dsimp only [cpUnivRed]
        split_ifs <;> omega

private theorem emitQCPUnivRed_spec {n : Nat} (F : QCPInstance n) (u : Fin n)
    (ws : List (Fin n)) (prev : List (CPLineq n)) (startIdx : Nat)
    (hidx : startIdx < prev.length)
    (hlast : startIdx = prev.length - 1 ∨ ws = [])
    (hright : ∀ v : Fin n, (prev.getD startIdx (.zero n)).coeffs v ≠ 0 → v.val ≤ u.val ∨ v ∈ ws)
    (hgt : ∀ w ∈ ws, u.val < w.val)
    (huniv : ∀ w ∈ ws, F.quant w = .univ)
    (hdesc : ∀ i j : Nat, (hi : i < ws.length) → (hj : j < ws.length) → i < j →
      (ws[j]'hj).val < (ws[i]'hi).val)
    (hnd : ws.Nodup) :
    let ss := emitQCPUnivRed startIdx ws
    ss.length = ws.length ∧
    qcpStepsValid true F prev ss ∧
    (qcpRun prev ss).getD (if ws = [] then startIdx else prev.length + ws.length - 1) (.zero n) =
      cpUnivRedList (prev.getD startIdx (.zero n)) ws := by
  induction ws generalizing prev startIdx with
  | nil => simp [emitQCPUnivRed, qcpStepsValid, qcpRun, cpUnivRedList]
  | cons w rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hwnot, hnd'⟩
      have hw_gt : u.val < w.val := hgt w List.mem_cons_self
      have hw_univ : F.quant w = .univ := huniv w List.mem_cons_self
      have hw_max : ∀ v : Fin n, (prev.getD startIdx (.zero n)).coeffs v ≠ 0 → v.val ≤ w.val := by
        intro v hv
        rcases hright v hv with hle | hmem
        · omega
        · rcases List.mem_cons.mp hmem with rfl | hmrest
          · exact le_refl _
          · rcases List.mem_iff_getElem.mp hmrest with ⟨j, hj, rfl⟩
            exact le_of_lt (hdesc 0 (j + 1) (by simp) (by simp; omega) (Nat.zero_lt_succ j))
      have hstep_val : (QCPStep.univRed startIdx w).Valid true F prev := by
        refine ⟨hidx, hw_univ, fun x hx hex => ?_, fun _ => hw_max⟩
        have hle := hw_max x hx
        have hne : x ≠ w := fun h => by subst h; rw [hw_univ] at hex; cases hex
        have hne_val : x.val ≠ w.val := fun h => hne (Fin.ext h)
        omega
      let l₀ := prev.getD startIdx (.zero n)
      let l₁ := cpUnivRed l₀ w
      let prev' := prev ++ [l₁]
      have hidx_eq : startIdx = prev.length - 1 := hlast.resolve_right (List.cons_ne_nil _ _)
      have hstart1 : startIdx + 1 = prev.length := by omega
      have hget1 : prev'.getD (startIdx + 1) (.zero n) = l₁ := by
        rw [hstart1]; simp [prev', List.getD_eq_getElem?_getD]
      have hright' : ∀ v : Fin n, (prev'.getD (startIdx + 1) (.zero n)).coeffs v ≠ 0 →
          v.val ≤ u.val ∨ v ∈ rest := by
        intro v hv; rw [hget1] at hv
        by_cases hvw : v = w
        · subst hvw; simp [l₁, cpUnivRed] at hv
        · have hv0 : l₀.coeffs v ≠ 0 := by simpa [l₁, cpUnivRed, hvw] using hv
          rcases hright v hv0 with hle | hmem
          · exact Or.inl hle
          · rcases List.mem_cons.mp hmem with rfl | hmr
            · exact (hvw rfl).elim
            · exact Or.inr hmr
      have hih := ih prev' (startIdx + 1) (by simp [prev']; omega)
        (Or.inl (by simp [prev']; omega)) hright'
        (fun x hx => hgt x (List.mem_cons_of_mem w hx))
        (fun x hx => huniv x (List.mem_cons_of_mem w hx))
        (fun i j hi hj hij => by
          have hd := hdesc (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
          simpa only [List.getElem_cons_succ] using hd)
        hnd'
      refine ⟨by simp [emitQCPUnivRed, hih.1], ⟨hstep_val, hih.2.1⟩, ?_⟩
      change (qcpRun prev' (emitQCPUnivRed (startIdx + 1) rest)).getD _ (.zero n) =
        cpUnivRedList l₁ rest
      rw [← hget1]
      cases hrest : rest with
      | nil =>
          simp only [hrest, List.cons_ne_self, ↓reduceIte, List.length_singleton,
            emitQCPUnivRed, qcpRun] at hih ⊢
          have h1 : prev.length + 1 - 1 = startIdx + 1 := by omega
          rw [h1]; exact hih.2.2
      | cons w₂ rest₂ =>
          have hne1 : (w :: w₂ :: rest₂) ≠ [] := List.cons_ne_nil _ _
          have hne2 : (w₂ :: rest₂) ≠ [] := List.cons_ne_nil _ _
          simp only [hrest, hne1, hne2, ↓reduceIte] at hih ⊢
          have h1 : prev.length + (w :: w₂ :: rest₂).length - 1 =
              prev'.length + (w₂ :: rest₂).length - 1 := by simp [prev']; omega
          rw [h1]; exact hih.2.2

/-- Specification of `emitAdjustCoeffs`: emits `≤ 3 * vs.length` valid `QCPStep`s shifting each
coordinate `w ∈ vs` by `δ w` and shifting the right-hand side by `∑_{v ∈ vs, δ v < 0} δ v`. -/
theorem emitAdjustCoeffs_spec {n : Nat} (normal : Bool) (F : QCPInstance n)
    (δ : Fin n → Int) (vs : List (Fin n)) (prev : List (CPLineq n)) (curIdx : Nat)
    (hidx : curIdx = prev.length - 1) (hpos : 0 < prev.length) (hnd : vs.Nodup) :
    let ss := emitAdjustCoeffs δ curIdx vs
    ss.length ≤ 3 * vs.length ∧
    qcpStepsValid normal F prev ss ∧
    let out := (qcpRun prev ss).getD (prev.length + ss.length - 1) (.zero n)
    (∀ w : Fin n, out.coeffs w =
      (prev.getD curIdx (.zero n)).coeffs w + if w ∈ vs then δ w else 0) ∧
    out.rhs = (prev.getD curIdx (.zero n)).rhs +
      intSum vs (fun v => if δ v < 0 then δ v else 0) := by
  induction vs generalizing prev curIdx with
  | nil =>
      refine ⟨by simp [emitAdjustCoeffs], trivial, fun w => by simp [emitAdjustCoeffs, qcpRun, hidx],
        by simp [emitAdjustCoeffs, qcpRun, hidx]⟩
  | cons v rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hvnot, hnd'⟩
      let cur := prev.getD curIdx (.zero n)
      have h3step : ∀ (ax : QCPStep n) (l1 : CPLineq n),
          ax.ineq prev = l1 → ax.Valid normal F prev →
          let step3 : List (QCPStep n) :=
            [ax, .scale (δ v).natAbs (curIdx + 1), .add curIdx (curIdx + 2)]
          let l2 := l1.scale (δ v).natAbs
          let l3 := cur.add l2
          qcpRun prev step3 = prev ++ [l1, l2, l3] ∧
          qcpStepsValid normal F prev step3 ∧
          (qcpRun prev step3).getD (curIdx + 3) (.zero n) = l3 := by
        intro ax l1 hax_i hax_v
        have hrun : qcpRun prev [ax, .scale (δ v).natAbs (curIdx + 1), .add curIdx (curIdx + 2)] =
            prev ++ [l1, l1.scale (δ v).natAbs, cur.add (l1.scale (δ v).natAbs)] := by
          dsimp only [qcpRun]; rw [hax_i]
          have h1 : (prev ++ [l1]).getD (curIdx + 1) (.zero n) = l1 := by
            have : curIdx + 1 = prev.length := by omega
            rw [this]; simp [List.getD_eq_getElem?_getD]
          have h2 : ((prev ++ [l1]) ++ [l1.scale (δ v).natAbs]).getD curIdx (.zero n) = cur := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : curIdx < prev.length), cur]
          have h3 : ((prev ++ [l1]) ++ [l1.scale (δ v).natAbs]).getD (curIdx + 2) (.zero n) =
              l1.scale (δ v).natAbs := by
            have : curIdx + 2 = (prev ++ [l1]).length := by simp; omega
            rw [this]; simp [List.getD_eq_getElem?_getD]
          dsimp only [QCPStep.ineq]; rw [h1, h2, h3]; simp [List.append_assoc]
        refine ⟨hrun, ⟨hax_v, by dsimp only [QCPStep.Valid]; simp; omega,
          ⟨by simp; omega, by simp; omega⟩, trivial⟩, ?_⟩
        rw [hrun]
        have : curIdx + 3 = prev.length + 2 := by omega
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        have : prev.length + 2 - prev.length = 2 := by omega
        rw [this]; rfl
      dsimp only [emitAdjustCoeffs]
      by_cases hpos_d : 0 < δ v
      · simp only [hpos_d, ↓reduceIte]
        let step3 : List (QCPStep n) :=
          [.axiomNonneg v, .scale (δ v).natAbs (curIdx + 1), .add curIdx (curIdx + 2)]
        let l1 : CPLineq n := ⟨fun w => if w == v then 1 else 0, 0⟩
        obtain ⟨hrun3, hval3, hget3⟩ := h3step (.axiomNonneg v) l1 rfl trivial
        let prev' := qcpRun prev step3
        have hih := ih prev' (curIdx + 3) (by dsimp only [prev']; rw [hrun3]; simp; omega)
          (by dsimp only [prev']; rw [hrun3]; simp) hnd'
        have hnat : (((δ v).natAbs : Nat) : Int) = δ v := by omega
        have hnot_neg : ¬ δ v < 0 := by omega
        have hlen3 : prev.length + (step3.length + (emitAdjustCoeffs δ (curIdx + 3) rest).length) - 1 =
            prev'.length + (emitAdjustCoeffs δ (curIdx + 3) rest).length - 1 := by
          dsimp only [prev']; rw [hrun3]; simp [step3]; omega
        refine ⟨by rw [List.length_append]; simp; omega,
          (qcpStepsValid_append normal F prev step3 _).mpr ⟨hval3, hih.2.1⟩, fun w => ?_, ?_⟩
        · change ((qcpRun prev (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest)).getD
            (prev.length + (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest).length - 1) (.zero n)).coeffs w = _
          rw [qcpRun_append, List.length_append, hlen3]
          change ((qcpRun prev' _).getD _ (.zero n)).coeffs w = _
          rw [hih.2.2.1 w, hget3]; dsimp only [CPLineq.add, CPLineq.scale, l1]
          by_cases hwv : w = v
          · subst hwv; simp [hvnot, hnat, cur]
          · have hbf : (w == v) = false := decide_eq_false hwv; simp [hwv, hbf, cur]
        · change ((qcpRun prev (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest)).getD
            (prev.length + (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest).length - 1) (.zero n)).rhs = _
          rw [qcpRun_append, List.length_append, hlen3]
          change ((qcpRun prev' _).getD _ (.zero n)).rhs = _
          rw [hih.2.2.2, hget3, intSum_cons]
          simp only [hnot_neg, ↓reduceIte, Int.zero_add, CPLineq.add, CPLineq.scale, l1, Int.mul_zero,
            Int.add_zero, cur]
      · by_cases hneg_d : δ v < 0
        · simp only [hpos_d, hneg_d, ↓reduceIte]
          let step3 : List (QCPStep n) :=
            [.axiomUpper v, .scale (δ v).natAbs (curIdx + 1), .add curIdx (curIdx + 2)]
          let l1 : CPLineq n := ⟨fun w => if w == v then -1 else 0, -1⟩
          obtain ⟨hrun3, hval3, hget3⟩ := h3step (.axiomUpper v) l1 rfl trivial
          let prev' := qcpRun prev step3
          have hih := ih prev' (curIdx + 3) (by dsimp only [prev']; rw [hrun3]; simp; omega)
            (by dsimp only [prev']; rw [hrun3]; simp) hnd'
          have hnat : (((δ v).natAbs : Nat) : Int) = -δ v := by omega
          have hlen3 : prev.length + (step3.length + (emitAdjustCoeffs δ (curIdx + 3) rest).length) - 1 =
              prev'.length + (emitAdjustCoeffs δ (curIdx + 3) rest).length - 1 := by
            dsimp only [prev']; rw [hrun3]; simp [step3]; omega
          refine ⟨by rw [List.length_append]; simp; omega,
            (qcpStepsValid_append normal F prev step3 _).mpr ⟨hval3, hih.2.1⟩, fun w => ?_, ?_⟩
          · change ((qcpRun prev (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest)).getD
              (prev.length + (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest).length - 1) (.zero n)).coeffs w = _
            rw [qcpRun_append, List.length_append, hlen3]
            change ((qcpRun prev' _).getD _ (.zero n)).coeffs w = _
            rw [hih.2.2.1 w, hget3]; dsimp only [CPLineq.add, CPLineq.scale, l1]
            by_cases hwv : w = v
            · subst hwv
              simp only [beq_self_eq_true, ↓reduceIte, hvnot, List.mem_cons, true_or, Int.mul_neg,
                Int.mul_one, hnat, cur]
              omega
            · have hbf : (w == v) = false := decide_eq_false hwv; simp [hwv, hbf, cur]
          · change ((qcpRun prev (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest)).getD
              (prev.length + (step3 ++ emitAdjustCoeffs δ (curIdx + 3) rest).length - 1) (.zero n)).rhs = _
            rw [qcpRun_append, List.length_append, hlen3]
            change ((qcpRun prev' _).getD _ (.zero n)).rhs = _
            rw [hih.2.2.2, hget3, intSum_cons]
            simp only [hneg_d, ↓reduceIte, CPLineq.add, CPLineq.scale, l1, Int.mul_neg, Int.mul_one,
              hnat, cur]
            omega
        · simp only [hpos_d, hneg_d, ↓reduceIte]
          have hd0 : δ v = 0 := by omega
          have hih := ih prev curIdx hidx hpos hnd'
          refine ⟨by simp only [List.length_cons]; have := hih.1; omega, hih.2.1, fun w => ?_, ?_⟩
          · rw [hih.2.2.1 w]
            by_cases hwv : w = v
            · subst hwv; simp [hvnot, hd0]
            · simp [hwv]
          · rw [hih.2.2.2, intSum_cons]; simp only [hneg_d, ↓reduceIte, Int.zero_add]

/-- Extensionality for `CPLineq n`. -/
theorem cpLineq_ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v : Fin n, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; dsimp only at hc hr; subst hr; congr 1; exact funext hc

/-- **BCMS Lemma 5 (Syntactic `CP+∀red` Normal Form, `qcp_to_normal_form`):**
Every unrestricted `CP+∀red` refutation `π` of `F : QCPInstance n` converts constructively into
a normal-form `NormalQCPProof F` of size `≤ (4 * n + 2) * π.size` in which every `∀-red` step
reduces the rightmost nonzero variable of its premise. -/
theorem qcp_to_normal_form {n : Nat} {F : QCPInstance n} (π : QCPProof F) :
    ∃ π' : NormalQCPProof F, π'.size ≤ (4 * n + 2) * π.size := by
  have hsim : ∀ (ss : List (QCPStep n)) (prev prev' : List (CPLineq n)) (idxMap : Nat → Nat),
      qcpStepsValid false F prev ss →
      (∀ i < prev.length, idxMap i < prev'.length ∧ prev'.getD (idxMap i) (.zero n) = prev.getD i (.zero n)) →
      ∃ (emit : List (QCPStep n)) (idxMap' : Nat → Nat),
        emit.length ≤ (4 * n + 2) * ss.length ∧
        qcpStepsValid true F prev' emit ∧
        (∀ i < (qcpRun prev ss).length,
          idxMap' i < (qcpRun prev' emit).length ∧
          (qcpRun prev' emit).getD (idxMap' i) (.zero n) = (qcpRun prev ss).getD i (.zero n)) ∧
        (ss ≠ [] → emit ≠ [] ∧
          (qcpRun prev' emit).getD (prev'.length + emit.length - 1) (.zero n) =
            (qcpRun prev ss).getD (prev.length + ss.length - 1) (.zero n)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev prev' idxMap _ hmap
        exact ⟨[], idxMap, by simp, trivial, hmap, fun h => (h rfl).elim⟩
    | cons s rest ih =>
        intro prev prev' idxMap ⟨hs, hrest⟩ hmap
        have hstep1 : ∃ s_emit : List (QCPStep n),
            s_emit ≠ [] ∧
            s_emit.length ≤ 4 * n + 2 ∧
            qcpStepsValid true F prev' s_emit ∧
            (qcpRun prev' s_emit).getD (prev'.length + s_emit.length - 1) (.zero n) = s.ineq prev := by
          cases s with
          | axiomNonneg v =>
              exact ⟨[.axiomNonneg v], List.cons_ne_nil _ _, by simp, ⟨trivial, trivial⟩, by
                simp [qcpRun, QCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | axiomUpper v =>
              exact ⟨[.axiomUpper v], List.cons_ne_nil _ _, by simp, ⟨trivial, trivial⟩, by
                simp [qcpRun, QCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | axiomIneq l =>
              exact ⟨[.axiomIneq l], List.cons_ne_nil _ _, by simp, ⟨hs, trivial⟩, by
                simp [qcpRun, QCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | add i j =>
              obtain ⟨hi_lt, hi_eq⟩ := hmap i hs.1
              obtain ⟨hj_lt, hj_eq⟩ := hmap j hs.2
              exact ⟨[.add (idxMap i) (idxMap j)], List.cons_ne_nil _ _, by simp,
                ⟨⟨hi_lt, hj_lt⟩, trivial⟩, by
                  simp only [qcpRun, QCPStep.ineq, hi_eq, hj_eq]
                  simp [List.getD_eq_getElem?_getD]⟩
          | scale k i =>
              obtain ⟨hi_lt, hi_eq⟩ := hmap i hs
              exact ⟨[.scale k (idxMap i)], List.cons_ne_nil _ _, by simp, ⟨hi_lt, trivial⟩, by
                simp only [qcpRun, QCPStep.ineq, hi_eq]
                simp [List.getD_eq_getElem?_getD]⟩
          | div d i =>
              obtain ⟨hi_lt, hi_eq⟩ := hmap i hs.1
              refine ⟨[.div d (idxMap i)], List.cons_ne_nil _ _, by simp,
                ⟨⟨hi_lt, hs.2.1, fun v => by rw [hi_eq]; exact hs.2.2 v⟩, trivial⟩, by
                  simp only [qcpRun, QCPStep.ineq, hi_eq]
                  simp [List.getD_eq_getElem?_getD]⟩
          | univRed i u =>
              obtain ⟨hi_lt, hi_eq⟩ := hmap i hs.1
              let l := prev.getD i (.zero n)
              let ws := (varsRightOfDesc n u).filter (fun w => decide (l.coeffs w ≠ 0))
              have hbase := varsRightOfDesc_spec n u
              have hws_nd : ws.Nodup := hbase.1.filter _
              have hws_len : ws.length ≤ n := le_trans (List.length_filter_le _ _) hbase.2.1
              have hws_gt : ∀ w ∈ ws, u.val < w.val := fun w hw =>
                (hbase.2.2.1 w).mp (List.mem_filter.mp hw).1
              have hws_nz : ∀ w ∈ ws, l.coeffs w ≠ 0 := fun w hw =>
                of_decide_eq_true (List.mem_filter.mp hw).2
              have hws_univ : ∀ w ∈ ws, F.quant w = .univ := fun w hw => by
                cases hq : F.quant w with
                | univ => rfl
                | exist =>
                    have hlt := hs.2.2.1 w (hws_nz w hw) hq
                    have hgt := hws_gt w hw; omega
              have hws_desc : ∀ a b : Nat, (ha : a < ws.length) → (hb : b < ws.length) → a < b →
                  (ws[b]'hb).val < (ws[a]'ha).val := by
                have hpw0 : (varsRightOfDesc n u).Pairwise (fun x y : Fin n => y.val < x.val) :=
                  List.pairwise_iff_getElem.mpr hbase.2.2.2
                have hpw : ws.Pairwise (fun x y : Fin n => y.val < x.val) := hpw0.filter _
                exact fun a b ha hb hab => (List.pairwise_iff_getElem.mp hpw) a b ha hb hab
              let hcopy_step : List (QCPStep n) := [.scale 1 (idxMap i)]
              let acc0 := qcpRun prev' hcopy_step
              have hacc0_eq : acc0 = prev' ++ [l] := by
                have hsc1 : l.scale 1 = l := by
                  cases l; simp [CPLineq.scale]
                dsimp only [acc0, hcopy_step, qcpRun, QCPStep.ineq]; rw [hi_eq]; exact congrArg (prev' ++ [·]) hsc1
              have hcopy_val : qcpStepsValid true F prev' hcopy_step := ⟨hi_lt, trivial⟩
              have hacc0_last : acc0.getD prev'.length (.zero n) = l := by
                rw [hacc0_eq]; simp [List.getD_eq_getElem?_getD]
              have hright_l : ∀ v : Fin n, (acc0.getD prev'.length (.zero n)).coeffs v ≠ 0 →
                  v.val ≤ u.val ∨ v ∈ ws := by
                intro v hv; rw [hacc0_last] at hv
                by_cases hle : v.val ≤ u.val
                · exact Or.inl hle
                · exact Or.inr (List.mem_filter.mpr ⟨(hbase.2.2.1 v).mpr (by omega), decide_eq_true hv⟩)
              let ss_red := emitQCPUnivRed prev'.length ws
              have hred_sp := emitQCPUnivRed_spec F u ws acc0 prev'.length
                (by rw [hacc0_eq]; simp) (Or.inl (by rw [hacc0_eq]; simp))
                hright_l hws_gt hws_univ hws_desc hws_nd
              let acc1 := qcpRun acc0 ss_red
              let idx1 := if ws = [] then prev'.length else acc0.length + ws.length - 1
              have hidx1_eq : idx1 = acc1.length - 1 := by
                have hlen1 : acc1.length = prev'.length + 1 + ws.length := by
                  dsimp only [acc1]; rw [qcpRun_length, hred_sp.1, hacc0_eq]; simp
                have hlen0 : acc0.length = prev'.length + 1 := by rw [hacc0_eq]; simp
                dsimp only [idx1]; rw [hlen1, hlen0]
                split_ifs with hw0
                · rw [hw0]; simp
                · omega
              have hacc1_last : acc1.getD idx1 (.zero n) = cpUnivRedList l ws := by
                dsimp only [acc1, idx1, ss_red]; rw [← hacc0_last]; exact hred_sp.2.2
              have hl1_sp := cpUnivRedList_spec l ws hws_nd
              have hacc1_pos : 0 < acc1.length := by
                dsimp only [acc1]; rw [qcpRun_length, hacc0_eq]; simp
              have hu_val : (QCPStep.univRed idx1 u).Valid true F acc1 := by
                refine ⟨by omega, hs.2.1, fun x hx hex => ?_, fun _ v hv => ?_⟩
                · rw [hacc1_last, hl1_sp.1 x] at hx
                  by_cases hxw : x ∈ ws
                  · simp [hxw] at hx
                  · simp only [hxw, ↓reduceIte] at hx; exact hs.2.2.1 x hx hex
                · rw [hacc1_last, hl1_sp.1 v] at hv
                  by_cases hvw : v ∈ ws
                  · simp [hvw] at hv
                  · simp only [hvw, ↓reduceIte] at hv
                    rcases hright_l v (by rwa [hacc0_last]) with hle | hmem
                    · exact hle
                    · exact (hvw hmem).elim
              let acc2 := acc1 ++ [cpUnivRed (cpUnivRedList l ws) u]
              have hacc2_eq : qcpRun acc1 [.univRed idx1 u] = acc2 := by
                simp only [qcpRun, QCPStep.ineq, hacc1_last, acc2]
              have hacc2_last : acc2.getD acc1.length (.zero n) = cpUnivRed (cpUnivRedList l ws) u := by
                simp [acc2, List.getD_eq_getElem?_getD]
              have hzero_ws : ∀ w ∈ ws, (acc2.getD acc1.length (.zero n)).coeffs w = 0 := by
                intro w hw; rw [hacc2_last]; dsimp only [cpUnivRed]
                split_ifs with hwu
                · rfl
                · rw [hl1_sp.1 w]; simp [hw]
              let ss_re := emitAdjustCoeffs l.coeffs acc1.length ws
              have hre_sp := emitAdjustCoeffs_spec true F l.coeffs ws acc2 acc1.length
                (by simp [acc2]) (by simp [acc2]) hws_nd
              let all_s : List (QCPStep n) := hcopy_step ++ ss_red ++ [.univRed idx1 u] ++ ss_re
              have hall_val : qcpStepsValid true F prev' all_s := by
                dsimp only [all_s]
                rw [qcpStepsValid_append, qcpStepsValid_append, qcpStepsValid_append]
                refine ⟨⟨⟨hcopy_val, hred_sp.2.1⟩, ?_⟩, ?_⟩
                · rw [qcpRun_append]; exact ⟨hu_val, trivial⟩
                · rw [qcpRun_append, qcpRun_append]; change qcpStepsValid true F (qcpRun acc1 [.univRed idx1 u]) ss_re
                  rw [hacc2_eq]; exact hre_sp.2.1
              have hall_len : all_s.length ≤ 4 * n + 2 := by
                dsimp only [all_s, hcopy_step, ss_red, ss_re]
                simp only [List.length_append, List.length_singleton, hred_sp.1]
                have := hre_sp.1; omega
              have hall_ne : all_s ≠ [] := by
                intro h; have hl := congrArg List.length h
                dsimp only [all_s, hcopy_step] at hl; simp at hl
              have hall_last : (qcpRun prev' all_s).getD (prev'.length + all_s.length - 1) (.zero n) =
                  cpUnivRed l u := by
                have hrun_eq : qcpRun prev' all_s = qcpRun acc2 ss_re := by
                  dsimp only [all_s]
                  rw [qcpRun_append, qcpRun_append, qcpRun_append]
                  exact congrArg (qcpRun · ss_re) hacc2_eq
                have hidx_eq' : prev'.length + all_s.length - 1 = acc2.length + ss_re.length - 1 := by
                  dsimp only [all_s, hcopy_step, ss_red, ss_re, acc2, acc1]
                  simp only [List.length_append, List.length_singleton, qcpRun_length, hred_sp.1,
                    hacc0_eq]
                  omega
                rw [hrun_eq, hidx_eq']
                have hu_not_ws : u ∉ ws := fun h => by have := hws_gt u h; omega
                refine cpLineq_ext (fun v => ?_) ?_
                · rw [hre_sp.2.2.1 v, hacc2_last]; dsimp only [cpUnivRed]
                  by_cases hvw : v ∈ ws
                  · have hne : v ≠ u := fun h => hu_not_ws (h ▸ hvw)
                    simp [hvw, hne, hl1_sp.1 v]
                  · by_cases hvu : v = u
                    · subst hvu; simp [hu_not_ws]
                    · simp [hvw, hvu, hl1_sp.1 v]
                · rw [hre_sp.2.2.2, hacc2_last]; dsimp only [cpUnivRed]
                  rw [hl1_sp.1 u, hl1_sp.2]; simp only [hu_not_ws, ↓reduceIte]
                  split_ifs <;> omega
              exact ⟨all_s, hall_ne, hall_len, hall_val, hall_last⟩
        obtain ⟨s_emit, hse_ne, hse_len, hse_val, hse_last⟩ := hstep1
        let prev1 := prev ++ [s.ineq prev]
        let prev1' := qcpRun prev' s_emit
        let idxMap1 : Nat → Nat := fun k => if k < prev.length then idxMap k else prev'.length + s_emit.length - 1
        have hmap1 : ∀ i < prev1.length,
            idxMap1 i < prev1'.length ∧ prev1'.getD (idxMap1 i) (.zero n) = prev1.getD i (.zero n) := by
          intro i hi; dsimp only [prev1] at hi ⊢; rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prev.length
          · dsimp only [idxMap1]; simp only [hlt, ↓reduceIte]
            obtain ⟨hi_lt, hi_eq⟩ := hmap i hlt
            refine ⟨by dsimp only [prev1']; rw [qcpRun_length]; omega, ?_⟩
            rw [qcpRun_prefix_getD prev' s_emit hi_lt, hi_eq]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          · have heq : i = prev.length := by omega
            subst heq; dsimp only [idxMap1]; simp only [Nat.lt_irrefl, ↓reduceIte]
            have hpos : 0 < s_emit.length := List.length_pos_of_ne_nil hse_ne
            refine ⟨by dsimp only [prev1']; rw [qcpRun_length]; omega, ?_⟩
            rw [hse_last]; simp [List.getD_eq_getElem?_getD]
        obtain ⟨emit_r, idxMap', her_len, her_val, her_map, her_last⟩ := ih prev1 prev1' idxMap1 hrest hmap1
        refine ⟨s_emit ++ emit_r, idxMap', ?_,
          (qcpStepsValid_append true F prev' s_emit emit_r).mpr ⟨hse_val, her_val⟩,
          by simpa only [qcpRun_append, prev1, prev1', qcpRun] using her_map, fun _ => ?_⟩
        · rw [List.length_append, List.length_cons, Nat.mul_succ]; omega
        · refine ⟨fun h => hse_ne (List.append_eq_nil_iff.mp h).1, ?_⟩
          cases hrest_nil : rest with
          | nil =>
              have her0 : emit_r = [] := by
                simp only [hrest_nil, List.length_nil, Nat.mul_zero, Nat.le_zero] at her_len
                exact List.eq_nil_of_length_eq_zero her_len
              rw [her0]; simp only [List.append_nil, List.length_singleton, qcpRun]
              rw [hse_last]; simp [List.getD_eq_getElem?_getD]
          | cons r0 rs0 =>
              have hne_r : r0 :: rs0 ≠ [] := List.cons_ne_nil _ _
              rw [hrest_nil] at her_last
              have hl := (her_last hne_r).2
              rw [qcpRun_append, List.length_append]
              have h1 : prev'.length + (s_emit.length + emit_r.length) - 1 =
                  prev1'.length + emit_r.length - 1 := by
                dsimp only [prev1']; rw [qcpRun_length]; omega
              have h2 : prev.length + (s :: r0 :: rs0).length - 1 =
                  prev1.length + (r0 :: rs0).length - 1 := by
                dsimp only [prev1]; simp; omega
              rw [h1, h2]; exact hl
  obtain ⟨emit, _, hlen, hval, _, hlast⟩ :=
    hsim π.steps [] [] id π.valid (fun _ h => (Nat.not_lt_zero _ h).elim)
  obtain ⟨hne, hlast_eq⟩ := hlast π.nonempty
  refine ⟨{
    steps := emit
    valid := hval
    nonempty := hne
    last_contra := by
      have h0 := hlast_eq
      simp only [List.length_nil, Nat.zero_add] at h0
      rw [h0]
      exact π.last_contra }, hlen⟩

/-- **BCMS Lemma 5 & Section 7 (Semantic `semCP+∀red` Normal Form, `semQCP_to_normal_form`):**
Every unrestricted `semCP+∀red` refutation `π` of `F : QCPInstance n` converts constructively
into a normal-form `NormalSemQCPProof F` of size `≤ (n + 3) * π.size`. -/
theorem semQCP_to_normal_form {n : Nat} {F : QCPInstance n} (π : SemQCPProof F) :
    ∃ π' : NormalSemQCPProof F, π'.size ≤ (n + 3) * π.size := by
  have hsim : ∀ (ss : List (SemQCPStep n)) (prev prev' : List (CPLineq n)) (idxMap : Nat → Nat),
      semQCPStepsValid false F prev ss →
      (∀ i < prev.length, idxMap i < prev'.length ∧ prev'.getD (idxMap i) (.zero n) = prev.getD i (.zero n)) →
      ∃ (emit : List (SemQCPStep n)) (idxMap' : Nat → Nat),
        emit.length ≤ (n + 3) * ss.length ∧
        semQCPStepsValid true F prev' emit ∧
        (∀ i < (semQCPRun prev ss).length,
          idxMap' i < (semQCPRun prev' emit).length ∧
          (semQCPRun prev' emit).getD (idxMap' i) (.zero n) = (semQCPRun prev ss).getD i (.zero n)) ∧
        (ss ≠ [] → emit ≠ [] ∧
          (semQCPRun prev' emit).getD (prev'.length + emit.length - 1) (.zero n) =
            (semQCPRun prev ss).getD (prev.length + ss.length - 1) (.zero n)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev prev' idxMap _ hmap
        exact ⟨[], idxMap, by simp, trivial, hmap, fun h => (h rfl).elim⟩
    | cons s rest ih =>
        intro prev prev' idxMap ⟨hs, hrest⟩ hmap
        have hstep1 : ∃ s_emit : List (SemQCPStep n),
            s_emit ≠ [] ∧
            s_emit.length ≤ n + 3 ∧
            semQCPStepsValid true F prev' s_emit ∧
            (semQCPRun prev' s_emit).getD (prev'.length + s_emit.length - 1) (.zero n) = s.ineq prev := by
          cases s with
          | axiomNonneg v =>
              exact ⟨[.axiomNonneg v], List.cons_ne_nil _ _, by simp, ⟨trivial, trivial⟩, by
                simp [semQCPRun, SemQCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | axiomUpper v =>
              exact ⟨[.axiomUpper v], List.cons_ne_nil _ _, by simp, ⟨trivial, trivial⟩, by
                simp [semQCPRun, SemQCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | axiomIneq l =>
              exact ⟨[.axiomIneq l], List.cons_ne_nil _ _, by simp, ⟨hs, trivial⟩, by
                simp [semQCPRun, SemQCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | semInfer i j concl =>
              obtain ⟨hi_lt, hi_eq⟩ := hmap i hs.1
              obtain ⟨hj_lt, hj_eq⟩ := hmap j hs.2.1
              exact ⟨[.semInfer (idxMap i) (idxMap j) concl], List.cons_ne_nil _ _, by simp,
                ⟨⟨hi_lt, hj_lt, fun a h1 h2 => by rw [hi_eq] at h1; rw [hj_eq] at h2; exact hs.2.2 a h1 h2⟩, trivial⟩,
                by simp [semQCPRun, SemQCPStep.ineq, List.getD_eq_getElem?_getD]⟩
          | univRed i u =>
              obtain ⟨hi_lt, hi_eq⟩ := hmap i hs.1
              let l := prev.getD i (.zero n)
              let ws := (varsRightOfDesc n u).filter (fun w => decide (l.coeffs w ≠ 0))
              have hbase := varsRightOfDesc_spec n u
              have hws_nd : ws.Nodup := hbase.1.filter _
              have hws_len : ws.length ≤ n := le_trans (List.length_filter_le _ _) hbase.2.1
              have hws_gt : ∀ w ∈ ws, u.val < w.val := fun w hw =>
                (hbase.2.2.1 w).mp (List.mem_filter.mp hw).1
              have hws_nz : ∀ w ∈ ws, l.coeffs w ≠ 0 := fun w hw =>
                of_decide_eq_true (List.mem_filter.mp hw).2
              have hws_univ : ∀ w ∈ ws, F.quant w = .univ := fun w hw => by
                cases hq : F.quant w with
                | univ => rfl
                | exist => have hlt := hs.2.2.1 w (hws_nz w hw) hq; have hgt := hws_gt w hw; omega
              have hws_desc : ∀ a b : Nat, (ha : a < ws.length) → (hb : b < ws.length) → a < b →
                  (ws[b]'hb).val < (ws[a]'ha).val := by
                have hpw0 : (varsRightOfDesc n u).Pairwise (fun x y : Fin n => y.val < x.val) :=
                  List.pairwise_iff_getElem.mpr hbase.2.2.2
                have hpw : ws.Pairwise (fun x y : Fin n => y.val < x.val) := hpw0.filter _
                exact fun a b ha hb hab => (List.pairwise_iff_getElem.mp hpw) a b ha hb hab
              let hcopy : List (SemQCPStep n) := [.semInfer (idxMap i) (idxMap i) l]
              let acc0 := semQCPRun prev' hcopy
              have hacc0_eq : acc0 = prev' ++ [l] := rfl
              have hcopy_val : semQCPStepsValid true F prev' hcopy :=
                ⟨⟨hi_lt, hi_lt, fun a h1 _ => by rwa [hi_eq] at h1⟩, trivial⟩
              have hacc0_last : acc0.getD prev'.length (.zero n) = l := by
                rw [hacc0_eq]; simp [List.getD_eq_getElem?_getD]
              have hright_l : ∀ v : Fin n, (acc0.getD prev'.length (.zero n)).coeffs v ≠ 0 →
                  v.val ≤ u.val ∨ v ∈ ws := by
                intro v hv; rw [hacc0_last] at hv
                by_cases hle : v.val ≤ u.val
                · exact Or.inl hle
                · exact Or.inr (List.mem_filter.mpr ⟨(hbase.2.2.1 v).mpr (by omega), decide_eq_true hv⟩)
              let ss_red_q := emitQCPUnivRed prev'.length ws
              have hred_q := emitQCPUnivRed_spec F u ws acc0 prev'.length
                (by rw [hacc0_eq]; simp) (Or.inl (by rw [hacc0_eq]; simp))
                hright_l hws_gt hws_univ hws_desc hws_nd
              let ss_red := qcpStepsToSem acc0 ss_red_q
              have hred_sem := qcpStepsToSem_spec true F ss_red_q acc0 hred_q.2.1
              have hred_len : ss_red.length = ws.length := hred_sem.1.trans hred_q.1
              let acc1 := semQCPRun acc0 ss_red
              let idx1 := if ws = [] then prev'.length else acc0.length + ws.length - 1
              have hidx1_eq : idx1 = acc1.length - 1 := by
                have hlen1 : acc1.length = prev'.length + 1 + ws.length := by
                  dsimp only [acc1]; rw [semQCPRun_length, hred_len, hacc0_eq]; simp
                have hlen0 : acc0.length = prev'.length + 1 := by rw [hacc0_eq]; simp
                dsimp only [idx1]; rw [hlen1, hlen0]
                split_ifs with hw0
                · rw [hw0]; simp
                · omega
              have hacc1_last : acc1.getD idx1 (.zero n) = cpUnivRedList l ws := by
                dsimp only [acc1, idx1]; rw [hred_sem.2.2]; dsimp only [ss_red_q]
                rw [← hacc0_last]; exact hred_q.2.2
              have hl1_sp := cpUnivRedList_spec l ws hws_nd
              have hacc1_pos : 0 < acc1.length := by
                dsimp only [acc1]; rw [semQCPRun_length, hacc0_eq]; simp
              have hu_val : (SemQCPStep.univRed idx1 u).Valid true F acc1 := by
                refine ⟨by omega, hs.2.1, fun x hx hex => ?_, fun _ v hv => ?_⟩
                · rw [hacc1_last, hl1_sp.1 x] at hx
                  by_cases hxw : x ∈ ws
                  · simp [hxw] at hx
                  · simp only [hxw, ↓reduceIte] at hx; exact hs.2.2.1 x hx hex
                · rw [hacc1_last, hl1_sp.1 v] at hv
                  by_cases hvw : v ∈ ws
                  · simp [hvw] at hv
                  · simp only [hvw, ↓reduceIte] at hv
                    rcases hright_l v (by rwa [hacc0_last]) with hle | hmem
                    · exact hle
                    · exact (hvw hmem).elim
              let acc2 := acc1 ++ [cpUnivRed (cpUnivRedList l ws) u]
              have hacc2_eq : semQCPRun acc1 [.univRed idx1 u] = acc2 := by
                simp only [semQCPRun, SemQCPStep.ineq, hacc1_last, acc2]
              have hacc2_last : acc2.getD acc1.length (.zero n) = cpUnivRed (cpUnivRedList l ws) u := by
                simp [acc2, List.getD_eq_getElem?_getD]
              have hu_not_ws : u ∉ ws := fun h => by have := hws_gt u h; omega
              have hsem_reintro : (SemQCPStep.semInfer acc1.length acc1.length (cpUnivRed l u)).Valid true F acc2 := by
                refine ⟨by simp [acc2], by simp [acc2], fun a h1 _ => ?_⟩
                rw [hacc2_last, CPLineq.eval_eq_true_iff] at h1
                rw [CPLineq.eval_eq_true_iff]
                have hdiff : (cpUnivRed l u).lhs a - (cpUnivRed (cpUnivRedList l ws) u).lhs a =
                    intSum (List.finRange n) (fun v => if v ∈ ws then (if a v then l.coeffs v else 0) else 0) := by
                  dsimp only [CPLineq.lhs]; rw [← intSum_sub]
                  refine intSum_congr fun v _ => ?_
                  dsimp only [cpUnivRed]
                  by_cases hvw : v ∈ ws
                  · have hne : v ≠ u := fun h => hu_not_ws (h ▸ hvw)
                    rw [hl1_sp.1 v]; simp [hvw, hne]
                  · by_cases hvu : v = u
                    · subst hvu; simp [hu_not_ws]
                    · rw [hl1_sp.1 v]; simp [hvw, hvu]
                have hrhs_diff : (cpUnivRed (cpUnivRedList l ws) u).rhs - (cpUnivRed l u).rhs =
                    -intSum ws (fun w => if l.coeffs w < 0 then l.coeffs w else 0) := by
                  dsimp only [cpUnivRed]; rw [hl1_sp.1 u, hl1_sp.2]
                  simp only [hu_not_ws, ↓reduceIte]; split_ifs <;> omega
                have hws_sum : intSum (List.finRange n)
                      (fun v => if v ∈ ws then (if a v then l.coeffs v else 0) else 0) =
                    intSum ws (fun w => if a w then l.coeffs w else 0) := by
                  have hsub : ∀ (xs : List (Fin n)), xs.Nodup →
                      intSum (List.finRange n) (fun v => if v ∈ xs then (if a v then l.coeffs v else 0) else 0) =
                        intSum xs (fun w => if a w then l.coeffs w else 0) := by
                    intro xs; induction xs with
                    | nil => intro _; simp [intSum_const]
                    | cons x rest ihx =>
                        intro hnd_x; rcases List.nodup_cons.mp hnd_x with ⟨hxnot, hnd_r⟩
                        rw [intSum_cons, ← ihx hnd_r]
                        have hsplit : intSum (List.finRange n)
                            (fun v => if v ∈ x :: rest then (if a v then l.coeffs v else 0) else 0) =
                            intSum (List.finRange n) (fun v =>
                              (if v = x then (if a v then l.coeffs v else 0) else 0) +
                              (if v ∈ rest then (if a v then l.coeffs v else 0) else 0)) := by
                          refine intSum_congr fun v _ => ?_
                          by_cases hvx : v = x
                          · subst hvx; simp [hxnot]
                          · simp [hvx]
                        rw [hsplit, intSum_add]
                        congr 1
                        rw [intSum_finRange_single _ x]
                        · simp
                        · intro j hne; simp [hne]
                  exact hsub ws hws_nd
                have hge_ws : intSum ws (fun w => if l.coeffs w < 0 then l.coeffs w else 0) ≤
                    intSum ws (fun w => if a w then l.coeffs w else 0) :=
                  intSum_le_intSum fun w _ => by
                    cases a w <;> split_ifs <;> omega
                omega
              let all_s : List (SemQCPStep n) :=
                hcopy ++ ss_red ++ [.univRed idx1 u, .semInfer acc1.length acc1.length (cpUnivRed l u)]
              have hall_val : semQCPStepsValid true F prev' all_s := by
                dsimp only [all_s]
                rw [semQCPStepsValid_append, semQCPStepsValid_append]
                refine ⟨⟨hcopy_val, hred_sem.2.1⟩, ?_⟩
                rw [semQCPRun_append]
                refine ⟨hu_val, ?_, trivial⟩
                change (SemQCPStep.semInfer acc1.length acc1.length (cpUnivRed l u)).Valid true F
                  (acc1 ++ [cpUnivRed (acc1.getD idx1 (.zero n)) u])
                rw [hacc1_last]; exact hsem_reintro
              have hall_len : all_s.length ≤ n + 3 := by
                dsimp only [all_s, hcopy]; simp [hred_len]; omega
              have hall_ne : all_s ≠ [] := by
                intro h; have hl := congrArg List.length h; dsimp only [all_s, hcopy] at hl; simp at hl
              have hall_last : (semQCPRun prev' all_s).getD (prev'.length + all_s.length - 1) (.zero n) =
                  cpUnivRed l u := by
                dsimp only [all_s]
                rw [semQCPRun_append, semQCPRun_append]
                have hstep2 : semQCPRun acc1
                    [SemQCPStep.univRed idx1 u, SemQCPStep.semInfer acc1.length acc1.length (cpUnivRed l u)] =
                    acc2 ++ [cpUnivRed l u] := by
                  simp only [semQCPRun, SemQCPStep.ineq, hacc1_last, acc2]
                change (semQCPRun acc1 _).getD _ (.zero n) = _
                rw [hstep2]
                have hidx' : prev'.length +
                    (hcopy ++ ss_red ++
                      [SemQCPStep.univRed idx1 u,
                        SemQCPStep.semInfer acc1.length acc1.length (cpUnivRed l u)]).length - 1 =
                    acc2.length := by
                  dsimp only [acc2, acc1, hcopy]
                  simp only [List.length_append, List.length_cons, List.length_nil,
                    semQCPRun_length, hred_len, hacc0_eq]
                  omega
                rw [hidx']; simp [List.getD_eq_getElem?_getD]
              exact ⟨all_s, hall_ne, hall_len, hall_val, hall_last⟩
        obtain ⟨s_emit, hse_ne, hse_len, hse_val, hse_last⟩ := hstep1
        let prev1 := prev ++ [s.ineq prev]
        let prev1' := semQCPRun prev' s_emit
        let idxMap1 : Nat → Nat := fun k => if k < prev.length then idxMap k else prev'.length + s_emit.length - 1
        have hmap1 : ∀ i < prev1.length,
            idxMap1 i < prev1'.length ∧ prev1'.getD (idxMap1 i) (.zero n) = prev1.getD i (.zero n) := by
          intro i hi; dsimp only [prev1] at hi ⊢; rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prev.length
          · dsimp only [idxMap1]; simp only [hlt, ↓reduceIte]
            obtain ⟨hi_lt, hi_eq⟩ := hmap i hlt
            refine ⟨by dsimp only [prev1']; rw [semQCPRun_length]; omega, ?_⟩
            rw [semQCPRun_prefix_getD prev' s_emit hi_lt, hi_eq]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          · have heq : i = prev.length := by omega
            subst heq; dsimp only [idxMap1]; simp only [Nat.lt_irrefl, ↓reduceIte]
            have hpos : 0 < s_emit.length := List.length_pos_of_ne_nil hse_ne
            refine ⟨by dsimp only [prev1']; rw [semQCPRun_length]; omega, ?_⟩
            rw [hse_last]; simp [List.getD_eq_getElem?_getD]
        obtain ⟨emit_r, idxMap', her_len, her_val, her_map, her_last⟩ := ih prev1 prev1' idxMap1 hrest hmap1
        refine ⟨s_emit ++ emit_r, idxMap', ?_,
          (semQCPStepsValid_append true F prev' s_emit emit_r).mpr ⟨hse_val, her_val⟩,
          by simpa only [semQCPRun_append, prev1, prev1', semQCPRun] using her_map, fun _ => ?_⟩
        · rw [List.length_append, List.length_cons, Nat.mul_succ]; omega
        · refine ⟨fun h => hse_ne (List.append_eq_nil_iff.mp h).1, ?_⟩
          cases hrest_nil : rest with
          | nil =>
              have her0 : emit_r = [] := by
                simp only [hrest_nil, List.length_nil, Nat.mul_zero, Nat.le_zero] at her_len
                exact List.eq_nil_of_length_eq_zero her_len
              rw [her0]; simp only [List.append_nil, List.length_singleton, semQCPRun]
              rw [hse_last]; simp [List.getD_eq_getElem?_getD]
          | cons r0 rs0 =>
              have hne_r : r0 :: rs0 ≠ [] := List.cons_ne_nil _ _
              rw [hrest_nil] at her_last
              have hl := (her_last hne_r).2
              rw [semQCPRun_append, List.length_append]
              have h1 : prev'.length + (s_emit.length + emit_r.length) - 1 =
                  prev1'.length + emit_r.length - 1 := by
                dsimp only [prev1']; rw [semQCPRun_length]; omega
              have h2 : prev.length + (s :: r0 :: rs0).length - 1 =
                  prev1.length + (r0 :: rs0).length - 1 := by
                dsimp only [prev1]; simp; omega
              rw [h1, h2]; exact hl
  obtain ⟨emit, _, hlen, hval, _, hlast⟩ :=
    hsim π.steps [] [] id π.valid (fun _ h => (Nat.not_lt_zero _ h).elim)
  obtain ⟨hne, hlast_eq⟩ := hlast π.nonempty
  refine ⟨{
    steps := emit
    valid := hval
    nonempty := hne
    last_contra := by
      have h0 := hlast_eq
      simp only [List.length_nil, Nat.zero_add] at h0
      rw [h0]
      exact π.last_contra }, hlen⟩

/-! ## Section 2: Constructive `TC⁰` Strategy Extraction, Soundness, & Completeness (Theorems 6 & 8) -/

/-- Exact ceiling division identity `ceilDiv (1 - d * k) d = 1 - k` for `d ≥ 1`. -/
theorem ceilDiv_one_sub_mul {d : Nat} (hd : 0 < d) (k : Int) :
    ceilDiv (1 - (d : Int) * k) d = 1 - k := by
  dsimp only [ceilDiv]
  have hd_pos : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hne : (d : Int) ≠ 0 := by omega
  have hrew : -(1 - (d : Int) * k) = ((d : Int) - 1) + (d : Int) * (k - 1) := by ring
  rw [hrew, Int.add_mul_ediv_left _ _ hne, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

/-- Ceiling division lower bound: if `1 - d * k ≤ b` and `d ≥ 1`, then `1 - k ≤ ceilDiv b d`. -/
theorem one_sub_le_ceilDiv {d : Nat} (hd : 0 < d) {b k : Int} (h : 1 - (d : Int) * k ≤ b) :
    1 - k ≤ ceilDiv b d := by
  dsimp only [ceilDiv]
  have hd_pos : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
  have hmod_nn : 0 ≤ (-b) % (d : Int) := Int.emod_nonneg (-b) (by omega)
  by_contra hlt
  have hge : k ≤ (-b) / (d : Int) := by omega
  have hmul : (d : Int) * k ≤ (d : Int) * ((-b) / (d : Int)) :=
    Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hd_pos)
  omega

/-- Inequality evaluation depends only on variables with nonzero coefficients. -/
theorem cpLineq_eval_congr {n : Nat} (l : CPLineq n) {a₁ a₂ : Assignment n}
    (h : ∀ v : Fin n, l.coeffs v ≠ 0 → a₁ v = a₂ v) : l.eval a₁ = l.eval a₂ := by
  dsimp only [CPLineq.eval, CPLineq.lhs]
  congr 1; congr 1
  refine intSum_congr fun v _ => ?_
  by_cases h0 : l.coeffs v = 0
  · simp [h0]
  · rw [h v h0]

/-- Threshold decision list over `n` Boolean variables (BCMS Theorem 8): each rule `(I, b)` tests
whether `I` is falsified (`I.eval a = false`) and, if so, outputs `b`; default output is `false`. -/
abbrev QCPThresholdDL (n : Nat) := List (CPLineq n × Bool)

/-- Evaluate a `QCPThresholdDL n` on Boolean assignment `a`. -/
def QCPThresholdDL.eval {n : Nat} : QCPThresholdDL n → Assignment n → Bool
  | [], _ => false
  | (I, b) :: rest, a => if I.eval a = false then b else QCPThresholdDL.eval rest a

/-- Maximum absolute coefficient occurring across all inequalities in a `QCPThresholdDL n`. -/
def QCPThresholdDL.maxAbsCoeff {n : Nat} (dl : QCPThresholdDL n) : Nat :=
  dl.foldl (fun acc r =>
    max acc ((List.finRange n).foldl (fun m v => max m (r.1.coeffs v).natAbs) 0)) 0

/-- Extract the per-variable `QCPThresholdDL n` for universal variable `u` from a normal-form
`semCP+∀red` step sequence `ss` starting from accumulated lines `prev` (BCMS Theorem 8). -/
def extractSemQCPDL {n : Nat} (u : Fin n) (prev : List (CPLineq n)) :
    List (SemQCPStep n) → QCPThresholdDL n
  | [] => []
  | s :: ss =>
      let prev' := prev ++ [s.ineq prev]
      match s with
      | .univRed i u' =>
          if u' = u then
            let l₀ := prev.getD i (.zero n)
            (cpUnivRed l₀ u', decide (l₀.coeffs u' < 0)) :: extractSemQCPDL u prev' ss
          else
            extractSemQCPDL u prev' ss
      | _ => extractSemQCPDL u prev' ss

/-- Length of `extractSemQCPDL u prev ss` is at most `ss.length`. -/
theorem extractSemQCPDL_length_le {n : Nat} (u : Fin n) (prev : List (CPLineq n))
    (ss : List (SemQCPStep n)) : (extractSemQCPDL u prev ss).length ≤ ss.length := by
  induction ss generalizing prev with
  | nil => simp [extractSemQCPDL]
  | cons s ss ih =>
      have hih := ih (prev ++ [s.ineq prev])
      dsimp only [extractSemQCPDL]
      cases s with
      | univRed i u' =>
          dsimp only at hih ⊢
          split_ifs <;> (simp only [List.length_cons]; omega)
      | axiomNonneg _ | axiomUpper _ | axiomIneq _ | semInfer _ _ _ =>
          simp only [List.length_cons]; omega

/-- In a normal-form `semCP+∀red` derivation, every rule inequality in `extractSemQCPDL u prev ss`
has zero coefficients on all variables `v ≥ u`. -/
theorem extractSemQCPDL_causal {n : Nat} {F : QCPInstance n} (u : Fin n)
    (prev : List (CPLineq n)) (ss : List (SemQCPStep n))
    (hval : semQCPStepsValid true F prev ss) :
    ∀ r ∈ extractSemQCPDL u prev ss, ∀ v : Fin n, r.1.coeffs v ≠ 0 → v.val < u.val := by
  induction ss generalizing prev with
  | nil => intro r hr; cases hr
  | cons s ss ih =>
      rcases hval with ⟨hs, hss⟩
      dsimp only [extractSemQCPDL]
      cases s with
      | univRed i u' =>
          dsimp only at hs ⊢
          split_ifs with heq
          · subst heq
            intro r hr v hv
            rcases List.mem_cons.mp hr with rfl | htail
            · dsimp only [cpUnivRed] at hv
              by_cases hvu : v = u'
              · simp [hvu] at hv
              · simp only [hvu, ↓reduceIte] at hv
                have hle := hs.2.2.2 rfl v hv
                have hne : v.val ≠ u'.val := fun h => hvu (Fin.ext h)
                omega
            · exact ih _ hss r htail v hv
          · exact ih _ hss
      | _ => exact ih _ hss

private theorem thresholdDL_eval_congr {n : Nat} {dl : QCPThresholdDL n} {k : Nat}
    (hcausal : ∀ r ∈ dl, ∀ v : Fin n, r.1.coeffs v ≠ 0 → v.val < k)
    {a₁ a₂ : Assignment n} (hagree : ∀ v : Fin n, v.val < k → a₁ v = a₂ v) :
    QCPThresholdDL.eval dl a₁ = QCPThresholdDL.eval dl a₂ := by
  induction dl with
  | nil => rfl
  | cons r rest ih =>
      dsimp only [QCPThresholdDL.eval]
      have hev : r.1.eval a₁ = r.1.eval a₂ :=
        cpLineq_eval_congr r.1 fun v hv => hagree v (hcausal r List.mem_cons_self v hv)
      rw [hev, ih (fun r' hr' => hcausal r' (List.mem_cons_of_mem r hr'))]

/-- Extract the round-by-round threshold-decision-list strategy from a valid normal-form
`semCP+∀red` step sequence (BCMS Theorem 8). -/
def extractSemQCPRoundStrategy {n : Nat} {F : QCPInstance n}
    (prev : List (CPLineq n)) (ss : List (SemQCPStep n))
    (hval : semQCPStepsValid true F prev ss) : QCPRoundStrategy F where
  resp u a := QCPThresholdDL.eval (extractSemQCPDL u prev ss) a
  causal u _ _ _ hagree :=
    thresholdDL_eval_congr (extractSemQCPDL_causal u prev ss hval) hagree

private theorem roundStrategy_playAux_eq_of_resp_eq {n : Nat} {F : QCPInstance n}
    (S₁ S₂ : QCPRoundStrategy F) (e : Assignment n)
    (hresp : ∀ u : Fin n, F.quant u = .univ →
      S₁.resp u (S₁.playAssign e) = S₂.resp u (S₁.playAssign e)) :
    ∀ (rem k : Nat), k + rem = n → ∀ (cur : Assignment n),
      (∀ i : Fin n, i.val < k → cur i = S₁.playAssign e i) →
      S₁.playAux e k cur = S₂.playAux e k cur := by
  intro rem
  induction rem with
  | zero =>
      intro k hk cur _
      unfold QCPRoundStrategy.playAux
      simp only [show ¬ k < n by omega, ↓reduceDIte]
  | succ r ih =>
      intro k hk cur hcur
      have hklt : k < n := by omega
      unfold QCPRoundStrategy.playAux
      simp only [hklt, ↓reduceDIte]
      have hcur_eq : ∀ b : Bool,
          (b = S₁.playAssign e ⟨k, hklt⟩) →
          S₁.playAux e (k + 1) (updateAssign cur ⟨k, hklt⟩ b) =
            S₂.playAux e (k + 1) (updateAssign cur ⟨k, hklt⟩ b) := fun b hb =>
        ih (k + 1) (by omega) _ fun i hi => by
          by_cases hik : i.val = k
          · have hieq : i = ⟨k, hklt⟩ := Fin.ext hik
            subst hieq; simp [updateAssign, hb]
          · have hne : i ≠ ⟨k, hklt⟩ := fun h => hik (congrArg Fin.val h)
            simp [updateAssign, hne, hcur i (by omega)]
      cases hq : F.quant ⟨k, hklt⟩ with
      | exist =>
          have hbe : e ⟨k, hklt⟩ = S₁.playAssign e ⟨k, hklt⟩ := by
            have := S₁.playAux_spec e n 0 (Nat.zero_add n) (fun _ => false) ⟨k, hklt⟩ (Nat.zero_le _)
            simpa [QCPRoundStrategy.playAssign, hq] using this.symm
          exact hcur_eq (e ⟨k, hklt⟩) hbe
      | univ =>
          have hca1 : S₁.resp ⟨k, hklt⟩ cur = S₁.resp ⟨k, hklt⟩ (S₁.playAssign e) :=
            S₁.causal ⟨k, hklt⟩ cur (S₁.playAssign e) hq hcur
          have hca2 : S₂.resp ⟨k, hklt⟩ cur = S₂.resp ⟨k, hklt⟩ (S₁.playAssign e) :=
            S₂.causal ⟨k, hklt⟩ cur (S₁.playAssign e) hq hcur
          have heq_r : S₁.resp ⟨k, hklt⟩ cur = S₂.resp ⟨k, hklt⟩ cur := by
            rw [hca1, hca2]; exact hresp ⟨k, hklt⟩ hq
          rw [← heq_r]
          have hbu : S₁.resp ⟨k, hklt⟩ cur = S₁.playAssign e ⟨k, hklt⟩ := by
            have hspec := S₁.playAux_spec e n 0 (Nat.zero_add n) (fun _ => false) ⟨k, hklt⟩ (Nat.zero_le _)
            simp only [hq] at hspec
            rw [hca1]; exact hspec.symm
          exact hcur_eq (S₁.resp ⟨k, hklt⟩ cur) hbu

private theorem extractSemQCP_sat_invariant {n : Nat} {F : QCPInstance n} :
    ∀ (ss : List (SemQCPStep n)) (prev : List (CPLineq n))
      (hval : semQCPStepsValid true F prev ss) (e : Assignment n),
      evalCPLineqList F.ineqs ((extractSemQCPRoundStrategy prev ss hval).playAssign e) = true →
      (∀ i < prev.length,
        (prev.getD i (.zero n)).eval ((extractSemQCPRoundStrategy prev ss hval).playAssign e) = true) →
      ∀ i < (semQCPRun prev ss).length,
        ((semQCPRun prev ss).getD i (.zero n)).eval
          ((extractSemQCPRoundStrategy prev ss hval).playAssign e) = true := by
  intro ss
  induction ss with
  | nil => intro prev _ _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev hval e hF hprev i hi
      let S₁ := extractSemQCPRoundStrategy prev (s :: ss) hval
      let prev' := prev ++ [s.ineq prev]
      let S₂ := extractSemQCPRoundStrategy prev' ss hval.2
      let a := S₁.playAssign e
      have hplay_eq_and_step : a = S₂.playAssign e ∧ (s.ineq prev).eval a = true := by
        cases s with
        | axiomNonneg v =>
            have hS : S₁.playAssign e = S₂.playAssign e :=
              roundStrategy_playAux_eq_of_resp_eq S₁ S₂ e (fun _ _ => rfl) n 0 (Nat.zero_add n)
                (fun _ => false) (fun _ h => (Nat.not_lt_zero _ h).elim)
            exact ⟨hS, axiomNonneg_eval_true v a⟩
        | axiomUpper v =>
            have hS : S₁.playAssign e = S₂.playAssign e :=
              roundStrategy_playAux_eq_of_resp_eq S₁ S₂ e (fun _ _ => rfl) n 0 (Nat.zero_add n)
                (fun _ => false) (fun _ h => (Nat.not_lt_zero _ h).elim)
            exact ⟨hS, axiomUpper_eval_true v a⟩
        | axiomIneq l =>
            have hS : S₁.playAssign e = S₂.playAssign e :=
              roundStrategy_playAux_eq_of_resp_eq S₁ S₂ e (fun _ _ => rfl) n 0 (Nat.zero_add n)
                (fun _ => false) (fun _ h => (Nat.not_lt_zero _ h).elim)
            have hlF : l.eval a = true := (List.all_eq_true.mp hF) l hval.1
            exact ⟨hS, hlF⟩
        | semInfer i₁ i₂ concl =>
            have hS : S₁.playAssign e = S₂.playAssign e :=
              roundStrategy_playAux_eq_of_resp_eq S₁ S₂ e (fun _ _ => rfl) n 0 (Nat.zero_add n)
                (fun _ => false) (fun _ h => (Nat.not_lt_zero _ h).elim)
            exact ⟨hS, hval.1.2.2 a (hprev i₁ hval.1.1) (hprev i₂ hval.1.2.1)⟩
        | univRed idx u =>
            let l₀ := prev.getD idx (.zero n)
            let l₁ := cpUnivRed l₀ u
            cases hev1 : l₁.eval a with
            | false =>
                exfalso
                have hau : a u = decide (l₀.coeffs u < 0) := by
                  have hspec := S₁.playAux_spec e n 0 (Nat.zero_add n) (fun _ => false) u (Nat.zero_le _)
                  have hqu : F.quant u = .univ := hval.1.2.1
                  simp only [hqu] at hspec
                  change S₁.playAux e 0 (fun _ => false) u = _
                  rw [hspec]
                  dsimp only [S₁, extractSemQCPRoundStrategy, extractSemQCPDL]
                  simp only [↓reduceIte, QCPThresholdDL.eval]
                  change (if l₁.eval a = false then decide (l₀.coeffs u < 0) else _) = _
                  rw [hev1]; rfl
                have hupd : updateAssign a u (decide (l₀.coeffs u < 0)) = a := by
                  funext w; dsimp only [updateAssign]
                  by_cases hwu : w = u
                  · subst hwu; simp [hau]
                  · simp [hwu]
                have hl0_f : l₀.eval a = false := by
                  rw [← hupd, ← cpUnivRed_eval_eq l₀ u a]; exact hev1
                have hl0_t : l₀.eval a = true := hprev idx hval.1.1
                rw [hl0_t] at hl0_f; cases hl0_f
            | true =>
                have hS : S₁.playAssign e = S₂.playAssign e := by
                  apply roundStrategy_playAux_eq_of_resp_eq S₁ S₂ e _ n 0 (Nat.zero_add n)
                    (fun _ => false) (fun _ h => (Nat.not_lt_zero _ h).elim)
                  intro w _
                  dsimp only [S₁, S₂, extractSemQCPRoundStrategy, extractSemQCPDL]
                  by_cases hwu : u = w
                  · subst hwu; simp only [↓reduceIte, QCPThresholdDL.eval]
                    change (if l₁.eval a = false then _ else _) = _
                    simp only [hev1, Bool.true_eq_false, ↓reduceIte]; rfl
                  · simp only [hwu, ↓reduceIte]; rfl
                exact ⟨hS, hev1⟩
      have hprev' : ∀ k < prev'.length, (prev'.getD k (.zero n)).eval (S₂.playAssign e) = true := by
        intro k hk; dsimp only [prev'] at hk ⊢; rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
            ← hplay_eq_and_step.1]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ← hplay_eq_and_step.1]
          exact hplay_eq_and_step.2
      change ((semQCPRun prev' ss).getD i (.zero n)).eval a = true
      rw [hplay_eq_and_step.1]
      exact ih prev' hval.2 e (hplay_eq_and_step.1 ▸ hF) hprev' i hi

/-- **BCMS Theorem 8 & Section 7 (Winning Threshold-DL Strategy Extraction):**
The round-by-round strategy extracted from any normal-form `semCP+∀red` refutation `π` falsifies
`F` on every existential assignment `e`. -/
theorem normalSemQCP_extracts_winning_strategy {n : Nat} {F : QCPInstance n}
    (π : NormalSemQCPProof F) :
    (extractSemQCPRoundStrategy [] π.steps π.valid).falsifies := by
  intro e
  let S := extractSemQCPRoundStrategy [] π.steps π.valid
  cases hF : evalCPLineqList F.ineqs (S.playAssign e) with
  | false => rfl
  | true =>
      exfalso
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (semQCPRun [] π.steps).length := by
        rw [semQCPRun_length, List.length_nil, Nat.zero_add]; omega
      have hsat := extractSemQCP_sat_invariant π.steps [] π.valid e hF
        (fun _ h => (Nat.not_lt_zero _ h).elim) (π.steps.length - 1) hlt
      have hcon := CPLineq.isContradiction_unsat π.last_contra (S.playAssign e)
      rw [hsat] at hcon; cases hcon

/-- **BCMS Section 7 (Unconditional Soundness of `semCP+∀red`):**
Every `QCPInstance n` admitting a `SemQCPProof` evaluates to `false`. -/
theorem semQCP_sound {n : Nat} {F : QCPInstance n} (π : SemQCPProof F) : F.eval = false := by
  obtain ⟨π', _⟩ := semQCP_to_normal_form π
  let S := extractSemQCPRoundStrategy [] π'.steps π'.valid
  exact F.eval_eq_false_of_isFalse ⟨S.toUnivStrategy, fun e => by
    rw [S.toUnivStrategy_playAssign]; exact normalSemQCP_extracts_winning_strategy π' e⟩

/-- **BCMS Theorem 6 (Unconditional Soundness of `CP+∀red`):**
Every `QCPInstance n` admitting a `QCPProof` evaluates to `false`. -/
theorem qcp_sound {n : Nat} {F : QCPInstance n} (π : QCPProof F) : F.eval = false :=
  semQCP_sound (qcp_to_semQCP π)

/-! ### Compiling `QCPThresholdDL` to Constant-Depth (`≤ 3`) `TC⁰` Circuits (BCMS Theorem 8) -/

/-- Compile a `QCPThresholdDL n` of length `m` into an explicit depth-`≤ 3` `TC0Circuit` of
`n + 2 * m + 1` gates:
- Wires `0 .. n - 1`: input wires (`depth 0`).
- Wires `n .. n + m - 1`: rule-firing `LTF` detectors `t_k ↔ (I_k.eval x = false)` (`depth 1`).
- Wires `n + m .. n + 2 * m - 1`: first-fire conjunctions `c_k ↔ b_k ∧ t_k ∧ ∧_{j < k} ¬t_j`
  expressed with unit `±1` weights (`depth ≤ 2`).
- Output wire `n + 2 * m`: unit-weight disjunction `∨_{k < m} c_k` (`depth ≤ 3`). -/
def thresholdDLToTC0Circuit {n : Nat} (dl : QCPThresholdDL n) : TC0Circuit :=
  let m := dl.length
  let inGates : List TC0GateOp := (List.range n).map TC0GateOp.input
  let testGates : List TC0GateOp :=
    dl.map fun r =>
      TC0GateOp.ltf (List.range n) ((List.finRange n).map fun i => -r.1.coeffs i) (1 - r.1.rhs)
  let fireGates : List TC0GateOp :=
    (List.range m).map fun k =>
      if (dl.getD k (.zero n, false)).2 then
        TC0GateOp.ltf ((n + k) :: (List.range k).map (fun j => n + j))
          ((1 : Int) :: List.replicate k (-1)) 1
      else
        TC0GateOp.const false
  let outGate : TC0GateOp :=
    TC0GateOp.ltf ((List.range m).map (fun k => n + m + k)) (List.replicate m (1 : Int)) 1
  { varCount := n
    gates := inGates ++ testGates ++ fireGates ++ [outGate]
    output := n + 2 * m }

private theorem tc0EvalGates_length (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons g gs ih =>
      simp only [tc0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem tc0EvalGates_prefix (x : Word) (gs : List TC0GateOp) (prev : List Bool)
    {i : Nat} (hi : i < prev.length) :
    OracleCircuit.lookup (tc0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (prev ++ [g.eval x prev]).length := by simp; omega
      simp only [tc0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih _ hi']
      simp [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem tc0Depths_append (gs₁ gs₂ : List TC0GateOp) (init : List Nat) :
    (gs₁ ++ gs₂).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init =
      gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g])
        (gs₁.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init) := List.foldl_append

private theorem tc0Depths_foldl_length (gs : List TC0GateOp) (init : List Nat) :
    (gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

private theorem tc0Depths_foldl_le (gs : List TC0GateOp) (init : List Nat) (D : Nat)
    (hinit : ∀ d ∈ init, d ≤ D)
    (hstep : ∀ (acc : List Nat) (g : TC0GateOp),
      (∀ d ∈ acc, d ≤ D) → g ∈ gs → tc0GateDepth acc g ≤ D) :
    ∀ d ∈ gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init, d ≤ D := by
  induction gs generalizing init with
  | nil => exact hinit
  | cons g gs ih =>
      simp only [List.foldl_cons]
      refine ih (init ++ [tc0GateDepth init g]) (fun d hd => ?_)
        (fun acc g' hacc hg' => hstep acc g' hacc (List.mem_cons_of_mem g hg'))
      rcases List.mem_append.mp hd with hd1 | hd2
      · exact hinit d hd1
      · obtain rfl := List.mem_singleton.mp hd2
        exact hstep init g hinit List.mem_cons_self

private theorem foldl_max_le {α : Type} (l : List α) (f : α → Nat) (init B : Nat)
    (hinit : init ≤ B) (hf : ∀ a ∈ l, f a ≤ B) :
    l.foldl (fun acc a => max acc (f a)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
      simp only [List.foldl_cons]
      exact ih (max init (f a)) (max_le hinit (hf a List.mem_cons_self))
        (fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem list_getD_le_of_mem {l : List Nat} {B : Nat} (h : ∀ d ∈ l, d ≤ B) (i : Nat) :
    l.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases heq : l[i]? with
  | none => simp
  | some d =>
      simp only [Option.getD_some]
      exact h d (List.mem_of_getElem? heq)

private theorem tc0_eval_layer_map {α : Type} (x : Word) (xs : List α) (f : α → TC0GateOp)
    (prev : List Bool) (val : α → Bool)
    (hval : ∀ (a : α) (acc : List Bool), a ∈ xs → prev.length ≤ acc.length →
      (∀ i < prev.length, OracleCircuit.lookup acc i = OracleCircuit.lookup prev i) →
      (f a).eval x acc = val a) :
    tc0EvalGates x (xs.map f) prev = prev ++ xs.map val := by
  have hgen : ∀ (ys : List α) (acc : List Bool),
      (∀ a ∈ ys, a ∈ xs) → prev.length ≤ acc.length →
      (∀ i < prev.length, OracleCircuit.lookup acc i = OracleCircuit.lookup prev i) →
      tc0EvalGates x (ys.map f) acc = acc ++ ys.map val := by
    intro ys
    induction ys with
    | nil => intro acc _ _ _; simp [tc0EvalGates]
    | cons a rest ih =>
        intro acc hsub hlen hacc
        simp only [List.map_cons, tc0EvalGates, List.foldl_cons] at ih ⊢
        have hfa : (f a).eval x acc = val a := hval a acc (hsub a List.mem_cons_self) hlen hacc
        rw [hfa, ih (acc ++ [val a]) (fun y hy => hsub y (List.mem_cons_of_mem a hy))
          (by simp; omega) (fun i hi => by
            have hilt : i < acc.length := by omega
            simp only [OracleCircuit.lookup, List.getElem?_append_left hilt]
            exact hacc i hi)]
        simp [List.append_assoc]
  exact hgen xs prev (fun _ h => h) (le_refl _) (fun _ _ => rfl)

private theorem ltfWireSum_range_eq_neg_lhs {n : Nat} (prev : List Bool) (x : Word)
    (hprev : ∀ i < n, OracleCircuit.lookup prev i = OracleCircuit.lookup x i) (I : CPLineq n) :
    ltfWireSum prev (List.range n) ((List.finRange n).map fun i => -I.coeffs i) =
      -I.lhs (wordAssignment x) := by
  dsimp only [ltfWireSum, CPLineq.lhs]
  have hzip : ((List.range n).zip ((List.finRange n).map fun i => -I.coeffs i)) =
      (List.finRange n).map (fun i => (i.val, -I.coeffs i)) := by
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp only [List.length_zip, List.length_range, List.length_map, List.length_finRange,
        min_self] at hk₁
      simp [List.getElem_zip, List.getElem_range, List.getElem_map, List.getElem_finRange]
  rw [hzip, intSum_map, ← intSum_neg]
  refine intSum_congr fun i _ => ?_
  rw [hprev i.val i.isLt]
  have hwa : wordAssignment x i = OracleCircuit.lookup x i.val := rfl
  rw [hwa]; cases OracleCircuit.lookup x i.val <;> simp

private theorem intSum_zip_replicate_neg1 (prev : List Bool) (n k : Nat) :
    intSum (((List.range k).map (fun j => n + j)).zip (List.replicate k (-1 : Int)))
      (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
    intSum (List.range k) (fun j => if OracleCircuit.lookup prev (n + j) then (-1 : Int) else 0) := by
  have hzip : ((List.range k).map (fun j => n + j)).zip (List.replicate k (-1 : Int)) =
      (List.range k).map (fun j => (n + j, (-1 : Int))) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.length_zip, List.length_map, List.length_range, List.length_replicate,
        min_self] at hi₁
      simp [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [hzip, intSum_map]

private theorem intSum_zip_replicate_one (prev : List Bool) (off m : Nat) :
    intSum (((List.range m).map (fun k => off + k)).zip (List.replicate m (1 : Int)))
      (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
    intSum (List.range m) (fun k => if OracleCircuit.lookup prev (off + k) then (1 : Int) else 0) := by
  have hzip : ((List.range m).map (fun k => off + k)).zip (List.replicate m (1 : Int)) =
      (List.range m).map (fun k => (off + k, (1 : Int))) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.length_zip, List.length_map, List.length_range, List.length_replicate,
        min_self] at hi₁
      simp [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [hzip, intSum_map]

private theorem intSum_nonpos_zero_iff (k : Nat) (p : Nat → Bool) :
    (0 : Int) ≤ intSum (List.range k) (fun j => if p j then (-1 : Int) else 0) ↔
      ∀ j < k, p j = false := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [intSum_range_succ]
      have hnp : intSum (List.range k) (fun j => if p j then (-1 : Int) else 0) ≤ 0 := by
        have h0 : intSum (List.range k) (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
        rw [← h0]; exact intSum_le_intSum fun j _ => by cases p j <;> omega
      cases hpk : p k
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero, ih]
        constructor
        · intro h j hj; by_cases hjk : j < k
          · exact h j hjk
          · have : j = k := by omega
            subst this; exact hpk
        · intro h j hj; exact h j (by omega)
      · simp only [↓reduceIte]
        constructor
        · intro h; omega
        · intro h; have := h k (Nat.lt_succ_self k); rw [hpk] at this; cases this

private theorem intSum_pos_one_iff (m : Nat) (p : Nat → Bool) :
    (1 : Int) ≤ intSum (List.range m) (fun k => if p k then (1 : Int) else 0) ↔
      ∃ k < m, p k = true := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [intSum_range_succ]
      have hnn : (0 : Int) ≤ intSum (List.range m) (fun k => if p k then (1 : Int) else 0) :=
        intSum_nonneg fun k _ => by cases p k <;> omega
      cases hpm : p m
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero, ih]
        constructor
        · rintro ⟨k, hk, hpk⟩; exact ⟨k, by omega, hpk⟩
        · rintro ⟨k, hk, hpk⟩; by_cases hkm : k < m
          · exact ⟨k, hkm, hpk⟩
          · have : k = m := by omega
            subst this; rw [hpm] at hpk; cases hpk
      · simp only [↓reduceIte]
        constructor
        · intro _; exact ⟨m, Nat.lt_succ_self m, hpm⟩
        · intro _; omega

private theorem thresholdDL_eval_eq_true_iff {n : Nat} (dl : QCPThresholdDL n) (a : Assignment n) :
    dl.eval a = true ↔
      ∃ k < dl.length,
        (dl.getD k (.zero n, false)).2 = true ∧
        (dl.getD k (.zero n, false)).1.eval a = false ∧
        ∀ j < k, (dl.getD j (.zero n, false)).1.eval a = true := by
  induction dl with
  | nil => simp [QCPThresholdDL.eval]
  | cons r rest ih =>
      dsimp only [QCPThresholdDL.eval]
      cases hr : r.1.eval a
      · simp only [↓reduceIte]
        constructor
        · intro hrb
          refine ⟨0, by simp, by simp [List.getD_eq_getElem?_getD, hrb],
            by simp [List.getD_eq_getElem?_getD, hr], fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
        · rintro ⟨k, _, hkb, _, hprev⟩
          cases k with
          | zero => simpa [List.getD_eq_getElem?_getD] using hkb
          | succ k' =>
              have h0 := hprev 0 (Nat.zero_lt_succ k')
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
              rw [hr] at h0; cases h0
      · simp only [Bool.true_eq_false, ↓reduceIte, ih]
        constructor
        · rintro ⟨k, hk, hkb, hkf, hprev⟩
          refine ⟨k + 1, by simp; omega, by simpa [List.getD_eq_getElem?_getD] using hkb,
            by simpa [List.getD_eq_getElem?_getD] using hkf, fun j hj => ?_⟩
          cases j with
          | zero => simpa [List.getD_eq_getElem?_getD] using hr
          | succ j' =>
              simpa [List.getD_eq_getElem?_getD] using hprev j' (by omega)
        · rintro ⟨k, hk, hkb, hkf, hprev⟩
          cases k with
          | zero =>
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hkf
              rw [hr] at hkf; cases hkf
          | succ k' =>
              refine ⟨k', by simp at hk; omega, by simpa [List.getD_eq_getElem?_getD] using hkb,
                by simpa [List.getD_eq_getElem?_getD] using hkf, fun j hj => ?_⟩
              simpa [List.getD_eq_getElem?_getD] using hprev (j + 1) (by omega)

private theorem tc0Depths_layer_bound (gs : List TC0GateOp) (init : List Nat) (B₀ : Nat)
    (hinit : ∀ d ∈ init, d ≤ B₀)
    (hsrc : ∀ g ∈ gs, match g with
      | .const _ | .input _ => True
      | .neg s => s < init.length
      | .maj srcs | .ltf srcs _ _ => ∀ s ∈ srcs, s < init.length) :
    ∀ d ∈ gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init, d ≤ B₀ + 1 := by
  have hgen : ∀ (ys : List TC0GateOp) (acc : List Nat),
      (∀ g ∈ ys, match g with
        | .const _ | .input _ => True
        | .neg s => s < init.length
        | .maj srcs | .ltf srcs _ _ => ∀ s ∈ srcs, s < init.length) →
      init.length ≤ acc.length →
      (∀ i < init.length, acc.getD i 0 ≤ B₀) →
      (∀ d ∈ acc, d ≤ B₀ + 1) →
      ∀ d ∈ ys.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) acc, d ≤ B₀ + 1 := by
    intro ys
    induction ys with
    | nil => intro acc _ _ _ hacc; exact hacc
    | cons g rest ih =>
        intro acc hys hlen hpre hacc
        simp only [List.foldl_cons]
        have hg := hys g List.mem_cons_self
        have hgd : tc0GateDepth acc g ≤ B₀ + 1 := by
          cases g with
          | const _ | input _ => simp [tc0GateDepth]
          | neg s =>
              dsimp only [tc0GateDepth]
              exact le_trans (hpre s hg) (Nat.le_succ B₀)
          | maj srcs =>
              dsimp only [tc0GateDepth]
              have hsup := foldl_max_le srcs (fun s => acc.getD s 0) 0 B₀ (Nat.zero_le B₀)
                (fun s hs => hpre s (hg s hs))
              omega
          | ltf srcs _ _ =>
              dsimp only [tc0GateDepth]
              have hsup := foldl_max_le srcs (fun s => acc.getD s 0) 0 B₀ (Nat.zero_le B₀)
                (fun s hs => hpre s (hg s hs))
              omega
        refine ih (acc ++ [tc0GateDepth acc g]) (fun g' hg' => hys g' (List.mem_cons_of_mem g hg'))
          (by simp; omega) (fun i hi => ?_) (fun d hd => ?_)
        · have hilt : i < acc.length := by omega
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt] using hpre i hi
        · rcases List.mem_append.mp hd with hd1 | hd2
          · exact hacc d hd1
          · obtain rfl := List.mem_singleton.mp hd2; exact hgd
  exact hgen gs init hsrc (le_refl _) (fun i _ => list_getD_le_of_mem hinit i)
    (fun d hd => le_trans (hinit d hd) (Nat.le_succ B₀))

/-- **BCMS Theorem 8 (`thresholdDLToTC0Circuit_spec`):**
Every `QCPThresholdDL n` compiles into a well-formed `TC0Circuit` of `depth ≤ 3`,
`gates.length = n + 2 * dl.length + 1`, `maxAbsWeight ≤ max 1 dl.maxAbsCoeff`, computing
`dl.eval (wordAssignment w)` exactly on every input word `w`. -/
theorem thresholdDLToTC0Circuit_spec {n : Nat} (dl : QCPThresholdDL n) :
    let C := thresholdDLToTC0Circuit dl
    C.WellFormed ∧
    C.varCount = n ∧
    C.depth ≤ 3 ∧
    C.gates.length = n + 2 * dl.length + 1 ∧
    C.maxAbsWeight ≤ max 1 dl.maxAbsCoeff ∧
    ∀ w : Word, C.eval w = dl.eval (wordAssignment w) := by
  let m := dl.length
  let inGates : List TC0GateOp := (List.range n).map TC0GateOp.input
  let testGates : List TC0GateOp :=
    dl.map fun r =>
      TC0GateOp.ltf (List.range n) ((List.finRange n).map fun i => -r.1.coeffs i) (1 - r.1.rhs)
  let fireGates : List TC0GateOp :=
    (List.range m).map fun k =>
      if (dl.getD k (.zero n, false)).2 then
        TC0GateOp.ltf ((n + k) :: (List.range k).map (fun j => n + j))
          ((1 : Int) :: List.replicate k (-1)) 1
      else
        TC0GateOp.const false
  let outGate : TC0GateOp :=
    TC0GateOp.ltf ((List.range m).map (fun k => n + m + k)) (List.replicate m (1 : Int)) 1
  have hlen_in : inGates.length = n := by simp [inGates]
  have hlen_test : testGates.length = m := by simp [testGates, m]
  have hlen_fire : fireGates.length = m := by simp [fireGates]
  have hlen_tot : (inGates ++ testGates ++ fireGates ++ [outGate]).length = n + 2 * m + 1 := by
    simp [hlen_in, hlen_test, hlen_fire]; omega
  -- 1. Well-formedness.
  have hwf : (thresholdDLToTC0Circuit dl).WellFormed := by
    refine ⟨by dsimp only [thresholdDLToTC0Circuit]; rw [hlen_tot]; omega, fun i => ?_⟩
    dsimp only [thresholdDLToTC0Circuit]
    let gs := inGates ++ testGates ++ fireGates ++ [outGate]
    have hi : i.val < gs.length := i.isLt
    change (gs[i.val]'hi).valid n i.val = true
    by_cases h1 : i.val < n
    · have hget : gs[i.val]'hi = TC0GateOp.input i.val := by
        have hlt1 : i.val < (inGates ++ testGates ++ fireGates).length := by
          simp [hlen_in, hlen_test, hlen_fire]; omega
        have hlt2 : i.val < (inGates ++ testGates).length := by simp [hlen_in, hlen_test]; omega
        have hlt3 : i.val < inGates.length := by rw [hlen_in]; exact h1
        dsimp only [gs]
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2,
          List.getElem_append_left hlt3]
        simp [inGates]
      rw [hget]; simp [TC0GateOp.valid, h1]
    · by_cases h2 : i.val < n + m
      · have hk : i.val - n < testGates.length := by rw [hlen_test]; omega
        have hget : gs[i.val]'hi = testGates[i.val - n]'hk := by
          have hlt1 : i.val < (inGates ++ testGates ++ fireGates).length := by
            simp [hlen_in, hlen_test, hlen_fire]; omega
          have hlt2 : i.val < (inGates ++ testGates).length := by simp [hlen_in, hlen_test]; omega
          have hge3 : inGates.length ≤ i.val := by rw [hlen_in]; omega
          dsimp only [gs]
          rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2,
            List.getElem_append_right hge3]
          simp [hlen_in]
        rw [hget]; dsimp only [testGates]; rw [List.getElem_map]
        simp only [TC0GateOp.valid, List.length_range, List.length_map, List.length_finRange,
          decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
        intro s hs; have := List.mem_range.mp hs; omega
      · by_cases h3 : i.val < n + 2 * m
        · have hk : i.val - (n + m) < fireGates.length := by rw [hlen_fire]; omega
          have hget : gs[i.val]'hi = fireGates[i.val - (n + m)]'hk := by
            have hlt1 : i.val < (inGates ++ testGates ++ fireGates).length := by
              simp [hlen_in, hlen_test, hlen_fire]; omega
            have hge2 : (inGates ++ testGates).length ≤ i.val := by simp [hlen_in, hlen_test]; omega
            dsimp only [gs]
            rw [List.getElem_append_left hlt1, List.getElem_append_right hge2]
            simp [hlen_in, hlen_test]
          rw [hget]; dsimp only [fireGates]; rw [List.getElem_map, List.getElem_range]
          split_ifs
          · simp only [TC0GateOp.valid, List.length_cons, List.length_map, List.length_range,
              List.length_replicate, decide_true, Bool.true_and, List.all_eq_true,
              decide_eq_true_eq]
            intro s hs; rcases List.mem_cons.mp hs with rfl | hmem
            · omega
            · rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
              have := List.mem_range.mp hj; omega
          · rfl
        · have hi_eq : i.val = n + 2 * m := by dsimp only [gs] at hi; rw [hlen_tot] at hi; omega
          have hget : gs[i.val]'hi = outGate := by
            have hge1 : (inGates ++ testGates ++ fireGates).length ≤ i.val := by
              simp [hlen_in, hlen_test, hlen_fire]; omega
            dsimp only [gs]
            rw [List.getElem_append_right hge1]
            have : i.val - (inGates ++ testGates ++ fireGates).length = 0 := by
              simp [hlen_in, hlen_test, hlen_fire]; omega
            simp
          rw [hget]; dsimp only [outGate]
          simp only [TC0GateOp.valid, List.length_map, List.length_range, List.length_replicate,
            decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
          intro s hs; rcases List.mem_map.mp hs with ⟨k, hk, rfl⟩
          have := List.mem_range.mp hk; omega
  -- 2. Depth ≤ 3.
  have hdepth : (thresholdDLToTC0Circuit dl).depth ≤ 3 := by
    dsimp only [TC0Circuit.depth, tc0Depths, thresholdDLToTC0Circuit]
    change ((inGates ++ testGates ++ fireGates ++ [outGate]).foldl
      (fun ds g => ds ++ [tc0GateDepth ds g]) []).foldl max 0 ≤ 3
    rw [tc0Depths_append, tc0Depths_append, tc0Depths_append]
    let d1 := inGates.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) []
    let d2 := testGates.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) d1
    let d3 := fireGates.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) d2
    let d4 := [outGate].foldl (fun ds g => ds ++ [tc0GateDepth ds g]) d3
    have hd1_len : d1.length = n := by
      dsimp only [d1]; rw [tc0Depths_foldl_length, List.length_nil, Nat.zero_add, hlen_in]
    have hd2_len : d2.length = n + m := by
      dsimp only [d2]; rw [tc0Depths_foldl_length, hd1_len, hlen_test]
    have hd3_len : d3.length = n + 2 * m := by
      dsimp only [d3]; rw [tc0Depths_foldl_length, hd2_len, hlen_fire]; omega
    have hd1 : ∀ d ∈ d1, d ≤ 0 := tc0Depths_foldl_le inGates [] 0 (fun _ h => by cases h)
      (fun acc g _ hg => by rcases List.mem_map.mp hg with ⟨k, _, rfl⟩; simp [tc0GateDepth])
    have hd2 : ∀ d ∈ d2, d ≤ 1 := tc0Depths_layer_bound testGates d1 0 hd1 fun g hg => by
      rcases List.mem_map.mp hg with ⟨r, _, rfl⟩
      intro s hs; rw [hd1_len]; exact List.mem_range.mp hs
    have hd3 : ∀ d ∈ d3, d ≤ 2 := tc0Depths_layer_bound fireGates d2 1 hd2 fun g hg => by
      rcases List.mem_map.mp hg with ⟨k, hk, rfl⟩
      have hkm := List.mem_range.mp hk
      split_ifs
      · intro s hs; rw [hd2_len]; rcases List.mem_cons.mp hs with rfl | hmem
        · omega
        · rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
          have := List.mem_range.mp hj; omega
      · trivial
    have hd4 : ∀ d ∈ d4, d ≤ 3 := tc0Depths_layer_bound [outGate] d3 2 hd3 fun g hg => by
      obtain rfl := List.mem_singleton.mp hg
      intro s hs; rw [hd3_len]; rcases List.mem_map.mp hs with ⟨k, hk, rfl⟩
      have := List.mem_range.mp hk; omega
    exact foldl_max_le d4 id 0 3 (Nat.zero_le 3) hd4
  -- 3. Weight bound `maxAbsWeight ≤ max 1 dl.maxAbsCoeff`.
  have hwt : (thresholdDLToTC0Circuit dl).maxAbsWeight ≤ max 1 dl.maxAbsCoeff := by
    let B := max 1 dl.maxAbsCoeff
    have hcoeff_le : ∀ r ∈ dl, ∀ v : Fin n, (r.1.coeffs v).natAbs ≤ dl.maxAbsCoeff := by
      intro r hr v
      have hfold_mono : ∀ {α : Type} (xs : List α) (f : α → Nat) (init : Nat),
          init ≤ xs.foldl (fun a x => max a (f x)) init ∧
          ∀ x ∈ xs, f x ≤ xs.foldl (fun a x => max a (f x)) init := by
        intro α xs f; induction xs with
        | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
        | cons a rest iha =>
            intro init; simp only [List.foldl_cons]
            obtain ⟨h1, h2⟩ := iha (max init (f a))
            refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | htail
            · exact le_trans (le_max_right _ _) h1
            · exact h2 x htail
      have hr_le := (hfold_mono dl (fun r' =>
        (List.finRange n).foldl (fun m v => max m (r'.1.coeffs v).natAbs) 0) 0).2 r hr
      have hv_le := (hfold_mono (List.finRange n) (fun v' => (r.1.coeffs v').natAbs) 0).2 v
        (List.mem_finRange v)
      exact le_trans hv_le hr_le
    dsimp only [TC0Circuit.maxAbsWeight, thresholdDLToTC0Circuit]
    change (inGates ++ testGates ++ fireGates ++ [outGate]).foldl _ 0 ≤ B
    have hstep : ∀ (gs : List TC0GateOp) (init : Nat), init ≤ B →
        (∀ g ∈ gs, match g with
          | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ B
          | _ => True) →
        gs.foldl (fun acc g => match g with
          | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
          | _ => acc) init ≤ B := by
      intro gs; induction gs with
      | nil => intro init h _; exact h
      | cons g rest ih =>
          intro init hinit hgs
          simp only [List.foldl_cons]
          have hg := hgs g List.mem_cons_self
          have htail : ∀ g' ∈ rest, match g' with
            | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ B
            | _ => True := fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
          cases g with
          | ltf srcs ws thr =>
              exact ih _ (max_le hinit (foldl_max_le ws Int.natAbs 0 B (Nat.zero_le B) hg)) htail
          | const _ => exact ih _ hinit htail
          | input _ => exact ih _ hinit htail
          | neg _ => exact ih _ hinit htail
          | maj _ => exact ih _ hinit htail
    refine hstep _ 0 (Nat.zero_le B) fun g hg => ?_
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg1 | hg2) | hg3) | rfl
    · rcases List.mem_map.mp hg1 with ⟨_, _, rfl⟩; trivial
    · rcases List.mem_map.mp hg2 with ⟨r, hr, rfl⟩
      intro w hw; rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
      rw [Int.natAbs_neg]; exact le_trans (hcoeff_le r hr v) (le_max_right 1 _)
    · rcases List.mem_map.mp hg3 with ⟨k, _, rfl⟩
      split_ifs
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hrep
        · exact le_max_left 1 _
        · rw [(List.mem_replicate.mp hrep).2]; exact le_max_left 1 _
      · trivial
    · intro w hw; rw [(List.mem_replicate.mp hw).2]; exact le_max_left 1 _
  -- 4. Semantic exactness: `C.eval w = dl.eval (wordAssignment w)`.
  have heval : ∀ w : Word, (thresholdDLToTC0Circuit dl).eval w = dl.eval (wordAssignment w) := by
    intro w
    dsimp only [TC0Circuit.eval, thresholdDLToTC0Circuit]
    change OracleCircuit.lookup (tc0EvalGates w (inGates ++ testGates ++ fireGates ++ [outGate]) [])
      (n + 2 * m) = _
    rw [show tc0EvalGates w (inGates ++ testGates ++ fireGates ++ [outGate]) [] =
      tc0EvalGates w [outGate] (tc0EvalGates w fireGates (tc0EvalGates w testGates
        (tc0EvalGates w inGates []))) by simp [tc0EvalGates, List.foldl_append]]
    let v1 := (List.range n).map (OracleCircuit.lookup w)
    have hv1 : tc0EvalGates w inGates [] = v1 := by
      dsimp only [inGates, v1]
      have := tc0_eval_layer_map w (List.range n) TC0GateOp.input [] (OracleCircuit.lookup w)
        (fun _ _ _ _ _ => rfl)
      simpa using this
    have hv1_len : v1.length = n := by simp [v1]
    have hv1_lu : ∀ i < n, OracleCircuit.lookup v1 i = OracleCircuit.lookup w i := fun i hi => by
      simp [v1, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hi]
    let v2 := v1 ++ dl.map (fun r => decide (r.1.eval (wordAssignment w) = false))
    have hv2 : tc0EvalGates w testGates v1 = v2 := by
      dsimp only [testGates, v2]
      refine tc0_eval_layer_map w dl _ v1 _ fun r acc _ _ hacc => ?_
      dsimp only [TC0GateOp.eval]
      rw [ltfWireSum_range_eq_neg_lhs acc w (fun i hi => by rw [hacc i (by omega), hv1_lu i hi])]
      dsimp only [CPLineq.eval]
      by_cases hle : r.1.rhs ≤ r.1.lhs (wordAssignment w)
      · have hnot : ¬ (1 - r.1.rhs ≤ -r.1.lhs (wordAssignment w)) := by omega
        simp [hle, hnot]
      · have hok : 1 - r.1.rhs ≤ -r.1.lhs (wordAssignment w) := by omega
        simp [hle, hok]
    have hv2_len : v2.length = n + m := by simp [v2, hv1_len, m]
    have hv2_lu : ∀ k < m, OracleCircuit.lookup v2 (n + k) =
        decide ((dl.getD k (.zero n, false)).1.eval (wordAssignment w) = false) := fun k hk => by
      dsimp only [v2, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by rw [hv1_len]; omega), hv1_len, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    let fireVal : Nat → Bool := fun k =>
      decide ((dl.getD k (.zero n, false)).2 = true ∧
        (dl.getD k (.zero n, false)).1.eval (wordAssignment w) = false ∧
        ∀ j < k, (dl.getD j (.zero n, false)).1.eval (wordAssignment w) = true)
    let v3 := v2 ++ (List.range m).map fireVal
    have hv3 : tc0EvalGates w fireGates v2 = v3 := by
      dsimp only [fireGates, v3]
      refine tc0_eval_layer_map w (List.range m) _ v2 fireVal fun k acc hk _ hacc => ?_
      have hkm : k < m := List.mem_range.mp hk
      dsimp only [fireVal]
      cases hb : (dl.getD k (.zero n, false)).2
      · simp [TC0GateOp.eval]
      · simp only [↓reduceIte, TC0GateOp.eval, ltfWireSum, List.zip_cons_cons, intSum_cons,
          intSum_zip_replicate_neg1]
        rw [hacc (n + k) (by rw [hv2_len]; omega), hv2_lu k hkm]
        have hcongr : intSum (List.range k) (fun j => if OracleCircuit.lookup acc (n + j) then (-1 : Int) else 0) =
            intSum (List.range k) (fun j =>
              if decide ((dl.getD j (.zero n, false)).1.eval (wordAssignment w) = false) then (-1 : Int) else 0) :=
          intSum_congr fun j hj => by
            have hjk : j < k := List.mem_range.mp hj
            rw [hacc (n + j) (by rw [hv2_len]; omega), hv2_lu j (by omega)]
        rw [hcongr]
        have hnp : intSum (List.range k) (fun j =>
            if decide ((dl.getD j (.zero n, false)).1.eval (wordAssignment w) = false) then (-1 : Int) else 0) ≤ 0 := by
          have h0 : intSum (List.range k) (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
          rw [← h0]; exact intSum_le_intSum fun j _ => by split_ifs <;> omega
        apply decide_eq_decide.mpr
        cases hevk : (dl.getD k (.zero n, false)).1.eval (wordAssignment w)
        · simp only [decide_true, ↓reduceIte, true_and]
          have hiff := intSum_nonpos_zero_iff k
            (fun j => decide ((dl.getD j (.zero n, false)).1.eval (wordAssignment w) = false))
          constructor
          · intro h1 j hj
            have hf := hiff.mp (by omega) j hj
            cases hevj : (dl.getD j (.zero n, false)).1.eval (wordAssignment w)
            · rw [hevj] at hf; simp at hf
            · rfl
          · intro hall
            have h0 := hiff.mpr fun j hj => by rw [hall j hj]; rfl
            omega
        · simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add,
            false_and, true_and, iff_false]
          omega
    have hv3_len : v3.length = n + 2 * m := by simp [v3, hv2_len]; omega
    have hv3_lu : ∀ k < m, OracleCircuit.lookup v3 (n + m + k) = fireVal k := fun k hk => by
      dsimp only [v3, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by rw [hv2_len]; omega), hv2_len, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range hk]
      rfl
    rw [hv1, hv2, hv3]
    dsimp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hv3_len]), hv3_len, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    dsimp only [outGate, TC0GateOp.eval]
    have hsum_out : ltfWireSum v3 ((List.range m).map (fun k => n + m + k)) (List.replicate m (1 : Int)) =
        intSum (List.range m) (fun k => if fireVal k then (1 : Int) else 0) := by
      dsimp only [ltfWireSum]; rw [intSum_zip_replicate_one]
      exact intSum_congr fun k hk => by rw [hv3_lu k (List.mem_range.mp hk)]
    simp only [hsum_out]
    cases hdl : dl.eval (wordAssignment w)
    · refine decide_eq_false fun h1 => ?_
      obtain ⟨k, hkm, hfk⟩ := (intSum_pos_one_iff m fireVal).mp h1
      have htrue := (thresholdDL_eval_eq_true_iff dl (wordAssignment w)).mpr
        ⟨k, hkm, of_decide_eq_true hfk⟩
      rw [hdl] at htrue; cases htrue
    · refine decide_eq_true ((intSum_pos_one_iff m fireVal).mpr ?_)
      obtain ⟨k, hkm, hkb, hkf, hprev⟩ := (thresholdDL_eval_eq_true_iff dl (wordAssignment w)).mp hdl
      exact ⟨k, hkm, decide_eq_true ⟨hkb, hkf, hprev⟩⟩
  exact ⟨hwf, rfl, hdepth, by dsimp only [thresholdDLToTC0Circuit]; exact hlen_tot, hwt, heval⟩

/-- **BCMS Theorem 8 & Corollary 21 (`semQCP_extracts_tc0_circuit`):**
From every normal-form `semCP+∀red` refutation `π` of `F : QCPInstance n`, we extract a winning
round-by-round strategy `S` whose response for EVERY universal variable `u` is computed by an
explicit well-formed depth-`≤ 3` `TC0Circuit` of `≤ n + 2 * π.size + 1` gates. -/
theorem semQCP_extracts_tc0_circuit {n : Nat} {F : QCPInstance n} (π : NormalSemQCPProof F) :
    ∃ S : QCPRoundStrategy F,
      S.falsifies ∧
      ∀ u : Fin n, F.quant u = .univ →
        ∃ C : TC0Circuit,
          C.WellFormed ∧
          C.varCount = n ∧
          C.depth ≤ 3 ∧
          C.gates.length ≤ n + 2 * π.size + 1 ∧
          C.maxAbsWeight ≤ max 1 (extractSemQCPDL u [] π.steps).maxAbsCoeff ∧
          ∀ w : Word, C.eval w = S.resp u (wordAssignment w) := by
  let S := extractSemQCPRoundStrategy [] π.steps π.valid
  refine ⟨S, normalSemQCP_extracts_winning_strategy π, fun u _ => ?_⟩
  let dl := extractSemQCPDL u [] π.steps
  have hsp := thresholdDLToTC0Circuit_spec dl
  have hlen : dl.length ≤ π.size := extractSemQCPDL_length_le u [] π.steps
  exact ⟨thresholdDLToTC0Circuit dl, hsp.1, hsp.2.1, hsp.2.2.1, by omega, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩

/-- **BCMS Theorem 8 (Unrestricted `CP+∀red` `TC⁰` Strategy Extraction, `qcp_extracts_tc0_circuit`):**
Combining Lemma 5 (`qcp_to_normal_form`) and `semQCP_extracts_tc0_circuit`, every unrestricted
`CP+∀red` refutation `π` of `F : QCPInstance n` yields a winning round-by-round strategy whose
per-variable circuits are well-formed depth-`≤ 3` `TC0Circuit`s of size `≤ n + 2 * (4 * n + 2) * π.size + 1`. -/
theorem qcp_extracts_tc0_circuit {n : Nat} {F : QCPInstance n} (π : QCPProof F) :
    ∃ S : QCPRoundStrategy F,
      S.falsifies ∧
      ∀ u : Fin n, F.quant u = .univ →
        ∃ C : TC0Circuit,
          C.WellFormed ∧
          C.varCount = n ∧
          C.depth ≤ 3 ∧
          C.gates.length ≤ n + 2 * ((4 * n + 2) * π.size) + 1 ∧
          ∀ w : Word, C.eval w = S.resp u (wordAssignment w) := by
  obtain ⟨πn, hsz⟩ := qcp_to_normal_form π
  obtain ⟨S, hwin, hC⟩ := semQCP_extracts_tc0_circuit (normalQCP_to_normalSemQCP πn)
  refine ⟨S, hwin, fun u hu => ?_⟩
  obtain ⟨C, hwf, hvc, hdep, hgl, _, hev⟩ := hC u hu
  rw [normalQCP_to_normalSemQCP_size] at hgl
  exact ⟨C, hwf, hvc, hdep, by omega, hev⟩

/-! ### BCMS Theorem 6 Completeness & Lemma 7 (`QU-Res ≤_p CP+∀red`) -/

/-- Blocking inequality for the first `k` coordinates matching assignment `a`:
`∑_{i < k, a i = false} x_i + ∑_{i < k, a i = true} (1 - x_i) ≥ 1`. -/
def blockIneq {n : Nat} (k : Nat) (a : Assignment n) : CPLineq n :=
  { coeffs := fun i => if i.val < k then (if a i then -1 else 1) else 0
    rhs := 1 - intSum (List.finRange n) (fun i => if i.val < k ∧ a i = true then 1 else 0) }

/-- **BCMS Theorem 6 (Completeness of `CP+∀red`, `qcp_complete`):**
Every false quantified inequality system `F : QCPInstance n` (`F.eval = false`) admits a
normal-form (hence unrestricted) `CP+∀red` refutation. -/
theorem qcp_complete {n : Nat} {F : QCPInstance n} (hF : F.eval = false) :
    Nonempty (NormalQCPProof F) := by
  -- Handle `n = 0` directly: `F.eval = false` means some `I ∈ F.ineqs` has `I.rhs ≥ 1`.
  cases n with
  | zero =>
      unfold QCPInstance.eval QCPInstance.evalAux at hF
      simp only [Nat.lt_irrefl, ↓reduceDIte, evalCPLineqList] at hF
      have hex : ∃ I ∈ F.ineqs, I.eval (fun _ => false) = false := by
        by_contra hall
        have ht : F.ineqs.all (fun I => I.eval (fun _ => false)) = true :=
          List.all_eq_true.mpr fun I hI => by
            cases hev : I.eval (fun _ => false)
            · exact (hall ⟨I, hI, hev⟩).elim
            · rfl
        rw [ht] at hF; cases hF
      obtain ⟨I, hIF, hIf⟩ := hex
      have hcontra : I.isContradiction = true := by
        dsimp only [CPLineq.eval, CPLineq.lhs] at hIf
        have hlt : ¬ I.rhs ≤ 0 := by simpa using of_decide_eq_false hIf
        dsimp only [CPLineq.isContradiction]
        simp only [List.finRange_zero, List.all_nil, Bool.true_and, decide_eq_true_eq]; omega
      exact ⟨{
        steps := [.axiomIneq I]
        valid := ⟨hIF, trivial⟩
        nonempty := List.cons_ne_nil _ _
        last_contra := by simpa [qcpRun, QCPStep.ineq] using hcontra }⟩
  | succ m =>
      let v₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      -- Induct on `rem = (m + 1) - k` to derive `blockIneq k a` from `F.evalAux k a = false`.
      have hrec : ∀ (rem k : Nat), k + rem = m + 1 → ∀ (a : Assignment (m + 1))
          (prev : List (CPLineq (m + 1))),
          F.evalAux k a = false →
          ∃ ss : List (QCPStep (m + 1)),
            ss ≠ [] ∧
            qcpStepsValid true F prev ss ∧
            (qcpRun prev ss).getD (prev.length + ss.length - 1) (.zero (m + 1)) = blockIneq k a := by
        intro rem
        induction rem with
        | zero =>
            intro k hk a prev hfa
            have hkeq : k = m + 1 := by omega
            subst hkeq
            unfold QCPInstance.evalAux at hfa
            simp only [Nat.lt_irrefl, ↓reduceDIte, evalCPLineqList] at hfa
            have hex : ∃ I ∈ F.ineqs, I.eval a = false := by
              by_contra hall
              have ht : F.ineqs.all (fun I => I.eval a) = true :=
                List.all_eq_true.mpr fun I hI => by
                  cases hev : I.eval a
                  · exact (hall ⟨I, hI, hev⟩).elim
                  · rfl
              rw [ht] at hfa; cases hfa
            obtain ⟨I, hIF, hIf⟩ := hex
            have hI_lt : I.lhs a < I.rhs := by
              have hnot := of_decide_eq_false hIf; omega
            let M : Nat := 1 + (List.finRange (m + 1)).foldl (fun acc v => max acc (I.coeffs v).natAbs) 0
            have hM_pos : 0 < M := by omega
            have hM_gt : ∀ v : Fin (m + 1), (I.coeffs v).natAbs < M := by
              intro v
              have hfold : ∀ (xs : List (Fin (m + 1))) (init : Nat),
                  init ≤ xs.foldl (fun acc w => max acc (I.coeffs w).natAbs) init ∧
                  ∀ w ∈ xs, (I.coeffs w).natAbs ≤ xs.foldl (fun acc w => max acc (I.coeffs w).natAbs) init := by
                intro xs; induction xs with
                | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
                | cons x xt ihx =>
                    intro init; simp only [List.foldl_cons]
                    obtain ⟨h1, h2⟩ := ihx (max init (I.coeffs x).natAbs)
                    refine ⟨le_trans (le_max_left _ _) h1, fun w hw => ?_⟩
                    rcases List.mem_cons.mp hw with rfl | ht
                    · exact le_trans (le_max_right _ _) h1
                    · exact h2 w ht
              have hle := (hfold (List.finRange (m + 1)) 0).2 v (List.mem_finRange v)
              dsimp only [M]; omega
            let δ : Fin (m + 1) → Int := fun v => (if a v then -(M : Int) else (M : Int)) - I.coeffs v
            let acc0 := prev ++ [I]
            let ss_adj := emitAdjustCoeffs δ prev.length (List.finRange (m + 1))
            have hadj := emitAdjustCoeffs_spec true F δ (List.finRange (m + 1)) acc0 prev.length
              (by simp [acc0]) (by simp [acc0]) (List.nodup_finRange _)
            let acc1 := qcpRun acc0 ss_adj
            let idx1 := acc0.length + ss_adj.length - 1
            have hidx1_lt : idx1 < acc1.length := by
              dsimp only [idx1, acc1]; rw [qcpRun_length]; simp [acc0]
            let l_adj := acc1.getD idx1 (.zero (m + 1))
            have hl_adj_c : ∀ v : Fin (m + 1), l_adj.coeffs v = if a v then -(M : Int) else (M : Int) := by
              intro v; have hc := hadj.2.2.1 v
              have hget0 : acc0.getD prev.length (.zero (m + 1)) = I := by
                simp [acc0, List.getD_eq_getElem?_getD]
              dsimp only [l_adj, idx1, acc1]; rw [hc, hget0]
              simp only [List.mem_finRange v, ↓reduceIte, δ]; omega
            have hl_adj_r : 1 - (M : Int) * intSum (List.finRange (m + 1))
                (fun v => if a v then (1 : Int) else 0) ≤ l_adj.rhs := by
              have hr := hadj.2.2.2
              have hget0 : acc0.getD prev.length (.zero (m + 1)) = I := by
                simp [acc0, List.getD_eq_getElem?_getD]
              dsimp only [l_adj, idx1, acc1]; rw [hr, hget0]
              have hsum_d : intSum (List.finRange (m + 1)) (fun v => if δ v < 0 then δ v else 0) =
                  -(M : Int) * intSum (List.finRange (m + 1)) (fun v => if a v then (1 : Int) else 0) -
                    I.lhs a := by
                rw [intSum_mul_left]; dsimp only [CPLineq.lhs]; rw [← intSum_sub]
                refine intSum_congr fun v _ => ?_
                have hlt := hM_gt v
                have hav : a v = true ∨ a v = false := by cases a v <;> simp
                rcases hav with hav | hav
                · have hdv : δ v = -(M : Int) - I.coeffs v := by simp [δ, hav]
                  have hng : δ v < 0 := by omega
                  simp only [hng, ↓reduceIte]; rw [hdv]; simp [hav]
                · have hdv : δ v = (M : Int) - I.coeffs v := by simp [δ, hav]
                  have hnp : ¬ δ v < 0 := by omega
                  simp [hnp, hav]
              rw [hsum_d, Int.neg_mul]; omega
            have hdiv_valid : (QCPStep.div M idx1).Valid true F acc1 :=
              ⟨hidx1_lt, hM_pos, fun v => by
                change l_adj.coeffs v % (M : Int) = 0; rw [hl_adj_c v]
                cases a v <;> simp⟩
            let l_div := l_adj.div M
            let acc2 := acc1 ++ [l_div]
            have hdiv_c : ∀ v : Fin (m + 1), l_div.coeffs v = (blockIneq (m + 1) a).coeffs v := by
              intro v; dsimp only [l_div, CPLineq.div, blockIneq]
              rw [hl_adj_c v]; simp only [v.isLt, ↓reduceIte]
              have hne : (M : Int) ≠ 0 := by omega
              cases a v
              · simp [Int.ediv_self hne]
              · simp [Int.neg_ediv_of_dvd (dvd_refl (M : Int)), Int.ediv_self hne]
            have hdiv_r_ge : (blockIneq (m + 1) a).rhs ≤ l_div.rhs := by
              dsimp only [l_div, CPLineq.div, blockIneq]
              have hcnt : intSum (List.finRange (m + 1))
                    (fun i => if i.val < m + 1 ∧ a i = true then (1 : Int) else 0) =
                  intSum (List.finRange (m + 1)) (fun i => if a i then (1 : Int) else 0) :=
                intSum_congr fun i _ => by simp [i.isLt]
              rw [hcnt]; exact one_sub_le_ceilDiv hM_pos hl_adj_r
            -- Weaken `l_div.rhs` down to `(blockIneq (m + 1) a).rhs` by adding `excess * (0 ≥ -1)`.
            let excess : Nat := (l_div.rhs - (blockIneq (m + 1) a).rhs).toNat
            let base2 := acc1.length
            let tail5 : List (QCPStep (m + 1)) :=
              [.axiomNonneg v₀, .axiomUpper v₀, .add (base2 + 1) (base2 + 2),
               .scale excess (base2 + 3), .add base2 (base2 + 4)]
            let zNeg1 : CPLineq (m + 1) := ⟨fun _ => 0, -1⟩
            let zNegE : CPLineq (m + 1) := zNeg1.scale excess
            have hadd0 : (⟨fun w => if w == v₀ then (1 : Int) else 0, 0⟩ : CPLineq (m + 1)).add
                ⟨fun w => if w == v₀ then (-1 : Int) else 0, -1⟩ = zNeg1 :=
              cpLineq_ext (fun w => by dsimp only [CPLineq.add, zNeg1]; split_ifs <;> omega) (by rfl)
            have htail_val : qcpStepsValid true F acc2 tail5 := by
              dsimp only [tail5, qcpStepsValid, QCPStep.Valid, acc2, base2]
              refine ⟨trivial, trivial, ⟨by simp, by simp⟩, by simp,
                ⟨by simp, by simp⟩, trivial⟩
            have htail_last : (qcpRun acc2 tail5).getD (acc2.length + tail5.length - 1) (.zero (m + 1)) =
                blockIneq (m + 1) a := by
              let ax1 : CPLineq (m + 1) := ⟨fun w => if w == v₀ then 1 else 0, 0⟩
              let ax2 : CPLineq (m + 1) := ⟨fun w => if w == v₀ then -1 else 0, -1⟩
              have hrun5 : qcpRun acc2 tail5 = acc2 ++ [ax1, ax2, zNeg1, zNegE, l_div.add zNegE] := by
                dsimp only [tail5]; simp only [qcpRun, QCPStep.ineq]
                have h1 : ((acc2 ++ [ax1]) ++ [ax2]).getD (base2 + 1) (.zero (m + 1)) = ax1 := by
                  have : base2 + 1 = acc2.length := by simp [acc2, base2]
                  rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
                    List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                have h2 : ((acc2 ++ [ax1]) ++ [ax2]).getD (base2 + 2) (.zero (m + 1)) = ax2 := by
                  have : base2 + 2 = (acc2 ++ [ax1]).length := by simp [acc2, base2]
                  rw [this]; simp [List.getD_eq_getElem?_getD]
                rw [h1, h2, hadd0]
                have h3 : (((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]).getD (base2 + 3) (.zero (m + 1)) = zNeg1 := by
                  have : base2 + 3 = ((acc2 ++ [ax1]) ++ [ax2]).length := by simp [acc2, base2]
                  rw [this]; simp [List.getD_eq_getElem?_getD]
                rw [h3]
                have h4 : ((((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]) ++ [zNegE]).getD base2 (.zero (m + 1)) = l_div := by
                  have hlt : base2 < acc2.length := by simp [acc2, base2]
                  simp only [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                  simp [acc2, base2]
                have h5 : ((((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]) ++ [zNegE]).getD (base2 + 4)
                    (.zero (m + 1)) = zNegE := by
                  have : base2 + 4 = (((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]).length := by simp [acc2, base2]
                  rw [this]; simp [List.getD_eq_getElem?_getD]
                change ((((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]) ++ [zNegE]) ++
                  [(((((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]) ++ [zNegE]).getD base2 (.zero (m + 1))).add
                    (((((acc2 ++ [ax1]) ++ [ax2]) ++ [zNeg1]) ++ [zNegE]).getD (base2 + 4) (.zero (m + 1)))] = _
                rw [h4, h5]; simp [List.append_assoc]
              rw [hrun5]
              have hidx5 : acc2.length + tail5.length - 1 = acc2.length + 4 := by dsimp only [tail5]; simp
              rw [hidx5, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              have : acc2.length + 4 - acc2.length = 4 := by omega
              rw [this]; dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              refine cpLineq_ext (fun v => ?_) ?_
              · dsimp only [CPLineq.add, zNegE, CPLineq.scale, zNeg1]; rw [hdiv_c v]; omega
              · dsimp only [CPLineq.add, zNegE, CPLineq.scale, zNeg1, excess]; omega
            let ss_all : List (QCPStep (m + 1)) := [.axiomIneq I] ++ ss_adj ++ [.div M idx1] ++ tail5
            refine ⟨ss_all,
              by intro h; have := congrArg List.length h; dsimp only [ss_all] at this; simp at this,
              ?_, ?_⟩
            · dsimp only [ss_all]
              rw [qcpStepsValid_append, qcpStepsValid_append, qcpStepsValid_append]
              refine ⟨⟨⟨⟨hIF, trivial⟩, hadj.2.1⟩, ?_⟩, ?_⟩
              · rw [qcpRun_append]; exact ⟨hdiv_valid, trivial⟩
              · rw [qcpRun_append, qcpRun_append]; exact htail_val
            · have hrun_all : qcpRun prev ss_all = qcpRun acc2 tail5 := by
                dsimp only [ss_all]; rw [qcpRun_append, qcpRun_append, qcpRun_append]; rfl
              have hidx_all : prev.length + ss_all.length - 1 = acc2.length + tail5.length - 1 := by
                dsimp only [ss_all, acc2, acc1, acc0]; simp [qcpRun_length]; omega
              rw [hrun_all, hidx_all]; exact htail_last
        | succ r ih =>
            intro k hk a prev hfa
            have hklt : k < m + 1 := by omega
            unfold QCPInstance.evalAux at hfa
            simp only [hklt, ↓reduceDIte] at hfa
            cases hq : F.quant ⟨k, hklt⟩ with
            | exist =>
                rw [hq] at hfa
                have hfb := Bool.or_eq_false_iff.mp hfa
                obtain ⟨ss0, hne0, hval0, hlast0⟩ := ih (k + 1) (by omega) (updateAssign a ⟨k, hklt⟩ false) prev hfb.1
                let acc0 := qcpRun prev ss0
                obtain ⟨ss1, hne1, hval1, hlast1⟩ := ih (k + 1) (by omega) (updateAssign a ⟨k, hklt⟩ true) acc0 hfb.2
                let acc1 := qcpRun acc0 ss1
                let i0 := prev.length + ss0.length - 1
                let i1 := acc0.length + ss1.length - 1
                have hi0_lt : i0 < acc1.length := by
                  have hpos0 := List.length_pos_of_ne_nil hne0
                  dsimp only [i0, acc1, acc0]; rw [qcpRun_length, qcpRun_length]; omega
                have hi1_lt : i1 < acc1.length := by
                  have hpos1 := List.length_pos_of_ne_nil hne1
                  have hlen1 : acc1.length = acc0.length + ss1.length := qcpRun_length acc0 ss1
                  dsimp only [i1]; omega
                have hget0 : acc1.getD i0 (.zero (m + 1)) = blockIneq (k + 1) (updateAssign a ⟨k, hklt⟩ false) := by
                  have hlt0 : i0 < acc0.length := by
                    have hpos0 := List.length_pos_of_ne_nil hne0
                    dsimp only [i0, acc0]; rw [qcpRun_length]; omega
                  rw [qcpRun_prefix_getD acc0 ss1 hlt0]; exact hlast0
                have hget1 : acc1.getD i1 (.zero (m + 1)) = blockIneq (k + 1) (updateAssign a ⟨k, hklt⟩ true) := hlast1
                let l_sum := (blockIneq (k + 1) (updateAssign a ⟨k, hklt⟩ false)).add
                  (blockIneq (k + 1) (updateAssign a ⟨k, hklt⟩ true))
                have hsum_c : ∀ v : Fin (m + 1), l_sum.coeffs v = 2 * (blockIneq k a).coeffs v := by
                  intro v; dsimp only [l_sum, CPLineq.add, blockIneq, updateAssign]
                  by_cases hlt : v.val < k
                  · have hlt1 : v.val < k + 1 := by omega
                    have hne : v ≠ ⟨k, hklt⟩ := fun h => by subst h; simp at hlt
                    simp only [hlt, hlt1, hne, ↓reduceIte]; cases a v <;> omega
                  · by_cases heq : v.val = k
                    · have hveq : v = ⟨k, hklt⟩ := Fin.ext heq
                      subst hveq; simp
                    · have hnot1 : ¬ v.val < k + 1 := by omega
                      simp [hlt, hnot1]
                have hsum_r : l_sum.rhs = 1 - 2 * intSum (List.finRange (m + 1))
                    (fun i => if i.val < k ∧ a i = true then (1 : Int) else 0) := by
                  dsimp only [l_sum, CPLineq.add, blockIneq]
                  have hcf : intSum (List.finRange (m + 1))
                      (fun i => if i.val < k + 1 ∧ updateAssign a ⟨k, hklt⟩ false i = true then (1 : Int) else 0) =
                      intSum (List.finRange (m + 1)) (fun i => if i.val < k ∧ a i = true then (1 : Int) else 0) :=
                    intSum_congr fun i _ => by
                      dsimp only [updateAssign]
                      by_cases hik : i = ⟨k, hklt⟩
                      · subst hik; simp
                      · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
                        by_cases hlt : i.val < k
                        · simp [hlt, show i.val < k + 1 by omega, hik]
                        · simp [hlt, show ¬ i.val < k + 1 by omega]
                  have hct : intSum (List.finRange (m + 1))
                      (fun i => if i.val < k + 1 ∧ updateAssign a ⟨k, hklt⟩ true i = true then (1 : Int) else 0) =
                      intSum (List.finRange (m + 1))
                        (fun i => if i.val < k ∧ a i = true then (1 : Int) else 0) + 1 := by
                    have hdiff : intSum (List.finRange (m + 1))
                        (fun i => if i.val < k + 1 ∧ updateAssign a ⟨k, hklt⟩ true i = true then (1 : Int) else 0) -
                        intSum (List.finRange (m + 1))
                          (fun i => if i.val < k ∧ a i = true then (1 : Int) else 0) = 1 := by
                      rw [← intSum_sub]
                      rw [intSum_finRange_single _ ⟨k, hklt⟩]
                      · simp [updateAssign]
                      · intro j hjne
                        have hne : j.val ≠ k := fun h => hjne (Fin.ext h)
                        dsimp only [updateAssign]
                        by_cases hlt : j.val < k
                        · simp [hlt, show j.val < k + 1 by omega, hjne]
                        · simp [hlt, show ¬ j.val < k + 1 by omega]
                    omega
                  rw [hcf, hct]; omega
                let ss_all := ss0 ++ ss1 ++ [.add i0 i1, .div 2 acc1.length]
                refine ⟨ss_all,
                  by intro h; have := congrArg List.length h; dsimp only [ss_all] at this; simp at this,
                  ?_, ?_⟩
                · dsimp only [ss_all]
                  rw [qcpStepsValid_append, qcpStepsValid_append]
                  refine ⟨⟨hval0, hval1⟩, ?_⟩
                  rw [qcpRun_append]
                  change qcpStepsValid true F acc1 [.add i0 i1, .div 2 acc1.length]
                  refine ⟨⟨hi0_lt, hi1_lt⟩, ⟨by simp, by omega, fun v => ?_⟩, trivial⟩
                  have hget_s : (acc1 ++ [(acc1.getD i0 (.zero (m + 1))).add (acc1.getD i1 (.zero (m + 1)))]).getD
                      acc1.length (.zero (m + 1)) = l_sum := by
                    rw [hget0, hget1]; simp [List.getD_eq_getElem?_getD, l_sum]
                  dsimp only [QCPStep.ineq]; rw [hget_s, hsum_c v]; omega
                · have hrun_all : qcpRun prev ss_all = acc1 ++ [l_sum, l_sum.div 2] := by
                    dsimp only [ss_all]; rw [qcpRun_append, qcpRun_append]
                    change qcpRun acc1 [.add i0 i1, .div 2 acc1.length] = _
                    simp only [qcpRun, QCPStep.ineq, hget0, hget1]
                    have hgl : (acc1 ++ [l_sum]).getD acc1.length (.zero (m + 1)) = l_sum := by
                      simp [List.getD_eq_getElem?_getD]
                    change (acc1 ++ [l_sum]) ++ [((acc1 ++ [l_sum]).getD acc1.length (.zero (m + 1))).div 2] = _
                    rw [hgl]; simp [List.append_assoc]
                  have hidx_all : prev.length + ss_all.length - 1 = acc1.length + 1 := by
                    dsimp only [ss_all, acc1, acc0]; simp [qcpRun_length]; omega
                  rw [hrun_all, hidx_all, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
                  have : acc1.length + 1 - acc1.length = 1 := by omega
                  rw [this]; dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
                  refine cpLineq_ext (fun v => ?_) ?_
                  · dsimp only [CPLineq.div]; rw [hsum_c v]; omega
                  · dsimp only [CPLineq.div]; rw [hsum_r]
                    change ceilDiv (1 - ((2 : Nat) : Int) * _) 2 = _
                    rw [ceilDiv_one_sub_mul (by omega : 0 < 2)]; rfl
            | univ =>
                rw [hq] at hfa
                have hex_b : ∃ b : Bool, F.evalAux (k + 1) (updateAssign a ⟨k, hklt⟩ b) = false := by
                  rcases Bool.and_eq_false_iff.mp hfa with hf0 | hf1
                  · exact ⟨false, hf0⟩
                  · exact ⟨true, hf1⟩
                obtain ⟨b, hfb⟩ := hex_b
                obtain ⟨ss0, hne0, hval0, hlast0⟩ := ih (k + 1) (by omega) (updateAssign a ⟨k, hklt⟩ b) prev hfb
                let acc0 := qcpRun prev ss0
                let i0 := prev.length + ss0.length - 1
                have hi0_lt : i0 < acc0.length := by
                  have hpos0 := List.length_pos_of_ne_nil hne0
                  dsimp only [i0, acc0]; rw [qcpRun_length]; omega
                have hred_eq : cpUnivRed (blockIneq (k + 1) (updateAssign a ⟨k, hklt⟩ b)) ⟨k, hklt⟩ =
                    blockIneq k a := by
                  refine cpLineq_ext (fun v => ?_) ?_
                  · dsimp only [cpUnivRed, blockIneq, updateAssign]
                    by_cases hvk : v = ⟨k, hklt⟩
                    · subst hvk; simp
                    · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
                      by_cases hlt : v.val < k
                      · simp [hvk, hlt, show v.val < k + 1 by omega]
                      · simp [hvk, hlt, show ¬ v.val < k + 1 by omega]
                  · dsimp only [cpUnivRed, blockIneq]
                    have hupd_self : updateAssign a ⟨k, hklt⟩ b ⟨k, hklt⟩ = b := by simp [updateAssign]
                    have hsum_b : intSum (List.finRange (m + 1))
                        (fun i => if i.val < k + 1 ∧ updateAssign a ⟨k, hklt⟩ b i = true then (1 : Int) else 0) =
                        intSum (List.finRange (m + 1)) (fun i => if i.val < k ∧ a i = true then (1 : Int) else 0) +
                          if b then 1 else 0 := by
                      have hdiff : intSum (List.finRange (m + 1))
                          (fun i => if i.val < k + 1 ∧ updateAssign a ⟨k, hklt⟩ b i = true then (1 : Int) else 0) -
                          intSum (List.finRange (m + 1)) (fun i => if i.val < k ∧ a i = true then (1 : Int) else 0) =
                          if b then 1 else 0 := by
                        rw [← intSum_sub]
                        rw [intSum_finRange_single _ ⟨k, hklt⟩]
                        · simp only [Nat.lt_succ_self, true_and, hupd_self, Nat.lt_irrefl, false_and, ↓reduceIte]
                          cases b <;> simp
                        · intro j hjne
                          have hne : j.val ≠ k := fun h => hjne (Fin.ext h)
                          have hupd_j : updateAssign a ⟨k, hklt⟩ b j = a j := by simp [updateAssign, hjne]
                          rw [hupd_j]
                          by_cases hlt : j.val < k
                          · simp [hlt, show j.val < k + 1 by omega]
                          · simp [hlt, show ¬ j.val < k + 1 by omega]
                      omega
                    rw [hsum_b]; simp only [Nat.lt_succ_self, ↓reduceIte, hupd_self]
                    cases b
                    · simp
                    · simp; omega
                have hred_val : (QCPStep.univRed i0 ⟨k, hklt⟩).Valid true F acc0 := by
                  refine ⟨hi0_lt, hq, fun x hx hex => ?_, fun _ v hv => ?_⟩
                  · rw [hlast0] at hx; dsimp only [blockIneq] at hx
                    by_cases hlt : x.val < k + 1
                    · by_cases hxk : x.val = k
                      · have : x = ⟨k, hklt⟩ := Fin.ext hxk; subst this; rw [hq] at hex; cases hex
                      · dsimp only; omega
                    · simp [hlt] at hx
                  · rw [hlast0] at hv; dsimp only [blockIneq] at hv
                    by_cases hlt : v.val < k + 1
                    · dsimp only; omega
                    · simp [hlt] at hv
                refine ⟨ss0 ++ [.univRed i0 ⟨k, hklt⟩],
                  by intro h; have := congrArg List.length h; simp at this,
                  (qcpStepsValid_append true F prev ss0 _).mpr ⟨hval0, hred_val, trivial⟩, ?_⟩
                rw [qcpRun_append, List.length_append, List.length_singleton]
                have hidx' : prev.length + (ss0.length + 1) - 1 = acc0.length := by
                  dsimp only [acc0]; rw [qcpRun_length]; omega
                rw [hidx']; dsimp only [qcpRun, QCPStep.ineq, i0]
                rw [hlast0, hred_eq]; simp [acc0, List.getD_eq_getElem?_getD]
      obtain ⟨ss, hne, hval, hlast⟩ := hrec (m + 1) 0 (Nat.zero_add _) (fun _ => false) [] hF
      have hcontra : (blockIneq 0 (fun _ : Fin (m + 1) => false)).isContradiction = true := by
        dsimp only [blockIneq, CPLineq.isContradiction]
        rw [intSum_zero (List.finRange (m + 1)) _ (fun _ _ => by simp)]; simp
      exact ⟨{
        steps := ss
        valid := hval
        nonempty := hne
        last_contra := by
          simp only [List.length_nil, Nat.zero_add] at hlast
          rw [hlast]; exact hcontra }⟩

/-- **BCMS Theorem 6 (Soundness & Completeness of `CP+∀red` and `semCP+∀red`):**
A quantified inequality system `F : QCPInstance n` is false (`F.eval = false`) iff it admits a
`QCPProof F`, iff it admits a `NormalQCPProof F`, iff it admits a `SemQCPProof F`. -/
theorem qcp_sound_and_complete {n : Nat} (F : QCPInstance n) :
    (F.eval = false ↔ Nonempty (QCPProof F)) ∧
    (F.eval = false ↔ Nonempty (NormalQCPProof F)) ∧
    (F.eval = false ↔ Nonempty (SemQCPProof F)) := by
  have hnorm_to_qcp : ∀ π : NormalQCPProof F, QCPProof F := fun π =>
    { steps := π.steps
      valid := by
        have hgen : ∀ (prev : List (CPLineq n)) (ss : List (QCPStep n)),
            qcpStepsValid true F prev ss → qcpStepsValid false F prev ss := by
          intro prev ss; induction ss generalizing prev with
          | nil => intro _; trivial
          | cons s rest ih =>
              rintro ⟨hs, hrest⟩
              refine ⟨?_, ih _ hrest⟩
              cases s with
              | univRed i u => exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h => by cases h⟩
              | _ => exact hs
        exact hgen [] π.steps π.valid
      nonempty := π.nonempty
      last_contra := π.last_contra }
  refine ⟨⟨fun h => (qcp_complete h).map hnorm_to_qcp, fun ⟨π⟩ => qcp_sound π⟩,
    ⟨qcp_complete, fun ⟨π⟩ => qcp_sound (hnorm_to_qcp π)⟩,
    ⟨fun h => (qcp_complete h).map (fun π => qcp_to_semQCP (hnorm_to_qcp π)),
      fun ⟨π⟩ => semQCP_sound π⟩⟩

/-! ### BCMS Corollaries 9 & 21(1): Conditional Superpolynomial Lower Bounds from `⊈ TC⁰` -/

/-- **BCMS Corollary 9 & Corollary 21(1) (`semQCP_and_qcp_conditional_tc0_lb`):**
If a language `L : Word → Bool` is uniquely forced at universal variable `u n` in every winning
round-by-round strategy of `F n : QCPInstance n`, then any polynomial-size, polynomially-weighted
`NormalSemQCPProof` family (and in particular any polynomially-weighted `CP+∀red` family) refuting
`F n` places `L ∈ InTC0`. Contrapositively, `L ∉ InTC0` rules out polynomial-size,
polynomially-weighted `semCP+∀red` and `CP+∀red` refutations of `F n`. -/
theorem semQCP_and_qcp_conditional_tc0_lb (L : Word → Bool) (F : ∀ n : Nat, QCPInstance n)
    (u : ∀ n : Nat, Fin n) (hu : ∀ n, (F n).quant (u n) = .univ)
    (hforce : ∀ (n : Nat) (S : QCPRoundStrategy (F n)), S.falsifies →
      ∀ w ∈ wordsOfLen n, S.resp (u n) (wordAssignment w) = L w)
    (hpoly : ∃ (A k : Nat) (π : ∀ n, NormalSemQCPProof (F n)),
      (∀ n, (π n).size ≤ A * (n + 2) ^ k) ∧
      (∀ n, (extractSemQCPDL (u n) [] (π n).steps).maxAbsCoeff ≤ A * (n + 2) ^ k)) :
    InTC0 L := by
  obtain ⟨A, k, π, hsz, hwt⟩ := hpoly
  choose S hSwin hSC using fun n => semQCP_extracts_tc0_circuit (π n)
  choose C hCwf hCvc hCdep hCgl hCwt hCev using fun n => hSC n (u n) (hu n)
  refine ⟨3, 2 * A + 2, k + 1, C, hCwf, hCvc, hCdep, fun n => ?_, fun n => ?_, fun n w hw => ?_⟩
  · have h1 := hCgl n; have h2 := hsz n
    have hpow : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hlin : n + 1 ≤ (n + 2) ^ (k + 1) := by
      have : n + 2 ≤ (n + 2) ^ (k + 1) := by
        calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
          _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le k))
      omega
    nlinarith
  · have h1 := hCwt n; have h2 := hwt n
    have hpow : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hge1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.pow_pos (by omega)
    have hmax : max 1 (extractSemQCPDL (u n) [] (π n).steps).maxAbsCoeff ≤
        max 1 (A * (n + 2) ^ k) := max_le_max_left 1 h2
    have h3 : max 1 (A * (n + 2) ^ k) ≤ (2 * A + 2) * (n + 2) ^ (k + 1) :=
      max_le (by nlinarith) (by nlinarith)
    exact le_trans h1 (le_trans hmax h3)
  · rw [hCev n w, hforce n (S n) (hSwin n) w hw]

end PNP.BCMS16QBFExtendedCPForallRed
