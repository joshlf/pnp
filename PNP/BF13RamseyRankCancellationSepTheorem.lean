/-
Copyright (c) 2026 Josh Liebow-Feeser.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.BF13CancellationFreeXORCore
import PNP.GKPV12XORCircuitAndChernoffCore
import PNP.GKW21LinearCircuitRigidityCore
import PNP.MorgensternBoundedCoeffLinearLB

/-!
# BF13 Ramsey-Rank Cancellation Separations (`Thm 3–4`, `Prop 2`, `Cor 1–2`, `Thm 9`, & Refutations)

This module mechanizes the asymptotic cancellation-free and monotone `OR` vs. general `XOR`
separations, the Morgenstern determinant bound for Boolean Sylvester–Hadamard matrices, exact
formal refutations of two errors in the printed proof, and a completely self-contained
zero-black-box replacement proof via Avishay Tal's `Remark 1` rank argument plus an exact
closed-form variance Chebyshev bound from Joan Boyar and Magnus Gausdal Find, *"Cancellation-Free
Circuits in Unbounded and Bounded Depth"*, *Theoretical Computer Science* `572`:1–15 (`2015`,
`https://doi.org/10.1016/j.tcs.2014.10.014`; *FCT* `2013`,
`https://doi.org/10.1007/978-3-642-40164-0_17`; `arXiv:1305.3041`):

1. **Section 1 — Morgenstern Lifting (`Thm 3`) & Boolean Sylvester–Hadamard (`Prop 2`):**
   - Lifts any cancellation-free `F2LinearCircuit` into a unit-bounded integer `LinFormCirc` and
     derives `|(intLift M).det| ≤ 2 ^ C.size` from `MorgensternBoundedCoeffLinearLB`.
   - Defines `boolSylvesterHad k`, proves `2 ^ (2 * (2 ^ k - 1)) * (intLift (boolSylvesterHad k)).det ^ 2
     = 2 ^ (k * 2 ^ k)`, derives `C_{CF}(H_n) ≥ ((k - 2) / 2) * n + 1 = Ω(n log n)`, and constructs
     an explicit `O(n)` general `XOR` circuit (`≤ 16 * n`), establishing `ρ(n) = Ω(log n)`.
2. **Section 2 — Printed-Proof Refutations & Inline Kővári–Sós–Turán:**
   - Formally refutes the conditional-independence bias in BF13 `Lemma 2`'s Alice–Bob protocol at
     `m = 2, d = 2, M = [[0, 0], [0, ?]]`: true conditional probability `18 / 76 = 9 / 38` differs
     from the replacement-protocol conditional probability `192 / 688 = 12 / 43`.
   - Formally refutes BF13 `Theorem 4`'s KST density arithmetic (`(7 / 10 : ℚ) ^ 2 < 1 / 2`, so
     `1 - 1 / √2 < 3 / 10`) and proves Kővári–Sós–Turán (`bf13_thm_kst`) inline via double counting.
3. **Section 3 — Sylvester Rank Inequality & Pivot-Row Rank Tail (Tal's `Remark 1`):**
   - Proves `B.rank + C.rank ≤ (B * C).rank + k` over any field, `rank ≥ 2` excludes monochromatic
     submatrices over `ZMod 2`, and the elementary pivot-row bound
     `#{R ∈ 𝔽₂^{k×k} | R.rank ≤ r} ≤ C(k, r) * 2 ^ (k * k - (k - r) ^ 2)`.
4. **Section 4 — Exact Closed-Form `Var(|B * C|)` & Pure-Rational Chebyshev Bound:**
   - Computes the exact expectation `μ = n^2 (1 - 2^{-k}) / 2` and exact closed-form variance
     `Var(|B * C|) = n^2 p(1 - p) + 2 n^2 (n - 1) (1 - 2^{-k}) / (4 · 2^k) ≤ n^2 / 4 + n^3 / (2 · 2^k)`
     over uniform `(B, C) ∈ 𝔽₂^{n×k} × 𝔽₂^{k×n}`, deriving a pure-rational Chebyshev tail bound.
5. **Section 5 — Dense `O(log n)`-Ramsey Factorized Matrices (`Cor 1`) & Separations (`Thm 4`, `Cor 2`, `Thm 9`):**
   - Proves that for every `t ≥ 10` (`n = 2 ^ t, k = 5 * t`), there exist `B, C` whose product
     `A = B * C` is `k`-Ramsey (`A` and `Ā` are `(k - 1)`-free) with `3 * n ^ 2 ≤ 8 * |A|`.
   - Derives `λ(n), ρ(n) = Ω(n / log₂² n)` (`Thm 4`, `Cor 2`), `λ^d(n) = Ω(n / log₂² n)` for every
     `d ≥ 4` (`Thm 9`), and `λ^2(n) = Ω(n / log₂³ n)` (`Thm 9`, depth-2) directly from constructive
     Lupanov and depth-1 bipartite `XORCircuit` composition.
-/

namespace PNP.BF13RamseyRankCancellationSepTheorem

open PNP.GKW21LinearCircuitRigidityCore
open PNP.GKPV12XORCircuitAndChernoffCore
open PNP.MorgensternBoundedCoeffLinearLB
open PNP.BF13CancellationFreeXORCore

/-! ## Section 1: Morgenstern Lifting (`Thm 3`) & Boolean Sylvester–Hadamard (`Prop 2`) -/

/-- Canonical `{0, 1}` integer lift of a `ZMod 2` matrix. -/
def intLift {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Matrix (Fin m) (Fin n) Int :=
  Matrix.of fun i j => if M i j = 1 then 1 else 0

private def cfGateToLinGate (g : F2LinGate) : LinFormGate Int :=
  let α : Int := if g.lhs = 0 then 0 else 1
  let β : Int := if g.rhs = 0 then 0 else 1
  let u : Nat := if g.lhs = 0 then 0 else g.lhs - 1
  let v : Nat := if g.rhs = 0 then 0 else g.rhs - 1
  LinFormGate.lin α u β v

private theorem evalWireRowsFrom_append {N : Nat} (rows : List (Fin N → Int))
    (gs₁ gs₂ : List (LinFormGate Int)) :
    evalWireRowsFrom rows (gs₁ ++ gs₂) =
      evalWireRowsFrom (evalWireRowsFrom rows gs₁) gs₂ := by
  simp [evalWireRowsFrom, List.foldl_append]

private theorem evalWireRowsFrom_len {N : Nat} (rows : List (Fin N → Int))
    (gs : List (LinFormGate Int)) :
    (evalWireRowsFrom rows gs).length = rows.length + gs.length := by
  induction gs generalizing rows with
  | nil => simp [evalWireRowsFrom]
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalWireRowsFrom, List.foldl_cons, stepWireRows, List.length_cons]
      change (evalWireRowsFrom _ gs).length = _
      rw [ih, List.length_append, List.length_singleton]; omega

private theorem evalWireRowsFrom_prefix {N : Nat} (rows : List (Fin N → Int))
    (gs : List (LinFormGate Int)) {w : Nat} (hw : w < rows.length) :
    (evalWireRowsFrom rows gs).getD w 0 = rows.getD w 0 := by
  induction gs generalizing rows with
  | nil => rfl
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalWireRowsFrom, List.foldl_cons]
      have hw' : w < (stepWireRows rows (.lin α u β v)).length := by
        simp only [stepWireRows, List.length_append, List.length_singleton]; omega
      change (evalWireRowsFrom _ gs).getD w 0 = _
      rw [ih _ hw']
      simp only [stepWireRows, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

/-- **BF13 Theorem 3 (Morgenstern Determinant Lower Bound for Cancellation-Free Circuits):**
Every well-formed cancellation-free `F2LinearCircuit` computing a square `N × N` matrix `M`
satisfies `|(intLift M).det| ≤ 2 ^ C.size`. -/
theorem bf13_thm3_morgenstern_cf_det_lb {N : Nat} {C : F2LinearCircuit}
    (hwf : C.WellFormed) (hcf : IsCancellationFree C)
    {M : Matrix (Fin N) (Fin N) (ZMod 2)} (hcomp : C.ComputesMatrix M) :
    |(intLift M).det| ≤ (2 : Int) ^ C.size := by
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hdet : (intLift M).det = 1 := by simp [Matrix.det_isEmpty]
    rw [hdet, abs_one]
    exact one_le_pow₀ (by decide)
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hsupp_out : ∀ (o i : Fin N),
      (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
        wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ M o i = 1 := by
    intro o i
    have he := hceval (fun k => if k = i then 1 else 0) o
    have hdot : M.mulVec (fun k => if k = i then 1 else 0) o = M o i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hdot] at he
    have hin : (fun k : Fin C.varCount => if (⟨k.val, hvc ▸ k.isLt⟩ : Fin N) = i
        then (1 : ZMod 2) else 0) =
        (fun k : Fin C.varCount => if k = ⟨i.val, hvc.symm ▸ i.isLt⟩ then 1 else 0) := by
      funext k; simp [Fin.ext_iff]
    dsimp only [F2LinearCircuit.eval] at he
    rw [hin] at he
    simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [F2LinearCircuit.wireVec]
    rw [he]
  by_cases hzero_out : ∃ o : Fin N, C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ = 0
  · rcases hzero_out with ⟨o, ho0⟩
    have hrow0 : ∀ i : Fin N, intLift M o i = 0 := by
      intro i
      simp only [intLift, Matrix.of_apply, ite_eq_right_iff]
      intro h1
      have hm := (hsupp_out o i).mpr h1
      rw [ho0, wireSupp_zero] at hm
      exact absurd hm (Finset.notMem_empty _)
    rw [Matrix.det_eq_zero_of_row_eq_zero o hrow0, abs_zero]
    positivity
  push Not at hzero_out
  let L : LinFormCirc Int N N :=
    { gates := C.gates.map cfGateToLinGate
      outputs := fun o => C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ - 1 }
  have hvalid_from : ∀ (idx : Nat) (gs : List F2LinGate),
      (∀ k (hk : k < gs.length), (gs[k]'hk).lhs < 1 + idx + k ∧ (gs[k]'hk).rhs < 1 + idx + k) →
      0 < idx →
      linFormGatesValidFrom idx (gs.map cfGateToLinGate) = true := by
    intro idx gs
    induction gs generalizing idx with
    | nil => intro _ _; rfl
    | cons g gs ih =>
        intro hwf_g hpos
        simp only [List.map_cons, linFormGatesValidFrom, Bool.and_eq_true]
        refine ⟨?_, ih (idx + 1) (fun k hk => ?_) (by omega)⟩
        · have h0 := hwf_g 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.add_zero] at h0
          simp only [cfGateToLinGate, LinFormGate.valid, Bool.and_eq_true]
          exact ⟨by split_ifs <;> simp <;> omega, by split_ifs <;> simp <;> omega⟩
        · have hk' := hwf_g (k + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hk'
          omega
  have hwfL : L.WellFormed = true := by
    simp only [LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq, true_implies, L]
    refine ⟨hvalid_from N C.gates (fun k hk => by have := hwf.2 k hk; rw [hvc] at this; exact this) hNpos,
      fun o => ?_⟩
    have ho := hwf.1 ⟨o.val, hoc.symm ▸ o.isLt⟩
    have hne := hzero_out o
    rw [hvc] at ho
    rw [List.length_map]; omega
  have hbound : L.AllAsymBounded 1 := by
    intro g hg
    simp only [L, List.mem_map] at hg
    rcases hg with ⟨fg, _, rfl⟩
    dsimp only [cfGateToLinGate, LinFormGate.AsymBounded]
    left; constructor <;> split_ifs <;> decide
  let rows := evalWireRowsFrom (initWireRows Int N) L.gates
  have hrows_spec : ∀ w, 1 ≤ w → w < 1 + N + C.gates.length → ∀ i : Fin N,
      rows.getD (w - 1) 0 i =
        if (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈ wireSupp C w then 1 else 0 := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ihw =>
        intro hw1 hwlt i
        by_cases hin : w < 1 + N
        · have hw' : w - 1 < (initWireRows Int N).length := by simp [initWireRows]; omega
          have hpref := evalWireRowsFrom_prefix (initWireRows Int N) L.gates hw'
          dsimp only [rows]; rw [hpref]
          have hget : (initWireRows Int N).getD (w - 1) 0 i =
              if (⟨w - 1, by omega⟩ : Fin N) = i then 1 else 0 := by
            simp only [initWireRows, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega : w - 1 < ((List.finRange N).map _).length),
              Option.getD_some, List.getElem_map, List.getElem_finRange]
            rfl
          rw [hget]
          let j₀ : Fin C.varCount := ⟨w - 1, by omega⟩
          have hw_eq : w = 1 + j₀.val := by dsimp only [j₀]; omega
          have hwSupp : wireSupp C w = {j₀} := hw_eq.symm ▸ wireSupp_input C j₀
          rw [hwSupp]
          simp only [Finset.mem_singleton, Fin.ext_iff, j₀]
          by_cases he : w - 1 = i.val
          · simp [he]
          · have hne : i.val ≠ w - 1 := fun h => he h.symm
            simp [he, hne]
        · let g : Nat := w - (1 + N)
          have hg : g < C.gates.length := by omega
          have hw_eq : w = 1 + C.varCount + g := by rw [hvc]; omega
          have hfg := hwf.2 g hg; rw [hvc] at hfg
          have htake : L.gates = (C.gates.take g).map cfGateToLinGate ++
              [cfGateToLinGate (C.gates[g]'hg)] ++ (C.gates.drop (g + 1)).map cfGateToLinGate := by
            dsimp only [L]
            rw [← List.map_singleton, ← List.map_append, ← List.map_append]
            congr 1
            have h1 := List.take_append_drop g C.gates
            have h2 : C.gates.drop g = (C.gates[g]'hg) :: C.gates.drop (g + 1) :=
              List.drop_eq_getElem_cons hg
            rw [List.append_assoc, List.singleton_append, ← h2, h1]
          let rPref := evalWireRowsFrom (initWireRows Int N) ((C.gates.take g).map cfGateToLinGate)
          have hrPref_len : rPref.length = N + g := by
            dsimp only [rPref]; rw [evalWireRowsFrom_len]
            simp [initWireRows, Nat.min_eq_left (le_of_lt hg)]
          have hw_idx : w - 1 = rPref.length := by rw [hrPref_len]; omega
          have hstep : rows.getD (w - 1) 0 =
              (stepWireRows rPref (cfGateToLinGate (C.gates[g]'hg))).getD rPref.length 0 := by
            dsimp only [rows]; rw [htake, evalWireRowsFrom_append, evalWireRowsFrom_append]
            have hlt1 : w - 1 < (evalWireRowsFrom rPref [cfGateToLinGate (C.gates[g]'hg)]).length := by
              rw [evalWireRowsFrom_len, List.length_singleton]; omega
            rw [evalWireRowsFrom_prefix _ _ hlt1, hw_idx]
            rfl
          have hget_pref : ∀ u < rPref.length, rPref.getD u 0 = rows.getD u 0 := by
            intro u hu
            dsimp only [rows]; rw [htake, List.append_assoc, evalWireRowsFrom_append]
            exact (evalWireRowsFrom_prefix rPref _ hu).symm
          rw [congrFun hstep i]
          dsimp only [cfGateToLinGate, stepWireRows]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have heval_child : ∀ u < 1 + N + g,
              (if u = 0 then (0 : Int) else 1) *
                rPref.getD (if u = 0 then 0 else u - 1) 0 i =
              if (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈ wireSupp C u then 1 else 0 := by
            intro u hu
            by_cases hu0 : u = 0
            · subst hu0; simp [wireSupp_zero]
            · simp only [hu0, ↓reduceIte, one_mul]
              rw [hget_pref (u - 1) (by rw [hrPref_len]; omega)]
              exact ihw u (by omega) (by omega) (by omega) i
          rw [heval_child _ hfg.1, heval_child _ hfg.2]
          have hwSupp : wireSupp C w =
              wireSupp C (C.gates[g]'hg).lhs ∪ wireSupp C (C.gates[g]'hg).rhs :=
            hw_eq.symm ▸ wireSupp_gate_of_cf hwf hcf hg
          rw [hwSupp]
          have hdisj := hcf g hg
          by_cases hl : (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈ wireSupp C (C.gates[g]'hg).lhs
          · have hr : (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∉ wireSupp C (C.gates[g]'hg).rhs :=
              Finset.disjoint_left.mp hdisj hl
            simp [Finset.mem_union, hl, hr]
          · by_cases hr : (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈ wireSupp C (C.gates[g]'hg).rhs <;>
              simp [Finset.mem_union, hl, hr]
  have hmat_eq : L.toMatrix = intLift M := by
    ext o i
    simp only [LinFormCirc.toMatrix, Matrix.of_apply, intLift]
    have ho_lt := hwf.1 ⟨o.val, hoc.symm ▸ o.isLt⟩; rw [hvc] at ho_lt
    have ho_pos : 1 ≤ C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ := Nat.pos_of_ne_zero (hzero_out o)
    change rows.getD (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩ - 1) 0 i = _
    rw [hrows_spec _ ho_pos ho_lt i]
    exact if_congr (hsupp_out o i) rfl rfl
  have hmb := morgenstern_det_asym_bound L hwfL 1 le_rfl hbound
  rw [hmat_eq] at hmb
  have hsz : L.size = C.size := by simp [L, LinFormCirc.size, F2LinearCircuit.size]
  rw [hsz] at hmb
  norm_num at hmb
  exact hmb

/-- The `2^k × 2^k` Boolean Sylvester–Hadamard matrix (`1` where `sylvesterHad = 1`, `0` where `-1`). -/
def boolSylvesterHad (k : Nat) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2) :=
  Matrix.of fun i j => if sylvesterHad (R := Int) k i j = 1 then 1 else 0

private theorem sylvesterHad_entry_eq_pm_one (k : Nat) (i j : Fin (2 ^ k)) :
    sylvesterHad (R := Int) k i j = 1 ∨ sylvesterHad (R := Int) k i j = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
      simp only [sylvesterHad, Matrix.of_apply]
      rcases ih ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ with h | h <;>
        rw [h] <;> split_ifs <;> simp

private theorem sylvesterHad_row_zero (k : Nat) (j : Fin (2 ^ k)) :
    sylvesterHad (R := Int) k ⟨0, Nat.pow_pos (by decide)⟩ j = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [sylvesterHad, Matrix.of_apply]
      have hnot : ¬ (2 ^ k ≤ 0 ∧ 2 ^ k ≤ j.val) := by
        have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
      simp only [hnot, ↓reduceIte, one_mul, Nat.zero_mod]
      exact ih ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Exact determinant-squared identity for `intLift (boolSylvesterHad k)` via `E * B_k = H_k`:
`2 ^ (2 * (2 ^ k - 1)) * (intLift (boolSylvesterHad k)).det ^ 2 = 2 ^ (k * 2 ^ k)`. -/
theorem boolSylvesterHad_det_sq (k : Nat) :
    (2 : Int) ^ (2 * (2 ^ k - 1)) * (intLift (boolSylvesterHad k)).det ^ 2 =
      (2 : Int) ^ (k * 2 ^ k) := by
  let B := intLift (boolSylvesterHad k)
  let E : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) Int :=
    Matrix.of fun i j =>
      if i.val = 0 then (if j.val = 0 then 1 else 0)
      else if j.val = 0 then -1
      else if i = j then 2
      else 0
  have hEB : E * B = sylvesterHad (R := Int) k := by
    ext i j
    simp only [Matrix.mul_apply, E, B, intLift, boolSylvesterHad, Matrix.of_apply]
    let z0 : Fin (2 ^ k) := ⟨0, Nat.pow_pos (by decide)⟩
    by_cases hi0 : i.val = 0
    · have hiz : i = z0 := Fin.ext hi0
      rw [Finset.sum_eq_single z0]
      · simp only [↓reduceIte, z0, one_mul, hiz]
        simp only [sylvesterHad_row_zero k j]; decide
      · intro r _ hr
        have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
        simp [hi0, hr0]
      · intro h; exact absurd (Finset.mem_univ z0) h
    · have hiz : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
      rw [← Finset.sum_subset (Finset.subset_univ ({z0, i} : Finset (Fin (2 ^ k))))]
      · rw [Finset.sum_pair hiz.symm]
        simp only [hi0, ↓reduceIte, z0, sylvesterHad_row_zero k j, mul_one]
        rcases sylvesterHad_entry_eq_pm_one k i j with h | h <;> simp only [h] <;> decide
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        push Not at hr
        have hr0 : r.val ≠ 0 := fun h => hr.1 (Fin.ext h)
        have hri : i ≠ r := fun h => hr.2 h.symm
        simp [hi0, hr0, hri]
  have hE_det : E.det = (2 : Int) ^ (2 ^ k - 1) := by
    rw [← Matrix.det_transpose]
    have hut : Matrix.BlockTriangular E.transpose id := by
      intro i j hji
      have hlt : j.val < i.val := hji
      simp only [Matrix.transpose_apply, E, Matrix.of_apply]
      have hne : j ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hi0 : i.val ≠ 0 := by omega
      split_ifs <;> omega
    rw [Matrix.det_of_isUpperTriangular hut]
    let z0 : Fin (2 ^ k) := ⟨0, Nat.pow_pos (by decide)⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
    have hd0 : E.transpose z0 z0 = 1 := by simp [E, z0]
    rw [hd0, one_mul]
    have hrest : ∀ i ∈ Finset.univ.erase z0, E.transpose i i = 2 := by
      intro i hi
      have hne : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ 0 := fun h => hne (Fin.ext (by rw [h]; rfl))
      simp [Matrix.transpose_apply, E, hi0]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hmul_det : (E * B).det ^ 2 = E.det ^ 2 * B.det ^ 2 := by
    rw [Matrix.det_mul, mul_pow]
  rw [hEB, sylvesterHad_det_sq (R := Int) k, hE_det, ← pow_mul, mul_comm (2 ^ k - 1) 2] at hmul_det
  exact hmul_det.symm

/-- **BF13 Proposition 2 (Lower Bound):**
Every well-formed cancellation-free `F2LinearCircuit` computing `boolSylvesterHad k` (`k ≥ 2`)
satisfies `(k - 2) * 2 ^ k + 2 ≤ 2 * C.size` (`C_{CF}(H_n) = Ω(n log n)`). -/
theorem bf13_prop2_hadamard_cf_lb {k : Nat} (hk : 2 ≤ k) {C : F2LinearCircuit}
    (hwf : C.WellFormed) (hcf : IsCancellationFree C)
    (hcomp : C.ComputesMatrix (boolSylvesterHad k)) :
    (k - 2) * 2 ^ k + 2 ≤ 2 * C.size := by
  have hmb := bf13_thm3_morgenstern_cf_det_lb hwf hcf hcomp
  have hsq : (intLift (boolSylvesterHad k)).det ^ 2 ≤ ((2 : Int) ^ C.size) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hmb 2
  have hpow : (2 : Int) ^ (k * 2 ^ k) ≤ (2 : Int) ^ (2 * (2 ^ k - 1) + 2 * C.size) := by
    rw [← boolSylvesterHad_det_sq k, pow_add]
    have hpos : (0 : Int) ≤ (2 : Int) ^ (2 * (2 ^ k - 1)) := by positivity
    calc (2 : Int) ^ (2 * (2 ^ k - 1)) * (intLift (boolSylvesterHad k)).det ^ 2
        ≤ (2 : Int) ^ (2 * (2 ^ k - 1)) * ((2 : Int) ^ C.size) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hpos
      _ = (2 : Int) ^ (2 * (2 ^ k - 1)) * (2 : Int) ^ (2 * C.size) := by
            rw [← pow_mul, mul_comm C.size 2]
  have hexp : k * 2 ^ k ≤ 2 * (2 ^ k - 1) + 2 * C.size := by
    by_contra hlt
    have hgt : 2 * (2 ^ k - 1) + 2 * C.size < k * 2 ^ k := Nat.lt_of_not_le hlt
    have hstrict : (2 : Int) ^ (2 * (2 ^ k - 1) + 2 * C.size) < (2 : Int) ^ (k * 2 ^ k) :=
      pow_lt_pow_right₀ (by norm_num) hgt
    exact not_lt_of_ge hpow hstrict
  have hpos2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hsplit : (k - 2) * 2 ^ k + 2 * 2 ^ k = k * 2 ^ k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  omega

private theorem sylvesterHad_eq_inner_parity (k : Nat) (i j : Fin (2 ^ k)) :
    sylvesterHad (R := Int) k i j =
      if (∑ b : Fin k, if i.val.testBit b.val = true ∧ j.val.testBit b.val = true
          then (1 : ZMod 2) else 0) = 0 then 1 else -1 := by
  induction k with
  | zero => simp [sylvesterHad]
  | succ k ih =>
      simp only [sylvesterHad, Matrix.of_apply]
      let i' : Fin (2 ^ k) := ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let j' : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      rw [ih i' j', Fin.sum_univ_castSucc]
      have hlow : ∀ b : Fin k,
          (i.val.testBit b.val = true ∧ j.val.testBit b.val = true) ↔
          (i'.val.testBit b.val = true ∧ j'.val.testBit b.val = true) := by
        intro b
        simp only [i', j', Nat.testBit_mod_two_pow, b.isLt, decide_true, Bool.true_and]
      have hsum_low : (∑ b : Fin k, if i.val.testBit b.val = true ∧ j.val.testBit b.val = true
            then (1 : ZMod 2) else 0) =
          ∑ b : Fin k, if i'.val.testBit b.val = true ∧ j'.val.testBit b.val = true
            then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun b _ => if_congr (hlow b) rfl rfl
      have htop_bit : ∀ x : Fin (2 ^ (k + 1)), x.val.testBit k = true ↔ 2 ^ k ≤ x.val := by
        intro x
        by_cases h : 2 ^ k ≤ x.val
        · have hx : x.val < 2 ^ k + 2 ^ k := by
            have hlt := x.isLt; have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
            omega
          have hy : x.val - 2 ^ k < 2 ^ k := by omega
          have ht : x.val.testBit k = true := by
            rw [show x.val = 2 ^ k + (x.val - 2 ^ k) by omega, Nat.testBit_two_pow_add_eq,
              Nat.testBit_lt_two_pow hy]; rfl
          simp [h, ht]
        · have hlt : x.val < 2 ^ k := Nat.lt_of_not_le h
          simp [h, Nat.testBit_lt_two_pow hlt]
      simp only [Fin.val_castSucc, Fin.val_last, hsum_low, htop_bit]
      set S := ∑ b : Fin k, if i'.val.testBit b.val = true ∧ j'.val.testBit b.val = true
        then (1 : ZMod 2) else 0
      rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one S with hS | hS <;>
        by_cases htop : 2 ^ k ≤ i.val ∧ 2 ^ k ≤ j.val <;> simp [hS, htop]

/-- **BF13 Proposition 2 (Matching `O(n)` General `XOR` Upper Bound & `Ω(log n)` Separation):**
For every `k ≥ 2`, `boolSylvesterHad k` has `ZMod 2` rank `≤ k + 1` and admits a well-formed
general `XOR` circuit of size `≤ 16 * 2 ^ k`, while every cancellation-free circuit requires
`2 * C.size ≥ (k - 2) * 2 ^ k + 2`. -/
theorem bf13_prop2_hadamard_xor_ub {k : Nat} (hk : 2 ≤ k) :
    ∃ C : F2LinearCircuit, C.WellFormed ∧ C.size ≤ 16 * 2 ^ k ∧
      C.ComputesMatrix (boolSylvesterHad k) := by
  let U : Matrix (Fin (2 ^ k)) (Fin (k + 1)) (ZMod 2) :=
    Matrix.of fun i r =>
      if h : r.val = 0 then 1
      else if i.val.testBit (r.val - 1) = true then 1 else 0
  let V : Matrix (Fin (k + 1)) (Fin (2 ^ k)) (ZMod 2) :=
    Matrix.of fun r j =>
      if h : r.val = 0 then 1
      else if j.val.testBit (r.val - 1) = true then 1 else 0
  have hUV : U * V = boolSylvesterHad k := by
    ext i j
    simp only [Matrix.mul_apply, boolSylvesterHad, Matrix.of_apply, sylvesterHad_eq_inner_parity]
    rw [Fin.sum_univ_succ]
    have h0 : U i 0 * V 0 j = 1 := by simp [U, V]
    rw [h0]
    have hrest : (∑ r : Fin k, U i r.succ * V r.succ j) =
        ∑ b : Fin k, if i.val.testBit b.val = true ∧ j.val.testBit b.val = true
          then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl; intro b _
      simp only [U, V, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel]
      by_cases hi : i.val.testBit b.val = true <;> by_cases hj : j.val.testBit b.val = true <;>
        simp [hi, hj]
    rw [hrest]
    set S := ∑ b : Fin k, if i.val.testBit b.val = true ∧ j.val.testBit b.val = true
      then (1 : ZMod 2) else 0
    rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one S with hS | hS <;> rw [hS] <;> decide
  let b := k / 2
  have hb : 1 ≤ b := by dsimp only [b]; omega
  let q := (k + 1 + b - 1) / b
  have hq_le4 : q ≤ 4 := by
    dsimp only [q, b]
    by_cases hk4 : k < 4
    · interval_cases k <;> decide
    · have hnum : k + 1 + k / 2 - 1 < 5 * (k / 2) := by omega
      have hdiv : (k + 1 + k / 2 - 1) / (k / 2) < 5 := Nat.div_lt_of_lt_mul (by linarith)
      omega
  have hb2b_le : b * 2 ^ b ≤ 2 ^ k := by
    have hb_le_kb : b ≤ k - b := by dsimp only [b]; omega
    have h1 : b ≤ 2 ^ b := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ b ≤ 2 ^ (k - b) := Nat.pow_le_pow_right (by decide) hb_le_kb
    calc b * 2 ^ b ≤ 2 ^ (k - b) * 2 ^ b := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = 2 ^ (k - b + b) := (Nat.pow_add 2 (k - b) b).symm
      _ = 2 ^ k := by congr 1; omega
  have h2b_le : 2 ^ b ≤ 2 ^ k :=
    (Nat.le_mul_of_pos_left (2 ^ b) (by omega : 0 < b)).trans hb2b_le
  rcases bf13_lupanov_col_cf hb U with ⟨CU, hwfU, _, hszU, hcompU⟩
  rcases bf13_lupanov_row_cf hb V with ⟨CV, hwfV, _, hszV, hcompV⟩
  rcases compF2Linear_computesMatrix hwfV hwfU hcompV hcompU with ⟨C, hwfC, hszC, hcompC⟩
  refine ⟨C, hwfC, ?_, hUV ▸ hcompC⟩
  rw [hszC]
  have h1 : CU.size ≤ 8 * 2 ^ k := by
    have ha : q * 2 ^ b ≤ 4 * 2 ^ k := Nat.mul_le_mul hq_le4 h2b_le
    have hc : 2 ^ k * q ≤ 4 * 2 ^ k := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq_le4
    dsimp only [q] at ha hc; omega
  have h2 : CV.size ≤ 8 * 2 ^ k := by
    have ha : q * (2 ^ k + b * 2 ^ b) ≤ 4 * (2 ^ k + 2 ^ k) :=
      Nat.mul_le_mul hq_le4 (Nat.add_le_add_left hb2b_le _)
    dsimp only [q] at ha; omega
  omega

/-! ## Section 2: Printed-Proof Refutations (`Lemma 2` Bias, `Thm 4` KST) & Inline KST -/

private def dot2Bool (u v : Fin 4) : Bool :=
  (((u.val % 2) * (v.val % 2) + (u.val / 2) * (v.val / 2)) % 2 == 1)

/-- Number of inner pairs `(b₁, c₁) ∈ 𝔽₂² × 𝔽₂²` consistent with outer `(b₀, c₀)` for `M = [[0,0],[0,?]]`. -/
def lem2ConsistentCount (b0 c0 : Fin 4) : Nat :=
  if dot2Bool b0 c0 = false then
    (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      dot2Bool b0 p.2 = false ∧ dot2Bool p.1 c0 = false).card
  else 0

/-- Number of consistent inner pairs `(b₁, c₁)` achieving `M₁₁ = b₁ · c₁ = 1`. -/
def lem2ConsistentOneCount (b0 c0 : Fin 4) : Nat :=
  if dot2Bool b0 c0 = false then
    (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      dot2Bool b0 p.2 = false ∧ dot2Bool p.1 c0 = false ∧ dot2Bool p.1 p.2 = true).card
  else 0

/-- **Refutation of BF13 `Lemma 2` Replacement-Protocol Independence Assumption (`9/38 ≠ 12/43`):**
For `m = 2, d = 2, M = [[0, 0], [0, ?]]`:
- The true uniform conditional probability `Pr[M₁₁ = 1 | M₀₀ = M₀₁ = M₁₀ = 0]` is `18 / 76 = 9 / 38`.
- The Alice–Bob row/column-replacement protocol samples `(B, C)` conditionally uniform (weighting
  outer `(b₀, c₀)` by `N(b₀, c₀)`) and then independently samples `(x, y)` conditioned on consistency
  (adding a second factor `N(b₀, c₀)`), giving conditional probability `192 / 688 = 12 / 43 ≠ 9 / 38`. -/
theorem bf13_lem2_bias_refutation :
    (∑ p : Fin 4 × Fin 4, lem2ConsistentOneCount p.1 p.2) = 18 ∧
    (∑ p : Fin 4 × Fin 4, lem2ConsistentCount p.1 p.2) = 76 ∧
    (∑ p : Fin 4 × Fin 4, lem2ConsistentCount p.1 p.2 * lem2ConsistentOneCount p.1 p.2) = 192 ∧
    (∑ p : Fin 4 × Fin 4, lem2ConsistentCount p.1 p.2 * lem2ConsistentCount p.1 p.2) = 688 ∧
    ((18 : Rat) / 76 = 9 / 38) ∧
    ((192 : Rat) / 688 = 12 / 43) ∧
    ((9 : Rat) / 38 ≠ 12 / 43) := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- **Refutation of BF13 `Theorem 4` KST Density Arithmetic:**
Kővári–Sós–Turán bounds the zero-count `|Ā|` by `(1 / √2 + o(1)) n^2`, leaving only
`(1 - 1 / √2 - o(1)) n^2` ones; since `(7 / 10)^2 = 49 / 100 < 1 / 2`, we have `1 / √2 > 7 / 10`,
so `1 - 1 / √2 < 3 / 10`, contradicting the printed claim that `|A| > 0.3 n^2` follows from KST alone. -/
theorem bf13_thm4_l453_refutation :
    ((7 : Rat) / 10) ^ 2 < 1 / 2 ∧ (1 - (7 : Rat) / 10 = 3 / 10) := by
  norm_num

private theorem sum_pow_le_card_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → Nat)
    {a : Nat} (ha : 1 ≤ a) :
    (∑ i ∈ s, f i) ^ a ≤ s.card ^ (a - 1) * ∑ i ∈ s, (f i) ^ a := by
  have hstep : ∀ k : Nat, (∑ i ∈ s, f i) * (∑ i ∈ s, (f i) ^ k) ≤
      s.card * ∑ i ∈ s, (f i) ^ (k + 1) := by
    intro k
    have hdiff : ∀ i j : ι, f i * (f j) ^ k + f j * (f i) ^ k ≤
        f i * (f i) ^ k + f j * (f j) ^ k := by
      intro i j
      rcases le_total (f i) (f j) with hle | hle
      · have hpk : (f i) ^ k ≤ (f j) ^ k := Nat.pow_le_pow_left hle k
        have heq : f j * (f j) ^ k + f i * (f i) ^ k =
            f i * (f j) ^ k + f j * (f i) ^ k + (f j - f i) * ((f j) ^ k - (f i) ^ k) := by
          zify [hle, hpk]; ring
        omega
      · have hpk : (f j) ^ k ≤ (f i) ^ k := Nat.pow_le_pow_left hle k
        have heq : f i * (f i) ^ k + f j * (f j) ^ k =
            f i * (f j) ^ k + f j * (f i) ^ k + (f i - f j) * ((f i) ^ k - (f j) ^ k) := by
          zify [hle, hpk]; ring
        omega
    have h2 : 2 * ((∑ i ∈ s, f i) * (∑ j ∈ s, (f j) ^ k)) ≤
        2 * (s.card * ∑ i ∈ s, (f i) ^ (k + 1)) := by
      have hl : 2 * ((∑ i ∈ s, f i) * (∑ j ∈ s, (f j) ^ k)) =
          ∑ i ∈ s, ∑ j ∈ s, (f i * (f j) ^ k + f j * (f i) ^ k) := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : (∑ i ∈ s, ∑ j ∈ s, f i * (f j) ^ k) = (∑ i ∈ s, f i) * (∑ j ∈ s, (f j) ^ k) :=
          (Finset.sum_mul_sum s s f (fun j => (f j) ^ k)).symm
        have h2' : (∑ i ∈ s, ∑ j ∈ s, f j * (f i) ^ k) = (∑ i ∈ s, f i) * (∑ j ∈ s, (f j) ^ k) := by
          rw [Finset.sum_comm]; exact h1
        rw [h1, h2']; ring
      have hr : 2 * (s.card * ∑ i ∈ s, (f i) ^ (k + 1)) =
          ∑ i ∈ s, ∑ j ∈ s, (f i * (f i) ^ k + f j * (f j) ^ k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
          pow_succ']
        ring
      rw [hl, hr]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdiff i j
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      calc (∑ i ∈ s, f i) ^ (m + 1) * (∑ i ∈ s, f i)
          ≤ (s.card ^ m * ∑ i ∈ s, (f i) ^ (m + 1)) * (∑ i ∈ s, f i) :=
              Nat.mul_le_mul_right _ ih
        _ = s.card ^ m * ((∑ i ∈ s, f i) * (∑ i ∈ s, (f i) ^ (m + 1))) := by ring
        _ ≤ s.card ^ m * (s.card * ∑ i ∈ s, (f i) ^ (m + 2)) :=
              Nat.mul_le_mul_left _ (hstep (m + 1))
        _ = s.card ^ m * s.card * ∑ i ∈ s, (f i) ^ (m + 2) := by ring

private theorem sub_pow_le_descFactorial (d a : Nat) :
    (d - (a - 1)) ^ a ≤ Nat.descFactorial d a := by
  induction a with
  | zero => simp
  | succ a _ =>
      have haux : ∀ k ≤ a + 1, (d - a) ^ k ≤ Nat.descFactorial d k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [pow_succ', Nat.descFactorial_succ]
            exact Nat.mul_le_mul (by omega) (ihk (by omega))
      simpa using haux (a + 1) (le_refl _)

/-- **Inline Kővári–Sós–Turán Theorem (`bf13_thm_kst`, Exact Integer Form):**
Every `(a - 1)`-free `n × n` Boolean matrix `A` (`a ≥ 2`, i.e., no `a × a` all-`1` submatrix)
satisfies `(matWeight A - (a - 1) * n) ^ a ≤ (a - 1) * n ^ (2 * a - 1)`. -/
theorem bf13_thm_kst {n a : Nat} (ha : 2 ≤ a) {A : Matrix (Fin n) (Fin n) Bool}
    (hfree : IsKFree A (a - 1)) :
    (matWeight A - (a - 1) * n) ^ a ≤ (a - 1) * n ^ (2 * a - 1) := by
  let rowOnes (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => A i j = true
  let d (i : Fin n) : Nat := (rowOnes i).card
  have hsum_d : ∑ i : Fin n, d i = matWeight A := by
    rw [matWeight, Finset.card_filter, Fintype.sum_prod_type]
    simp only [d, rowOnes, Finset.card_filter]
  -- Double counting `a`-element subsets of rows: each `S` (`|S| = a`) appears in `≤ a - 1` rows.
  have hcol_cap : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      (Finset.univ.filter fun i : Fin n => S ⊆ rowOnes i).card ≤ a - 1 := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    by_contra hgt
    have hge : a ≤ (Finset.univ.filter fun i : Fin n => S ⊆ rowOnes i).card := by omega
    rcases Finset.exists_subset_card_eq hge with ⟨I, hI_sub, hI_card⟩
    exact hfree ⟨I, S, by omega, by omega, fun i hi j hj => by
      have hi_f := (Finset.mem_filter.mp (hI_sub hi)).2
      exact (Finset.mem_filter.mp (hi_f hj)).2⟩
  have hdouble : (∑ i : Fin n, Nat.choose (d i) a) ≤ (a - 1) * Nat.choose n a := by
    have hlhs : ∑ i : Fin n, Nat.choose (d i) a =
        ∑ i : Fin n, ((rowOnes i).powersetCard a).card := by
      exact Finset.sum_congr rfl fun i _ => (Finset.card_powersetCard a (rowOnes i)).symm
    have hswap : (∑ i : Fin n, ((rowOnes i).powersetCard a).card) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (Finset.univ.filter fun i : Fin n => S ⊆ rowOnes i).card := by
      have h1 : ∀ i : Fin n, ((rowOnes i).powersetCard a).card =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            if S ⊆ rowOnes i then 1 else 0 := by
        intro i
        rw [← Finset.card_filter]
        congr 1; ext S; simp [Finset.mem_powersetCard, and_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => by rw [Finset.card_filter]
    rw [hlhs, hswap]
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            (Finset.univ.filter fun i : Fin n => S ⊆ rowOnes i).card
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (a - 1) :=
            Finset.sum_le_sum fun S hS => hcol_cap S hS
      _ = (a - 1) * Nat.choose n a := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Nat.mul_comm]
  have hsum_sub : matWeight A - (a - 1) * n ≤ ∑ i : Fin n, (d i - (a - 1)) := by
    have h1 : ∑ i : Fin n, d i ≤ (∑ i : Fin n, (d i - (a - 1))) + (a - 1) * n := by
      have h2 : ∑ i : Fin n, d i ≤ ∑ i : Fin n, ((d i - (a - 1)) + (a - 1)) :=
        Finset.sum_le_sum fun i _ => by omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_comm] at h2
      exact h2
    rw [hsum_d] at h1; omega
  have hpow_sum : (∑ i : Fin n, (d i - (a - 1)) ^ a) ≤ (a - 1) * n ^ a := by
    calc ∑ i : Fin n, (d i - (a - 1)) ^ a
        ≤ ∑ i : Fin n, Nat.descFactorial (d i) a :=
            Finset.sum_le_sum fun i _ => sub_pow_le_descFactorial (d i) a
      _ = ∑ i : Fin n, a.factorial * Nat.choose (d i) a := by
            exact Finset.sum_congr rfl fun i _ => by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = a.factorial * ∑ i : Fin n, Nat.choose (d i) a := (Finset.mul_sum _ _ _).symm
      _ ≤ a.factorial * ((a - 1) * Nat.choose n a) := Nat.mul_le_mul_left _ hdouble
      _ = (a - 1) * Nat.descFactorial n a := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (a - 1) * n ^ a := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n a)
  calc (matWeight A - (a - 1) * n) ^ a
      ≤ (∑ i : Fin n, (d i - (a - 1))) ^ a := Nat.pow_le_pow_left hsum_sub a
    _ ≤ (Finset.univ : Finset (Fin n)).card ^ (a - 1) * ∑ i : Fin n, (d i - (a - 1)) ^ a :=
          sum_pow_le_card_mul_sum_pow Finset.univ (fun i => d i - (a - 1)) (by omega)
    _ = n ^ (a - 1) * ∑ i : Fin n, (d i - (a - 1)) ^ a := by simp
    _ ≤ n ^ (a - 1) * ((a - 1) * n ^ a) := Nat.mul_le_mul_left _ hpow_sum
    _ = (a - 1) * (n ^ (a - 1) * n ^ a) := by ring
    _ = (a - 1) * n ^ (2 * a - 1) := by
          rw [← pow_add]; congr 2; omega

/-! ## Section 3: Sylvester's Rank Inequality & Pivot-Row Rank Tail (Tal's `Remark 1`) -/

/-- **Sylvester's Rank Inequality (`bf13_sylvester_rank_ineq`):**
Over any field `F`, `B.rank + C.rank ≤ (B * C).rank + k` for `B : m × k` and `C : k × n`. -/
theorem bf13_sylvester_rank_ineq {F : Type*} [Field F] {m k n : Nat}
    (B : Matrix (Fin m) (Fin k) F) (C : Matrix (Fin k) (Fin n) F) :
    B.rank + C.rank ≤ (B * C).rank + k := by
  let f := B.mulVecLin
  let g := C.mulVecLin
  let W := LinearMap.range g
  let h := f.domRestrict W
  have hrange_eq : LinearMap.range h = LinearMap.range (B * C).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, h, f, g, W, LinearMap.domRestrict_apply,
      Matrix.mulVecLin_mul, LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨w, x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨C.mulVecLin x, x, rfl⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker h
  rw [hrange_eq] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank F (Fin k → F) = k := by
    rw [Module.finrank_pi_fintype]; simp [Module.finrank_self]
  rw [hdom] at h2
  have hker_le : Module.finrank F (LinearMap.ker h) ≤ Module.finrank F (LinearMap.ker f) := by
    let emb : LinearMap.ker h →ₗ[F] LinearMap.ker f :=
      { toFun := fun x => ⟨x.1.1, by
          have hx := x.2
          simp only [LinearMap.mem_ker, h, LinearMap.domRestrict_apply] at hx ⊢
          exact hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun a c eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f => z.1) eq))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank F (LinearMap.range f) + Module.finrank F W ≤
    Module.finrank F (LinearMap.range (B * C).mulVecLin) + k
  omega

/-- Any matrix over `ZMod 2` with `rank ≥ 2` is neither all-ones nor all-zeros. -/
theorem bf13_rank_ge_two_not_mono {k : Nat} {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hr : 2 ≤ M.rank) :
    (∃ i j : Fin k, M i j = 0) ∧ (∃ i j : Fin k, M i j = 1) := by
  constructor
  · by_contra hall
    push Not at hall
    have hall1 : ∀ i j : Fin k, M i j = 1 := fun i j =>
      (GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (M i j)).resolve_left (hall i j)
    let ones : Fin k → ZMod 2 := fun _ => 1
    have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span (ZMod 2) {ones} := by
      rintro y ⟨x, rfl⟩
      have heq : M.mulVecLin x = (∑ j : Fin k, x j) • ones := by
        funext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          ones, hall1 i, one_mul, mul_one]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ones))
    have hle : M.rank ≤ 1 := by
      calc M.rank = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := rfl
        _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {ones}) :=
            Submodule.finrank_mono hsub
        _ ≤ ({ones} : Finset (Fin k → ZMod 2)).card := by
            simpa using finrank_span_le_card ({ones} : Set (Fin k → ZMod 2))
        _ = 1 := Finset.card_singleton ones
    omega
  · by_contra hall
    push Not at hall
    have hall0 : M = 0 := by
      ext i j; exact (GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (M i j)).resolve_right (hall i j)
    rw [hall0] at hr
    have hr0 : (0 : Matrix (Fin k) (Fin k) (ZMod 2)).rank = 0 := by
      dsimp only [Matrix.rank]
      rw [Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]
    omega

/-- **Elementary Pivot-Column Rank Tail Bound (`bf13_rank_le_card_bound`):**
For `r ≤ k`, the number of `k × k` matrices over `ZMod 2` of rank `≤ r` is at most
`Nat.choose k r * 2 ^ (k * k - (k - r) ^ 2)`. -/
theorem bf13_rank_le_card_bound {k r : Nat} (hr : r ≤ k) :
    (Finset.univ.filter fun R : Matrix (Fin k) (Fin k) (ZMod 2) => R.rank ≤ r).card ≤
      Nat.choose k r * 2 ^ (k * k - (k - r) ^ 2) := by
  classical
  let colOf (R : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k) : Fin k → ZMod 2 := fun i => R i j
  let goodFor (S : Finset (Fin k)) : Finset (Matrix (Fin k) (Fin k) (ZMod 2)) :=
    Finset.univ.filter fun R => ∀ j : Fin k,
      colOf R j ∈ Submodule.span (ZMod 2) (colOf R '' (S : Set (Fin k)))
  have hsub : (Finset.univ.filter fun R : Matrix (Fin k) (Fin k) (ZMod 2) => R.rank ≤ r) ⊆
      ((Finset.univ : Finset (Fin k)).powersetCard r).biUnion goodFor := by
    intro R hR
    have hRk : R.rank ≤ r := (Finset.mem_filter.mp hR).2
    have hrange_span : LinearMap.range R.mulVecLin =
        Submodule.span (ZMod 2) (Set.range (colOf R)) := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        have heq : R.mulVecLin x = ∑ j : Fin k, x j • colOf R j := by
          funext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, colOf]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [heq]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨fun c => if c = j then 1 else 0, ?_⟩
        funext i
        simp [Matrix.mulVec, dotProduct, colOf]
    rcases exists_linearIndependent (ZMod 2) (Set.range (colOf R)) with ⟨B, hB_sub, hB_span, hB_li⟩
    have hB_fin : B.Finite := Set.toFinite B
    have hB_card_le : hB_fin.toFinset.card ≤ r := by
      have hle_rank : hB_fin.toFinset.card ≤ R.rank := by
        have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) B) = hB_fin.toFinset.card := by
          rw [finrank_span_set_eq_card hB_li]
          congr 1; ext x; simp
        rw [← h1, hB_span, ← hrange_span]; rfl
      exact hle_rank.trans hRk
    -- Pull back each vector in `B` to a column index in `Fin k`.
    let pickCol : hB_fin.toFinset → Fin k := fun v =>
      Classical.choose (hB_sub ((Set.Finite.mem_toFinset hB_fin).mp v.2))
    let S0 : Finset (Fin k) := Finset.univ.image pickCol
    have hS0_card : S0.card ≤ r := by
      calc S0.card ≤ (Finset.univ : Finset hB_fin.toFinset).card := Finset.card_image_le
        _ = hB_fin.toFinset.card := by simp
        _ ≤ r := hB_card_le
    have hS0_span : ∀ j : Fin k, colOf R j ∈ Submodule.span (ZMod 2) (colOf R '' (S0 : Set (Fin k))) := by
      intro j
      have hmem : colOf R j ∈ Submodule.span (ZMod 2) B := by
        rw [hB_span]; exact Submodule.subset_span ⟨j, rfl⟩
      refine Submodule.span_mono ?_ hmem
      intro v hv
      have hv' : v ∈ hB_fin.toFinset := (Set.Finite.mem_toFinset hB_fin).mpr hv
      refine ⟨pickCol ⟨v, hv'⟩, Finset.mem_image.mpr ⟨⟨v, hv'⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      exact Classical.choose_spec (hB_sub hv)
    -- Extend `S0` (`|S0| ≤ r`) to `S` (`|S| = r`).
    have hrem : r - S0.card ≤ (Finset.univ \ S0).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hrem with ⟨T, hT_sub, hT_card⟩
    let S := S0 ∪ T
    have hdisj : Disjoint S0 T :=
      Finset.disjoint_left.mpr fun x hxS hxT => (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxS
    have hS_card : S.card = r := by
      rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
    simp only [goodFor, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    exact Submodule.span_mono (Set.image_mono (Finset.subset_union_left : S0 ⊆ S)) (hS0_span j)
  have hgood_card : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      (goodFor S).card ≤ 2 ^ (k * k - (k - r) ^ 2) := by
    intro S hS
    have hSc : S.card = r := (Finset.mem_powersetCard.mp hS).2
    let projS (R : Matrix (Fin k) (Fin k) (ZMod 2)) : S → (Fin k → ZMod 2) :=
      fun s => colOf R s.1
    let fiber (f : S → (Fin k → ZMod 2)) : Finset (Matrix (Fin k) (Fin k) (ZMod 2)) :=
      (goodFor S).filter fun R => projS R = f
    have hpart : (goodFor S).card = ∑ f : S → (Fin k → ZMod 2), (fiber f).card := by
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hfib_le : ∀ f : S → (Fin k → ZMod 2), (fiber f).card ≤ 2 ^ (r * (k - r)) := by
      intro f
      let W := Submodule.span (ZMod 2) (Set.range f)
      have hW_card : Fintype.card W ≤ 2 ^ r := by
        let lin : (S → ZMod 2) → W := fun c =>
          ⟨∑ s : S, c s • f s,
           Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)⟩
        have hsurj : Function.Surjective lin := by
          rintro ⟨y, hy⟩
          rw [Submodule.mem_span_range_iff_exists_fun] at hy
          rcases hy with ⟨c, hc⟩
          exact ⟨c, Subtype.ext hc⟩
        have hle := Fintype.card_le_of_surjective lin hsurj
        simpa [Fintype.card_fun, ZMod.card, hSc] using hle
      let restMap : fiber f → ({ j : Fin k // j ∉ S } → W) := fun R j =>
        ⟨colOf R.1 j.1, by
          have hR := Finset.mem_filter.mp R.2
          have hg := (Finset.mem_filter.mp hR.1).2 j.1
          have himg : colOf R.1 '' (S : Set (Fin k)) = Set.range f := by
            ext v; constructor
            · rintro ⟨s, hs, rfl⟩
              exact ⟨⟨s, hs⟩, (congrFun hR.2 ⟨s, hs⟩).symm⟩
            · rintro ⟨s, rfl⟩
              exact ⟨s.1, s.2, congrFun hR.2 s⟩
          rwa [himg] at hg⟩
      have hrest_inj : Function.Injective restMap := by
        intro R₁ R₂ heq
        apply Subtype.ext; ext i j
        by_cases hj : j ∈ S
        · have h1 := congrFun (Finset.mem_filter.mp R₁.2).2 ⟨j, hj⟩
          have h2 := congrFun (Finset.mem_filter.mp R₂.2).2 ⟨j, hj⟩
          exact congrFun (h1.trans h2.symm) i
        · have h1 := congrFun heq ⟨j, hj⟩
          exact congrFun (congrArg Subtype.val h1) i
      have hcard_le := Fintype.card_le_of_injective restMap hrest_inj
      rw [Fintype.card_coe, Fintype.card_fun] at hcard_le
      have hcompl : Fintype.card { j : Fin k // j ∉ S } = k - r := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hSc]
      rw [hcompl] at hcard_le
      calc (fiber f).card ≤ (Fintype.card W) ^ (k - r) := hcard_le
        _ ≤ (2 ^ r) ^ (k - r) := Nat.pow_le_pow_left hW_card _
        _ = 2 ^ (r * (k - r)) := (pow_mul 2 r (k - r)).symm
    have hexp_eq : k * r + r * (k - r) = k * k - (k - r) ^ 2 := by
      have hkr_le : (k - r) ^ 2 ≤ k * k := by nlinarith [Nat.sub_le k r]
      zify [hr, hkr_le]; ring
    calc (goodFor S).card
        = ∑ f : S → (Fin k → ZMod 2), (fiber f).card := hpart
      _ ≤ ∑ _f : S → (Fin k → ZMod 2), 2 ^ (r * (k - r)) := Finset.sum_le_sum fun f _ => hfib_le f
      _ = Fintype.card (S → (Fin k → ZMod 2)) * 2 ^ (r * (k - r)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 ^ (k * r) * 2 ^ (r * (k - r)) := by
            simp [ZMod.card, hSc, pow_mul]
      _ = 2 ^ (k * k - (k - r) ^ 2) := by rw [← pow_add, hexp_eq]
  calc (Finset.univ.filter fun R : Matrix (Fin k) (Fin k) (ZMod 2) => R.rank ≤ r).card
      ≤ (((Finset.univ : Finset (Fin k)).powersetCard r).biUnion goodFor).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, (goodFor S).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, 2 ^ (k * k - (k - r) ^ 2) :=
          Finset.sum_le_sum hgood_card
    _ = Nat.choose k r * 2 ^ (k * k - (k - r) ^ 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-! ## Section 4: Exact Closed-Form `Var(|B * C|)` & Pure-Rational Chebyshev Bound -/

/-- Exact Hamming weight (`1`-entry count) of a `ZMod 2` matrix. -/
def matWeightZ2 {m n : Nat} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Nat :=
  matWeight (z2MatToBool A)

private theorem matWeightZ2_eq_sum {m n : Nat} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (matWeightZ2 A : Rat) = ∑ i : Fin m, ∑ j : Fin n, if A i j = 1 then (1 : Rat) else 0 := by
  rw [matWeightZ2, matWeight, Finset.card_filter, Fintype.sum_prod_type]
  simp [z2MatToBool, z2ToBool_eq_true_iff]

private theorem sum_dot_one_fixed_u {k : Nat} (u : Fin k → ZMod 2) :
    2 * (∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0) =
      if u = 0 then 0 else (2 : Rat) ^ k := by
  by_cases hu : u = 0
  · subst hu; simp [dotProduct]
  · simp only [hu, ↓reduceIte]
    have hex : ∃ p : Fin k, u p = 1 := by
      by_contra hno; push Not at hno
      exact hu (funext fun p =>
        (GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (u p)).resolve_right (hno p))
    rcases hex with ⟨p, hp⟩
    let flip : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
      { toFun := fun v => Function.update v p (v p + 1)
        invFun := fun v => Function.update v p (v p + 1)
        left_inv := fun v => by
          funext r; by_cases hr : r = p
          · subst hr; simp only [Function.update_self]
            rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (v r) with h | h <;> rw [h] <;> decide
          · simp [hr]
        right_inv := fun v => by
          funext r; by_cases hr : r = p
          · subst hr; simp only [Function.update_self]
            rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (v r) with h | h <;> rw [h] <;> decide
          · simp [hr] }
    have hdot_flip : ∀ v : Fin k → ZMod 2, u ⬝ᵥ flip v = u ⬝ᵥ v + 1 := by
      intro v
      simp only [dotProduct, flip, Equiv.coe_fn_mk]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hrest : ∑ r ∈ Finset.univ.erase p, u r * Function.update v p (v p + 1) r =
          ∑ r ∈ Finset.univ.erase p, u r * v r :=
        Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
      rw [hrest, Function.update_self, hp]; ring
    have hpair : ∀ v : Fin k → ZMod 2,
        (if u ⬝ᵥ v = 1 then (1 : Rat) else 0) + (if u ⬝ᵥ flip v = 1 then (1 : Rat) else 0) = 1 := by
      intro v; rw [hdot_flip]
      rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (u ⬝ᵥ v) with h | h <;>
        simp [h]
    have hsum_flip : (∑ v : Fin k → ZMod 2, if u ⬝ᵥ flip v = 1 then (1 : Rat) else 0) =
        ∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0 :=
      Fintype.sum_equiv flip _ _ fun _ => rfl
    calc 2 * (∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0)
        = (∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0) +
          (∑ v : Fin k → ZMod 2, if u ⬝ᵥ flip v = 1 then (1 : Rat) else 0) := by
            rw [hsum_flip]; ring
      _ = ∑ v : Fin k → ZMod 2,
            ((if u ⬝ᵥ v = 1 then (1 : Rat) else 0) +
             (if u ⬝ᵥ flip v = 1 then (1 : Rat) else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ _v : Fin k → ZMod 2, (1 : Rat) := Finset.sum_congr rfl fun v _ => hpair v
      _ = (2 : Rat) ^ k := by simp [ZMod.card]

private theorem sum_dot_one_pair (k : Nat) :
    (∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0) =
      ((2 : Rat) ^ k - 1) * ((2 : Rat) ^ k / 2) := by
  have hterm : ∀ u : Fin k → ZMod 2,
      (∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0) =
        if u = 0 then 0 else (2 : Rat) ^ k / 2 := by
    intro u; have h := sum_dot_one_fixed_u u; split_ifs at h ⊢ <;> linarith
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k → ZMod 2))]
  simp only [↓reduceIte, zero_add]
  have hne : ∀ u ∈ Finset.univ.erase (0 : Fin k → ZMod 2),
      (if u = 0 then (0 : Rat) else (2 : Rat) ^ k / 2) = (2 : Rat) ^ k / 2 := fun u hu => by
    simp [(Finset.mem_erase.mp hu).1]
  rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub h1]; simp

private theorem sum_dot_one_triple (k : Nat) :
    (∑ u : Fin k → ZMod 2, ∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
      (if u ⬝ᵥ v1 = 1 then (1 : Rat) else 0) * (if u ⬝ᵥ v2 = 1 then (1 : Rat) else 0)) =
      ((2 : Rat) ^ k - 1) * ((2 : Rat) ^ k / 2) ^ 2 := by
  have hinner : ∀ u : Fin k → ZMod 2,
      (∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
        (if u ⬝ᵥ v1 = 1 then (1 : Rat) else 0) * (if u ⬝ᵥ v2 = 1 then (1 : Rat) else 0)) =
      if u = 0 then 0 else ((2 : Rat) ^ k / 2) ^ 2 := by
    intro u
    rw [← Finset.sum_mul_sum]
    have h := sum_dot_one_fixed_u u
    have hs : (∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0) =
        if u = 0 then 0 else (2 : Rat) ^ k / 2 := by split_ifs at h ⊢ <;> linarith
    rw [hs]; split_ifs <;> ring
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k → ZMod 2))]
  simp only [↓reduceIte, zero_add]
  have hne : ∀ u ∈ Finset.univ.erase (0 : Fin k → ZMod 2),
      (if u = 0 then (0 : Rat) else ((2 : Rat) ^ k / 2) ^ 2) = ((2 : Rat) ^ k / 2) ^ 2 :=
    fun u hu => by simp [(Finset.mem_erase.mp hu).1]
  rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub h1]; simp

/-- Marginal sum over a single matrix index `i`, integrating out the other `n - 1` rows. -/
private theorem sum_rows_one {n k : Nat} (i : Fin n) (f : (Fin k → ZMod 2) → Rat) :
    (∑ B : Matrix (Fin n) (Fin k) (ZMod 2), f (B i)) =
      (2 : Rat) ^ ((n - 1) * k) * ∑ u : Fin k → ZMod 2, f u := by
  let e : (Fin n → Fin k → ZMod 2) ≃ (Fin k → ZMod 2) × ({ r : Fin n // r ≠ i } → Fin k → ZMod 2) :=
    Equiv.piSplitAt i (fun _ => Fin k → ZMod 2)
  change (∑ B : Fin n → Fin k → ZMod 2, f (B i)) = _
  rw [← Fintype.sum_equiv e.symm (fun p => f p.1) (fun B => f (B i)) fun p => by
    simp [e]]
  rw [Fintype.sum_prod_type]
  have hcard : Fintype.card { r : Fin n // r ≠ i } = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hconst : ∀ u : Fin k → ZMod 2,
      (∑ _rest : { r : Fin n // r ≠ i } → Fin k → ZMod 2, f u) =
      (2 : Rat) ^ ((n - 1) * k) * f u := by
    intro u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul, mul_comm k (n - 1)]
  simp_rw [hconst, ← Finset.mul_sum]

/-- Marginal sum over two distinct rows `i ≠ i'`, integrating out the remaining `n - 2` rows. -/
private theorem sum_rows_two {n k : Nat} {i i' : Fin n} (hne : i ≠ i')
    (f : (Fin k → ZMod 2) → (Fin k → ZMod 2) → Rat) :
    (∑ B : Matrix (Fin n) (Fin k) (ZMod 2), f (B i) (B i')) =
      (2 : Rat) ^ ((n - 2) * k) * ∑ u : Fin k → ZMod 2, ∑ u' : Fin k → ZMod 2, f u u' := by
  let e1 : (Fin n → Fin k → ZMod 2) ≃ (Fin k → ZMod 2) × ({ r : Fin n // r ≠ i } → Fin k → ZMod 2) :=
    Equiv.piSplitAt i (fun _ => Fin k → ZMod 2)
  let j' : { r : Fin n // r ≠ i } := ⟨i', hne.symm⟩
  let e2 : ({ r : Fin n // r ≠ i } → Fin k → ZMod 2) ≃
      (Fin k → ZMod 2) × ({ r : { r : Fin n // r ≠ i } // r ≠ j' } → Fin k → ZMod 2) :=
    Equiv.piSplitAt j' (fun _ => Fin k → ZMod 2)
  change (∑ B : Fin n → Fin k → ZMod 2, f (B i) (B i')) = _
  rw [← Fintype.sum_equiv e1.symm (fun p => f p.1 (p.2 j')) (fun B => f (B i) (B i')) fun p => by
    simp [e1, j', Equiv.piSplitAt_symm_apply, hne.symm]]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin k → ZMod 2,
      (∑ g : { r : Fin n // r ≠ i } → Fin k → ZMod 2, f u (g j')) =
      (2 : Rat) ^ ((n - 2) * k) * ∑ u' : Fin k → ZMod 2, f u u' := by
    intro u
    rw [← Fintype.sum_equiv e2.symm (fun q => f u q.1) (fun g => f u (g j')) fun q => by
      simp [e2]]
    rw [Fintype.sum_prod_type]
    have hcard : Fintype.card { r : { r : Fin n // r ≠ i } // r ≠ j' } = n - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]; omega
    have hconst : ∀ u' : Fin k → ZMod 2,
        (∑ _rest : { r : { r : Fin n // r ≠ i } // r ≠ j' } → Fin k → ZMod 2, f u u') =
        (2 : Rat) ^ ((n - 2) * k) * f u u' := by
      intro u'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_mul, mul_comm k (n - 2)]
    simp_rw [hconst, ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]

private theorem sum_cols_one {n k : Nat} (j : Fin n) (f : (Fin k → ZMod 2) → Rat) :
    (∑ C : Matrix (Fin k) (Fin n) (ZMod 2), f (fun r => C r j)) =
      (2 : Rat) ^ ((n - 1) * k) * ∑ v : Fin k → ZMod 2, f v := by
  let tr : Matrix (Fin n) (Fin k) (ZMod 2) ≃ Matrix (Fin k) (Fin n) (ZMod 2) :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  rw [← Fintype.sum_equiv tr (fun B => f (B j)) (fun C => f (fun r => C r j)) fun _ => rfl]
  exact sum_rows_one j f

private theorem sum_cols_two {n k : Nat} {j j' : Fin n} (hne : j ≠ j')
    (f : (Fin k → ZMod 2) → (Fin k → ZMod 2) → Rat) :
    (∑ C : Matrix (Fin k) (Fin n) (ZMod 2), f (fun r => C r j) (fun r => C r j')) =
      (2 : Rat) ^ ((n - 2) * k) * ∑ v : Fin k → ZMod 2, ∑ v' : Fin k → ZMod 2, f v v' := by
  let tr : Matrix (Fin n) (Fin k) (ZMod 2) ≃ Matrix (Fin k) (Fin n) (ZMod 2) :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  rw [← Fintype.sum_equiv tr (fun B => f (B j) (B j'))
    (fun C => f (fun r => C r j) (fun r => C r j')) fun _ => rfl]
  exact sum_rows_two hne f

/-- **Exact Closed-Form Variance of `|B * C|` Over Uniform `(B, C) ∈ 𝔽₂^{n×k} × 𝔽₂^{k×n}`:**
With `p = (1 - 2^{-k}) / 2` and `μ = n^2 * p`,
`E[(|B * C| - μ)^2] = n^2 * p * (1 - p) + 2 * n^2 * (n - 1) * (1 - 2^{-k}) / (4 * 2^k)`. -/
theorem bf13_weight_variance_exact (n k : Nat) :
    let p : Rat := (1 - (2 : Rat)⁻¹ ^ k) / 2
    let μ : Rat := (n : Rat) ^ 2 * p
    let Ntot : Rat := (2 : Rat) ^ (2 * n * k)
    (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2) / Ntot =
      (n : Rat) ^ 2 * p * (1 - p) +
        2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * (1 - (2 : Rat)⁻¹ ^ k) / (4 * (2 : Rat) ^ k) := by
  intro p μ Ntot
  by_cases hn0 : n = 0
  · subst hn0; simp [μ, Ntot, matWeightZ2, matWeight]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h2k_ne : (2 : Rat) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hN_ne : Ntot ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp_eq : ((2 : Rat) ^ k - 1) * ((2 : Rat) ^ k / 2) / (2 : Rat) ^ (2 * k) = p := by
    dsimp only [p]; rw [two_mul, pow_add, inv_pow]; field_simp
  have hq_eq : ((2 : Rat) ^ k - 1) * ((2 : Rat) ^ k / 2) ^ 2 / (2 : Rat) ^ (3 * k) =
      (1 - (2 : Rat)⁻¹ ^ k) / 4 := by
    rw [show 3 * k = k + k + k by omega, pow_add, pow_add, inv_pow]; field_simp; ring
  -- Single-entry expectation: `E[X_{i,j}] = p`.
  have hE1 : ∀ i j : Fin n,
      (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        if (BC.1 * BC.2) i j = 1 then (1 : Rat) else 0) = Ntot * p := by
    intro i j
    rw [Fintype.sum_prod_type]
    have h1 : ∀ B : Matrix (Fin n) (Fin k) (ZMod 2),
        (∑ C : Matrix (Fin k) (Fin n) (ZMod 2), if (B * C) i j = 1 then (1 : Rat) else 0) =
        (2 : Rat) ^ ((n - 1) * k) * ∑ v : Fin k → ZMod 2, if B i ⬝ᵥ v = 1 then (1 : Rat) else 0 :=
      fun B => sum_cols_one j (fun v => if B i ⬝ᵥ v = 1 then (1 : Rat) else 0)
    simp_rw [h1, ← Finset.mul_sum]
    rw [sum_rows_one i (fun u => ∑ v : Fin k → ZMod 2, if u ⬝ᵥ v = 1 then (1 : Rat) else 0),
      sum_dot_one_pair]
    have hexp : (n - 1) * k + (n - 1) * k + 2 * k = 2 * n * k := by
      zify [hn1]; ring
    dsimp only [Ntot]; rw [← hp_eq, ← hexp, pow_add, pow_add]
    have h22k : (2 : Rat) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  -- Pairwise second moment `E[X_{i,j} * X_{i',j'}]` across all 4 index cases.
  have hE2 : ∀ i j i' j' : Fin n,
      (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        (if (BC.1 * BC.2) i j = 1 then (1 : Rat) else 0) *
        (if (BC.1 * BC.2) i' j' = 1 then (1 : Rat) else 0)) =
      Ntot * (if i = i' ∧ j = j' then p
              else if i = i' ∨ j = j' then (1 - (2 : Rat)⁻¹ ^ k) / 4
              else p ^ 2) := by
    intro i j i' j'
    by_cases hi : i = i'
    · subst hi
      by_cases hj : j = j'
      · subst hj
        simp only [and_self, ↓reduceIte]
        have hsq : ∀ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
            (if (BC.1 * BC.2) i j = 1 then (1 : Rat) else 0) *
              (if (BC.1 * BC.2) i j = 1 then (1 : Rat) else 0) =
            if (BC.1 * BC.2) i j = 1 then (1 : Rat) else 0 := fun BC => by split_ifs <;> ring
        simp_rw [hsq]; exact hE1 i j
      · have hn2 : 2 ≤ n := by
          by_contra hlt; have h1 : n = 1 := by omega
          exact hj (Fin.ext (by omega))
        simp only [hj, and_false, ↓reduceIte, true_or]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ B : Matrix (Fin n) (Fin k) (ZMod 2),
            (∑ C : Matrix (Fin k) (Fin n) (ZMod 2),
              (if (B * C) i j = 1 then (1 : Rat) else 0) *
              (if (B * C) i j' = 1 then (1 : Rat) else 0)) =
            (2 : Rat) ^ ((n - 2) * k) *
              ∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
                (if B i ⬝ᵥ v1 = 1 then (1 : Rat) else 0) *
                (if B i ⬝ᵥ v2 = 1 then (1 : Rat) else 0) :=
          fun B => sum_cols_two hj (fun v1 v2 =>
            (if B i ⬝ᵥ v1 = 1 then (1 : Rat) else 0) * (if B i ⬝ᵥ v2 = 1 then (1 : Rat) else 0))
        simp_rw [h1]
        rw [← Finset.mul_sum]
        rw [sum_rows_one i (fun u => ∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
              (if u ⬝ᵥ v1 = 1 then (1 : Rat) else 0) * (if u ⬝ᵥ v2 = 1 then (1 : Rat) else 0)),
          sum_dot_one_triple]
        have hexp : (n - 2) * k + (n - 1) * k + 3 * k = 2 * n * k := by zify [hn1, hn2]; ring
        dsimp only [Ntot]; rw [← hq_eq, ← hexp, pow_add, pow_add]
        have h23k : (2 : Rat) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp
    · by_cases hj : j = j'
      · subst hj
        have hn2 : 2 ≤ n := by
          by_contra hlt; have h1 : n = 1 := by omega
          exact hi (Fin.ext (by omega))
        simp only [hi, false_and, ↓reduceIte, or_true]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have h1 : ∀ C : Matrix (Fin k) (Fin n) (ZMod 2),
            (∑ B : Matrix (Fin n) (Fin k) (ZMod 2),
              (if (B * C) i j = 1 then (1 : Rat) else 0) *
              (if (B * C) i' j = 1 then (1 : Rat) else 0)) =
            (2 : Rat) ^ ((n - 2) * k) *
              ∑ u1 : Fin k → ZMod 2, ∑ u2 : Fin k → ZMod 2,
                (if (fun r => C r j) ⬝ᵥ u1 = 1 then (1 : Rat) else 0) *
                (if (fun r => C r j) ⬝ᵥ u2 = 1 then (1 : Rat) else 0) := fun C => by
          change (∑ B : Matrix (Fin n) (Fin k) (ZMod 2),
            (if B i ⬝ᵥ (fun r => C r j) = 1 then (1 : Rat) else 0) *
            (if B i' ⬝ᵥ (fun r => C r j) = 1 then (1 : Rat) else 0)) = _
          rw [sum_rows_two hi (fun u1 u2 =>
            (if u1 ⬝ᵥ (fun r => C r j) = 1 then (1 : Rat) else 0) *
            (if u2 ⬝ᵥ (fun r => C r j) = 1 then (1 : Rat) else 0))]
          congr 1
          refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
          simp only [dotProduct_comm _ (fun r => C r j)]
        simp_rw [h1]
        rw [← Finset.mul_sum]
        rw [sum_cols_one j (fun v => ∑ u1 : Fin k → ZMod 2, ∑ u2 : Fin k → ZMod 2,
              (if v ⬝ᵥ u1 = 1 then (1 : Rat) else 0) * (if v ⬝ᵥ u2 = 1 then (1 : Rat) else 0)),
          sum_dot_one_triple]
        have hexp : (n - 2) * k + (n - 1) * k + 3 * k = 2 * n * k := by zify [hn1, hn2]; ring
        dsimp only [Ntot]; rw [← hq_eq, ← hexp, pow_add, pow_add]
        have h23k : (2 : Rat) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp
      · have hn2 : 2 ≤ n := by
          by_contra hlt; have h1 : n = 1 := by omega
          exact hi (Fin.ext (by omega))
        simp only [hi, hj, and_false, or_self, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ B : Matrix (Fin n) (Fin k) (ZMod 2),
            (∑ C : Matrix (Fin k) (Fin n) (ZMod 2),
              (if (B * C) i j = 1 then (1 : Rat) else 0) *
              (if (B * C) i' j' = 1 then (1 : Rat) else 0)) =
            (2 : Rat) ^ ((n - 2) * k) *
              ∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
                (if B i ⬝ᵥ v1 = 1 then (1 : Rat) else 0) *
                (if B i' ⬝ᵥ v2 = 1 then (1 : Rat) else 0) :=
          fun B => sum_cols_two hj (fun v1 v2 =>
            (if B i ⬝ᵥ v1 = 1 then (1 : Rat) else 0) * (if B i' ⬝ᵥ v2 = 1 then (1 : Rat) else 0))
        simp_rw [h1]
        rw [← Finset.mul_sum]
        rw [sum_rows_two hi (fun u1 u2 =>
          ∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
            (if u1 ⬝ᵥ v1 = 1 then (1 : Rat) else 0) * (if u2 ⬝ᵥ v2 = 1 then (1 : Rat) else 0))]
        have hfact : (∑ u1 : Fin k → ZMod 2, ∑ u2 : Fin k → ZMod 2,
            ∑ v1 : Fin k → ZMod 2, ∑ v2 : Fin k → ZMod 2,
              (if u1 ⬝ᵥ v1 = 1 then (1 : Rat) else 0) *
              (if u2 ⬝ᵥ v2 = 1 then (1 : Rat) else 0)) =
            (∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
              if u ⬝ᵥ v = 1 then (1 : Rat) else 0) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
          exact (Finset.sum_mul_sum _ _
            (fun v1 => if u1 ⬝ᵥ v1 = 1 then (1 : Rat) else 0)
            (fun v2 => if u2 ⬝ᵥ v2 = 1 then (1 : Rat) else 0)).symm
        rw [hfact, sum_dot_one_pair]
        have hexp : (n - 2) * k + (n - 2) * k + (2 * k + 2 * k) = 2 * n * k := by zify [hn2]; ring
        dsimp only [Ntot]; rw [← hp_eq, ← hexp, pow_add, pow_add, pow_add]
        have h22k : (2 : Rat) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp
  -- Expand `∑ (W - μ)^2 = ∑ W^2 - 2 μ ∑ W + Ntot * μ^2`.
  have hsum_W : (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
      (matWeightZ2 (BC.1 * BC.2) : Rat)) = Ntot * μ := by
    simp_rw [matWeightZ2_eq_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n,
        (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
          ∑ j : Fin n, if (BC.1 * BC.2) i j = 1 then (1 : Rat) else 0) = (n : Rat) * (Ntot * p) := by
      intro i; rw [Finset.sum_comm]; simp_rw [hE1 i]; simp
    simp_rw [h1]; simp [μ]; ring
  have hsum_W2 : (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
      (matWeightZ2 (BC.1 * BC.2) : Rat) ^ 2) =
      Ntot * ((n : Rat) ^ 2 * p + 2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * ((1 - (2 : Rat)⁻¹ ^ k) / 4) +
        (n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 * p ^ 2) := by
    have hsq : ∀ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        (matWeightZ2 (BC.1 * BC.2) : Rat) ^ 2 =
        ∑ a : Fin n × Fin n, ∑ c : Fin n × Fin n,
          (if (BC.1 * BC.2) a.1 a.2 = 1 then (1 : Rat) else 0) *
          (if (BC.1 * BC.2) c.1 c.2 = 1 then (1 : Rat) else 0) := by
      intro BC
      rw [matWeightZ2_eq_sum, sq, ← Fintype.sum_prod_type', Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap2 : ∀ a : Fin n × Fin n,
        (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
          ∑ c : Fin n × Fin n,
            (if (BC.1 * BC.2) a.1 a.2 = 1 then (1 : Rat) else 0) *
            (if (BC.1 * BC.2) c.1 c.2 = 1 then (1 : Rat) else 0)) =
        ∑ c : Fin n × Fin n, Ntot *
          (if a.1 = c.1 ∧ a.2 = c.2 then p
           else if a.1 = c.1 ∨ a.2 = c.2 then (1 - (2 : Rat)⁻¹ ^ k) / 4
           else p ^ 2) := fun a => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => hE2 a.1 a.2 c.1 c.2
    simp_rw [hswap2, ← Finset.mul_sum]
    congr 1
    have hinner : ∀ a : Fin n × Fin n,
        (∑ c : Fin n × Fin n,
          if a.1 = c.1 ∧ a.2 = c.2 then p
          else if a.1 = c.1 ∨ a.2 = c.2 then (1 - (2 : Rat)⁻¹ ^ k) / 4
          else p ^ 2) =
        p + 2 * ((n : Rat) - 1) * ((1 - (2 : Rat)⁻¹ ^ k) / 4) + ((n : Rat) - 1) ^ 2 * p ^ 2 := by
      intro a
      rw [Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.1)]
      have hsame_row : (∑ j' : Fin n,
          if a.1 = a.1 ∧ a.2 = j' then p
          else if a.1 = a.1 ∨ a.2 = j' then (1 - (2 : Rat)⁻¹ ^ k) / 4
          else p ^ 2) = p + ((n : Rat) - 1) * ((1 - (2 : Rat)⁻¹ ^ k) / 4) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.2)]
        have hself : (if a.1 = a.1 ∧ a.2 = a.2 then p
            else if a.1 = a.1 ∨ a.2 = a.2 then (1 - (2 : Rat)⁻¹ ^ k) / 4
            else p ^ 2) = p := by simp
        have hne : ∀ j' ∈ Finset.univ.erase a.2,
            (if a.1 = a.1 ∧ a.2 = j' then p
             else if a.1 = a.1 ∨ a.2 = j' then (1 - (2 : Rat)⁻¹ ^ k) / 4
             else p ^ 2) = (1 - (2 : Rat)⁻¹ ^ k) / 4 := fun j' hj' => by
          have hne' : a.2 ≠ j' := (Finset.mem_erase.mp hj').1.symm
          simp [hne']
        rw [hself, Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
      have hdiff_row : ∀ i' ∈ Finset.univ.erase a.1,
          (∑ j' : Fin n,
            if a.1 = i' ∧ a.2 = j' then p
            else if a.1 = i' ∨ a.2 = j' then (1 - (2 : Rat)⁻¹ ^ k) / 4
            else p ^ 2) = (1 - (2 : Rat)⁻¹ ^ k) / 4 + ((n : Rat) - 1) * p ^ 2 := by
        intro i' hi'
        have hni : a.1 ≠ i' := (Finset.mem_erase.mp hi').1.symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.2)]
        have hself : (if a.1 = i' ∧ a.2 = a.2 then p
            else if a.1 = i' ∨ a.2 = a.2 then (1 - (2 : Rat)⁻¹ ^ k) / 4
            else p ^ 2) = (1 - (2 : Rat)⁻¹ ^ k) / 4 := by simp [hni]
        have hne : ∀ j' ∈ Finset.univ.erase a.2,
            (if a.1 = i' ∧ a.2 = j' then p
             else if a.1 = i' ∨ a.2 = j' then (1 - (2 : Rat)⁻¹ ^ k) / 4
             else p ^ 2) = p ^ 2 := fun j' hj' => by
          have hnj : a.2 ≠ j' := (Finset.mem_erase.mp hj').1.symm
          simp [hni, hnj]
        rw [hself, Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
      rw [hsame_row, Finset.sum_congr rfl hdiff_row, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
      ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  have hcard_Ω : (Fintype.card (Matrix (Fin n) (Fin k) (ZMod 2) ×
      Matrix (Fin k) (Fin n) (ZMod 2)) : Rat) = Ntot := by
    have h1 : Fintype.card (Matrix (Fin n) (Fin k) (ZMod 2)) = 2 ^ (n * k) := by
      change Fintype.card (Fin n → Fin k → ZMod 2) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, Nat.mul_comm]
    have h2 : Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (n * k) := by
      change Fintype.card (Fin k → Fin n → ZMod 2) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    rw [Fintype.card_prod, h1, h2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    dsimp only [Ntot]; congr 1; ring
  have hexpand : (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
      ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2) =
      (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        (matWeightZ2 (BC.1 * BC.2) : Rat) ^ 2) -
      2 * μ * (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        (matWeightZ2 (BC.1 * BC.2) : Rat)) +
        Ntot * μ ^ 2 := by
    have h1 : ∀ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2 =
        (matWeightZ2 (BC.1 * BC.2) : Rat) ^ 2 - 2 * μ * (matWeightZ2 (BC.1 * BC.2) : Rat) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_Ω]
  rw [hexpand, hsum_W2, hsum_W]
  have hcov : (1 - (2 : Rat)⁻¹ ^ k) / 4 - p ^ 2 = (1 - (2 : Rat)⁻¹ ^ k) / (4 * (2 : Rat) ^ k) := by
    dsimp only [p]; rw [inv_pow]; field_simp; ring
  dsimp only [μ]
  rw [div_eq_iff hN_ne]
  calc Ntot * ((n : Rat) ^ 2 * p + 2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * ((1 - (2 : Rat)⁻¹ ^ k) / 4) +
          (n : Rat) ^ 2 * ((n : Rat) - 1) ^ 2 * p ^ 2) -
        2 * ((n : Rat) ^ 2 * p) * (Ntot * ((n : Rat) ^ 2 * p)) +
        Ntot * ((n : Rat) ^ 2 * p) ^ 2
      = Ntot * ((n : Rat) ^ 2 * p * (1 - p) +
          2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * ((1 - (2 : Rat)⁻¹ ^ k) / 4 - p ^ 2)) := by ring
    _ = Ntot * ((n : Rat) ^ 2 * p * (1 - p) +
          2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * ((1 - (2 : Rat)⁻¹ ^ k) / (4 * (2 : Rat) ^ k))) := by
          rw [hcov]
    _ = ((n : Rat) ^ 2 * p * (1 - p) +
          2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * (1 - (2 : Rat)⁻¹ ^ k) / (4 * (2 : Rat) ^ k)) * Ntot := by
          ring

/-- **Pure-Rational Chebyshev Weight Tail Bound (`bf13_chebyshev_weight_tail`):**
For `k ≥ 3` and `n ≥ 1`, the fraction of pairs `(B, C) ∈ 𝔽₂^{n×k} × 𝔽₂^{k×n}` with
`8 * |B * C| < 3 * n^2` is at most `64 / n^2 + 128 / (n * 2 ^ k)`. -/
theorem bf13_chebyshev_weight_tail {n k : Nat} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ((Finset.univ.filter fun BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2) =>
        8 * matWeightZ2 (BC.1 * BC.2) < 3 * n ^ 2).card : Rat) / (2 : Rat) ^ (2 * n * k) ≤
      64 / (n : Rat) ^ 2 + 128 / ((n : Rat) * (2 : Rat) ^ k) := by
  let p : Rat := (1 - (2 : Rat)⁻¹ ^ k) / 2
  let μ : Rat := (n : Rat) ^ 2 * p
  let Ntot : Rat := (2 : Rat) ^ (2 * n * k)
  have h2k_ge8 : (8 : Rat) ≤ (2 : Rat) ^ k := by
    have : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; simpa using this
    exact_mod_cast this
  have h2k_pos : (0 : Rat) < (2 : Rat) ^ k := by positivity
  have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hN_pos : (0 : Rat) < Ntot := by positivity
  have hinv_le : (2 : Rat)⁻¹ ^ k ≤ 1 / 8 := by
    rw [inv_pow, one_div]; exact inv_anti₀ (by norm_num) h2k_ge8
  have hp_ge : (7 : Rat) / 16 ≤ p := by dsimp only [p]; linarith
  have hp_nonneg : 0 ≤ p := by linarith
  have hp_le1 : p ≤ 1 := by
    have : 0 ≤ (2 : Rat)⁻¹ ^ k := by positivity
    dsimp only [p]; linarith
  have hvar_eq := bf13_weight_variance_exact n k
  have hvar_le : (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
      ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2) / Ntot ≤
      (n : Rat) ^ 2 / 4 + (n : Rat) ^ 3 / (2 * (2 : Rat) ^ k) := by
    rw [hvar_eq]
    have h1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h2 : (n : Rat) ^ 2 * p * (1 - p) ≤ (n : Rat) ^ 2 / 4 := by
      nlinarith [sq_nonneg (n : Rat)]
    have h3 : 2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * (1 - (2 : Rat)⁻¹ ^ k) / (4 * (2 : Rat) ^ k) ≤
        (n : Rat) ^ 3 / (2 * (2 : Rat) ^ k) := by
      have hnum : 2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * (1 - (2 : Rat)⁻¹ ^ k) ≤ 2 * (n : Rat) ^ 3 := by
        have hsub : (n : Rat) - 1 ≤ n := by linarith
        have hsub0 : 0 ≤ (n : Rat) - 1 := by
          have : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
          linarith
        have h1m : 1 - (2 : Rat)⁻¹ ^ k ≤ 1 := by
          have : 0 ≤ (2 : Rat)⁻¹ ^ k := by positivity
          linarith
        have h1m0 : 0 ≤ 1 - (2 : Rat)⁻¹ ^ k := by linarith
        calc 2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * (1 - (2 : Rat)⁻¹ ^ k)
            ≤ 2 * (n : Rat) ^ 2 * ((n : Rat) - 1) * 1 :=
                mul_le_mul_of_nonneg_left h1m (by positivity)
          _ ≤ 2 * (n : Rat) ^ 2 * (n : Rat) := by nlinarith [sq_nonneg (n : Rat)]
          _ = 2 * (n : Rat) ^ 3 := by ring
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    dsimp only [p] at h2
    linarith
  let Bad := Finset.univ.filter fun BC : Matrix (Fin n) (Fin k) (ZMod 2) ×
    Matrix (Fin k) (Fin n) (ZMod 2) => 8 * matWeightZ2 (BC.1 * BC.2) < 3 * n ^ 2
  have hdev : ∀ BC ∈ Bad, ((n : Rat) ^ 2 / 16) ^ 2 ≤ ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2 := by
    intro BC hBC
    have hlt : 8 * matWeightZ2 (BC.1 * BC.2) < 3 * n ^ 2 := (Finset.mem_filter.mp hBC).2
    have hltQ : (8 : Rat) * (matWeightZ2 (BC.1 * BC.2) : Rat) < 3 * (n : Rat) ^ 2 := by exact_mod_cast hlt
    have hgap : (n : Rat) ^ 2 / 16 ≤ μ - (matWeightZ2 (BC.1 * BC.2) : Rat) := by
      dsimp only [μ]; nlinarith [sq_nonneg (n : Rat)]
    have hpos_g : 0 ≤ (n : Rat) ^ 2 / 16 := by positivity
    have hsq := pow_le_pow_left₀ hpos_g hgap 2
    rw [show (matWeightZ2 (BC.1 * BC.2) : Rat) - μ = -(μ - (matWeightZ2 (BC.1 * BC.2) : Rat)) by ring,
      neg_sq]
    exact hsq
  have hmarkov : (Bad.card : Rat) * ((n : Rat) ^ 2 / 16) ^ 2 ≤
      ∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
        ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2 := by
    let g : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2) → Rat :=
      fun BC => ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2
    have h1 : (Bad.card : Rat) * ((n : Rat) ^ 2 / 16) ^ 2 = ∑ _BC ∈ Bad, ((n : Rat) ^ 2 / 16) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _BC ∈ Bad, ((n : Rat) ^ 2 / 16) ^ 2 ≤ ∑ BC ∈ Bad, g BC := Finset.sum_le_sum hdev
    have h3 : ∑ BC ∈ Bad, g BC ≤ ∑ BC ∈ Finset.univ, g BC :=
      Finset.sum_le_sum_of_subset_of_nonneg (s := Bad) (t := Finset.univ) (f := g)
        (Finset.subset_univ Bad) fun _ _ _ => sq_nonneg _
    exact (h1 ▸ h2).trans h3
  have hdiv : ((Bad.card : Rat) / Ntot) * ((n : Rat) ^ 2 / 16) ^ 2 ≤
      (n : Rat) ^ 2 / 4 + (n : Rat) ^ 3 / (2 * (2 : Rat) ^ k) := by
    calc ((Bad.card : Rat) / Ntot) * ((n : Rat) ^ 2 / 16) ^ 2
        = ((Bad.card : Rat) * ((n : Rat) ^ 2 / 16) ^ 2) / Ntot := by ring
      _ ≤ (∑ BC : Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
            ((matWeightZ2 (BC.1 * BC.2) : Rat) - μ) ^ 2) / Ntot :=
            div_le_div_of_nonneg_right hmarkov (le_of_lt hN_pos)
      _ ≤ (n : Rat) ^ 2 / 4 + (n : Rat) ^ 3 / (2 * (2 : Rat) ^ k) := hvar_le
  have hfactor_pos : (0 : Rat) < ((n : Rat) ^ 2 / 16) ^ 2 := by positivity
  rw [← mul_le_mul_iff_left₀ hfactor_pos]
  have hne_n : (n : Rat) ≠ 0 := ne_of_gt hn_pos
  have hne_2k : (2 : Rat) ^ k ≠ 0 := ne_of_gt h2k_pos
  calc ((Bad.card : Rat) / Ntot) * ((n : Rat) ^ 2 / 16) ^ 2
      ≤ (n : Rat) ^ 2 / 4 + (n : Rat) ^ 3 / (2 * (2 : Rat) ^ k) := hdiv
    _ = (64 / (n : Rat) ^ 2 + 128 / ((n : Rat) * (2 : Rat) ^ k)) * ((n : Rat) ^ 2 / 16) ^ 2 := by
          field_simp; ring

/-! ## Section 5: Dense `O(log n)`-Ramsey Matrices (`Cor 1`) & Separations (`Thm 4`, `Cor 2`, `Thm 9`) -/

/-- Row-submatrix extraction along an embedding `e : Fin k ↪ Fin n`. -/
private def subRows {n k : Nat} (B : Matrix (Fin n) (Fin k) (ZMod 2)) (e : Fin k ↪ Fin n) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => B (e i) j

/-- Column-submatrix extraction along an embedding `e : Fin k ↪ Fin n`. -/
private def subCols {n k : Nat} (C : Matrix (Fin k) (Fin n) (ZMod 2)) (e : Fin k ↪ Fin n) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => C i (e j)

private theorem card_subRows_rank_le {n k r : Nat} (hr : r ≤ k) (e : Fin k ↪ Fin n) :
    (Finset.univ.filter fun B : Matrix (Fin n) (Fin k) (ZMod 2) => (subRows B e).rank ≤ r).card ≤
      Nat.choose k r * 2 ^ (n * k - (k - r) ^ 2) := by
  let S : Finset (Fin n) := Finset.univ.map e
  have hS_card : S.card = k := by simp [S]
  have hkn : k ≤ n := by
    have := Fintype.card_le_of_injective e e.injective; simpa using this
  let splitEquiv : Matrix (Fin n) (Fin k) (ZMod 2) ≃
      Matrix (Fin k) (Fin k) (ZMod 2) × ({ i : Fin n // i ∉ S } → Fin k → ZMod 2) :=
    { toFun := fun B => (subRows B e, fun i => B i.1)
      invFun := fun p i =>
        if h : i ∈ S then
          p.1 (Classical.choose (Finset.mem_map.mp h))
        else p.2 ⟨i, h⟩
      left_inv := fun B => by
        ext i j; by_cases h : i ∈ S
        · simp only [h, ↓reduceDIte, subRows, Matrix.of_apply]
          have hspec := (Classical.choose_spec (Finset.mem_map.mp h)).2
          rw [hspec]
        · simp [h]
      right_inv := fun p => by
        ext i j
        · simp only [subRows, Matrix.of_apply]
          have hm : e i ∈ S := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
          simp only [hm, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_map.mp hm)).2
          rw [e.injective hspec]
        · simp [i.2] }
  have hcard_eq :
      (Finset.univ.filter fun B : Matrix (Fin n) (Fin k) (ZMod 2) => (subRows B e).rank ≤ r).card =
      (Finset.univ.filter fun R : Matrix (Fin k) (Fin k) (ZMod 2) => R.rank ≤ r).card *
        Fintype.card ({ i : Fin n // i ∉ S } → Fin k → ZMod 2) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun B _ => splitEquiv B) ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact ⟨hB, trivial⟩
    · intro B1 _ B2 _ h; exact splitEquiv.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : subRows (splitEquiv.symm p) e = p.1 := congrArg Prod.fst (splitEquiv.apply_symm_apply p)
      rw [this]; exact hp.1
  rw [hcard_eq]
  have hcompl : Fintype.card { i : Fin n // i ∉ S } = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hS_card]
  have hrest_card : Fintype.card ({ i : Fin n // i ∉ S } → Fin k → ZMod 2) = 2 ^ ((n - k) * k) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hcompl, ← pow_mul, Nat.mul_comm]
  rw [hrest_card]
  have hrb := bf13_rank_le_card_bound (k := k) (r := r) hr
  have hexp : k * k - (k - r) ^ 2 + (n - k) * k = n * k - (k - r) ^ 2 := by
    have hkr_le : (k - r) ^ 2 ≤ k * k := by nlinarith [Nat.sub_le k r]
    have hkk_le : k * k ≤ n * k := Nat.mul_le_mul_right k hkn
    zify [hkr_le, hkn, hkr_le.trans hkk_le]; ring
  calc (Finset.univ.filter fun R : Matrix (Fin k) (Fin k) (ZMod 2) => R.rank ≤ r).card *
          2 ^ ((n - k) * k)
      ≤ (Nat.choose k r * 2 ^ (k * k - (k - r) ^ 2)) * 2 ^ ((n - k) * k) :=
          Nat.mul_le_mul_right _ hrb
    _ = Nat.choose k r * 2 ^ (k * k - (k - r) ^ 2 + (n - k) * k) := by rw [Nat.mul_assoc, ← pow_add]
    _ = Nat.choose k r * 2 ^ (n * k - (k - r) ^ 2) := by rw [hexp]

/-- **BF13 Corollary 1 + Density (`bf13_ramsey_dense_matrix_exists`, Zero-Black-Box via Tal `Remark 1`):**
For every `t ≥ 10` (`n = 2 ^ t`, `k = 5 * t`), there exist `B ∈ 𝔽₂^{n×k}` and `C ∈ 𝔽₂^{k×n}`
such that `A = B * C` satisfies:
1. Every `k × k` submatrix of `A` has `𝔽₂`-rank `≥ 2` (so both `A` and its complement `Ā` are
   `(k - 1)`-free, i.e., `A` is `k`-Ramsey).
2. `3 * n ^ 2 ≤ 8 * matWeightZ2 A` (at least `(3/8) n^2` ones). -/
theorem bf13_ramsey_dense_matrix_exists {t : Nat} (ht : 10 ≤ t) :
    let n := 2 ^ t
    let k := 5 * t
    ∃ (B : Matrix (Fin n) (Fin k) (ZMod 2)) (C : Matrix (Fin k) (Fin n) (ZMod 2)),
      IsKFree (z2MatToBool (B * C)) (k - 1) ∧
      IsKFree (Matrix.of fun i j => !(z2MatToBool (B * C) i j)) (k - 1) ∧
      3 * n ^ 2 ≤ 8 * matWeightZ2 (B * C) := by
  intro n k
  let r := (51 * k) / 100
  have hr_le_k : r ≤ k := by dsimp only [r, k]; omega
  have h2r_ge_k : k ≤ 2 * r := by dsimp only [r, k]; omega
  have hkr_sq : 5 * t ^ 2 + 5 * t + 4 ≤ (k - r) ^ 2 := by
    have h100 : 245 * t ≤ 100 * (k - r) := by dsimp only [r, k]; omega
    nlinarith
  have hk_le_n : k ≤ n := by
    have haux : ∀ m ≥ 10, 5 * m ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ihm => rw [Nat.pow_succ, Nat.mul_two]; omega
    exact haux t ht
  -- Canonical order-preserving embedding from any `I : Finset (Fin n)` of size `k`.
  let embOf (I : Finset (Fin n)) (hI : I.card = k) : Fin k ↪ Fin n :=
    (I.orderEmbOfFin hI).toEmbedding
  let BadB : Finset (Matrix (Fin n) (Fin k) (ZMod 2)) :=
    Finset.univ.filter fun B => ∃ (I : Finset (Fin n)) (hI : I.card = k),
      (subRows B (embOf I hI)).rank ≤ r
  let BadC : Finset (Matrix (Fin k) (Fin n) (ZMod 2)) :=
    Finset.univ.filter fun C => ∃ (J : Finset (Fin n)) (hJ : J.card = k),
      (subCols C (embOf J hJ)).rank ≤ r
  have hBadB_card : 4 * BadB.card < 2 ^ (n * k) := by
    have hsub : BadB ⊆ ((Finset.univ : Finset (Fin n)).powersetCard k).attach.biUnion
        fun I => Finset.univ.filter fun B =>
          (subRows B (embOf I.1 (Finset.mem_powersetCard.mp I.2).2)).rank ≤ r := by
      intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨I, hI, hRk⟩
      have hIm : I ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩
      rw [Finset.mem_biUnion]
      exact ⟨⟨I, hIm⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRk⟩⟩
    have hle1 : BadB.card ≤ Nat.choose n k * (Nat.choose k r * 2 ^ (n * k - (k - r) ^ 2)) := by
      calc BadB.card
          ≤ ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              (Finset.univ.filter fun B : Matrix (Fin n) (Fin k) (ZMod 2) =>
                (subRows B (embOf I.1 (Finset.mem_powersetCard.mp I.2).2)).rank ≤ r).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _I ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              (Nat.choose k r * 2 ^ (n * k - (k - r) ^ 2)) :=
              Finset.sum_le_sum fun I _ => card_subRows_rank_le hr_le_k _
        _ = Nat.choose n k * (Nat.choose k r * 2 ^ (n * k - (k - r) ^ 2)) := by
              rw [Finset.sum_const, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
    have hcnk : Nat.choose n k ≤ n ^ k :=
      (Nat.choose_le_descFactorial n k).trans (Nat.descFactorial_le_pow n k)
    have hckr : Nat.choose k r ≤ 2 ^ k := by
      have hsum := Nat.sum_range_choose k
      have hmem : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i => Nat.choose k i) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hpow_nk : n ^ k = 2 ^ (5 * t ^ 2) := by
      dsimp only [n, k]; rw [← pow_mul]; congr 1; ring
    have hkr_le_nk : (k - r) ^ 2 ≤ n * k := by
      have h1 : (k - r) ^ 2 ≤ k * k := by nlinarith [Nat.sub_le k r]
      exact h1.trans (Nat.mul_le_mul_right k hk_le_n)
    have hpow_lt : 4 * (2 ^ (5 * t ^ 2) * 2 ^ k) < 2 ^ ((k - r) ^ 2) := by
      have h4 : 4 = 2 ^ 2 := rfl
      rw [h4, ← pow_add, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      have hk_def : k = 5 * t := rfl
      omega
    calc 4 * BadB.card
        ≤ 4 * (Nat.choose n k * (Nat.choose k r * 2 ^ (n * k - (k - r) ^ 2))) :=
            Nat.mul_le_mul_left 4 hle1
      _ ≤ 4 * (2 ^ (5 * t ^ 2) * (2 ^ k * 2 ^ (n * k - (k - r) ^ 2))) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul (hpow_nk ▸ hcnk) (Nat.mul_le_mul_right _ hckr)
      _ = (4 * (2 ^ (5 * t ^ 2) * 2 ^ k)) * 2 ^ (n * k - (k - r) ^ 2) := by ring
      _ < 2 ^ ((k - r) ^ 2) * 2 ^ (n * k - (k - r) ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by decide))
      _ = 2 ^ (n * k) := by rw [← pow_add, Nat.add_sub_of_le hkr_le_nk]
  have hBadC_card : 4 * BadC.card < 2 ^ (n * k) := by
    -- Biject `BadC` onto `BadB` via transpose `C ↦ C.transpose`.
    have heq : BadC.card = BadB.card := by
      refine Finset.card_bij (fun C _ => C.transpose) ?_ ?_ ?_
      · intro C hC
        rcases (Finset.mem_filter.mp hC).2 with ⟨J, hJ, hRk⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, J, hJ, ?_⟩
        have htr : subRows C.transpose (embOf J hJ) =
            (subCols C (embOf J hJ)).transpose := by
          ext i j; rfl
        rw [htr, Matrix.rank_transpose]; exact hRk
      · intro C1 _ C2 _ h; exact Matrix.transpose_injective h
      · intro B hB
        rcases (Finset.mem_filter.mp hB).2 with ⟨I, hI, hRk⟩
        refine ⟨B.transpose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, ?_⟩,
          Matrix.transpose_transpose B⟩
        have htr : subCols B.transpose (embOf I hI) =
            (subRows B (embOf I hI)).transpose := by
          ext i j; rfl
        rw [htr, Matrix.rank_transpose]; exact hRk
    rw [heq]; exact hBadB_card
  let BadW := Finset.univ.filter fun BC : Matrix (Fin n) (Fin k) (ZMod 2) ×
    Matrix (Fin k) (Fin n) (ZMod 2) => 8 * matWeightZ2 (BC.1 * BC.2) < 3 * n ^ 2
  have hBadW_card : 4 * BadW.card < 2 ^ (2 * n * k) := by
    have hcheb := bf13_chebyshev_weight_tail (n := n) (k := k)
      (Nat.one_le_pow _ _ (by decide)) (by dsimp only [k]; omega)
    have hn_ge : (1024 : Rat) ≤ (n : Rat) := by
      have : 1024 ≤ 2 ^ t := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht; simpa using this
      exact_mod_cast this
    have h2k_ge : (1024 : Rat) ≤ (2 : Rat) ^ k := by
      have : 1024 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [k]; omega : 10 ≤ k)
        simpa using this
      exact_mod_cast this
    have hlt_q : 64 / (n : Rat) ^ 2 + 128 / ((n : Rat) * (2 : Rat) ^ k) < 1 / 4 := by
      have h1 : 64 / (n : Rat) ^ 2 ≤ 64 / 1024 ^ 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have h2 : 128 / ((n : Rat) * (2 : Rat) ^ k) ≤ 128 / (1024 * 1024) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    have hlt2 : (BadW.card : Rat) / (2 : Rat) ^ (2 * n * k) < 1 / 4 := lt_of_le_of_lt hcheb hlt_q
    have hpos : (0 : Rat) < (2 : Rat) ^ (2 * n * k) := by positivity
    have hmul : 4 * (BadW.card : Rat) < (2 : Rat) ^ (2 * n * k) := by
      rw [div_lt_iff₀ hpos] at hlt2; linarith
    exact_mod_cast hmul
  -- Total bad pairs `< |Ω|`, so a good `(B, C)` exists.
  let AllBad := (BadB ×ˢ (Finset.univ : Finset (Matrix (Fin k) (Fin n) (ZMod 2)))) ∪
    ((Finset.univ : Finset (Matrix (Fin n) (Fin k) (ZMod 2))) ×ˢ BadC) ∪ BadW
  have hAllBad_lt : AllBad.card <
      Fintype.card (Matrix (Fin n) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2)) := by
    have hcard_mat : (Finset.univ : Finset (Matrix (Fin n) (Fin k) (ZMod 2))).card = 2 ^ (n * k) := by
      rw [Finset.card_univ]; change Fintype.card (Fin n → Fin k → ZMod 2) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, Nat.mul_comm]
    have hcard_matC : (Finset.univ : Finset (Matrix (Fin k) (Fin n) (ZMod 2))).card = 2 ^ (n * k) := by
      rw [Finset.card_univ]; change Fintype.card (Fin k → Fin n → ZMod 2) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    have hcard_tot : Fintype.card (Matrix (Fin n) (Fin k) (ZMod 2) ×
        Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (2 * n * k) := by
      rw [Fintype.card_prod, ← Finset.card_univ, ← Finset.card_univ, hcard_mat, hcard_matC, ← pow_add]
      congr 1; ring
    have hpow2 : 2 ^ (2 * n * k) = 2 ^ (n * k) * 2 ^ (n * k) := by
      rw [← pow_add]; congr 1; ring
    have hle_sum : AllBad.card ≤
        BadB.card * 2 ^ (n * k) + 2 ^ (n * k) * BadC.card + BadW.card := by
      calc AllBad.card
          ≤ ((BadB ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ BadC)).card + BadW.card :=
              Finset.card_union_le _ _
        _ ≤ (BadB ×ˢ Finset.univ).card + (Finset.univ ×ˢ BadC).card + BadW.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = BadB.card * 2 ^ (n * k) + 2 ^ (n * k) * BadC.card + BadW.card := by
              rw [Finset.card_product, Finset.card_product, hcard_mat, hcard_matC]
    rw [hcard_tot]
    have h1 : 4 * (BadB.card * 2 ^ (n * k)) < 2 ^ (2 * n * k) := by
      rw [hpow2, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hBadB_card (Nat.pow_pos (by decide))
    have h2 : 4 * (2 ^ (n * k) * BadC.card) < 2 ^ (2 * n * k) := by
      rw [hpow2, Nat.mul_comm (2 ^ (n * k)) BadC.card, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hBadC_card (Nat.pow_pos (by decide))
    omega
  have hex_good : (Finset.univ \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsub : Finset.univ ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle; omega
  rcases hex_good with ⟨⟨B, C⟩, hBC⟩
  have hnotBad : (B, C) ∉ AllBad := (Finset.mem_sdiff.mp hBC).2
  have hnotB : B ∉ BadB := fun h => hnotBad (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)))
  have hnotC : C ∉ BadC := fun h => hnotBad (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)))
  have hnotW : (B, C) ∉ BadW := fun h => hnotBad (Finset.mem_union_right _ h)
  have hweight : 3 * n ^ 2 ≤ 8 * matWeightZ2 (B * C) := by
    simp only [BadW, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotW
    exact hnotW
  have hsub_rk2 : ∀ (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k),
      2 ≤ (subRows B (embOf I hI) * subCols C (embOf J hJ)).rank := by
    intro I J hI hJ
    have hrB : r < (subRows B (embOf I hI)).rank := by
      by_contra hle; exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, Nat.le_of_not_lt hle⟩)
    have hrC : r < (subCols C (embOf J hJ)).rank := by
      by_contra hle; exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, J, hJ, Nat.le_of_not_lt hle⟩)
    have hsylv := bf13_sylvester_rank_ineq (subRows B (embOf I hI)) (subCols C (embOf J hJ))
    omega
  have hsub_mul : ∀ (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) (a c : Fin k),
      (subRows B (embOf I hI) * subCols C (embOf J hJ)) a c = (B * C) (embOf I hI a) (embOf J hJ c) := by
    intro I J hI hJ a c
    simp [Matrix.mul_apply, subRows, subCols]
  refine ⟨B, C, ?_, ?_, hweight⟩
  · rintro ⟨I, J, hI, hJ, hall⟩
    have hI' : I.card = k := by dsimp only [k] at hI ⊢; omega
    have hJ' : J.card = k := by dsimp only [k] at hJ ⊢; omega
    rcases (bf13_rank_ge_two_not_mono (hsub_rk2 I J hI' hJ')).1 with ⟨a, c, h0⟩
    rw [hsub_mul] at h0
    have h1 := hall (embOf I hI' a) (I.orderEmbOfFin_mem hI' a) (embOf J hJ' c) (J.orderEmbOfFin_mem hJ' c)
    simp only [z2MatToBool, Matrix.of_apply, z2ToBool_eq_true_iff] at h1
    rw [h0] at h1; exact absurd h1 (by decide)
  · rintro ⟨I, J, hI, hJ, hall⟩
    have hI' : I.card = k := by dsimp only [k] at hI ⊢; omega
    have hJ' : J.card = k := by dsimp only [k] at hJ ⊢; omega
    rcases (bf13_rank_ge_two_not_mono (hsub_rk2 I J hI' hJ')).2 with ⟨a, c, h1⟩
    rw [hsub_mul] at h1
    have h0 := hall (embOf I hI' a) (I.orderEmbOfFin_mem hI' a) (embOf J hJ' c) (J.orderEmbOfFin_mem hJ' c)
    simp only [Matrix.of_apply, Bool.not_eq_true', z2MatToBool, z2ToBool, h1] at h0
    exact absurd h0 (by decide)

private theorem lupanov_block_bounds {t : Nat} (ht : 10 ≤ t) :
    let b := t / 2
    let q := (5 * t + b - 1) / b
    1 ≤ b ∧ q ≤ 11 ∧ b * 2 ^ b ≤ 2 ^ t ∧ 2 ^ b ≤ 2 ^ t ∧ 40 * t ≤ 2 ^ t := by
  intro b q
  have hb : 1 ≤ b := by dsimp only [b]; omega
  have hq : q ≤ 11 := by
    dsimp only [q, b]
    have hnum : 5 * t + t / 2 - 1 < 12 * (t / 2) := by omega
    have hdiv := Nat.div_lt_of_lt_mul (by linarith : 5 * t + t / 2 - 1 < (t / 2) * 12)
    omega
  have hb2b : b * 2 ^ b ≤ 2 ^ t := by
    have hb_le : b ≤ t - b := by dsimp only [b]; omega
    have h1 : b ≤ 2 ^ b := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ b ≤ 2 ^ (t - b) := Nat.pow_le_pow_right (by decide) hb_le
    calc b * 2 ^ b ≤ 2 ^ (t - b) * 2 ^ b := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = 2 ^ (t - b + b) := (Nat.pow_add 2 (t - b) b).symm
      _ = 2 ^ t := by congr 1; omega
  have h2b : 2 ^ b ≤ 2 ^ t :=
    (Nat.le_mul_of_pos_left (2 ^ b) (by omega : 0 < b)).trans hb2b
  have h40 : 40 * t ≤ 2 ^ t := by
    have haux : ∀ m ≥ 10, 40 * m ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ihm => rw [Nat.pow_succ, Nat.mul_two]; omega
    exact haux t ht
  exact ⟨hb, hq, hb2b, h2b, h40⟩

/-- **BF13 Theorem 4 & Corollary 2 (Unbounded-Depth `λ(n), ρ(n) = Ω(n / log₂² n)` Separation):**
For every `t ≥ 10` (`n = 2 ^ t`), there exists an `n × n` matrix `A` over `ZMod 2` such that:
1. `A` admits a general `XOR` circuit (`F2LinearCircuit`) of size `≤ 44 * n`.
2. Every `BF13ORCircuit` computing `A` satisfies `n ^ 2 ≤ 200 * t ^ 2 * D.size`
   (`C_∨(A) / C_⊕(A) ≥ n / (8800 * log₂² n)`).
3. Every cancellation-free `F2LinearCircuit` computing `A` satisfies `n ^ 2 ≤ 200 * t ^ 2 * D.size`
   (`C_{CF}(A) / C_⊕(A) ≥ n / (8800 * log₂² n)`). -/
theorem bf13_thm4_and_cor2_unbounded_sep {t : Nat} (ht : 10 ≤ t) :
    let n := 2 ^ t
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2),
      (∃ C : F2LinearCircuit, C.WellFormed ∧ C.size ≤ 44 * n ∧ C.ComputesMatrix A) ∧
      (∀ D : BF13ORCircuit, D.WellFormed → D.ComputesZ2Matrix A →
        n ^ 2 ≤ 200 * t ^ 2 * D.size) ∧
      (∀ D : F2LinearCircuit, D.WellFormed → IsCancellationFree D → D.ComputesMatrix A →
        n ^ 2 ≤ 200 * t ^ 2 * D.size) := by
  intro n
  let k := 5 * t
  rcases bf13_ramsey_dense_matrix_exists ht with ⟨B, C, hfreeA, _, hweight⟩
  rcases lupanov_block_bounds ht with ⟨hb, hq, hb2b, h2b, h40⟩
  let b := t / 2
  let q := (k + b - 1) / b
  rcases bf13_lupanov_col_cf hb B with ⟨CB, hwfB, _, hszB, hcompB⟩
  rcases bf13_lupanov_row_cf hb C with ⟨CC, hwfC, _, hszC, hcompC⟩
  rcases compF2Linear_computesMatrix hwfC hwfB hcompC hcompB with ⟨Ccomp, hwfComp, hszComp, hcompComp⟩
  have hor_lb : ∀ D : BF13ORCircuit, D.WellFormed → D.ComputesZ2Matrix (B * C) →
      n ^ 2 ≤ 200 * t ^ 2 * D.size := by
    intro D hwfD hcompD
    have hlem1 := bf13_lem1_nmpw_or_gate_lb (by omega) hfreeA hwfD hcompD
    have hkm : k - 1 ≤ k := Nat.sub_le k 1
    have hle1 : 2 * (k - 1) * (k - 1) * D.size ≤ 2 * k * k * D.size := by
      have h1 : (k - 1) * (k - 1) ≤ k * k := Nat.mul_le_mul hkm hkm
      nlinarith
    have hle2 : (k - 1) * n ≤ k * n := Nat.mul_le_mul_right n hkm
    have h8kn : 8 * (k * n) ≤ n ^ 2 := by
      have : 8 * (k * n) = (40 * t) * n := by dsimp only [k]; ring
      rw [this, sq]; exact Nat.mul_le_mul_right n h40
    have hkk : 16 * (k * k * D.size) = 2 * (200 * t ^ 2 * D.size) := by dsimp only [k]; ring
    have hassoc : 2 * k * k * D.size = 2 * (k * k * D.size) := by ring
    dsimp only [matWeightZ2] at hweight
    dsimp only [k, n] at hle1 hle2 h8kn hkk hassoc hweight ⊢
    omega
  refine ⟨B * C, ⟨Ccomp, hwfComp, ?_, hcompComp⟩, hor_lb, ?_⟩
  · rw [hszComp]
    have h1 : CB.size ≤ 22 * n := by
      have ha : q * 2 ^ b ≤ 11 * n := Nat.mul_le_mul hq h2b
      have hc : n * q ≤ 11 * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq
      dsimp only [q, k, b, n] at ha hc ⊢; omega
    have h2 : CC.size ≤ 22 * n := by
      have ha : q * (n + b * 2 ^ b) ≤ 11 * (n + n) :=
        Nat.mul_le_mul hq (Nat.add_le_add_left hb2b _)
      dsimp only [q, k, b, n] at ha ⊢; omega
    omega
  · intro D hwfD hcfD hcompD
    have hor := bf13_prop1_or_le_cf hwfD hcfD hcompD
    rw [← hor.2.1]
    exact hor_lb (toORCircuit D) hor.1 hor.2.2

/-- **BF13 Theorem 9 (Constant-Depth `d ≥ 4`: `λ^d(n) = Ω(n / log₂² n)` Separation):**
For every `t ≥ 10` (`n = 2 ^ t`) and every depth `d ≥ 4`, there exists an `n × n` matrix `A`
admitting a depth-`d` `XORCircuit` with `≤ 44 * n` wires, while every unbounded-fan-in
`DepthORCircuit` (of arbitrary depth) computing `A` requires `3 * n ^ 2 ≤ 200 * t ^ 2 * D.wireCount`. -/
theorem bf13_thm9_const_depth_d_ge_4 {t d : Nat} (ht : 10 ≤ t) (hd : 4 ≤ d) :
    let n := 2 ^ t
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2),
      (∃ (N : Nat) (C : XORCircuit n n N),
        C.HasDepth d ∧ C.wireCount ≤ 44 * n ∧
        ∀ (x : Fin n → ZMod 2) (o : Fin n), C.evalZ2 x o = A.mulVec x o) ∧
      (∀ (N : Nat) (D : DepthORCircuit n n N),
        D.ComputesBoolMatrix (z2MatToBool A) → 3 * n ^ 2 ≤ 200 * t ^ 2 * D.wireCount) := by
  intro n
  let k := 5 * t
  rcases bf13_ramsey_dense_matrix_exists ht with ⟨B, C, hfreeA, _, hweight⟩
  rcases lupanov_block_bounds ht with ⟨hb, hq, hb2b, _, _⟩
  let b := t / 2
  let q := (k + b - 1) / b
  rcases bf13_lupanov_depth2_col hb B with ⟨NB, CB, hdepB, hwcB, hcompB⟩
  rcases bf13_lupanov_depth2_row hb C with ⟨NC, CC, hdepC, hwcC, hcompC⟩
  have hcomp_dep4 : (CC.comp CB).HasDepth 4 := CC.comp_hasDepth CB hdepC hdepB
  have hcomp_depd : (CC.comp CB).HasDepth d := by
    rcases hcomp_dep4 with ⟨L, hmono, hle⟩
    exact ⟨L, hmono, fun v => (hle v).trans hd⟩
  refine ⟨B * C, ⟨NC + NB, CC.comp CB, hcomp_depd, ?_, ?_⟩, ?_⟩
  · rw [CC.comp_wireCount CB]
    have h1 : CB.wireCount ≤ 22 * n := by
      have ha : q * b * 2 ^ b ≤ 11 * n := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul hq hb2b
      have hc : n * q ≤ 11 * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq
      dsimp only [q, k, b, n] at ha hc ⊢; omega
    have h2 : CC.wireCount ≤ 22 * n := by
      have ha : q * b * 2 ^ b ≤ 11 * n := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul hq hb2b
      have hc : n * q ≤ 11 * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq
      dsimp only [q, k, b, n] at ha hc ⊢; omega
    omega
  · intro x o
    rw [CC.comp_evalZ2 CB x o, hcompB]
    have hvec : CC.evalZ2 x = C.mulVec x := funext fun r => hcompC x r
    rw [hvec, Matrix.mulVec_mulVec]
  · intro N D hcompD
    have hlem1 := bf13_lem1_nmpw_depth_wire_lb (by omega) hfreeA D hcompD
    have hkm : k - 1 ≤ k := Nat.sub_le k 1
    have hle : (k - 1) * (k - 1) * D.wireCount ≤ k * k * D.wireCount :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hkm hkm)
    have hkk : 8 * (k * k * D.wireCount) = 200 * t ^ 2 * D.wireCount := by dsimp only [k]; ring
    dsimp only [matWeightZ2] at hweight
    dsimp only [k, n] at hle hkk hweight ⊢
    omega

/-- **BF13 Theorem 9 (Depth-2 `λ^2(n) = Ω(n / log₂³ n)` Separation, Zero-Black-Box):**
For every `t ≥ 10` (`n = 2 ^ t`), there exists an `n × n` matrix `A` admitting a depth-`2`
`XORCircuit` with `≤ 10 * t * n` wires (direct composition of two depth-1 bipartite circuits on
`C` and `B`), while every `DepthORCircuit` computing `A` requires
`3 * n ^ 2 ≤ 200 * t ^ 2 * D.wireCount` (`λ^2(n) ≥ 3 * n / (2000 * log₂³ n)`). -/
theorem bf13_thm9_depth2_sep {t : Nat} (ht : 10 ≤ t) :
    let n := 2 ^ t
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2),
      (∃ (N : Nat) (C : XORCircuit n n N),
        C.HasDepth 2 ∧ C.wireCount ≤ 10 * t * n ∧
        ∀ (x : Fin n → ZMod 2) (o : Fin n), C.evalZ2 x o = A.mulVec x o) ∧
      (∀ (N : Nat) (D : DepthORCircuit n n N),
        D.ComputesBoolMatrix (z2MatToBool A) → 3 * n ^ 2 ≤ 200 * t ^ 2 * D.wireCount) := by
  intro n
  let k := 5 * t
  rcases bf13_ramsey_dense_matrix_exists ht with ⟨B, C, hfreeA, _, hweight⟩
  rcases bf13_depth1_xor_circuit B with ⟨CB, hdepB, hwcB, hcompB⟩
  rcases bf13_depth1_xor_circuit C with ⟨CC, hdepC, hwcC, hcompC⟩
  refine ⟨B * C, ⟨(n + k) + (k + n), CC.comp CB, CC.comp_hasDepth CB hdepC hdepB, ?_, ?_⟩, ?_⟩
  · rw [CC.comp_wireCount CB]
    have hsum : k * n + n * k = 10 * t * n := by dsimp only [k]; ring
    dsimp only [k, n] at hwcB hwcC hsum ⊢; omega
  · intro x o
    rw [CC.comp_evalZ2 CB x o, hcompB]
    have hvec : CC.evalZ2 x = C.mulVec x := funext fun r => hcompC x r
    rw [hvec, Matrix.mulVec_mulVec]
  · intro N D hcompD
    have hlem1 := bf13_lem1_nmpw_depth_wire_lb (by omega) hfreeA D hcompD
    have hkm : k - 1 ≤ k := Nat.sub_le k 1
    have hle : (k - 1) * (k - 1) * D.wireCount ≤ k * k * D.wireCount :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hkm hkm)
    have hkk : 8 * (k * k * D.wireCount) = 200 * t ^ 2 * D.wireCount := by dsimp only [k]; ring
    dsimp only [matWeightZ2] at hweight
    dsimp only [k, n] at hle hkk hweight ⊢
    omega

end PNP.BF13RamseyRankCancellationSepTheorem
