/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPPST24TransversalTreeCore
import PNP.GPPST24MonotoneAndFullnessRecurrence
import PNP.GPPST24LocalEnumAndMajorityLBTheorem
import PNP.Allender89QuasipolyTC0AndSharpnessTheorem
import PNP.Depth3ThresholdCircuitCore
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Local Enumeration and `Σ_3^3(Maj_n)` Lower Bound Atlas

This module integrates the three modules formalizing Sections 1–5 of Mohit Gurumukhani,
Ramamohan Paturi, Pavel Pudlák, Michael Saks, and Navid Talebanfard,
*Local Enumeration and Majority Lower Bounds*, in *39th Computational Complexity Conference
(CCC 2024)*, LIPIcs vol. 300, pp. 17:1–17:25 (`https://doi.org/10.4230/LIPIcs.CCC.2024.17` ,
`https://doi.org/10.48550/arXiv.2403.09134`), with the repository's depth-3 threshold circuit,
`Allender89` contrast, and complexity-barrier infrastructure:

1. **Depth-3 Threshold Bridge & `Allender89` Contrast (`Section 1`):**
   - `sigma3KCircuit_to_depth3Circuit` compiles any `C : Sigma3KCircuit n k` into an explicit
     `PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)` computing `C.eval` with
     `BottomFaninLe k`, `IsMajTop`, `s = C.size`, `size = C.totalSize`, and `topWeight ≤ 4 * C.size + 1`.
   - `gppst24_vs_allender89_maj_contrast` pairs the exponential `(1251 / 1000)^n / (6 * (n + 1)^2)`
     `Σ_3^3(Maj_n)` lower bound (`gppst24_corollary5_maj_sigma3_3_lb_explicit`) with Allender (1989)'s
     quasipolynomial `AC⁰ ⊆ qTC⁰_3` upper bound (`allender89_ac0_in_depth3_quasipoly_maj`) and
     linear-size depth-2 `MAJ ∘ MAJ` circuit for `PARITY_n` (`parity_exact_depth2_maj_size`).

2. **Unified Theorems & Errata Regression Bundle (`Section 2`):**
   - `gppst24_unified_theorems` packages `Theorem 4` (`gppst24_theorem4_local_enum_3`,
     `card_alphaMinimal_le_thm4`), `Proposition 3` (`gppst24_proposition3_sigma3_cover`),
     `Corollary 5` (`gppst24_corollary5_maj_sigma3_3_lb`), `Theorem 6`
     (`gppst24_theorem6_bounded_pos_enum`, `gppst24_theorem6_bounded_neg_enum`), and the
     hypergraph Turán bound `R^+(n, t, 3)` (`gppst24_turan_RPlus_three_bound`).
   - `gppst24_errata_regression_bundle` provides machine-checked witnesses for every repaired
     edge case across the paper: `Theorem 4` rational base `1.598136... ∈ (1598/1000, 15982/10000)`
     and `1.251 * 1.5982 ≤ 2`, `(0, 2, 1)` `H1z < H2z` and `(3, 2, 1)` `Q1` bounds, `Prop 57`
     `-` sign (`binEntropy (1/2) = 1` vs `0`), early `⊥`-leaf `shootCounters` witness at
     `(n = 12, t = 5, ℓ = 3)`, odd `n = 11` `maj` coordinate restriction via
     `restrictCircuitLastTrue`, and `B1_mul_G_le` subsumption of `(0, 0, 2)`.

3. **Complexity-Barrier Synthesis (`Section 3`):**
   - Consistency-free bridges connect the unconditional `Σ_3^3(Maj_n)` and local-enumeration
     bounds with `three_barriers_p_vs_np_synthesis`,
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`, and `seven_way_not_inP_satWord_equivalence`.
   - `gppst24_grand_barrier_synthesis` isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to the final `four_barrier_and_escape_route_synthesis` capstone.
-/

set_option autoImplicit false

namespace PNP.GPPST24LocalEnumMajorityAtlas

open scoped BigOperators
open PNP.Boppana86
open PNP.GPPST24TransversalTreeCore
open PNP.GPPST24MonotoneAndFullnessRecurrence
open PNP.GPPST24LocalEnumAndMajorityLBTheorem

/-! ## Section 1: Depth-3 Threshold Bridge & `Allender89` Contrast -/

section Depth3AndAllenderBridge

private noncomputable def negClauseGate {n : ℕ} (cl : PNP.IPZSparsificationCore.Clause n) :
    PNP.Depth3ThresholdCircuitCore.AndGate (Fin n) :=
  cl.toList.map fun l => { var := l.var, pol := !l.val }

private lemma negClauseGate_length {n : ℕ} (cl : PNP.IPZSparsificationCore.Clause n) :
    (negClauseGate cl).length = cl.card := by
  unfold negClauseGate
  rw [List.length_map, Finset.length_toList]

private lemma negClauseGate_eval_eq_true {n : ℕ} (cl : PNP.IPZSparsificationCore.Clause n)
    (x : Fin n → Bool) :
    (negClauseGate cl).eval x = true ↔ ¬ PNP.IPZSparsificationCore.clauseHolds x cl := by
  rw [PNP.Depth3ThresholdCircuitCore.AndGate.eval_eq_true_iff]
  unfold negClauseGate PNP.IPZSparsificationCore.clauseHolds
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, not_exists, not_and]
  constructor
  · intro h l hl hval
    have hneg := h l hl
    rw [hval] at hneg
    cases l.val <;> simp at hneg
  · intro h l hl
    have hne := h l hl
    cases hx : x l.var <;> cases hv : l.val <;> simp_all

private noncomputable def cnfMidGate {n : ℕ} (φ : PNP.IPZSparsificationCore.CNF n) :
    PNP.Depth3ThresholdCircuitCore.MidGate (Fin n) where
  fanin := φ.card
  ands := fun i => negClauseGate (φ.toList[i.1]'(by rw [Finset.length_toList]; exact i.isLt))
  φ := fun c => decide (c = 0)

private lemma cnfMidGate_eval_eq_true {n : ℕ} (φ : PNP.IPZSparsificationCore.CNF n)
    (x : Fin n → Bool) :
    (cnfMidGate φ).eval x = true ↔ PNP.IPZSparsificationCore.cnfHolds x φ := by
  unfold PNP.Depth3ThresholdCircuitCore.MidGate.eval cnfMidGate
    PNP.Depth3ThresholdCircuitCore.MidGate.count
  simp only [decide_eq_true_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_imp_iff]
  constructor
  · intro h cl hcl
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hcl)
    have hidx' : idx < φ.card := by simpa [Finset.length_toList] using hidx
    have hnot := @h ⟨idx, hidx'⟩
    rw [negClauseGate_eval_eq_true] at hnot
    dsimp only at hnot
    have hhold : PNP.IPZSparsificationCore.clauseHolds x (φ.toList[idx]'hidx) := by
      by_contra hn
      exact hnot hn
    rwa [hget] at hhold
  · intro h i
    rw [negClauseGate_eval_eq_true, not_not]
    exact h _ (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact i.isLt)))

private lemma sum_fin_list_map_card {n : ℕ} (L : List (PNP.IPZSparsificationCore.CNF n)) :
    (∑ j : Fin L.length, (L[j.1]'j.isLt).card) = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
      rw [ih]

/-- Compile any `C : Sigma3KCircuit n k` into an explicit depth-3 circuit
`PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)` computing `C.eval` with `BottomFaninLe k`,
`IsMajTop`, `s = C.size`, `size = C.totalSize`, and `topWeight ≤ 4 * C.size + 1`. -/
noncomputable def sigma3KCircuit_to_depth3Circuit {n k : ℕ} (C : Sigma3KCircuit n k) :
    PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n) where
  s := C.clauses.length
  mid := fun j => cnfMidGate (C.clauses[j.1]'j.isLt)
  wt := fun _ => 1
  θ := 1

/-- Semantic equivalence and size/fan-in preservation of `sigma3KCircuit_to_depth3Circuit`. -/
theorem sigma3KCircuit_to_depth3Circuit_spec {n k : ℕ} (C : Sigma3KCircuit n k) :
    let D := sigma3KCircuit_to_depth3Circuit C
    D.Computes C.eval ∧
    D.BottomFaninLe k ∧
    D.IsMajTop ∧
    D.s = C.size ∧
    D.size = C.totalSize ∧
    D.topWeight ≤ 4 * C.size + 1 := by
  intro D
  have hcomp : D.Computes C.eval := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [Sigma3KCircuit.eval_eq_true_iff]
    unfold PNP.Depth3ThresholdCircuitCore.Depth3Circuit.eval
      PNP.Depth3ThresholdCircuitCore.Depth3Circuit.linForm
    dsimp only [D, sigma3KCircuit_to_depth3Circuit]
    simp only [one_mul, decide_eq_true_eq]
    have hnn : ∀ j : Fin C.clauses.length,
        0 ≤ PNP.Depth3ThresholdCircuitCore.boolInt
          ((cnfMidGate (C.clauses[j.1]'j.isLt)).eval x) := fun j => by
      unfold PNP.Depth3ThresholdCircuitCore.boolInt
      split_ifs <;> decide
    constructor
    · intro hsum
      by_contra hnone
      push Not at hnone
      have hzero : ∀ j : Fin C.clauses.length,
          PNP.Depth3ThresholdCircuitCore.boolInt
            ((cnfMidGate (C.clauses[j.1]'j.isLt)).eval x) = 0 := fun j => by
        have hnot_holds : ¬ PNP.IPZSparsificationCore.cnfHolds x (C.clauses[j.1]'j.isLt) :=
          hnone _ (List.getElem_mem j.isLt)
        have hfalse : (cnfMidGate (C.clauses[j.1]'j.isLt)).eval x ≠ true := by
          rw [ne_eq, cnfMidGate_eval_eq_true]
          exact hnot_holds
        simp [PNP.Depth3ThresholdCircuitCore.boolInt, Bool.eq_false_iff.mpr hfalse]
      have hsum0 : (∑ j : Fin C.clauses.length,
          PNP.Depth3ThresholdCircuitCore.boolInt
            ((cnfMidGate (C.clauses[j.1]'j.isLt)).eval x)) = 0 :=
        Finset.sum_eq_zero fun j _ => hzero j
      have hbot : (1 : ℤ) ≤ 0 := hsum0 ▸ hsum
      norm_num at hbot
    · rintro ⟨φ, hφC, hholds⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hφC
      have hev : (cnfMidGate (C.clauses[idx]'hidx)).eval x = true := by
        rw [cnfMidGate_eval_eq_true, hget]
        exact hholds
      have h1 : PNP.Depth3ThresholdCircuitCore.boolInt
          ((cnfMidGate (C.clauses[idx]'hidx)).eval x) = 1 := by
        simp [PNP.Depth3ThresholdCircuitCore.boolInt, hev]
      have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ (⟨idx, hidx⟩ :
        Fin C.clauses.length))
      dsimp only at hle
      exact h1 ▸ hle
  have hfanin : D.BottomFaninLe k := by
    intro j a
    dsimp only [D, sigma3KCircuit_to_depth3Circuit, cnfMidGate]
    rw [negClauseGate_length]
    exact C.fanin_le (C.clauses[j.1]'j.isLt) (List.getElem_mem j.isLt) _
      (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact a.isLt)))
  have hmajTop : D.IsMajTop := fun _ => rfl
  have hs : D.s = C.size := rfl
  have hsize : D.size = C.totalSize := by
    unfold PNP.Depth3ThresholdCircuitCore.Depth3Circuit.size Sigma3KCircuit.totalSize
    dsimp only [D, sigma3KCircuit_to_depth3Circuit, cnfMidGate]
    congr 1
    exact sum_fin_list_map_card C.clauses
  have hwt : D.topWeight ≤ 4 * C.size + 1 :=
    D.topWeight_le_of_majTop hmajTop (by dsimp only [D, sigma3KCircuit_to_depth3Circuit]; norm_num)
      (by simp [D, sigma3KCircuit_to_depth3Circuit])
  exact ⟨hcomp, hfanin, hmajTop, hs, hsize, hwt⟩

/-- **Sharp Contrast with `Allender89` Quasipolynomial `qTC⁰_3` and `PARITY_n`:**
1. Every `Σ_3^3` circuit computing `Maj_n` requires exponential top fan-in
   `≥ (1251 / 1000)^n / (6 * (n + 1)^2)` and compiles via `sigma3KCircuit_to_depth3Circuit` into
   an equivalent `Depth3Circuit` with `BottomFaninLe 3` and `IsMajTop`.
2. In contrast, Allender (1989) places every depth-`d`, size-`s` `AC⁰` circuit inside quasipolynomial
   depth-3 `MAJ ∘ MAJ ∘ AND` (`allender89_ac0_in_depth3_quasipoly_maj`) and realizes `PARITY_n` in
   linear-size depth-2 `MAJ ∘ MAJ` (`parity_exact_depth2_maj_size`, `maxAndFanIn ≤ 1`). -/
theorem gppst24_vs_allender89_maj_contrast :
    (∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      (∀ x : Fin n → Bool, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (6 * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ) ∧
      (sigma3KCircuit_to_depth3Circuit C).Computes C.eval ∧
      (sigma3KCircuit_to_depth3Circuit C).BottomFaninLe 3) ∧
    (∀ {n d : ℕ} (C : PNP.Allender89ProbGF2PolyAndParityCore.AC0Circuit n d),
      ∃ M : PNP.Allender89Depth3ThresholdCollapseCore.Depth3MAJCircuit n,
        M.WellFormed ∧ (∀ x : Fin n → Bool, M.eval x = C.eval x) ∧
        M.maxAndFanIn ≤ PNP.Allender89QuasipolyTC0AndSharpnessTheorem.allender89DegBound d C.size ∧
        M.totalSize ≤
          PNP.Allender89QuasipolyTC0AndSharpnessTheorem.allender89SizeBound n d C.size) ∧
    (∀ n : ℕ,
      ∃ M : PNP.Allender89Depth3ThresholdCollapseCore.Depth3MAJCircuit n,
        M.WellFormed ∧
        (∀ x : Fin n → Bool,
          M.eval x = PNP.Allender89QuasipolyTC0AndSharpnessTheorem.parityFn n x) ∧
        M.maxAndFanIn ≤ 1 ∧ M.totalSize ≤ 2 * n + 2) := by
  refine ⟨fun n C hcomp => ?_, fun {n d} C => ?_, fun n => ?_⟩
  · have hspec := sigma3KCircuit_to_depth3Circuit_spec C
    exact ⟨gppst24_corollary5_maj_sigma3_3_lb_explicit n C hcomp, hspec.1, hspec.2.1⟩
  · obtain ⟨M, hwf, hev, hand, _, _, htot⟩ :=
      PNP.Allender89QuasipolyTC0AndSharpnessTheorem.allender89_ac0_in_depth3_quasipoly_maj C
    exact ⟨M, hwf, hev, hand, htot⟩
  · obtain ⟨hwf, hev, hand, _, _, _, htot⟩ :=
      PNP.Allender89QuasipolyTC0AndSharpnessTheorem.parity_exact_depth2_maj_size n
    exact ⟨_, hwf, hev, hand, htot⟩

end Depth3AndAllenderBridge

/-! ## Section 2: Unified Theorems & Errata Regression Bundle -/

section UnifiedAndRegression

/-- **Unified GPPST '24 Theorems (`gppst24_unified_theorems`):**
Packages `Theorem 4` (`Enum(3, t)` survival bound and arbitrary-`α` local enumeration),
`Proposition 3` (`Maj_{2m}` minimal-transversal cover), `Corollary 5` (`Σ_3^3(Maj_n)`
exponential lower bound for all `n`), `Theorem 6` (bounded-positive and bounded-negative
minimal-solution enumeration `(18204 / 10000)^n * (2n + 2)`), and the hypergraph Turán bound
`R^+(n, t, 3)`. -/
theorem gppst24_unified_theorems :
    (∀ (n t : ℕ) (F : PNP.IPZSparsificationCore.CNF n),
      PNP.IPZSparsificationCore.IsKCNF 3 F → tau F = t → 2 * t ≤ n →
      (3 * t ≤ n → canonicalSigma F ≤ (3 : ℝ) ^ t) ∧
      (canonicalSigma F ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1))) ∧
    (∀ {n t : ℕ} (F : PNP.IPZSparsificationCore.CNF n) (α : PNP.IPZSparsificationCore.Assignment n),
      PNP.IPZSparsificationCore.IsKCNF 3 F → 2 * t ≤ n →
      ((Finset.univ.filter fun β : PNP.IPZSparsificationCore.Assignment n =>
          PNP.IPZSparsificationCore.cnfHolds β F ∧ hammingDist β α ≤ t ∧
          IsMinimalTransversal (shiftCNF α F) (Finset.univ.filter fun i => β i ≠ α i)).card : ℝ) ≤
        (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) ∧
    (∀ {m : ℕ} (C : Sigma3KCircuit (2 * m) 3),
      (∀ x : Fin (2 * m) → Bool, C.eval x = maj (2 * m) x) →
      (2 * m).choose m ≤
        ∑ φ ∈ C.clauses.toFinset.filter (fun φ => tau φ = m), (minTransversals φ).card) ∧
    (∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ ∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      n₀ ≤ n → (∀ x, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (c₀ * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ)) ∧
    (∀ {n : ℕ} (F : PNP.IPZSparsificationCore.CNF n),
      (∀ C ∈ F, (negVars C).card ≤ 3) →
      ((allMaximalSatSets F).card : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2)) ∧
    (∀ (n t : ℕ),
      (3 * t ≤ n → (RPlus n t 3 : ℝ) ≤ (3 : ℝ) ^ t) ∧
      (2 * t ≤ n → (RPlus n t 3 : ℝ) ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) ∧
      ((RPlus n t 3 : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2))) :=
  ⟨gppst24_theorem4_local_enum_3,
   fun F α hF h2t => card_alphaMinimal_le_thm4 F α hF h2t,
   fun C hcomp => (gppst24_proposition3_sigma3_cover C hcomp).2,
   gppst24_corollary5_maj_sigma3_3_lb,
   fun F hF => gppst24_theorem6_bounded_neg_enum F hF,
   gppst24_turan_RPlus_three_bound⟩

/-- **Errata Regression Bundle:**
Machine-checked witnesses pinning down every repaired edge case and proof subtlety:
1. **`Theorem 4` rational base truncation:** `(1598 / 1000)^6 < 3 * A1 * A2 < (15982 / 10000)^6`
   and `(1251 / 1000)^6 * (3 * A1 * A2) < 2^6` (confirming `1.598136... > 1.598` while
   `1.251 * 1.5982 < 2`).
2. **Repaired `H` & `Q1` formulas and `Prop 57` sign:** `H 0 2 1 = H1z 0 2 1 < H2z 0 2 1`,
   `H 3 2 1 < H1z 3 2 1`, `binEntropy (1 / 2) = 1`, and `+`-sign gives `0 ≠ 1`.
3. **Early `⊥`-leaf global invariant at `(n = 12, t = 5, ℓ = 3)`:** `3` disjoint `3`-sets give
   `(shootCounters hist).2.2 = 0 < 3 * 5 - 12`, satisfying `shootCounters_global_invariant`,
   and `1 ≤ G (3 * d) d` holds for all `d`.
4. **Odd-`n` `maj` restriction at `n = 11 = 2 * 5 + 1`:** `2 * ((11 + 1) / 2) = 12 > 11`, while
   `restrictCircuitLastTrue` maps any `Σ_3^3` circuit for `maj 11` to one of identical `.size`
   for `maj 10` (`2 * 5 ≤ 10`), yielding `(1251 / 1000)^11 / (6 * (11 + 1)^2) ≤ C.size`.
5. **Direct `(0, 0, 2)` subsumption (`B1_mul_G_le`):** `B1 * G (w - 1) (d - 1) ≤ G w d`. -/
theorem gppst24_errata_regression_bundle :
    -- (1) Exact `ℚ(√3)` bounds on `3 * A1 * A2 = Enum(3, n/2)^6`:
    ((1598 / 1000 : ℝ) ^ 6 < 3 * A1 * A2 ∧
      3 * A1 * A2 < (15982 / 10000 : ℝ) ^ 6 ∧
      (1251 / 1000 : ℝ) ^ 6 * (3 * A1 * A2) < (2 : ℝ) ^ 6) ∧
    -- (2) Repaired `H1z` / `Q1` witnesses and `Prop 57` binary entropy `-` sign:
    (H 0 2 1 = H1z 0 2 1 ∧ H1z 0 2 1 < H2z 0 2 1 ∧ H 3 2 1 < H1z 3 2 1 ∧
      binEntropy (1 / 2) = 1 ∧
      -(1 / 2 : ℝ) * Real.logb 2 (1 / 2) + (1 - 1 / 2) * Real.logb 2 (1 - 1 / 2) = 0) ∧
    -- (3) Early `⊥`-leaf counterexample witness (`n = 12, t = 5, ℓ = 3`) & `1 ≤ G (3*d) d`:
    ((∃ hist : List (Finset (Fin 12)),
        hist.length = 3 ∧ (∀ S ∈ hist, S.card ≤ 3) ∧
        (shootCounters hist).2.2 < 3 * 5 - 12 ∧
        (shootCounters hist).2.2 + (shootCounters hist).2.1 = 3 * hist.length) ∧
      (∀ d : ℕ, 1 ≤ G (3 * d) d)) ∧
    -- (4) Odd `n = 11` majority threshold vs `restrictCircuitLastTrue` reduction to `maj 10`:
    ((11 < 2 * ((11 + 1) / 2)) ∧
      ∀ C : Sigma3KCircuit 11 3, (∀ x, C.eval x = maj 11 x) →
        (∀ y : Fin 10 → Bool, (restrictCircuitLastTrue C).eval y = maj 10 y) ∧
        (restrictCircuitLastTrue C).size = C.size ∧
        (1251 / 1000 : ℝ) ^ 11 / (6 * ((11 : ℝ) + 1) ^ 2) ≤ (C.size : ℝ)) ∧
    -- (5) `Prop 44` `(0, 0, 2)` branch subsumed directly by `B1_mul_G_le`:
    (∀ {w d : ℕ}, 1 ≤ d → w ≤ 3 * d → w - 1 ≤ 3 * (d - 1) →
      B1 * G (w - 1) (d - 1) ≤ G w d) := by
  refine ⟨?_, ?_, ?_, ?_, fun hd hw hwm => B1_mul_G_le hd hw hwm⟩
  · obtain ⟨_, _, hsq, hlo, hhi⟩ := lamVal_props
    unfold A1 A2
    have hmul : 3 * (2 + lamVal) * (1 + 2 * lamVal) = 6 + 15 * lamVal + 6 * lamVal ^ 2 := by ring
    rw [hmul, hsq]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hb := base_order_props
    have hA1p : 0 < A1 := by linarith
    have hA2p : 0 < A2 := by linarith
    have hB1p : 0 < B1 := by linarith
    have h021 : H 0 2 1 = H1z 0 2 1 := by
      unfold H H1z
      simp [show (0 : ℕ) ≤ 2 by decide]
    have h1lt2 : H1z 0 2 1 < H2z 0 2 1 := by
      unfold H1z H2z
      norm_num
      have hsq_lt : A2 ^ 2 < A1 ^ 2 := by nlinarith
      have hpos2 : 0 < A2 ^ 2 := by positivity
      have hrew : A1 ^ 3 * (A2 ^ 2)⁻¹ * B1 = (A1 ^ 3 * B1) / A2 ^ 2 := by ring
      rw [hrew, lt_div_iff₀ hpos2]
      calc A1 * B1 * A2 ^ 2
          = (A1 * B1) * A2 ^ 2 := rfl
        _ < (A1 * B1) * A1 ^ 2 := mul_lt_mul_of_pos_left hsq_lt (mul_pos hA1p hB1p)
        _ = A1 ^ 3 * B1 := by ring
    have h321 : H 3 2 1 < H1z 3 2 1 := by
      have hH3 : H 3 2 1 = A2 * B1 := by
        unfold H
        have h1 : ¬ (3 : ℕ) ≤ 2 := by decide
        simp [h1]
      have h1z3 : H1z 3 2 1 = A1 * B1 := by unfold H1z; norm_num
      rw [hH3, h1z3]
      exact mul_lt_mul_of_pos_right (by linarith : A2 < A1) hB1p
    exact ⟨h021, h1lt2, h321, binEntropy_half_eq_one, binEntropy_plus_sign_half_eq_zero⟩
  · refine ⟨?_, fun d => one_le_G (3 * d) d⟩
    let S0 : Finset (Fin 12) := {0, 1, 2}
    let S1 : Finset (Fin 12) := {3, 4, 5}
    let S2 : Finset (Fin 12) := {6, 7, 8}
    let hist : List (Finset (Fin 12)) := [S0, S1, S2]
    have hcard : ∀ S ∈ hist, S.card ≤ 3 := by
      intro S hS
      simp only [hist, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl <;> decide
    have hsc : shootCounters hist = (0, 9, 0) := by
      have h0 : shootCounters ([] ++ [S0]) = (0, 3, 0) := by
        rw [shootCounters_append_singleton]
        decide
      have h1 : shootCounters ([S0] ++ [S1]) = (0, 6, 0) := by
        rw [shootCounters_append_singleton]
        simp only [List.nil_append] at h0
        rw [h0]
        decide
      have h2 : shootCounters ([S0, S1] ++ [S2]) = (0, 9, 0) := by
        rw [shootCounters_append_singleton]
        simp only [List.cons_append, List.nil_append] at h1
        rw [h1]
        decide
      simpa [hist] using h2
    refine ⟨hist, rfl, hcard, ?_, ?_⟩ <;> simp [hist, hsc]
  · refine ⟨by decide, fun C hcomp => ?_⟩
    refine ⟨fun y => ?_, restrictCircuitLastTrue_size C,
      gppst24_corollary5_maj_sigma3_3_lb_explicit 11 C hcomp⟩
    rw [restrictCircuitLastTrue_eval, hcomp (Fin.snoc y true)]
    exact maj_odd_snoc_true (m := 5) y

end UnifiedAndRegression

/-! ## Section 3: Complexity-Barrier Synthesis -/

section BarrierSynthesis

/-- **Consistency-Free Three-Barrier Bridge (`gppst24_with_three_barriers`):**
unites the unconditional `Σ_3^3(Maj_n)` exponential lower bound and `Enum(3, n/2)` local-enumeration
bound with `three_barriers_p_vs_np_synthesis` with zero arithmetic-consistency assumptions. -/
theorem gppst24_with_three_barriers :
    (∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ ∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      n₀ ≤ n → (∀ x, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (c₀ * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ)) ∧
    (∀ (n t : ℕ) (F : PNP.IPZSparsificationCore.CNF n),
      PNP.IPZSparsificationCore.IsKCNF 3 F → tau F = t → 2 * t ≤ n →
      canonicalSigma F ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) ∧
    ((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) :=
  ⟨gppst24_corollary5_maj_sigma3_3_lb,
   fun n t F hF htau h2t => (gppst24_theorem4_local_enum_3 n t F hF htau h2t).2,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩⟩

/-- **Consistency-Free Bounded-Arithmetic Witnessing Bridge (`gppst24_with_v0_vtc0_vnc1`):**
places the unconditional `Σ_3^3(Maj_n)` and `R^+(n, t, 3)` bounds alongside the
`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing landscape (`v0_vtc0_vnc1_unconditional_witnessing_contrast`)
with zero arithmetic-consistency assumptions. -/
theorem gppst24_with_v0_vtc0_vnc1 :
    (∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ ∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      n₀ ≤ n → (∀ x, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (c₀ * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ)) ∧
    (∀ n t : ℕ, (RPlus n t 3 : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2)) ∧
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) := by
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1
  exact ⟨gppst24_corollary5_maj_sigma3_3_lb,
    fun n t => (gppst24_turan_RPlus_three_bound n t).2.2,
    ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩⟩

/-- **Consistency-Free Equivalence Bridge (`gppst24_with_seven_way_not_inP`):**
packages the `Σ_3^3(Maj_n)` and `Enum(3, t)` bounds together with
`seven_way_not_inP_satWord_equivalence` with zero arithmetic-consistency assumptions. -/
theorem gppst24_with_seven_way_not_inP :
    (∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ ∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      n₀ ≤ n → (∀ x, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (c₀ * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ)) ∧
    (∀ (n t : ℕ) (F : PNP.IPZSparsificationCore.CNF n),
      PNP.IPZSparsificationCore.IsKCNF 3 F → tau F = t → 2 * t ≤ n →
      canonicalSigma F ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨gppst24_corollary5_maj_sigma3_3_lb,
   fun n t F hF htau h2t => (gppst24_theorem4_local_enum_3 n t F hF htau h2t).2,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Sole Isolated `Peano` Consistency Capstone (`gppst24_grand_barrier_synthesis`):**
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
synthesis theorem uniting `Theorem 4`, `Corollary 5`, `Theorem 6`, hypergraph Turán `R^+(n, t, 3)`,
and `four_barrier_and_escape_route_synthesis`. -/
theorem gppst24_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ ∀ (n : ℕ) (C : Sigma3KCircuit n 3),
      n₀ ≤ n → (∀ x, C.eval x = maj n x) →
      (1251 / 1000 : ℝ) ^ n / (c₀ * ((n : ℝ) + 1) ^ 2) ≤ (C.size : ℝ)) ∧
    (∀ (n t : ℕ) (F : PNP.IPZSparsificationCore.CNF n),
      PNP.IPZSparsificationCore.IsKCNF 3 F → tau F = t → 2 * t ≤ n →
      canonicalSigma F ≤ (15982 / 10000 : ℝ) ^ n * ((n : ℝ) + 1)) ∧
    (∀ {n : ℕ} (F : PNP.IPZSparsificationCore.CNF n),
      (∀ C ∈ F, (negVars C).card ≤ 3) →
      ((allMaximalSatSets F).card : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2)) ∧
    (∀ n t : ℕ, (RPlus n t 3 : ℝ) ≤ (18204 / 10000 : ℝ) ^ n * (2 * (n : ℝ) + 2)) ∧
    (PNP.OracleCounterexample.RelativizedQ1 = PNP.OracleCounterexample.RelativizedQ1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨gppst24_corollary5_maj_sigma3_3_lb,
    fun n t F hF htau h2t => (gppst24_theorem4_local_enum_3 n t F hF htau h2t).2,
    fun F hF => gppst24_theorem6_bounded_neg_enum F hF,
    fun n t => (gppst24_turan_RPlus_three_bound n t).2.2,
    rfl,
    h4.1.1.2.2.2.2.2.2⟩

end BarrierSynthesis

end PNP.GPPST24LocalEnumMajorityAtlas

