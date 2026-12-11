/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DPR24NearestNeighborCore
import PNP.DPR24KNearestNeighborsAndOrderStats

/-!
# `k`-NN Circuit Bridges, Decision Lists, and Depth-2/3 Threshold Representations (DPR24)

This module formalizes Section 5, Appendices A.8–A.10, Appendix B, and the inlined
Hansen–Podolskii (`TR13-021` Lemma 22) bridge of DiCicco, Podolskii, and Reichman,
*"Nearest Neighbor Complexity and Boolean Circuits"* (ECCC `TR24-025`, 2024; `arXiv:2402.06740`,
`doi:10.48550/arXiv.2402.06740`):

1. **`SYM ◦ MAJ ⊆ kSTAT_poly`, `SYM ◦ AND ⊆ kNN`, and `ELDL ⊆ kSTAT` (`Theorems 6, 7, 8`):**
   - Proves `thm6_sym_maj_kstat` (`2s + 1` rank-`(s + 1)` forms, handling `L_i(x) = 0` via
     `2 L_i + 1`).
   - Proves repaired `thm7_sym_and_kNN` (`6s + 4` rational anchors, `k = 2s + 1`, non-empty
     clause widths `≥ 1`, `n ≥ 1`, separator `n/4 - 1/8`, and `δ_{i,j} = (2i+j+1)/(64(s+2))`),
     plus general `thm7_sym_and_kNN_general` and explicit `ip_in_kNN`.
   - Proves repaired `thm8_eldl_to_kstat` (appending fallback zero form `L_{s+1} = 0` with `M = 2s + 2`
     and `k = s + 2`).
2. **Decision Lists & Depth-2/3 Threshold Bridges (`Lemmas 1, 2, 8`, `Corollary 3`, `Theorems 14, 15`):**
   - Proves `lemma1_mpptf_to_ldl`, inlined Hansen–Podolskii (`TR13-021`, `Lemma 22`)
     `omb_thr_to_mpptf`, `ldl_to_omb_thr`, `lemma2_ldl_to_mpptf`, and
     `corollary3_ldl_collapse_of_nn_collapse`.
   - Proves `thm14_murphy_nn_or_and_thr`, `thm14_murphy_hnn_or_and_maj`, `lemma8_hnn_or_and_maj`,
     and repaired `thm15_hnn_to_thr_maj` (`0 ≤ i ≤ n`, exact `2nm` non-trivial `MAJ` gates with
     weights in `{-1, 1}` and top `THR` base `B = m + 1`).
-/

set_option autoImplicit false

namespace PNP.DPR24KNNAndCircuitBridges

open scoped BigOperators
open PNP.DPR24NearestNeighborCore
open PNP.DPR24KNearestNeighborsAndOrderStats
/-! ## Section 3: `SYM ◦ MAJ ⊆ kSTAT_poly`, `SYM ◦ AND ⊆ kNN`, and `ELDL ⊆ kSTAT` (`Theorems 6–8`) -/

private lemma boundedBy_scaleShiftForm_int {n : ℕ} (D c : ℤ) {L : IntAffineForm n} {W : ℤ}
    (hL : L.BoundedBy W) : (scaleShiftForm D c L).BoundedBy (|D| * W + |c|) := by
  rcases hL with ⟨hw, hc⟩
  refine ⟨fun i => ?_, ?_⟩
  · calc |D * L.weights i| = |D| * |L.weights i| := abs_mul D (L.weights i)
      _ ≤ |D| * W := mul_le_mul_of_nonneg_left (hw i) (abs_nonneg D)
      _ ≤ |D| * W + |c| := le_add_of_nonneg_right (abs_nonneg c)
  · calc |D * L.const + c| ≤ |D * L.const| + |c| := abs_add_le _ _
      _ = |D| * |L.const| + |c| := by rw [abs_mul]
      _ ≤ |D| * W + |c| := add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg D)) le_rfl

/-- Depth-2 `SYM ◦ MAJ` circuit: symmetric Boolean function `sym` applied to the count of
nonnegative linear forms `0 ≤ L.eval x` (representing integer-weight majority gates). -/
structure SymMajCircuit (n : ℕ) where
  -- Bottom-layer integer affine forms `L_1, ..., L_s` firing iff `0 ≤ L_i.eval x`.
  gates : List (IntAffineForm n)
  -- Top symmetric Boolean predicate evaluated on the number of active bottom gates.
  sym : ℕ → Bool

/-- Number of bottom majority gates in a `SymMajCircuit`. -/
def SymMajCircuit.size {n : ℕ} (C : SymMajCircuit n) : ℕ := C.gates.length

/-- Evaluates a `SymMajCircuit` on `x : Fin n → Bool`. -/
def SymMajCircuit.eval {n : ℕ} (C : SymMajCircuit n) (x : Fin n → Bool) : Bool :=
  C.sym (C.gates.countP (fun L => decide (0 ≤ L.eval x)))

/-- Uniform weight-and-threshold magnitude bound for a `SymMajCircuit`. -/
def SymMajCircuit.WeightBoundedBy {n : ℕ} (C : SymMajCircuit n) (W : ℤ) : Prop :=
  ∀ L ∈ C.gates, L.BoundedBy W

/-- `Theorem 6` (`SYM ◦ MAJ ⊆ kSTAT_poly`): an `s`-gate `SymMajCircuit` with weights `≤ W`
compiles to a `(2s + 1)`-term rank-`(s + 1)` `KStatSingleRep` (handling `L_i(x) = 0` via
`2 * L_i + 1`) and a `(4s + 2)`-term balanced `KStatRep` with polynomial weights. -/
theorem thm6_sym_maj_kstat {n W : ℕ} (C : SymMajCircuit n) (hW : C.WeightBoundedBy (W : ℤ)) :
    let s := C.gates.length
    let W₁ : ℤ := (2 * (s : ℤ) + 4) * (W : ℤ) + ((s : ℤ) + 2)
    (∃ r : KStatSingleRep n, r.termCount = 2 * s + 1 ∧ r.WeightBoundedBy W₁ ∧
        r.Computes (s + 1) C.eval) ∧
      (∃ rk : KStatRep n, rk.termCount = 4 * s + 2 ∧
        rk.WeightBoundedBy ((2 * (2 * s + 1 : ℕ) : ℤ) * W₁ + (2 * (2 * s + 1 : ℕ) : ℤ)) ∧
        rk.Computes (s + 1) (s + 1) C.eval) := by
  intro s W₁
  let D : ℤ := -(2 * ((s : ℤ) + 2))
  let c0 : ℤ := -((s : ℤ) + 2)
  let gateForms := C.gates.map (fun L => (scaleShiftForm D c0 L, false))
  let constForms := (List.finRange (s + 1)).map (fun j => (constIntForm n ((j.val : ℤ) + 1), C.sym (s - j.val)))
  let rs : KStatSingleRep n := ⟨gateForms ++ constForms⟩
  have hterm : rs.termCount = 2 * s + 1 := by
    simp [rs, KStatSingleRep.termCount, gateForms, constForms, s]; omega
  have hW_rs : rs.WeightBoundedBy W₁ := by
    intro pr hpr; simp only [rs, List.mem_append, gateForms, constForms, List.mem_map] at hpr
    rcases hpr with ⟨L, hL, rfl⟩ | ⟨j, _, rfl⟩
    · have hb := boundedBy_scaleShiftForm_int D c0 (hW L hL)
      refine hb.mono (le_of_eq ?_)
      have hD : |D| = 2 * (s : ℤ) + 4 := by dsimp [D]; rw [abs_neg, abs_of_nonneg (by positivity)]; ring
      have hc : |c0| = (s : ℤ) + 2 := by dsimp [c0]; rw [abs_neg, abs_of_nonneg (by positivity)]
      rw [hD, hc]
    · refine (boundedBy_constIntForm n ((j.val : ℤ) + 1)).mono ?_
      rw [abs_of_nonneg (by positivity)]
      have h1 : (j.val : ℤ) + 1 ≤ (s : ℤ) + 1 := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hW0 : 0 ≤ (2 * (s : ℤ) + 4) * (W : ℤ) := by positivity
      linarith
  have hrs : rs.Computes (s + 1) C.eval := by
    have hlen_rs : rs.forms.length = 2 * s + 1 := hterm
    refine ⟨by omega, by rw [hlen_rs]; omega, fun x => ?_⟩
    let c := C.gates.countP (fun L => decide (0 ≤ L.eval x))
    have hc_le : c ≤ s := List.countP_le_length
    let i0 : Fin rs.forms.length := ⟨s + (s - c), by simp [rs, gateForms, constForms, s]⟩
    have hi0_eq : rs.forms[i0] = (constIntForm n (((s - c : ℕ) : ℤ) + 1), C.sym (s - (s - c))) := by
      dsimp [rs, i0]
      rw [List.getElem_append_right (by simp [gateForms, s]), List.getElem_map, List.getElem_finRange]
      simp [gateForms, s]
    have hval0 : (rs.forms[i0]).1.eval x = ((s - c : ℕ) : ℤ) + 1 := by rw [hi0_eq]; simp
    have hlab0 : (rs.forms[i0]).2 = C.eval x := by
      rw [hi0_eq]; dsimp only; rw [Nat.sub_sub_self hc_le]; rfl
    have hsc_b : (1 : ℤ) ≤ ((s - c : ℕ) : ℤ) + 1 ∧ ((s - c : ℕ) : ℤ) + 1 ≤ (s : ℤ) + 1 := by
      refine ⟨by omega, ?_⟩; exact_mod_cast Nat.succ_le_succ (Nat.sub_le s c)
    have hgate_lt : gateForms.countP (fun pr => decide (pr.1.eval x < (rs.forms[i0]).1.eval x)) = c := by
      rw [hval0]; dsimp only [gateForms]; rw [List.countP_map]
      refine List.countP_congr fun L _ => ?_
      dsimp only [Function.comp_def]; rw [eval_scaleShiftForm]
      rw [show D * L.eval x + c0 = -((s : ℤ) + 2) * (2 * L.eval x + 1) from by dsimp [D, c0]; ring]
      simp only [decide_eq_true_eq]
      have hs2 : (0 : ℤ) ≤ (s : ℤ) + 2 := by omega
      by_cases h0 : 0 ≤ L.eval x
      · have hl : 1 ≤ 2 * L.eval x + 1 := by omega
        have hp : -((s : ℤ) + 2) * (2 * L.eval x + 1) ≤ -((s : ℤ) + 2) := by nlinarith
        exact ⟨fun _ => h0, fun _ => by linarith [hsc_b.1]⟩
      · have hl : 2 * L.eval x + 1 ≤ -1 := by omega
        have hp : (s : ℤ) + 2 ≤ -((s : ℤ) + 2) * (2 * L.eval x + 1) := by nlinarith
        exact ⟨fun hlt => absurd (lt_of_le_of_lt hsc_b.2 (lt_of_le_of_lt (by linarith) hlt)) (lt_irrefl _),
          fun h => absurd h h0⟩
    have hconst_lt : constForms.countP (fun pr => decide (pr.1.eval x < (rs.forms[i0]).1.eval x)) = s - c := by
      rw [hval0]; dsimp [constForms]; rw [List.countP_map, countP_finRange_eq_card_filter, ← Finset.card_range (s - c)]
      refine Finset.card_bij (fun j _ => j.val)
        (fun j hj => by simp at hj; exact Finset.mem_range.mpr (by omega)) (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => have hk' := Finset.mem_range.mp hk
          ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩)
    have hgate_eq : gateForms.countP (fun pr => decide (pr.1.eval x = (rs.forms[i0]).1.eval x)) = 0 := by
      rw [List.countP_eq_zero]; intro pr hpr; rw [hval0]; simp only [gateForms, List.mem_map] at hpr
      rcases hpr with ⟨L, _, rfl⟩; simp only [eval_scaleShiftForm, decide_eq_true_eq]
      rw [show D * L.eval x + c0 = -((s : ℤ) + 2) * (2 * L.eval x + 1) from by dsimp [D, c0]; ring]
      by_cases h0 : 0 ≤ L.eval x
      · have : -((s : ℤ) + 2) * (2 * L.eval x + 1) ≤ -((s : ℤ) + 2) := by nlinarith
        omega
      · have : (s : ℤ) + 2 ≤ -((s : ℤ) + 2) * (2 * L.eval x + 1) := by nlinarith
        omega
    have hconst_eq : constForms.countP (fun pr => decide (pr.1.eval x = (rs.forms[i0]).1.eval x)) = 1 := by
      rw [hval0]; dsimp [constForms]; rw [List.countP_map, countP_finRange_eq_card_filter, Finset.card_eq_one]
      exact ⟨⟨s - c, by omega⟩, by ext j; simp [Fin.ext_iff]⟩
    refine ⟨i0, ?_, ?_, hlab0⟩
    · simp only [rs, List.countP_append, hgate_lt, hconst_lt]; omega
    · simp only [rs, List.countP_append, hgate_eq, hconst_eq]
  obtain ⟨rk, hterm_rk, hW_rk, hcomp_rk⟩ := thm5_backward rs hW_rs hrs
  refine ⟨⟨rs, hterm, hW_rs, hrs⟩, rk, by rw [hterm] at hterm_rk; omega, by simpa [hterm] using hW_rk, hcomp_rk⟩

/-- Literal-conjunction (`AND`) clause over disjoint positive and negative variable sets. -/
structure AndClause (n : ℕ) where
  -- Indices of positive literals `x_i`.
  posVars : Finset (Fin n)
  -- Indices of negated literals `¬x_i`.
  negVars : Finset (Fin n)
  -- Positive and negative literal sets are disjoint.
  disjoint : Disjoint posVars negVars

/-- Total number of literals in an `AndClause`. -/
def AndClause.width {n : ℕ} (cl : AndClause n) : ℕ := cl.posVars.card + cl.negVars.card

/-- Evaluates an `AndClause` on `x : Fin n → Bool`. -/
def AndClause.eval {n : ℕ} (cl : AndClause n) (x : Fin n → Bool) : Bool :=
  decide ((∀ i ∈ cl.posVars, x i = true) ∧ (∀ i ∈ cl.negVars, x i = false))

/-- Depth-2 `SYM ◦ AND` circuit (`sym` of the count of satisfied `AndClause`s). -/
structure SymAndCircuit (n : ℕ) where
  -- Bottom-layer conjunction clauses.
  clauses : List (AndClause n)
  -- Top symmetric Boolean predicate evaluated on satisfied clause count.
  sym : ℕ → Bool

/-- Number of bottom `AND` clauses in a `SymAndCircuit`. -/
def SymAndCircuit.size {n : ℕ} (C : SymAndCircuit n) : ℕ := C.clauses.length

/-- Evaluates a `SymAndCircuit` on `x : Fin n → Bool`. -/
def SymAndCircuit.eval {n : ℕ} (C : SymAndCircuit n) (x : Fin n → Bool) : Bool :=
  C.sym (C.clauses.countP (fun cl => cl.eval x))

private def pAnchorEps {n : ℕ} (cl : AndClause n) (l : Bool) : ℚ :=
  1 / (if l then 4 * (cl.width : ℚ) else 6 * (cl.width : ℚ))

private def pAnchor {n : ℕ} (cl : AndClause n) (l : Bool) : Fin n → ℚ := fun r =>
  let eps := pAnchorEps cl l
  if r ∈ cl.posVars then (3 : ℚ) / 2 - eps
  else if r ∈ cl.negVars then -(1 : ℚ) / 2 + eps
  else (1 : ℚ) / 2

private def qDelta (s : ℕ) (i : Fin (s + 1)) (j : Bool) : ℚ :=
  (2 * (i.val : ℚ) + (if j then 1 else 0) + 1) / (64 * ((s : ℚ) + 2))

private def qAnchor {n s : ℕ} (hn : 1 ≤ n) (i : Fin (s + 1)) (j l : Bool) : Fin n → ℚ := fun r =>
  if r = ⟨0, hn⟩ then (1 : ℚ) / 2 + (if l then 1 else -1) * qDelta s i j else (1 : ℚ) / 2

private lemma qDelta_bounds (s : ℕ) (i : Fin (s + 1)) (j : Bool) :
    0 < qDelta s i j ∧ qDelta s i j < 1 / 32 := by
  dsimp [qDelta]
  have h1 : (2 * (i.val : ℚ) + (if j then 1 else 0) + 1) ≤ 2 * (s : ℚ) + 2 := by
    have hi : (i.val : ℚ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    cases j <;> norm_num <;> linarith
  have hden : (0 : ℚ) < 64 * ((s : ℚ) + 2) := by positivity
  exact ⟨by positivity, (div_lt_div_iff₀ hden (by norm_num)).mpr (by linarith)⟩

private lemma pAnchorEps_bounds {n : ℕ} {cl : AndClause n} (hw : 1 ≤ cl.width) (l : Bool) :
    0 < pAnchorEps cl l ∧ pAnchorEps cl l ≤ 1 / (4 * (cl.width : ℚ)) ∧
    pAnchorEps cl l ≤ 1 / 4 ∧ (cl.width : ℚ) * pAnchorEps cl l ≤ 1 / 4 := by
  have hw1 : (1 : ℚ) ≤ cl.width := by exact_mod_cast hw
  cases l <;> simp only [pAnchorEps, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith),
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith), ?_⟩
    have : (cl.width : ℚ) * (1 / (6 * (cl.width : ℚ))) = 1 / 6 := by field_simp
    linarith
  · refine ⟨by positivity, le_rfl,
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith), ?_⟩
    have : (cl.width : ℚ) * (1 / (4 * (cl.width : ℚ))) = 1 / 4 := by field_simp
    linarith

private lemma pAnchor_sqDist_bounds {n : ℕ} {cl : AndClause n} (hw : 1 ≤ cl.width)
    (l : Bool) (x : Fin n → Bool) :
    (cl.eval x = true → sqDistBoolRat x (pAnchor cl l) < (n : ℚ) / 4 - 1 / 8) ∧
    (cl.eval x = false → (n : ℚ) / 4 + 1 < sqDistBoolRat x (pAnchor cl l)) := by
  let eps := pAnchorEps cl l
  obtain ⟨heps_pos, _, heps_quarter, hw_eps⟩ := pAnchorEps_bounds hw l
  let S : Finset (Fin n) := cl.posVars ∪ cl.negVars
  have hScard : S.card = cl.width := by rw [Finset.card_union_of_disjoint cl.disjoint]; rfl
  have hdiff : sqDistBoolRat x (pAnchor cl l) - (n : ℚ) / 4 =
      ∑ r ∈ S, ((boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4) := by
    have hsplit : sqDistBoolRat x (pAnchor cl l) - (n : ℚ) / 4 =
        ∑ r : Fin n, ((boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4) := by
      unfold sqDistBoolRat sqDistRat
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsplit, ← Finset.sum_add_sum_compl S]
    have hzero : ∑ r ∈ Sᶜ, ((boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        simp only [Finset.mem_compl, S, Finset.mem_union, not_or] at hr
        simp only [pAnchor, hr.1, ↓reduceIte, hr.2]; cases x r <;> norm_num
    rw [hzero, add_zero]
  have hterm_val : ∀ r ∈ S, ∀ ok : Bool,
      (if ok then (if r ∈ cl.posVars then x r = true else x r = false)
        else ¬ (if r ∈ cl.posVars then x r = true else x r = false)) →
      (boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4 =
        if ok then eps ^ 2 - eps else 2 - 3 * eps + eps ^ 2 := fun r hr ok hok => by
    simp only [S, Finset.mem_union] at hr
    by_cases hp : r ∈ cl.posVars
    · cases ok
      · have hxf : x r = false := Bool.eq_false_iff.mpr (by simpa [hp] using hok)
        simp [pAnchor, hp, hxf, eps]; ring
      · have hxt : x r = true := by simpa [hp] using hok
        simp [pAnchor, hp, hxt, eps]; ring
    · have hn' : r ∈ cl.negVars := hr.resolve_left hp
      cases ok
      · have hxt : x r = true := Bool.eq_true_of_not_eq_false (by simpa [hp] using hok)
        simp [pAnchor, hp, hn', hxt, eps]; ring
      · have hxf : x r = false := by simpa [hp] using hok
        simp [pAnchor, hp, hn', hxf, eps]; ring
  constructor
  · intro hev
    simp only [AndClause.eval, decide_eq_true_eq] at hev
    have hsum : ∑ r ∈ S, ((boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4) =
        (cl.width : ℚ) * (eps ^ 2 - eps) := by
      have hc := Finset.sum_congr rfl fun r hr => hterm_val r hr true (by
        by_cases hp : r ∈ cl.posVars
        · simp [hp, hev.1 r hp]
        · simp [hp, hev.2 r ((Finset.mem_union.mp hr).resolve_left hp)])
      rw [hc, Finset.sum_const, hScard, nsmul_eq_mul]; simp only [↓reduceIte]
    have hlt : (cl.width : ℚ) * (eps ^ 2 - eps) < -1 / 8 := by
      have hw1 : (1 : ℚ) ≤ cl.width := by exact_mod_cast hw
      dsimp [eps]; cases l <;> simp only [pAnchorEps, Bool.false_eq_true, ↓reduceIte]
      · have h1 : (cl.width : ℚ) * ((1 / (6 * (cl.width : ℚ))) ^ 2 - 1 / (6 * (cl.width : ℚ))) =
            1 / (36 * (cl.width : ℚ)) - 1 / 6 := by field_simp; ring
        have : 1 / (36 * (cl.width : ℚ)) ≤ 1 / 36 :=
          (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
        linarith
      · have h1 : (cl.width : ℚ) * ((1 / (4 * (cl.width : ℚ))) ^ 2 - 1 / (4 * (cl.width : ℚ))) =
            1 / (16 * (cl.width : ℚ)) - 1 / 4 := by field_simp; ring
        have : 1 / (16 * (cl.width : ℚ)) ≤ 1 / 16 :=
          (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
        linarith
    linarith
  · intro hev
    simp only [AndClause.eval, decide_eq_false_iff_not, not_and] at hev
    have hex : ∃ r₀ ∈ S, ¬ (if r₀ ∈ cl.posVars then x r₀ = true else x r₀ = false) := by
      by_cases hp : ∀ r ∈ cl.posVars, x r = true
      · rcases not_forall.mp (hev hp) with ⟨r₀, hnr⟩; rw [not_imp] at hnr
        exact ⟨r₀, Finset.mem_union_right _ hnr.1, by simp [Finset.disjoint_right.mp cl.disjoint hnr.1, hnr.2]⟩
      · rcases not_forall.mp hp with ⟨r₀, hpr⟩; rw [not_imp] at hpr
        exact ⟨r₀, Finset.mem_union_left _ hpr.1, by simp [hpr.1, hpr.2]⟩
    rcases hex with ⟨r₀, hr₀, hbad⟩
    have hlow : ∀ r ∈ S, -eps ≤ (boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4 := fun r hr => by
      by_cases hok : if r ∈ cl.posVars then x r = true else x r = false
      · have := hterm_val r hr true hok; simp at this; nlinarith
      · have := hterm_val r hr false hok; simp at this; nlinarith
    rw [← Finset.add_sum_erase S _ hr₀] at hdiff
    have hr₀_ge := hterm_val r₀ hr₀ false hbad; simp only [Bool.false_eq_true, ↓reduceIte] at hr₀_ge
    have hrest_ge : -(cl.width : ℚ) * eps ≤
        ∑ r ∈ S.erase r₀, ((boolToRat (x r) - pAnchor cl l r) ^ 2 - 1 / 4) := by
      calc -(cl.width : ℚ) * eps ≤ -((S.erase r₀).card : ℚ) * eps := by
            have : ((S.erase r₀).card : ℚ) ≤ cl.width := by
              exact_mod_cast (Finset.card_erase_le.trans hScard.le)
            nlinarith
        _ = ∑ _r ∈ S.erase r₀, (-eps) := by simp [Finset.sum_const, nsmul_eq_mul, neg_mul]
        _ ≤ _ := Finset.sum_le_sum fun r hr => hlow r (Finset.mem_of_mem_erase hr)
    nlinarith

private lemma qAnchor_sqDist {n s : ℕ} (hn : 1 ≤ n) (i : Fin (s + 1)) (j l : Bool) (x : Fin n → Bool) :
    sqDistBoolRat x (qAnchor hn i j l) =
      (n : ℚ) / 4 + (if x ⟨0, hn⟩ == l then -qDelta s i j else qDelta s i j) + (qDelta s i j) ^ 2 := by
  have hsplit : sqDistBoolRat x (qAnchor hn i j l) - (n : ℚ) / 4 =
      ∑ r : Fin n, ((boolToRat (x r) - qAnchor hn i j l r) ^ 2 - 1 / 4) := by
    unfold sqDistBoolRat sqDistRat
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hzero : ∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      ((boolToRat (x r) - qAnchor hn i j l r) ^ 2 - 1 / 4) = 0 :=
    Finset.sum_eq_zero fun r hr => by
      simp only [qAnchor, (Finset.mem_erase.mp hr).1, ↓reduceIte]; cases x r <;> norm_num
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), hzero, add_zero] at hsplit
  have h0 : (boolToRat (x ⟨0, hn⟩) - qAnchor hn i j l ⟨0, hn⟩) ^ 2 - 1 / 4 =
      (if x ⟨0, hn⟩ == l then -qDelta s i j else qDelta s i j) + (qDelta s i j) ^ 2 := by
    simp only [qAnchor, ↓reduceIte]; cases x ⟨0, hn⟩ <;> cases l <;> simp <;> ring
  linarith

private lemma pAnchor_gt_one_iff {n : ℕ} {cl : AndClause n} (hw : 1 ≤ cl.width)
    (l : Bool) (r : Fin n) : 1 < pAnchor cl l r ↔ r ∈ cl.posVars := by
  obtain ⟨heps0, _, heps, _⟩ := pAnchorEps_bounds hw l
  change 1 < (if r ∈ cl.posVars then (3 : ℚ) / 2 - pAnchorEps cl l
    else if r ∈ cl.negVars then -(1 : ℚ) / 2 + pAnchorEps cl l else (1 : ℚ) / 2) ↔ r ∈ cl.posVars
  split_ifs with hp hn' <;> simp only [hp, iff_true, iff_false] <;> linarith

private lemma pAnchor_lt_zero_iff {n : ℕ} {cl : AndClause n} (hw : 1 ≤ cl.width)
    (l : Bool) (r : Fin n) : pAnchor cl l r < 0 ↔ r ∈ cl.negVars := by
  obtain ⟨heps0, _, heps, _⟩ := pAnchorEps_bounds hw l
  change (if r ∈ cl.posVars then (3 : ℚ) / 2 - pAnchorEps cl l
    else if r ∈ cl.negVars then -(1 : ℚ) / 2 + pAnchorEps cl l else (1 : ℚ) / 2) < 0 ↔ r ∈ cl.negVars
  split_ifs with hp hn'
  · have := Finset.disjoint_left.mp cl.disjoint hp
    simp only [this, iff_false]; linarith
  · simp only [hn', iff_true]; linarith
  · simp only [hn', iff_false]; norm_num

private lemma thm7_side_card (c s : ℕ) (hc : c ≤ s) (isPos l₀ : Bool) (cls : Fin s → Bool)
    (symFn : ℕ → Bool) (hcls_cnt : (Finset.univ.filter fun i : Fin s => cls i = true).card = c) :
    let mP := s + 2 * (s + 1)
    let inSide : Fin mP → Bool := fun a =>
      if ha : a.val < s then cls ⟨a.val, ha⟩
      else
        let idx := (a.val - s) / 2
        let l := decide ((a.val - s) % 2 = 1)
        let j := if isPos then symFn idx else !(symFn idx)
        decide (l = l₀ ∧ (c < idx ∨ (idx = c ∧ j = true)))
    (Finset.univ.filter fun a : Fin mP => inSide a = true).card =
      s + (if (if isPos then symFn c else !(symFn c)) = true then 1 else 0) := by
  intro mP inSide
  rw [Finset.card_filter, Fin.sum_univ_add (a := s) (b := 2 * (s + 1))]
  have hcls : (∑ i : Fin s, if inSide (Fin.castAdd (2 * (s + 1)) i) = true then 1 else 0) = c := by
    rw [← hcls_cnt, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [inSide, i.isLt]
  have hqs : (∑ t : Fin (2 * (s + 1)), if inSide (Fin.natAdd s t) = true then 1 else 0) =
      (s - c) + (if (if isPos then symFn c else !(symFn c)) = true then 1 else 0) := by
    let eProd : Fin (s + 1) × Fin 2 ≃ Fin (2 * (s + 1)) :=
      { toFun := fun ⟨i, b⟩ => ⟨2 * i.val + b.val, by omega⟩
        invFun := fun t => (⟨t.val / 2, by omega⟩, ⟨t.val % 2, by omega⟩)
        left_inv := fun ⟨i, b⟩ => by ext <;> simp <;> omega
        right_inv := fun t => by ext; simp; omega }
    rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
    have hinner : ∀ idx : Fin (s + 1), (∑ b : Fin 2,
        if inSide (Fin.natAdd s (eProd (idx, b))) = true then 1 else 0) =
        (if c < idx.val then 1 else 0) +
        (if idx.val = c ∧ (if isPos then symFn idx.val else !(symFn idx.val)) = true then 1 else 0) := by
      intro idx; rw [Fin.sum_univ_two]
      have hbv : ∀ b : Fin 2, inSide (Fin.natAdd s (eProd (idx, b))) =
          decide (decide (b.val = 1) = l₀ ∧ (c < idx.val ∨ (idx.val = c ∧
            (if isPos then symFn idx.val else !(symFn idx.val)) = true))) := fun b => by
        have hge : ¬ (Fin.natAdd s (eProd (idx, b))).val < s := by simp [eProd]
        dsimp only [inSide]; simp only [hge, ↓reduceDIte]
        have he : (Fin.natAdd s (eProd (idx, b))).val - s = 2 * idx.val + b.val := by simp [eProd]
        rw [he, show (2 * idx.val + b.val) / 2 = idx.val from by omega,
          show (2 * idx.val + b.val) % 2 = b.val from by omega]
      rw [hbv 0, hbv 1]
      by_cases hc1 : c < idx.val <;> by_cases hc2 : idx.val = c <;>
        by_cases hj : (if isPos then symFn idx.val else !(symFn idx.val)) = true <;>
        cases l₀ <;> simp [hc1, hc2, hj]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hsc_card : (∑ idx : Fin (s + 1), if c < idx.val then 1 else 0) = s - c := by
      have heq_f : (∑ idx : Fin (s + 1), if c < idx.val then 1 else 0) =
          (Finset.univ.filter fun idx : Fin (s + 1) => c < idx.val).card := by rw [Finset.card_filter]
      rw [heq_f, ← Finset.card_range (s - c)]
      refine Finset.card_bij (fun idx _ => idx.val - (c + 1))
        (fun idx hi => Finset.mem_range.mpr (by simp at hi; omega))
        (fun a ha b hb h => by simp at ha hb; exact Fin.ext (by omega))
        (fun k hk => have hk' := Finset.mem_range.mp hk
          ⟨⟨c + 1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    have hpt : (∑ idx : Fin (s + 1), if idx.val = c ∧
        (if isPos then symFn idx.val else !(symFn idx.val)) = true then 1 else 0) =
        if (if isPos then symFn c else !(symFn c)) = true then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨c, by omega⟩]
      · simp
      · intro idx _ hne; have hne' : idx.val ≠ c := fun h => hne (Fin.ext h); simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsc_card, hpt]
  rw [hcls, hqs]; omega

/-- `Theorem 7` (`SYM ◦ AND ⊆ kNN`, Cold-P2 repaired): for `n ≥ 1` and `s` non-empty clauses
(`1 ≤ cl.width`), `C : SymAndCircuit n` has an explicit `(6s + 4)`-anchor rational `(2s + 1)`-NN
representation `KNNRatRep n` separating at `n/4 - 1/8` with offsets `δ_{i,j} = (2i+j+1)/(64(s+2))`. -/
theorem thm7_sym_and_kNN {n : ℕ} (hn : 1 ≤ n) (C : SymAndCircuit n)
    (hwidths : ∀ cl ∈ C.clauses, 1 ≤ cl.width) :
    let s := C.clauses.length
    ∃ r : KNNRatRep n, r.size = 6 * s + 4 ∧ r.Computes (2 * s + 1) C.eval := by
  intro s
  let mP := s + 2 * (s + 1)
  let qAt : Bool → Fin (2 * (s + 1)) → (Fin n → ℚ) := fun isPos u =>
    let idx : Fin (s + 1) := ⟨u.val / 2, by omega⟩
    let l : Bool := decide (u.val % 2 = 1)
    let j : Bool := if isPos then C.sym idx.val else !(C.sym idx.val)
    qAnchor hn idx j l
  let anchorAt : Bool → Fin mP → (Fin n → ℚ) := fun isPos a =>
    if ha : a.val < s then pAnchor (C.clauses[a.val]'ha) isPos
    else qAt isPos ⟨a.val - s, by omega⟩
  let posList := (List.finRange mP).map (anchorAt true)
  let negList := (List.finRange mP).map (anchorAt false)
  have hq_not_p : ∀ (cl : AndClause n) (l₁ : Bool) (i : Fin (s + 1)) (j l₂ : Bool),
      1 ≤ cl.width → pAnchor cl l₁ ≠ qAnchor hn i j l₂ := by
    intro cl l₁ i j l₂ hcw heq
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by rw [Finset.card_union_of_disjoint cl.disjoint]; exact hcw)
    have hpt := congrFun heq r₀; have hqd := qDelta_bounds s i j
    have hqb : (1 : ℚ) / 4 < qAnchor hn i j l₂ r₀ ∧ qAnchor hn i j l₂ r₀ < 3 / 4 := by
      dsimp [qAnchor]; split_ifs <;> cases l₂ <;> constructor <;> linarith only [hqd.1, hqd.2]
    obtain ⟨_, _, _, _⟩ := pAnchorEps_bounds hcw l₁
    rcases Finset.mem_union.mp hr₀ with hp | hn'
    · have : pAnchor cl l₁ r₀ = (3 : ℚ) / 2 - pAnchorEps cl l₁ := by simp only [pAnchor, hp, ↓reduceIte]
      linarith
    · have : pAnchor cl l₁ r₀ = -(1 : ℚ) / 2 + pAnchorEps cl l₁ := by
        simp only [pAnchor, Finset.disjoint_right.mp cl.disjoint hn', ↓reduceIte, hn']
      linarith
  have hp_inj : ∀ {cl₁ cl₂ : AndClause n}, 1 ≤ cl₁.width → 1 ≤ cl₂.width →
      pAnchor cl₁ true ≠ pAnchor cl₂ false := by
    intro cl₁ cl₂ hw₁ hw₂ heq
    have hpos_eq : cl₁.posVars = cl₂.posVars := by
      ext r; rw [← pAnchor_gt_one_iff hw₁ true r, congrFun heq r, pAnchor_gt_one_iff hw₂ false r]
    have hneg_eq : cl₁.negVars = cl₂.negVars := by
      ext r; rw [← pAnchor_lt_zero_iff hw₁ true r, congrFun heq r, pAnchor_lt_zero_iff hw₂ false r]
    have hw_eq : cl₁.width = cl₂.width := by simp [AndClause.width, hpos_eq, hneg_eq]
    have hwpos : (0 : ℚ) < cl₂.width := by exact_mod_cast hw₂
    have h1 : (pAnchorEps cl₁ true : ℚ) ≠ pAnchorEps cl₂ false := by
      simp only [pAnchorEps, ↓reduceIte, Bool.false_eq_true, hw_eq]
      intro hdiv
      have hmul := congrArg (· * (4 * (cl₂.width : ℚ) * (6 * (cl₂.width : ℚ)))) hdiv
      field_simp at hmul; linarith
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by rw [Finset.card_union_of_disjoint cl₁.disjoint]; exact hw₁)
    have hpt := congrFun heq r₀
    rcases Finset.mem_union.mp hr₀ with hp | hn'
    · simp only [pAnchor, hp, hpos_eq ▸ hp, ↓reduceIte] at hpt; exact h1 (by linarith)
    · have hn2 : r₀ ∈ cl₂.negVars := hneg_eq ▸ hn'
      simp only [pAnchor, Finset.disjoint_right.mp cl₁.disjoint hn',
        Finset.disjoint_right.mp cl₂.disjoint hn2, hn', hn2, ↓reduceIte] at hpt; exact h1 (by linarith)
  have hdisj : ∀ p ∈ posList, p ∉ negList := by
    intro p hp hq; simp only [posList, negList, List.mem_map, List.mem_finRange, true_and] at hp hq
    rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, hab⟩
    by_cases ha : a.val < s <;> by_cases hb : b.val < s <;> simp only [anchorAt, ha, hb, ↓reduceDIte] at hab
    · exact hp_inj (hwidths _ (List.getElem_mem ha)) (hwidths _ (List.getElem_mem hb)) hab.symm
    · exact (hq_not_p _ true _ _ _ (hwidths _ (List.getElem_mem ha))) hab.symm
    · exact (hq_not_p _ false _ _ _ (hwidths _ (List.getElem_mem hb))) hab
    · have h0 := congrFun hab ⟨0, hn⟩
      simp only [qAt, qAnchor, ↓reduceIte] at h0
      set ia : Fin (s + 1) := ⟨(a.val - s) / 2, by omega⟩
      set ib : Fin (s + 1) := ⟨(b.val - s) / 2, by omega⟩
      set la : Bool := decide ((a.val - s) % 2 = 1)
      set lb : Bool := decide ((b.val - s) % 2 = 1)
      have ha_bnd := qDelta_bounds s ia (C.sym ia.val)
      have hb_bnd := qDelta_bounds s ib (!(C.sym ib.val))
      have hl_eq : la = lb := by cases hla : la <;> cases hlb : lb <;> simp [hla, hlb] at h0 ⊢ <;> linarith
      have hd_eq : qDelta s ib (!(C.sym ib.val)) = qDelta s ia (C.sym ia.val) := by
        cases hlb : lb <;> simp [hl_eq, hlb] at h0 <;> linarith
      dsimp [qDelta] at hd_eq
      have hq_eq : (2 * (ib.val : ℚ) + (if !(C.sym ib.val) then 1 else 0) + 1) =
          (2 * (ia.val : ℚ) + (if C.sym ia.val then 1 else 0) + 1) :=
        mul_right_cancel₀ (by positivity : (64 * ((s : ℚ) + 2)) ≠ 0)
          ((div_eq_div_iff (by positivity) (by positivity)).mp hd_eq)
      have heq_nat : 2 * ib.val + (if !(C.sym ib.val) then 1 else 0) =
          2 * ia.val + (if C.sym ia.val then 1 else 0) := Nat.succ.inj (by exact_mod_cast hq_eq)
      have hij : ia.val = ib.val ∧ C.sym ia.val = !(C.sym ib.val) := by
        cases hca : C.sym ia.val <;> cases hcb : C.sym ib.val <;> simp [hca, hcb] at heq_nat ⊢ <;> omega
      have hbot := hij.2; rw [hij.1] at hbot; cases C.sym ib.val <;> simp at hbot
  let rep : KNNRatRep n := ⟨posList, negList, hdisj⟩
  have hsz : rep.size = 6 * s + 4 := by simp [rep, KNNRatRep.size, posList, negList, mP]; omega
  refine ⟨rep, hsz, fun x => ?_⟩
  let l₀ := x ⟨0, hn⟩
  let c := C.clauses.countP (fun cl => cl.eval x)
  have hc_le : c ≤ s := List.countP_le_length
  let hlenP : posList.length = mP := by simp [posList]
  let hlenN : negList.length = mP := by simp [negList]
  let dec : rep.Idx → Bool × Fin mP
    | Sum.inl i => (true, Fin.cast hlenP i)
    | Sum.inr j => (false, Fin.cast hlenN j)
  have hdec_anc : ∀ u, rep.anchor u = anchorAt (dec u).1 (dec u).2 := by
    rintro (i | j) <;> dsimp only [rep, KNNRatRep.anchor, posList, negList, dec] <;>
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange] <;> rfl
  let inA : Bool × Fin mP → Bool := fun ⟨isPos, a⟩ =>
    if ha : a.val < s then (C.clauses[a.val]'ha).eval x
    else
      let idx := (a.val - s) / 2
      let l := decide ((a.val - s) % 2 = 1)
      let j := if isPos then C.sym idx else !(C.sym idx)
      decide (l = l₀ ∧ (c < idx ∨ (idx = c ∧ j = true)))
  let A : Finset rep.Idx := Finset.univ.filter fun u => inA (dec u) = true
  have hcls_cnt : (Finset.univ.filter fun i : Fin s => (C.clauses[i.val]).eval x = true).card = c := by
    have hfin : C.clauses = (List.finRange s).map (fun i : Fin s => C.clauses[i.val]) := by
      rw [List.ext_getElem_iff]; simp [s]
    conv_rhs => dsimp [c]; rw [hfin, List.countP_map, countP_finRange_eq_card_filter]; simp only [Function.comp_def]
  have hside_cnt : ∀ isPos : Bool,
      (A.filter (fun u => idxIsPos u = isPos)).card =
        s + (if (if isPos then C.sym c else !(C.sym c)) = true then 1 else 0) := fun isPos => by
    have hsf := thm7_side_card c s hc_le isPos l₀ (fun i => (C.clauses[i.val]).eval x) C.sym hcls_cnt
    rw [← hsf]
    refine Finset.card_bij (fun u _ => (dec u).2) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      cases u <;> cases isPos <;> dsimp [A, dec, idxIsPos] at h1 h2 ⊢ <;> first | contradiction | exact h2⟩)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
        rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
        · exact congrArg Sum.inl (Fin.ext (by simpa [dec, Fin.ext_iff] using heq))
        · cases isPos <;> simp [idxIsPos] at h1 h2
        · cases isPos <;> simp [idxIsPos] at h1 h2
        · exact congrArg Sum.inr (Fin.ext (by simpa [dec, Fin.ext_iff] using heq)))
      (fun a ha => by
        have ha' := (Finset.mem_filter.mp ha).2
        cases isPos
        · exact ⟨Sum.inr (Fin.cast hlenN.symm a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ha'⟩, rfl⟩, rfl⟩
        · exact ⟨Sum.inl (Fin.cast hlenP.symm a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ha'⟩, rfl⟩, rfl⟩)
  have hpos_cnt : posCount A = s + (if C.sym c = true then 1 else 0) := by
    simpa [posCount] using hside_cnt true
  have hneg_cnt : negCount A = s + (if C.sym c = true then 0 else 1) := by
    have h := hside_cnt false; simp only [Bool.false_eq_true, ↓reduceIte] at h
    unfold negCount; rw [h]; cases C.sym c <;> simp
  have hAcard : A.card = 2 * s + 1 := by
    have hsplit : A = A.filter (fun u => idxIsPos u = true) ∪ A.filter (fun u => idxIsPos u = false) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]; cases u <;> simp [idxIsPos]
    rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
    change posCount A + negCount A = 2 * s + 1
    rw [hpos_cnt, hneg_cnt]; cases C.sym c <;> simp <;> omega
  have hqMono : ∀ {i₁ i₂ : Fin (s + 1)} {j₁ j₂ : Bool},
      2 * i₁.val + (if j₁ then 1 else 0) < 2 * i₂.val + (if j₂ then 1 else 0) →
      sqDistBoolRat x (qAnchor hn i₂ j₂ l₀) < sqDistBoolRat x (qAnchor hn i₁ j₁ l₀) := by
    intro i₁ i₂ j₁ j₂ hlt
    rw [qAnchor_sqDist, qAnchor_sqDist]; simp only [l₀, beq_self_eq_true, ↓reduceIte]
    have hb1 := qDelta_bounds s i₁ j₁; have hb2 := qDelta_bounds s i₂ j₂
    have hdl : qDelta s i₁ j₁ < qDelta s i₂ j₂ := by
      dsimp [qDelta]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hnum : (2 * (i₁.val : ℚ) + (if j₁ then 1 else 0) + 1) <
          (2 * (i₂.val : ℚ) + (if j₂ then 1 else 0) + 1) := by exact_mod_cast Nat.succ_lt_succ hlt
      have hden : (0 : ℚ) < 64 * ((s : ℚ) + 2) := by positivity
      nlinarith only [hnum, hden]
    have hs1 : qDelta s i₁ j₁ + qDelta s i₂ j₂ < 1 := by linarith only [hb1.2, hb2.2]
    nlinarith only [hb1.1, hb2.1, hdl, hs1]
  have hqMono_le : ∀ {i₁ i₂ : Fin (s + 1)} {j₁ j₂ : Bool},
      2 * i₁.val + (if j₁ then 1 else 0) ≤ 2 * i₂.val + (if j₂ then 1 else 0) →
      sqDistBoolRat x (qAnchor hn i₂ j₂ l₀) ≤ sqDistBoolRat x (qAnchor hn i₁ j₁ l₀) := by
    intro i₁ i₂ j₁ j₂ hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have hij : i₁ = i₂ ∧ j₁ = j₂ := by
        cases j₁ <;> cases j₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
        · exact ⟨Fin.ext (by omega), rfl⟩
        · omega
        · omega
        · exact ⟨Fin.ext (by omega), rfl⟩
      rw [hij.1, hij.2]
    · exact le_of_lt (hqMono hlt)
  let cFin : Fin (s + 1) := ⟨c, Nat.lt_succ_of_le hc_le⟩
  let pivHi : ℚ := sqDistBoolRat x (qAnchor hn cFin false l₀)
  let pivLo : ℚ := sqDistBoolRat x (qAnchor hn cFin true l₀)
  have hpiv_lt : pivLo < pivHi := hqMono (by simp [cFin])
  have hlo_gt : (n : ℚ) / 4 - 1 / 8 < pivLo := by
    dsimp [pivLo]; rw [qAnchor_sqDist]; simp only [l₀, beq_self_eq_true, ↓reduceIte]
    have hb := qDelta_bounds s cFin true; nlinarith only [hb.1, hb.2]
  have hhi_lt : pivHi < (n : ℚ) / 4 := by
    dsimp [pivHi]; rw [qAnchor_sqDist]; simp only [l₀, beq_self_eq_true, ↓reduceIte]
    have hb := qDelta_bounds s cFin false; nlinarith only [hb.1, hb.2]
  refine ⟨A, hAcard, fun a ha b hb => ?_, ?_⟩
  · have ha_le : sqDistBoolRat x (rep.anchor a) ≤ pivLo := by
      have hin : inA (dec a) = true := (Finset.mem_filter.mp ha).2
      rw [hdec_anc]; rcases hdec : dec a with ⟨isPos, a₀⟩; rw [hdec] at hin
      dsimp [anchorAt]; split_ifs with ha0
      · simp only [inA, ha0, ↓reduceDIte] at hin
        exact le_of_lt (lt_trans ((pAnchor_sqDist_bounds (hwidths _ (List.getElem_mem ha0)) isPos x).1 hin) hlo_gt)
      · simp only [inA, ha0, ↓reduceDIte, decide_eq_true_eq] at hin
        rcases hin with ⟨hl_eq, hrank⟩
        have hrr : 2 * c + 1 ≤ 2 * ((a₀.val - s) / 2) +
            (if (if isPos then C.sym ((a₀.val - s) / 2) else !(C.sym ((a₀.val - s) / 2))) then 1 else 0) := by
          rcases hrank with hgt | ⟨heq, hj⟩
          · omega
          · rw [heq] at hj ⊢; rw [hj]; simp
        dsimp [qAt]; rw [hl_eq]
        exact hqMono_le (i₁ := cFin) (j₁ := true) (i₂ := ⟨(a₀.val - s) / 2, by omega⟩) hrr
    have hb_ge : pivHi ≤ sqDistBoolRat x (rep.anchor b) := by
      have hnout : inA (dec b) = false :=
        Bool.eq_false_iff.mpr fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hdec_anc]; rcases hdec : dec b with ⟨isPos, b₀⟩; rw [hdec] at hnout
      dsimp [anchorAt]; split_ifs with hb0
      · simp only [inA, hb0, ↓reduceDIte] at hnout
        exact le_of_lt (lt_trans (by linarith only [hhi_lt])
          ((pAnchor_sqDist_bounds (hwidths _ (List.getElem_mem hb0)) isPos x).2 hnout))
      · simp only [inA, hb0, ↓reduceDIte, decide_eq_false_iff_not, not_and, not_or] at hnout
        dsimp [qAt]
        by_cases hll : decide ((b₀.val - s) % 2 = 1) = l₀
        · rcases hnout hll with ⟨hge_c, hne_pt⟩
          have hle_c : (b₀.val - s) / 2 ≤ c := Nat.le_of_not_lt hge_c
          have hrr : 2 * ((b₀.val - s) / 2) +
              (if (if isPos then C.sym ((b₀.val - s) / 2) else !(C.sym ((b₀.val - s) / 2))) then 1 else 0) ≤
              2 * c := by
            by_cases hj : (if isPos then C.sym ((b₀.val - s) / 2) else !(C.sym ((b₀.val - s) / 2))) = true
            · have : (b₀.val - s) / 2 ≠ c := fun h => absurd hj (hne_pt h)
              rw [hj]; simp; omega
            · rw [Bool.eq_false_iff.mpr hj]; simp; omega
          rw [hll]; exact hqMono_le (i₁ := ⟨(b₀.val - s) / 2, by omega⟩) (j₂ := false) (i₂ := cFin) hrr
        · rw [qAnchor_sqDist]
          have hne_b : (l₀ == decide ((b₀.val - s) % 2 = 1)) = false := by
            cases hl0 : l₀ <;> cases hd : decide ((b₀.val - s) % 2 = 1) <;> simp [hl0, hd] at hll ⊢
          have hb_d := qDelta_bounds s ⟨(b₀.val - s) / 2, by omega⟩
            (if isPos then C.sym ((b₀.val - s) / 2) else !(C.sym ((b₀.val - s) / 2)))
          rw [hne_b]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [hb_d.1, hb_d.2, hhi_lt]
    exact lt_of_le_of_lt ha_le (lt_of_lt_of_le hpiv_lt hb_ge)
  · change C.sym c = decide (negCount A ≤ posCount A)
    rw [hpos_cnt, hneg_cnt]; cases C.sym c <;> simp

/-- General `Theorem 7` (`SYM ◦ AND_closure ⊆ kNN_closure`): drops both `1 ≤ n` and
non-empty clause restrictions by projecting width-`0` clauses into `sym` and padding dimension `0`. -/
theorem thm7_sym_and_kNN_general {n : ℕ} (C : SymAndCircuit n) :
    let nonEmpty := C.clauses.filter (fun cl => decide (1 ≤ cl.width))
    let s' := nonEmpty.length
    ∃ r : KNNRatRep (max n 1), ∃ g : (Fin (max n 1) → Bool) → Bool,
      r.size = 6 * s' + 4 ∧ s' ≤ C.clauses.length ∧
      r.Computes (2 * s' + 1) g ∧ IsSubfunction C.eval g := by
  intro nonEmpty s'
  let z0 := (C.clauses.filter (fun cl => decide (cl.width = 0))).length
  let ι : Fin n → Fin (max n 1) := Fin.castLE (le_max_left n 1)
  have hι : Function.Injective ι := Fin.castLE_injective (le_max_left n 1)
  let liftCl : AndClause n → AndClause (max n 1) := fun cl =>
    { posVars := cl.posVars.map ⟨ι, hι⟩
      negVars := cl.negVars.map ⟨ι, hι⟩
      disjoint := Finset.disjoint_left.mpr fun r hr1 hr2 => by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hr1 hr2
        rcases hr1 with ⟨i, hi, rfl⟩; rcases hr2 with ⟨j, hj, heq⟩
        exact Finset.disjoint_left.mp cl.disjoint hi (hι heq ▸ hj) }
  let C' : SymAndCircuit (max n 1) :=
    { clauses := nonEmpty.map liftCl, sym := fun t => C.sym (t + z0) }
  have hwidths : ∀ cl ∈ C'.clauses, 1 ≤ cl.width := by
    intro cl hcl; simp only [C', List.mem_map, nonEmpty, List.mem_filter, decide_eq_true_eq] at hcl
    rcases hcl with ⟨cl₀, ⟨_, hw0⟩, rfl⟩
    simpa [AndClause.width, liftCl] using hw0
  obtain ⟨r, hsz, hr⟩ := thm7_sym_and_kNN (le_max_right n 1) C' hwidths
  have hs'_eq : C'.clauses.length = s' := List.length_map _
  have hs'_le : s' ≤ C.clauses.length := List.length_filter_le _ _
  refine ⟨r, C'.eval, by simpa [hs'_eq] using hsz, hs'_le, by simpa [hs'_eq] using hr, ?_⟩
  let v : Fin (max n 1) → SubstCoord n := fun j =>
    if h : j.val < n then SubstCoord.var ⟨j.val, h⟩ else SubstCoord.const false
  refine ⟨v, fun x => ?_⟩
  have hev_i : ∀ i : Fin n, evalSubst v x (ι i) = x i := fun i => by simp [evalSubst, v, ι, i.isLt]
  have hev_cl : ∀ cl : AndClause n, (liftCl cl).eval (evalSubst v x) = cl.eval x := fun cl => by
    simp [AndClause.eval, liftCl, hev_i]
  have hcnt : ∀ ls : List (AndClause n),
      ls.countP (fun cl => cl.eval x) =
        (ls.filter (fun cl => decide (1 ≤ cl.width))).countP (fun cl => cl.eval x) +
        (ls.filter (fun cl => decide (cl.width = 0))).length := by
    intro ls; induction ls with
    | nil => simp
    | cons cl tl ih =>
      by_cases hw : 1 ≤ cl.width
      · have hw0 : cl.width ≠ 0 := by omega
        have h1 : decide (1 ≤ cl.width) = true := decide_eq_true hw
        have h2 : decide (cl.width = 0) = false := decide_eq_false hw0
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.countP_cons, List.countP_cons, ih]; omega
      · have hw0 : cl.width = 0 := by omega
        have hp : cl.posVars = ∅ := Finset.card_eq_zero.mp (by unfold AndClause.width at hw0; omega)
        have hn' : cl.negVars = ∅ := Finset.card_eq_zero.mp (by unfold AndClause.width at hw0; omega)
        have hev1 : cl.eval x = true := by simp [AndClause.eval, hp, hn']
        have h1 : decide (1 ≤ cl.width) = false := decide_eq_false hw
        have h2 : decide (cl.width = 0) = true := decide_eq_true hw0
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.countP_cons, hev1]; simp only [↓reduceIte, List.length_cons, ih]; omega
  dsimp [SymAndCircuit.eval, C']
  rw [List.countP_map]; simp only [Function.comp_def, hev_cl]
  rw [hcnt C.clauses]

/-- Inner product mod 2 `IP_n(x, y) = (∑ i, x_i ∧ y_i) mod 2` on `2n` variables. -/
def ipBool (n : ℕ) (xy : Fin (2 * n) → Bool) : Bool :=
  decide ((∑ i : Fin n, if xy ⟨i.val, by omega⟩ && xy ⟨i.val + n, by omega⟩ then 1 else 0) % 2 = 1)

/-- Explicit `Theorem 7` application: `IP_n ∈ kNN` (`6n + 4` rational anchors, `k = 2n + 1`). -/
theorem ip_in_kNN {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : KNNRatRep (2 * n), r.size = 6 * n + 4 ∧ r.Computes (2 * n + 1) (ipBool n) := by
  let clOf : Fin n → AndClause (2 * n) := fun i =>
    ⟨{⟨i.val, by omega⟩, ⟨i.val + n, by omega⟩}, ∅, Finset.disjoint_empty_right _⟩
  let C : SymAndCircuit (2 * n) :=
    { clauses := (List.finRange n).map clOf, sym := fun c => decide (c % 2 = 1) }
  have hwidths : ∀ cl ∈ C.clauses, 1 ≤ cl.width := by
    intro cl hcl; simp only [C, List.mem_map, List.mem_finRange, true_and] at hcl
    rcases hcl with ⟨i, rfl⟩; simp [AndClause.width, clOf]
  obtain ⟨r, hsz, hr⟩ := thm7_sym_and_kNN (by omega) C hwidths
  have hlen : C.clauses.length = n := by simp [C]
  have hev : C.eval = ipBool n := by
    ext xy
    have hcnt_ip : C.clauses.countP (fun cl => cl.eval xy) =
        ∑ i : Fin n, if xy ⟨i.val, by omega⟩ && xy ⟨i.val + n, by omega⟩ then 1 else 0 := by
      dsimp [C]; rw [List.countP_map, countP_finRange_eq_card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [clOf, AndClause.eval, Bool.and_eq_true]
    dsimp [SymAndCircuit.eval, ipBool]; rw [hcnt_ip]
  rw [hlen] at hsz hr; rw [hev] at hr; exact ⟨r, hsz, hr⟩

/-- Exact Linear Decision List (`ELDL`, `DPR24 Def 5`): branches `(L_i, c_i)` firing on
first `i` with `L_i.eval x = 0`, defaulting to `false` if no form vanishes. -/
structure ELDL (n : ℕ) where
  -- Ordered list of `(L_i, c_i)` branches tested sequentially for `L_i.eval x = 0`.
  branches : List (IntAffineForm n × Bool)

/-- Evaluates an `ELDL` on `x : Fin n → Bool`. -/
def ELDL.eval {n : ℕ} (E : ELDL n) (x : Fin n → Bool) : Bool :=
  E.branches.foldr (fun br acc => if br.1.eval x = 0 then br.2 else acc) false

/-- Weight bound `L_i.BoundedBy W` across all branches of an `ELDL`. -/
def ELDL.WeightBoundedBy {n : ℕ} (E : ELDL n) (W : ℤ) : Prop :=
  ∀ br ∈ E.branches, br.1.BoundedBy W

private lemma eldl_first_zero_witness {n : ℕ} (E : ELDL n) (x : Fin n → Bool) :
    let ext := E.branches ++ [(constIntForm n 0, false)]
    ∃ i₀ : Fin ext.length,
      (ext[i₀.val]).1.eval x = 0 ∧
      (∀ j : Fin ext.length, j.val < i₀.val → (ext[j.val]).1.eval x ≠ 0) ∧
      (ext[i₀.val]).2 = E.eval x := by
  intro ext
  suffices h : ∀ bs : List (IntAffineForm n × Bool),
      let ext' := bs ++ [(constIntForm n 0, false)]
      ∃ i₀ : Fin ext'.length,
        (ext'[i₀.val]).1.eval x = 0 ∧
        (∀ j : Fin ext'.length, j.val < i₀.val → (ext'[j.val]).1.eval x ≠ 0) ∧
        (ext'[i₀.val]).2 = bs.foldr (fun br acc => if br.1.eval x = 0 then br.2 else acc) false from
    h E.branches
  intro bs; induction bs with
  | nil => exact ⟨⟨0, by simp⟩, by simp, fun j hj => by dsimp at hj; omega, rfl⟩
  | cons br tl ih =>
    by_cases hz : br.1.eval x = 0
    · exact ⟨⟨0, by simp⟩, hz, fun j hj => by dsimp at hj; omega, by simp [hz]⟩
    · rcases ih with ⟨i₀, hi₀_z, hi₀_min, hi₀_val⟩
      have hi₀_ext : i₀.val + 1 < (br :: tl ++ [(constIntForm n 0, false)]).length := by
        have := i₀.isLt; simp only [List.length_cons, List.length_append] at this ⊢; omega
      refine ⟨⟨i₀.val + 1, hi₀_ext⟩, hi₀_z, fun j hj => ?_, by simpa [hz] using hi₀_val⟩
      cases j with
      | mk jv hj_lt =>
        cases jv with
        | zero => simp [hz]
        | succ j' =>
          change j' + 1 < i₀.val + 1 at hj
          exact hi₀_min ⟨j', by simp only [List.length_cons, List.length_append] at hj_lt ⊢; omega⟩
            (by change j' < i₀.val; omega)

/-- `Theorem 8` (`ELDL ⊆ kSTAT_poly`, Cold-P2 repaired): appends fallback zero branch
`(constIntForm n 0, false)` (`s + 1` total) and constructs `2(s + 1)` forms with `M = 2s + 2`
and `k = s + 2` in `KStatSingleRep n` (plus two-sided `KStatRep n`), with polynomial weights. -/
theorem thm8_eldl_to_kstat {n W : ℕ} (E : ELDL n) (hW : E.WeightBoundedBy (W : ℤ)) :
    let s := E.branches.length
    let W₁ : ℤ := (2 * (s : ℤ) + 2) * (W : ℤ) + ((s : ℤ) + 1)
    (∃ r : KStatSingleRep n, r.termCount = 2 * s + 2 ∧ r.WeightBoundedBy W₁ ∧
        r.Computes (s + 2) E.eval) ∧
      (∃ rk : KStatRep n, rk.termCount = 4 * s + 4 ∧
        rk.WeightBoundedBy ((2 * (2 * s + 2 : ℕ) : ℤ) * W₁ + (2 * (2 * s + 2 : ℕ) : ℤ)) ∧
        rk.Computes (s + 2) (s + 2) E.eval) := by
  intro s W₁
  let ext := E.branches ++ [(constIntForm n 0, false)]
  have hext_len : ext.length = s + 1 := by simp [ext, s]
  let M : ℤ := 2 * (s : ℤ) + 2
  let posVal : Fin ext.length → ℤ → ℤ := fun j z => M * z + ((j.val : ℤ) + 1)
  let negVal : Fin ext.length → ℤ → ℤ := fun j z => -M * z - ((j.val : ℤ) + 1)
  let posForms := (List.finRange ext.length).map fun i =>
    (scaleShiftForm M ((i.val : ℤ) + 1) (ext[i.val]).1, (ext[i.val]).2)
  let negForms := (List.finRange ext.length).map fun i =>
    (scaleShiftForm (-M) (-((i.val : ℤ) + 1)) (ext[i.val]).1, (ext[i.val]).2)
  let rs : KStatSingleRep n := ⟨posForms ++ negForms⟩
  have hterm : rs.termCount = 2 * s + 2 := by
    simp [rs, KStatSingleRep.termCount, posForms, negForms, hext_len]; omega
  have hW_ext : ∀ i : Fin ext.length, (ext[i.val]).1.BoundedBy (W : ℤ) := fun i => by
    have hmem : ext[i.val] ∈ E.branches ++ [(constIntForm n 0, false)] := List.getElem_mem i.isLt
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hb | heq
    · exact hW _ hb
    · rw [heq]; exact (boundedBy_constIntForm n 0).mono (by simp)
  have hW_rs : rs.WeightBoundedBy W₁ := by
    have hstep_b : ∀ (sg : ℤ), (sg = 1 ∨ sg = -1) → ∀ i : Fin ext.length,
        (scaleShiftForm (sg * M) (sg * ((i.val : ℤ) + 1)) (ext[i.val]).1).BoundedBy W₁ := by
      intro sg hsg i
      have hsg_abs : |sg| = 1 := by rcases hsg with rfl | rfl <;> norm_num
      have hb := boundedBy_scaleShiftForm_int (sg * M) (sg * ((i.val : ℤ) + 1)) (hW_ext i)
      have hi_lt : i.val < s + 1 := by rw [← hext_len]; exact i.isLt
      have hM : |sg * M| = 2 * (s : ℤ) + 2 := by
        rw [abs_mul, hsg_abs, one_mul]; dsimp [M]; rw [abs_of_nonneg (by positivity)]
      have hc : |sg * ((i.val : ℤ) + 1)| ≤ (s : ℤ) + 1 := by
        rw [abs_mul, hsg_abs, one_mul, abs_of_nonneg (by positivity)]; exact_mod_cast hi_lt
      exact hb.mono (by rw [hM]; linarith)
    intro pr hpr
    simp only [rs, List.mem_append, posForms, negForms, List.mem_map, List.mem_finRange, true_and] at hpr
    rcases hpr with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa [one_mul] using hstep_b 1 (Or.inl rfl) i
    · simpa [neg_one_mul] using hstep_b (-1) (Or.inr rfl) i
  have hrs : rs.Computes (s + 2) E.eval := by
    have hlen_rs : rs.forms.length = 2 * s + 2 := hterm
    refine ⟨by omega, by rw [hlen_rs]; omega, fun x => ?_⟩
    obtain ⟨i₀, hi₀_z, hi₀_min, hi₀_val⟩ := eldl_first_zero_witness E x
    have hi₀_lt : i₀.val < s + 1 := by rw [← hext_len]; exact i₀.isLt
    let idx0 : Fin rs.forms.length := ⟨i₀.val, by rw [hlen_rs]; omega⟩
    have hidx0_eq : rs.forms[idx0] =
        (scaleShiftForm M ((i₀.val : ℤ) + 1) (ext[i₀.val]).1, (ext[i₀.val]).2) := by
      dsimp [rs, idx0]; rw [List.getElem_append_left (by simp [posForms]; exact i₀.isLt)]; simp [posForms]
    let v₀ : ℤ := (i₀.val : ℤ) + 1
    have hval0 : (rs.forms[idx0]).1.eval x = v₀ := by
      rw [hidx0_eq, eval_scaleShiftForm, hi₀_z]; dsimp [v₀]; ring
    have hlab0 : (rs.forms[idx0]).2 = E.eval x := by rw [hidx0_eq]; exact hi₀_val
    let valAt : Fin ext.length → ℤ := fun j => (ext[j.val]).1.eval x
    have hj_dich : ∀ j : Fin ext.length, j ≠ i₀ →
        (posVal j (valAt j) < v₀ ∧ v₀ < negVal j (valAt j)) ∨
        (negVal j (valAt j) < v₀ ∧ v₀ < posVal j (valAt j)) := by
      intro j hj
      have hj_lt : j.val < s + 1 := by rw [← hext_len]; exact j.isLt
      have hj_le : j.val ≤ s := by omega
      have hne_nat : j.val ≠ i₀.val := Fin.val_ne_of_ne hj
      have hij_sum : (j.val : ℤ) + (i₀.val : ℤ) ≤ 2 * (s : ℤ) - 1 := by omega
      by_cases hzv : valAt j = 0
      · have hnot : ¬ (j.val < i₀.val) := fun hlt => hi₀_min j hlt hzv
        right; dsimp [posVal, negVal, v₀]; rw [hzv]; constructor <;> omega
      · by_cases hpos : 1 ≤ valAt j
        · right; dsimp [posVal, negVal, v₀, M]
          have h1 : (2 * (s : ℤ) + 2) ≤ (2 * (s : ℤ) + 2) * valAt j := by nlinarith
          have h1' : (2 * (s : ℤ) + 2) * valAt j ≥ 2 * (s : ℤ) + 2 := h1
          have h2 : -(2 * (s : ℤ) + 2) * valAt j ≤ -(2 * (s : ℤ) + 2) := by
            have := neg_mul (2 * (s : ℤ) + 2) (valAt j); linarith
          constructor <;> linarith
        · have hneg : valAt j ≤ -1 := by omega
          left; dsimp [posVal, negVal, v₀, M]
          have h1 : (2 * (s : ℤ) + 2) * valAt j ≤ -(2 * (s : ℤ) + 2) := by nlinarith
          have h1' : (2 * (s : ℤ) + 2) ≤ -(2 * (s : ℤ) + 2) * valAt j := by
            have := neg_mul (2 * (s : ℤ) + 2) (valAt j); linarith
          constructor <;> linarith
    have hsplit_cnt : ∀ P : ℤ → Bool, rs.forms.countP (fun pr => P (pr.1.eval x)) =
        ∑ j : Fin ext.length,
          ((if P (posVal j (valAt j)) then 1 else 0) + (if P (negVal j (valAt j)) then 1 else 0)) := by
      intro P
      have hcnt : ∀ (M' sg : ℤ) (outFn : Fin ext.length → ℤ → ℤ),
          (∀ j : Fin ext.length, (scaleShiftForm M' (sg * ((j.val : ℤ) + 1)) (ext[j.val]).1).eval x =
            outFn j (valAt j)) →
          ((List.finRange ext.length).map fun i =>
            (scaleShiftForm M' (sg * ((i.val : ℤ) + 1)) (ext[i.val]).1, (ext[i.val]).2)).countP
              (fun pr => P (pr.1.eval x)) = ∑ j : Fin ext.length, if P (outFn j (valAt j)) then 1 else 0 :=
        fun M' sg outFn hfn => by
          rw [List.countP_map, countP_finRange_eq_card_filter, Finset.card_filter]
          exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp_def, hfn j]
      have hp : posForms.countP (fun pr => P (pr.1.eval x)) =
          ∑ j : Fin ext.length, if P (posVal j (valAt j)) then 1 else 0 := by
        simpa [posForms] using hcnt M 1 posVal fun j => by simp [eval_scaleShiftForm, posVal, valAt]
      have hn' : negForms.countP (fun pr => P (pr.1.eval x)) =
          ∑ j : Fin ext.length, if P (negVal j (valAt j)) then 1 else 0 := by
        simpa [negForms] using hcnt (-M) (-1) negVal fun j => by simp [eval_scaleShiftForm, negVal, valAt]; ring
      rw [show rs.forms = posForms ++ negForms from rfl, List.countP_append, hp, hn', Finset.sum_add_distrib]
    refine ⟨idx0, ?_, ?_, hlab0⟩
    · rw [hval0, hsplit_cnt (fun z => decide (z < v₀))]
      have h1 : ∀ j : Fin ext.length,
          (if decide (posVal j (valAt j) < v₀) = true then 1 else 0) +
            (if decide (negVal j (valAt j) < v₀) = true then 1 else 0) = 1 := fun j => by
        by_cases hj : j = i₀
        · rw [hj]; have hz : valAt i₀ = 0 := hi₀_z; simp [posVal, negVal, hz, v₀]; omega
        · rcases hj_dich j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, not_lt_of_gt h2]
      simp_rw [h1]; simp [hext_len]
    · rw [hval0, hsplit_cnt (fun z => decide (z = v₀)), Finset.sum_eq_single i₀]
      · have hz : valAt i₀ = 0 := hi₀_z; simp [posVal, negVal, hz, v₀]; omega
      · intro j _ hj; rcases hj_dich j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1.ne, h2.ne']
      · intro hi_n; exact absurd (Finset.mem_univ i₀) hi_n
  obtain ⟨rk, hterm_rk, hW_rk, hcomp_rk⟩ := thm5_backward rs hW_rs hrs
  refine ⟨⟨rs, hterm, hW_rs, hrs⟩, rk, by rw [hterm] at hterm_rk; omega, by simpa [hterm] using hW_rk, hcomp_rk⟩

/-! ## Section 4: Decision Lists & Depth-2/3 Threshold Bridges (`Lemmas 1, 2, 8`, `Corollary 3`, `Theorems 14–15`) -/

/-- Linear Decision List (`LDL`, `DPR24 Def 5`): ordered rules `(L_i, c_i)` firing on first
`i` with `0 ≤ L_i.eval x`, defaulting to `false` if no rule matches. -/
structure LDL (n : ℕ) where
  -- Ordered list of `(L_i, c_i)` linear-threshold rules.
  rules : List (IntAffineForm n × Bool)

/-- Number of threshold rules in an `LDL`. -/
def LDL.size {n : ℕ} (D : LDL n) : ℕ := D.rules.length

/-- Evaluates an `LDL` on `x : Fin n → Bool`. -/
def LDL.eval {n : ℕ} (D : LDL n) (x : Fin n → Bool) : Bool :=
  D.rules.foldr (fun r acc => if 0 ≤ r.1.eval x then r.2 else acc) false

/-- Weight bound across all rules in an `LDL`. -/
def LDL.WeightBoundedBy {n : ℕ} (D : LDL n) (W : ℤ) : Prop :=
  ∀ r ∈ D.rules, r.1.BoundedBy W

private lemma ldl_foldr_skip {n : ℕ} (xs ys : List (IntAffineForm n × Bool)) (x : Fin n → Bool)
    (init : Bool) (hskip : ∀ r ∈ xs, ¬ 0 ≤ r.1.eval x) :
    (xs ++ ys).foldr (fun r acc => if 0 ≤ r.1.eval x then r.2 else acc) init =
      ys.foldr (fun r acc => if 0 ≤ r.1.eval x then r.2 else acc) init := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha := hskip a (by simp)
    simp only [List.cons_append, List.foldr_cons, ha, ↓reduceIte]
    exact ih fun r hr => hskip r (List.mem_cons_of_mem a hr)

private lemma ldl_foldr_hit_append {n : ℕ} (xs ys : List (IntAffineForm n × Bool)) (x : Fin n → Bool)
    (c init : Bool) (hhit : ∃ r ∈ xs, 0 ≤ r.1.eval x)
    (hlbl : ∀ r ∈ xs, 0 ≤ r.1.eval x → r.2 = c) :
    (xs ++ ys).foldr (fun r acc => if 0 ≤ r.1.eval x then r.2 else acc) init = c := by
  induction xs with
  | nil => rcases hhit with ⟨_, hm, _⟩; cases hm
  | cons a tl ih =>
    simp only [List.cons_append, List.foldr_cons]
    by_cases ha : 0 ≤ a.1.eval x
    · simp [ha, hlbl a List.mem_cons_self ha]
    · simp only [ha, ↓reduceIte]
      rcases hhit with ⟨r, hr, hr0⟩
      rcases List.mem_cons.mp hr with rfl | htl
      · exact absurd hr0 ha
      · exact ih ⟨r, htl, hr0⟩ fun u hu hu0 => hlbl u (List.mem_cons_of_mem a hu) hu0

/-- `Lemma 1` (`MPPTF(W) ⊆ LDL`): scanning threshold values `v ∈ [-W(n+1), W(n+1)]` compiles an
`m`-term weight-`W` `MPPTF` into an `LDL` of size `(2 W (n + 1) + 1) m` with weights `≤ W(n + 2)`. -/
theorem lemma1_mpptf_to_ldl {n W : ℕ} (M : MPPTF n) (hW : M.WeightBoundedBy (W : ℤ))
    {f : (Fin n → Bool) → Bool} (hM : M.Computes f) :
    let B := W * (n + 1)
    ∃ D : LDL n, D.size = (2 * B + 1) * M.termCount ∧
      D.WeightBoundedBy ((B : ℤ) + (W : ℤ)) ∧ D.eval = f := by
  intro B
  let flipForm : ℤ → IntAffineForm n → IntAffineForm n := fun v L => ⟨fun i => -L.weights i, v - L.const⟩
  let block : ℕ → List (IntAffineForm n × Bool) := fun k =>
    let v : ℤ := (k : ℤ) - (B : ℤ)
    M.left.map (fun L => (flipForm v L, true)) ++ M.right.map (fun R => (flipForm v R, false))
  let D : LDL n := { rules := (List.range (2 * B + 1)).flatMap block }
  have hflip_eval : ∀ v L x, (flipForm v L).eval x = v - L.eval x := fun v L x => by
    unfold flipForm IntAffineForm.eval; simp [Finset.sum_neg_distrib]; ring
  have hsz : D.size = (2 * B + 1) * M.termCount := by
    simp [D, LDL.size, block, MPPTF.termCount, List.length_flatMap, List.map_const',
      List.sum_replicate, smul_eq_mul]
  have hWb : D.WeightBoundedBy ((B : ℤ) + (W : ℤ)) := by
    have hflip_bd : ∀ k < 2 * B + 1, ∀ L ∈ M.left ++ M.right,
        (flipForm ((k : ℤ) - B) L).BoundedBy ((B : ℤ) + (W : ℤ)) := fun k hk L hL => by
      have hb := hW L hL
      refine ⟨fun i => ?_, ?_⟩
      · dsimp [flipForm]; rw [abs_neg]; exact le_trans (hb.1 i) (by omega)
      · dsimp [flipForm]
        exact le_trans (abs_sub _ _) (add_le_add (abs_le.mpr ⟨by omega, by omega⟩) hb.2)
    intro r hr
    simp only [D, List.mem_flatMap, List.mem_range, block, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨k, hk, ⟨L, hL, rfl⟩ | ⟨R, hR, rfl⟩⟩
    · exact hflip_bd k hk L (List.mem_append_left _ hL)
    · exact hflip_bd k hk R (List.mem_append_right _ hR)
  refine ⟨D, hsz, hWb, funext fun x => ?_⟩
  have hx := hM x
  have heval_pick : ∀ (v₀ : ℤ) (c : Bool), -(B : ℤ) ≤ v₀ → v₀ ≤ B →
      (∀ L ∈ M.left, c = true → v₀ ≤ L.eval x) → (∀ R ∈ M.right, c = true → v₀ ≤ R.eval x) →
      (∀ R ∈ M.right, c = false → v₀ ≤ R.eval x) → (∀ L ∈ M.left, c = false → v₀ < L.eval x) →
      (c = true → ∃ L ∈ M.left, L.eval x = v₀) → (c = false → ∃ R ∈ M.right, R.eval x = v₀) →
      D.eval x = c := fun v₀ c hv_lo hv_hi hLt hRt hRf hLf hcT hcF => by
    let k₀ : ℕ := Int.toNat (v₀ + B)
    have hk₀_val : (k₀ : ℤ) - B = v₀ := by omega
    have hrange_split : ∀ a b : ℕ, List.range (a + 1 + b) =
        List.range a ++ a :: (List.range b).map (fun j => a + 1 + j) := by
      intro a b; induction b with
      | zero => rw [Nat.add_zero, List.range_succ]; simp
      | succ b ih =>
        rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
          List.map_singleton, List.append_assoc, List.cons_append]
    have hsplit_r : List.range (2 * B + 1) =
        List.range k₀ ++ k₀ :: (List.range (2 * B - k₀)).map (fun j => k₀ + 1 + j) :=
      (congrArg List.range (by omega : 2 * B + 1 = k₀ + 1 + (2 * B - k₀))).trans
        (hrange_split k₀ (2 * B - k₀))
    have hpre_skip : ∀ r ∈ ((List.range k₀).flatMap block), ¬ 0 ≤ r.1.eval x := by
      intro r hr; simp only [List.mem_flatMap, List.mem_range, block, List.mem_append, List.mem_map] at hr
      rcases hr with ⟨k, hk, ⟨L, hL, rfl⟩ | ⟨R, hR, rfl⟩⟩ <;> rw [hflip_eval] <;>
        have hkv : (k : ℤ) - B < v₀ := by omega
      · cases c
        · have := hLf L hL rfl; omega
        · have := hLt L hL rfl; omega
      · cases c
        · have := hRf R hR rfl; omega
        · have := hRt R hR rfl; omega
    dsimp [LDL.eval, D]; rw [hsplit_r, List.flatMap_append, List.flatMap_cons, ldl_foldr_skip _ _ x false hpre_skip]
    cases c with
    | false =>
      rcases hcF rfl with ⟨R₀, hR₀, hR₀e⟩
      have hL_skip : ∀ r ∈ M.left.map (fun L => (flipForm ((k₀ : ℤ) - B) L, true)), ¬ 0 ≤ r.1.eval x := by
        intro r hr; rcases List.mem_map.mp hr with ⟨L, hL, rfl⟩
        rw [hflip_eval, hk₀_val]; have := hLf L hL rfl; omega
      have hgrp : block k₀ ++ (List.map (fun j => k₀ + 1 + j) (List.range (2 * B - k₀))).flatMap block =
          M.left.map (fun L => (flipForm ((k₀ : ℤ) - B) L, true)) ++
          (M.right.map (fun R => (flipForm ((k₀ : ℤ) - B) R, false)) ++
            (List.map (fun j => k₀ + 1 + j) (List.range (2 * B - k₀))).flatMap block) := by
        simp [block, List.append_assoc]
      rw [hgrp, ldl_foldr_skip _ _ x _ hL_skip]
      exact ldl_foldr_hit_append (M.right.map (fun R => (flipForm ((k₀ : ℤ) - B) R, false))) _ x false _
        ⟨(flipForm ((k₀ : ℤ) - B) R₀, false), List.mem_map_of_mem hR₀,
          by rw [hflip_eval, hk₀_val, hR₀e]; omega⟩
        fun r hr _ => by rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
    | true =>
      rcases hcT rfl with ⟨L₀, hL₀, hL₀e⟩
      change (block k₀ ++ (List.map (fun j => k₀ + 1 + j) (List.range (2 * B - k₀))).flatMap block).foldr
        (fun r acc => if 0 ≤ r.1.eval x then r.2 else acc) false = true
      rw [show block k₀ ++ (List.map (fun j => k₀ + 1 + j) (List.range (2 * B - k₀))).flatMap block =
          M.left.map (fun L => (flipForm ((k₀ : ℤ) - B) L, true)) ++
          (M.right.map (fun R => (flipForm ((k₀ : ℤ) - B) R, false)) ++
            (List.map (fun j => k₀ + 1 + j) (List.range (2 * B - k₀))).flatMap block) by
        simp [block, List.append_assoc]]
      exact ldl_foldr_hit_append (M.left.map (fun L => (flipForm ((k₀ : ℤ) - B) L, true))) _ x true _
        ⟨(flipForm ((k₀ : ℤ) - B) L₀, true), List.mem_map_of_mem hL₀,
          by rw [hflip_eval, hk₀_val, hL₀e]; omega⟩
        fun r hr _ => by rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
  have hBeq : (B : ℤ) = (W : ℤ) * ((n : ℤ) + 1) := by simp [B]
  cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
  · rcases hx with ⟨R₀, hR₀, hlt⟩
    obtain ⟨Rm, hRm, hRmin⟩ := list_min_witness M.right (List.ne_nil_of_mem hR₀) (fun R => R.eval x)
    have hB := abs_le.mp (IntAffineForm.eval_abs_le (hW Rm (List.mem_append_right _ hRm)) x)
    exact heval_pick (Rm.eval x) false (by linarith) (by linarith) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun R hR _ => hRmin R hR)
      (fun L hL _ => lt_of_le_of_lt (hRmin R₀ hR₀) (hlt L hL))
      (fun h => by cases h) (fun _ => ⟨Rm, hRm, rfl⟩)
  · rcases hx with ⟨L₀, hL₀, hle⟩
    obtain ⟨Lm, hLm, hLmin⟩ := list_min_witness M.left (List.ne_nil_of_mem hL₀) (fun L => L.eval x)
    have hB := abs_le.mp (IntAffineForm.eval_abs_le (hW Lm (List.mem_append_left _ hLm)) x)
    exact heval_pick (Lm.eval x) true (by linarith) (by linarith) (fun L hL _ => hLmin L hL)
      (fun R hR _ => le_trans (hLmin L₀ hL₀) (hle R hR)) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ => ⟨Lm, hLm, rfl⟩) (fun h => by cases h)

/-- Depth-2 `OMB ◦ THR` decision-list circuit (`DPR24 §5`, `TR13-021 Lem 22`): ordered `(L_i, b_i)`
gates firing on first `0 ≤ L_i.eval x`, defaulting to `false` when no gate matches. -/
structure OMBThrCircuit (n : ℕ) where
  -- Ordered list of `(L_i, outputBit_i)` threshold gates.
  gates : List (IntAffineForm n × Bool)

/-- Number of threshold gates in an `OMBThrCircuit`. -/
def OMBThrCircuit.size {n : ℕ} (C : OMBThrCircuit n) : ℕ := C.gates.length

/-- Evaluates an `OMBThrCircuit` on `x : Fin n → Bool`. -/
def OMBThrCircuit.eval {n : ℕ} (C : OMBThrCircuit n) (x : Fin n → Bool) : Bool :=
  C.gates.foldr (fun g acc => if 0 ≤ g.1.eval x then g.2 else acc) false

/-- Weight bound across all threshold gates in an `OMBThrCircuit`. -/
def OMBThrCircuit.WeightBoundedBy {n : ℕ} (C : OMBThrCircuit n) (W : ℤ) : Prop :=
  ∀ g ∈ C.gates, g.1.BoundedBy W

/-- Strict alternating-bit property (`OMB_m`) where consecutive gates carry opposite output bits. -/
def OMBThrCircuit.Alternates {n : ℕ} (C : OMBThrCircuit n) : Prop :=
  ∀ (i : Fin C.gates.length), (C.gates[i]).2 = decide (i.val % 2 = 0)

/-- Inlined Hansen–Podolskii (`TR13-021`, `Lemma 22`): an `s`-gate weight-`W` `OMBThrCircuit`
compiles to an `(s + 1)`-term `MPPTF` via exponentially decreasing radix `B = 2 W (n + 1) + 2`. -/
theorem omb_thr_to_mpptf {n W : ℕ} (C : OMBThrCircuit n) (hW : C.WeightBoundedBy (W : ℤ)) :
    let s := C.gates.length
    let B : ℤ := 2 * (W : ℤ) * ((n : ℤ) + 1) + 2
    ∃ M : MPPTF n, M.termCount = s + 1 ∧ M.WeightBoundedBy (B ^ s) ∧ M.Computes C.eval := by
  intro s B
  have hBge : 2 ≤ B := by dsimp [B]; nlinarith [Int.natCast_nonneg W, Int.natCast_nonneg n]
  let formAt : Fin s → IntAffineForm n := fun i =>
    scaleShiftForm (-(2 * B ^ (s - 1 - i.val))) (-(B ^ (s - 1 - i.val))) (C.gates[i]).1
  let formEval : Fin s → (Fin n → Bool) → ℤ := fun i x =>
    -(B ^ (s - 1 - i.val)) * (2 * (C.gates[i]).1.eval x + 1)
  have hfev : ∀ i x, (formAt i).eval x = formEval i x := fun i x => by
    dsimp [formAt, formEval]; rw [eval_scaleShiftForm]; ring
  let idxs := List.finRange s
  let M : MPPTF n :=
    { left := (idxs.filter (fun i => (C.gates[i]).2)).map formAt
      right := ((idxs.filter (fun i => !(C.gates[i]).2)).map formAt) ++ [constIntForm n 0] }
  have hterm : M.termCount = s + 1 := by
    have hp : ∀ ls : List (Fin s), (ls.filter (fun i => (C.gates[i]).2)).length +
        (ls.filter (fun i => !(C.gates[i]).2)).length = ls.length := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        cases h : (C.gates[a]).2 <;>
          simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, List.length_cons] at ih ⊢ <;> omega
    rw [MPPTF.termCount]; dsimp [M]
    simp only [List.length_append, List.length_map, List.length_singleton]
    have hp0 := hp idxs
    simp only [Fin.getElem_fin] at hp0 ⊢
    rw [← add_assoc, hp0, List.length_finRange]
  have hWb : M.WeightBoundedBy (B ^ s) := by
    have hpow_le : ∀ (i : Fin s), B ^ (s - 1 - i.val) * (2 * (W : ℤ) + 1) ≤ B ^ s := fun i => by
      have hw : 2 * (W : ℤ) + 1 ≤ B := by dsimp [B]; nlinarith [Int.natCast_nonneg W, Int.natCast_nonneg n]
      calc B ^ (s - 1 - i.val) * (2 * (W : ℤ) + 1) ≤ B ^ (s - 1 - i.val) * B :=
            mul_le_mul_of_nonneg_left hw (pow_nonneg (by omega) _)
        _ = B ^ (s - 1 - i.val + 1) := (pow_succ _ _).symm
        _ ≤ B ^ s := pow_le_pow_right₀ (by omega) (by omega)
    intro L hL; simp only [M, List.mem_append, List.mem_map, List.mem_singleton] at hL
    rcases hL with ⟨i, _, rfl⟩ | (⟨i, _, rfl⟩ | rfl)
    · exact (boundedBy_scaleShiftForm_int _ _ (hW _ (List.getElem_mem i.isLt))).mono (by
        rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_trans (by ring_nf; exact le_rfl) (hpow_le i))
    · exact (boundedBy_scaleShiftForm_int _ _ (hW _ (List.getElem_mem i.isLt))).mono (by
        rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_trans (by ring_nf; exact le_rfl) (hpow_le i))
    · exact (boundedBy_constIntForm n 0).mono (by simp; positivity)
  refine ⟨M, hterm, hWb, fun x => ?_⟩
  have hbnd : ∀ (i : Fin s), |2 * (C.gates[i]).1.eval x + 1| ≤ B - 1 := fun i => by
    have he : |(C.gates[i]).1.eval x| ≤ (W : ℤ) * ((n : ℤ) + 1) := by
      simpa using IntAffineForm.eval_abs_le (hW _ (List.getElem_mem i.isLt)) x
    have h2 : |2 * (C.gates[i]).1.eval x + 1| ≤ 2 * |(C.gates[i]).1.eval x| + 1 :=
      (abs_add_le (2 * (C.gates[i]).1.eval x) 1).trans_eq
        (by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), abs_one])
    have h3 : 2 * ((W : ℤ) * ((n : ℤ) + 1)) + 1 = B - 1 := by dsimp [B]; ring
    linarith
  have hdec_gt : ∀ (i j : Fin s), i.val < j.val → -(B ^ (s - 1 - i.val)) < formEval j x := fun i j hij => by
    have hj_abs : |formEval j x| ≤ B ^ (s - 1 - j.val) * (B - 1) := by
      dsimp [formEval]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hbnd j) (by positivity)
    have hlt_pow : B ^ (s - 1 - j.val) * (B - 1) < B ^ (s - 1 - i.val) := by
      have h1 : B ^ (s - 1 - j.val) * (B - 1) < B ^ (s - 1 - j.val) * B :=
        mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega : 0 < B) (s - 1 - j.val))
      exact lt_of_lt_of_le h1 (by rw [← pow_succ]; exact pow_le_pow_right₀ (by omega) (by omega))
    exact (abs_lt.mp (lt_of_le_of_lt hj_abs hlt_pow)).1
  have hfind : (∀ i : Fin s, ¬ 0 ≤ (C.gates[i]).1.eval x) ∨ ∃ i₀ : Fin s,
      0 ≤ (C.gates[i₀]).1.eval x ∧ ∀ j : Fin s, j.val < i₀.val → ¬ 0 ≤ (C.gates[j]).1.eval x := by
    by_cases hnone : ∀ i : Fin s, ¬ 0 ≤ (C.gates[i]).1.eval x
    · exact Or.inl hnone
    · rw [not_forall] at hnone; rcases hnone with ⟨i, hi⟩; rw [not_not] at hi
      let S := Finset.univ.filter fun j : Fin s => 0 ≤ (C.gates[j]).1.eval x
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact Or.inr ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj hok => by
        have hm := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok⟩); omega⟩
  rcases hfind with hnone | ⟨i₀, hi₀, hmin⟩
  · have hev : C.eval x = false := by
      simpa [OMBThrCircuit.eval] using ldl_foldr_skip C.gates [] x false fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg; exact hnone ⟨i, hi⟩
    simp only [hev, Bool.false_eq_true, ↓reduceIte]
    refine ⟨constIntForm n 0, by simp [M], fun L hL => ?_⟩
    simp only [M, List.mem_map, List.mem_filter] at hL
    rcases hL with ⟨j, _, rfl⟩; rw [eval_constIntForm, hfev]
    have hlj : 2 * (C.gates[j]).1.eval x + 1 ≤ -1 := by have := hnone j; omega
    have hneg : 1 ≤ -(2 * (C.gates[j]).1.eval x + 1) := by omega
    have hp := mul_pos (pow_pos (by omega : 0 < B) (s - 1 - j.val)) hneg
    have hfm : formEval j x = B ^ (s - 1 - j.val) * -(2 * (C.gates[j]).1.eval x + 1) := by
      dsimp [formEval]; ring
    linarith
  · have hsp : C.gates = List.take i₀.val C.gates ++ (C.gates[i₀.val]'i₀.isLt :: List.drop (i₀.val + 1) C.gates) := by
      rw [← List.drop_eq_getElem_cons i₀.isLt, List.take_append_drop]
    have hfirst : C.eval x = (C.gates[i₀]).2 := by
      dsimp [OMBThrCircuit.eval]
      conv_lhs => rw [hsp]
      rw [ldl_foldr_skip _ _ x false fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg; rw [List.length_take] at hj
        have hjlt : j < i₀.val := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
        simpa [List.getElem_take] using hmin ⟨j, Nat.lt_trans hjlt i₀.isLt⟩ hjlt]
      have hi₀' : 0 ≤ (C.gates[i₀.val]'i₀.isLt).1.eval x := hi₀
      simp only [List.foldr_cons, hi₀', ↓reduceIte]
    have hwin_lt : ∀ j : Fin s, j ≠ i₀ → formEval i₀ x < formEval j x := fun j hne => by
      have hp_i : 1 ≤ B ^ (s - 1 - i₀.val) := one_le_pow₀ (by omega)
      have h0 : formEval i₀ x ≤ -(B ^ (s - 1 - i₀.val)) := by
        dsimp [formEval]
        have he : 1 ≤ 2 * (C.gates[i₀]).1.eval x + 1 := by omega
        calc -(B ^ (s - 1 - i₀.val)) * (2 * (C.gates[i₀]).1.eval x + 1)
            ≤ -(B ^ (s - 1 - i₀.val)) * 1 := by nlinarith
          _ = -(B ^ (s - 1 - i₀.val)) := by ring
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hp_j : 1 ≤ B ^ (s - 1 - j.val) := one_le_pow₀ (by omega)
        have hjpos : 1 ≤ formEval j x := by
          have := hmin j hlt
          have he : 1 ≤ -(2 * (C.gates[j]).1.eval x + 1) := by omega
          have hm := mul_le_mul hp_j he zero_le_one (by omega)
          have hfm : formEval j x = B ^ (s - 1 - j.val) * -(2 * (C.gates[j]).1.eval x + 1) := by
            dsimp [formEval]; ring
          linarith
        linarith
      · exact lt_of_le_of_lt h0 (hdec_gt i₀ j hgt)
    have hwin_zero : formEval i₀ x < 0 := by
      have he : 1 ≤ 2 * (C.gates[i₀]).1.eval x + 1 := by omega
      have hm := mul_pos (pow_pos (by omega : 0 < B) (s - 1 - i₀.val)) he
      have hfm : formEval i₀ x = -(B ^ (s - 1 - i₀.val) * (2 * (C.gates[i₀]).1.eval x + 1)) := by
        dsimp [formEval]; ring
      linarith
    rw [hfirst]; cases hlab : (C.gates[i₀]).2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨formAt i₀, List.mem_append_left _ (List.mem_map.mpr
        ⟨i₀, List.mem_filter.mpr ⟨List.mem_finRange i₀, by simpa [Fin.getElem_fin] using hlab⟩, rfl⟩), fun L hL => ?_⟩
      simp only [M, idxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hL
      rcases hL with ⟨j, hj, hLj⟩; rw [← hLj, hfev, hfev]
      exact hwin_lt j (fun h => by
        have h1 : (C.gates[i₀.val]).2 = true := h ▸ hj
        have h2 : (C.gates[i₀.val]).2 = false := hlab
        exact Bool.false_ne_true (h2.symm.trans h1))
    | true =>
      simp only [↓reduceIte]
      refine ⟨formAt i₀, List.mem_map.mpr
        ⟨i₀, List.mem_filter.mpr ⟨List.mem_finRange i₀, by simpa [Fin.getElem_fin] using hlab⟩, rfl⟩, fun R hR => ?_⟩
      simp only [M, idxs, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
        List.mem_singleton, true_and] at hR
      rcases hR with ⟨j, hj, hRj⟩ | rfl
      · rw [← hRj, hfev, hfev]
        exact le_of_lt (hwin_lt j (fun h => by
          have h1 : (!C.gates[i₀.val].2) = true := h ▸ hj
          have h2 : (C.gates[i₀.val]).2 = true := hlab
          simp [h2] at h1))
      · rw [hfev, eval_constIntForm]; exact le_of_lt hwin_zero

/-- Pad an `LDL` with always-false `(constIntForm n (-1), _)` rules to strictly alternate labels. -/
def ldlToOmbAux {n : ℕ} (want : Bool) : List (IntAffineForm n × Bool) → List (IntAffineForm n × Bool)
  | [] => []
  | (L, b) :: tl =>
    if b = want then (L, b) :: ldlToOmbAux (!want) tl
    else (constIntForm n (-1), want) :: (L, b) :: ldlToOmbAux (!b) tl

/-- Compile `LDL n` to a strictly alternating `OMBThrCircuit n` (`size ≤ 2 * D.size`). -/
def ldlToOmb {n : ℕ} (D : LDL n) : OMBThrCircuit n := ⟨ldlToOmbAux true D.rules⟩

private lemma list_getElem_congr_coll {α : Type*} {l₁ l₂ : List α} (heq : l₁ = l₂)
    (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length) : l₁[k]'h1 = l₂[k]'h2 := by
  subst heq; rfl

private lemma ldlToOmbAux_props {n : ℕ} (want : Bool) (rs : List (IntAffineForm n × Bool)) :
    (ldlToOmbAux want rs).length ≤ 2 * rs.length ∧
    (∀ g ∈ ldlToOmbAux want rs, g.1 = constIntForm n (-1) ∨ g ∈ rs) ∧
    (∀ x, (ldlToOmbAux want rs).foldr (fun g acc => if 0 ≤ g.1.eval x then g.2 else acc) false =
      rs.foldr (fun g acc => if 0 ≤ g.1.eval x then g.2 else acc) false) ∧
    (∀ (i : ℕ) (hi : i < (ldlToOmbAux want rs).length),
      ((ldlToOmbAux want rs)[i]'hi).2 = if i % 2 = 0 then want else !want) := by
  induction rs generalizing want with
  | nil => simp [ldlToOmbAux]
  | cons a tl ih =>
    rcases a with ⟨L, b⟩
    by_cases hb : b = want
    · obtain ⟨h1, h2, h3, h4⟩ := ih (!want)
      have heq : ldlToOmbAux want ((L, b) :: tl) = (L, b) :: ldlToOmbAux (!want) tl := by simp [ldlToOmbAux, hb]
      refine ⟨by rw [heq]; simp; omega, fun g hg => by
        rw [heq] at hg; rcases List.mem_cons.mp hg with rfl | htl; exact Or.inr List.mem_cons_self
        rcases h2 g htl with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h),
        fun x => by rw [heq]; simp [List.foldr_cons, h3 x], fun i hi => ?_⟩
      have hi' : i < ((L, b) :: ldlToOmbAux (!want) tl).length := heq ▸ hi
      rw [list_getElem_congr_coll heq i hi hi']
      cases i with
      | zero => simp [hb]
      | succ j =>
        have hj_lt : j < (ldlToOmbAux (!want) tl).length := by simpa using hi'
        simpa [h4 j hj_lt] using by cases want <;> by_cases hj : j % 2 = 0 <;> simp [hj] <;> omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih (!b)
      have hbw : b = !want := by cases b <;> cases want <;> simp at hb ⊢
      have heq : ldlToOmbAux want ((L, b) :: tl) = (constIntForm n (-1), want) :: (L, b) :: ldlToOmbAux (!b) tl := by
        simp [ldlToOmbAux, hb]
      refine ⟨by rw [heq]; simp; omega, fun g hg => by
        rw [heq] at hg; rcases List.mem_cons.mp hg with rfl | htl; exact Or.inl rfl
        rcases List.mem_cons.mp htl with rfl | htl'; exact Or.inr List.mem_cons_self
        rcases h2 g htl' with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h),
        fun x => by rw [heq]; simp [List.foldr_cons, h3 x], fun i hi => ?_⟩
      have hi' : i < ((constIntForm n (-1), want) :: (L, b) :: ldlToOmbAux (!b) tl).length := heq ▸ hi
      rw [list_getElem_congr_coll heq i hi hi']
      cases i with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simp [hbw]
        | succ k =>
          have hk_lt : k < (ldlToOmbAux (!b) tl).length := by simpa using hi'
          rw [List.getElem_cons_succ, List.getElem_cons_succ, h4 k hk_lt, hbw]
          cases want <;> by_cases hk : k % 2 = 0 <;> simp [hk, show (k + 1 + 1) % 2 = k % 2 by omega]

/-- `LDL` compiles to an alternating `OMBThrCircuit` (`size ≤ 2 * D.size`, weight `max W 1`). -/
theorem ldl_to_omb_thr {n W : ℕ} (D : LDL n) (hW : D.WeightBoundedBy (W : ℤ)) :
    (ldlToOmb D).size ≤ 2 * D.size ∧ (ldlToOmb D).Alternates ∧
    (ldlToOmb D).WeightBoundedBy (max (W : ℤ) 1) ∧ (ldlToOmb D).eval = D.eval := by
  obtain ⟨h1, h2, h3, h4⟩ := ldlToOmbAux_props (n := n) true D.rules
  refine ⟨h1, fun i => ?_, fun g hg => ?_, funext h3⟩
  · dsimp only [ldlToOmb, OMBThrCircuit.Alternates]; exact h4 i.val i.isLt
  rcases h2 g hg with hconst | hmem
  · rw [hconst]; exact (boundedBy_constIntForm n (-1)).mono (by simp)
  · exact (hW g hmem).mono (le_max_left _ _)

/-- `Lemma 2` (`LDL ⊆ mpPTF` via `TR13-021 Lem 22`): an `s`-rule weight-`W` `LDL` compiles to an
`MPPTF` of size `≤ 2s + 1` via alternating `OMBThrCircuit`. -/
theorem lemma2_ldl_to_mpptf {n W : ℕ} (D : LDL n) (hW : D.WeightBoundedBy (W : ℤ)) :
    let W₁ := max W 1
    let B : ℤ := 2 * (W₁ : ℤ) * ((n : ℤ) + 1) + 2
    ∃ M : MPPTF n, M.termCount ≤ 2 * D.size + 1 ∧ M.WeightBoundedBy (B ^ (2 * D.size)) ∧
      M.Computes D.eval := by
  intro W₁ B
  obtain ⟨hsz, _, hWo, hev⟩ := ldl_to_omb_thr D hW
  have hWo' : (ldlToOmb D).WeightBoundedBy (W₁ : ℤ) := fun g hg =>
    (hWo g hg).mono (by simp [W₁])
  obtain ⟨M, hm, hWm, hMm⟩ := omb_thr_to_mpptf (ldlToOmb D) hWo'
  have hBge : 1 ≤ B := by dsimp [B]; nlinarith [Int.natCast_nonneg W₁, Int.natCast_nonneg n]
  exact ⟨M, by rw [hm]; exact Nat.succ_le_succ hsz,
    fun L hL => (hWm L hL).mono (pow_le_pow_right₀ hBge hsz), hev ▸ hMm⟩

/-- `Corollary 3` (bidirectional `LDL` ↔ `NN` size bridge): combining `Lemma 1`, `Lemma 2`,
`Lemma 4`, and `Lemma 5`, subfunctions of size-`s` `LDL`s embed into `(2s + 1)`-anchor `NNRep`s,
and conversely subfunctions of `m`-anchor `NNRep`s compile to `MPPTF`s and polynomial-factor `LDL`s. -/
theorem corollary3_ldl_collapse_of_nn_collapse {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ {s W : ℕ} (D : LDL n), D.size ≤ s → D.WeightBoundedBy (W : ℤ) → D.eval = f →
      ∃ (r : NNRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
        r.size ≤ 2 * s + 1 ∧ r.Computes g ∧ IsSubfunction f g) ∧
    (∀ {n' m : ℕ} (r : NNRep n') (g : (Fin n' → Bool) → Bool),
      r.size ≤ m → r.Computes g → IsSubfunction f g →
      ∃ M : MPPTF n, M.termCount ≤ m ∧ M.Computes f ∧
        ∀ W : ℕ, M.WeightBoundedBy (W : ℤ) →
          ∃ D : LDL n, D.size ≤ (2 * W * (n + 1) + 1) * m ∧ D.eval = f) := by
  refine ⟨fun {s W} D hs hW hev => ?_, fun {n' m} r g hsz hr ⟨v, hv⟩ => ?_⟩
  · obtain ⟨M, hm, _, hMm⟩ := lemma2_ldl_to_mpptf D hW
    obtain ⟨r, g, hrz, hrg, hsub⟩ := lemma5_mpptf_to_nn M f (hev ▸ hMm)
    exact ⟨r, g, hrz.le.trans (hm.trans (by omega)), hrg, ⟨appendFalseSubst n, hsub⟩⟩
  · obtain ⟨M₀, hm₀, hM₀⟩ := lemma4_nn_to_mpptf r g hr
    let M := M₀.subst v
    refine ⟨M, by rw [MPPTF.subst_termCount, hm₀]; exact hsz, M₀.subst_computes hM₀ hv, fun W hWM => ?_⟩
    obtain ⟨D, hDz, _, hDe⟩ := lemma1_mpptf_to_ldl M hWM (M₀.subst_computes hM₀ hv)
    refine ⟨D, ?_, hDe⟩
    rw [hDz]
    exact Nat.mul_le_mul (Nat.le_of_eq (by ring))
      (show M.termCount ≤ m by rw [MPPTF.subst_termCount, hm₀]; exact hsz)

/-- Depth-3 `OR ◦ AND ◦ THR` (or `MAJ`) circuit: disjunction of conjunctions of `0 ≤ L.eval x`. -/
structure OrAndThrCircuit (n : ℕ) where
  -- Conjunction clauses; outer list is ORed and each clause list is ANDed.
  clauses : List (List (IntAffineForm n))

/-- Total gate count of an `OrAndThrCircuit` (`1` OR + `|clauses|` AND + bottom threshold gates). -/
def OrAndThrCircuit.totalGates {n : ℕ} (C : OrAndThrCircuit n) : ℕ :=
  (C.clauses.map List.length).sum + C.clauses.length + 1

/-- Evaluates an `OrAndThrCircuit` on `x : Fin n → Bool`. -/
def OrAndThrCircuit.eval {n : ℕ} (C : OrAndThrCircuit n) (x : Fin n → Bool) : Bool :=
  C.clauses.any (fun cl => cl.all (fun L => decide (0 ≤ L.eval x)))

/-- Depth-3 `AND ◦ OR ◦ THR` (or `MAJ`) circuit: conjunction of disjunctions of `0 ≤ L.eval x`. -/
structure AndOrThrCircuit (n : ℕ) where
  -- Disjunction clauses; outer list is ANDed and each clause list is ORed.
  clauses : List (List (IntAffineForm n))

/-- Total gate count of an `AndOrThrCircuit` (`1` AND + `|clauses|` OR + bottom threshold gates). -/
def AndOrThrCircuit.totalGates {n : ℕ} (C : AndOrThrCircuit n) : ℕ :=
  (C.clauses.map List.length).sum + C.clauses.length + 1

/-- Evaluates an `AndOrThrCircuit` on `x : Fin n → Bool`. -/
def AndOrThrCircuit.eval {n : ℕ} (C : AndOrThrCircuit n) (x : Fin n → Bool) : Bool :=
  C.clauses.all (fun cl => cl.any (fun L => decide (0 ≤ L.eval x)))

private lemma list_sum_map_length_map {α β : Type*} (xs : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ xs, (f a).length = k) : (xs.map (fun a => (f a).length)).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [hk a List.mem_cons_self, ih fun b hb => hk b (List.mem_cons_of_mem a hb), Nat.succ_mul, Nat.add_comm]

private lemma round_pair_sep {n : ℕ} (r : NNRep n) :
    ∃ (rf : (Fin n → ℝ) → IntAffineForm n),
      ∀ (x : Fin n → Bool) (p : Fin n → ℝ) (_ : p ∈ r.pos) (q : Fin n → ℝ) (_ : q ∈ r.neg),
        (sqDist x p < sqDist x q → (rf p).eval x < (rf q).eval x) ∧
        (sqDist x q < sqDist x p → (rf q).eval x < (rf p).eval x) := by
  classical
  have hlt_real : ∀ (x : Fin n → Bool) (p q : Fin n → ℝ), sqDist x p < sqDist x q ↔
      (realFormOfAnchor p).eval x < (realFormOfAnchor q).eval x := fun x p q => by
    rw [sqDist_eq_boolWeight_add_realForm x p, sqDist_eq_boolWeight_add_realForm x q]
    exact add_lt_add_iff_left _
  let S : Finset ℝ := (Finset.univ : Finset (Fin n → Bool)).biUnion fun x =>
    (r.pos.toFinset ×ˢ r.neg.toFinset).image
      (fun pq => |(realFormOfAnchor pq.2).eval x - (realFormOfAnchor pq.1).eval x|)
  let Spos := S.filter (fun z => 0 < z)
  obtain ⟨δ, hδpos, hδmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, 0 < z → δ ≤ z :=
    if hne : Spos.Nonempty then ⟨Spos.min' hne, (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2,
      fun z hz hzp => Finset.min'_le Spos z (Finset.mem_filter.mpr ⟨hz, hzp⟩)⟩
    else ⟨1, zero_lt_one, fun z hz hzp => absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzp⟩⟩ hne⟩
  obtain ⟨D, hDgt⟩ := exists_nat_gt ((2 * ((n : ℝ) + 1)) / δ)
  let D' := max D 1
  have hD'_delta : 2 * ((n : ℝ) + 1) < (D' : ℝ) * δ := by
    have h1 : (2 * ((n : ℝ) + 1)) / δ < (D' : ℝ) := lt_of_lt_of_le hDgt (by exact_mod_cast le_max_left D 1)
    have h2 := mul_lt_mul_of_pos_right h1 hδpos; rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h2
  refine ⟨roundAnchorForm D', fun x p hp q hq => ?_⟩
  have hgap_mem : |(realFormOfAnchor q).eval x - (realFormOfAnchor p).eval x| ∈ S :=
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp, List.mem_toFinset.mpr hq⟩, rfl⟩⟩
  have hp_e := roundAnchorForm_error D' p x; have hq_e := roundAnchorForm_error D' q x
  constructor
  · intro hlt
    have hpos : 0 < (realFormOfAnchor q).eval x - (realFormOfAnchor p).eval x :=
      sub_pos.mpr ((hlt_real x p q).mp hlt)
    have hg := hδmin _ hgap_mem (abs_pos.mpr hpos.ne'); rw [abs_of_pos hpos] at hg
    exact_mod_cast (by nlinarith [hp_e.1, hp_e.2, hq_e.1, hq_e.2, hD'_delta, hg] :
      ((roundAnchorForm D' p).eval x : ℝ) < ((roundAnchorForm D' q).eval x : ℝ))
  · intro hlt
    have hpos : 0 < (realFormOfAnchor p).eval x - (realFormOfAnchor q).eval x :=
      sub_pos.mpr ((hlt_real x q p).mp hlt)
    have hg := hδmin _ hgap_mem (by rw [abs_sub_comm]; exact abs_pos.mpr hpos.ne')
    rw [abs_sub_comm, abs_of_pos hpos] at hg
    exact_mod_cast (by nlinarith [hp_e.1, hp_e.2, hq_e.1, hq_e.2, hD'_delta, hg] :
      ((roundAnchorForm D' q).eval x : ℝ) < ((roundAnchorForm D' p).eval x : ℝ))

private def diffSepForm {n : ℕ} (A B : IntAffineForm n) : IntAffineForm n where
  weights := fun i => B.weights i - A.weights i
  const := B.const - A.const - 1

private lemma diffSepForm_eval {n : ℕ} (A B : IntAffineForm n) (x : Fin n → Bool) :
    0 ≤ (diffSepForm A B).eval x ↔ A.eval x < B.eval x := by
  have : (diffSepForm A B).eval x = B.eval x - A.eval x - 1 := by
    unfold diffSepForm IntAffineForm.eval; simp [sub_mul, Finset.sum_sub_distrib]; ring
  rw [this]; omega

/-- `Theorem 14` (Murphy '92 `NN ⊆ Depth-3 Threshold`): an `NNRep n` with `P, N` computes `f`
via `OrAndThrCircuit` (when `|P| ≤ |N|`) or `AndOrThrCircuit` (when `|N| < |P|`) with
`|P| * |N| + min |P| |N| + 1` total gates. -/
theorem thm14_murphy_nn_or_and_thr {n : ℕ} (r : NNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes f) :
    let gBound := r.pos.length * r.neg.length + min r.pos.length r.neg.length + 1
    (r.pos.length ≤ r.neg.length → ∃ C : OrAndThrCircuit n, C.totalGates = gBound ∧ C.eval = f) ∧
    (r.neg.length < r.pos.length → ∃ C : AndOrThrCircuit n, C.totalGates = gBound ∧ C.eval = f) := by
  intro gBound; obtain ⟨rf, hsep⟩ := round_pair_sep r
  constructor
  · intro hle
    let C : OrAndThrCircuit n := { clauses := r.pos.map fun p => r.neg.map fun q => diffSepForm (rf p) (rf q) }
    have hsum_len : (C.clauses.map List.length).sum = r.pos.length * r.neg.length := by
      dsimp [C]; rw [List.map_map]; exact list_sum_map_length_map _ _ _ fun _ _ => List.length_map _
    refine ⟨C, by rw [OrAndThrCircuit.totalGates, hsum_len]; simp [C, gBound, Nat.min_eq_left hle],
        funext fun x => ?_⟩
    have hx := hr x; cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
    · simp only [C, OrAndThrCircuit.eval, List.any_eq_false, List.mem_map, Bool.not_eq_true,
        List.all_eq_false, decide_eq_true_eq, forall_exists_index, and_imp]
      rintro cl p hp rfl; rcases hx with ⟨q, hq, hlt⟩
      exact ⟨diffSepForm (rf p) (rf q), List.mem_map_of_mem hq,
        by rw [diffSepForm_eval]; exact not_lt_of_gt ((hsep x p hp q hq).2 (hlt p hp))⟩
    · simp only [C, OrAndThrCircuit.eval, List.any_eq_true, List.mem_map, List.all_eq_true, decide_eq_true_eq]
      rcases hx with ⟨p, hp, hlt⟩; exact ⟨_, ⟨p, hp, rfl⟩, fun L hL => by
        rcases List.mem_map.mp hL with ⟨q, hq, rfl⟩
        rw [diffSepForm_eval]; exact (hsep x p hp q hq).1 (hlt q hq)⟩
  · intro hlt
    let C : AndOrThrCircuit n := { clauses := r.neg.map fun q => r.pos.map fun p => diffSepForm (rf p) (rf q) }
    have hsum_len : (C.clauses.map List.length).sum = r.neg.length * r.pos.length := by
      dsimp [C]; rw [List.map_map]; exact list_sum_map_length_map _ _ _ fun _ _ => List.length_map _
    refine ⟨C, by rw [AndOrThrCircuit.totalGates, hsum_len]; simp [C, gBound, Nat.min_eq_right hlt.le,
        Nat.mul_comm], funext fun x => ?_⟩
    have hx := hr x; cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
    · simp only [C, AndOrThrCircuit.eval, List.all_eq_false, List.mem_map,
        List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
      rcases hx with ⟨q, hq, hltq⟩; exact ⟨_, ⟨q, hq, rfl⟩, fun L hL => by
        rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
        rw [diffSepForm_eval]; exact not_lt_of_gt ((hsep x p hp q hq).2 (hltq p hp))⟩
    · simp only [C, AndOrThrCircuit.eval, List.all_eq_true, List.mem_map, List.any_eq_true, decide_eq_true_eq]
      rcases hx with ⟨p, hp, hltp⟩; rintro cl ⟨q, hq, rfl⟩
      exact ⟨diffSepForm (rf p) (rf q), List.mem_map_of_mem hp,
        by rw [diffSepForm_eval]; exact (hsep x p hp q hq).1 (hltp q hq)⟩

private lemma hnnSignedSum_eq_hammingDist {n : ℕ} (a x : Fin n → Bool) :
    (∑ i : Fin n, (if a i then (-1 : ℤ) else 1) * boolToInt (x i)) + (hammingWeight a : ℤ) =
      (hammingDist x a : ℤ) := by
  unfold hammingWeight hammingDist; push_cast; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> cases a i <;> simp [boolToInt, boolToNat]

private lemma hammingDist_le_dim {n : ℕ} (x a : Fin n → Bool) : hammingDist x a ≤ n := by
  unfold hammingDist
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    show (if (x i != a i) = true then (1 : ℕ) else 0) ≤ 1 by split_ifs <;> decide)

private def hnnPairMajForm {n : ℕ} (p q : Fin n → Bool) : IntAffineForm n where
  weights := fun i => if p i = q i then 0 else if p i then 1 else -1
  const := let b : ℤ := (hammingWeight q : ℤ) - (hammingWeight p : ℤ)
    if b % 2 = 0 then b / 2 - 1 else (b - 1) / 2

private lemma hnnPairMajForm_eval {n : ℕ} (p q x : Fin n → Bool) :
    (0 ≤ (hnnPairMajForm p q).eval x ↔ hammingDist x p < hammingDist x q) ∧
    (∀ i, |(hnnPairMajForm p q).weights i| ≤ 1) := by
  have hw : ∀ i, |(hnnPairMajForm p q).weights i| ≤ 1 := fun i => by
    dsimp [hnnPairMajForm]; split_ifs <;> norm_num
  have hdiff : 2 * (∑ i : Fin n, (hnnPairMajForm p q).weights i * boolToInt (x i)) +
      ((hammingWeight q : ℤ) - (hammingWeight p : ℤ)) =
      (hammingDist x q : ℤ) - (hammingDist x p : ℤ) := by
    have hp := hnnSignedSum_eq_hammingDist p x; have hq := hnnSignedSum_eq_hammingDist q x
    rw [← hp, ← hq]; unfold hnnPairMajForm; dsimp only
    have hsum : 2 * ∑ i : Fin n, (if p i = q i then (0 : ℤ) else if p i then 1 else -1) * boolToInt (x i) =
        ∑ i : Fin n, ((if q i then (-1 : ℤ) else 1) - (if p i then -1 else 1)) * boolToInt (x i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      cases p i <;> cases q i <;> cases x i <;> simp
    rw [hsum]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  refine ⟨?_, hw⟩
  let b : ℤ := (hammingWeight q : ℤ) - (hammingWeight p : ℤ)
  rw [show (hammingWeight q : ℤ) - (hammingWeight p : ℤ) = b from rfl] at hdiff
  dsimp only [hnnPairMajForm] at hdiff
  have hrem : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have heq : 0 ≤ (hnnPairMajForm p q).eval x ↔ 1 ≤ (hammingDist x q : ℤ) - (hammingDist x p : ℤ) := by
    unfold IntAffineForm.eval; dsimp only [hnnPairMajForm]
    change 0 ≤ (∑ i : Fin n, (if p i = q i then (0 : ℤ) else if p i then 1 else -1) * boolToInt (x i)) +
      (if b % 2 = 0 then b / 2 - 1 else (b - 1) / 2) ↔ _
    rcases hrem with hb0 | hb1
    · simp only [hb0, ↓reduceIte]; exact ⟨fun h => by omega, fun h => by omega⟩
    · simp only [hb1, one_ne_zero, ↓reduceIte]; exact ⟨fun h => by omega, fun h => by omega⟩
  rw [heq]; exact_mod_cast (by omega : 1 ≤ (hammingDist x q : ℤ) - (hammingDist x p : ℤ) ↔
    hammingDist x p < hammingDist x q)

/-- `Theorem 14` (`HNN ⊆ Depth-3 MAJ`): compiles `HNNRep n` to `OrAndThrCircuit n` with
`|P| * |N| + |P| + 1` total gates and weights strictly in `{-1, 0, 1}`. -/
theorem thm14_murphy_hnn_or_and_maj {n : ℕ} (r : HNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes f) :
    ∃ C : OrAndThrCircuit n,
      C.totalGates = r.pos.length * r.neg.length + r.pos.length + 1 ∧
      (∀ cl ∈ C.clauses, ∀ L ∈ cl, ∀ i, |L.weights i| ≤ 1) ∧ C.eval = f := by
  let C : OrAndThrCircuit n := { clauses := r.pos.map fun p => r.neg.map fun q => hnnPairMajForm p q }
  have hsum_len : (C.clauses.map List.length).sum = r.pos.length * r.neg.length := by
    dsimp [C]; rw [List.map_map]; exact list_sum_map_length_map _ _ _ fun _ _ => List.length_map _
  refine ⟨C, by rw [OrAndThrCircuit.totalGates, hsum_len]; simp [C], fun cl hcl L hL i => by
    simp only [C, List.mem_map] at hcl; rcases hcl with ⟨p, _, rfl⟩
    rcases List.mem_map.mp hL with ⟨q, _, rfl⟩; exact (hnnPairMajForm_eval p q (fun _ => false)).2 i,
    funext fun x => ?_⟩
  have hx := hr x; cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
  · simp only [C, OrAndThrCircuit.eval, List.any_eq_false, List.mem_map, Bool.not_eq_true,
      List.all_eq_false, decide_eq_true_eq, forall_exists_index, and_imp]
    rintro cl p hp rfl; rcases hx with ⟨q, hq, hlt⟩
    exact ⟨hnnPairMajForm p q, List.mem_map_of_mem hq,
      by rw [(hnnPairMajForm_eval p q x).1]; exact Nat.not_lt.mpr (hlt p hp).le⟩
  · simp only [C, OrAndThrCircuit.eval, List.any_eq_true, List.mem_map, List.all_eq_true, decide_eq_true_eq]
    rcases hx with ⟨p, hp, hlt⟩; exact ⟨_, ⟨p, hp, rfl⟩, fun L hL => by
      rcases List.mem_map.mp hL with ⟨q, hq, rfl⟩; rw [(hnnPairMajForm_eval p q x).1]; exact hlt q hq⟩

/-- Depth-3 `OR ◦ AND ◦ MAJ` circuit with shared bottom majority gates. -/
structure OrAndSharedMajCircuit (n : ℕ) where
  -- Shared bottom-layer majority gates (`0 ≤ L.eval x`).
  gates : List (IntAffineForm n)
  -- Middle `AND` clauses indexing into `gates`; outer list is ORed.
  clauses : List (List (Fin gates.length))

/-- Total gate count (`|gates| + |clauses| + 1`) of an `OrAndSharedMajCircuit`. -/
def OrAndSharedMajCircuit.totalGates {n : ℕ} (C : OrAndSharedMajCircuit n) : ℕ :=
  C.gates.length + C.clauses.length + 1

/-- Evaluates an `OrAndSharedMajCircuit` on `x : Fin n → Bool`. -/
def OrAndSharedMajCircuit.eval {n : ℕ} (C : OrAndSharedMajCircuit n) (x : Fin n → Bool) : Bool :=
  C.clauses.any (fun cl => cl.all (fun idx => decide (0 ≤ (C.gates[idx]).eval x)))

private def hnnLeMaj {n : ℕ} (a : Fin n → Bool) (i : ℤ) : IntAffineForm n where
  weights := fun k => if a k then 1 else -1
  const := i - (hammingWeight a : ℤ)

private def hnnGeMaj {n : ℕ} (a : Fin n → Bool) (i : ℤ) : IntAffineForm n where
  weights := fun k => if a k then -1 else 1
  const := (hammingWeight a : ℤ) - i

private lemma hnnLeGeMaj_eval {n : ℕ} (a x : Fin n → Bool) (i : ℤ) :
    (0 ≤ (hnnLeMaj a i).eval x ↔ (hammingDist x a : ℤ) ≤ i) ∧
    (0 ≤ (hnnGeMaj a i).eval x ↔ i ≤ (hammingDist x a : ℤ)) := by
  have hs := hnnSignedSum_eq_hammingDist a x
  have hneg : (∑ k : Fin n, (if a k then (1 : ℤ) else -1) * boolToInt (x k)) =
      -∑ k : Fin n, (if a k then (-1 : ℤ) else 1) * boolToInt (x k) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by cases a k <;> simp
  have h1 : (hnnLeMaj a i).eval x = i - (hammingDist x a : ℤ) := by
    unfold hnnLeMaj IntAffineForm.eval; dsimp only; linarith
  have h2 : (hnnGeMaj a i).eval x = (hammingDist x a : ℤ) - i := by
    unfold hnnGeMaj IntAffineForm.eval; dsimp only; linarith
  rw [h1, h2]; constructor <;> omega

private lemma flatMap_finRange_getElem {α : Type*} (A B : ℕ) (f : Fin A → Fin B → α)
    (i : Fin A) (j : Fin B) :
    ∀ (h : i.val * B + j.val < ((List.finRange A).flatMap (fun a => (List.finRange B).map (f a))).length),
      ((List.finRange A).flatMap (fun a => (List.finRange B).map (f a)))[i.val * B + j.val]'h = f i j := by
  induction A with
  | zero => exact Fin.elim0 i
  | succ A ih =>
    intro h
    have hflat : (List.finRange (A + 1)).flatMap (fun a => (List.finRange B).map (f a)) =
        (List.finRange B).map (f 0) ++
        (List.finRange A).flatMap (fun a => (List.finRange B).map (fun b => f a.succ b)) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [list_getElem_congr_coll hflat _ h (hflat ▸ h)]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem_append_left (by simp [j.isLt])]; simp
    | succ k =>
      have hge : B ≤ (k.val + 1) * B + j.val := by nlinarith [Nat.zero_le k.val]
      rw [List.getElem_append_right (by simp [hge])]
      have hsub : (k.val + 1) * B + j.val - ((List.finRange B).map (f 0)).length = k.val * B + j.val := by
        simp only [List.length_map, List.length_finRange]; rw [Nat.add_mul, Nat.one_mul]; omega
      simp only [hsub, Fin.val_succ]
      exact ih (fun a b => f a.succ b) k _

/-- `Lemma 8` (`HNN ⊆ OR ◦ AND ◦ MAJ`, repaired `i + 1 ≤ Δ(x, q)`): shares `(n + 1) * m` bottom
unit-weight `MAJ` gates across `(n + 1) * |P|` AND clauses (`(n + 1) * m + (n + 1) * |P| + 1` total). -/
theorem lemma8_hnn_or_and_maj {n : ℕ} (r : HNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes f) :
    let m := r.size
    ∃ C : OrAndSharedMajCircuit n,
      C.gates.length = (n + 1) * m ∧ C.clauses.length = (n + 1) * r.pos.length ∧
      C.totalGates = (n + 1) * m + (n + 1) * r.pos.length + 1 ∧
      (∀ g ∈ C.gates, ∀ k, g.weights k = -1 ∨ g.weights k = 1) ∧ C.eval = f := by
  intro m
  let posG := (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange r.pos.length).map fun p => hnnLeMaj r.pos[p] (i.val : ℤ)
  let negG := (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange r.neg.length).map fun q => hnnGeMaj r.neg[q] ((i.val : ℤ) + 1)
  let gates := posG ++ negG
  have hlenP : posG.length = (n + 1) * r.pos.length := by
    simp [posG, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlenN : negG.length = (n + 1) * r.neg.length := by
    simp [negG, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlenG : gates.length = (n + 1) * m := by
    simp [gates, hlenP, hlenN, m, HNNRep.size]; ring
  let pIdx : Fin (n + 1) → Fin r.pos.length → Fin gates.length := fun i p =>
    ⟨i.val * r.pos.length + p.val, by
      have hi1 : (i.val + 1) * r.pos.length ≤ (n + 1) * r.pos.length := Nat.mul_le_mul_right _ i.isLt
      have hm1 : r.pos.length ≤ m := by simp [m, HNNRep.size]
      have h1 : i.val * r.pos.length + p.val < (n + 1) * r.pos.length := by nlinarith [p.isLt, hi1]
      exact hlenG ▸ lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hm1)⟩
  let qIdx : Fin (n + 1) → Fin r.neg.length → Fin gates.length := fun i q =>
    ⟨posG.length + (i.val * r.neg.length + q.val), by
      have hi1 : (i.val + 1) * r.neg.length ≤ (n + 1) * r.neg.length := Nat.mul_le_mul_right _ i.isLt
      have h1 : i.val * r.neg.length + q.val < (n + 1) * r.neg.length := by nlinarith [q.isLt, hi1]
      rw [hlenP, hlenG]; have hm1 : r.pos.length + r.neg.length = m := rfl; nlinarith⟩
  have hpIdx_eq : ∀ i p, gates[pIdx i p] = hnnLeMaj r.pos[p] (i.val : ℤ) := fun i p => by
    change gates[(pIdx i p).val] = _
    have hltP : (pIdx i p).val < posG.length := by
      have hi1 : (i.val + 1) * r.pos.length ≤ (n + 1) * r.pos.length := Nat.mul_le_mul_right _ i.isLt
      rw [hlenP]; dsimp [pIdx]; nlinarith [p.isLt, hi1]
    rw [List.getElem_append_left hltP]
    exact flatMap_finRange_getElem (n + 1) r.pos.length (fun i p => hnnLeMaj r.pos[p] (i.val : ℤ)) i p _
  have hqIdx_eq : ∀ i q, gates[qIdx i q] = hnnGeMaj r.neg[q] ((i.val : ℤ) + 1) := fun i q => by
    change gates[(qIdx i q).val] = _
    have hge : posG.length ≤ (qIdx i q).val := by simp [qIdx]
    have hltN : i.val * r.neg.length + q.val < negG.length := by
      have hi1 : (i.val + 1) * r.neg.length ≤ (n + 1) * r.neg.length := Nat.mul_le_mul_right _ i.isLt
      rw [hlenN]; nlinarith [q.isLt, hi1]
    rw [List.getElem_append_right hge]
    simpa [qIdx, negG, Nat.add_sub_cancel_left] using
      flatMap_finRange_getElem (n + 1) r.neg.length (fun i q => hnnGeMaj r.neg[q] ((i.val : ℤ) + 1)) i q hltN
  let clauses : List (List (Fin gates.length)) := (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange r.pos.length).map fun p => pIdx i p :: (List.finRange r.neg.length).map fun q => qIdx i q
  let C : OrAndSharedMajCircuit n := { gates := gates, clauses := clauses }
  have hlenC : C.clauses.length = (n + 1) * r.pos.length := by
    simp [C, clauses, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hw : ∀ g ∈ C.gates, ∀ k, g.weights k = -1 ∨ g.weights k = 1 := by
    intro g hg k; simp only [C, gates, posG, negG, List.mem_append, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨i, _, p, _, rfl⟩ | ⟨i, _, q, _, rfl⟩ <;> dsimp [hnnLeMaj, hnnGeMaj] <;>
      split_ifs <;> simp
  refine ⟨C, hlenG, hlenC, by simp [OrAndSharedMajCircuit.totalGates, C, hlenG, hlenC], hw, funext fun x => ?_⟩
  have hx := hr x; cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
  · simp only [C, OrAndSharedMajCircuit.eval, clauses, List.any_eq_false, List.mem_flatMap,
      List.mem_map, List.mem_finRange, true_and, Bool.not_eq_true, List.all_eq_false, decide_eq_true_eq]
    rintro cl ⟨i, p, rfl⟩
    rcases hx with ⟨q₀, hq₀, hle⟩
    obtain ⟨qIdx0, hq0_lt, hq0_eq⟩ := List.mem_iff_getElem.mp hq₀
    let q : Fin r.neg.length := ⟨qIdx0, hq0_lt⟩
    have hq_dist : hammingDist x r.neg[q] ≤ hammingDist x r.pos[p] := by
      simpa [q, hq0_eq] using (hle _ (List.getElem_mem p.isLt)).le
    by_cases hpi : hammingDist x r.pos[p] ≤ i.val
    · refine ⟨qIdx i q, List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange q)), ?_⟩
      change ¬ 0 ≤ (gates[qIdx i q]).eval x
      rw [hqIdx_eq, (hnnLeGeMaj_eval r.neg[q] x ((i.val : ℤ) + 1)).2]; omega
    · refine ⟨pIdx i p, List.mem_cons_self, ?_⟩
      change ¬ 0 ≤ (gates[pIdx i p]).eval x
      rw [hpIdx_eq, (hnnLeGeMaj_eval r.pos[p] x (i.val : ℤ)).1]; omega
  · simp only [C, OrAndSharedMajCircuit.eval, clauses, List.any_eq_true, List.mem_flatMap,
      List.mem_map, List.mem_finRange, true_and, List.all_eq_true, decide_eq_true_eq]
    rcases hx with ⟨p₀, hp₀, hlt⟩
    obtain ⟨pIdx0, hp0_lt, hp0_eq⟩ := List.mem_iff_getElem.mp hp₀
    let p : Fin r.pos.length := ⟨pIdx0, hp0_lt⟩
    let i : Fin (n + 1) := ⟨hammingDist x r.pos[p], Nat.lt_succ_of_le (hammingDist_le_dim x r.pos[p])⟩
    refine ⟨_, ⟨i, p, rfl⟩, fun idx hidx => ?_⟩
    rcases List.mem_cons.mp hidx with rfl | hmem
    · change 0 ≤ (gates[pIdx i p]).eval x
      rw [hpIdx_eq, (hnnLeGeMaj_eval r.pos[p] x (i.val : ℤ)).1]
    · rcases List.mem_map.mp hmem with ⟨q, _, rfl⟩
      change 0 ≤ (gates[qIdx i q]).eval x
      rw [hqIdx_eq, (hnnLeGeMaj_eval r.neg[q] x ((i.val : ℤ) + 1)).2]
      have hq_gt : hammingDist x r.pos[p] < hammingDist x r.neg[q] := by
        simpa [p, hp0_eq] using hlt _ (List.getElem_mem q.isLt)
      change ((hammingDist x r.pos[p] : ℤ) + 1 ≤ (hammingDist x r.neg[q] : ℤ)); omega

/-- Majority gate with unit weights `w_i ∈ {-1, 1}` evaluating `decide (thresh ≤ ∑ w_i x_i)`. -/
structure MajGate (n : ℕ) where
  -- Unit weights strictly in `{-1, 1}`.
  weights : Fin n → ℤ
  -- Unit-weight certificate.
  weights_unit : ∀ i, weights i = -1 ∨ weights i = 1
  -- Threshold integer for `thresh ≤ ∑ weights i * boolToInt (x i)`.
  thresh : ℤ

/-- Evaluates a `MajGate` on `x : Fin n → Bool`. -/
def MajGate.eval {n : ℕ} (g : MajGate n) (x : Fin n → Bool) : Bool :=
  decide (g.thresh ≤ ∑ i : Fin n, g.weights i * boolToInt (x i))

/-- Depth-2 `THR ◦ MAJ` circuit: top integer threshold gate over unit-weight `MajGate`s. -/
structure ThrOfMajCircuit (n : ℕ) where
  -- Bottom-layer unit-weight `MAJ` gates.
  gates : List (MajGate n)
  -- Top-layer integer weights paired with `gates`.
  topWeights : List ℤ
  -- Top threshold integer.
  topThresh : ℤ
  -- Equal-length invariant for gate-weight pairing.
  len_eq : topWeights.length = gates.length

/-- Number of bottom `MAJ` gates in a `ThrOfMajCircuit`. -/
def ThrOfMajCircuit.size {n : ℕ} (C : ThrOfMajCircuit n) : ℕ := C.gates.length

/-- Evaluates a `ThrOfMajCircuit` on `x : Fin n → Bool`. -/
def ThrOfMajCircuit.eval {n : ℕ} (C : ThrOfMajCircuit n) (x : Fin n → Bool) : Bool :=
  decide (C.topThresh ≤ (List.zipWith (fun g w => if g.eval x then w else 0) C.gates C.topWeights).sum)

private def majLeGate {n : ℕ} (a : Fin n → Bool) (i : ℤ) : MajGate n where
  weights := fun k => if a k then 1 else -1
  weights_unit := fun k => by split_ifs <;> simp
  thresh := (hammingWeight a : ℤ) - i

private def majGeGate {n : ℕ} (a : Fin n → Bool) (i : ℤ) : MajGate n where
  weights := fun k => if a k then -1 else 1
  weights_unit := fun k => by split_ifs <;> simp
  thresh := i - (hammingWeight a : ℤ)

private lemma majLeGeGate_eval {n : ℕ} (a x : Fin n → Bool) (i : ℤ) :
    ((majLeGate a i).eval x = true ↔ hammingDist x a ≤ i) ∧
    ((majGeGate a i).eval x = true ↔ i ≤ hammingDist x a) := by
  have hs := hnnSignedSum_eq_hammingDist a x
  have hneg : (∑ k : Fin n, (if a k then (1 : ℤ) else -1) * boolToInt (x k)) =
      -∑ k : Fin n, (if a k then (-1 : ℤ) else 1) * boolToInt (x k) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by cases a k <;> simp
  unfold MajGate.eval majLeGate majGeGate; dsimp only
  simp only [decide_eq_true_eq]; constructor <;> omega

private lemma sum_zipWith_map_fst_snd {α : Type*} (f : α → ℤ → ℤ) (ps : List (α × ℤ)) :
    (List.zipWith f (ps.map Prod.fst) (ps.map Prod.snd)).sum = (ps.map fun p => f p.1 p.2).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]

private lemma list_map_sum_flatMap {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℤ) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with | nil => simp | cons a tl ih => simp [ih]

private lemma list_finRange_map_sum (m : ℕ) (g : Fin m → ℤ) :
    ((List.finRange m).map g).sum = ∑ j : Fin m, g j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]; simp [ih]

private lemma list_map_sum_sg_add {α : Type*} (ls : List α) (f : α → ℤ) (sg c : ℤ) :
    (ls.map fun a => sg * (f a + c)).sum = sg * (ls.map f).sum + sg * ((ls.length : ℤ) * c) := by
  induction ls with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_map_sum_le_mul {α : Type*} (ls : List α) (g : α → ℤ) (M : ℤ) (hle : ∀ a ∈ ls, g a ≤ M) :
    (ls.map g).sum ≤ (ls.length : ℤ) * M := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hle a (by simp)
    have h2 := ih fun b hb => hle b (List.mem_cons_of_mem a hb)
    linarith

private lemma list_single_le_map_sum {α : Type*} (ls : List α) (g : α → ℤ) (a₀ : α)
    (hmem : a₀ ∈ ls) (hnn : ∀ a ∈ ls, 0 ≤ g a) : g a₀ ≤ (ls.map g).sum := by
  induction ls with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have htl_nn : 0 ≤ (tl.map g).sum := List.sum_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩; exact hnn b (List.mem_cons_of_mem a₀ hb)
      linarith
    · linarith [hnn a (by simp), ih htl fun b hb => hnn b (List.mem_cons_of_mem a hb)]

/-- `Theorem 15` (`HNN ⊆ THR ◦ MAJ`): any `m`-anchor `HNNRep n` compiles to a `ThrOfMajCircuit n`
with `2 * n * m` unit-weight `MAJ` gates (including `n = 0` with `0` gates) via radix `B = m + 1`. -/
theorem thm15_hnn_to_thr_maj {n : ℕ} (r : HNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes f) :
    ∃ C : ThrOfMajCircuit n, C.size = 2 * n * r.size ∧ C.eval = f := by
  by_cases hn0 : n = 0
  · subst hn0
    let C : ThrOfMajCircuit 0 :=
      { gates := [], topWeights := [], topThresh := if f (fun i => Fin.elim0 i) then 0 else 1, len_eq := rfl }
    refine ⟨C, by simp [C, ThrOfMajCircuit.size], funext fun x => ?_⟩
    have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    rw [hx]; dsimp [C, ThrOfMajCircuit.eval]; cases f (fun i => Fin.elim0 i) <;> simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let B : ℤ := (r.size : ℤ) + 1
    let wP : ℕ → ℤ := fun i => B ^ (2 * (n - i))
    let wN : ℕ → ℤ := fun i => B ^ (2 * (n - i) + 1)
    let anchorPairs : (ℕ → ℤ) → ℤ → (Fin n → Bool) → List (MajGate n × ℤ) := fun w sg a =>
      [(majLeGate a 0, sg * w 0)] ++
      ((List.finRange (n - 1)).flatMap fun j =>
        [(majLeGate a ((j.val : ℤ) + 1), sg * w (j.val + 1)),
         (majGeGate a ((j.val : ℤ) + 1), sg * w (j.val + 1))]) ++
      [(majGeGate a (n : ℤ), sg * w n)]
    let pairs := r.pos.flatMap (anchorPairs wP 1) ++ r.neg.flatMap (anchorPairs wN (-1))
    let midBias : (ℕ → ℤ) → ℤ := fun w => ∑ j : Fin (n - 1), w (j.val + 1)
    let constBias : ℤ := (r.pos.length : ℤ) * midBias wP - (r.neg.length : ℤ) * midBias wN
    let C : ThrOfMajCircuit n :=
      { gates := pairs.map Prod.fst, topWeights := pairs.map Prod.snd
        topThresh := 1 + constBias, len_eq := by simp }
    have hanchor_len : ∀ w sg a, (anchorPairs w sg a).length = 2 * n := fun w sg a => by
      simp [anchorPairs, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]; omega
    have hsz : C.size = 2 * n * r.size := by
      dsimp [C, ThrOfMajCircuit.size, pairs]
      simp [List.length_flatMap, hanchor_len, HNNRep.size]; ring
    have hanchor_sum : ∀ w sg a x,
        ((anchorPairs w sg a).map fun p => if p.1.eval x then p.2 else 0).sum =
          sg * (w (hammingDist x a) + midBias w) := fun w sg a x => by
      let d := hammingDist x a
      have hd_le : d ≤ n := hammingDist_le_dim x a
      have h0 : (if (majLeGate a 0).eval x then sg * w 0 else 0) = if d = 0 then sg * w 0 else 0 := by
        cases h : (majLeGate a 0).eval x
        · have : ¬ d ≤ 0 := fun hd => by have := (majLeGeGate_eval a x 0).1.mpr (by omega); simp_all
          simp [show d ≠ 0 by omega]
        · have : (d : ℤ) ≤ 0 := (majLeGeGate_eval a x 0).1.mp h; simp [show d = 0 by omega]
      have hn : (if (majGeGate a (n : ℤ)).eval x then sg * w n else 0) = if d = n then sg * w n else 0 := by
        cases h : (majGeGate a (n : ℤ)).eval x
        · have : ¬ (n : ℤ) ≤ d := fun hd => by have := (majLeGeGate_eval a x (n : ℤ)).2.mpr hd; simp_all
          simp [show d ≠ n by omega]
        · have : (n : ℤ) ≤ d := (majLeGeGate_eval a x (n : ℤ)).2.mp h; simp [show d = n by omega]
      have hflat : (((List.finRange (n - 1)).flatMap fun j =>
          [(majLeGate a ((j.val : ℤ) + 1), sg * w (j.val + 1)),
           (majGeGate a ((j.val : ℤ) + 1), sg * w (j.val + 1))]).map
            fun p => if p.1.eval x then p.2 else 0).sum =
          (∑ j : Fin (n - 1), if d = j.val + 1 then sg * w (j.val + 1) else 0) + sg * midBias w := by
        rw [list_map_sum_flatMap, list_finRange_map_sum]; dsimp [midBias]
        have hterm : ∀ j : Fin (n - 1),
            (([(majLeGate a ((j.val : ℤ) + 1), sg * w (j.val + 1)),
               (majGeGate a ((j.val : ℤ) + 1), sg * w (j.val + 1))].map
                 fun p => if p.1.eval x then p.2 else 0).sum) =
            (if d = j.val + 1 then sg * w (j.val + 1) else 0) + sg * w (j.val + 1) := fun j => by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          by_cases h1 : (majLeGate a ((j.val : ℤ) + 1)).eval x = true <;>
            by_cases h2 : (majGeGate a ((j.val : ℤ) + 1)).eval x = true
          · have := (majLeGeGate_eval a x ((j.val : ℤ) + 1)).1.mp h1
            have := (majLeGeGate_eval a x ((j.val : ℤ) + 1)).2.mp h2
            simp [h1, h2, show d = j.val + 1 by omega]
          · have := (majLeGeGate_eval a x ((j.val : ℤ) + 1)).1.mp h1
            have : ¬ ((j.val : ℤ) + 1 ≤ d) := fun h => absurd ((majLeGeGate_eval a x _).2.mpr h) h2
            simp [h1, h2, show d ≠ j.val + 1 by omega]
          · have : ¬ ((d : ℤ) ≤ (j.val : ℤ) + 1) := fun h => absurd ((majLeGeGate_eval a x _).1.mpr h) h1
            have := (majLeGeGate_eval a x ((j.val : ℤ) + 1)).2.mp h2
            simp [h1, h2, show d ≠ j.val + 1 by omega]
          · exfalso
            have : ¬ ((d : ℤ) ≤ (j.val : ℤ) + 1) := fun h => absurd ((majLeGeGate_eval a x _).1.mpr h) h1
            have : ¬ ((j.val : ℤ) + 1 ≤ d) := fun h => absurd ((majLeGeGate_eval a x _).2.mpr h) h2
            omega
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have htot : ((anchorPairs w sg a).map fun p => if p.1.eval x then p.2 else 0).sum =
          (if d = 0 then sg * w 0 else 0) +
          (∑ j : Fin (n - 1), if d = j.val + 1 then sg * w (j.val + 1) else 0) +
          (if d = n then sg * w n else 0) + sg * midBias w := by
        dsimp [anchorPairs]; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]; rw [h0, hn, hflat]; ring
      rw [htot]
      have hcases : (if d = 0 then sg * w 0 else 0) +
          (∑ j : Fin (n - 1), if d = j.val + 1 then sg * w (j.val + 1) else 0) +
          (if d = n then sg * w n else 0) = sg * w d := by
        rcases eq_or_ne d 0 with hd0 | hd0
        · rw [hd0]
          have hs0 : (∑ j : Fin (n - 1), if (0 : ℕ) = j.val + 1 then sg * w (j.val + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp
          rw [hs0]; simp [show (0 : ℕ) ≠ n by omega]
        · rcases eq_or_ne d n with hdn | hdn
          · rw [hdn]
            have hsn : (∑ j : Fin (n - 1), if n = j.val + 1 then sg * w (j.val + 1) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by have := j.isLt; simp [show n ≠ j.val + 1 by omega]
            simp [hsn, show n ≠ 0 by omega]
          · have hdlt : 1 ≤ d ∧ d < n := ⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne hd_le hdn⟩
            let j₀ : Fin (n - 1) := ⟨d - 1, by omega⟩
            have hsj : (∑ j : Fin (n - 1), if d = j.val + 1 then sg * w (j.val + 1) else 0) = sg * w d := by
              rw [Finset.sum_eq_single j₀]
              · simp [j₀, show d - 1 + 1 = d by omega]
              · intro j _ hj; have hne : d ≠ j.val + 1 := fun h => hj (Fin.ext (by simp [j₀]; omega))
                simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
            simp [hd0, hdn, hsj]
      rw [hcases]; ring
    refine ⟨C, hsz, funext fun x => ?_⟩
    have hsum_split : (List.zipWith (fun g w => if g.eval x then w else 0) C.gates C.topWeights).sum =
        (r.pos.map fun p => wP (hammingDist x p)).sum -
          (r.neg.map fun q => wN (hammingDist x q)).sum + constBias := by
      dsimp [C]; rw [sum_zipWith_map_fst_snd]; dsimp [pairs]
      rw [List.map_append, List.sum_append, list_map_sum_flatMap, list_map_sum_flatMap]
      simp_rw [hanchor_sum, list_map_sum_sg_add]
      dsimp [constBias]; ring
    dsimp [ThrOfMajCircuit.eval]; rw [hsum_split]
    have hBge : 1 ≤ B := by dsimp [B]; omega
    have hBpos : 0 < B := by omega
    have hx := hr x; cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
    · rcases hx with ⟨q₀, hq₀, hle⟩
      let d₀ := hammingDist x q₀
      have hneg_lb : wN d₀ ≤ (r.neg.map fun q => wN (hammingDist x q)).sum :=
        list_single_le_map_sum r.neg (fun q => wN (hammingDist x q)) q₀ hq₀
          (fun _ _ => by dsimp [wN]; positivity)
      have hpos_ub : (r.pos.map fun p => wP (hammingDist x p)).sum ≤ (r.pos.length : ℤ) * wP d₀ :=
        list_map_sum_le_mul r.pos _ _ fun p hp => by
          have hp_le : d₀ ≤ hammingDist x p := (hle p hp).le
          have hp_dim : hammingDist x p ≤ n := hammingDist_le_dim x p
          exact pow_le_pow_right₀ hBge (by omega)
      have hpos_lt : (r.pos.length : ℤ) * wP d₀ < wN d₀ := by
        have hmP : (r.pos.length : ℤ) < B := by dsimp [B, HNNRep.size]; omega
        calc (r.pos.length : ℤ) * wP d₀ ≤ (B - 1) * B ^ (2 * (n - d₀)) := by
              exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
          _ < B * B ^ (2 * (n - d₀)) := by
              nlinarith [pow_pos hBpos (2 * (n - d₀))]
          _ = B ^ (2 * (n - d₀) + 1) := (pow_succ' B _).symm
      rw [decide_eq_false_iff_not]; dsimp [C]; linarith
    · rcases hx with ⟨p₀, hp₀, hlt⟩
      let d₀ := hammingDist x p₀
      have hpos_lb : wP d₀ ≤ (r.pos.map fun p => wP (hammingDist x p)).sum :=
        list_single_le_map_sum r.pos (fun p => wP (hammingDist x p)) p₀ hp₀
          (fun _ _ => by dsimp [wP]; positivity)
      have hneg_ub : (r.neg.map fun q => wN (hammingDist x q)).sum ≤ wP d₀ - 1 := by
        by_cases hneN : r.neg = []
        · rw [hneN]; simp [wP]; exact one_le_pow₀ hBge
        · obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil r.neg hneN
          have hd₀_lt : d₀ < n := lt_of_lt_of_le (hlt q₀ hq₀) (hammingDist_le_dim x q₀)
          have hsub := list_map_sum_le_mul r.neg (fun q => wN (hammingDist x q)) (B ^ (2 * (n - d₀) - 1))
            fun q hq => by
              have hq_ge : d₀ + 1 ≤ hammingDist x q := hlt q hq
              have hq_dim : hammingDist x q ≤ n := hammingDist_le_dim x q
              exact pow_le_pow_right₀ hBge (by omega)
          have hmul_le : (r.neg.length : ℤ) * B ^ (2 * (n - d₀) - 1) ≤ wP d₀ - B ^ (2 * (n - d₀) - 1) := by
            have hmN : (r.neg.length : ℤ) ≤ B - 1 := by dsimp [B, HNNRep.size]; omega
            calc (r.neg.length : ℤ) * B ^ (2 * (n - d₀) - 1)
                ≤ (B - 1) * B ^ (2 * (n - d₀) - 1) :=
                  mul_le_mul_of_nonneg_right hmN (by positivity)
              _ = B * B ^ (2 * (n - d₀) - 1) - B ^ (2 * (n - d₀) - 1) := by ring
              _ = B ^ (2 * (n - d₀) - 1 + 1) - B ^ (2 * (n - d₀) - 1) := by rw [pow_succ']
              _ = wP d₀ - B ^ (2 * (n - d₀) - 1) := by
                  congr 2; omega
          have h1le : 1 ≤ B ^ (2 * (n - d₀) - 1) := one_le_pow₀ hBge
          linarith
      rw [decide_eq_true_eq]; dsimp [C]; linarith

end PNP.DPR24KNNAndCircuitBridges
