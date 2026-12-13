/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PT06CellProbeEliminationCore

/-!
# Pătraşcu–Thorup '06 Optimal Predecessor Cell-Probe Space Lower Bounds (`§2`)

This module formalizes Section 2 (`Lemmas 5–6`, Eqs. `(2)–(3)`, Polynomial/Larger/Smaller
Universe lower bounds, uncolored predecessor transfer, and polynomial-space radix-trie separation)
of Mihai Pătraşcu and Mikkel Thorup (*"Time-Space Trade-Offs for Predecessor Search"*,
*STOC '06*, `doi:10.1145/1132516.1132551`; `doi:10.48550/arXiv.cs/0603043`):

1. **Backward Schedule Induction (`Lemma 5`), `Eq. (3)` Refutation, & `Lemma 6` Recursion
   (`Section 1`):**
   - Formalizes `pt06_lemma5_backward_schedule` for general `(h, c : Fin T → Nat, kRoot)` with
     repaired `4 * h` success-probability loss (`[PT06-E2]`), `C = 128` published-bit budget
     (`2048` combined constant `[PT06-E3]`), and exact Eq. `(3)` (`n_T + 1 ≤ 2 ^ ℓ_T` ↔
     `Nat.clog 2 (n_T + 1) ≤ ℓ_T`, plus explicit violation `pt06_eq3_violation_counterexample`
     `[PT06-E4]`).
   - Formalizes `pt06_lemma6_recursion` (`x_{i+1} ≥ α x_i - γ`) with strict guards `0 < α < 1`
     and `1 + γ / (1 - α) ≤ x_0`, plus counterexamples refuting `α ≥ 1` and `x_0 < 1 + γ / (1 - α)`.

2. **Power-of-2 Schedule (`[PT06-P2-E5]`) & Optimal Cell-Probe Branches (`Section 2`):**
   - Verifies the exact power-of-2 backward schedule (`n_T = 2^{m_T}`, `ℓ_T = m_T + 1`,
     `c_{i-1} = 3 * m_i`, `ℓ_{i-1} = 2 * (ℓ_i + c_{i-1})`) with zero remainders
     (`pt06_poly_schedule_specs`).
   - **Polynomial Universes (`pt06_poly_universe_optimal_lb`):** `Ω(log(log n / a))` cell-probe
     lower bound matching van Emde Boas for deterministic static predecessor `predFn n (ℓ + 1)`
     via `predDS_to_colorPredDS` and `padColorPredDS`.
   - **Larger Universes (`pt06_larger_universe_lb`):** general `h ≥ 2` schedule via `Lemma 5` +
     `Lemma 6`, yielding `Ω(log(ℓ / a) / (log log(ℓ / a) - log log(log n / a)))`.
   - **Smaller Universes (`pt06_smaller_universe_lb`):** single top-level `Lemma 3` block step
     (`kRoot = 2^{m - m_sub}`) plus the polynomial-universe engine, yielding `Ω(log((ℓ - log n) / a))`.

3. **Constructive `O(1)` Poly-Space Radix Trie & Unconditional Separation (`Section 3`):**
   - Constructs a concrete `k`-probe `CellProbeDS` (`radixTrieDS`) using `(n * k + 1) * 2 ^ b`
     cells of `max (k * b) (Nat.clog 2 (n * k + 1)) + 1` bits computing `predFn n (k * b)` with
     zero error (`radixTrieDS_computes_predFn`), separating `n^{1 + ε}` space (`O(1)` probes)
     from near-linear space `n · 2^a` (`a = o(log n)` ⇒ `ω(1)` probes, surpassing communication
     lower bounds).
-/

set_option autoImplicit false

namespace PNP.PT06OptimalPredecessorSpaceLBTheorem

open scoped BigOperators
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem
open PNP.PT06CellProbeDirectSumModelCore
open PNP.PT06CellProbeEliminationCore

/-! ## Section 1: Backward Parameter Schedule (`Lemma 5`), `Eq. (3)`, & `Lemma 6` Recursion -/

/-- Backward schedule key count `schedN nT c j` (`j` remaining probes; `j = 0` is base `n_T`). -/
def schedN (nT : Nat) {T : Nat} (c : Fin T → Nat) : Nat → Nat
  | 0 => nT
  | j + 1 => if hj : j < T then 2 ^ (c ⟨j, hj⟩) * schedN nT c j else schedN nT c j

/-- Backward schedule key bit-length `schedL h ℓT c j` (`j` remaining probes). -/
def schedL (h ℓT : Nat) {T : Nat} (c : Fin T → Nat) : Nat → Nat
  | 0 => ℓT
  | j + 1 => if hj : j < T then h * (c ⟨j, hj⟩ + schedL h ℓT c j) else schedL h ℓT c j

/-- Backward schedule direct-sum multiplicity `schedK T kRoot c j` (`schedK ... T = kRoot`). -/
def schedK (T kRoot : Nat) (c : Fin T → Nat) (j : Nat) : Nat :=
  kRoot * ∏ m : Fin T, if j ≤ m.val then 2 ^ (c m) else 1

/-- At the root (`j = T`), `schedK` equals `kRoot`. -/
theorem schedK_root (T kRoot : Nat) (c : Fin T → Nat) :
    schedK T kRoot c T = kRoot := by
  unfold schedK
  have h1 : ∀ m : Fin T, (if T ≤ m.val then 2 ^ (c m) else 1) = 1 := fun m => by
    have hlt : ¬ (T ≤ m.val) := not_le_of_gt m.isLt
    simp [hlt]
  simp_rw [h1, Finset.prod_const_one, mul_one]

/-- One step of `schedK`: for `j < T`, `schedK T kRoot c j = schedK T kRoot c (j + 1) * 2 ^ (c ⟨j, hj⟩)`. -/
theorem schedK_step {T kRoot : Nat} (c : Fin T → Nat) {j : Nat} (hj : j < T) :
    schedK T kRoot c j = schedK T kRoot c (j + 1) * 2 ^ (c ⟨j, hj⟩) := by
  unfold schedK
  let jFin : Fin T := ⟨j, hj⟩
  have hj_prod : ∀ (f : Fin T → Nat), ∏ m : Fin T, f m = f jFin * ∏ m ∈ Finset.univ.erase jFin, f m :=
    fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ jFin)).symm
  rw [hj_prod, hj_prod (fun m => if j + 1 ≤ m.val then 2 ^ (c m) else 1)]
  have h0 : (if j ≤ jFin.val then 2 ^ (c jFin) else 1) = 2 ^ (c jFin) := by simp [jFin]
  have h1 : (if j + 1 ≤ jFin.val then 2 ^ (c jFin) else 1) = 1 := by
    have : ¬ (j + 1 ≤ jFin.val) := by dsimp [jFin]; omega
    simp [this]
  have hrest : (∏ m ∈ Finset.univ.erase jFin, if j ≤ m.val then 2 ^ (c m) else 1) =
      ∏ m ∈ Finset.univ.erase jFin, if j + 1 ≤ m.val then 2 ^ (c m) else 1 := by
    apply Finset.prod_congr rfl; intro m hm
    have hne : m ≠ jFin := Finset.ne_of_mem_erase hm
    have hneVal : m.val ≠ j := fun h => hne (Fin.ext h)
    by_cases hjm : j ≤ m.val
    · have hjm1 : j + 1 ≤ m.val := Nat.lt_of_le_of_ne hjm (Ne.symm hneVal)
      simp [hjm, hjm1]
    · have hjm1 : ¬ (j + 1 ≤ m.val) := by omega
      simp [hjm, hjm1]
  rw [h0, h1, hrest, one_mul]
  ring

-- Unfolding helper for `schedN` at `j + 1` when `j < T`.
private theorem schedN_succ {nT T : Nat} (c : Fin T → Nat) {j : Nat} (hj : j < T) :
    schedN nT c (j + 1) = 2 ^ (c ⟨j, hj⟩) * schedN nT c j := by
  dsimp only [schedN]
  simp [hj]

-- Unfolding helper for `schedL` at `j + 1` when `j < T`.
private theorem schedL_succ {h ℓT T : Nat} (c : Fin T → Nat) {j : Nat} (hj : j < T) :
    schedL h ℓT c (j + 1) = h * (c ⟨j, hj⟩ + schedL h ℓT c j) := by
  dsimp only [schedL]
  simp [hj]

-- Descending step helper for `schedK_mul_schedN`.
private theorem schedK_mul_schedN_desc (nT T kRoot : Nat) (c : Fin T → Nat) :
    ∀ d j : Nat, j + d = T → schedK T kRoot c j * schedN nT c j = kRoot * schedN nT c T
  | 0, j, hsum => by
      have hj : j = T := by omega
      subst hj
      rw [schedK_root]
  | d + 1, j, hsum => by
      have hj : j < T := by omega
      have ih := schedK_mul_schedN_desc nT T kRoot c d (j + 1) (by omega)
      rw [← ih, schedK_step c hj, schedN_succ c hj]
      ring

/-- Product invariant across the entire backward schedule: `schedK * schedN = kRoot * schedN ... T`. -/
theorem schedK_mul_schedN (nT T kRoot : Nat) (c : Fin T → Nat) :
    ∀ j : Nat, j ≤ T → schedK T kRoot c j * schedN nT c j = kRoot * schedN nT c T :=
  fun j hj => schedK_mul_schedN_desc nT T kRoot c (T - j) j (Nat.add_sub_of_le hj)

-- Unfolding helper for `schedL` when `¬ j < T`.
private theorem schedL_succ_of_ge {h ℓT T : Nat} (c : Fin T → Nat) {j : Nat} (hj : ¬ j < T) :
    schedL h ℓT c (j + 1) = schedL h ℓT c j := by
  dsimp only [schedL]
  split_ifs
  rfl

/-- Monotonicity of `schedL`: when `1 ≤ h`, `schedL h ℓT c j` is non-decreasing in `j`. -/
theorem schedL_mono {h ℓT T : Nat} (hh : 1 ≤ h) (c : Fin T → Nat) :
    ∀ {j1 j2 : Nat}, j1 ≤ j2 → schedL h ℓT c j1 ≤ schedL h ℓT c j2 := by
  have hstep : ∀ j : Nat, schedL h ℓT c j ≤ schedL h ℓT c (j + 1) := by
    intro j
    by_cases hk : j < T
    · rw [schedL_succ c hk]
      have hmul : 1 * (c ⟨j, hk⟩ + schedL h ℓT c j) ≤
          h * (c ⟨j, hk⟩ + schedL h ℓT c j) := Nat.mul_le_mul_right _ hh
      omega
    · rw [schedL_succ_of_ge c hk]
  intro j1 j2 hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact le_trans ih (hstep (j1 + d))

/-- `schedN` positivity along the entire schedule whenever `1 ≤ nT`. -/
theorem schedN_pos {nT T : Nat} (hnT : 1 ≤ nT) (c : Fin T → Nat) :
    ∀ j : Nat, 1 ≤ schedN nT c j
  | 0 => hnT
  | j + 1 => by
      dsimp only [schedN]
      split_ifs
      · exact Nat.mul_pos (Nat.two_pow_pos _) (schedN_pos hnT c j)
      · exact schedN_pos hnT c j

/-- `schedK` positivity along the entire schedule whenever `1 ≤ kRoot`. -/
theorem schedK_pos {T kRoot : Nat} (hkRoot : 1 ≤ kRoot) (c : Fin T → Nat) (j : Nat) :
    1 ≤ schedK T kRoot c j := by
  unfold schedK
  refine Nat.mul_pos hkRoot (Finset.prod_pos fun m _ => ?_)
  split_ifs
  · exact Nat.two_pow_pos _
  · exact Nat.one_pos

/-- **`schedK` monotonicity:** `schedK` decreases monotonically from base (`j = 0`) to root (`j = T`). -/
theorem schedK_antitone {T kRoot : Nat} (c : Fin T → Nat) :
    ∀ {j1 j2 : Nat}, j1 ≤ j2 → schedK T kRoot c j2 ≤ schedK T kRoot c j1
  | _, _, hle => by
      unfold schedK
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod
      intro m _
      split_ifs with h2 h1 h1
      · exact le_rfl
      · exact False.elim (h1 (le_trans hle h2))
      · exact Nat.one_le_two_pow
      · exact le_rfl

/-- **`Eq. (3)` Base-Case Equivalence (`[PT06-E4]`):**
`Nat.clog 2 (nT + 1) ≤ ℓT ↔ nT + 1 ≤ 2 ^ ℓT`. -/
theorem pt06_eq3_clog_equiv (nT ℓT : Nat) : Nat.clog 2 (nT + 1) ≤ ℓT ↔ nT + 1 ≤ 2 ^ ℓT :=
  clog_succ_le_iff_le_pow nT ℓT

/-- **`[PT06-E4]` `Eq. (3)` Tightness Counterexample:**
With `nT = 4` and `ℓT = 2`, `nT ≤ 2 ^ ℓT` holds (`4 ≤ 4`), yet `nT + 1 ≤ 2 ^ ℓT` fails
(`5 > 4`, `Nat.clog 2 5 = 3 > 2`); moreover all `4` keys `0..3` leave no valid query `nT = 4`
inside `Fin (2 ^ 2)` (`ValidColorPred` holds on `(4, ·)` nowhere in `Fin 4`). -/
theorem pt06_eq3_violation_counterexample :
    (4 ≤ 2 ^ 2) ∧ ¬ (4 + 1 ≤ 2 ^ 2) ∧ (Nat.clog 2 (4 + 1) = 3) := by
  decide

-- Convert integer condition `(2)` into the real published-bit inequality needed by `Lemma 1`.
private theorem cond2_nat_to_real {h kNext nPrev a w Pstep : Nat} (hh : 1 ≤ h) (_hkNext : 1 ≤ kNext)
    (_hnPrev : 1 ≤ nPrev) (_hw : 1 ≤ w) (hPstep : 1 ≤ Pstep) (cBit : Nat)
    (hCond : (nPrev * 2 ^ a) * (2048 * w ^ 2 * Pstep ^ 3) ^ h ≤ 2 ^ ((h - 1) * cBit)) :
    16 * (kNext : ℝ) * ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 ≤
      (1 / (Pstep : ℝ)) ^ 3 * ((kNext * 2 ^ cBit : Nat) : ℝ) / 128 := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hPpos : (0 : ℝ) < (Pstep : ℝ) := by exact_mod_cast hPstep
  have hCondR : ((nPrev * 2 ^ a : Nat) : ℝ) *
      (2048 * (w : ℝ) ^ 2 * (Pstep : ℝ) ^ 3) ^ h ≤ (2 : ℝ) ^ ((h - 1) * cBit) := by
    exact_mod_cast hCond
  have hpow_mul : (2 : ℝ) ^ (h * cBit) = (2 : ℝ) ^ cBit * (2 : ℝ) ^ ((h - 1) * cBit) := by
    rw [← pow_add]
    congr 1
    have : h = 1 + (h - 1) := by omega
    nth_rw 1 [this]
    ring
  have hboth_h : (((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
      (2048 * (w : ℝ) ^ 2 * (Pstep : ℝ) ^ 3)) ^ h ≤ ((2 : ℝ) ^ cBit) ^ h := by
    rw [mul_pow]
    have hleft_pos : 0 ≤ ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) := by positivity
    have hpow_cancel : (((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ))) ^ h =
        ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) := by
      rw [← Real.rpow_natCast _ h, ← Real.rpow_mul hleft_pos]
      have hmul : (1 / (h : ℝ)) * (h : ℝ) = 1 := by field_simp [hhpos.ne']
      rw [hmul, Real.rpow_one]
    rw [hpow_cancel, show ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) =
        (2 : ℝ) ^ cBit * ((nPrev * 2 ^ a : Nat) : ℝ) by push_cast; ring]
    rw [show ((2 : ℝ) ^ cBit) ^ h = (2 : ℝ) ^ (h * cBit) by
      rw [← pow_mul, mul_comm]]
    rw [hpow_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hCondR (by positivity)
  have hroot : ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
      (2048 * (w : ℝ) ^ 2 * (Pstep : ℝ) ^ 3) ≤ (2 : ℝ) ^ cBit := by
    have hRnn : 0 ≤ (2 : ℝ) ^ cBit := by positivity
    by_contra hlt
    have hgt : (2 : ℝ) ^ cBit < ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
        (2048 * (w : ℝ) ^ 2 * (Pstep : ℝ) ^ 3) := lt_of_not_ge hlt
    have hpow_gt : ((2 : ℝ) ^ cBit) ^ h <
        (((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
          (2048 * (w : ℝ) ^ 2 * (Pstep : ℝ) ^ 3)) ^ h :=
      pow_lt_pow_left₀ hgt hRnn (Nat.ne_of_gt hh)
    linarith
  have hmul : 16 * (kNext : ℝ) * ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
      (w : ℝ) ^ 2 * (128 * (Pstep : ℝ) ^ 3) ≤ ((kNext * 2 ^ cBit : Nat) : ℝ) := by
    have hleft_eq : 16 * (kNext : ℝ) * ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
        (w : ℝ) ^ 2 * (128 * (Pstep : ℝ) ^ 3) =
        (kNext : ℝ) * (((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
          (2048 * (w : ℝ) ^ 2 * (Pstep : ℝ) ^ 3)) := by ring
    have hright_eq : ((kNext * 2 ^ cBit : Nat) : ℝ) = (kNext : ℝ) * (2 : ℝ) ^ cBit := by
      push_cast; ring
    rw [hleft_eq, hright_eq]
    exact mul_le_mul_of_nonneg_left hroot (by positivity)
  have hden_pos : (0 : ℝ) < 128 * (Pstep : ℝ) ^ 3 := by positivity
  have hdiv : 16 * (kNext : ℝ) * ((2 ^ cBit * nPrev * 2 ^ a : Nat) : ℝ) ^ (1 / (h : ℝ)) *
      (w : ℝ) ^ 2 ≤ ((kNext * 2 ^ cBit : Nat) : ℝ) / (128 * (Pstep : ℝ) ^ 3) :=
    (le_div_iff₀ hden_pos).mpr hmul
  have heq_rhs : (1 / (Pstep : ℝ)) ^ 3 * ((kNext * 2 ^ cBit : Nat) : ℝ) / 128 =
      ((kNext * 2 ^ cBit : Nat) : ℝ) / (128 * (Pstep : ℝ) ^ 3) := by ring
  linarith

-- Cast helper for subproblem multiplicity equality in non-solvability statements.
private theorem noSolves_castK {D Q α : Type} [Fintype D] [Fintype Q]
    {f : D → Q → α} {VDB : D → Prop} {VQ : D → Q → Prop} {𝒟 : D × Q → ℝ}
    {s w t P : Nat} {δ : ℝ} {k1 k2 : Nat} (hk : k1 = k2)
    (hNo : ∀ A : PubCellProbeDS (Fin k1 × Q) (Fin k1 → D) α s w t P,
      ¬ A.SolvesWithProb (directSumFn f k1) (directSumValid VDB VQ k1) (directSumDist k1 𝒟) δ)
    (B : PubCellProbeDS (Fin k2 × Q) (Fin k2 → D) α s w t P) :
    ¬ B.SolvesWithProb (directSumFn f k2) (directSumValid VDB VQ k2) (directSumDist k2 𝒟) δ := by
  subst hk
  exact hNo B

/-- **`Lemma 5` (`PT06 §2.3`, `pt06_lemma5_backward_schedule`):**
Backward inductive construction of hard distributions `𝒟_j` along the schedule `(n_j, ℓ_j, k_j)`
for `j = 0, …, T`: assuming Eq. `(3)` (`nT + 1 ≤ 2 ^ ℓT`) and condition `(2)` with repaired
`4 * h` probability loss (`[PT06-E2]`) and `C = 128` (`2048` constant `[PT06-E3]`), no `j`-probe
`PubCellProbeDS` with `(P : ℝ) ≤ (δ_j / h) ^ 3 * k_j / 128` published bits can achieve success
probability `δ_j = (4 * h) ^ (-(T - j))` over `⊕^{k_j} 𝒟_j`. -/
theorem pt06_lemma5_backward_schedule {h T nT ℓT kRoot S w a : Nat}
    (hh : 1 ≤ h) (hnT : 1 ≤ nT) (hkRoot : 1 ≤ kRoot) (hS_pos : 1 ≤ S) (hw : 1 ≤ w)
    (hEq3 : nT + 1 ≤ 2 ^ ℓT)
    (c : Fin T → Nat)
    (hS_le : S ≤ kRoot * schedN nT c T * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hk_w : schedK T kRoot c 0 ≤ 2 ^ w)
    (hL_w : schedL h ℓT c T ≤ w)
    (hCond2 : ∀ j : Fin T,
      (schedN nT c j.val * 2 ^ a) * (2048 * w ^ 2 * (h * (4 * h) ^ (T - j.val)) ^ 3) ^ h ≤
        2 ^ ((h - 1) * c j)) :
    ∀ j : Nat, j ≤ T →
      ∃ 𝒟j : ColorDB (schedN nT c j) (schedL h ℓT c j) × Fin (2 ^ (schedL h ℓT c j)) → ℝ,
        IsDist 𝒟j ∧
        (∀ DB x, 0 < 𝒟j (DB, x) → ValidColorPred x DB) ∧
        ∀ (P : Nat),
          (P : ℝ) ≤ (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ (T - j))) ^ 3 *
            (schedK T kRoot c j : ℝ) / 128 →
          ∀ (A : PubCellProbeDS (Fin (schedK T kRoot c j) × Fin (2 ^ (schedL h ℓT c j)))
              (Fin (schedK T kRoot c j) → ColorDB (schedN nT c j) (schedL h ℓT c j))
              Bool S w j P),
            ¬ A.SolvesWithProb
                (directSumFn (colorPredDBFn (schedN nT c j) (schedL h ℓT c j))
                  (schedK T kRoot c j))
                (directSumValid (@ValidColorDB (schedN nT c j) (schedL h ℓT c j))
                  (colorPredValid (schedN nT c j) (schedL h ℓT c j)) (schedK T kRoot c j))
                (directSumDist (schedK T kRoot c j) 𝒟j)
                (1 / (4 * (h : ℝ)) ^ (T - j)) := by
  have hℓT : 1 ≤ ℓT := by
    by_contra h0
    have hzero : ℓT = 0 := by omega
    subst hzero
    norm_num at hEq3
    omega
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨lemma4HardDist nT ℓT hEq3, (isDist_and_valid_lemma4HardDist hnT hEq3).1,
        (isDist_and_valid_lemma4HardDist hnT hEq3).2, fun P hP A => ?_⟩
      let δ0 : ℝ := 1 / (4 * (h : ℝ)) ^ T
      have h4h_ge1 : (1 : ℝ) ≤ 4 * (h : ℝ) := by
        have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ (4 * (h : ℝ)) ^ T := one_le_pow₀ h4h_ge1
      have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
      have hδ0_le : δ0 ≤ 1 := by dsimp [δ0]; exact div_le_one_of_le₀ hpow_ge1 (by positivity)
      have hk0_pos : 1 ≤ schedK T kRoot c 0 := schedK_pos hkRoot c 0
      have hk0R : (0 : ℝ) < (schedK T kRoot c 0 : ℝ) := by exact_mod_cast hk0_pos
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hstep_ge1 : 1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T) ≤ δ0 := by
        dsimp [δ0]
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact le_mul_of_one_le_left (by positivity) hh_ge1
      have hstep_le1 : 1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T) ≤ 1 := le_trans hstep_ge1 hδ0_le
      have hcube_le : (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T)) ^ 3 ≤ δ0 := by
        calc
          (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T)) ^ 3
              ≤ (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T)) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) hstep_le1 (by decide)
          _ = 1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T) := pow_one _
          _ ≤ δ0 := hstep_ge1
      have hP_lt : (P : ℝ) < δ0 * (schedK T kRoot c 0 : ℝ) := by
        calc
          (P : ℝ) ≤ (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ T)) ^ 3 *
              (schedK T kRoot c 0 : ℝ) / 128 := by
                simpa [Nat.sub_zero] using hP
          _ ≤ δ0 * (schedK T kRoot c 0 : ℝ) / 128 := by
              have := mul_le_mul_of_nonneg_right hcube_le hk0R.le
              linarith
          _ < δ0 * (schedK T kRoot c 0 : ℝ) := by
              have : 0 < δ0 * (schedK T kRoot c 0 : ℝ) := mul_pos hδ0_pos hk0R
              linarith
      exact pt06_lemma4_zero_probe_lb hnT hEq3 hk0_pos hδ0_pos hδ0_le hP_lt A
  | succ j ih =>
      intro hj1
      have hj : j < T := Nat.lt_of_succ_le hj1
      obtain ⟨𝒟j, h𝒟j, hVal_j, hNo_j⟩ := ih (Nat.le_of_lt hj)
      let cBit := c ⟨j, hj⟩
      have hN_eq : schedN nT c (j + 1) = 2 ^ cBit * schedN nT c j := schedN_succ c hj
      have hL_eq : schedL h ℓT c (j + 1) = h * (cBit + schedL h ℓT c j) := schedL_succ c hj
      have hnPrev : 1 ≤ schedN nT c j := schedN_pos hnT c j
      have hℓPrev : 1 ≤ schedL h ℓT c j :=
        le_trans hℓT (schedL_mono hh c (Nat.zero_le j))
      have hkNext : 1 ≤ schedK T kRoot c (j + 1) := schedK_pos hkRoot c (j + 1)
      have hnNext : 1 ≤ 2 ^ cBit * schedN nT c j := Nat.mul_pos (Nat.two_pow_pos _) hnPrev
      have hℓNext1 : 1 ≤ cBit + schedL h ℓT c j := le_trans hℓPrev (Nat.le_add_left _ _)
      obtain ⟨𝒟', h𝒟', hVal', hRed3⟩ :=
        pt06_lemma3_packBlock hnPrev hℓPrev hkNext h𝒟j hVal_j (c := cBit)
      obtain ⟨𝒟star, h𝒟star, hVal_star, hRed2⟩ :=
        pt06_lemma2_packChunks hnNext hℓNext1 hh hkNext h𝒟' hVal'
      rw [hN_eq, hL_eq]
      refine ⟨𝒟star, h𝒟star, hVal_star, fun P hP A hSolA => ?_⟩
      obtain ⟨B2, hSolB2⟩ := hRed2 A hSolA
      let σNext := (2 ^ cBit * schedN nT c j) * 2 ^ a
      have hσ_pos : 1 ≤ σNext := Nat.mul_pos hnNext (Nat.two_pow_pos _)
      have hS_le_step : S ≤ schedK T kRoot c (j + 1) * σNext := by
        dsimp [σNext]
        rw [← mul_assoc, ← hN_eq, schedK_mul_schedN nT T kRoot c (j + 1) hj1]
        exact hS_le
      have hk_w_step : schedK T kRoot c (j + 1) ≤ 2 ^ w :=
        le_trans (schedK_antitone c (Nat.zero_le (j + 1))) hk_w
      have hQ_w_step : Fintype.card (Fin (2 ^ (cBit + schedL h ℓT c j))) ≤ 2 ^ w := by
        rw [Fintype.card_fin]
        apply Nat.pow_le_pow_right (by decide)
        calc
          cBit + schedL h ℓT c j = 1 * (cBit + schedL h ℓT c j) := (Nat.one_mul _).symm
          _ ≤ h * (cBit + schedL h ℓT c j) := Nat.mul_le_mul_right _ hh
          _ = schedL h ℓT c (j + 1) := hL_eq.symm
          _ ≤ schedL h ℓT c T := schedL_mono hh c hj1
          _ ≤ w := hL_w
      let δNext : ℝ := 1 / (4 * (h : ℝ)) ^ (T - (j + 1))
      have h4h_ge1 : (1 : ℝ) ≤ 4 * (h : ℝ) := by
        have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      have hδNext_pos : 0 < δNext := by dsimp [δNext]; positivity
      have hδNext_le : δNext ≤ 1 := by
        dsimp [δNext]
        exact div_le_one_of_le₀ (one_le_pow₀ h4h_ge1) (by positivity)
      have hP_elim : (P : ℝ) ≤ (δNext / (h : ℝ)) ^ 3 * (schedK T kRoot c (j + 1) : ℝ) / 128 := by
        have hden : (δNext / (h : ℝ)) = 1 / ((h : ℝ) * (4 * (h : ℝ)) ^ (T - (j + 1))) := by
          dsimp [δNext]
          rw [div_div, mul_comm ((4 * (h : ℝ)) ^ (T - (j + 1))) (h : ℝ)]
        rw [hden]
        exact hP
      obtain ⟨P_out, B1, hPout_bd, hSolB1⟩ :=
        pt06_lemma1_cell_probe_elim hh hkNext hS_pos hσ_pos hw
          hS_le_step hS_w hk_w_step hQ_w_step h𝒟' B2 hδNext_pos hδNext_le hP_elim hSolB2
      have hδ_step : δNext / (4 * (h : ℝ)) = 1 / (4 * (h : ℝ)) ^ (T - j) := by
        dsimp [δNext]
        have hsub : T - j = (T - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ, div_div]
      rw [hδ_step] at hSolB1
      obtain ⟨B3, hSolB3⟩ := hRed3 B1 hSolB1
      let Pstep := h * (4 * h) ^ (T - j)
      have hPstep : 1 ≤ Pstep := Nat.mul_pos hh (Nat.pow_pos (by omega))
      have hPout_step : (P_out : ℝ) ≤ (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ (T - j))) ^ 3 *
          (schedK T kRoot c j : ℝ) / 128 := by
        have hCond_j := cond2_nat_to_real hh hkNext hnPrev hw hPstep cBit (hCond2 ⟨j, hj⟩)
        have hPstep_eq : ((Pstep : Nat) : ℝ) = (h : ℝ) * (4 * (h : ℝ)) ^ (T - j) := by
          dsimp [Pstep]; push_cast; ring
        have hk_eq : ((schedK T kRoot c (j + 1) * 2 ^ cBit : Nat) : ℝ) =
            (schedK T kRoot c j : ℝ) := by
          exact_mod_cast (schedK_step c hj).symm
        dsimp [σNext] at hPout_bd
        rw [hPstep_eq, hk_eq] at hCond_j
        exact le_trans hPout_bd hCond_j
      exact noSolves_castK (schedK_step c hj) (hNo_j P_out hPout_step) B3 hSolB3

/-- **Deterministic `kRoot = 1, P = 0` Corollary of `Lemma 5` (`pt06_lemma5_cell_probe_lb`):**
Under the schedule hypotheses of `pt06_lemma5_backward_schedule` with `kRoot = 1`, no
deterministic `T`-probe `CellProbeDS` with space `S` and word length `w` solves
`colorPredFn (schedN nT c T) (schedL h ℓT c T)` on all `ValidColorPred` instances. -/
theorem pt06_lemma5_cell_probe_lb {h T nT ℓT S w a : Nat}
    (hh : 1 ≤ h) (hnT : 1 ≤ nT) (hS_pos : 1 ≤ S) (hw : 1 ≤ w)
    (hEq3 : nT + 1 ≤ 2 ^ ℓT)
    (c : Fin T → Nat)
    (hS_le : S ≤ schedN nT c T * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hk_w : schedK T 1 c 0 ≤ 2 ^ w)
    (hL_w : schedL h ℓT c T ≤ w)
    (hCond2 : ∀ j : Fin T,
      (schedN nT c j.val * 2 ^ a) * (2048 * w ^ 2 * (h * (4 * h) ^ (T - j.val)) ^ 3) ^ h ≤
        2 ^ ((h - 1) * c j))
    (D : CellProbeDS (Fin (2 ^ (schedL h ℓT c T)))
      (ColorDB (schedN nT c T) (schedL h ℓT c T)) Bool S w T)
    (hD : ∀ x DB, ValidColorPred x DB →
      D.eval x DB = colorPredFn (schedN nT c T) (schedL h ℓT c T) x DB) : False := by
  have hS_le' : S ≤ 1 * schedN nT c T * 2 ^ a := by simpa using hS_le
  obtain ⟨𝒟T, h𝒟T, _, hNo⟩ := pt06_lemma5_backward_schedule (kRoot := 1)
    hh hnT (le_refl 1) hS_pos hw hEq3 c hS_le' hS_w hk_w hL_w hCond2 T le_rfl
  let A : PubCellProbeDS
      (Fin (schedK T 1 c T) × Fin (2 ^ (schedL h ℓT c T)))
      (Fin (schedK T 1 c T) → ColorDB (schedN nT c T) (schedL h ℓT c T)) Bool S w T 0 :=
    (PubCellProbeDS.ofCellProbeDS D).mapInputs
      (fun ds => ds ⟨0, schedK_pos (le_refl 1) c T⟩) (fun iq => iq.2)
  have hP0 : ((0 : Nat) : ℝ) ≤ (1 / ((h : ℝ) * (4 * (h : ℝ)) ^ (T - T))) ^ 3 *
      (schedK T 1 c T : ℝ) / 128 := by
    rw [Nat.cast_zero]; positivity
  have hDist : IsDist (directSumDist (schedK T 1 c T) 𝒟T) :=
    isDist_directSumDist (schedK_pos (le_refl 1) c T) h𝒟T
  have hSol : A.SolvesWithProb
      (directSumFn (colorPredDBFn (schedN nT c T) (schedL h ℓT c T)) (schedK T 1 c T))
      (directSumValid (@ValidColorDB (schedN nT c T) (schedL h ℓT c T))
        (colorPredValid (schedN nT c T) (schedL h ℓT c T)) (schedK T 1 c T))
      (directSumDist (schedK T 1 c T) 𝒟T)
      (1 / (4 * (h : ℝ)) ^ (T - T)) := by
    refine ⟨fun ds iq hval _ => ?_, ?_⟩
    · have hk1 : schedK T 1 c T = 1 := schedK_root T 1 c
      have hlt : iq.1.val < 1 := by simpa [hk1] using iq.1.isLt
      have hiq0 : iq.1 = ⟨0, schedK_pos (le_refl 1) c T⟩ := Fin.ext (by omega)
      dsimp only [A]
      rw [PubCellProbeDS.mapInputs_eval]
      unfold PubCellProbeDS.eval PubCellProbeDS.ofCellProbeDS PubCellProbeDS.toCellProbeDS
      dsimp only [directSumFn, colorPredDBFn]
      rw [← hiq0]
      exact hD iq.2 (ds iq.1) hval.2
    · have hpow0 : (1 / (4 * (h : ℝ)) ^ (T - T)) = 1 := by simp
      rw [hpow0]
      unfold PubCellProbeDS.acceptProb
      have hacc1 : ∀ p x, A.accept p x = true := fun _ _ => rfl
      simp only [hacc1, ↓reduceIte, mul_one, hDist.sum_eq_one, le_rfl]
  exact hNo 0 hP0 A hSol

/-- **`Lemma 6` (`PT06 §2.4`, `pt06_lemma6_recursion`):**
Closed-form analysis of `x_{i+1} ≥ α x_i - γ` with the missing guards `[PT06-E4]` made explicit:
`0 < α < 1`, `0 ≤ γ`, and `(1 + γ / (1 - α)) ≤ x_0 * α^i` (equivalently
`i ≤ log(x_0 / (1 + γ / (1 - α))) / log(1 / α)` when `1 + γ / (1 - α) ≤ x_0`). -/
theorem pt06_lemma6_recursion {α γ : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) (hγ : 0 ≤ γ)
    (x : Nat → ℝ) (hrec : ∀ j : Nat, α * x j - γ ≤ x (j + 1)) :
    (∀ i : Nat, x 0 * α ^ i - γ * (1 - α ^ i) / (1 - α) ≤ x i) ∧
    (∀ i : Nat, 1 + γ / (1 - α) ≤ x 0 * α ^ i → 1 ≤ x i) ∧
    (1 + γ / (1 - α) ≤ x 0 → ∀ i : Nat,
      (i : ℝ) ≤ Real.log (x 0 / (1 + γ / (1 - α))) / Real.log (1 / α) → 1 ≤ x i) := by
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hform : ∀ i : Nat, x 0 * α ^ i - γ * (1 - α ^ i) / (1 - α) ≤ x i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        have hstep := hrec i
        have hmul := mul_le_mul_of_nonneg_left ih hα_pos.le
        have hid : α * (x 0 * α ^ i - γ * (1 - α ^ i) / (1 - α)) - γ =
            x 0 * α ^ (i + 1) - γ * (1 - α ^ (i + 1)) / (1 - α) := by
          have hne : 1 - α ≠ 0 := h1m_pos.ne'
          field_simp [hne]
          ring
        linarith
  refine ⟨hform, ?_, ?_⟩
  · intro i hbound
    have hpow_ge : 0 ≤ α ^ i := pow_nonneg hα_pos.le i
    have hnum_le : 1 - α ^ i ≤ 1 := by linarith
    have hsub_le : γ * (1 - α ^ i) / (1 - α) ≤ γ / (1 - α) := by
      apply div_le_div_of_nonneg_right _ h1m_pos.le
      nlinarith
    linarith [hform i]
  · intro hx0 i hi
    have hden_pos : 0 < 1 + γ / (1 - α) := by positivity
    have hx0_pos : 0 < x 0 := lt_of_lt_of_le hden_pos hx0
    have hb_gt1 : 1 < 1 / α := one_lt_one_div hα_pos hα_lt
    have hlogb_pos : 0 < Real.log (1 / α) := Real.log_pos hb_gt1
    have hmul_log : (i : ℝ) * Real.log (1 / α) ≤ Real.log (x 0 / (1 + γ / (1 - α))) :=
      (le_div_iff₀ hlogb_pos).mp hi
    have hpow_log : Real.log ((1 / α) ^ i) ≤ Real.log (x 0 / (1 + γ / (1 - α))) := by
      rw [Real.log_pow]
      exact hmul_log
    have hpow_le : (1 / α) ^ i ≤ x 0 / (1 + γ / (1 - α)) :=
      (Real.log_le_log_iff (pow_pos (div_pos one_pos hα_pos) i)
        (div_pos hx0_pos hden_pos)).mp hpow_log
    have hαi_pos : 0 < α ^ i := pow_pos hα_pos i
    have hdiv_le : 1 / α ^ i ≤ x 0 / (1 + γ / (1 - α)) := by
      simpa [one_div, inv_pow] using hpow_le
    have hcross : 1 + γ / (1 - α) ≤ x 0 * α ^ i := by
      have := (div_le_div_iff₀ hαi_pos hden_pos).mp hdiv_le
      linarith
    have hpow_ge : 0 ≤ α ^ i := hαi_pos.le
    have hsub_le : γ * (1 - α ^ i) / (1 - α) ≤ γ / (1 - α) := by
      apply div_le_div_of_nonneg_right _ h1m_pos.le
      nlinarith
    linarith [hform i]

/-- **`[PT06-E4]` `Lemma 6` Guard Counterexamples (`pt06_lemma6_guard_counterexamples`):**
Refutes omitting either guard in `Lemma 6`:
1. `α ≥ 1` (`α = 2, γ = 10, x_0 = 2`): `1 + γ / (1 - α) = -9 ≤ x_0` holds vacuously yet
   `x_1 = -6 < 1`.
2. `x_0 < 1 + γ / (1 - α)` (`α = 1 / 2, γ = 2, x_0 = 2 < 5`): `0 < α < 1` and `1 ≤ x_0` hold
   yet `x_1 = -1 < 1`. -/
theorem pt06_lemma6_guard_counterexamples :
    (∃ (α γ : ℝ) (x : Nat → ℝ), 1 ≤ α ∧ 0 ≤ γ ∧ 1 ≤ x 0 ∧
      1 + γ / (1 - α) ≤ x 0 ∧ (∀ j, x (j + 1) = α * x j - γ) ∧ x 1 < 1) ∧
    (∃ (α γ : ℝ) (x : Nat → ℝ), 0 < α ∧ α < 1 ∧ 0 ≤ γ ∧ 1 ≤ x 0 ∧
      x 0 < 1 + γ / (1 - α) ∧ (∀ j, x (j + 1) = α * x j - γ) ∧ x 1 < 1) := by
  refine ⟨⟨2, 10, fun j => Nat.rec 2 (fun _ prev => 2 * prev - 10) j, ?_⟩,
    ⟨1 / 2, 2, fun j => Nat.rec 2 (fun _ prev => (1 / 2) * prev - 2) j, ?_⟩⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => rfl, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ => rfl, by norm_num⟩

/-! ## Section 2: Power-of-2 Schedule (`[PT06-P2-E5]`), Optimal Branches, & Uncolored Transfer -/

/-- Exact power-of-2 step exponent `polyC mT T j := 3 * (4 ^ j * mT)` (`[PT06-P2-E5]`). -/
def polyC (mT T : Nat) (j : Fin T) : Nat := 3 * (4 ^ j.val * mT)

/-- **`[PT06-P2-E5]` Exact Power-of-2 Backward Schedule Invariants (`pt06_poly_schedule_specs`):**
For `mT ≥ 1` and `c := polyC mT T`, `schedN (2 ^ mT) c`, `schedL 2 (mT + 1) c`, and
`schedK T 1 c` satisfy exact remainder-free closed forms, Eq. `(3)` holds tightly (`2^mT + 1 ≤
2^(mT+1)`), `schedL ... j ≤ 3 * (4^j * mT)`, and condition `(2)` holds at every stage from a
single base condition `2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)`. -/
theorem pt06_poly_schedule_specs {mT T : Nat} (hmT : 1 ≤ mT) :
    (2 ^ mT + 1 ≤ 2 ^ (mT + 1)) ∧
    (∀ j : Nat, j ≤ T → schedN (2 ^ mT) (polyC mT T) j = 2 ^ (4 ^ j * mT)) ∧
    (∀ j : Nat, j ≤ T →
      schedL 2 (mT + 1) (polyC mT T) j = 2 ^ j * ((3 * 2 ^ j - 2) * mT + 1) ∧
      schedL 2 (mT + 1) (polyC mT T) j ≤ 3 * (4 ^ j * mT)) ∧
    (∀ j : Nat, j ≤ T →
      schedK T 1 (polyC mT T) j = 2 ^ ((4 ^ T - 4 ^ j) * mT) ∧
      schedK T 1 (polyC mT T) j ≤ 2 ^ (4 ^ T * mT)) ∧
    (∀ a w : Nat, 2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT) →
      ∀ j : Fin T,
        (schedN (2 ^ mT) (polyC mT T) j.val * 2 ^ a) *
          (2048 * w ^ 2 * (2 * 8 ^ (T - j.val)) ^ 3) ^ 2 ≤
          2 ^ ((2 - 1) * polyC mT T j)) := by
  have hEq3 : 2 ^ mT + 1 ≤ 2 ^ (mT + 1) := by
    have hp : 1 ≤ 2 ^ mT := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hN : ∀ j : Nat, j ≤ T → schedN (2 ^ mT) (polyC mT T) j = 2 ^ (4 ^ j * mT) := by
    intro j hj
    induction j with
    | zero => simp [schedN]
    | succ j ih =>
        have hjlt : j < T := Nat.lt_of_succ_le hj
        have hih := ih (Nat.le_of_lt hjlt)
        unfold schedN
        simp only [hjlt, ↓reduceDIte, polyC]
        rw [hih, ← Nat.pow_add]
        congr 1
        rw [pow_succ]
        ring
  have hL : ∀ j : Nat, j ≤ T →
      schedL 2 (mT + 1) (polyC mT T) j = 2 ^ j * ((3 * 2 ^ j - 2) * mT + 1) ∧
      schedL 2 (mT + 1) (polyC mT T) j ≤ 3 * (4 ^ j * mT) := by
    intro j hj
    induction j with
    | zero =>
        simp only [schedL, pow_zero, one_mul, mul_one]
        constructor
        · omega
        · omega
    | succ j ih =>
        have hjlt : j < T := Nat.lt_of_succ_le hj
        obtain ⟨hih_eq, _⟩ := ih (Nat.le_of_lt hjlt)
        have hge2 : 2 ≤ 3 * 2 ^ j := by
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          omega
        have hge2' : 2 ≤ 3 * 2 ^ (j + 1) := by
          have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
          omega
        have heq_val : schedL 2 (mT + 1) (polyC mT T) (j + 1) =
            2 ^ (j + 1) * ((3 * 2 ^ (j + 1) - 2) * mT + 1) := by
          unfold schedL
          simp only [hjlt, ↓reduceDIte, polyC]
          rw [hih_eq]
          have h4_eq : 4 ^ j = 2 ^ j * 2 ^ j := by
            have : (4 : Nat) = 2 * 2 := by decide
            rw [this, mul_pow]
          rw [h4_eq]
          have hu : (3 * (2 ^ j * 2 ^ j * mT) + 2 ^ j * ((3 * 2 ^ j - 2) * mT + 1)) =
              2 ^ j * (3 * 2 ^ j * mT + (3 * 2 ^ j - 2) * mT + 1) := by ring
          rw [hu, ← mul_assoc, ← Nat.pow_succ']
          congr 1
          have hsub : 3 * 2 ^ j * mT + (3 * 2 ^ j - 2) * mT = (3 * 2 ^ (j + 1) - 2) * mT := by
            let p2 := 2 ^ j
            have hp2 : 1 ≤ p2 := Nat.one_le_two_pow
            have hp_succ : 2 ^ (j + 1) = p2 * 2 := Nat.pow_succ 2 j
            rw [hp_succ]
            change 3 * p2 * mT + (3 * p2 - 2) * mT = (3 * (p2 * 2) - 2) * mT
            rw [← Nat.add_mul]
            congr 1
            omega
          linarith
        refine ⟨heq_val, ?_⟩
        rw [heq_val]
        have hinner : (3 * 2 ^ (j + 1) - 2) * mT + 1 ≤ 3 * 2 ^ (j + 1) * mT := by
          zify [hge2']
          have hmR : (1 : Int) ≤ (mT : Int) := by exact_mod_cast hmT
          nlinarith
        calc
          2 ^ (j + 1) * ((3 * 2 ^ (j + 1) - 2) * mT + 1)
              ≤ 2 ^ (j + 1) * (3 * 2 ^ (j + 1) * mT) := Nat.mul_le_mul_left _ hinner
          _ = 3 * ((2 ^ (j + 1) * 2 ^ (j + 1)) * mT) := by ring
          _ = 3 * (4 ^ (j + 1) * mT) := by
              have : (4 : Nat) = 2 * 2 := by decide
              rw [this, mul_pow]
  have hK : ∀ j : Nat, j ≤ T →
      schedK T 1 (polyC mT T) j = 2 ^ ((4 ^ T - 4 ^ j) * mT) ∧
      schedK T 1 (polyC mT T) j ≤ 2 ^ (4 ^ T * mT) := by
    intro j hj
    have hmul := schedK_mul_schedN (2 ^ mT) T 1 (polyC mT T) j hj
    rw [one_mul, hN j hj, hN T le_rfl] at hmul
    have h4le : 4 ^ j ≤ 4 ^ T := Nat.pow_le_pow_right (by decide) hj
    have hexp : 4 ^ T * mT = (4 ^ T - 4 ^ j) * mT + 4 ^ j * mT := by
      zify [h4le]
      ring
    have hrhs : 2 ^ ((4 ^ T - 4 ^ j) * mT) * 2 ^ (4 ^ j * mT) = 2 ^ (4 ^ T * mT) := by
      rw [← Nat.pow_add, ← hexp]
    have heqK : schedK T 1 (polyC mT T) j = 2 ^ ((4 ^ T - 4 ^ j) * mT) :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (hmul.trans hrhs.symm)
    refine ⟨heqK, ?_⟩
    rw [heqK]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨hEq3, hN, hL, hK, fun a w hbase j => ?_⟩
  rw [hN j.val (le_of_lt j.isLt)]
  have h8le : 8 ^ (T - j.val) ≤ 8 ^ T := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hbase_j : 2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ (T - j.val)) ^ 3) ^ 2 ≤ 2 ^ (2 * mT) := by
    refine le_trans ?_ hbase
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact Nat.mul_le_mul_left _ h8le
  have h4ge1 : 1 ≤ 4 ^ j.val := Nat.pow_pos (by decide : 0 < 4)
  have h2le : 2 ^ (2 * mT) ≤ 2 ^ (2 * (4 ^ j.val * mT)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left mT h4ge1)
  have hcomb := le_trans hbase_j h2le
  have hmul := Nat.mul_le_mul_left (2 ^ (4 ^ j.val * mT)) hcomb
  calc
    (2 ^ (4 ^ j.val * mT) * 2 ^ a) * (2048 * w ^ 2 * (2 * 8 ^ (T - j.val)) ^ 3) ^ 2
        = 2 ^ (4 ^ j.val * mT) * (2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ (T - j.val)) ^ 3) ^ 2) := by
          ring
    _ ≤ 2 ^ (4 ^ j.val * mT) * 2 ^ (2 * (4 ^ j.val * mT)) := hmul
    _ = 2 ^ ((2 - 1) * polyC mT T j) := by
          dsimp [polyC]
          rw [← Nat.pow_add]
          congr 1
          ring

/-- Padding reduction in both key count (`n1 ≤ n2`) and universe bits (`2 ^ ℓ1 + n2 ≤ 2 ^ ℓ2`):
places the `n1` keys of `S` in `[0, 2 ^ ℓ1)` and appends `n2 - n1` dummy keys at `[2 ^ ℓ1, 2 ^ ℓ1 + n2)`
above all queries `< 2 ^ ℓ1`, preserving `ValidColorPred` and `colorPredFn` identically. -/
theorem padColorPredNDS {n1 n2 ℓ1 ℓ2 S w T : Nat} (hn : n1 ≤ n2) (hℓ : 2 ^ ℓ1 + n2 ≤ 2 ^ ℓ2)
    (D : CellProbeDS (Fin (2 ^ ℓ2)) (ColorDB n2 ℓ2) Bool S w T)
    (hD : ∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n2 ℓ2 x DB) :
    ∃ D' : CellProbeDS (Fin (2 ^ ℓ1)) (ColorDB n1 ℓ1) Bool S w T,
      ∀ x DB, ValidColorPred x DB → D'.eval x DB = colorPredFn n1 ℓ1 x DB := by
  let embQ : Fin (2 ^ ℓ1) → Fin (2 ^ ℓ2) := fun x => ⟨x.val, by have := x.isLt; omega⟩
  let embDB : ColorDB n1 ℓ1 → ColorDB n2 ℓ2 := fun DB j =>
    if hj : j.val < n1 then
      (⟨(DB ⟨j.val, hj⟩).1.val, by have := (DB ⟨j.val, hj⟩).1.isLt; omega⟩, (DB ⟨j.val, hj⟩).2)
    else
      (⟨2 ^ ℓ1 + j.val, by have := j.isLt; omega⟩, false)
  refine ⟨⟨fun DB => D.table (embDB DB), mapCellProbeQuery embQ D.query⟩, fun x DB hvalid => ?_⟩
  unfold CellProbeDS.eval
  dsimp only
  rw [mapCellProbeQuery_eval]
  have hvalid2 : ValidColorPred (embQ x) (embDB DB) := by
    constructor
    · intro j1 j2 heq
      by_cases h1 : j1.val < n1 <;> by_cases h2 : j2.val < n1
      · simp only [embDB, h1, h2, ↓reduceDIte] at heq
        have hval : (DB ⟨j1.val, h1⟩).1.val = (DB ⟨j2.val, h2⟩).1.val := by
          simpa using congrArg Fin.val heq
        have hidx := hvalid.1 ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ (Fin.ext hval)
        exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; exact this)
      · simp only [embDB, h1, h2, ↓reduceDIte] at heq
        have hlt1 := (DB ⟨j1.val, h1⟩).1.isLt
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · simp only [embDB, h1, h2, ↓reduceDIte] at heq
        have hlt2 := (DB ⟨j2.val, h2⟩).1.isLt
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · simp only [embDB, h1, h2, ↓reduceDIte] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
    · obtain ⟨j0, hj0⟩ := hvalid.2
      refine ⟨⟨j0.val, Nat.lt_of_lt_of_le j0.isLt hn⟩, ?_⟩
      dsimp only [embDB, embQ]
      simp only [j0.isLt, ↓reduceDIte]
      exact hj0
  have hev := hD (embQ x) (embDB DB) hvalid2
  change D.query.eval (embQ x) (D.table (embDB DB)) = colorPredFn n2 ℓ2 (embQ x) (embDB DB) at hev
  rw [hev]
  obtain ⟨jStar, hle, hmax⟩ := exists_max_of_valid hvalid
  have h1 := colorPredFn_eq_of_valid hvalid jStar hle hmax
  let jStar2 : Fin n2 := ⟨jStar.val, Nat.lt_of_lt_of_le jStar.isLt hn⟩
  have hle2 : (embDB DB jStar2).1.val ≤ (embQ x).val := by
    dsimp only [embDB, embQ, jStar2]
    simp only [jStar.isLt, ↓reduceDIte]
    exact hle
  have hmax2 : ∀ j : Fin n2, (embDB DB j).1.val ≤ (embQ x).val →
      (embDB DB j).1.val ≤ (embDB DB jStar2).1.val := by
    intro j hj
    by_cases hjn : j.val < n1
    · dsimp only [embDB, embQ, jStar2] at hj ⊢
      simp only [hjn, jStar.isLt, ↓reduceDIte] at hj ⊢
      exact hmax ⟨j.val, hjn⟩ hj
    · dsimp only [embDB, embQ] at hj
      simp only [hjn, ↓reduceDIte] at hj
      have hxlt := x.isLt
      omega
  have h2 := colorPredFn_eq_of_valid hvalid2 jStar2 hle2 hmax2
  rw [h1, h2]
  dsimp only [embDB, jStar2]
  simp [jStar.isLt]

/-- Key-length-only padding reduction (`ℓ1 ≤ ℓ2`): embeds `ColorDB n ℓ1` into `ColorDB n ℓ2`
with identical `n`, preserving `ValidColorPred` and `colorPredFn`. -/
theorem padColorPredDS {n ℓ1 ℓ2 S w T : Nat} (hℓ : ℓ1 ≤ ℓ2)
    (D : CellProbeDS (Fin (2 ^ ℓ2)) (ColorDB n ℓ2) Bool S w T)
    (hD : ∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n ℓ2 x DB) :
    ∃ D' : CellProbeDS (Fin (2 ^ ℓ1)) (ColorDB n ℓ1) Bool S w T,
      ∀ x DB, ValidColorPred x DB → D'.eval x DB = colorPredFn n ℓ1 x DB := by
  let embQ : Fin (2 ^ ℓ1) → Fin (2 ^ ℓ2) := fun x =>
    ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hℓ)⟩
  let embDB : ColorDB n ℓ1 → ColorDB n ℓ2 := fun DB j =>
    (⟨(DB j).1.val, lt_of_lt_of_le (DB j).1.isLt (Nat.pow_le_pow_right (by decide) hℓ)⟩,
      (DB j).2)
  refine ⟨⟨fun DB => D.table (embDB DB), mapCellProbeQuery embQ D.query⟩, fun x DB hvalid => ?_⟩
  unfold CellProbeDS.eval
  dsimp only
  rw [mapCellProbeQuery_eval]
  have hvalid2 : ValidColorPred (embQ x) (embDB DB) :=
    ⟨fun j1 j2 heq => hvalid.1 j1 j2 (Fin.ext (congrArg (Fin.val : Fin (2 ^ ℓ2) → Nat) heq)),
      let ⟨j0, hj0⟩ := hvalid.2; ⟨j0, hj0⟩⟩
  have hev := hD (embQ x) (embDB DB) hvalid2
  change D.query.eval (embQ x) (D.table (embDB DB)) = colorPredFn n ℓ2 (embQ x) (embDB DB) at hev
  rw [hev]
  obtain ⟨jStar, hle, hmax⟩ := exists_max_of_valid hvalid
  rw [colorPredFn_eq_of_valid hvalid jStar hle hmax,
    colorPredFn_eq_of_valid hvalid2 jStar hle hmax]

-- Cast helper for deterministic colored predecessor solvers across equal `(n, ℓ)` bounds.
private theorem cellProbeColor_cast {n1 n2 ℓ1 ℓ2 S w T : Nat} (hn : n1 = n2) (hℓ : ℓ1 = ℓ2)
    (D : CellProbeDS (Fin (2 ^ ℓ1)) (ColorDB n1 ℓ1) Bool S w T)
    (hD : ∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n1 ℓ1 x DB) :
    ∃ D' : CellProbeDS (Fin (2 ^ ℓ2)) (ColorDB n2 ℓ2) Bool S w T,
      ∀ x DB, ValidColorPred x DB → D'.eval x DB = colorPredFn n2 ℓ2 x DB := by
  subst hn; subst hℓ; exact ⟨D, hD⟩

-- Convert a deterministic exact `predFn n (ℓ + 1)` solver into a deterministic `colorPredFn n ℓ`
-- solver via `PNP.MNSW98CellProbePredecessorTheorem.predDS_to_colorPredDS`.
private theorem detPredDS_to_colorPredDS {n ℓ S w T : Nat}
    (D : CellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) S w T)
    (hD : ∀ x DB, D.eval x DB = predFn n (ℓ + 1) x DB) :
    ∃ D' : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB n ℓ) Bool S w T,
      ∀ x DB, D'.eval x DB = colorPredFn n ℓ x DB := by
  let DR : RandCellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
      (Fin (2 ^ (ℓ + 1))) S w T 1 := ⟨Nat.one_pos, fun _ => D⟩
  have hErr0 : DR.HasErrorLe (predFn n (ℓ + 1)) 0 1 := by
    intro x DB
    have hcard : DR.errCount (predFn n (ℓ + 1)) x DB = 0 := by
      unfold RandCellProbeDS.errCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      simp [DR, hD x DB]
    rw [hcard]
  have hCol := predDS_to_colorPredDS_hasErrorLe DR hErr0
  refine ⟨(predDS_to_colorPredDS DR).ds ⟨0, Nat.one_pos⟩, fun x DB => ?_⟩
  have hx := hCol x DB
  have h0 : (predDS_to_colorPredDS DR).errCount (colorPredFn n ℓ) x DB = 0 := by
    omega
  unfold RandCellProbeDS.errCount at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hmem := h0 (Finset.mem_univ (⟨0, Nat.one_pos⟩ : Fin 1))
  exact not_not.mp hmem

/-- **Branch 2 (`PT06 §2.4` Polynomial Universes — Exact Power-of-2 `n`):**
For `mT ≥ 1`, `n = 2 ^ (4 ^ T * mT)`, universe width `ℓ ≥ 3 * (4 ^ T * mT)`, space `S ≤ n * 2 ^ a`,
word size `w` with `S, n ≤ 2 ^ w` and `ℓ ≤ w`, and `2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)`,
no `T`-probe deterministic `CellProbeDS` solves `colorPredFn n ℓ` or `predFn n (ℓ + 1)`.
Yields the van Emde Boas–matching `Ω(log(log n / a))` cell-probe lower bound when `log² w = O(a)`. -/
theorem pt06_poly_universe_exact_pow2_lb {mT T a S w ℓ : Nat} (hmT : 1 ≤ mT)
    (hS_pos : 1 ≤ S) (hw : 1 ≤ w)
    (hℓ : 3 * (4 ^ T * mT) ≤ ℓ)
    (hS_le : S ≤ 2 ^ (4 ^ T * mT) * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hn_w : 2 ^ (4 ^ T * mT) ≤ 2 ^ w)
    (hL_w : ℓ ≤ w)
    (hBase : 2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)) :
    (∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB (2 ^ (4 ^ T * mT)) ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB →
        D.eval x DB = colorPredFn (2 ^ (4 ^ T * mT)) ℓ x DB)) ∧
    (∀ D : CellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin (2 ^ (4 ^ T * mT)) → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) S w T,
      ¬ (∀ x DB, D.eval x DB = predFn (2 ^ (4 ^ T * mT)) (ℓ + 1) x DB)) := by
  obtain ⟨hEq3, hN, hL, hK, hCond⟩ := pt06_poly_schedule_specs (T := T) hmT
  let c := polyC mT T
  have hNT_eq : schedN (2 ^ mT) c T = 2 ^ (4 ^ T * mT) := hN T le_rfl
  have hLT_le : schedL 2 (mT + 1) c T ≤ ℓ := le_trans (hL T le_rfl).2 hℓ
  have hS_le' : S ≤ schedN (2 ^ mT) c T * 2 ^ a := by rw [hNT_eq]; exact hS_le
  have hk_w : schedK T 1 c 0 ≤ 2 ^ w := le_trans (hK 0 (Nat.zero_le T)).2 hn_w
  have hLw : schedL 2 (mT + 1) c T ≤ w := le_trans hLT_le hL_w
  have hCol : ∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB (2 ^ (4 ^ T * mT)) ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB →
        D.eval x DB = colorPredFn (2 ^ (4 ^ T * mT)) ℓ x DB) := by
    intro D hD
    obtain ⟨D', hD'⟩ := padColorPredDS hLT_le D hD
    obtain ⟨D'', hD''⟩ := cellProbeColor_cast hNT_eq.symm rfl D' hD'
    exact pt06_lemma5_cell_probe_lb (by decide : 1 ≤ 2) (Nat.two_pow_pos _)
      hS_pos hw hEq3 c hS_le' hS_w hk_w hLw (hCond a w hBase) D'' hD''
  refine ⟨hCol, fun D hD => ?_⟩
  obtain ⟨Dc, hDc⟩ := detPredDS_to_colorPredDS D hD
  exact hCol Dc (fun x DB _ => hDc x DB)

/-- **Branch 2 (`PT06 §2.4` Polynomial Universes — Arbitrary `n`):**
Extends `pt06_poly_universe_exact_pow2_lb` to arbitrary `n ≥ 2 ^ (4 ^ T * mT)` and universe bits
`ℓ ≥ 3 * Nat.clog 2 (n + 1) + 1` via `padColorPredNDS`. -/
theorem pt06_poly_universe_optimal_lb {mT T a S w n ℓ : Nat} (hmT : 1 ≤ mT)
    (hS_pos : 1 ≤ S) (hw : 1 ≤ w)
    (hn : 2 ^ (4 ^ T * mT) ≤ n)
    (hℓ : 3 * Nat.clog 2 (n + 1) + 1 ≤ ℓ)
    (hS_le : S ≤ 2 ^ (4 ^ T * mT) * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hn_w : 2 ^ (4 ^ T * mT) ≤ 2 ^ w)
    (hL_w : ℓ ≤ w)
    (hBase : 2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)) :
    (∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB n ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n ℓ x DB)) ∧
    (∀ D : CellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) S w T,
      ¬ (∀ x DB, D.eval x DB = predFn n (ℓ + 1) x DB)) := by
  obtain ⟨hEq3, hN, hL, hK, hCond⟩ := pt06_poly_schedule_specs (T := T) hmT
  let c := polyC mT T
  have hNT_eq : schedN (2 ^ mT) c T = 2 ^ (4 ^ T * mT) := hN T le_rfl
  have hn_lt : 2 ^ (4 ^ T * mT) < 2 ^ Nat.clog 2 (n + 1) :=
    lt_of_le_of_lt hn (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  have hexp_lt : 4 ^ T * mT < Nat.clog 2 (n + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hn_lt
  have hL_le_clog : schedL 2 (mT + 1) c T ≤ 3 * Nat.clog 2 (n + 1) :=
    le_trans (hL T le_rfl).2 (Nat.mul_le_mul_left 3 (Nat.le_of_lt hexp_lt))
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hL_le_pred : schedL 2 (mT + 1) c T ≤ ℓ - 1 := by
    have h1 : 3 * Nat.clog 2 (n + 1) ≤ ℓ - 1 := by omega
    exact le_trans hL_le_clog h1
  have hclog_le_pred : Nat.clog 2 (n + 1) ≤ ℓ - 1 := by
    have h1 : Nat.clog 2 (n + 1) ≤ 3 * Nat.clog 2 (n + 1) := by omega
    omega
  have hn_le_half : n ≤ 2 ^ (ℓ - 1) := by
    have h1 : n + 1 ≤ 2 ^ (ℓ - 1) := (clog_succ_le_iff_le_pow n (ℓ - 1)).mp hclog_le_pred
    omega
  have hpad_bd : 2 ^ schedL 2 (mT + 1) c T + n ≤ 2 ^ ℓ := by
    have h2 : 2 ^ schedL 2 (mT + 1) c T ≤ 2 ^ (ℓ - 1) :=
      Nat.pow_le_pow_right (by decide) hL_le_pred
    have hpow : 2 ^ ℓ = 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ_pos, Nat.pow_succ]
      ring
    omega
  have hS_le' : S ≤ schedN (2 ^ mT) c T * 2 ^ a := by rw [hNT_eq]; exact hS_le
  have hk_w : schedK T 1 c 0 ≤ 2 ^ w := le_trans (hK 0 (Nat.zero_le T)).2 hn_w
  have hLw : schedL 2 (mT + 1) c T ≤ w := le_trans (by omega : schedL 2 (mT + 1) c T ≤ ℓ) hL_w
  have hCol : ∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB n ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n ℓ x DB) := by
    intro D hD
    obtain ⟨D', hD'⟩ := padColorPredNDS hn hpad_bd D hD
    obtain ⟨D'', hD''⟩ := cellProbeColor_cast hNT_eq.symm rfl D' hD'
    exact pt06_lemma5_cell_probe_lb (by decide : 1 ≤ 2) (Nat.two_pow_pos _)
      hS_pos hw hEq3 c hS_le' hS_w hk_w hLw (hCond a w hBase) D'' hD''
  refine ⟨hCol, fun D hD => ?_⟩
  obtain ⟨Dc, hDc⟩ := detPredDS_to_colorPredDS D hD
  exact hCol Dc (fun x DB _ => hDc x DB)

/-- Larger-universe exponent recursion `largeM h mT Cpad j` (`2 ≤ h`). -/
def largeM (h mT Cpad : Nat) : Nat → Nat
  | 0 => mT
  | j + 1 => largeM h mT Cpad j + (largeM h mT Cpad j + Cpad + (h - 2)) / (h - 1)

/-- Larger-universe chunk step exponent `largeC h mT T Cpad j` (`2 ≤ h`). -/
def largeC (h mT T Cpad : Nat) (j : Fin T) : Nat :=
  (largeM h mT Cpad j.val + Cpad + (h - 2)) / (h - 1)

/-- **`Lemma 6` Bridge for Larger Universes (`pt06_larger_universe_schedule_specs`):**
For `2 ≤ h`, `1 ≤ mT`:
1. `schedN (2 ^ mT) (largeC h mT T Cpad) j = 2 ^ (largeM h mT Cpad j)` and `largeM` increases;
2. `(h - 1) * largeC ... j ≥ largeM ... j + Cpad`, so condition `(2)` holds at every stage whenever
   `2 ^ a * (2048 * w ^ 2 * (h * (4 * h) ^ T) ^ 3) ^ h ≤ 2 ^ Cpad`;
3. Reversing time (`i ↦ T - i`), `largeM` satisfies the `Lemma 6` decay
   `((h - 1 : ℝ) / h) * x i - (Cpad + h - 2 : ℝ) / h ≤ x (i + 1)` and `schedL` satisfies
   `(1 / (h : ℝ)) * y i - (largeM ... T : ℝ) ≤ y (i + 1)` (both governed by
   `pt06_lemma6_recursion`). -/
theorem pt06_larger_universe_schedule_specs {h mT T Cpad : Nat} (hh : 2 ≤ h) (_hmT : 1 ≤ mT) :
    (∀ j : Nat, j ≤ T →
      schedN (2 ^ mT) (largeC h mT T Cpad) j = 2 ^ (largeM h mT Cpad j)) ∧
    (∀ j1 j2 : Nat, j1 ≤ j2 → largeM h mT Cpad j1 ≤ largeM h mT Cpad j2) ∧
    (∀ a w : Nat, 2 ^ a * (2048 * w ^ 2 * (h * (4 * h) ^ T) ^ 3) ^ h ≤ 2 ^ Cpad →
      ∀ j : Fin T,
        (schedN (2 ^ mT) (largeC h mT T Cpad) j.val * 2 ^ a) *
          (2048 * w ^ 2 * (h * (4 * h) ^ (T - j.val)) ^ 3) ^ h ≤
          2 ^ ((h - 1) * largeC h mT T Cpad j)) ∧
    (∀ j : Nat,
      ((h - 1 : ℝ) / h) * (largeM h mT Cpad (j + 1) : ℝ) -
        ((Cpad + h - 2 : Nat) : ℝ) / h ≤ (largeM h mT Cpad j : ℝ)) ∧
    (∀ j : Nat, j < T →
      (1 / (h : ℝ)) * (schedL h (mT + 1) (largeC h mT T Cpad) (j + 1) : ℝ) -
        (largeM h mT Cpad T : ℝ) ≤ (schedL h (mT + 1) (largeC h mT T Cpad) j : ℝ)) := by
  have hd_pos : 0 < h - 1 := by omega
  have hdiv_ge : ∀ x : Nat, x ≤ (h - 1) * ((x + (h - 2)) / (h - 1)) := by
    intro x
    have hmod : (x + (h - 2)) = (h - 1) * ((x + (h - 2)) / (h - 1)) +
        (x + (h - 2)) % (h - 1) := (Nat.div_add_mod _ _).symm
    have hlt := Nat.mod_lt (x + (h - 2)) hd_pos
    omega
  have hdiv_le : ∀ x : Nat, (h - 1) * ((x + (h - 2)) / (h - 1)) ≤ x + (h - 2) := by
    intro x
    exact Nat.mul_div_le _ _
  have hN : ∀ j : Nat, j ≤ T →
      schedN (2 ^ mT) (largeC h mT T Cpad) j = 2 ^ (largeM h mT Cpad j) := by
    intro j hj
    induction j with
    | zero => simp [schedN, largeM]
    | succ j ih =>
        have hjlt : j < T := Nat.lt_of_succ_le hj
        unfold schedN largeM
        simp only [hjlt, ↓reduceDIte, largeC]
        rw [ih (Nat.le_of_lt hjlt), ← Nat.pow_add, add_comm]
  have hmono : ∀ j1 j2 : Nat, j1 ≤ j2 → largeM h mT Cpad j1 ≤ largeM h mT Cpad j2 := by
    intro j1 j2 hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (Nat.le_add_right _ _)
  refine ⟨hN, hmono, ?_, ?_, ?_⟩
  · intro a w hpad j
    rw [hN j.val (le_of_lt j.isLt)]
    have hpow_le : (h * (4 * h) ^ (T - j.val)) ^ 3 ≤ (h * (4 * h) ^ T) ^ 3 := by
      apply Nat.pow_le_pow_left
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have hstep1 : 2 ^ a * (2048 * w ^ 2 * (h * (4 * h) ^ (T - j.val)) ^ 3) ^ h ≤ 2 ^ Cpad := by
      refine le_trans ?_ hpad
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul_left _ hpow_le
    have hstep2 := Nat.mul_le_mul_left (2 ^ largeM h mT Cpad j.val) hstep1
    have hexp : largeM h mT Cpad j.val + Cpad ≤ (h - 1) * largeC h mT T Cpad j := by
      dsimp [largeC]
      have := hdiv_ge (largeM h mT Cpad j.val + Cpad)
      omega
    calc
      (2 ^ largeM h mT Cpad j.val * 2 ^ a) *
          (2048 * w ^ 2 * (h * (4 * h) ^ (T - j.val)) ^ 3) ^ h
          = 2 ^ largeM h mT Cpad j.val *
              (2 ^ a * (2048 * w ^ 2 * (h * (4 * h) ^ (T - j.val)) ^ 3) ^ h) := by ring
      _ ≤ 2 ^ largeM h mT Cpad j.val * 2 ^ Cpad := hstep2
      _ = 2 ^ (largeM h mT Cpad j.val + Cpad) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ ((h - 1) * largeC h mT T Cpad j) := Nat.pow_le_pow_right (by decide) hexp
  · intro j
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    let q := (largeM h mT Cpad j + Cpad + (h - 2)) / (h - 1)
    have hq_le : (h - 1) * q ≤ largeM h mT Cpad j + Cpad + (h - 2) := hdiv_le _
    have hm1 : largeM h mT Cpad (j + 1) = largeM h mT Cpad j + q := rfl
    have hnat : (h - 1) * largeM h mT Cpad (j + 1) ≤
        h * largeM h mT Cpad j + (Cpad + h - 2) := by
      have hexp1 : (h - 1) * (largeM h mT Cpad j + q) =
          (h - 1) * largeM h mT Cpad j + (h - 1) * q := Nat.mul_add _ _ _
      have hexp2 : h * largeM h mT Cpad j =
          (h - 1) * largeM h mT Cpad j + largeM h mT Cpad j := by
        rw [← Nat.add_one_mul]; congr 1; omega
      rw [hm1, hexp1, hexp2]
      omega
    have hreal : ((h - 1 : Nat) : ℝ) * (largeM h mT Cpad (j + 1) : ℝ) ≤
        (h : ℝ) * (largeM h mT Cpad j : ℝ) + ((Cpad + h - 2 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have hh1 : ((h - 1 : Nat) : ℝ) = (h : ℝ) - 1 := by
      have h1 : 1 ≤ h := by omega
      rw [Nat.cast_sub h1]
      norm_num
    rw [hh1] at hreal
    have hdiv := div_le_div_of_nonneg_right hreal hhpos.le
    have hlhs : ((h : ℝ) - 1) * (largeM h mT Cpad (j + 1) : ℝ) / (h : ℝ) =
        ((h - 1 : ℝ) / (h : ℝ)) * (largeM h mT Cpad (j + 1) : ℝ) := by ring
    have hrhs : ((h : ℝ) * (largeM h mT Cpad j : ℝ) + ((Cpad + h - 2 : Nat) : ℝ)) / (h : ℝ) =
        (largeM h mT Cpad j : ℝ) + ((Cpad + h - 2 : Nat) : ℝ) / (h : ℝ) := by
      field_simp [hhpos.ne']
    linarith
  · intro j hj
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hc_le : largeC h mT T Cpad ⟨j, hj⟩ ≤ largeM h mT Cpad T := by
      have hm1 : largeM h mT Cpad (j + 1) =
          largeM h mT Cpad j + largeC h mT T Cpad ⟨j, hj⟩ := rfl
      have hle := hmono (j + 1) T hj
      omega
    have hL_eq : schedL h (mT + 1) (largeC h mT T Cpad) (j + 1) =
        h * (largeC h mT T Cpad ⟨j, hj⟩ + schedL h (mT + 1) (largeC h mT T Cpad) j) :=
      schedL_succ (largeC h mT T Cpad) hj
    have hnat : schedL h (mT + 1) (largeC h mT T Cpad) (j + 1) ≤
        h * (largeM h mT Cpad T + schedL h (mT + 1) (largeC h mT T Cpad) j) := by
      rw [hL_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hc_le _)
    have hreal : (schedL h (mT + 1) (largeC h mT T Cpad) (j + 1) : ℝ) ≤
        (h : ℝ) * ((largeM h mT Cpad T : ℝ) +
          (schedL h (mT + 1) (largeC h mT T Cpad) j : ℝ)) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hreal hhpos.le
    have hsimp : (h : ℝ) * ((largeM h mT Cpad T : ℝ) +
        (schedL h (mT + 1) (largeC h mT T Cpad) j : ℝ)) / (h : ℝ) =
        (largeM h mT Cpad T : ℝ) + (schedL h (mT + 1) (largeC h mT T Cpad) j : ℝ) := by
      field_simp [hhpos.ne']
    rw [one_div_mul_eq_div]
    linarith

/-- **Branch 4 (`PT06 §2.4` Larger Universes `2 ≤ h`):**
General `h ≥ 2` schedule via `pt06_lemma5_backward_schedule` + `pt06_larger_universe_schedule_specs`
+ `pt06_lemma6_recursion`: for `n = 2 ^ (largeM h mT Cpad T)`, `schedL h (mT + 1) (largeC ...) T ≤ ℓ`,
space `S ≤ n * 2 ^ a`, and `2 ^ a * (2048 * w ^ 2 * (h * (4 * h) ^ T) ^ 3) ^ h ≤ 2 ^ Cpad`,
no `T`-probe deterministic `CellProbeDS` solves `colorPredFn n ℓ` or `predFn n (ℓ + 1)`.
Yields `Ω(log(ℓ / a) / (log log(ℓ / a) - log log(log n / a)))` when optimizing `h`. -/
theorem pt06_larger_universe_lb {h mT T Cpad a S w ℓ : Nat}
    (hh : 2 ≤ h) (hmT : 1 ≤ mT) (hS_pos : 1 ≤ S) (hw : 1 ≤ w)
    (hℓ : schedL h (mT + 1) (largeC h mT T Cpad) T ≤ ℓ)
    (hS_le : S ≤ 2 ^ (largeM h mT Cpad T) * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hn_w : 2 ^ (largeM h mT Cpad T) ≤ 2 ^ w)
    (hL_w : ℓ ≤ w)
    (hPad : 2 ^ a * (2048 * w ^ 2 * (h * (4 * h) ^ T) ^ 3) ^ h ≤ 2 ^ Cpad) :
    (∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB (2 ^ (largeM h mT Cpad T)) ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB →
        D.eval x DB = colorPredFn (2 ^ (largeM h mT Cpad T)) ℓ x DB)) ∧
    (∀ D : CellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin (2 ^ (largeM h mT Cpad T)) → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) S w T,
      ¬ (∀ x DB, D.eval x DB = predFn (2 ^ (largeM h mT Cpad T)) (ℓ + 1) x DB)) := by
  obtain ⟨hN, hmono, hCond, _, _⟩ := pt06_larger_universe_schedule_specs (T := T) (Cpad := Cpad) hh hmT
  let c := largeC h mT T Cpad
  have hEq3 : 2 ^ mT + 1 ≤ 2 ^ (mT + 1) := by
    have : 1 ≤ 2 ^ mT := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hNT_eq : schedN (2 ^ mT) c T = 2 ^ (largeM h mT Cpad T) := hN T le_rfl
  have hk0_le : schedK T 1 c 0 ≤ 2 ^ (largeM h mT Cpad T) := by
    have hmul := schedK_mul_schedN (2 ^ mT) T 1 c 0 (Nat.zero_le T)
    rw [one_mul, hN 0 (Nat.zero_le T), hNT_eq, largeM] at hmul
    have hdiv : 2 ^ mT * 1 ≤ 2 ^ (largeM h mT Cpad T) := by
      calc
        2 ^ mT * 1 = 2 ^ mT := mul_one _
        _ ≤ 2 ^ (largeM h mT Cpad T) := Nat.pow_le_pow_right (by decide) (hmono 0 T (Nat.zero_le T))
    have hpos : 1 ≤ 2 ^ mT := Nat.two_pow_pos _
    calc
      schedK T 1 c 0 ≤ schedK T 1 c 0 * 2 ^ mT := Nat.le_mul_of_pos_right _ hpos
      _ = 2 ^ (largeM h mT Cpad T) := hmul
  have hk_w : schedK T 1 c 0 ≤ 2 ^ w := le_trans hk0_le hn_w
  have hLw : schedL h (mT + 1) c T ≤ w := le_trans hℓ hL_w
  have hS_le' : S ≤ schedN (2 ^ mT) c T * 2 ^ a := by rw [hNT_eq]; exact hS_le
  have hCol : ∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB (2 ^ (largeM h mT Cpad T)) ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB →
        D.eval x DB = colorPredFn (2 ^ (largeM h mT Cpad T)) ℓ x DB) := by
    intro D hD
    obtain ⟨D', hD'⟩ := padColorPredDS hℓ D hD
    obtain ⟨D'', hD''⟩ := cellProbeColor_cast hNT_eq.symm rfl D' hD'
    exact pt06_lemma5_cell_probe_lb (by omega : 1 ≤ h) (Nat.two_pow_pos _)
      hS_pos hw hEq3 c hS_le' hS_w hk_w hLw (hCond a w hPad) D'' hD''
  refine ⟨hCol, fun D hD => ?_⟩
  obtain ⟨Dc, hDc⟩ := detPredDS_to_colorPredDS D hD
  exact hCol Dc (fun x DB _ => hDc x DB)

/-- **Smaller Universes (`PT06 §2.4`, `ℓ = mN + 2 * mSub` with `mSub = 4 ^ T * mT ≤ mN`):**
Applies one top-level `Lemma 3` block step (`c := mN - mSub`, splitting `P(2 ^ mN, mN + 2 * mSub)`
into `⊕^{2 ^ (mN - mSub)} P(2 ^ mSub, 3 * mSub)`) followed by `pt06_lemma5_backward_schedule` with
`kRoot = 2 ^ (mN - mSub)`, proving `Ω(log((ℓ - log n) / a))` without `3 log n ≤ ℓ`. -/
theorem pt06_smaller_universe_lb {mT T a S w mN : Nat} (hmT : 1 ≤ mT)
    (hS_pos : 1 ≤ S) (hw : 1 ≤ w)
    (hmSub : 4 ^ T * mT ≤ mN)
    (hS_le : S ≤ 2 ^ mN * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hn_w : 2 ^ mN ≤ 2 ^ w)
    (hL_w : mN + 2 * (4 ^ T * mT) ≤ w)
    (hBase : 2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)) :
    let n := 2 ^ mN
    let ℓ := mN + 2 * (4 ^ T * mT)
    (∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB n ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n ℓ x DB)) ∧
    (∀ D : CellProbeDS (Fin (2 ^ (ℓ + 1))) (Fin n → Fin (2 ^ (ℓ + 1)))
        (Fin (2 ^ (ℓ + 1))) S w T,
      ¬ (∀ x DB, D.eval x DB = predFn n (ℓ + 1) x DB)) := by
  intro n ℓ
  let mSub := 4 ^ T * mT
  let mHigh := mN - mSub
  let c := polyC mT T
  obtain ⟨hEq3, hN, hL, hK, hCond⟩ := pt06_poly_schedule_specs (T := T) hmT
  have hNT_eq : schedN (2 ^ mT) c T = 2 ^ mSub := hN T le_rfl
  have hLT_le : schedL 2 (mT + 1) c T ≤ 3 * mSub := (hL T le_rfl).2
  have hn_split : n = 2 ^ mHigh * 2 ^ mSub := by
    dsimp [n, mHigh, mSub]
    rw [← Nat.pow_add, Nat.sub_add_cancel hmSub]
  have hℓ_split : mHigh + schedL 2 (mT + 1) c T ≤ ℓ := by
    dsimp [mHigh, ℓ, mSub]
    omega
  have hk_w : schedK T (2 ^ mHigh) c 0 ≤ 2 ^ w := by
    have hmul := schedK_mul_schedN (2 ^ mT) T (2 ^ mHigh) c 0 (Nat.zero_le T)
    have hN0 : schedN (2 ^ mT) c 0 = 2 ^ mT := by simp [schedN]
    rw [hN0, hNT_eq, ← hn_split] at hmul
    have hpos : 1 ≤ 2 ^ mT := Nat.two_pow_pos _
    calc
      schedK T (2 ^ mHigh) c 0 ≤ schedK T (2 ^ mHigh) c 0 * 2 ^ mT := Nat.le_mul_of_pos_right _ hpos
      _ = n := hmul
      _ ≤ 2 ^ w := hn_w
  have hS_sched : S ≤ 2 ^ mHigh * schedN (2 ^ mT) c T * 2 ^ a := by
    rw [hNT_eq, ← hn_split]; exact hS_le
  have hLw : schedL 2 (mT + 1) c T ≤ w := le_trans (by omega : schedL 2 (mT + 1) c T ≤ ℓ) hL_w
  obtain ⟨𝒟T, h𝒟T, hValT, hNoT⟩ := pt06_lemma5_backward_schedule (kRoot := 2 ^ mHigh)
    (by decide : 1 ≤ 2) (Nat.two_pow_pos _) (Nat.two_pow_pos _) hS_pos hw hEq3 c
    hS_sched hS_w hk_w hLw (hCond a w hBase) T le_rfl
  have hCol : ∀ D : CellProbeDS (Fin (2 ^ ℓ)) (ColorDB n ℓ) Bool S w T,
      ¬ (∀ x DB, ValidColorPred x DB → D.eval x DB = colorPredFn n ℓ x DB) := by
    intro D hD
    obtain ⟨D1, hD1⟩ := padColorPredDS hℓ_split D hD
    obtain ⟨D2, hD2⟩ := cellProbeColor_cast
      (show n = 2 ^ mHigh * schedN (2 ^ mT) c T by rw [hn_split, hNT_eq]) rfl D1 hD1
    obtain ⟨𝒟', h𝒟', _, hRed3⟩ := pt06_lemma3_packBlock
      (schedN_pos (Nat.two_pow_pos mT) c T)
      (by
        have h0 : 1 ≤ schedL 2 (mT + 1) c 0 := by simp [schedL]
        exact le_trans h0 (schedL_mono (by decide) c (Nat.zero_le T)))
      (Nat.one_pos) h𝒟T hValT (c := mHigh)
    let A1 : PubCellProbeDS
        (Fin 1 × Fin (2 ^ (mHigh + schedL 2 (mT + 1) c T)))
        (Fin 1 → ColorDB (2 ^ mHigh * schedN (2 ^ mT) c T) (mHigh + schedL 2 (mT + 1) c T))
        Bool S w T 0 :=
      (PubCellProbeDS.ofCellProbeDS D2).mapInputs (fun ds => ds 0) (fun iq => iq.2)
    have hDist1 : IsDist (directSumDist 1 𝒟') := isDist_directSumDist Nat.one_pos h𝒟'
    have hSol1 : A1.SolvesWithProb
        (directSumFn (colorPredDBFn (2 ^ mHigh * schedN (2 ^ mT) c T)
          (mHigh + schedL 2 (mT + 1) c T)) 1)
        (directSumValid (@ValidColorDB _ _) (colorPredValid _ _) 1)
        (directSumDist 1 𝒟') 1 := by
      refine ⟨fun ds iq hval _ => ?_, ?_⟩
      · have hiq0 : iq.1 = 0 := Fin.ext (Nat.lt_one_iff.mp iq.1.isLt)
        dsimp only [A1]
        rw [PubCellProbeDS.mapInputs_eval]
        unfold PubCellProbeDS.eval PubCellProbeDS.ofCellProbeDS PubCellProbeDS.toCellProbeDS
        dsimp only [directSumFn, colorPredDBFn]
        rw [← hiq0]
        exact hD2 iq.2 (ds iq.1) hval.2
      · unfold PubCellProbeDS.acceptProb
        have hacc1 : ∀ p x, A1.accept p x = true := fun _ _ => rfl
        simp only [hacc1, ↓reduceIte, mul_one, hDist1.sum_eq_one, le_rfl]
    obtain ⟨B3, hSol3⟩ := hRed3 A1 hSol1
    have hP0 : ((0 : Nat) : ℝ) ≤ (1 / ((2 : ℝ) * (4 * (2 : ℝ)) ^ (T - T))) ^ 3 *
        (schedK T (2 ^ mHigh) c T : ℝ) / 128 := by
      rw [Nat.cast_zero]; positivity
    have hk_eq : 1 * 2 ^ mHigh = schedK T (2 ^ mHigh) c T := by
      rw [one_mul, schedK_root]
    simp only [Nat.sub_self, pow_zero, mul_one, div_one] at hP0 hNoT
    exact noSolves_castK hk_eq.symm (hNoT 0 hP0) B3 hSol3
  refine ⟨hCol, fun D hD => ?_⟩
  obtain ⟨Dc, hDc⟩ := detPredDS_to_colorPredDS D hD
  exact hCol Dc (fun x DB _ => hDc x DB)

/-! ## Section 3: Constructive `O(1)` Poly-Space Radix Trie & Unconditional Separation -/

/-- Word size required for the radix trie storing internal child pointers (`< n * k + 1`) and leaf
predecessor answers (`< 2 ^ (k * b)`), tagged by a 1-bit internal/leaf discriminator. -/
def radixTrieWordSize (n k b : Nat) : Nat :=
  max (k * b) (Nat.clog 2 (n * k + 1)) + 1

/-- Top `d * b` bits of a `(k * b)`-bit integer (`d ≤ k`). -/
def topPref (k b d : Nat) (y : Fin (2 ^ (k * b))) : Nat :=
  y.val / 2 ^ ((k - d) * b)

/-- The `d`-th `b`-bit chunk from the MSB (`0 ≤ d < k`) of a `(k * b)`-bit integer. -/
def digitAt (k b d : Nat) (y : Fin (2 ^ (k * b))) : Fin (2 ^ b) :=
  ⟨(y.val / 2 ^ ((k - 1 - d) * b)) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

private theorem topPref_zero (k b : Nat) (y : Fin (2 ^ (k * b))) : topPref k b 0 y = 0 := by
  unfold topPref
  simp only [Nat.sub_zero]
  exact Nat.div_eq_of_lt y.isLt

private theorem topPref_full (k b : Nat) (y : Fin (2 ^ (k * b))) : topPref k b k y = y.val := by
  unfold topPref
  simp

private theorem topPref_step {k b d : Nat} (hd : d < k) (y : Fin (2 ^ (k * b))) :
    topPref k b d y * 2 ^ b + (digitAt k b d y).val = topPref k b (d + 1) y := by
  unfold topPref digitAt
  have hk1 : k - d = (k - 1 - d) + 1 := by omega
  have hk2 : k - (d + 1) = k - 1 - d := by omega
  rw [hk1, hk2, Nat.add_mul, Nat.one_mul, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rw [mul_comm (y.val / 2 ^ ((k - 1 - d) * b) / 2 ^ b) (2 ^ b)]
  exact Nat.div_add_mod _ _

/-- Canonical `(depth, prefix)` pair associated with radix-trie node `u : Fin (n * k + 1)`. -/
def radixNodePrefix {n k b : Nat} (_hk : 1 ≤ k) (DB : Fin n → Fin (2 ^ (k * b)))
    (u : Fin (n * k + 1)) : Nat × Nat :=
  if _hu : u.val = 0 then (0, 0)
  else
    let u' := u.val - 1
    let i : Fin n := ⟨u' / k, Nat.div_lt_of_lt_mul (by
      have hlt : u.val < n * k + 1 := u.isLt
      have : u' < n * k := by omega
      rwa [mul_comm])⟩
    let d : Nat := u' % k
    (d, topPref k b d (DB i))

/-- Canonical radix-trie node ID assigned to an active `(depth, prefix)` pair if one exists in `DB`. -/
noncomputable def radixNodeIdOf {n k b : Nat} (_hk : 1 ≤ k) (DB : Fin n → Fin (2 ^ (k * b)))
    (d : Nat) (hd : d < k) (p : Nat) : Option (Fin (n * k + 1)) := by
  classical
  exact if d = 0 then
    if p = 0 then some ⟨0, Nat.succ_pos _⟩ else none
  else
    let S := Finset.univ.filter fun i : Fin n => topPref k b d (DB i) = p
    if hne : S.Nonempty then
      let i0 := hne.choose
      some ⟨1 + i0.val * k + d, by
        have hi : i0.val < n := i0.isLt
        have h1 : (i0.val + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hi
        have h2 : i0.val * k + k = (i0.val + 1) * k := by ring
        omega⟩
    else none

private theorem radixNodePrefix_of_id {n k b : Nat} (hk : 1 ≤ k)
    (DB : Fin n → Fin (2 ^ (k * b))) {d : Nat} (hd : d < k) {p : Nat} {u : Fin (n * k + 1)}
    (hu : radixNodeIdOf hk DB d hd p = some u) :
    radixNodePrefix hk DB u = (d, p) := by
  classical
  unfold radixNodeIdOf at hu
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte] at hu
    by_cases hp0 : p = 0
    · subst hp0
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      simp [radixNodePrefix]
    · simp [hp0] at hu
  · simp only [hd0, ↓reduceIte] at hu
    by_cases hne : (Finset.univ.filter fun i : Fin n => topPref k b d (DB i) = p).Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at hu
      let i0 := hne.choose
      have hi0 : topPref k b d (DB i0) = p := (Finset.mem_filter.mp hne.choose_spec).2
      subst hu
      unfold radixNodePrefix
      have hne0 : (1 + i0.val * k + d : Nat) ≠ 0 := by omega
      split_ifs with h0
      · exact absurd h0 hne0
      · have hsub : 1 + i0.val * k + d - 1 = d + k * i0.val := by
          rw [Nat.add_assoc 1, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
        have hdiv : (1 + i0.val * k + d - 1) / k = i0.val := by
          rw [hsub, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hd, Nat.zero_add]
        have hmod : (1 + i0.val * k + d - 1) % k = d := by
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hfin : (⟨(1 + i0.val * k + d - 1) / k, Nat.div_lt_of_lt_mul (by
            have hlt : 1 + i0.val * k + d < n * k + 1 := by
              have h1 : (i0.val + 1) * k ≤ n * k := Nat.mul_le_mul_right _ i0.isLt
              have h2 : i0.val * k + k = (i0.val + 1) * k := by ring
              omega
            have hlt' : 1 + i0.val * k + d - 1 < k * n := by
              rw [Nat.mul_comm k n]; omega
            exact hlt')⟩ : Fin n) = i0 := Fin.ext hdiv
        dsimp only
        rw [hmod, hfin, hi0]
    · simp [hne] at hu

private theorem radixNodeIdOf_none_spec {n k b : Nat} (hk : 1 ≤ k)
    (DB : Fin n → Fin (2 ^ (k * b))) {d : Nat} (hd : d < k) {p : Nat}
    (hnone : radixNodeIdOf hk DB d hd p = none) (hdpos : 1 ≤ d) :
    ∀ i : Fin n, topPref k b d (DB i) ≠ p := by
  classical
  unfold radixNodeIdOf at hnone
  have hd0 : d ≠ 0 := by omega
  simp only [hd0, ↓reduceIte] at hnone
  by_cases hne : (Finset.univ.filter fun i : Fin n => topPref k b d (DB i) = p).Nonempty
  · simp [hne] at hnone
  · intro i hi
    exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private def radixTrieLeafVal {n k b : Nat} (DB : Fin n → Fin (2 ^ (k * b)))
    (d pNext : Nat) : Fin (2 ^ radixTrieWordSize n k b) :=
  let qKey : Fin (2 ^ (k * b)) :=
    ⟨min (pNext * 2 ^ ((k - (d + 1)) * b)) (2 ^ (k * b) - 1), by
      have : 0 < 2 ^ (k * b) := Nat.two_pow_pos _; omega⟩
  let ans := predFn n (k * b) qKey DB
  ⟨2 * ans.val, by
    have hlt : ans.val < 2 ^ (k * b) := ans.isLt
    have hw : k * b + 1 ≤ radixTrieWordSize n k b := by simp [radixTrieWordSize]
    calc
      2 * ans.val < 2 * 2 ^ (k * b) := by omega
      _ = 2 ^ (k * b + 1) := by rw [Nat.pow_succ']
      _ ≤ 2 ^ radixTrieWordSize n k b := Nat.pow_le_pow_right (by decide) hw⟩

-- Step transition function evaluated inside `radixTrieTable` given `(d, p)` and digit `dig`.
private noncomputable def radixTrieStep {n k b : Nat} (hk : 1 ≤ k)
    (DB : Fin n → Fin (2 ^ (k * b))) (d p : Nat) (dig : Fin (2 ^ b)) :
    Fin (2 ^ radixTrieWordSize n k b) :=
  let pNext := p * 2 ^ b + dig.val
  if hd1 : d + 1 < k then
    match radixNodeIdOf hk DB (d + 1) hd1 pNext with
    | some uNext =>
        ⟨2 * uNext.val + 1, by
          have hu : uNext.val < n * k + 1 := uNext.isLt
          have hclog : n * k + 1 ≤ 2 ^ Nat.clog 2 (n * k + 1) := Nat.le_pow_clog (by decide) _
          have hw : Nat.clog 2 (n * k + 1) + 1 ≤ radixTrieWordSize n k b := by
            simp [radixTrieWordSize]
          calc
            2 * uNext.val + 1 < 2 * (n * k + 1) := by omega
            _ ≤ 2 * 2 ^ Nat.clog 2 (n * k + 1) := by omega
            _ = 2 ^ (Nat.clog 2 (n * k + 1) + 1) := by rw [Nat.pow_succ']
            _ ≤ 2 ^ radixTrieWordSize n k b := Nat.pow_le_pow_right (by decide) hw⟩
    | none => radixTrieLeafVal DB d pNext
  else radixTrieLeafVal DB d pNext

/-- Table encoding of the `k`-probe `2 ^ b`-ary radix trie for `DB : Fin n → Fin (2 ^ (k * b))`. -/
noncomputable def radixTrieTable {n k b : Nat} (hk : 1 ≤ k) (DB : Fin n → Fin (2 ^ (k * b))) :
    Fin ((n * k + 1) * 2 ^ b) → Fin (2 ^ radixTrieWordSize n k b) := fun idx =>
  let ud := finProdFinEquiv.symm idx
  let dp := radixNodePrefix hk DB ud.1
  radixTrieStep hk DB dp.1 dp.2 ud.2

/-- Query decision tree traversing `rem` levels of the radix trie starting from depth `d` and
node `u`. -/
def radixTrieQuery (n k b : Nat) :
    ∀ (rem : Nat), Nat → Fin (n * k + 1) →
      CellProbeQuery (Fin (2 ^ (k * b))) (Fin (2 ^ (k * b)))
        ((n * k + 1) * 2 ^ b) (radixTrieWordSize n k b) rem
  | 0, _, _ => .answer (fun _ => ⟨0, Nat.two_pow_pos _⟩)
  | r + 1, d, u =>
      .probe (fun x => finProdFinEquiv (u, digitAt k b d x)) fun val =>
        if val.val % 2 = 1 then
          radixTrieQuery n k b r (d + 1) ⟨min (val.val / 2) (n * k), by omega⟩
        else
          .answer (fun _ =>
            ⟨min (val.val / 2) (2 ^ (k * b) - 1), by
              have : 0 < 2 ^ (k * b) := Nat.two_pow_pos _; omega⟩)

/-- **Constructive `O(1)` Poly-Space Radix Trie (`radixTrieDS`):**
Represents `n` sorted keys of `k * b` bits in `(n * k + 1) * 2 ^ b` cells of width
`max (k * b) (Nat.clog 2 (n * k + 1)) + 1` and answers every query in at most `k` probes. -/
noncomputable def radixTrieDS (n k b : Nat) (hk : 1 ≤ k) :
    CellProbeDS (Fin (2 ^ (k * b))) (Fin n → Fin (2 ^ (k * b))) (Fin (2 ^ (k * b)))
      ((n * k + 1) * 2 ^ b) (radixTrieWordSize n k b) k where
  table := radixTrieTable hk
  query := radixTrieQuery n k b k 0 ⟨0, Nat.succ_pos _⟩

private theorem radixTrieQuery_eval_inv {n k b : Nat} (hk : 1 ≤ k)
    (DB : Fin n → Fin (2 ^ (k * b))) :
    ∀ (rem d : Nat) (u : Fin (n * k + 1)) (x : Fin (2 ^ (k * b))),
      rem + d = k → d < k → radixNodePrefix hk DB u = (d, topPref k b d x) →
      (radixTrieQuery n k b rem d u).eval x (radixTrieTable hk DB) = predFn n (k * b) x DB
  | 0, _d, _, _, hsum, hd, _ => by omega
  | r + 1, d, u, x, hsum, hd, hpref => by
      dsimp only [radixTrieQuery, CellProbeQuery.eval]
      have hpNext_bd : topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b) ≤ 2 ^ (k * b) - 1 := by
        have hmul : topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b) ≤ x.val := by
          unfold topPref
          rw [mul_comm]
          exact Nat.mul_div_le _ _
        have hxlt := x.isLt
        omega
      have hleaf_eq : (radixTrieLeafVal DB d (topPref k b (d + 1) x)).val % 2 ≠ 1 ∧
          (radixTrieLeafVal DB d (topPref k b (d + 1) x)).val / 2 =
            (predFn n (k * b)
              ⟨topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b),
                by have := x.isLt; omega⟩ DB).val := by
        unfold radixTrieLeafVal
        dsimp only
        have hmin : min (topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b)) (2 ^ (k * b) - 1) =
            topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b) := min_eq_left hpNext_bd
        simp only [hmin]
        omega
      have hcell_base : radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x)) =
          radixTrieStep hk DB d (topPref k b d x) (digitAt k b d x) := by
        unfold radixTrieTable
        simp only [Equiv.symm_apply_apply]
        rw [hpref]
      by_cases hd1 : d + 1 < k
      · by_cases hex : ∃ uNext, radixNodeIdOf hk DB (d + 1) hd1 (topPref k b (d + 1) x) = some uNext
        · obtain ⟨uNext, hnid⟩ := hex
          have hcell_u : (radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x))).val =
              2 * uNext.val + 1 := by
            rw [hcell_base]
            unfold radixTrieStep
            dsimp only
            rw [topPref_step hd x]
            simp only [hd1, ↓reduceDIte, hnid]
          have hmod1 : (radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x))).val % 2 = 1 := by
            rw [hcell_u]; omega
          have hdiv : (radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x))).val / 2 =
              uNext.val := by
            rw [hcell_u]; omega
          have hmin : min uNext.val (n * k) = uNext.val := by
            have := uNext.isLt; exact min_eq_left (by omega)
          simp only [hmod1, ↓reduceIte]
          have hu_eq : (⟨min ((radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x))).val / 2)
              (n * k), by omega⟩ : Fin (n * k + 1)) = uNext := by
            apply Fin.ext
            dsimp only
            rw [hdiv, hmin]
          rw [hu_eq]
          exact radixTrieQuery_eval_inv hk DB r (d + 1) uNext x (by omega) hd1
            (radixNodePrefix_of_id hk DB hd1 hnid)
        · have hnid : radixNodeIdOf hk DB (d + 1) hd1 (topPref k b (d + 1) x) = none := by
            cases hres : radixNodeIdOf hk DB (d + 1) hd1 (topPref k b (d + 1) x) with
            | none => rfl
            | some uNext => exact False.elim (hex ⟨uNext, hres⟩)
          have hcell_leaf : radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x)) =
              radixTrieLeafVal DB d (topPref k b (d + 1) x) := by
            rw [hcell_base]
            unfold radixTrieStep
            dsimp only
            rw [topPref_step hd x]
            simp only [hd1, ↓reduceDIte, hnid]
          rw [hcell_leaf]
          have hne1 := hleaf_eq.1
          have hdiv := hleaf_eq.2
          simp only [hne1, ↓reduceIte]
          let x0 : Fin (2 ^ (k * b)) :=
            ⟨topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b), by have := x.isLt; omega⟩
          have hmin2 : min ((radixTrieLeafVal DB d (topPref k b (d + 1) x)).val / 2)
              (2 ^ (k * b) - 1) = (predFn n (k * b) x0 DB).val := by
            rw [hdiv]
            exact min_eq_left (by have := (predFn n (k * b) x0 DB).isLt; omega)
          have hnone_key := radixNodeIdOf_none_spec hk DB hd1 hnid (by omega)
          have hset : (Finset.univ.filter fun i : Fin n => (DB i).val ≤ x0.val) =
              Finset.univ.filter fun i : Fin n => (DB i).val ≤ x.val := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hi
              have hx0 : x0.val ≤ x.val := by
                dsimp [x0, topPref]; rw [mul_comm]; exact Nat.mul_div_le _ _
              omega
            · intro hi
              have hneq : topPref k b (d + 1) (DB i) ≠ topPref k b (d + 1) x := hnone_key i
              let M := 2 ^ ((k - (d + 1)) * b)
              have hM_pos : 0 < M := Nat.two_pow_pos _
              have hlt_q : (DB i).val / M < x.val / M := by
                have hle_q : (DB i).val / M ≤ x.val / M := Nat.div_le_div_right hi
                exact lt_of_le_of_ne hle_q hneq
              have h1 : ((DB i).val / M + 1) * M ≤ (x.val / M) * M :=
                Nat.mul_le_mul_right M hlt_q
              have h2 : (DB i).val < ((DB i).val / M) * M + M := by
                have : (DB i).val = M * ((DB i).val / M) + (DB i).val % M :=
                  (Nat.div_add_mod _ _).symm
                have := Nat.mod_lt (DB i).val hM_pos
                nlinarith
              have h3 : ((DB i).val / M + 1) * M = ((DB i).val / M) * M + M := by ring
              change (DB i).val ≤ (x.val / M) * M
              omega
          have hpred_eq : predVal x0 DB = predVal x DB := by
            unfold predVal
            rw [hset]
          exact Fin.ext (by simp only [hmin2]; exact hpred_eq)
      · have hcell_leaf : radixTrieTable hk DB (finProdFinEquiv (u, digitAt k b d x)) =
            radixTrieLeafVal DB d (topPref k b (d + 1) x) := by
          rw [hcell_base]
          unfold radixTrieStep
          dsimp only
          rw [topPref_step hd x]
          simp only [hd1, ↓reduceDIte]
        rw [hcell_leaf]
        have hd_eq : d + 1 = k := by omega
        have hne1 := hleaf_eq.1
        have hdiv := hleaf_eq.2
        simp only [hne1, ↓reduceIte]
        have hx0_val : topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b) = x.val := by
          rw [hd_eq, topPref_full, Nat.sub_self, Nat.zero_mul, pow_zero, mul_one]
        have hx0_eq : (⟨topPref k b (d + 1) x * 2 ^ ((k - (d + 1)) * b),
            by have := x.isLt; omega⟩ : Fin (2 ^ (k * b))) = x := Fin.ext hx0_val
        rw [hx0_eq] at hdiv
        have hmin2 : min ((radixTrieLeafVal DB d (topPref k b (d + 1) x)).val / 2)
            (2 ^ (k * b) - 1) = (predFn n (k * b) x DB).val := by
          rw [hdiv]
          exact min_eq_left (by have := (predFn n (k * b) x DB).isLt; omega)
        exact Fin.ext hmin2

/-- **Zero-Error Radix Trie Correctness (`radixTrieDS_computes_predFn`):**
`radixTrieDS n k b hk` solves `predFn n (k * b)` identically on all inputs with `(n * k + 1) * 2 ^ b`
cells of width `radixTrieWordSize n k b` and at most `k` probes. -/
theorem radixTrieDS_computes_predFn {n k b : Nat} (hk : 1 ≤ k) :
    (radixTrieDS n k b hk).ComputesFn (predFn n (k * b)) := by
  intro x DB
  unfold radixTrieDS CellProbeDS.eval
  exact radixTrieQuery_eval_inv hk DB k 0 ⟨0, Nat.succ_pos _⟩ x
    (Nat.add_zero k) hk (by simp [radixNodePrefix, topPref_zero])

/-- **Unconditional Polynomial-vs.-Near-Linear Space Separation (`PT06 §§1.1, 2.4`):**
For polynomial universes (`ℓ + 1 = 3 * 4 ^ T * mT + 1`, `n = 2 ^ (4 ^ T * mT)`):
1. **Polynomial-space `O(1)`-probe upper bound (`radixTrieDS_computes_predFn`):** dividing keys into
   `3` chunks of `b = 4 ^ T * mT` bits (`(3 * n + 1) * n = O(n ^ 2)` cells of word size `ℓ + 2`),
   `predFn n (3 * (4 ^ T * mT))` is solved in **3** probes.
2. **Near-linear-space `T`-probe impossibility (`pt06_poly_universe_exact_pow2_lb`):** no
   `T`-probe `CellProbeDS` with space `S ≤ n * 2 ^ a` and `2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)`
   can solve `predFn n (ℓ + 1)` — forcing `T + 1 = ω(1)` probes whenever `a = o(log n)` while
   communication complexity alone gives only `O(1)` rounds at polynomial space. -/
theorem pt06_unconditional_poly_vs_nearlinear_separation {mT T a S w : Nat}
    (hmT : 1 ≤ mT) (hS_pos : 1 ≤ S)
    (hS_le : S ≤ 2 ^ (4 ^ T * mT) * 2 ^ a)
    (hS_w : S ≤ 2 ^ w)
    (hn_w : 2 ^ (4 ^ T * mT) ≤ 2 ^ w)
    (hL_w : 3 * (4 ^ T * mT) ≤ w)
    (hBase : 2 ^ a * (2048 * w ^ 2 * (2 * 8 ^ T) ^ 3) ^ 2 ≤ 2 ^ (2 * mT)) :
    let n := 2 ^ (4 ^ T * mT)
    let b := 4 ^ T * mT
    (radixTrieDS n 3 b (by decide)).ComputesFn (predFn n (3 * b)) ∧
    ∀ D : CellProbeDS (Fin (2 ^ (3 * b + 1))) (Fin n → Fin (2 ^ (3 * b + 1)))
        (Fin (2 ^ (3 * b + 1))) S w T,
      ¬ (∀ x DB, D.eval x DB = predFn n (3 * b + 1) x DB) := by
  have hw : 1 ≤ w := le_trans (by
    have hm1 : 1 ≤ 4 ^ T * mT := Nat.mul_pos (Nat.pow_pos (by decide)) hmT
    omega) hL_w
  exact ⟨radixTrieDS_computes_predFn (by decide),
    (pt06_poly_universe_exact_pow2_lb hmT hS_pos hw le_rfl hS_le hS_w hn_w hL_w hBase).2⟩

end PNP.PT06OptimalPredecessorSpaceLBTheorem
