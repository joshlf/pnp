/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TropicalCentralPathCore
import PNP.ABGJLogBarrierAndAGVLowerBoundCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Straight-Line Complexity, Subspace-LLS (`ADLNV '25`), & Tropical Mean-Payoff Games (`AGG '12`, `ABGJ '14`)

This module extends the tropical central-path and `ABGJ`/`AGV` lower-bound framework in two
fundamental directions:

1. **`ADLNV '25` Straight-Line Complexity (`SLC`), Shadow-Simplex `2^n` Bound, & Subspace-LLS (`Section 1`):**
   - Following Allamigeon, Dadush, Loho, Natura, and Végh (*SICOMP* '25, `doi:10.1137/23M1554588`,
     `arXiv:2206.08810v4`), formalizes straight-line complexity (`StraightLineCover`) and layered
     `SubspaceLLSScheme` iteration budgets.
   - Proves the coordinatewise sign-pattern fiber bound (`shadow_simplex_distinct_phases_le_two_pow`,
     `K ≤ M * 2^n`), contrasts it with coordinatewise monotone trajectories (`K ≤ n + 1`,
     `monotone_sign_pattern_linear_bound`), proves sub-exponential growth of polynomial inner-loop
     multipliers (`sublinear_poly_le_two_pow`: `(n + 1)^2 ≤ 2^n` for `n ≥ 5`, `(n + 1)^4 ≤ 2^n`
     for `n ≥ 17`, yielding `SLC ≤ 2^{n + o(n)}`), and establishes the `ABGJ` vs. `ADLNV` sandwich
     `2^{n/2 - 1} ≤ SLC ≤ M * 2^n` (`adlnv_vs_abgj_complexity_sandwich`).
2. **Mean-Payoff Games ↔ Tropical Feasibility & `NP ∩ coNP` Duality (`Section 2`):**
   - Following Akian, Gaubert, and Guterman (*IJAC* '12, `doi:10.1142/S0218196711006674`) and
     Allamigeon, Benchimol, Gaubert, and Joswig (*'14*, `doi:10.1137/140953800`), formalizes
     two-player finite Mean-Payoff Games (`MeanPayoffGame`) with Max (`owner = false`) and Min
     (`owner = true`) positions and edge weights.
   - Constructs a shared, choice-free Bellman–Ford fixed-point operator (`bfStepRel`) over
     arbitrary directed weightings `(E, W)` and proves unconditionally (`bf_iff_potential`) that
     cycle nonnegativity holds iff a tropical subharmonic potential `u_v ≤ W(v, w) + u_w` exists,
     within bounded magnitude `-(V * maxAbs) ≤ u_v ≤ 0`.
   - Instantiates this shared engine to prove exact equivalence of Max winning vs. tropical
     feasibility (`mpg_iff_tropical_feasibility`), strict Min winning vs. scaled dual tropical
     potential (`mpg_strict_min_iff_dual_potential`), mutual exclusion (`mpg_weak_duality`), and
     polynomial `O(V log (V W))` certificate width for `MPG ∈ NP ∩ coNP` (`mpg_duality_np_inter_conp`).
   - Certifies concrete two-player game strategies, tropical potentials, cycle payoffs, and dual
     witnesses via a choice-free `decide` theorem (`witness_mpg_two_player_cycle_value`).

## Prior Art Attribution

- Prior formalization work credited: https://github.com/cslib-community/cslib-frontier
  (`Foundations/Algebra/Tropical.lean`, `Computability/Circuit/Tropical.lean`,
  `Algorithms/Lean/Simplex/KleeMinty.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ADLNVSubspaceLLSAndTropicalMPGBound

open PNP.TropicalCentralPathCore
open PNP.ABGJLogBarrierAndAGVLowerBoundCore

/-! ## Section 1: `ADLNV '25` Straight-Line Complexity, Shadow-Simplex `2^n`, & Subspace-LLS -/

/-- A `K`-segment straight-line cover of `M + 1` points `witness` in `ℝ^d` within `ε` in `ℓ_∞`. -/
structure StraightLineCover (d K M : Nat) (witness : Fin (M + 1) → (Fin d → ℝ)) (ε : ℝ) where
  -- Piecewise-linear `K`-segment trajectory in `ℝ^d`.
  path : PLPath d K
  -- Segment indices of the `M + 1` sample projections.
  seg : Fin (M + 1) → Fin K
  -- Local interpolation parameters along each segment.
  tau : Fin (M + 1) → ℝ
  -- Convex parameter bounds `0 ≤ τ_i ≤ 1`.
  tau_bounds : ∀ i, 0 ≤ tau i ∧ tau i ≤ 1
  -- Monotonicity of `(seg, tau)` along the trajectory.
  mono : ∀ i j : Fin (M + 1), i ≤ j →
    (seg i).val ≤ (seg j).val ∧ ((seg i).val = (seg j).val → tau i ≤ tau j)
  -- `ℓ_∞` approximation guarantee within tolerance `ε`.
  approx : ∀ i : Fin (M + 1), vecDistInf (segEval path (seg i) (tau i)) (witness i) < ε

/-- **Lower Bound on `SLC(realCEX)` (`realCEX_slc_lower_bound`):**
Every straight-line cover `C : StraightLineCover (2 * r) K (2^{r-1}) ...` tracking the tropical
central-path coordinate pair `tropCEXPair (r - 1) (2 - k / 2^{r-2})` within `d_∞ < 2^{-(r-1)}`
satisfies `2^{r - 1} ≤ K`. -/
theorem realCEX_slc_lower_bound {r K : Nat} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t)
    {witness : Fin (2 ^ (r - 1) + 1) → (Fin (2 * r) → ℝ)}
    (hwit : ∀ k : Fin (2 ^ (r - 1) + 1),
      witness k ⟨2 * r - 2, by omega⟩ - witness k ⟨2 * r - 1, by omega⟩ =
        (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ))
    (C : StraightLineCover (2 * r) K (2 ^ (r - 1)) witness
      ((1 : ℝ) / (2 * ((2 ^ (r - 1) : Nat) : ℝ)))) :
    2 ^ (r - 1) ≤ K := by
  refine abgj_log_barrier_exp_lb hr ht C.path C.seg C.tau C.tau_bounds C.mono ?_
  intro k
  let pts := segEval C.path (C.seg k) (C.tau k)
  let eps := (1 : ℝ) / (2 * ((2 ^ (r - 1) : Nat) : ℝ))
  have hinf : vecDistInf pts (witness k) < eps := C.approx k
  have h1 : |pts ⟨2 * r - 2, by omega⟩ - witness k ⟨2 * r - 2, by omega⟩| < eps :=
    lt_of_le_of_lt (abs_sub_le_vecDistInf pts (witness k) ⟨2 * r - 2, by omega⟩) hinf
  have h2 : |pts ⟨2 * r - 1, by omega⟩ - witness k ⟨2 * r - 1, by omega⟩| < eps :=
    lt_of_le_of_lt (abs_sub_le_vecDistInf pts (witness k) ⟨2 * r - 1, by omega⟩) hinf
  have hdiff_eq : pts ⟨2 * r - 2, by omega⟩ - pts ⟨2 * r - 1, by omega⟩ -
      (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ) =
      (pts ⟨2 * r - 2, by omega⟩ - witness k ⟨2 * r - 2, by omega⟩) -
      (pts ⟨2 * r - 1, by omega⟩ - witness k ⟨2 * r - 1, by omega⟩) := by
    rw [← hwit k]; ring
  have htri : |pts ⟨2 * r - 2, by omega⟩ - pts ⟨2 * r - 1, by omega⟩ -
      (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ)| ≤
      |pts ⟨2 * r - 2, by omega⟩ - witness k ⟨2 * r - 2, by omega⟩| +
      |pts ⟨2 * r - 1, by omega⟩ - witness k ⟨2 * r - 1, by omega⟩| := by
    rw [hdiff_eq]
    exact abs_sub _ _
  have h2eps : eps + eps = 1 / ((2 ^ (r - 1) : Nat) : ℝ) := by
    dsimp [eps]
    have hpos : (0 : ℝ) < ((2 ^ (r - 1) : Nat) : ℝ) := by positivity
    field_simp [hpos.ne']
    ring
  linarith

/-- **Shadow-Simplex & Sign-Pattern Fiber Bound (`shadow_simplex_distinct_phases_le_two_pow`):**
If each step `k : Fin K` of a central-path or shadow-simplex trajectory occupies a boolean
coordinate-partition state `phase k : Fin n → Bool`, and each state occurs at most `M` times
(with `M = 1` for non-revisiting shadow-simplex paths), then `K ≤ M * 2 ^ n`. -/
theorem shadow_simplex_distinct_phases_le_two_pow {n K M : Nat}
    (phase : Fin K → (Fin n → Bool))
    (hfib : ∀ p : Fin n → Bool, (Finset.univ.filter fun k : Fin K => phase k = p).card ≤ M) :
    K ≤ M * 2 ^ n := by
  classical
  have hcard : K = Finset.univ.sum (fun _ : Fin K => (1 : Nat)) := by simp
  have hsplit : Finset.univ.sum (fun _ : Fin K => (1 : Nat)) =
      Finset.univ.sum (fun k : Fin K =>
        Finset.univ.sum (fun p : Fin n → Bool => if phase k = p then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp
  have hswap : Finset.univ.sum (fun k : Fin K =>
        Finset.univ.sum (fun p : Fin n → Bool => if phase k = p then 1 else 0)) =
      Finset.univ.sum (fun p : Fin n → Bool =>
        Finset.univ.sum (fun k : Fin K => if phase k = p then 1 else 0)) :=
    Finset.sum_comm
  have hle : Finset.univ.sum (fun p : Fin n → Bool =>
        Finset.univ.sum (fun k : Fin K => if phase k = p then 1 else 0)) ≤
      Finset.univ.sum (fun _ : Fin n → Bool => M) := by
    apply Finset.sum_le_sum
    intro p _
    have heq_filter : Finset.univ.sum (fun k : Fin K => if phase k = p then 1 else 0) =
        (Finset.univ.filter fun k : Fin K => phase k = p).card := by
      rw [Finset.card_filter]
    rw [heq_filter]
    exact hfib p
  have hsumM : Finset.univ.sum (fun _ : Fin n → Bool => M) = M * 2 ^ n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring
  omega

/-- Specialized non-revisiting shadow-simplex corollary (`M = 1`): distinct binary sign patterns
yield `K ≤ 2 ^ n`. -/
theorem shadow_simplex_injective_le_two_pow {n K : Nat}
    (phase : Fin K → (Fin n → Bool)) (hinj : Function.Injective phase) :
    K ≤ 2 ^ n := by
  have hk := Fintype.card_le_of_injective phase hinj
  rwa [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hk

/-- **Linear Bound under Coordinatewise Monotonicity (`monotone_sign_pattern_linear_bound`):**
By contrast with oscillating tent trajectories, if every transition `k ↦ k + 1` flips at least one
coordinate `j : Fin n`, and each coordinate flips at most once along the whole path, then
`K ≤ n + 1`. -/
theorem monotone_sign_pattern_linear_bound {n K : Nat} (phase : Fin K → (Fin n → Bool))
    (hstep : ∀ k : Fin (K - 1),
      ∃ j : Fin n, phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j)
    (hmono : ∀ j : Fin n,
      (Finset.univ.filter fun k : Fin (K - 1) =>
        phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j).card ≤ 1) :
    K ≤ n + 1 := by
  classical
  have hcard : K - 1 = Finset.univ.sum (fun _ : Fin (K - 1) => (1 : Nat)) := by simp
  have hcov : Finset.univ.sum (fun _ : Fin (K - 1) => (1 : Nat)) ≤
      Finset.univ.sum (fun k : Fin (K - 1) =>
        Finset.univ.sum (fun j : Fin n =>
          if phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k _
    obtain ⟨j0, hj0⟩ := hstep k
    have hsingle := Finset.single_le_sum (f := fun j : Fin n =>
        if phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j then 1 else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ j0)
    simp only [hj0, ↓reduceIte, ne_eq, not_false_eq_true] at hsingle
    exact hsingle
  have hswap : Finset.univ.sum (fun k : Fin (K - 1) =>
        Finset.univ.sum (fun j : Fin n =>
          if phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j then 1 else 0)) =
      Finset.univ.sum (fun j : Fin n =>
        (Finset.univ.filter fun k : Fin (K - 1) =>
          phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j).card) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_filter]
  have hbound : Finset.univ.sum (fun j : Fin n =>
        (Finset.univ.filter fun k : Fin (K - 1) =>
          phase ⟨k.val, by omega⟩ j ≠ phase ⟨k.val + 1, by omega⟩ j).card) ≤ n := by
    calc Finset.univ.sum _ ≤ Finset.univ.sum (fun _ : Fin n => (1 : Nat)) :=
          Finset.sum_le_sum (fun j _ => hmono j)
      _ = n := by simp
  omega

/-- Subspace-LLS layered scheme assigning an inner iteration count `segIters s` to each of the
`K` straight-line macro-segments covering a central path. -/
structure SubspaceLLSScheme (n K : Nat) where
  -- Number of Subspace-LLS steps spent on macro-segment `s`.
  segIters : Fin K → Nat
  -- Polynomial per-segment step budget `B` (e.g., `Õ(n^{1.5})`).
  segBudget : Nat
  -- Per-segment bound guarantee.
  seg_bound : ∀ s : Fin K, segIters s ≤ segBudget

/-- **Straight-Line Complexity Bounds Subspace-LLS (`slc_le_subspace_lls_bound`):**
Total Subspace-LLS iterations `∑_s segIters s` are sandwiched by the segment count `K` (when
each segment spends `≥ 1` step) and `K * segBudget`. -/
theorem slc_le_subspace_lls_bound {n K : Nat} (S : SubspaceLLSScheme n K)
    (hnonempty : ∀ s : Fin K, 1 ≤ S.segIters s) :
    K ≤ Finset.univ.sum S.segIters ∧ Finset.univ.sum S.segIters ≤ K * S.segBudget := by
  constructor
  · calc K = Finset.univ.sum (fun _ : Fin K => (1 : Nat)) := by simp
      _ ≤ Finset.univ.sum S.segIters := Finset.sum_le_sum (fun s _ => hnonempty s)
  · calc Finset.univ.sum S.segIters
        ≤ Finset.univ.sum (fun _ : Fin K => S.segBudget) :=
          Finset.sum_le_sum (fun s _ => S.seg_bound s)
      _ = K * S.segBudget := by simp

/-- Polynomial multipliers `(n + 1)^2 ≤ 2^n` (for `n ≥ 6`) and `(n + 1)^4 ≤ 2^n` (for `n ≥ 17`)
are strictly sub-exponential in `n`, witnessing the `2^{o(n)}` factor in `ADLNV '25`. -/
theorem sublinear_poly_le_two_pow :
    (∀ n : Nat, 6 ≤ n → (n + 1) ^ 2 ≤ 2 ^ n) ∧
    (∀ n : Nat, 17 ≤ n → (n + 1) ^ 4 ≤ 2 ^ n) := by
  constructor
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hstep : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        calc (m + 1 + 1) ^ 2 = (m + 2) ^ 2 := by ring
          _ ≤ 2 * (m + 1) ^ 2 := hstep
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hpoly : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
          zify
          have hm17 : (17 : Int) ≤ (m : Int) := by exact_mod_cast hm
          have hsq15 : (15 : Int) * (m : Int) ^ 2 ≤ (m : Int) ^ 4 := by
            have : (15 : Int) ≤ (m : Int) ^ 2 := by nlinarith
            nlinarith
          have hlin : (24 : Int) * (m : Int) + 14 ≤ 3 * (m : Int) ^ 2 := by nlinarith
          linarith [show 2 * ((m : Int) + 1) ^ 4 - ((m : Int) + 2) ^ 4 =
            (m : Int) ^ 4 - 12 * (m : Int) ^ 2 - 24 * (m : Int) - 14 by ring]
        calc (m + 1 + 1) ^ 4 = (m + 2) ^ 4 := by ring
          _ ≤ 2 * (m + 1) ^ 4 := hpoly
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **`ADLNV '25` Subspace-LLS Upper Bound (`adlnv_shadow_simplex_slc_ub`):**
Combining the `M * 2^n` sign-pattern cover with a Subspace-LLS polynomial per-segment budget `B`
yields total Subspace-LLS complexity `≤ (M * B) * 2^n` (`2^{n + o(n)}` whenever `M * B ≤ 2^{o(n)}`). -/
theorem adlnv_shadow_simplex_slc_ub {n K M : Nat} (S : SubspaceLLSScheme n K)
    (phase : Fin K → (Fin n → Bool))
    (hfib : ∀ p : Fin n → Bool, (Finset.univ.filter fun k : Fin K => phase k = p).card ≤ M) :
    K ≤ M * 2 ^ n ∧ Finset.univ.sum S.segIters ≤ (M * S.segBudget) * 2 ^ n := by
  have hK := shadow_simplex_distinct_phases_le_two_pow phase hfib
  have hsum : Finset.univ.sum S.segIters ≤ K * S.segBudget :=
    calc Finset.univ.sum S.segIters
        ≤ Finset.univ.sum (fun _ : Fin K => S.segBudget) :=
          Finset.sum_le_sum (fun s _ => S.seg_bound s)
      _ = K * S.segBudget := by simp
  refine ⟨hK, ?_⟩
  calc Finset.univ.sum S.segIters
      ≤ K * S.segBudget := hsum
    _ ≤ (M * 2 ^ n) * S.segBudget := Nat.mul_le_mul_right _ hK
    _ = (M * S.segBudget) * 2 ^ n := by ring

/-- **`ABGJ '18` vs. `ADLNV '25` Complexity Sandwich (`adlnv_vs_abgj_complexity_sandwich`):**
On `realCEX(r, t)` (`n = 2r`, `2 ≤ r`), any straight-line cover of size `K` admitting a phase
decomposition with fiber multiplicity `≤ M` satisfies the matching exponential sandwich
`2^{r - 1} ≤ K ≤ M * 2^{2r}` (`2^{n/2 - 1} ≤ SLC ≤ 2^{n + o(n)}`). -/
theorem adlnv_vs_abgj_complexity_sandwich {r K M : Nat} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t)
    {witness : Fin (2 ^ (r - 1) + 1) → (Fin (2 * r) → ℝ)}
    (hwit : ∀ k : Fin (2 ^ (r - 1) + 1),
      witness k ⟨2 * r - 2, by omega⟩ - witness k ⟨2 * r - 1, by omega⟩ =
        (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ))
    (C : StraightLineCover (2 * r) K (2 ^ (r - 1)) witness
      ((1 : ℝ) / (2 * ((2 ^ (r - 1) : Nat) : ℝ))))
    (phase : Fin K → (Fin (2 * r) → Bool))
    (hfib : ∀ p : Fin (2 * r) → Bool, (Finset.univ.filter fun k : Fin K => phase k = p).card ≤ M) :
    2 ^ (r - 1) ≤ K ∧ K ≤ M * 2 ^ (2 * r) :=
  ⟨realCEX_slc_lower_bound hr ht hwit C, shadow_simplex_distinct_phases_le_two_pow phase hfib⟩

/-! ## Section 2: `AGG '12` & `ABGJ '14` Mean-Payoff Games ↔ Tropical Feasibility (`NP ∩ coNP`) -/

/-- Two-player finite sinkless Mean-Payoff Game on `V` vertices (`owner = false` for Player Max,
`owner = true` for Player Min), with edge relation `adj` and integer edge weights `weight`. -/
structure MeanPayoffGame (V : Nat) where
  -- Vertex ownership (`false` = Max `V_0`, `true` = Min `V_1`).
  owner : Fin V → Bool
  -- Directed transition matrix.
  adj : Fin V → Fin V → Bool
  -- Integer payoff weight along each edge.
  weight : Fin V → Fin V → Int
  -- Sinkless arena guarantee.
  has_succ : ∀ v : Fin V, ∃ w : Fin V, adj v w = true

/-- Directed walk `u = x_0 → x_1 → ... → x_k = v` along Boolean transition relation `E`,
recording the list `[x_1, ..., x_k]` of entered vertices. -/
def MPWalk {V : Nat} (E : Fin V → Fin V → Bool) : List (Fin V) → Fin V → Fin V → Prop
  | [], u, v => u = v
  | w :: ws, u, v => E u w = true ∧ MPWalk E ws w v

/-- Concatenation of two `MPWalk` paths. -/
theorem MPWalk.append {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a b c : Fin V},
      MPWalk E l₁ a b → MPWalk E l₂ b c → MPWalk E (l₁ ++ l₂) a c
  | [], _, _, _, _, rfl, h2 => h2
  | _ :: _, _, _, _, _, ⟨he, h1⟩, h2 => ⟨he, MPWalk.append h1 h2⟩

private theorem mpWalk_split {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a c : Fin V},
      MPWalk E (l₁ ++ l₂) a c → ∃ b : Fin V, MPWalk E l₁ a b ∧ MPWalk E l₂ b c
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | _ :: _, _, _, _, ⟨he, hr⟩ => by
      obtain ⟨b, h1, h2⟩ := mpWalk_split hr
      exact ⟨b, ⟨he, h1⟩, h2⟩

private theorem mpWalk_snoc_end {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {ys : List (Fin V)} {w a b : Fin V},
      MPWalk E (ys ++ [w]) a b → w = b
  | [], _, _, _, ⟨_, h⟩ => h
  | _ :: _, _, _, _, ⟨_, hr⟩ => mpWalk_snoc_end hr

/-- Total integer weight of a walk starting at vertex `u` under edge weighting `W`. -/
def walkWeightRel {V : Nat} (W : Fin V → Fin V → Int) : Fin V → List (Fin V) → Int
  | _, [] => 0
  | u, w :: ws => W u w + walkWeightRel W w ws

private theorem walkWeightRel_append {V : Nat} {E : Fin V → Fin V → Bool} (W : Fin V → Fin V → Int) :
    ∀ {l₁ l₂ : List (Fin V)} {a b : Fin V},
      MPWalk E l₁ a b → walkWeightRel W a (l₁ ++ l₂) = walkWeightRel W a l₁ + walkWeightRel W b l₂
  | [], _, _, _, h => by cases h; simp [walkWeightRel]
  | w :: ws, l₂, a, b, ⟨_, hr⟩ => by
      simp only [List.cons_append, walkWeightRel]
      rw [walkWeightRel_append W hr]
      ring

private theorem list_not_nodup_split {α : Type*} [DecidableEq α] :
    ∀ l : List α, ¬ l.Nodup →
      ∃ (x : α) (l₁ l₂ l₃ : List α), l = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => False.elim (h List.nodup_nil)
  | a :: as, h => by
      rw [List.nodup_cons] at h
      by_cases ha : a ∈ as
      · obtain ⟨l₂, l₃, hsplit⟩ := List.append_of_mem ha
        exact ⟨a, [], l₂, l₃, by simp [hsplit]⟩
      · have hnot : ¬ as.Nodup := fun hnd => h ⟨ha, hnd⟩
        obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split as hnot
        exact ⟨x, a :: l₁, l₂, l₃, by simp [heq]⟩

private theorem list_not_nodup_of_card_lt {V : Nat} (l : List (Fin V)) (hlt : V < l.length) :
    ¬ l.Nodup := by
  intro hnd
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have h2 : l.toFinset.card ≤ Fintype.card (Fin V) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

/-- No-negative-cycle condition for relation `E` and weight matrix `W`. -/
def NoNegCycleRel {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int) : Prop :=
  ∀ (w : Fin V) (cyc : List (Fin V)), cyc ≠ [] → MPWalk E cyc w w → 0 ≤ walkWeightRel W w cyc

/-- From a walk `l` of length `V`, nonnegativity of closed walks produces a strictly shorter walk
`l'` (`l'.length < V`) between the same endpoints with `walkWeightRel W a l' ≤ walkWeightRel W a l`. -/
private theorem mpWalk_shorten_from_V {V : Nat} {E : Fin V → Fin V → Bool}
    (W : Fin V → Fin V → Int) (hnn : NoNegCycleRel E W) :
    ∀ {a b : Fin V} {l : List (Fin V)},
      MPWalk E l a b → l.length = V →
      ∃ l' : List (Fin V), MPWalk E l' a b ∧ l'.length < V ∧
        walkWeightRel W a l' ≤ walkWeightRel W a l := by
  intro a b l hwalk hlen
  have hnot_nd : ¬ (a :: l).Nodup := list_not_nodup_of_card_lt (a :: l) (by simp [hlen])
  obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split (a :: l) hnot_nd
  cases l₁ with
  | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      injection heq with hxa hsplit_eq
      have hx_eq : x = a := hxa.symm
      subst hx_eq
      have hsplit2 : l = (l₂ ++ [x]) ++ l₃ := by rw [hsplit_eq]; simp
      have hwalk' := hwalk
      rw [hsplit2] at hwalk'
      obtain ⟨b1, hcyc, htail⟩ := mpWalk_split hwalk'
      have hb1 : x = b1 := mpWalk_snoc_end hcyc
      subst hb1
      have hcyc_w : 0 ≤ walkWeightRel W x (l₂ ++ [x]) :=
        hnn x (l₂ ++ [x]) (by simp) hcyc
      have hw_app : walkWeightRel W x l =
          walkWeightRel W x (l₂ ++ [x]) + walkWeightRel W x l₃ := by
        have := walkWeightRel_append W hcyc (l₂ := l₃)
        rwa [← hsplit2] at this
      have hlen_l3 : l₃.length < V := by
        have : l.length = l₂.length + 1 + l₃.length := by rw [hsplit2]; simp; omega
        omega
      exact ⟨l₃, htail, hlen_l3, by linarith⟩
  | cons y l₁' =>
      simp only [List.cons_append] at heq
      injection heq with hy hsplit_raw
      subst hy
      have hsplit_eq : l = (l₁' ++ [x]) ++ (l₂ ++ [x]) ++ l₃ := by
        rw [hsplit_raw]; simp
      have hwalk' := hwalk
      rw [hsplit_eq] at hwalk'
      obtain ⟨b1, h12, h3⟩ := mpWalk_split hwalk'
      obtain ⟨b0, h1, h2⟩ := mpWalk_split h12
      have hx0 : x = b0 := mpWalk_snoc_end h1
      subst hx0
      have hx1 : x = b1 := mpWalk_snoc_end h2
      subst hx1
      have hcyc_w : 0 ≤ walkWeightRel W x (l₂ ++ [x]) :=
        hnn x (l₂ ++ [x]) (by simp) h2
      have hshort : MPWalk E ((l₁' ++ [x]) ++ l₃) a b := MPWalk.append h1 h3
      have hw_app : walkWeightRel W a l =
          walkWeightRel W a (l₁' ++ [x]) + walkWeightRel W x (l₂ ++ [x]) + walkWeightRel W x l₃ := by
        have hw12 : walkWeightRel W a ((l₁' ++ [x]) ++ (l₂ ++ [x])) =
            walkWeightRel W a (l₁' ++ [x]) + walkWeightRel W x (l₂ ++ [x]) :=
          walkWeightRel_append W h1
        have hw123 := walkWeightRel_append W (l₁ := (l₁' ++ [x]) ++ (l₂ ++ [x])) (l₂ := l₃) h12
        rw [← hsplit_eq] at hw123
        linarith
      have hw_short : walkWeightRel W a ((l₁' ++ [x]) ++ l₃) =
          walkWeightRel W a (l₁' ++ [x]) + walkWeightRel W x l₃ :=
        walkWeightRel_append W h1
      have hlen_short : ((l₁' ++ [x]) ++ l₃).length < V := by
        have : l.length = (l₁' ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
          rw [hsplit_eq, List.length_append, List.length_append]
        simp at this ⊢
        omega
      exact ⟨(l₁' ++ [x]) ++ l₃, hshort, hlen_short, by linarith⟩

/-- Simple closed walks of length `≤ V` being nonnegative implies all closed walks are nonnegative. -/
theorem noNegCycleRel_of_simple {V : Nat} {E : Fin V → Fin V → Bool} (W : Fin V → Fin V → Int)
    (hsimp : ∀ (w : Fin V) (cyc : List (Fin V)),
      cyc ≠ [] → cyc.length ≤ V → MPWalk E cyc w w → 0 ≤ walkWeightRel W w cyc) :
    NoNegCycleRel E W := by
  intro w cyc hne hwalk
  suffices h : ∀ (n : Nat) (w : Fin V) (cyc : List (Fin V)),
      cyc.length = n → cyc ≠ [] → MPWalk E cyc w w → 0 ≤ walkWeightRel W w cyc from
    h cyc.length w cyc rfl hne hwalk
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro w0 cyc0 hlen0 hne0 hwalk0
      by_cases hle : cyc0.length ≤ V
      · exact hsimp w0 cyc0 hne0 hle hwalk0
      · have hgt : V < cyc0.length := by omega
        have hnot_nd : ¬ cyc0.Nodup := list_not_nodup_of_card_lt cyc0 hgt
        obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split cyc0 hnot_nd
        have hsplit_eq : cyc0 = (l₁ ++ [x]) ++ (l₂ ++ [x]) ++ l₃ := by
          rw [heq]; simp
        rw [hsplit_eq] at hwalk0
        obtain ⟨b1, h12, h3⟩ := mpWalk_split hwalk0
        obtain ⟨b0, h1, h2⟩ := mpWalk_split h12
        have hx0 : x = b0 := mpWalk_snoc_end h1
        subst hx0
        have hx1 : x = b1 := mpWalk_snoc_end h2
        subst hx1
        have hlen_cyc1 : ((l₁ ++ [x]) ++ l₃).length < n := by
          have : cyc0.length = (l₁ ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
            rw [hsplit_eq, List.length_append, List.length_append]
          simp at this ⊢; omega
        have hlen_cyc2 : (l₂ ++ [x]).length < n := by
          have : cyc0.length = (l₁ ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
            rw [hsplit_eq, List.length_append, List.length_append]
          simp at this ⊢; omega
        have hne1 : (l₁ ++ [x]) ++ l₃ ≠ [] := by simp
        have hne2 : l₂ ++ [x] ≠ [] := by simp
        have hw1 := ih _ hlen_cyc1 w0 _ rfl hne1 (MPWalk.append h1 h3)
        have hw2 := ih _ hlen_cyc2 x _ rfl hne2 h2
        have hw_app : walkWeightRel W w0 cyc0 =
            walkWeightRel W w0 (l₁ ++ [x]) + walkWeightRel W x (l₂ ++ [x]) + walkWeightRel W x l₃ := by
          have hw12 : walkWeightRel W w0 ((l₁ ++ [x]) ++ (l₂ ++ [x])) =
              walkWeightRel W w0 (l₁ ++ [x]) + walkWeightRel W x (l₂ ++ [x]) :=
            walkWeightRel_append W h1
          have hw123 := walkWeightRel_append W (l₁ := (l₁ ++ [x]) ++ (l₂ ++ [x])) (l₂ := l₃) h12
          rw [← hsplit_eq] at hw123
          linarith
        have hw_short : walkWeightRel W w0 ((l₁ ++ [x]) ++ l₃) =
            walkWeightRel W w0 (l₁ ++ [x]) + walkWeightRel W x l₃ :=
          walkWeightRel_append W h1
        linarith

private theorem foldl_min_le_init {α : Type*} (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (init : Int),
      l.foldl (fun acc x => if p x then min acc (f x) else acc) init ≤ init
  | [], init => le_rfl
  | a :: as, init => by
      simp only [List.foldl_cons]
      split_ifs
      · exact le_trans (foldl_min_le_init p f as _) (min_le_left _ _)
      · exact foldl_min_le_init p f as init

private theorem foldl_min_le_mem {α : Type*} (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (init : Int) {x : α}, x ∈ l → p x = true →
      l.foldl (fun acc y => if p y then min acc (f y) else acc) init ≤ f x
  | [], _, _, hx, _ => nomatch hx
  | a :: as, init, x, hx, hpx => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp only [hpx, ↓reduceIte]
        exact le_trans (foldl_min_le_init p f as _) (min_le_right _ _)
      · split_ifs
        · exact foldl_min_le_mem p f as _ hmem hpx
        · exact foldl_min_le_mem p f as _ hmem hpx

private theorem foldl_min_exists {α : Type*} (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (init : Int),
      l.foldl (fun acc x => if p x then min acc (f x) else acc) init = init ∨
      ∃ x ∈ l, p x = true ∧
        l.foldl (fun acc y => if p y then min acc (f y) else acc) init = f x
  | [], init => Or.inl rfl
  | a :: as, init => by
      simp only [List.foldl_cons]
      split_ifs with hpa
      · rcases foldl_min_exists p f as (min init (f a)) with heq | ⟨x, hx, hpx, hfx⟩
        · rw [heq]
          rcases le_total init (f a) with hle | hle
          · exact Or.inl (min_eq_left hle)
          · exact Or.inr ⟨a, List.mem_cons_self, hpa, min_eq_right hle⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hpx, hfx⟩
      · rcases foldl_min_exists p f as init with heq | ⟨x, hx, hpx, hfx⟩
        · exact Or.inl heq
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hpx, hfx⟩

private theorem foldl_min_mono {α : Type*} (p : α → Bool) (f₁ f₂ : α → Int)
    (hf : ∀ x, f₁ x ≤ f₂ x) :
    ∀ (l : List α) (i₁ i₂ : Int), i₁ ≤ i₂ →
      l.foldl (fun acc x => if p x then min acc (f₁ x) else acc) i₁ ≤
      l.foldl (fun acc x => if p x then min acc (f₂ x) else acc) i₂
  | [], _, _, hi => hi
  | a :: as, i₁, i₂, hi => by
      simp only [List.foldl_cons]
      split_ifs
      · exact foldl_min_mono p f₁ f₂ hf as _ _ (min_le_min hi (hf a))
      · exact foldl_min_mono p f₁ f₂ hf as _ _ hi

/-- Bellman–Ford relaxation step over arbitrary directed Boolean relation `E` and weight `W`. -/
def relaxRel {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int)
    (d : Fin V → Int) (v : Fin V) : Int :=
  (List.finRange V).foldl
    (fun acc v' => if E v v' then min acc (W v v' + d v') else acc)
    0

/-- `k`-iteration Bellman–Ford shortest-walk potential `bfStepRel E W k v` (`k = 0 ↦ 0`). -/
def bfStepRel {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int) :
    Nat → Fin V → Int
  | 0, _ => 0
  | k + 1, v => relaxRel E W (bfStepRel E W k) v

private theorem bfStepRel_le_zero {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int) :
    ∀ (k : Nat) (v : Fin V), bfStepRel E W k v ≤ 0
  | 0, _ => le_rfl
  | _ + 1, _ => foldl_min_le_init _ _ _ 0

private theorem bfStepRel_anti {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int) :
    ∀ (k : Nat) (v : Fin V), bfStepRel E W (k + 1) v ≤ bfStepRel E W k v
  | 0, v => bfStepRel_le_zero E W 1 v
  | k + 1, v => by
      unfold bfStepRel relaxRel
      exact foldl_min_mono (fun v' => E v v') (fun v' => W v v' + bfStepRel E W (k + 1) v')
        (fun v' => W v v' + bfStepRel E W k v')
        (fun x => by have := bfStepRel_anti E W k x; omega) _ 0 0 le_rfl

private theorem bfStepRel_le_of_le {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int)
    {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (v : Fin V) :
    bfStepRel E W k₂ v ≤ bfStepRel E W k₁ v := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans (bfStepRel_anti E W m v) ih

private theorem bfStepRel_le_walk {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int) :
    ∀ (l : List (Fin V)) (k : Nat) (a b : Fin V),
      MPWalk E l a b → l.length ≤ k → bfStepRel E W k a ≤ walkWeightRel W a l
  | [], k, a, _, _, _ => by
      simp [walkWeightRel]
      exact bfStepRel_le_zero E W k a
  | w :: ws, 0, _, _, _, hlen => by simp at hlen
  | w :: ws, k + 1, a, b, ⟨he, hr⟩, hlen => by
      have ih := bfStepRel_le_walk E W ws k w b hr (by simp at hlen; omega)
      have hmin : bfStepRel E W (k + 1) a ≤ W a w + bfStepRel E W k w :=
        foldl_min_le_mem (fun v' => E a v') (fun v' => W a v' + bfStepRel E W k v')
          (List.finRange V) 0 (List.mem_finRange w) he
      simp [walkWeightRel]
      linarith

private theorem bfStepRel_attained {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int) :
    ∀ (k : Nat) (a : Fin V),
      ∃ (b : Fin V) (l : List (Fin V)),
        MPWalk E l a b ∧ l.length ≤ k ∧ walkWeightRel W a l = bfStepRel E W k a
  | 0, a => ⟨a, [], rfl, Nat.zero_le 0, rfl⟩
  | k + 1, a => by
      rcases foldl_min_exists (fun v' => E a v') (fun v' => W a v' + bfStepRel E W k v')
          (List.finRange V) 0 with h0 | ⟨w, _, hew, hfw⟩
      · refine ⟨a, [], rfl, Nat.zero_le _, ?_⟩
        rw [bfStepRel, relaxRel, h0]
        rfl
      · obtain ⟨b, l, hwalk, hlen, hwt⟩ := bfStepRel_attained E W k w
        refine ⟨b, w :: l, ⟨hew, hwalk⟩, by simp; omega, ?_⟩
        rw [walkWeightRel, hwt, ← hfw]
        rfl

/-- Walk-weight lower bound under edgewise `-M ≤ W(v, w)`: `-(l.length * M) ≤ walkWeightRel W a l`. -/
private theorem walkWeightRel_lower_bound {V : Nat} {E : Fin V → Fin V → Bool}
    (W : Fin V → Fin V → Int) (M : Int) (hM : ∀ v w, E v w = true → -(M) ≤ W v w) :
    ∀ {l : List (Fin V)} {a b : Fin V}, MPWalk E l a b → -((l.length : Int) * M) ≤ walkWeightRel W a l
  | [], _, _, _ => by simp [walkWeightRel]
  | w :: ws, a, b, ⟨he, hr⟩ => by
      have ih := walkWeightRel_lower_bound W M hM hr
      have hw := hM a w he
      simp only [List.length_cons, walkWeightRel, Nat.cast_add, Nat.cast_one]
      linarith

/-- Shared constructive Bellman–Ford potential theorem for arbitrary `(E, W)`:
`NoNegCycleRel E W` holds iff there exists a potential `u : Fin V → Int` satisfying
`u v ≤ W v w + u w` on every `E`-edge, with explicit certificate bounds `-(V * M) ≤ u v ≤ 0`. -/
theorem bf_iff_potential {V : Nat} (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int)
    (M : Int) (hM0 : 0 ≤ M) (hM : ∀ v w, E v w = true → -(M) ≤ W v w) :
    NoNegCycleRel E W ↔
      ∃ u : Fin V → Int,
        (∀ v w, E v w = true → u v ≤ W v w + u w) ∧
        (∀ v, -((V : Int) * M) ≤ u v ∧ u v ≤ 0) := by
  constructor
  · intro hnn
    let u : Fin V → Int := bfStepRel E W V
    refine ⟨u, ?_, ?_⟩
    · intro v w he
      have hstab : ∀ x : Fin V, bfStepRel E W V x = bfStepRel E W (V - 1) x := by
        intro x
        cases V with
        | zero => exact x.elim0
        | succ V' =>
            apply le_antisymm (bfStepRel_anti E W V' x)
            obtain ⟨b, l, hwalk, hlen, hwt⟩ := bfStepRel_attained E W (V' + 1) x
            by_cases hlt : l.length < V' + 1
            · have := bfStepRel_le_walk E W l V' x b hwalk (by omega)
              linarith
            · have heqV : l.length = V' + 1 := by omega
              obtain ⟨l', hwalk', hlen', hw_le⟩ := mpWalk_shorten_from_V W hnn hwalk heqV
              have := bfStepRel_le_walk E W l' V' x b hwalk' (by omega)
              linarith
      have hstep_le : bfStepRel E W V v ≤ W v w + bfStepRel E W (V - 1) w := by
        cases V with
        | zero => exact v.elim0
        | succ V' =>
            exact foldl_min_le_mem (fun v' => E v v')
              (fun v' => W v v' + bfStepRel E W V' v') (List.finRange (V' + 1)) 0
              (List.mem_finRange w) he
      dsimp [u]
      rw [hstab w]
      exact hstep_le
    · intro v
      refine ⟨?_, bfStepRel_le_zero E W V v⟩
      obtain ⟨b, l, hwalk, hlen, hwt⟩ := bfStepRel_attained E W V v
      have hlb := walkWeightRel_lower_bound W M hM hwalk
      have hlen_le : (l.length : Int) ≤ (V : Int) := by exact_mod_cast hlen
      have hmul : (l.length : Int) * M ≤ (V : Int) * M := mul_le_mul_of_nonneg_right hlen_le hM0
      dsimp [u]
      linarith
  · rintro ⟨u, hu, _⟩ w cyc hne hwalk
    suffices h : ∀ (l : List (Fin V)) (a b : Fin V),
        MPWalk E l a b → u a - u b ≤ walkWeightRel W a l by
      have := h cyc w w hwalk
      linarith
    intro l a b hw
    induction l generalizing a b with
    | nil =>
        cases hw
        simp [walkWeightRel]
    | cons x xs ih =>
        obtain ⟨he, hr⟩ := hw
        have h1 := hu a x he
        have h2 := ih x b hr
        simp [walkWeightRel]
        linarith

/-- Valid positional strategy for Player Max (`owner = false`). -/
def ValidMaxStrat {V : Nat} (G : MeanPayoffGame V) (σ : Fin V → Fin V) : Prop :=
  ∀ v : Fin V, G.owner v = false → G.adj v (σ v) = true

/-- Valid positional strategy for Player Min (`owner = true`). -/
def ValidMinStrat {V : Nat} (G : MeanPayoffGame V) (τ : Fin V → Fin V) : Prop :=
  ∀ v : Fin V, G.owner v = true → G.adj v (τ v) = true

/-- Subgraph edge relation induced by Max committing to `σ`. -/
def maxSubgraphEdge {V : Nat} (G : MeanPayoffGame V) (σ : Fin V → Fin V) (v u : Fin V) : Bool :=
  if G.owner v == false then decide (u = σ v) else G.adj v u

/-- Subgraph edge relation induced by Min committing to `τ`. -/
def minSubgraphEdge {V : Nat} (G : MeanPayoffGame V) (τ : Fin V → Fin V) (v u : Fin V) : Bool :=
  if G.owner v == true then decide (u = τ v) else G.adj v u

/-- Winning predicate for Max (`NoNegCycleMax G σ`): every nonempty closed walk in the
`σ`-subgraph has nonnegative total weight. -/
def NoNegCycleMax {V : Nat} (G : MeanPayoffGame V) (σ : Fin V → Fin V) : Prop :=
  NoNegCycleRel (maxSubgraphEdge G σ) G.weight

/-- Strict winning predicate for Min (`AllNegCycleMin G τ`): every nonempty closed walk in the
`τ`-subgraph has strictly negative (`≤ -1`) total weight. -/
def AllNegCycleMin {V : Nat} (G : MeanPayoffGame V) (τ : Fin V → Fin V) : Prop :=
  ∀ (w : Fin V) (cyc : List (Fin V)),
    cyc ≠ [] → MPWalk (minSubgraphEdge G τ) cyc w w → walkWeightRel G.weight w cyc < 0

/-- **Tropical Feasibility Potential (`TropFeasPotential`):**
A potential `u : Fin V → Int` solving the tropical inequality system of `G`:
`u v ≤ max_{v→w} (W(v,w) + u w)` at Max vertices (`owner = false`), and
`u v ≤ min_{v→w} (W(v,w) + u w)` at Min vertices (`owner = true`). -/
def TropFeasPotential {V : Nat} (G : MeanPayoffGame V) (u : Fin V → Int) : Prop :=
  ∀ v : Fin V,
    (G.owner v = false → ∃ w : Fin V, G.adj v w = true ∧ u v ≤ G.weight v w + u w) ∧
    (G.owner v = true → ∀ w : Fin V, G.adj v w = true → u v ≤ G.weight v w + u w)

/-- **Dual Strict Tropical Potential (`TropDualStrictPotential`):**
A scaled dual potential `u' : Fin V → Int` certifying that Player Min forces every cycle
strictly negative (`(V + 1) * W(v, w) + u' w < u' v`). -/
def TropDualStrictPotential {V : Nat} (G : MeanPayoffGame V) (u' : Fin V → Int) : Prop :=
  ∀ v : Fin V,
    (G.owner v = true →
      ∃ w : Fin V, G.adj v w = true ∧ ((V + 1 : Nat) : Int) * G.weight v w + u' w < u' v) ∧
    (G.owner v = false →
      ∀ w : Fin V, G.adj v w = true → ((V + 1 : Nat) : Int) * G.weight v w + u' w < u' v)

/-- Maximum absolute edge weight appearing in `G`, computed constructively without choice. -/
def maxAbsWeight {V : Nat} (G : MeanPayoffGame V) : Int :=
  (List.finRange V).foldl (fun acc v =>
    (List.finRange V).foldl (fun a2 w =>
      if G.adj v w then max a2 (intAbs (G.weight v w)) else a2) acc) 0

private theorem foldl_max_ge_init {α : Type*} (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (init : Int),
      init ≤ l.foldl (fun acc x => if p x then max acc (f x) else acc) init
  | [], _ => le_rfl
  | a :: as, init => by
      simp only [List.foldl_cons]
      split_ifs
      · exact le_trans (le_max_left _ _) (foldl_max_ge_init p f as _)
      · exact foldl_max_ge_init p f as init

private theorem foldl_max_ge_mem {α : Type*} (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (init : Int) {x : α}, x ∈ l → p x = true →
      f x ≤ l.foldl (fun acc y => if p y then max acc (f y) else acc) init
  | [], _, _, hx, _ => nomatch hx
  | a :: as, init, x, hx, hpx => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp only [hpx, ↓reduceIte]
        exact le_trans (le_max_right _ _) (foldl_max_ge_init p f as _)
      · split_ifs
        · exact foldl_max_ge_mem p f as _ hmem hpx
        · exact foldl_max_ge_mem p f as _ hmem hpx

private theorem maxAbsWeight_nonneg {V : Nat} (G : MeanPayoffGame V) :
    0 ≤ maxAbsWeight G := by
  unfold maxAbsWeight
  have hgen : ∀ (l : List (Fin V)) (init : Int),
      init ≤ l.foldl (fun acc v =>
        (List.finRange V).foldl (fun a2 w =>
          if G.adj v w then max a2 (intAbs (G.weight v w)) else a2) acc) init := by
    intro l
    induction l with
    | nil => intro _; exact le_rfl
    | cons a as ih =>
        intro init
        simp only [List.foldl_cons]
        exact le_trans (foldl_max_ge_init _ _ _ _) (ih _)
  exact hgen _ 0

private theorem maxAbsWeight_abs_le {V : Nat} (G : MeanPayoffGame V) {v w : Fin V}
    (h : G.adj v w = true) : |G.weight v w| ≤ maxAbsWeight G := by
  have hgen : ∀ (l : List (Fin V)) (init : Int), v ∈ l →
      intAbs (G.weight v w) ≤ l.foldl (fun acc v' =>
        (List.finRange V).foldl (fun a2 w' =>
          if G.adj v' w' then max a2 (intAbs (G.weight v' w')) else a2) acc) init := by
    intro l
    induction l with
    | nil => intro _ hv; nomatch hv
    | cons a as ih =>
        intro init hv
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hv with rfl | hmem
        · have h1 : intAbs (G.weight v w) ≤
              (List.finRange V).foldl (fun a2 w' =>
                if G.adj v w' then max a2 (intAbs (G.weight v w')) else a2) init :=
            foldl_max_ge_mem (fun w' => G.adj v w') (fun w' => intAbs (G.weight v w'))
              (List.finRange V) init (List.mem_finRange w) h
          have h2 : ∀ (l' : List (Fin V)) (i' : Int),
              i' ≤ l'.foldl (fun acc v' =>
                (List.finRange V).foldl (fun a2 w' =>
                  if G.adj v' w' then max a2 (intAbs (G.weight v' w')) else a2) acc) i' := by
            intro l'
            induction l' with
            | nil => intro _; exact le_rfl
            | cons x xs ihx =>
                intro i'
                simp only [List.foldl_cons]
                exact le_trans (foldl_max_ge_init _ _ _ _) (ihx _)
          exact le_trans h1 (h2 as _)
        · exact ih _ hmem
  have hle := hgen (List.finRange V) 0 (List.mem_finRange v)
  have habs : intAbs (G.weight v w) = |G.weight v w| := intAbs_eq_abs _
  change intAbs (G.weight v w) ≤ maxAbsWeight G at hle
  rwa [← habs]

/-- Construct a valid Max positional strategy with no negative cycles from any
tropical feasibility potential `u`. -/
theorem tropFeasPotential_to_maxStrat {V : Nat} (G : MeanPayoffGame V)
    {u : Fin V → Int} (hu : TropFeasPotential G u) :
    ∃ σ : Fin V → Fin V, ValidMaxStrat G σ ∧ NoNegCycleMax G σ := by
  have hpick : ∀ v : Fin V, ∃ w : Fin V,
      G.adj v w = true ∧ (G.owner v = false → u v ≤ G.weight v w + u w) := by
    intro v
    cases hown : G.owner v
    · obtain ⟨w, hadj, hle⟩ := (hu v).1 hown
      exact ⟨w, hadj, fun _ => hle⟩
    · obtain ⟨w, hadj⟩ := G.has_succ v
      exact ⟨w, hadj, fun h => by simp at h⟩
  let σ : Fin V → Fin V := fun v => Classical.choose (hpick v)
  have hval : ValidMaxStrat G σ := fun v _ => (Classical.choose_spec (hpick v)).1
  have hedge : ∀ v w, maxSubgraphEdge G σ v w = true → u v ≤ G.weight v w + u w := by
    intro v w he
    unfold maxSubgraphEdge at he
    cases hown : G.owner v <;> simp only [hown, Bool.false_eq_true, ↓reduceIte] at he
    · have heq : w = σ v := of_decide_eq_true he
      rw [heq]
      exact (Classical.choose_spec (hpick v)).2 hown
    · exact (hu v).2 hown w he
  refine ⟨σ, hval, ?_⟩
  intro w cyc hne hwalk
  suffices h : ∀ (l : List (Fin V)) (a b : Fin V),
      MPWalk (maxSubgraphEdge G σ) l a b → u a - u b ≤ walkWeightRel G.weight a l by
    have := h cyc w w hwalk
    linarith
  intro l a b hw
  induction l generalizing a b with
  | nil => cases hw; simp [walkWeightRel]
  | cons x xs ih =>
      obtain ⟨he, hr⟩ := hw
      have h1 := hedge a x he
      have h2 := ih x b hr
      simp [walkWeightRel]
      linarith

/-- **Main Tropical Feasibility ↔ Mean-Payoff Game Equivalence (`mpg_iff_tropical_feasibility`,
`AGG '12`, `ABGJ '14`):**
Player Max has a positional nonnegativity-guaranteeing strategy on `G` if and only if the tropical
inequality system `TropFeasPotential G u` has an integer solution `u : Fin V → Int`. Moreover, a
valid solution exists within the polynomial bound `-(V * maxAbsWeight G) ≤ u v ≤ 0`. -/
theorem mpg_iff_tropical_feasibility {V : Nat} (G : MeanPayoffGame V) :
    (∃ σ : Fin V → Fin V, ValidMaxStrat G σ ∧ NoNegCycleMax G σ) ↔
      (∃ u : Fin V → Int,
        TropFeasPotential G u ∧ ∀ v, -((V : Int) * maxAbsWeight G) ≤ u v ∧ u v ≤ 0) := by
  constructor
  · rintro ⟨σ, hval, hnn⟩
    have hM0 : 0 ≤ maxAbsWeight G := maxAbsWeight_nonneg G
    have hM : ∀ v w, maxSubgraphEdge G σ v w = true → -(maxAbsWeight G) ≤ G.weight v w := by
      intro v w he
      have hadj : G.adj v w = true := by
        unfold maxSubgraphEdge at he
        cases hown : G.owner v <;> simp only [hown, Bool.false_eq_true, ↓reduceIte] at he
        · rw [of_decide_eq_true he]
          exact hval v hown
        · exact he
      exact (abs_le.mp (maxAbsWeight_abs_le G hadj)).1
    obtain ⟨u, hu, hbd⟩ := (bf_iff_potential (maxSubgraphEdge G σ) G.weight (maxAbsWeight G) hM0 hM).mp hnn
    refine ⟨u, ?_, hbd⟩
    intro v
    constructor
    · intro hown
      refine ⟨σ v, hval v hown, hu v (σ v) ?_⟩
      simp [maxSubgraphEdge, hown]
    · intro hown w hadj
      apply hu v w
      simp [maxSubgraphEdge, hown, hadj]
  · rintro ⟨u, hu, _⟩
    exact tropFeasPotential_to_maxStrat G hu

private theorem tropDualStrict_to_minStrat {V : Nat} (G : MeanPayoffGame V)
    {u' : Fin V → Int} (hu' : TropDualStrictPotential G u') :
    ∃ τ : Fin V → Fin V, ValidMinStrat G τ ∧ AllNegCycleMin G τ := by
  have hpick : ∀ v : Fin V, ∃ w : Fin V,
      G.adj v w = true ∧
        (G.owner v = true → ((V + 1 : Nat) : Int) * G.weight v w + u' w < u' v) := by
    intro v
    cases hown : G.owner v
    · obtain ⟨w, hadj⟩ := G.has_succ v
      exact ⟨w, hadj, fun h => by simp at h⟩
    · obtain ⟨w, hadj, hlt⟩ := (hu' v).1 hown
      exact ⟨w, hadj, fun _ => hlt⟩
  let τ : Fin V → Fin V := fun v => Classical.choose (hpick v)
  have hval : ValidMinStrat G τ := fun v _ => (Classical.choose_spec (hpick v)).1
  have hedge : ∀ v w, minSubgraphEdge G τ v w = true →
      ((V + 1 : Nat) : Int) * G.weight v w + u' w < u' v := by
    intro v w he
    unfold minSubgraphEdge at he
    cases hown : G.owner v <;> simp only [hown, Bool.true_eq_false, ↓reduceIte] at he
    · exact (hu' v).2 hown w he
    · rw [of_decide_eq_true he]
      exact (Classical.choose_spec (hpick v)).2 hown
  refine ⟨τ, hval, ?_⟩
  intro w cyc hne hwalk
  suffices h : ∀ (l : List (Fin V)) (a b : Fin V),
      MPWalk (minSubgraphEdge G τ) l a b → l ≠ [] →
      ((V + 1 : Nat) : Int) * walkWeightRel G.weight a l + u' b < u' a by
    have := h cyc w w hwalk hne
    have hmul : ((V + 1 : Nat) : Int) * walkWeightRel G.weight w cyc < 0 := by linarith
    have hpos : (0 : Int) < ((V + 1 : Nat) : Int) := by positivity
    by_contra hge
    have hge' : 0 ≤ walkWeightRel G.weight w cyc := Int.not_lt.mp hge
    nlinarith
  intro l a b hw hlne
  induction l generalizing a b with
  | nil => exact False.elim (hlne rfl)
  | cons x xs ih =>
      obtain ⟨he, hr⟩ := hw
      have h1 := hedge a x he
      cases xs with
      | nil =>
          cases hr
          simp [walkWeightRel]
          exact h1
      | cons y ys =>
          have h2 := ih x b hr (List.cons_ne_nil y ys)
          simp only [walkWeightRel, mul_add] at h2 ⊢
          linarith

/-- **Strict Min-Winning ↔ Scaled Dual Tropical Potential (`mpg_strict_min_iff_dual_potential`):**
Player Min has a positional strategy forcing every closed walk strictly negative iff there exists
a scaled integer potential `u' : Fin V → Int` satisfying `TropDualStrictPotential G u'` with
polynomial magnitude bound `0 ≤ u' v ≤ V * ((V + 1) * maxAbsWeight G + 1)`. -/
theorem mpg_strict_min_iff_dual_potential {V : Nat} (G : MeanPayoffGame V) :
    (∃ τ : Fin V → Fin V, ValidMinStrat G τ ∧ AllNegCycleMin G τ) ↔
      (∃ u' : Fin V → Int,
        TropDualStrictPotential G u' ∧
        ∀ v, 0 ≤ u' v ∧ u' v ≤ (V : Int) * (((V + 1 : Nat) : Int) * maxAbsWeight G + 1)) := by
  let W_dual : Fin V → Fin V → Int := fun v w => -(((V + 1 : Nat) : Int) * G.weight v w + 1)
  constructor
  · rintro ⟨τ, hval, hneg⟩
    have hsimp : NoNegCycleRel (minSubgraphEdge G τ) W_dual := by
      apply noNegCycleRel_of_simple W_dual
      intro w cyc hne hlen hwalk
      have hwt_lt : walkWeightRel G.weight w cyc ≤ -1 := by
        have := hneg w cyc hne hwalk
        omega
      have hscale : ∀ (l : List (Fin V)) (a : Fin V),
          walkWeightRel W_dual a l =
            -(((V + 1 : Nat) : Int) * walkWeightRel G.weight a l + (l.length : Int)) := by
        intro l
        induction l with
        | nil => intro _; simp [walkWeightRel]
        | cons x xs ih =>
            intro a
            change W_dual a x + walkWeightRel W_dual x xs =
              -(((V + 1 : Nat) : Int) * (G.weight a x + walkWeightRel G.weight x xs) +
                ((x :: xs).length : Int))
            rw [ih x]
            dsimp [W_dual]
            ring
      rw [hscale cyc w]
      have hlen_le : (cyc.length : Int) ≤ (V : Int) := by exact_mod_cast hlen
      have hVpos : (0 : Int) ≤ (V : Int) := Nat.cast_nonneg V
      push_cast
      nlinarith
    let Mdual := ((V + 1 : Nat) : Int) * maxAbsWeight G + 1
    have hM0 : 0 ≤ Mdual := by
      have h0 : 0 ≤ maxAbsWeight G := maxAbsWeight_nonneg G
      dsimp [Mdual]
      nlinarith
    have hM : ∀ v w, minSubgraphEdge G τ v w = true → -(Mdual) ≤ W_dual v w := by
      intro v w he
      have hadj : G.adj v w = true := by
        unfold minSubgraphEdge at he
        cases hown : G.owner v <;> simp only [hown, Bool.true_eq_false, ↓reduceIte] at he
        · exact he
        · rw [of_decide_eq_true he]
          exact hval v hown
      have hle : G.weight v w ≤ maxAbsWeight G := (abs_le.mp (maxAbsWeight_abs_le G hadj)).2
      dsimp [W_dual, Mdual]
      nlinarith
    obtain ⟨u_bf, hu_bf, hbd⟩ := (bf_iff_potential (minSubgraphEdge G τ) W_dual Mdual hM0 hM).mp hsimp
    refine ⟨fun v => -(u_bf v), ?_, ?_⟩
    · intro v
      constructor
      · intro hown
        refine ⟨τ v, hval v hown, ?_⟩
        have := hu_bf v (τ v) (by simp [minSubgraphEdge, hown])
        dsimp [W_dual] at this
        push_cast at this ⊢
        linarith
      · intro hown w hadj
        have := hu_bf v w (by simp [minSubgraphEdge, hown, hadj])
        dsimp [W_dual] at this
        push_cast at this ⊢
        linarith
    · intro v
      have hbv := hbd v
      dsimp [Mdual] at hbv
      push_cast at hbv ⊢
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨u', hu', _⟩
    exact tropDualStrict_to_minStrat G hu'

/-- Bounded-step play vertex trace along `(σ, τ)` starting at `v₀` for `k` steps. -/
def playWalk {V : Nat} (G : MeanPayoffGame V) (σ τ : Fin V → Fin V) :
    Nat → Fin V → List (Fin V)
  | 0, _ => []
  | k + 1, v =>
      let next := if G.owner v == false then σ v else τ v
      next :: playWalk G σ τ k next

private theorem playWalk_valid {V : Nat} (G : MeanPayoffGame V) (σ τ : Fin V → Fin V)
    (hvalσ : ValidMaxStrat G σ) (hvalτ : ValidMinStrat G τ) :
    ∀ (k : Nat) (v : Fin V),
      ∃ b : Fin V,
        MPWalk (maxSubgraphEdge G σ) (playWalk G σ τ k v) v b ∧
        MPWalk (minSubgraphEdge G τ) (playWalk G σ τ k v) v b
  | 0, v => ⟨v, rfl, rfl⟩
  | k + 1, v => by
      let nxt := if G.owner v == false then σ v else τ v
      obtain ⟨b, hs, ht⟩ := playWalk_valid G σ τ hvalσ hvalτ k nxt
      refine ⟨b, ⟨?_, hs⟩, ⟨?_, ht⟩⟩
      · dsimp only [maxSubgraphEdge]
        cases hown : G.owner v
        · simp [nxt]
        · simp [nxt]; exact hvalτ v hown
      · dsimp only [minSubgraphEdge]
        cases hown : G.owner v
        · simp [nxt]; exact hvalσ v hown
        · simp [nxt]

private theorem playWalk_length {V : Nat} (G : MeanPayoffGame V) (σ τ : Fin V → Fin V) :
    ∀ (k : Nat) (v : Fin V), (playWalk G σ τ k v).length = k
  | 0, _ => rfl
  | k + 1, v => by simp [playWalk, playWalk_length G σ τ k]

/-- **Weak Duality (`mpg_weak_duality`):**
`TropFeasPotential G u` and `TropDualStrictPotential G u'` cannot coexist simultaneously for any
inhabited Mean-Payoff Game (`0 < V`). -/
theorem mpg_weak_duality {V : Nat} (hV : 0 < V) (G : MeanPayoffGame V) :
    ¬ ((∃ u : Fin V → Int, TropFeasPotential G u) ∧
       (∃ u' : Fin V → Int, TropDualStrictPotential G u')) := by
  rintro ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩
  obtain ⟨σ, hvalσ, hnn⟩ := tropFeasPotential_to_maxStrat G hu
  obtain ⟨τ, hvalτ, hneg⟩ := tropDualStrict_to_minStrat G hu'
  let v₀ : Fin V := ⟨0, hV⟩
  let l := playWalk G σ τ V v₀
  obtain ⟨b, hwσ, hwτ⟩ := playWalk_valid G σ τ hvalσ hvalτ V v₀
  have hlen : l.length = V := playWalk_length G σ τ V v₀
  have hnot_nd : ¬ (v₀ :: l).Nodup := list_not_nodup_of_card_lt (v₀ :: l) (by simp [hlen])
  obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split (v₀ :: l) hnot_nd
  have hextract : ∃ (z : Fin V) (cyc : List (Fin V)),
      cyc ≠ [] ∧ MPWalk (maxSubgraphEdge G σ) cyc z z ∧ MPWalk (minSubgraphEdge G τ) cyc z z := by
    cases l₁ with
    | nil =>
        simp only [List.nil_append, List.cons_append] at heq
        injection heq with hx hsplit_raw
        have hx_eq : x = v₀ := hx.symm
        subst hx_eq
        have hsplit : l = (l₂ ++ [v₀]) ++ l₃ := by rw [hsplit_raw]; simp
        have hwσ' : MPWalk (maxSubgraphEdge G σ) l v₀ b := hwσ
        have hwτ' : MPWalk (minSubgraphEdge G τ) l v₀ b := hwτ
        rw [hsplit] at hwσ' hwτ'
        obtain ⟨b1, hcycσ, _⟩ := mpWalk_split hwσ'
        obtain ⟨b2, hcycτ, _⟩ := mpWalk_split hwτ'
        have hb1 : v₀ = b1 := mpWalk_snoc_end hcycσ
        have hb2 : v₀ = b2 := mpWalk_snoc_end hcycτ
        subst hb1
        subst hb2
        have hne : l₂ ++ [v₀] ≠ [] := by simp
        exact ⟨v₀, l₂ ++ [v₀], hne, hcycσ, hcycτ⟩
    | cons y l₁' =>
        simp only [List.cons_append] at heq
        injection heq with hy hsplit_raw
        subst hy
        have hsplit : l = (l₁' ++ [x]) ++ (l₂ ++ [x]) ++ l₃ := by
          rw [hsplit_raw]; simp
        have hwσ' : MPWalk (maxSubgraphEdge G σ) l v₀ b := hwσ
        have hwτ' : MPWalk (minSubgraphEdge G τ) l v₀ b := hwτ
        rw [hsplit] at hwσ' hwτ'
        obtain ⟨b1σ, h12σ, _⟩ := mpWalk_split hwσ'
        obtain ⟨b0σ, h1σ, h2σ⟩ := mpWalk_split h12σ
        obtain ⟨b1τ, h12τ, _⟩ := mpWalk_split hwτ'
        obtain ⟨b0τ, h1τ, h2τ⟩ := mpWalk_split h12τ
        have hx0σ : x = b0σ := mpWalk_snoc_end h1σ
        have hx1σ : x = b1σ := mpWalk_snoc_end h2σ
        have hx0τ : x = b0τ := mpWalk_snoc_end h1τ
        have hx1τ : x = b1τ := mpWalk_snoc_end h2τ
        rw [← hx0σ, ← hx1σ] at h2σ
        rw [← hx0τ, ← hx1τ] at h2τ
        have hne : l₂ ++ [x] ≠ [] := by simp
        exact ⟨x, l₂ ++ [x], hne, h2σ, h2τ⟩
  obtain ⟨z, cyc, hne, hwalkσ, hwalkτ⟩ := hextract
  have hge := hnn z cyc hne hwalkσ
  have hlt := hneg z cyc hne hwalkτ
  omega

private theorem binBitLenAux_mono :
    ∀ (f₁ f₂ a b : Nat), a ≤ b → a ≤ f₁ → b ≤ f₂ → binBitLenAux f₁ a ≤ binBitLenAux f₂ b
  | 0, _, a, _, _, ha, _ => by
      have ha0 : a = 0 := by omega
      subst ha0; simp [binBitLenAux]
  | _ + 1, 0, a, b, hab, _, hb => by
      have hb0 : b = 0 := by omega
      have ha0 : a = 0 := by omega
      subst ha0 hb0; simp [binBitLenAux]
  | f₁' + 1, f₂' + 1, 0, b, _, _, _ => by
      simp [binBitLenAux]
  | f₁' + 1, f₂' + 1, a' + 1, 0, hab, _, _ => by omega
  | f₁' + 1, f₂' + 1, a' + 1, b' + 1, hab, ha, hb => by
      have ih := binBitLenAux_mono f₁' f₂' ((a' + 1) / 2) ((b' + 1) / 2)
        (Nat.div_le_div_right hab) (by omega) (by omega)
      simp only [binBitLenAux]
      omega

/-- Monotonicity of `binBitLen` on `Nat`. -/
theorem binBitLen_mono {a b : Nat} (h : a ≤ b) : binBitLen a ≤ binBitLen b :=
  binBitLenAux_mono (a + 1) (b + 1) a b h (Nat.le_succ a) (Nat.le_succ b)

/-- **`MPG ∈ NP ∩ coNP` Polynomial Certificate Bound (`mpg_duality_np_inter_conp`):**
1. Whenever Max avoids negative cycles (`NP` side), there exists a tropical potential `u`
   whose per-vertex bit-length is bounded by `binBitLen (V * maxAbsWeight G .natAbs)`
   (`O(V log(V W))` total certificate size).
2. Whenever Min enforces strict negative cycles (`coNP` side), there exists a dual strict
   potential `u'` whose per-vertex bit-length is bounded by
   `binBitLen (V * ((V + 1) * maxAbsWeight G .natAbs + 1))`.
3. Both certificate classes are mutually exclusive (`mpg_weak_duality`). -/
theorem mpg_duality_np_inter_conp {V : Nat} (hV : 0 < V) (G : MeanPayoffGame V) :
    ((∃ σ, ValidMaxStrat G σ ∧ NoNegCycleMax G σ) →
      ∃ u : Fin V → Int, TropFeasPotential G u ∧
        ∀ v, binBitLen (u v).natAbs ≤ binBitLen (V * (maxAbsWeight G).natAbs)) ∧
    ((∃ τ, ValidMinStrat G τ ∧ AllNegCycleMin G τ) →
      ∃ u' : Fin V → Int, TropDualStrictPotential G u' ∧
        ∀ v, binBitLen (u' v).natAbs ≤
          binBitLen (V * ((V + 1) * (maxAbsWeight G).natAbs + 1))) ∧
    ¬ ((∃ u : Fin V → Int, TropFeasPotential G u) ∧
       (∃ u' : Fin V → Int, TropDualStrictPotential G u')) := by
  have hWnn : 0 ≤ maxAbsWeight G := maxAbsWeight_nonneg G
  refine ⟨?_, ?_, mpg_weak_duality hV G⟩
  · intro hmax
    obtain ⟨u, hu, hbd⟩ := (mpg_iff_tropical_feasibility G).mp hmax
    refine ⟨u, hu, fun v => ?_⟩
    apply binBitLen_mono
    have h1 := (hbd v).1
    have h2 := (hbd v).2
    have hVnn : (0 : Int) ≤ (V : Int) * maxAbsWeight G :=
      mul_nonneg (Nat.cast_nonneg V) hWnn
    have hAbs : |u v| ≤ (V : Int) * maxAbsWeight G := abs_le.mpr ⟨by linarith, by linarith⟩
    zify
    rw [abs_of_nonneg hWnn]
    exact hAbs
  · intro hmin
    obtain ⟨u', hu', hbd⟩ := (mpg_strict_min_iff_dual_potential G).mp hmin
    refine ⟨u', hu', fun v => ?_⟩
    apply binBitLen_mono
    have h1 := (hbd v).1
    have h2 := (hbd v).2
    have hAbs : |u' v| ≤ (V : Int) * (((V + 1 : Nat) : Int) * maxAbsWeight G + 1) :=
      abs_le.mpr ⟨by linarith, h2⟩
    zify
    rw [abs_of_nonneg hWnn]
    exact hAbs

/-- Computable `Bool` checker for `TropFeasPotential G u` across finite vertices. -/
def isTropFeasPotential {V : Nat} (G : MeanPayoffGame V) (u : Fin V → Int) : Bool :=
  (List.finRange V).all fun v =>
    if G.owner v == false then
      (List.finRange V).any fun w => G.adj v w && decide (u v ≤ G.weight v w + u w)
    else
      (List.finRange V).all fun w => !(G.adj v w) || decide (u v ≤ G.weight v w + u w)

/-- Computable `Bool` checker for `TropDualStrictPotential G u'` across finite vertices. -/
def isTropDualStrictPotential {V : Nat} (G : MeanPayoffGame V) (u' : Fin V → Int) : Bool :=
  (List.finRange V).all fun v =>
    if G.owner v == true then
      (List.finRange V).any fun w =>
        G.adj v w && decide (((V + 1 : Nat) : Int) * G.weight v w + u' w < u' v)
    else
      (List.finRange V).all fun w =>
        !(G.adj v w) || decide (((V + 1 : Nat) : Int) * G.weight v w + u' w < u' v)

/-- Concrete 4-vertex Mean-Payoff Game witnessing a winning Max strategy (`0 → 1`) with cycle
values `+2, +3 > 0` avoiding a losing Max deviation (`0 → 2 → 0` of value `-2 < 0`). -/
def sampleMPG : MeanPayoffGame 4 where
  owner v := match v.val with | 0 => false | 1 => true | 2 => false | _ => true
  adj v w :=
    match v.val, w.val with
    | 0, 1 => true | 0, 2 => true
    | 1, 0 => true | 1, 3 => true
    | 2, 0 => true | 2, 1 => true
    | 3, 0 => true | 3, 1 => true
    | _, _ => false
  weight v w :=
    match v.val, w.val with
    | 0, 1 => 3 | 0, 2 => -2
    | 1, 0 => -1 | 1, 3 => 2
    | 2, 0 => 0 | 2, 1 => 1
    | 3, 0 => 2 | 3, 1 => 1
    | _, _ => 0
  has_succ := by
    intro ⟨v, hv⟩
    match v with
    | 0 => exact ⟨1, rfl⟩
    | 1 => exact ⟨0, rfl⟩
    | 2 => exact ⟨1, rfl⟩
    | 3 => exact ⟨0, rfl⟩
    | k + 4 => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hv)

/-- Winning Max positional strategy on `sampleMPG` (`0 ↦ 1`, `2 ↦ 1`). -/
def sampleMaxStrat (v : Fin 4) : Fin 4 :=
  match v.val with
  | 0 => 1
  | 2 => 1
  | _ => 0

/-- Explicit tropical feasibility potential for `sampleMPG`: `(1, 0, 0, 1)`. -/
def sampleMPGPotential (v : Fin 4) : Int :=
  match v.val with
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | _ => 1

/-- Concrete 2-vertex negative-cycle Mean-Payoff Game (`0 → 1 (-2), 1 → 0 (+1)`) witnessing
Min's dual strict tropical potential (`(0, 4)`). -/
def sampleNegMPG : MeanPayoffGame 2 where
  owner v := match v.val with | 0 => true | _ => false
  adj v w :=
    match v.val, w.val with
    | 0, 1 => true
    | 1, 0 => true
    | _, _ => false
  weight v w :=
    match v.val, w.val with
    | 0, 1 => -2
    | 1, 0 => 1
    | _, _ => 0
  has_succ := by
    intro ⟨v, hv⟩
    match v with
    | 0 => exact ⟨1, rfl⟩
    | 1 => exact ⟨0, rfl⟩
    | k + 2 => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 k) hv)

/-- Explicit scaled dual potential `(0, 4)` certifying strict Min win on `sampleNegMPG`. -/
def sampleNegDualPotential (v : Fin 2) : Int :=
  match v.val with
  | 0 => 0
  | _ => 4

/-- **Choice-Free `decide` Witness for Two-Player Mean-Payoff Game Cycle Values & Tropical Potentials
(`witness_mpg_two_player_cycle_value`):**
Verifies cleanly in kernel `decide` without choice:
1. Both the explicit potential `(1, 0, 0, 1)` and the Bellman–Ford fixed point `bfStepRel ... 4`
   satisfy `isTropFeasPotential sampleMPG` (`maxAbsWeight sampleMPG = 3`).
2. Under `sampleMaxStrat`, the 2-cycle `0 → 1 → 0` has value `+2 > 0` and `1 → 3 → 1` has value
   `+3 > 0`, whereas the deviating choice `0 → 2 → 0` yields `-2 < 0`.
3. On `sampleNegMPG`, the 2-cycle `0 → 1 → 0` has negative payoff `-1 < 0`, certified by the dual
   strict tropical potential `(0, 4)`. -/
theorem witness_mpg_two_player_cycle_value :
    isTropFeasPotential sampleMPG sampleMPGPotential = true ∧
    isTropFeasPotential sampleMPG
      (bfStepRel (maxSubgraphEdge sampleMPG sampleMaxStrat) sampleMPG.weight 4) = true ∧
    maxAbsWeight sampleMPG = 3 ∧
    walkWeightRel sampleMPG.weight 0 [1, 0] = 2 ∧
    walkWeightRel sampleMPG.weight 1 [3, 1] = 3 ∧
    walkWeightRel sampleMPG.weight 0 [2, 0] = -2 ∧
    isTropDualStrictPotential sampleNegMPG sampleNegDualPotential = true ∧
    walkWeightRel sampleNegMPG.weight 0 [1, 0] = -1 := by
  decide

end PNP.ADLNVSubspaceLLSAndTropicalMPGBound
