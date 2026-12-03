/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ParityLowerBound
import PNP.RS10ForsterSignRankCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovPatternMatrixSpectrumCore
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Threshold Dual Polynomial for Minsky–Papert `AC⁰` & Pattern-Matrix Spectral Lifting

This module constructs the explicit smooth threshold-degree dual polynomial for the Minsky–Papert
`AC⁰` function `MP_m = AND_m ∘ OR_{4 m²}` on `4 m³` Boolean variables and lifts it via Sherstov's
pattern-matrix construction for Alexander A. Razborov and Alexander A. Sherstov, *The Sign-Rank of
`AC⁰`* (*SIAM J. Comput.* 39(5):1833–1855, 2010, `doi:10.1137/080744037`; preliminary *FOCS 2008*,
`doi:10.1109/focs.2008.19`), unconditionally using only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Minsky–Papert CNF `mpBool m` & Explicit Constant-Depth `AC⁰` Circuits (`Section 1`):**
   - Defines `mpBool m : (Fin (m * (4 * m ^ 2)) → Bool) → Bool` (`AND_m ∘ OR_{4 m²}`) and proves its
     exact De Morgan equivalence with `SherstovApproxDegreeDualCore.minskyPapertBool`.
   - Constructs an explicit well-formed depth-2 `AC0Circuit` (`mpAC0Circuit m`, `mod3`-free)
     computing `mpBool m` and an explicit well-formed depth-3 `AC0Circuit`
     (`rs10LiftedAC0Circuit m b`, `mod3`-free, `AND ∘ OR ∘ AND`, size linear in input length
     `N = 4 m³ (2^b + b + 1)`) computing the lifted pattern-matrix function `mpBool m (pmExtract x vw)`.

2. **Balanced Block-Weight Bulk & Elementary Chernoff-Free Tail Bound (`Section 2`):**
   - Defines the balanced profile set `mpGoodProfile m := {a | ∀ i, m² ≤ a i ≤ 3 m²}`, the good
     input bulk `mpGoodInputs m`, and the exceptional set `mpBadInputs m`.
   - Proves `mpBadInputs_card_le`: `|mpBadInputs m| / 2^(4 m³) ≤ 2 m (16 / 27)^(m²)`, which is
     strictly less than `1 / 2` for every `m ≥ 2`.

3. **Explicit Base Minsky–Papert Dual `mpBaseDual r` (`Section 3`):**
   - Constructs `mpBaseDual r` on `4 r³` variables as a normalized alternating-binomial combination
     of uniform slice distributions along the Minsky–Papert parabola `w_i(t) = (2 i + 1 - t)²`
     (`0 ≤ t ≤ 2 r`).
   - Proves exact `ℓ₁`-norm `1`, everywhere sign agreement with `mpBool r`, exact orthogonality to
     `polySubmodule (r * (4 * r ^ 2)) (r - 1)` via `block_symmetrize_univariate_exists` and finite
     differences, and the `t = 0` first-bit mass lower bound `(1 / 144)^r`.

4. **Coordinate-Grouping Embedding, Smooth Dual `rs10SmoothDual m`, & Pattern-Matrix Lifting
   (`Section 4`):**
   - For each balanced weight profile `a ∈ mpGoodProfile m`, constructs a degree-preserving
     coordinate-grouping map `mpEmbed m a` and block-symmetrized dual `mpPointwiseDual m a`.
   - Averages `mpPointwiseDual m a` over `a ∈ mpGoodProfile m` weighted by slice cardinalities to
     obtain `rs10SmoothDual m`, proving:
     - `IsThresholdDual (sgnFn (mpBool m)) (m / 2 - 1) (rs10SmoothDual m)` (exact `ℓ₁`-norm `1`,
       exact orthogonality to degree `≤ m / 2 - 1`, everywhere sign agreement with `mpBool m`), and
     - Pointwise smoothness on `mpGoodInputs m`:
       `(1 / 144 : ℝ) ^ (m / 2) / (2 ^ (m * (4 * m ^ 2)) : ℝ) ≤ |rs10SmoothDual m z|`.
   - Lifts `rs10SmoothDual m` to `pmDualMatrix (m * (4 * m ^ 2)) t (rs10SmoothDual m)` and packages
     exact operator-norm, sign-agreement, smoothness, and exceptional-set bounds ready for
     `RS10ForsterSignRankCore.rs10_theorem_2_1_signRank_lb`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.RS10SmoothDualMPPolyCore

open scoped BigOperators Matrix
open Polynomial
open PNP.AC0ParityLowerBound
open PNP.RS10ForsterSignRankCore
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovPatternMatrixSpectrumCore

/-! ## Section 1: Minsky–Papert CNF `mpBool m` & Explicit `AC⁰` Circuits -/

/-- Minsky–Papert `AC⁰` depth-2 CNF `AND_m ∘ OR_{4 m²}` on `m * (4 * m^2)` Boolean inputs. -/
def mpBool (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) : Bool :=
  decide (∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), blockUnflatten z i j = true)

/-- Exact De Morgan bridge between `mpBool m` (`AND_m ∘ OR_{4 m²}`) and
`SherstovApproxDegreeDualCore.minskyPapertBool m` (`OR_m ∘ AND_{4 m²}`). -/
theorem mpBool_eq_not_minskyPapertBool (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) :
    mpBool m z = !minskyPapertBool m (fun p => !z p) := by
  dsimp only [mpBool, minskyPapertBool]
  by_cases h : ∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), blockUnflatten z i j = true
  · have h1 : decide (∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), blockUnflatten z i j = true) = true :=
      decide_eq_true h
    have h2 : ¬ ∃ i : Fin m, ∀ j : Fin (4 * m ^ 2),
        blockUnflatten (fun p => !z p) i j = true := by
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := h i
      have hij := hi j
      dsimp only [blockUnflatten] at hj hij
      rw [hj] at hij
      cases hij
    rw [h1, decide_eq_false h2]
    rfl
  · have h1 : decide (∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), blockUnflatten z i j = true) = false :=
      decide_eq_false h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have h2 : ∃ i : Fin m, ∀ j : Fin (4 * m ^ 2),
        blockUnflatten (fun p => !z p) i j = true := by
      refine ⟨i, fun j => ?_⟩
      dsimp only [blockUnflatten]
      have hzj : blockUnflatten z i j = false := Bool.eq_false_iff.mpr (hi j)
      dsimp only [blockUnflatten] at hzj
      rw [hzj]
      rfl
    rw [h1, decide_eq_true h2]
    rfl

/-- Sign-function De Morgan bridge: `sgnFn (mpBool m) z = -sgnFn (minskyPapertBool m) (!z)`. -/
theorem sgnFn_mpBool_eq_neg_minskyPapert (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) :
    sgnFn (mpBool m) z = -sgnFn (minskyPapertBool m) (fun p => !z p) := by
  dsimp only [sgnFn]
  rw [mpBool_eq_not_minskyPapertBool]
  cases minskyPapertBool m (fun p => !z p) <;> norm_num [sgn]

/-- `mpBool m z = true` iff every block has positive Hamming weight. -/
theorem mpBool_eq_true_iff_pos_wt (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) :
    mpBool m z = true ↔ ∀ i : Fin m, 0 < hammingWeight (blockUnflatten z i) := by
  simp only [mpBool, decide_eq_true_eq, hammingWeight, Finset.card_pos]
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  · intro h i
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Explicit `AC⁰` circuit semantics helper: appending a gate list shifts evaluation cleanly. -/
private theorem ac0EvalGates_length_aux (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Appending two gate lists composes `ac0EvalGates`. -/
private theorem ac0EvalGates_append_aux (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  unfold ac0EvalGates
  exact List.foldl_append

/-- Looking up an already-evaluated wire is unchanged by appending more gates. -/
private theorem ac0EvalGates_lookup_prefix_aux (x : Word) (gs : List AC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length) :
    OracleCircuit.lookup (ac0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      have hstep : ac0EvalGates x (g :: gs) prev = ac0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [hstep]
      have hi' : i < (prev ++ [g.eval x prev]).length := by
        rw [List.length_append]; omega
      rw [ih (prev ++ [g.eval x prev]) hi']
      simp only [OracleCircuit.lookup, List.getElem?_append_left hi]

/-- Exact value of wire `i` in `ac0EvalGates x gs []` when `i < gs.length`. -/
private theorem ac0EvalGates_lookup_at (x : Word) (gs : List AC0GateOp) (i : Nat)
    (hi : i < gs.length) :
    OracleCircuit.lookup (ac0EvalGates x gs []) i =
      (gs[i]'hi).eval x (ac0EvalGates x (gs.take i) []) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [ac0EvalGates_append_aux, ac0EvalGates_append_aux]
  have hlen_take : (ac0EvalGates x (gs.take i) []).length = i := by
    rw [ac0EvalGates_length_aux, List.length_nil, Nat.zero_add, List.length_take]
    omega
  have hlen1 : i < (ac0EvalGates x [gs[i]'hi] (ac0EvalGates x (gs.take i) [])).length := by
    rw [ac0EvalGates_length_aux, hlen_take, List.length_singleton]; omega
  rw [ac0EvalGates_lookup_prefix_aux x (gs.drop (i + 1)) _ i hlen1]
  have h1 : ac0EvalGates x [gs[i]'hi] (ac0EvalGates x (gs.take i) []) =
      ac0EvalGates x (gs.take i) [] ++ [(gs[i]'hi).eval x (ac0EvalGates x (gs.take i) [])] := rfl
  rw [h1, OracleCircuit.lookup, List.getElem?_append_right (by omega), hlen_take, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Looking up an input wire `< gs.take i` in `ac0EvalGates x (gs.take i) []` equals looking it up
in `ac0EvalGates x gs []`. -/
private theorem ac0EvalGates_lookup_take (x : Word) (gs : List AC0GateOp) (i s : Nat) (hs : s < i)
    (hi : i ≤ gs.length) :
    OracleCircuit.lookup (ac0EvalGates x (gs.take i) []) s =
      OracleCircuit.lookup (ac0EvalGates x gs []) s := by
  have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  conv_rhs => rw [hsplit]
  rw [ac0EvalGates_append_aux]
  have hlen : s < (ac0EvalGates x (gs.take i) []).length := by
    rw [ac0EvalGates_length_aux, List.length_nil, Nat.zero_add, List.length_take]; omega
  exact (ac0EvalGates_lookup_prefix_aux x (gs.drop i) (ac0EvalGates x (gs.take i) []) s hlen).symm

/-- Length of `ac0Depths gs` equals `gs.length`. -/
private theorem ac0Depths_length_aux (gs : List AC0GateOp) :
    (ac0Depths gs).length = gs.length := by
  unfold ac0Depths
  suffices h : ∀ (l : List AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + l.length by
    have h1 := h gs []; rwa [List.length_nil, Nat.zero_add] at h1
  intro l
  induction l with
  | nil => intro ds; simp
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix preservation for `ac0Depths`. -/
private theorem ac0Depths_getD_prefix_aux (gs : List AC0GateOp) (ds : List Nat) (i : Nat)
    (hi : i < ds.length) :
    (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons]
      have hi' : i < (ds ++ [ac0GateDepth ds g]).length := by
        rw [List.length_append]; omega
      rw [ih (ds ++ [ac0GateDepth ds g]) hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Exact depth entry at index `i < gs.length` in `ac0Depths gs`. -/
private theorem ac0Depths_getD_at (gs : List AC0GateOp) (i : Nat) (hi : i < gs.length) :
    (ac0Depths gs).getD i 0 = ac0GateDepth (ac0Depths (gs.take i)) (gs[i]'hi) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hsplit]
  have happ : ac0Depths (gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1)) =
      (gs.drop (i + 1)).foldl (fun ds g => ds ++ [ac0GateDepth ds g])
        (ac0Depths (gs.take i) ++ [ac0GateDepth (ac0Depths (gs.take i)) (gs[i]'hi)]) := by
    unfold ac0Depths
    rw [List.foldl_append, List.foldl_append]
    rfl
  rw [happ]
  have hlen_take : (ac0Depths (gs.take i)).length = i := by
    rw [ac0Depths_length_aux, List.length_take]; omega
  have hlen1 : i < ((ac0Depths (gs.take i)) ++ [ac0GateDepth (ac0Depths (gs.take i)) (gs[i]'hi)]).length := by
    rw [List.length_append, hlen_take, List.length_singleton]; omega
  rw [ac0Depths_getD_prefix_aux _ _ i hlen1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_take,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Depth lookup in `ac0Depths (gs.take i)` agrees with `ac0Depths gs` for `s < i`. -/
private theorem ac0Depths_getD_take (gs : List AC0GateOp) (i s : Nat) (hs : s < i)
    (hi : i ≤ gs.length) :
    (ac0Depths (gs.take i)).getD s 0 = (ac0Depths gs).getD s 0 := by
  have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  conv_rhs => rw [hsplit]
  unfold ac0Depths
  rw [List.foldl_append]
  have hlen : s < (ac0Depths (gs.take i)).length := by
    rw [ac0Depths_length_aux, List.length_take]; omega
  exact (ac0Depths_getD_prefix_aux (gs.drop i) (ac0Depths (gs.take i)) s hlen).symm

/-- Upper bound on `List.foldl max init l`. -/
private theorem foldl_max_le_iff (l : List Nat) (init B : Nat) :
    l.foldl max init ≤ B ↔ init ≤ B ∧ ∀ a ∈ l, a ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Upper bound on `srcs.foldl (fun acc s => max acc (f s)) init`. -/
private theorem foldl_max_map_le (srcs : List Nat) (f : Nat → Nat) (init B : Nat)
    (hinit : init ≤ B) (hsrcs : ∀ s ∈ srcs, f s ≤ B) :
    srcs.foldl (fun acc s => max acc (f s)) init ≤ B := by
  induction srcs generalizing init with
  | nil => exact hinit
  | cons s ss ih =>
      rw [List.foldl_cons]
      exact ih (max init (f s)) (max_le hinit (hsrcs s List.mem_cons_self))
        (fun s' hs' => hsrcs s' (List.mem_cons_of_mem s hs'))

/-- Explicit depth-2 `AC⁰` circuit (`AND_m ∘ OR_{4 m²}`, `mod3`-free) computing `mpBool m`. -/
def mpAC0Circuit (m : ℕ) : AC0Circuit :=
  let n := m * (4 * m ^ 2)
  let inGates := (List.range n).map AC0GateOp.input
  let orGates := (List.range m).map fun i =>
    AC0GateOp.orGate ((List.range (4 * m ^ 2)).map fun j => i * (4 * m ^ 2) + j)
  let topGate := AC0GateOp.andGate ((List.range m).map fun i => n + i)
  { varCount := n
    gates := inGates ++ orGates ++ [topGate]
    output := n + m }

/-- `mpAC0Circuit m` is well-formed, `mod3`-free, has size `4 m³ + m + 1`, depth `≤ 2`, and
computes `mpBool m` on every `4 m³`-bit input vector. -/
theorem mpAC0Circuit_spec (m : ℕ) :
    (mpAC0Circuit m).WellFormed ∧
    (mpAC0Circuit m).gates.length = m * (4 * m ^ 2) + m + 1 ∧
    (mpAC0Circuit m).depth ≤ 2 ∧
    (∀ g ∈ (mpAC0Circuit m).gates, ∀ srcs, g ≠ .mod3 srcs) ∧
    ∀ z : Fin (m * (4 * m ^ 2)) → Bool,
      (mpAC0Circuit m).eval (List.ofFn z) = mpBool m z := by
  let n := m * (4 * m ^ 2)
  let k := 4 * m ^ 2
  let inGates := (List.range n).map AC0GateOp.input
  let orGates := (List.range m).map fun i =>
    AC0GateOp.orGate ((List.range k).map fun j => i * k + j)
  let topGate := AC0GateOp.andGate ((List.range m).map fun i => n + i)
  let gs := inGates ++ orGates ++ [topGate]
  have hlen_in : inGates.length = n := by simp [inGates]
  have hlen_or : orGates.length = m := by simp [orGates]
  have hlen_gs : gs.length = n + m + 1 := by
    simp [gs, hlen_in, hlen_or]; omega
  have hget_in : ∀ p (hp : p < n), gs[p]'(by omega) = AC0GateOp.input p := by
    intro p hp
    have hp1 : p < (inGates ++ orGates).length := by simp [hlen_in]; omega
    simp only [gs, List.getElem_append_left hp1, List.getElem_append_left (by omega : p < inGates.length),
      inGates, List.getElem_map, List.getElem_range]
  have hget_or : ∀ i (hi : i < m),
      gs[n + i]'(by omega) = AC0GateOp.orGate ((List.range k).map fun j => i * k + j) := by
    intro i hi
    have hi1 : n + i < (inGates ++ orGates).length := by simp [hlen_in, hlen_or]; omega
    simp only [gs, List.getElem_append_left hi1]
    rw [List.getElem_append_right (by omega : inGates.length ≤ n + i)]
    simp only [hlen_in, Nat.add_sub_cancel_left, orGates, List.getElem_map, List.getElem_range]
  have hget_top : gs[n + m]'(by omega) = topGate := by
    simp only [gs]
    rw [List.getElem_append_right (by simp [hlen_in, hlen_or])]
    simp [hlen_in, hlen_or]
  have hwf : (mpAC0Circuit m).WellFormed := by
    refine ⟨by change n + m < gs.length; omega, fun idx => ?_⟩
    have hidx : idx.val < gs.length := idx.isLt
    change (gs[idx.val]'hidx).valid n idx.val = true
    by_cases h1 : idx.val < n
    · rw [hget_in idx.val h1]; simp [AC0GateOp.valid, h1]
    · by_cases h2 : idx.val < n + m
      · have hi : idx.val - n < m := by omega
        have hgi : gs[idx.val]'hidx =
            AC0GateOp.orGate ((List.range k).map fun j => (idx.val - n) * k + j) := by
          have heq : gs[idx.val]'hidx = gs[n + (idx.val - n)]'(by omega) := by congr 1; omega
          rw [heq, hget_or (idx.val - n) hi]
        rw [hgi]
        simp only [AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_apply,
          List.mem_range, decide_eq_true_eq]
        intro j hj
        have hmul : (idx.val - n) * k + j < n := by
          calc (idx.val - n) * k + j < (idx.val - n) * k + k := Nat.add_lt_add_left hj _
            _ = ((idx.val - n) + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k hi
        omega
      · have hgt : gs[idx.val]'hidx = topGate := by
          have heq : gs[idx.val]'hidx = gs[n + m]'(by omega) := by congr 1; omega
          rw [heq, hget_top]
        rw [hgt]
        simp only [topGate, AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_apply,
          List.mem_range, decide_eq_true_eq]
        intro i hi; omega
  have hdep_le : ∀ idx (hidx : idx < gs.length),
      (ac0Depths gs).getD idx 0 ≤ if idx < n then 0 else if idx < n + m then 1 else 2 := by
    intro idx hidx
    rw [ac0Depths_getD_at gs idx hidx]
    by_cases h1 : idx < n
    · simp only [h1, ↓reduceIte]
      rw [hget_in idx h1]; simp [ac0GateDepth]
    · by_cases h2 : idx < n + m
      · simp only [h1, h2, ↓reduceIte]
        have hi : idx - n < m := by omega
        have hgi : gs[idx]'hidx =
            AC0GateOp.orGate ((List.range k).map fun j => (idx - n) * k + j) := by
          have heq : gs[idx]'hidx = gs[n + (idx - n)]'(by omega) := by congr 1; omega
          rw [heq, hget_or (idx - n) hi]
        rw [hgi]
        simp only [ac0GateDepth]
        suffices h0 : (((List.range k).map fun j => (idx - n) * k + j).foldl
            (fun acc s => max acc ((ac0Depths (gs.take idx)).getD s 0)) 0) ≤ 0 by omega
        refine foldl_max_map_le _ _ 0 0 le_rfl fun s hs => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        have hj' : j < k := List.mem_range.mp hj
        have hs_lt : (idx - n) * k + j < n := by
          calc (idx - n) * k + j < (idx - n) * k + k := Nat.add_lt_add_left hj' _
            _ = ((idx - n) + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k hi
        rw [ac0Depths_getD_take gs idx _ (by omega) (by omega), ac0Depths_getD_at gs _ (by omega),
          hget_in _ hs_lt]
        simp [ac0GateDepth]
      · simp only [h1, h2, ↓reduceIte]
        have hgt : gs[idx]'hidx = topGate := by
          have heq : gs[idx]'hidx = gs[n + m]'(by omega) := by congr 1; omega
          rw [heq, hget_top]
        rw [hgt]
        simp only [topGate, ac0GateDepth]
        suffices h1' : (((List.range m).map fun i => n + i).foldl
            (fun acc s => max acc ((ac0Depths (gs.take idx)).getD s 0)) 0) ≤ 1 by omega
        refine foldl_max_map_le _ _ 0 1 (by omega) fun s hs => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        have hi' : i < m := List.mem_range.mp hi
        rw [ac0Depths_getD_take gs idx _ (by omega) (by omega), ac0Depths_getD_at gs _ (by omega),
          hget_or i hi']
        simp only [ac0GateDepth]
        suffices h0 : (((List.range k).map fun j => i * k + j).foldl
            (fun acc s => max acc ((ac0Depths (gs.take (n + i))).getD s 0)) 0) ≤ 0 by omega
        refine foldl_max_map_le _ _ 0 0 le_rfl fun s2 hs2 => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs2
        have hj' : j < k := List.mem_range.mp hj
        have hs2_lt : i * k + j < n := by
          calc i * k + j < i * k + k := Nat.add_lt_add_left hj' _
            _ = (i + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k hi'
        rw [ac0Depths_getD_take gs (n + i) _ (by omega) (by omega),
          ac0Depths_getD_at gs _ (by omega), hget_in _ hs2_lt]
        simp [ac0GateDepth]
  have hdepth : (mpAC0Circuit m).depth ≤ 2 := by
    let ds := ac0Depths gs
    change ds.foldl max 0 ≤ 2
    rw [foldl_max_le_iff]
    refine ⟨by omega, fun a ha => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
    have hidx' : idx < gs.length := by
      dsimp only [ds] at hidx
      rwa [ac0Depths_length_aux] at hidx
    have hget : ds[idx]'hidx = ds.getD idx 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    change (ac0Depths gs).getD idx 0 ≤ 2
    have hle := hdep_le idx hidx'
    split_ifs at hle <;> omega
  have hnomod : ∀ g ∈ (mpAC0Circuit m).gates, ∀ srcs, g ≠ .mod3 srcs := by
    intro g hg srcs
    change g ∈ inGates ++ orGates ++ [topGate] at hg
    simp only [List.mem_append, List.mem_singleton, inGates, orGates, topGate, List.mem_map] at hg
    rcases hg with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> nofun
  refine ⟨hwf, hlen_gs, hdepth, hnomod, fun z => ?_⟩
  let x := List.ofFn z
  have hval_in : ∀ p (hp : p < n),
      OracleCircuit.lookup (ac0EvalGates x gs []) p = z ⟨p, hp⟩ := by
    intro p hp
    rw [ac0EvalGates_lookup_at x gs p (by omega), hget_in p hp]
    have hp' : p < m * (4 * m ^ 2) := hp
    simp only [AC0GateOp.eval, OracleCircuit.lookup, x, List.getElem?_ofFn, hp', ↓reduceDIte,
      Option.getD_some]
  have hval_or : ∀ i (hi : i < m),
      OracleCircuit.lookup (ac0EvalGates x gs []) (n + i) =
        decide (∃ j : Fin k, blockUnflatten z ⟨i, hi⟩ j = true) := by
    intro i hi
    rw [ac0EvalGates_lookup_at x gs (n + i) (by omega), hget_or i hi]
    simp only [AC0GateOp.eval, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, htrue⟩
      have hs_lt : i * k + j < n := by
        calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
          _ = (i + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k hi
      rw [ac0EvalGates_lookup_take x gs (n + i) _ (by omega) (by omega),
        hval_in _ hs_lt] at htrue
      exact ⟨⟨j, hj⟩, htrue⟩
    · rintro ⟨j, hj⟩
      refine ⟨j.val, j.isLt, ?_⟩
      have hs_lt : i * k + j.val < n := by
        calc i * k + j.val < i * k + k := Nat.add_lt_add_left j.isLt _
          _ = (i + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k hi
      rw [ac0EvalGates_lookup_take x gs (n + i) _ (by omega) (by omega),
        hval_in _ hs_lt]
      exact hj
  change OracleCircuit.lookup (ac0EvalGates x gs []) (n + m) = mpBool m z
  rw [ac0EvalGates_lookup_at x gs (n + m) (by omega), hget_top]
  simp only [topGate, AC0GateOp.eval, List.all_map, Function.comp_def, mpBool]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rw [ac0EvalGates_lookup_take x gs (n + m) (n + i.val) (by omega) (by omega),
      hval_or i.val i.isLt, decide_eq_true_eq] at hi
    exact hi
  · intro h i hi
    rw [ac0EvalGates_lookup_take x gs (n + m) (n + i) (by omega) (by omega),
      hval_or i hi, decide_eq_true_eq]
    exact h ⟨i, hi⟩

/-- Total Boolean input length `4 m³ (2^b + b + 1)` of the explicit bit-encoded pattern-matrix
lifted Minsky–Papert function `PM(n * 2^b, n, mpBool m)`. -/
def rs10LiftedInputLen (m b : ℕ) : ℕ :=
  m * (4 * m ^ 2) * (2 ^ b + b + 1)

/-- Explicit bit-vector encoding of a pattern-matrix input pair `(x, (V, w))` into
`Fin (rs10LiftedInputLen m b) → Bool`: for each base coordinate `p : Fin (m * (4 * m^2))`,
stores the `2^b` bits `x p s`, the `b` binary bits of `V p : Fin (2^b)`, and the mask bit `w p`. -/
def pmEncodeVec (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) : Fin (rs10LiftedInputLen m b) → Bool :=
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  fun idx =>
    let p : Fin (m * (4 * m ^ 2)) :=
      ⟨idx.val / L, Nat.div_lt_of_lt_mul (Nat.mul_comm _ L ▸ idx.isLt)⟩
    let off := idx.val % L
    if h1 : off < 2 ^ b then x p ⟨off, h1⟩
    else if off < 2 ^ b + b then (vw.1 p).val.testBit (off - 2 ^ b)
    else vw.2 p

/-- Word encoding `List.ofFn (pmEncodeVec m b x vw)` of length `rs10LiftedInputLen m b`. -/
def pmEncodeWord (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) : Word :=
  List.ofFn (pmEncodeVec m b x vw)

/-- Lookup lemmas for `pmEncodeWord`: reading `x p s`, bit `c` of `vw.1 p`, and `vw.2 p`. -/
private theorem pmEncodeWord_lookup_x (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) (p : Fin (m * (4 * m ^ 2))) (s : Fin (2 ^ b)) :
    OracleCircuit.lookup (pmEncodeWord m b x vw) (p.val * (2 ^ b + b + 1) + s.val) = x p s := by
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  have hsL : s.val < L := lt_of_lt_of_le s.isLt (by omega)
  have hidx : p.val * L + s.val < rs10LiftedInputLen m b := by
    calc p.val * L + s.val < p.val * L + L := Nat.add_lt_add_left hsL _
      _ = (p.val + 1) * L := (Nat.succ_mul _ _).symm
      _ ≤ m * (4 * m ^ 2) * L := Nat.mul_le_mul_right L p.isLt
  have hlen : p.val * L + s.val < (pmEncodeWord m b x vw).length := by
    simpa [pmEncodeWord] using hidx
  rw [OracleCircuit.lookup, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [pmEncodeWord, List.getElem_ofFn, pmEncodeVec]
  have hdiv : (p.val * L + s.val) / L = p.val := by
    rw [Nat.mul_comm p.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt hsL, Nat.add_zero]
  have hmod : (p.val * L + s.val) % L = s.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsL]
  change (if h1 : (p.val * L + s.val) % L < 2 ^ b then
      x ⟨(p.val * L + s.val) / L, _⟩ ⟨(p.val * L + s.val) % L, h1⟩
    else if (p.val * L + s.val) % L < 2 ^ b + b then
      (vw.1 ⟨(p.val * L + s.val) / L, _⟩).val.testBit ((p.val * L + s.val) % L - 2 ^ b)
    else vw.2 ⟨(p.val * L + s.val) / L, _⟩) = x p s
  have h1 : (p.val * L + s.val) % L < 2 ^ b := by rw [hmod]; exact s.isLt
  simp only [h1, ↓reduceDIte]
  exact congr (congrArg x (Fin.ext hdiv)) (Fin.ext hmod)

private theorem pmEncodeWord_lookup_V (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) (p : Fin (m * (4 * m ^ 2))) (c : ℕ) (hc : c < b) :
    OracleCircuit.lookup (pmEncodeWord m b x vw) (p.val * (2 ^ b + b + 1) + 2 ^ b + c) =
      (vw.1 p).val.testBit c := by
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  have hoffL : 2 ^ b + c < L := by omega
  have hidx : p.val * L + (2 ^ b + c) < rs10LiftedInputLen m b := by
    calc p.val * L + (2 ^ b + c) < p.val * L + L := Nat.add_lt_add_left hoffL _
      _ = (p.val + 1) * L := (Nat.succ_mul _ _).symm
      _ ≤ m * (4 * m ^ 2) * L := Nat.mul_le_mul_right L p.isLt
  have heq : p.val * L + 2 ^ b + c = p.val * L + (2 ^ b + c) := by omega
  rw [heq]
  have hlen : p.val * L + (2 ^ b + c) < (pmEncodeWord m b x vw).length := by
    simpa [pmEncodeWord] using hidx
  rw [OracleCircuit.lookup, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [pmEncodeWord, List.getElem_ofFn, pmEncodeVec]
  have hdiv : (p.val * L + (2 ^ b + c)) / L = p.val := by
    rw [Nat.mul_comm p.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt hoffL, Nat.add_zero]
  have hmod : (p.val * L + (2 ^ b + c)) % L = 2 ^ b + c := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoffL]
  change (if h1 : (p.val * L + (2 ^ b + c)) % L < 2 ^ b then
      x ⟨(p.val * L + (2 ^ b + c)) / L, _⟩ ⟨(p.val * L + (2 ^ b + c)) % L, h1⟩
    else if (p.val * L + (2 ^ b + c)) % L < 2 ^ b + b then
      (vw.1 ⟨(p.val * L + (2 ^ b + c)) / L, _⟩).val.testBit ((p.val * L + (2 ^ b + c)) % L - 2 ^ b)
    else vw.2 ⟨(p.val * L + (2 ^ b + c)) / L, _⟩) = (vw.1 p).val.testBit c
  have hnot1 : ¬ (2 ^ b + c < 2 ^ b) := by omega
  have h2 : 2 ^ b + c < 2 ^ b + b := by omega
  simp only [hmod, hnot1, ↓reduceDIte, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  exact congrArg (fun q : Fin (m * (4 * m ^ 2)) => (vw.1 q).val.testBit c) (Fin.ext hdiv)

private theorem pmEncodeWord_lookup_w (m b : ℕ) (x : PMRow (m * (4 * m ^ 2)) (2 ^ b))
    (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)) (p : Fin (m * (4 * m ^ 2))) :
    OracleCircuit.lookup (pmEncodeWord m b x vw) (p.val * (2 ^ b + b + 1) + 2 ^ b + b) =
      vw.2 p := by
  let L := 2 ^ b + b + 1
  have hL : 0 < L := by positivity
  have hoffL : 2 ^ b + b < L := by omega
  have hidx : p.val * L + (2 ^ b + b) < rs10LiftedInputLen m b := by
    calc p.val * L + (2 ^ b + b) < p.val * L + L := Nat.add_lt_add_left hoffL _
      _ = (p.val + 1) * L := (Nat.succ_mul _ _).symm
      _ ≤ m * (4 * m ^ 2) * L := Nat.mul_le_mul_right L p.isLt
  have heq : p.val * L + 2 ^ b + b = p.val * L + (2 ^ b + b) := by omega
  rw [heq]
  have hlen : p.val * L + (2 ^ b + b) < (pmEncodeWord m b x vw).length := by
    simpa [pmEncodeWord] using hidx
  rw [OracleCircuit.lookup, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [pmEncodeWord, List.getElem_ofFn, pmEncodeVec]
  have hdiv : (p.val * L + (2 ^ b + b)) / L = p.val := by
    rw [Nat.mul_comm p.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt hoffL, Nat.add_zero]
  have hmod : (p.val * L + (2 ^ b + b)) % L = 2 ^ b + b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoffL]
  change (if h1 : (p.val * L + (2 ^ b + b)) % L < 2 ^ b then
      x ⟨(p.val * L + (2 ^ b + b)) / L, _⟩ ⟨(p.val * L + (2 ^ b + b)) % L, h1⟩
    else if (p.val * L + (2 ^ b + b)) % L < 2 ^ b + b then
      (vw.1 ⟨(p.val * L + (2 ^ b + b)) / L, _⟩).val.testBit ((p.val * L + (2 ^ b + b)) % L - 2 ^ b)
    else vw.2 ⟨(p.val * L + (2 ^ b + b)) / L, _⟩) = vw.2 p
  have hnot1 : ¬ ((p.val * L + (2 ^ b + b)) % L < 2 ^ b) := by rw [hmod]; omega
  have hnot2 : ¬ ((p.val * L + (2 ^ b + b)) % L < 2 ^ b + b) := by rw [hmod]; omega
  simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
  exact congrArg vw.2 (Fin.ext hdiv)

/-- Two natural numbers `< 2^b` are equal iff they agree on all bit positions `< b`. -/
private theorem eq_of_testBit_lt {b u v : ℕ} (hu : u < 2 ^ b) (hv : v < 2 ^ b)
    (h : ∀ c < b, u.testBit c = v.testBit c) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < b
  · exact h c hc
  · have hge : b ≤ c := Nat.le_of_not_lt hc
    have hpow : 2 ^ b ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow)]

/-- Explicit depth-3 `AC⁰` circuit (`AND_m ∘ OR_{4 m² · 2^{b+1}} ∘ AND_{b+2}`, `mod3`-free)
computing the pattern-matrix lifted Minsky–Papert function `mpBool m (pmExtract x vw)` from the
`N = 4 m³ (2^b + b + 1)`-bit encoding `pmEncodeWord m b x vw`. -/
def rs10LiftedAC0Circuit (m b : ℕ) : AC0Circuit :=
  let n := m * (4 * m ^ 2)
  let t := 2 ^ b
  let L := t + b + 1
  let N := n * L
  let litWire (idx : ℕ) (pos : Bool) : ℕ := if pos then idx else N + idx
  let inGates := (List.range N).map AC0GateOp.input
  let negGates := (List.range N).map AC0GateOp.neg
  let layer1 := (List.range (n * (t * 2))).map fun q =>
    let p := q / (t * 2)
    let rem := q % (t * 2)
    let s := rem / 2
    let wb := rem % 2
    AC0GateOp.andGate
      ([litWire (p * L + s) (decide (wb = 0)),
        litWire (p * L + t + b) (decide (wb = 1))] ++
        (List.range b).map fun c => litWire (p * L + t + c) (s.testBit c))
  let layer2 := (List.range m).map fun i =>
    AC0GateOp.orGate
      ((List.range (4 * m ^ 2 * (t * 2))).map fun d =>
        2 * N + i * (4 * m ^ 2 * (t * 2)) + d)
  let topGate := AC0GateOp.andGate
    ((List.range m).map fun i => 2 * N + n * (t * 2) + i)
  { varCount := N
    gates := inGates ++ negGates ++ layer1 ++ layer2 ++ [topGate]
    output := 2 * N + n * (t * 2) + m }

/-- Complete specification of `rs10LiftedAC0Circuit m b`: well-formed, `mod3`-free, depth `≤ 3`,
exact linear size `2 N + 2 n 2^b + m + 1 ≤ 4 N + m + 1`, and exact functional agreement with
`mpBool m (pmExtract x vw)` on every pattern-matrix pair `(x, vw)`. -/
theorem rs10LiftedAC0Circuit_spec (m b : ℕ) :
    (rs10LiftedAC0Circuit m b).WellFormed ∧
    (rs10LiftedAC0Circuit m b).gates.length =
      2 * rs10LiftedInputLen m b + m * (4 * m ^ 2) * (2 ^ b * 2) + m + 1 ∧
    (rs10LiftedAC0Circuit m b).depth ≤ 3 ∧
    (∀ g ∈ (rs10LiftedAC0Circuit m b).gates, ∀ srcs, g ≠ .mod3 srcs) ∧
    ∀ (x : PMRow (m * (4 * m ^ 2)) (2 ^ b)) (vw : PMCol (m * (4 * m ^ 2)) (2 ^ b)),
      (rs10LiftedAC0Circuit m b).eval (pmEncodeWord m b x vw) = mpBool m (pmExtract x vw) := by
  let n := m * (4 * m ^ 2)
  let k := 4 * m ^ 2
  let t := 2 ^ b
  let L := t + b + 1
  let N := n * L
  let M1 := n * (t * 2)
  let litWire (idx : ℕ) (pos : Bool) : ℕ := if pos then idx else N + idx
  let inGates := (List.range N).map AC0GateOp.input
  let negGates := (List.range N).map AC0GateOp.neg
  let layer1 := (List.range M1).map fun q =>
    let p := q / (t * 2)
    let rem := q % (t * 2)
    let s := rem / 2
    let wb := rem % 2
    AC0GateOp.andGate
      ([litWire (p * L + s) (decide (wb = 0)),
        litWire (p * L + t + b) (decide (wb = 1))] ++
        (List.range b).map fun c => litWire (p * L + t + c) (s.testBit c))
  let layer2 := (List.range m).map fun i =>
    AC0GateOp.orGate ((List.range (k * (t * 2))).map fun d => 2 * N + i * (k * (t * 2)) + d)
  let topGate := AC0GateOp.andGate ((List.range m).map fun i => 2 * N + M1 + i)
  let gs := inGates ++ negGates ++ layer1 ++ layer2 ++ [topGate]
  have ht_pos : 0 < t := by positivity
  have h2t_pos : 0 < t * 2 := by positivity
  have hlen_in : inGates.length = N := by simp [inGates]
  have hlen_neg : negGates.length = N := by simp [negGates]
  have hlen_l1 : layer1.length = M1 := by simp [layer1]
  have hlen_l2 : layer2.length = m := by simp [layer2]
  have hlen_gs : gs.length = 2 * N + M1 + m + 1 := by
    simp only [gs, List.length_append, hlen_in, hlen_neg, hlen_l1, hlen_l2, List.length_singleton]
    omega
  have hget_in : ∀ idx (h : idx < N), gs[idx]'(by omega) = AC0GateOp.input idx := by
    intro idx h
    have h1 : idx < (inGates ++ negGates ++ layer1 ++ layer2).length := by
      simp [hlen_in, hlen_neg, hlen_l1, hlen_l2]; omega
    have h2 : idx < (inGates ++ negGates ++ layer1).length := by
      simp [hlen_in, hlen_neg, hlen_l1]; omega
    have h3 : idx < (inGates ++ negGates).length := by simp [hlen_in, hlen_neg]; omega
    have h4 : idx < inGates.length := by omega
    simp only [gs, List.getElem_append_left h1, List.getElem_append_left h2,
      List.getElem_append_left h3, List.getElem_append_left h4, inGates, List.getElem_map,
      List.getElem_range]
  have hget_neg : ∀ idx (h : idx < N), gs[N + idx]'(by omega) = AC0GateOp.neg idx := by
    intro idx h
    have h1 : N + idx < (inGates ++ negGates ++ layer1 ++ layer2).length := by
      simp [hlen_in, hlen_neg, hlen_l1, hlen_l2]; omega
    have h2 : N + idx < (inGates ++ negGates ++ layer1).length := by
      simp [hlen_in, hlen_neg, hlen_l1]; omega
    have h3 : N + idx < (inGates ++ negGates).length := by simp [hlen_in, hlen_neg]; omega
    simp only [gs, List.getElem_append_left h1, List.getElem_append_left h2,
      List.getElem_append_left h3]
    rw [List.getElem_append_right (by omega : inGates.length ≤ N + idx)]
    simp only [hlen_in, Nat.add_sub_cancel_left, negGates, List.getElem_map, List.getElem_range]
  have hget_l1 : ∀ q (hq : q < M1),
      gs[2 * N + q]'(by omega) =
        let p := q / (t * 2)
        let rem := q % (t * 2)
        let s := rem / 2
        let wb := rem % 2
        AC0GateOp.andGate
          ([litWire (p * L + s) (decide (wb = 0)),
            litWire (p * L + t + b) (decide (wb = 1))] ++
            (List.range b).map fun c => litWire (p * L + t + c) (s.testBit c)) := by
    intro q hq
    have h1 : 2 * N + q < (inGates ++ negGates ++ layer1 ++ layer2).length := by
      simp [hlen_in, hlen_neg, hlen_l1, hlen_l2]; omega
    have h2 : 2 * N + q < (inGates ++ negGates ++ layer1).length := by
      simp [hlen_in, hlen_neg, hlen_l1]; omega
    simp only [gs, List.getElem_append_left h1, List.getElem_append_left h2]
    rw [List.getElem_append_right (by simp [hlen_in, hlen_neg]; omega)]
    have hsub : 2 * N + q - (inGates ++ negGates).length = q := by
      simp [hlen_in, hlen_neg]; omega
    simp only [hsub, layer1, List.getElem_map, List.getElem_range]
  have hget_l2 : ∀ i (hi : i < m),
      gs[2 * N + M1 + i]'(by omega) =
        AC0GateOp.orGate
          ((List.range (k * (t * 2))).map fun d => 2 * N + i * (k * (t * 2)) + d) := by
    intro i hi
    have h1 : 2 * N + M1 + i < (inGates ++ negGates ++ layer1 ++ layer2).length := by
      simp [hlen_in, hlen_neg, hlen_l1, hlen_l2]; omega
    simp only [gs, List.getElem_append_left h1]
    rw [List.getElem_append_right (by simp [hlen_in, hlen_neg, hlen_l1]; omega)]
    have hsub : 2 * N + M1 + i - (inGates ++ negGates ++ layer1).length = i := by
      simp [hlen_in, hlen_neg, hlen_l1]; omega
    simp only [hsub, layer2, List.getElem_map, List.getElem_range]
  have hget_top : gs[2 * N + M1 + m]'(by omega) = topGate := by
    simp only [gs]
    rw [List.getElem_append_right (by simp [hlen_in, hlen_neg, hlen_l1, hlen_l2]; omega)]
    simp
  have hlit_lt : ∀ idx pos, idx < N → litWire idx pos < 2 * N := by
    intro idx pos h; dsimp only [litWire]; split_ifs <;> omega
  have hwf : (rs10LiftedAC0Circuit m b).WellFormed := by
    refine ⟨by change 2 * N + M1 + m < gs.length; omega, fun idx => ?_⟩
    have hidx : idx.val < gs.length := idx.isLt
    change (gs[idx.val]'hidx).valid N idx.val = true
    by_cases h0 : idx.val < N
    · rw [hget_in idx.val h0]; simp [AC0GateOp.valid, h0]
    · by_cases h1 : idx.val < 2 * N
      · have hsub : idx.val - N < N := by omega
        have hgi : gs[idx.val]'hidx = AC0GateOp.neg (idx.val - N) := by
          have heq : gs[idx.val]'hidx = gs[N + (idx.val - N)]'(by omega) := by congr 1; omega
          rw [heq, hget_neg (idx.val - N) hsub]
        rw [hgi]; simp [AC0GateOp.valid]; omega
      · by_cases h2 : idx.val < 2 * N + M1
        · let q := idx.val - 2 * N
          have hq : q < M1 := by omega
          have hgi : gs[idx.val]'hidx = gs[2 * N + q]'(by omega) := by
            congr 1; omega
          rw [hgi, hget_l1 q hq]
          simp only [AC0GateOp.valid, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
            List.all_map, List.all_eq_true, Function.comp_apply, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq]
          have hp_lt : q / (t * 2) < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n (t * 2) ▸ hq)
          have hrem_lt : q % (t * 2) < t * 2 := Nat.mod_lt q h2t_pos
          have hs_lt : (q % (t * 2)) / 2 < t :=
            Nat.div_lt_of_lt_mul (Nat.mul_comm t 2 ▸ hrem_lt)
          have hbase : ∀ off < L, q / (t * 2) * L + off < N := fun off hoff => by
            calc q / (t * 2) * L + off < q / (t * 2) * L + L := Nat.add_lt_add_left hoff _
              _ = (q / (t * 2) + 1) * L := (Nat.succ_mul _ _).symm
              _ ≤ n * L := Nat.mul_le_mul_right L hp_lt
          refine ⟨⟨?_, ?_⟩, fun c hc => ?_⟩
          · exact lt_of_lt_of_le (hlit_lt _ _ (hbase _ (by omega))) (by omega)
          · have : q / (t * 2) * L + t + b = q / (t * 2) * L + (t + b) := by omega
            rw [this]
            exact lt_of_lt_of_le (hlit_lt _ _ (hbase _ (by omega))) (by omega)
          · have : q / (t * 2) * L + t + c = q / (t * 2) * L + (t + c) := by omega
            rw [this]
            exact lt_of_lt_of_le (hlit_lt _ _ (hbase _ (by omega))) (by omega)
        · by_cases h3 : idx.val < 2 * N + M1 + m
          · let i := idx.val - (2 * N + M1)
            have hi : i < m := by omega
            have hgi : gs[idx.val]'hidx = gs[2 * N + M1 + i]'(by omega) := by
              congr 1; omega
            rw [hgi, hget_l2 i hi]
            simp only [AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_apply,
              List.mem_range, decide_eq_true_eq]
            intro d hd
            have hmul : i * (k * (t * 2)) + d < M1 := by
              calc i * (k * (t * 2)) + d < i * (k * (t * 2)) + k * (t * 2) := Nat.add_lt_add_left hd _
                _ = (i + 1) * (k * (t * 2)) := (Nat.succ_mul _ _).symm
                _ ≤ m * (k * (t * 2)) := Nat.mul_le_mul_right _ hi
                _ = n * (t * 2) := by dsimp only [n, k]; ring
            omega
          · have hgi : gs[idx.val]'hidx = topGate := by
              have heq : gs[idx.val]'hidx = gs[2 * N + M1 + m]'(by omega) := by congr 1; omega
              rw [heq, hget_top]
            rw [hgi]
            simp only [topGate, AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_apply,
              List.mem_range, decide_eq_true_eq]
            intro i hi; omega
  have hdep0 : ∀ idx (h : idx < 2 * N), (ac0Depths gs).getD idx 0 = 0 := by
    intro idx h
    rw [ac0Depths_getD_at gs idx (by omega)]
    by_cases h0 : idx < N
    · rw [hget_in idx h0]; rfl
    · have hsub : idx - N < N := by omega
      have hgi : gs[idx]'(by omega) = AC0GateOp.neg (idx - N) := by
        convert hget_neg (idx - N) hsub using 2; omega
      rw [hgi]
      simp only [ac0GateDepth]
      rw [ac0Depths_getD_take gs idx (idx - N) (by omega) (by omega),
        ac0Depths_getD_at gs (idx - N) (by omega), hget_in (idx - N) hsub]
      rfl
  have hdep1 : ∀ q (hq : q < M1), (ac0Depths gs).getD (2 * N + q) 0 ≤ 1 := by
    intro q hq
    rw [ac0Depths_getD_at gs (2 * N + q) (by omega), hget_l1 q hq]
    simp only [ac0GateDepth]
    suffices h0 : (([litWire (q / (t * 2) * L + q % (t * 2) / 2) (decide (q % (t * 2) % 2 = 0)),
        litWire (q / (t * 2) * L + t + b) (decide (q % (t * 2) % 2 = 1))] ++
        (List.range b).map fun c => litWire (q / (t * 2) * L + t + c) ((q % (t * 2) / 2).testBit c)).foldl
        (fun acc s => max acc ((ac0Depths (gs.take (2 * N + q))).getD s 0)) 0) ≤ 0 by omega
    have hp_lt : q / (t * 2) < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n (t * 2) ▸ hq)
    have hrem_lt : q % (t * 2) < t * 2 := Nat.mod_lt q h2t_pos
    have hs_lt : (q % (t * 2)) / 2 < t := Nat.div_lt_of_lt_mul (Nat.mul_comm t 2 ▸ hrem_lt)
    have hbase : ∀ off < L, q / (t * 2) * L + off < N := fun off hoff => by
      calc q / (t * 2) * L + off < q / (t * 2) * L + L := Nat.add_lt_add_left hoff _
        _ = (q / (t * 2) + 1) * L := (Nat.succ_mul _ _).symm
        _ ≤ n * L := Nat.mul_le_mul_right L hp_lt
    refine foldl_max_map_le _ _ 0 0 le_rfl fun s hs => ?_
    have hs_lt2 : s < 2 * N := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hs
      rcases hs with (rfl | rfl) | ⟨c, hc, rfl⟩
      · exact hlit_lt _ _ (hbase _ (by omega))
      · have : q / (t * 2) * L + t + b = q / (t * 2) * L + (t + b) := by omega
        rw [this]; exact hlit_lt _ _ (hbase _ (by omega))
      · have : q / (t * 2) * L + t + c = q / (t * 2) * L + (t + c) := by omega
        rw [this]; exact hlit_lt _ _ (hbase _ (by omega))
    rw [ac0Depths_getD_take gs (2 * N + q) s (by omega) (by omega), hdep0 s hs_lt2]
  have hdep2 : ∀ i (hi : i < m), (ac0Depths gs).getD (2 * N + M1 + i) 0 ≤ 2 := by
    intro i hi
    rw [ac0Depths_getD_at gs (2 * N + M1 + i) (by omega), hget_l2 i hi]
    simp only [ac0GateDepth]
    suffices h1 : (((List.range (k * (t * 2))).map fun d => 2 * N + i * (k * (t * 2)) + d).foldl
        (fun acc s => max acc ((ac0Depths (gs.take (2 * N + M1 + i))).getD s 0)) 0) ≤ 1 by omega
    refine foldl_max_map_le _ _ 0 1 (by omega) fun s hs => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
    have hd' : d < k * (t * 2) := List.mem_range.mp hd
    have hmul : i * (k * (t * 2)) + d < M1 := by
      calc i * (k * (t * 2)) + d < i * (k * (t * 2)) + k * (t * 2) := Nat.add_lt_add_left hd' _
        _ = (i + 1) * (k * (t * 2)) := (Nat.succ_mul _ _).symm
        _ ≤ m * (k * (t * 2)) := Nat.mul_le_mul_right _ hi
        _ = n * (t * 2) := by dsimp only [n, k]; ring
    have heq : 2 * N + i * (k * (t * 2)) + d = 2 * N + (i * (k * (t * 2)) + d) := by omega
    rw [heq, ac0Depths_getD_take gs (2 * N + M1 + i) _ (by omega) (by omega)]
    exact hdep1 _ hmul
  have hdep_top : (ac0Depths gs).getD (2 * N + M1 + m) 0 ≤ 3 := by
    rw [ac0Depths_getD_at gs (2 * N + M1 + m) (by omega), hget_top]
    simp only [topGate, ac0GateDepth]
    suffices h2 : (((List.range m).map fun i => 2 * N + M1 + i).foldl
        (fun acc s => max acc ((ac0Depths (gs.take (2 * N + M1 + m))).getD s 0)) 0) ≤ 2 by omega
    refine foldl_max_map_le _ _ 0 2 (by omega) fun s hs => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi' : i < m := List.mem_range.mp hi
    rw [ac0Depths_getD_take gs (2 * N + M1 + m) (2 * N + M1 + i) (by omega) (by omega)]
    exact hdep2 i hi'
  have hdepth : (rs10LiftedAC0Circuit m b).depth ≤ 3 := by
    let ds := ac0Depths gs
    change ds.foldl max 0 ≤ 3
    rw [foldl_max_le_iff]
    refine ⟨by omega, fun a ha => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
    have hidx' : idx < gs.length := by
      dsimp only [ds] at hidx
      rwa [ac0Depths_length_aux] at hidx
    have hget : ds[idx]'hidx = ds.getD idx 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    change (ac0Depths gs).getD idx 0 ≤ 3
    by_cases h0 : idx < 2 * N
    · rw [hdep0 idx h0]; omega
    · by_cases h1 : idx < 2 * N + M1
      · have hq := hdep1 (idx - 2 * N) (by omega)
        have hidx_eq : idx = 2 * N + (idx - 2 * N) := by omega
        rw [hidx_eq]; omega
      · by_cases h2 : idx < 2 * N + M1 + m
        · have hi := hdep2 (idx - (2 * N + M1)) (by omega)
          have hidx_eq : idx = 2 * N + M1 + (idx - (2 * N + M1)) := by omega
          rw [hidx_eq]; omega
        · have heq : idx = 2 * N + M1 + m := by omega
          rw [heq]; exact hdep_top
  have hnomod : ∀ g ∈ (rs10LiftedAC0Circuit m b).gates, ∀ srcs, g ≠ .mod3 srcs := by
    intro g hg srcs
    change g ∈ inGates ++ negGates ++ layer1 ++ layer2 ++ [topGate] at hg
    simp only [List.mem_append, List.mem_singleton, inGates, negGates, layer1, layer2, topGate,
      List.mem_map] at hg
    rcases hg with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) <;> nofun
  refine ⟨hwf, hlen_gs, hdepth, hnomod, fun x vw => ?_⟩
  let w := pmEncodeWord m b x vw
  have hval_in : ∀ idx (h : idx < N),
      OracleCircuit.lookup (ac0EvalGates w gs []) idx = OracleCircuit.lookup w idx := by
    intro idx h
    rw [ac0EvalGates_lookup_at w gs idx (by omega), hget_in idx h]
    rfl
  have hval_neg : ∀ idx (h : idx < N),
      OracleCircuit.lookup (ac0EvalGates w gs []) (N + idx) = !(OracleCircuit.lookup w idx) := by
    intro idx h
    rw [ac0EvalGates_lookup_at w gs (N + idx) (by omega), hget_neg idx h]
    simp only [AC0GateOp.eval]
    rw [ac0EvalGates_lookup_take w gs (N + idx) idx (by omega) (by omega), hval_in idx h]
  have hval_lit : ∀ idx pos (h : idx < N),
      OracleCircuit.lookup (ac0EvalGates w gs []) (litWire idx pos) =
        (OracleCircuit.lookup w idx == pos) := by
    intro idx pos h
    dsimp only [litWire]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, hval_neg idx h]
      cases OracleCircuit.lookup w idx <;> rfl
    · simp only [↓reduceIte, hval_in idx h]
      cases OracleCircuit.lookup w idx <;> rfl
  have hval_l1 : ∀ (p : Fin n) (s : Fin t) (wb : ℕ) (hwb : wb < 2),
      OracleCircuit.lookup (ac0EvalGates w gs []) (2 * N + (p.val * (t * 2) + s.val * 2 + wb)) = true ↔
        (vw.1 p = s ∧ x p s = decide (wb = 0) ∧ vw.2 p = decide (wb = 1)) := by
    intro p s wb hwb
    let q := p.val * (t * 2) + s.val * 2 + wb
    have hq_lt : q < M1 := by
      have hrem : s.val * 2 + wb < t * 2 := by omega
      calc p.val * (t * 2) + s.val * 2 + wb = p.val * (t * 2) + (s.val * 2 + wb) := by omega
        _ < p.val * (t * 2) + t * 2 := Nat.add_lt_add_left hrem _
        _ = (p.val + 1) * (t * 2) := (Nat.succ_mul _ _).symm
        _ ≤ n * (t * 2) := Nat.mul_le_mul_right _ p.isLt
    have hdiv_p : q / (t * 2) = p.val := by
      have hrem : s.val * 2 + wb < t * 2 := by omega
      have heq : q = (t * 2) * p.val + (s.val * 2 + wb) := by dsimp only [q]; ring
      rw [heq, Nat.mul_add_div h2t_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod_rem : q % (t * 2) = s.val * 2 + wb := by
      have hrem : s.val * 2 + wb < t * 2 := by omega
      have heq : q = p.val * (t * 2) + (s.val * 2 + wb) := by omega
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
    have hdiv_s : (q % (t * 2)) / 2 = s.val := by
      rw [hmod_rem]; omega
    have hmod_wb : (q % (t * 2)) % 2 = wb := by
      rw [hmod_rem]; omega
    have hbase : ∀ off < L, p.val * L + off < N := fun off hoff => by
      calc p.val * L + off < p.val * L + L := Nat.add_lt_add_left hoff _
        _ = (p.val + 1) * L := (Nat.succ_mul _ _).symm
        _ ≤ n * L := Nat.mul_le_mul_right L p.isLt
    rw [ac0EvalGates_lookup_at w gs (2 * N + q) (by omega), hget_l1 q hq_lt]
    simp only [hdiv_p, hdiv_s, hmod_wb, AC0GateOp.eval, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp_apply,
      List.mem_range]
    have hl1 : OracleCircuit.lookup (ac0EvalGates w (gs.take (2 * N + q)) [])
        (litWire (p.val * L + s.val) (decide (wb = 0))) =
        (x p s == decide (wb = 0)) := by
      rw [ac0EvalGates_lookup_take w gs (2 * N + q) _
        (lt_of_lt_of_le (hlit_lt _ _ (hbase _ (by omega))) (by omega)) (by omega),
        hval_lit _ _ (hbase _ (by omega)), pmEncodeWord_lookup_x m b x vw p s]
    have hl2 : OracleCircuit.lookup (ac0EvalGates w (gs.take (2 * N + q)) [])
        (litWire (p.val * L + t + b) (decide (wb = 1))) =
        (vw.2 p == decide (wb = 1)) := by
      have hidx : p.val * L + t + b < N := by
        have : p.val * L + t + b = p.val * L + (t + b) := by omega
        rw [this]; exact hbase _ (by omega)
      rw [ac0EvalGates_lookup_take w gs (2 * N + q) _
        (lt_of_lt_of_le (hlit_lt _ _ hidx) (by omega)) (by omega),
        hval_lit _ _ hidx, pmEncodeWord_lookup_w m b x vw p]
    have hl3 : ∀ c < b, OracleCircuit.lookup (ac0EvalGates w (gs.take (2 * N + q)) [])
        (litWire (p.val * L + t + c) (s.val.testBit c)) =
        ((vw.1 p).val.testBit c == s.val.testBit c) := by
      intro c hc
      have hidx : p.val * L + t + c < N := by
        have : p.val * L + t + c = p.val * L + (t + c) := by omega
        rw [this]; exact hbase _ (by omega)
      rw [ac0EvalGates_lookup_take w gs (2 * N + q) _
        (lt_of_lt_of_le (hlit_lt _ _ hidx) (by omega)) (by omega),
        hval_lit _ _ hidx, pmEncodeWord_lookup_V m b x vw p c hc]
    rw [hl1, hl2]
    constructor
    · rintro ⟨⟨hx, hw⟩, hbits⟩
      refine ⟨Fin.ext (eq_of_testBit_lt (vw.1 p).isLt s.isLt fun c hc => ?_),
        beq_iff_eq.mp hx, beq_iff_eq.mp hw⟩
      have hbc := hbits c hc
      rw [hl3 c hc] at hbc
      exact beq_iff_eq.mp hbc
    · rintro ⟨hV, hx, hw⟩
      refine ⟨⟨beq_iff_eq.mpr hx, beq_iff_eq.mpr hw⟩, fun c hc => ?_⟩
      rw [hl3 c hc, hV]
      exact beq_iff_eq.mpr rfl
  have hval_l2 : ∀ i (hi : i < m),
      OracleCircuit.lookup (ac0EvalGates w gs []) (2 * N + M1 + i) = true ↔
        ∃ j : Fin k, blockUnflatten (pmExtract x vw) ⟨i, hi⟩ j = true := by
    intro i hi
    rw [ac0EvalGates_lookup_at w gs (2 * N + M1 + i) (by omega), hget_l2 i hi]
    simp only [AC0GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, List.mem_range]
    constructor
    · rintro ⟨d, hd, htrue⟩
      have hmul : i * (k * (t * 2)) + d < M1 := by
        calc i * (k * (t * 2)) + d < i * (k * (t * 2)) + k * (t * 2) := Nat.add_lt_add_left hd _
          _ = (i + 1) * (k * (t * 2)) := (Nat.succ_mul _ _).symm
          _ ≤ m * (k * (t * 2)) := Nat.mul_le_mul_right _ hi
          _ = n * (t * 2) := by dsimp only [n, k]; ring
      rw [ac0EvalGates_lookup_take w gs (2 * N + M1 + i) _ (by omega) (by omega)] at htrue
      let jv := d / (t * 2)
      let rem := d % (t * 2)
      let sv := rem / 2
      let wb := rem % 2
      have hjv : jv < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k (t * 2) ▸ hd)
      have hrem : rem < t * 2 := Nat.mod_lt d h2t_pos
      have hsv : sv < t := Nat.div_lt_of_lt_mul (Nat.mul_comm t 2 ▸ hrem)
      have hwb : wb < 2 := Nat.mod_lt rem (by decide)
      let p : Fin n := ⟨i * k + jv, by
        calc i * k + jv < i * k + k := Nat.add_lt_add_left hjv _
          _ = (i + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k hi⟩
      have hqeq : 2 * N + i * (k * (t * 2)) + d = 2 * N + (p.val * (t * 2) + sv * 2 + wb) := by
        have hdm : d = jv * (t * 2) + rem := by
          dsimp only [jv, rem]; rw [Nat.mul_comm]; exact (Nat.div_add_mod d (t * 2)).symm
        have hrm : rem = sv * 2 + wb := by
          dsimp only [sv, wb]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rem 2).symm
        dsimp only [p]; rw [hdm, hrm]; ring
      rw [hqeq] at htrue
      obtain ⟨hV, hx, hw⟩ := (hval_l1 p ⟨sv, hsv⟩ wb hwb).mp htrue
      refine ⟨⟨jv, hjv⟩, ?_⟩
      change xor (x p (vw.1 p)) (vw.2 p) = true
      rw [hV, hx, hw]
      interval_cases wb <;> rfl
    · rintro ⟨j, hj⟩
      let p : Fin n := ⟨i * k + j.val, by
        calc i * k + j.val < i * k + k := Nat.add_lt_add_left j.isLt _
          _ = (i + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k hi⟩
      let s : Fin t := vw.1 p
      let wb : ℕ := if vw.2 p then 1 else 0
      have hwb : wb < 2 := by dsimp only [wb]; split_ifs <;> omega
      let d := j.val * (t * 2) + s.val * 2 + wb
      have hd : d < k * (t * 2) := by
        have hrem : s.val * 2 + wb < t * 2 := by omega
        calc j.val * (t * 2) + s.val * 2 + wb = j.val * (t * 2) + (s.val * 2 + wb) := by omega
          _ < j.val * (t * 2) + t * 2 := Nat.add_lt_add_left hrem _
          _ = (j.val + 1) * (t * 2) := (Nat.succ_mul _ _).symm
          _ ≤ k * (t * 2) := Nat.mul_le_mul_right _ j.isLt
      have hmul : i * (k * (t * 2)) + d < M1 := by
        calc i * (k * (t * 2)) + d < i * (k * (t * 2)) + k * (t * 2) := Nat.add_lt_add_left hd _
          _ = (i + 1) * (k * (t * 2)) := (Nat.succ_mul _ _).symm
          _ ≤ m * (k * (t * 2)) := Nat.mul_le_mul_right _ hi
          _ = n * (t * 2) := by dsimp only [n, k]; ring
      refine ⟨d, hd, ?_⟩
      rw [ac0EvalGates_lookup_take w gs (2 * N + M1 + i) _ (by omega) (by omega)]
      have hqeq : 2 * N + i * (k * (t * 2)) + d = 2 * N + (p.val * (t * 2) + s.val * 2 + wb) := by
        dsimp only [d, p]; ring
      rw [hqeq, hval_l1 p s wb hwb]
      change xor (x p s) (vw.2 p) = true at hj
      refine ⟨rfl, ?_, ?_⟩
      · cases hwp : vw.2 p <;> cases hxp : x p s <;> simp [wb, hwp, hxp] at hj ⊢
      · cases hwp : vw.2 p <;> simp [wb, hwp]
  change OracleCircuit.lookup (ac0EvalGates w gs []) (2 * N + M1 + m) = mpBool m (pmExtract x vw)
  rw [ac0EvalGates_lookup_at w gs (2 * N + M1 + m) (by omega), hget_top]
  simp only [topGate, AC0GateOp.eval, List.all_map, Function.comp_def, mpBool]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rw [ac0EvalGates_lookup_take w gs (2 * N + M1 + m) (2 * N + M1 + i.val) (by omega) (by omega),
      hval_l2 i.val i.isLt] at hi
    exact hi
  · intro h i hi
    rw [ac0EvalGates_lookup_take w gs (2 * N + M1 + m) (2 * N + M1 + i) (by omega) (by omega),
      hval_l2 i hi]
    exact h ⟨i, hi⟩

/-! ## Section 2: Balanced Block-Weight Bulk & Elementary Tail Bound -/

/-- Block Hamming-weight profile `wtProfile m z i = |blockUnflatten z i|`. -/
def wtProfile (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) : Fin m → ℕ :=
  fun i => hammingWeight (blockUnflatten z i)

/-- Cardinality of the weight-`w` slice in `({0, 1}^{4 m²})^m`: `∏ i, C(4 m², w i)`. -/
noncomputable def sliceCard (m : ℕ) (w : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, (Nat.choose (4 * m ^ 2) (w i) : ℝ)

/-- Balanced block-weight profiles `a : Fin m → ℕ` with `m² ≤ a i ≤ 3 m²` for every block `i`. -/
def mpGoodProfile (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.Icc (m ^ 2) (3 * m ^ 2))

/-- Membership characterization for `mpGoodProfile m`. -/
theorem mem_mpGoodProfile_iff (m : ℕ) (a : Fin m → ℕ) :
    a ∈ mpGoodProfile m ↔ ∀ i : Fin m, m ^ 2 ≤ a i ∧ a i ≤ 3 * m ^ 2 := by
  simp [mpGoodProfile, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The good input bulk `mpGoodInputs m`: inputs whose block weights lie in `[m², 3 m²]`. -/
def mpGoodInputs (m : ℕ) : Finset (Fin (m * (4 * m ^ 2)) → Bool) :=
  Finset.univ.filter fun z => wtProfile m z ∈ mpGoodProfile m

/-- The exceptional set `mpBadInputs m := univ \ mpGoodInputs m`. -/
def mpBadInputs (m : ℕ) : Finset (Fin (m * (4 * m ^ 2)) → Bool) :=
  Finset.univ \ mpGoodInputs m

/-- Every input in `mpGoodInputs m` satisfies `mpBool m z = true` whenever `1 ≤ m`. -/
theorem mpBool_eq_true_of_mem_good {m : ℕ} (hm : 1 ≤ m) {z : Fin (m * (4 * m ^ 2)) → Bool}
    (hz : z ∈ mpGoodInputs m) : mpBool m z = true := by
  rw [mpBool_eq_true_iff_pos_wt]
  intro i
  have ha := (mem_mpGoodProfile_iff m (wtProfile m z)).mp (Finset.mem_filter.mp hz).2 i
  have hm2 : 0 < m ^ 2 := Nat.pow_pos (by omega)
  exact lt_of_lt_of_le hm2 ha.1

/-- Exact cardinality of `{v : Fin k → Bool | hammingWeight v = w}` equals `Nat.choose k w`. -/
theorem card_weight_eq (k w : ℕ) :
    (Finset.univ.filter fun v : Fin k → Bool => hammingWeight v = w).card = Nat.choose k w := by
  let e : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun v => Finset.univ.filter fun j => v j = true
      invFun := fun A j => decide (j ∈ A)
      left_inv := fun v => funext fun j => by cases h : v j <;> simp [h]
      right_inv := fun A => by ext j; simp }
  have hbij : (Finset.univ.filter fun v : Fin k → Bool => hammingWeight v = w).card =
      (Finset.powersetCard w (Finset.univ : Finset (Fin k))).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨e.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply A⟩
      have : Finset.univ.filter (fun j : Fin k => e.symm A j = true) = A := by ext j; simp [e]
      dsimp only [hammingWeight]; rw [this]; exact hA.2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `{z : Fin (m * (4 * m²)) → Bool | wtProfile m z = w}` equals
`∏ i, Nat.choose (4 * m²) (w i)`. -/
theorem card_wtProfile_eq (m : ℕ) (w : Fin m → ℕ) :
    ((Finset.univ.filter fun z : Fin (m * (4 * m ^ 2)) → Bool => wtProfile m z = w).card : ℝ) =
      sliceCard m w := by
  let k := 4 * m ^ 2
  let e : (Fin (m * k) → Bool) ≃ (Fin m → Fin k → Bool) :=
    { toFun := blockUnflatten
      invFun := blockFlatten
      left_inv := blockFlatten_unflatten
      right_inv := blockUnflatten_flatten }
  have hcard : (Finset.univ.filter fun z : Fin (m * k) → Bool => wtProfile m z = w).card =
      (Fintype.piFinset fun i : Fin m =>
        Finset.univ.filter fun v : Fin k → Bool => hammingWeight v = w i).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      have hzw := (Finset.mem_filter.mp hz).2
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hzw i⟩
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro u hu
      rw [Fintype.mem_piFinset] at hu
      refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply u⟩
      funext i
      change hammingWeight (blockUnflatten (blockFlatten u) i) = w i
      rw [blockUnflatten_flatten]
      exact (Finset.mem_filter.mp (hu i)).2
  rw [hcard, Fintype.card_piFinset]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [card_weight_eq]

/-- Exact sum of slice cardinalities over `mpGoodProfile m` equals `(mpGoodInputs m).card`. -/
theorem sum_sliceCard_good (m : ℕ) :
    (∑ a ∈ mpGoodProfile m, sliceCard m a) = ((mpGoodInputs m).card : ℝ) := by
  have hpart : (mpGoodInputs m).card =
      ∑ a ∈ mpGoodProfile m,
        (Finset.univ.filter fun z : Fin (m * (4 * m ^ 2)) → Bool => wtProfile m z = a).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [mpGoodInputs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨wtProfile m z, h, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun z h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  push_cast
  refine Finset.sum_congr rfl fun a _ => (card_wtProfile_eq m a).symm

/-- Elementary lower-tail binomial bound:
`∑_{w < m²} C(4 m², w) ≤ (256 / 27)^(m²)`. -/
theorem binom_lower_tail_le (m : ℕ) :
    (∑ w ∈ Finset.range (m ^ 2), (Nat.choose (4 * m ^ 2) w : ℝ)) ≤
      (256 / 27 : ℝ) ^ (m ^ 2) := by
  have h1 : (1 / 3 : ℝ) ^ (m ^ 2) * (∑ w ∈ Finset.range (m ^ 2), (Nat.choose (4 * m ^ 2) w : ℝ)) ≤
      (4 / 3 : ℝ) ^ (4 * m ^ 2) := by
    rw [Finset.mul_sum]
    have hstep1 : (∑ w ∈ Finset.range (m ^ 2), (1 / 3 : ℝ) ^ (m ^ 2) * (Nat.choose (4 * m ^ 2) w : ℝ)) ≤
        ∑ w ∈ Finset.range (m ^ 2), (1 / 3 : ℝ) ^ w * (Nat.choose (4 * m ^ 2) w : ℝ) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hw_le : w ≤ m ^ 2 := le_of_lt (Finset.mem_range.mp hw)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw_le) (by positivity)
    have hsub : Finset.range (m ^ 2) ⊆ Finset.range (4 * m ^ 2 + 1) :=
      Finset.range_mono (by omega)
    have hstep2 : (∑ w ∈ Finset.range (m ^ 2), (1 / 3 : ℝ) ^ w * (Nat.choose (4 * m ^ 2) w : ℝ)) ≤
        ∑ w ∈ Finset.range (4 * m ^ 2 + 1), (1 / 3 : ℝ) ^ w * (Nat.choose (4 * m ^ 2) w : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hbinom : (∑ w ∈ Finset.range (4 * m ^ 2 + 1),
        (1 / 3 : ℝ) ^ w * (Nat.choose (4 * m ^ 2) w : ℝ)) = (4 / 3 : ℝ) ^ (4 * m ^ 2) := by
      have hb := add_pow (1 / 3 : ℝ) (1 : ℝ) (4 * m ^ 2)
      norm_num at hb
      exact hb.symm
    exact hstep1.trans (hstep2.trans_eq hbinom)
  have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (m ^ 2) := by positivity
  have hmul : (∑ w ∈ Finset.range (m ^ 2), (Nat.choose (4 * m ^ 2) w : ℝ)) ≤
      (4 / 3 : ℝ) ^ (4 * m ^ 2) / (1 / 3 : ℝ) ^ (m ^ 2) := (le_div_iff₀' hpow_pos).mpr h1
  refine hmul.trans_eq ?_
  rw [pow_mul, ← div_pow]
  congr 1
  norm_num

/-- Single-block bad-weight count bound:
`#{v : Fin (4 m²) → Bool | |v| < m² ∨ 3 m² < |v|} ≤ 2 * (16 / 27)^(m²) * 2^(4 m²)`. -/
theorem single_block_bad_card_le (m : ℕ) :
    ((Finset.univ.filter fun v : Fin (4 * m ^ 2) → Bool =>
        hammingWeight v < m ^ 2 ∨ 3 * m ^ 2 < hammingWeight v).card : ℝ) ≤
      2 * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ (4 * m ^ 2) : ℕ) : ℝ) := by
  let lo := Finset.univ.filter fun v : Fin (4 * m ^ 2) → Bool => hammingWeight v < m ^ 2
  let hi := Finset.univ.filter fun v : Fin (4 * m ^ 2) → Bool => 3 * m ^ 2 < hammingWeight v
  have hunion : (Finset.univ.filter fun v : Fin (4 * m ^ 2) → Bool =>
      hammingWeight v < m ^ 2 ∨ 3 * m ^ 2 < hammingWeight v) = lo ∪ hi := by
    ext v; simp [lo, hi]
  have hhi_eq_lo : hi.card = lo.card := by
    refine Finset.card_bij (fun v _ => fun j => !v j) ?_ ?_ ?_
    · intro v hv
      have h3 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcomp : hammingWeight (fun j => !v j) + hammingWeight v = 4 * m ^ 2 := by
        dsimp only [hammingWeight]
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin (4 * m ^ 2) => (!v j) = true)
            (Finset.univ.filter fun j : Fin (4 * m ^ 2) => v j = true) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          have hj1 := (Finset.mem_filter.mp h1).2
          have hj2 := (Finset.mem_filter.mp h2).2
          rw [hj2] at hj1; cases hj1
        rw [← Finset.card_union_of_disjoint hdisj]
        have hu : (Finset.univ.filter fun j : Fin (4 * m ^ 2) => (!v j) = true) ∪
            (Finset.univ.filter fun j : Fin (4 * m ^ 2) => v j = true) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; cases v j <;> simp
        rw [hu, Finset.card_univ, Fintype.card_fin]
      omega
    · intro v₁ _ v₂ _ h
      funext j
      have hj := congrFun h j
      cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp [h1, h2] at hj ⊢
    · intro u hu
      have h1 := (Finset.mem_filter.mp hu).2
      refine ⟨fun j => !u j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        funext fun j => Bool.not_not (u j)⟩
      have hcomp : hammingWeight (fun j => !u j) + hammingWeight u = 4 * m ^ 2 := by
        dsimp only [hammingWeight]
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin (4 * m ^ 2) => (!u j) = true)
            (Finset.univ.filter fun j : Fin (4 * m ^ 2) => u j = true) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          have hj1 := (Finset.mem_filter.mp h1).2
          have hj2 := (Finset.mem_filter.mp h2).2
          rw [hj2] at hj1; cases hj1
        rw [← Finset.card_union_of_disjoint hdisj]
        have hu' : (Finset.univ.filter fun j : Fin (4 * m ^ 2) => (!u j) = true) ∪
            (Finset.univ.filter fun j : Fin (4 * m ^ 2) => u j = true) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; cases u j <;> simp
        rw [hu', Finset.card_univ, Fintype.card_fin]
      omega
  have hlo_sum : (lo.card : ℝ) = ∑ w ∈ Finset.range (m ^ 2), (Nat.choose (4 * m ^ 2) w : ℝ) := by
    have hlo_eq : lo.card =
        ∑ w ∈ Finset.range (m ^ 2),
          (Finset.univ.filter fun v : Fin (4 * m ^ 2) → Bool => hammingWeight v = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        exact ⟨fun h => ⟨hammingWeight v, h, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun v h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hlo_eq]
    push_cast
    refine Finset.sum_congr rfl fun w _ => by rw [card_weight_eq]
  have hle_union : ((lo ∪ hi).card : ℝ) ≤ 2 * (lo.card : ℝ) := by
    have h1 := Finset.card_union_le lo hi
    rw [hhi_eq_lo] at h1
    exact_mod_cast (by omega : (lo ∪ hi).card ≤ 2 * lo.card)
  rw [hunion]
  calc ((lo ∪ hi).card : ℝ)
      ≤ 2 * (lo.card : ℝ) := hle_union
    _ = 2 * ∑ w ∈ Finset.range (m ^ 2), (Nat.choose (4 * m ^ 2) w : ℝ) := by rw [hlo_sum]
    _ ≤ 2 * (256 / 27 : ℝ) ^ (m ^ 2) :=
        mul_le_mul_of_nonneg_left (binom_lower_tail_le m) (by norm_num)
    _ = 2 * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ (4 * m ^ 2) : ℕ) : ℝ) := by
        push_cast
        rw [pow_mul (2 : ℝ) 4 (m ^ 2), mul_assoc, ← mul_pow]
        congr 1; congr 1; norm_num

/-- **Global Exceptional-Set Tail Bound (`mpBadInputs_card_le`):**
`|mpBadInputs m| ≤ 2 m (16 / 27)^(m²) * 2^(4 m³)`. -/
theorem mpBadInputs_card_le (m : ℕ) :
    ((mpBadInputs m).card : ℝ) ≤
      2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ (m * (4 * m ^ 2)) : ℕ) : ℝ) := by
  let k := 4 * m ^ 2
  let badAt (i : Fin m) : Finset (Fin (m * k) → Bool) :=
    Finset.univ.filter fun z =>
      hammingWeight (blockUnflatten z i) < m ^ 2 ∨ 3 * m ^ 2 < hammingWeight (blockUnflatten z i)
  have hsub : mpBadInputs m ⊆ Finset.univ.biUnion badAt := by
    intro z hz
    have hnot : wtProfile m z ∉ mpGoodProfile m := (Finset.mem_filter.not.mp (Finset.mem_sdiff.mp hz).2)
      |> fun h => by simpa [Finset.mem_univ] using h
    rw [mem_mpGoodProfile_iff] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only [wtProfile] at hi
    by_cases h1 : hammingWeight (blockUnflatten z i) < m ^ 2
    · exact Or.inl h1
    · exact Or.inr (hi (by omega))
  have hcard_i : ∀ i : Fin m,
      ((badAt i).card : ℝ) ≤ 2 * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ (m * k) : ℕ) : ℝ) := by
    intro i
    let badBlock := Finset.univ.filter fun v : Fin k → Bool =>
      hammingWeight v < m ^ 2 ∨ 3 * m ^ 2 < hammingWeight v
    let e : (Fin (m * k) → Bool) ≃ (Fin m → Fin k → Bool) :=
      { toFun := blockUnflatten
        invFun := blockFlatten
        left_inv := blockFlatten_unflatten
        right_inv := blockUnflatten_flatten }
    have hbij : (badAt i).card =
        (Fintype.piFinset fun j : Fin m =>
          if j = i then badBlock else (Finset.univ : Finset (Fin k → Bool))).card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        rw [Fintype.mem_piFinset]
        intro j
        split_ifs with hji
        · subst hji; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · exact Finset.mem_univ _
      · intro z₁ _ z₂ _ h; exact e.injective h
      · intro u hu
        rw [Fintype.mem_piFinset] at hu
        have hui := hu i
        simp only [↓reduceIte] at hui
        refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply u⟩
        change hammingWeight (blockUnflatten (blockFlatten u) i) < m ^ 2 ∨
          3 * m ^ 2 < hammingWeight (blockUnflatten (blockFlatten u) i)
        rw [blockUnflatten_flatten]
        exact (Finset.mem_filter.mp hui).2
    rw [hbij, Fintype.card_piFinset]
    have hprod_eq : (∏ j : Fin m,
        (if j = i then badBlock else (Finset.univ : Finset (Fin k → Bool))).card) =
        badBlock.card * (2 ^ k) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      have hterm : ∀ j ∈ Finset.univ.erase i,
          (if j = i then badBlock else (Finset.univ : Finset (Fin k → Bool))).card = 2 ^ k := by
        intro j hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hne, Fintype.card_bool, Fintype.card_fin]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    push_cast
    have hsb := single_block_bad_card_le m
    have hpow : ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ (m - 1) = (2 : ℝ) ^ (m * k) := by
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
      rw [← pow_succ', Nat.sub_add_cancel hm1, ← pow_mul, mul_comm k m]
    calc (badBlock.card : ℝ) * ((2 : ℝ) ^ k) ^ (m - 1)
        ≤ (2 * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ k : ℕ) : ℝ)) * ((2 : ℝ) ^ k) ^ (m - 1) :=
          mul_le_mul_of_nonneg_right hsb (by positivity)
      _ = 2 * (16 / 27 : ℝ) ^ (m ^ 2) * (((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ (m - 1)) := by
          push_cast; ring
      _ = 2 * (16 / 27 : ℝ) ^ (m ^ 2) * (2 : ℝ) ^ (m * k) := by
          rw [hpow]
  have hle1 : ((mpBadInputs m).card : ℝ) ≤ ∑ i : Fin m, ((badAt i).card : ℝ) := by
    have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc ((mpBadInputs m).card : ℝ)
      ≤ ∑ i : Fin m, ((badAt i).card : ℝ) := hle1
    _ ≤ ∑ _i : Fin m, (2 * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ (m * k) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => hcard_i i
    _ = 2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ (m * k) : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For every `m ≥ 2`, the bad-profile tail bound satisfies `2 m (16 / 27)^(m²) < 1 / 2`. -/
theorem mpBad_frac_lt_half {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) < 1 / 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hratio : ((k + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      have hexp : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      have hpow_le : (16 / 27 : ℝ) ^ (2 * k + 1) ≤ (16 / 27 : ℝ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h5 : (3 / 2 : ℝ) * (16 / 27 : ℝ) ^ 5 ≤ 1 := by norm_num
      rw [hexp, pow_add]
      have h1 : 2 * ((k + 1 : ℕ) : ℝ) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ (2 * k + 1)) ≤
          ((3 / 2 : ℝ) * (16 / 27 : ℝ) ^ 5) * (2 * (k : ℝ) * (16 / 27 : ℝ) ^ (k ^ 2)) := by
        have ha : 2 * ((k + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (2 * (k : ℝ)) := by linarith
        calc 2 * ((k + 1 : ℕ) : ℝ) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ (2 * k + 1))
            ≤ ((3 / 2 : ℝ) * (2 * (k : ℝ))) * ((16 / 27 : ℝ) ^ (k ^ 2) * (16 / 27 : ℝ) ^ 5) :=
              mul_le_mul ha (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                (by positivity) (by positivity)
          _ = ((3 / 2 : ℝ) * (16 / 27 : ℝ) ^ 5) * (2 * (k : ℝ) * (16 / 27 : ℝ) ^ (k ^ 2)) := by ring
      have h2 : ((3 / 2 : ℝ) * (16 / 27 : ℝ) ^ 5) * (2 * (k : ℝ) * (16 / 27 : ℝ) ^ (k ^ 2)) ≤
          1 * (2 * (k : ℝ) * (16 / 27 : ℝ) ^ (k ^ 2)) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      linarith

/-- Fraction of inputs in `mpGoodInputs m`: strictly exceeds `1 / 2` for every `m ≥ 2`. -/
noncomputable def mpGoodFrac (m : ℕ) : ℝ :=
  ((mpGoodInputs m).card : ℝ) / ((2 ^ (m * (4 * m ^ 2)) : ℕ) : ℝ)

/-- `1 / 2 < mpGoodFrac m` and `mpGoodFrac m ≤ 1` for every `m ≥ 2`. -/
theorem mpGoodFrac_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / 2 < mpGoodFrac m ∧ mpGoodFrac m ≤ 1 := by
  let N2 : ℝ := ((2 ^ (m * (4 * m ^ 2)) : ℕ) : ℝ)
  have hN2_pos : 0 < N2 := by positivity
  have htot : (mpGoodInputs m).card + (mpBadInputs m).card = 2 ^ (m * (4 * m ^ 2)) := by
    have hdisj : Disjoint (mpGoodInputs m) (mpBadInputs m) := disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hdisj]
    dsimp only [mpBadInputs]
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have htotR : ((mpGoodInputs m).card : ℝ) + ((mpBadInputs m).card : ℝ) = N2 := by
    dsimp only [N2]
    exact_mod_cast htot
  constructor
  · dsimp only [mpGoodFrac]
    rw [lt_div_iff₀ hN2_pos]
    have hbad := mpBadInputs_card_le m
    have hlt := mpBad_frac_lt_half hm
    have hbad_lt : ((mpBadInputs m).card : ℝ) < (1 / 2 : ℝ) * N2 :=
      lt_of_le_of_lt hbad (mul_lt_mul_of_pos_right hlt hN2_pos)
    linarith
  · dsimp only [mpGoodFrac]
    rw [div_le_one hN2_pos]
    have hnn : (0 : ℝ) ≤ ((mpBadInputs m).card : ℝ) := by positivity
    linarith

/-! ## Section 3: Explicit Base Minsky–Papert Dual `mpBaseDual r` -/

/-- Finite-difference step: `P.comp (X + 1) - P` has degree strictly smaller than `P.natDegree`
whenever `0 < P.natDegree` (and equals `0` if `P.natDegree = 0`). -/
private theorem poly_diff_natDegree_lt {D : ℕ} {P : ℝ[X]} (hP : P.natDegree < D + 1) :
    (P.comp (X + 1) - P).natDegree < D ∨ P.comp (X + 1) - P = 0 := by
  by_cases h0 : P.comp (X + 1) - P = 0
  · exact Or.inr h0
  · left
    have hle : P.natDegree ≤ D := Nat.lt_succ_iff.mp hP
    by_cases hD0 : D = 0
    · subst hD0
      have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hle
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      simp at h0
    · have hcoeff_zero : ∀ k : ℕ, D ≤ k → (P.comp (X + 1) - P).coeff k = 0 := by
        intro k hk
        rw [Polynomial.coeff_sub]
        have hcomp_eq : (P.comp (X + 1)).coeff k =
            ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((X + 1 : ℝ[X]) ^ i).coeff k := by
          conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
          simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul]
        rw [hcomp_eq]
        by_cases hkD : k = D
        · rcases hkD with rfl
          have hsum_single : (∑ i ∈ Finset.range (P.natDegree + 1),
              P.coeff i * ((X + 1 : ℝ[X]) ^ i).coeff k) = P.coeff k := by
            by_cases hPD : P.natDegree < k
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hPD]
              refine Finset.sum_eq_zero fun i hi => ?_
              have hi_lt : i < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hPD
              have hdeg_pow : ((X + 1 : ℝ[X]) ^ i).natDegree ≤ i :=
                (Polynomial.natDegree_pow_le).trans (by
                  have hlin : (X + 1 : ℝ[X]).natDegree ≤ 1 := by
                    exact (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le
                      (by simp))
                  nlinarith)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_pow hi_lt), mul_zero]
            · have hPeq : P.natDegree = k := by omega
              rw [hPeq, Finset.sum_range_succ]
              have hrest : (∑ i ∈ Finset.range k,
                  P.coeff i * ((X + 1 : ℝ[X]) ^ i).coeff k) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hi_lt : i < k := Finset.mem_range.mp hi
                have hdeg_pow : ((X + 1 : ℝ[X]) ^ i).natDegree ≤ i :=
                  (Polynomial.natDegree_pow_le).trans (by
                    have hlin : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
                      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le
                        (by simp))
                    nlinarith)
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_pow hi_lt), mul_zero]
              have hmonic : ((X + 1 : ℝ[X]) ^ k).coeff k = 1 := by
                have hm : ((X + 1 : ℝ[X]) ^ k).Monic :=
                  (Polynomial.monic_X_add_C (1 : ℝ)).pow k
                have hnd : ((X + 1 : ℝ[X]) ^ k).natDegree = k := by
                  rw [Polynomial.natDegree_pow, show (X + 1 : ℝ[X]) = X + C (1 : ℝ) by simp,
                    Polynomial.natDegree_X_add_C, mul_one]
                simpa [Polynomial.Monic, Polynomial.leadingCoeff, hnd] using hm
              rw [hrest, zero_add, hmonic, mul_one]
          rw [hsum_single, sub_self]
        · have hk_gt : P.natDegree < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, sub_zero]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi_lt : i < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk_gt
          have hdeg_pow : ((X + 1 : ℝ[X]) ^ i).natDegree ≤ i :=
            (Polynomial.natDegree_pow_le).trans (by
              have hlin : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
                (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
              nlinarith)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_pow hi_lt), mul_zero]
      by_contra hge
      have hnd_ge : D ≤ (P.comp (X + 1) - P).natDegree := Nat.le_of_not_lt hge
      have hlc : (P.comp (X + 1) - P).leadingCoeff = 0 := hcoeff_zero _ hnd_ge
      exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc)

/-- Alternating binomial sum vanishes on every polynomial of degree strictly less than `D`:
`∑_{t = 0}^D (-1)^t C(D, t) P(t) = 0`. -/
theorem alt_binom_sum_poly_eq_zero :
    ∀ (D : ℕ) (P : ℝ[X]), P.natDegree < D →
      (∑ t ∈ Finset.range (D + 1), (-1 : ℝ) ^ t * (Nat.choose D t : ℝ) * P.eval (t : ℝ)) = 0
  | 0, _, hP => absurd hP (Nat.not_lt_zero _)
  | D + 1, P, hP => by
      let Q : ℝ[X] := P.comp (X + 1) - P
      have hstep : (∑ t ∈ Finset.range (D + 2),
          (-1 : ℝ) ^ t * (Nat.choose (D + 1) t : ℝ) * P.eval (t : ℝ)) =
          -(∑ t ∈ Finset.range (D + 1),
            (-1 : ℝ) ^ t * (Nat.choose D t : ℝ) * Q.eval (t : ℝ)) := by
        have hsplit : (∑ t ∈ Finset.range (D + 2),
            (-1 : ℝ) ^ t * (Nat.choose (D + 1) t : ℝ) * P.eval (t : ℝ)) =
            P.eval 0 + ∑ t ∈ Finset.range (D + 1),
              (-1 : ℝ) ^ (t + 1) * ((Nat.choose D t : ℝ) + (Nat.choose D (t + 1) : ℝ)) *
                P.eval ((t + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        rw [hsplit]
        have hexpand : (∑ t ∈ Finset.range (D + 1),
            (-1 : ℝ) ^ (t + 1) * ((Nat.choose D t : ℝ) + (Nat.choose D (t + 1) : ℝ)) *
              P.eval ((t + 1 : ℕ) : ℝ)) =
            (∑ t ∈ Finset.range (D + 1),
              (-1 : ℝ) ^ (t + 1) * (Nat.choose D t : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) +
            (∑ t ∈ Finset.range (D + 1),
              (-1 : ℝ) ^ (t + 1) * (Nat.choose D (t + 1) : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hexpand]
        have hshift : P.eval 0 + (∑ t ∈ Finset.range (D + 1),
            (-1 : ℝ) ^ (t + 1) * (Nat.choose D (t + 1) : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) =
            ∑ t ∈ Finset.range (D + 1),
              (-1 : ℝ) ^ t * (Nat.choose D t : ℝ) * P.eval (t : ℝ) := by
          have h1 : (∑ t ∈ Finset.range (D + 2),
              (-1 : ℝ) ^ t * (Nat.choose D t : ℝ) * P.eval (t : ℝ)) =
              P.eval 0 + ∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ (t + 1) * (Nat.choose D (t + 1) : ℝ) * P.eval ((t + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero]
            ring
          rw [← h1, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self D)]
          simp
        have hQeval : ∀ t : ℕ, Q.eval (t : ℝ) = P.eval ((t + 1 : ℕ) : ℝ) - P.eval (t : ℝ) := by
          intro t
          simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
        calc P.eval 0 + ((∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ (t + 1) * (Nat.choose D t : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) +
              ∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ (t + 1) * (Nat.choose D (t + 1) : ℝ) * P.eval ((t + 1 : ℕ) : ℝ))
            = (∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ (t + 1) * (Nat.choose D t : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) +
              (P.eval 0 + ∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ (t + 1) * (Nat.choose D (t + 1) : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) := by
                ring
          _ = (∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ (t + 1) * (Nat.choose D t : ℝ) * P.eval ((t + 1 : ℕ) : ℝ)) +
              ∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ t * (Nat.choose D t : ℝ) * P.eval (t : ℝ) := by rw [hshift]
          _ = -(∑ t ∈ Finset.range (D + 1),
                (-1 : ℝ) ^ t * (Nat.choose D t : ℝ) * Q.eval (t : ℝ)) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [hQeval t, pow_succ]
                ring
      rw [hstep]
      rcases poly_diff_natDegree_lt hP with hQdeg | hQzero
      · rw [alt_binom_sum_poly_eq_zero D Q hQdeg, neg_zero]
      · simp [Q, hQzero]

/-- Elementary factorial lower bound: `r ^ r ≤ 3 ^ r * r !` for all `r : ℕ`. -/
private theorem pow_le_three_pow_mul_factorial : ∀ r : ℕ, (r : ℝ) ^ r ≤ 3 ^ r * (Nat.factorial r : ℝ)
  | 0 => by norm_num
  | r + 1 => by
      have ih := pow_le_three_pow_mul_factorial r
      by_cases hr0 : r = 0
      · subst hr0; norm_num
      · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        have hfact2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ (k - 1) ≤ (Nat.factorial k : ℝ) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ n hn ihn =>
              rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
              have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
              have hp : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
                cases n with
                | zero => omega
                | succ n' => rw [Nat.add_sub_cancel, pow_succ']
              rw [hp]
              nlinarith
        have hstep : ((r + 1 : ℕ) : ℝ) ^ r ≤ 3 * (r : ℝ) ^ r := by
          have hbinom : ((r + 1 : ℕ) : ℝ) ^ r =
              ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * (r : ℝ) ^ (r - k) := by
            have hb := add_pow (1 : ℝ) (r : ℝ) r
            have h1r : (1 : ℝ) + (r : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [h1r] at hb
            rw [hb]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hbinom, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          have hterm : ∀ k ∈ Finset.range r,
              (Nat.choose r (k + 1) : ℝ) * (r : ℝ) ^ (r - (k + 1)) ≤
                (1 / 2 : ℝ) ^ k * (r : ℝ) ^ r := by
            intro k hk
            have hk_lt : k < r := Finset.mem_range.mp hk
            have hdesc : (Nat.choose r (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) ≤
                (r : ℝ) ^ (k + 1) := by
              have hnat : Nat.choose r (k + 1) * Nat.factorial (k + 1) = Nat.descFactorial r (k + 1) := by
                rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              have hle : Nat.descFactorial r (k + 1) ≤ r ^ (k + 1) := Nat.descFactorial_le_pow r (k + 1)
              exact_mod_cast (hnat.symm ▸ hle)
            have hfpos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos _)
            have hf2 : (2 : ℝ) ^ k ≤ (Nat.factorial (k + 1) : ℝ) := by
              simpa using hfact2 (k + 1) (by omega)
            have hch_le : (Nat.choose r (k + 1) : ℝ) ≤ (1 / 2 : ℝ) ^ k * (r : ℝ) ^ (k + 1) := by
              have h1 : (Nat.choose r (k + 1) : ℝ) * (2 : ℝ) ^ k ≤ (r : ℝ) ^ (k + 1) :=
                (mul_le_mul_of_nonneg_left hf2 (by positivity)).trans hdesc
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
              have h2 : (Nat.choose r (k + 1) : ℝ) ≤ (r : ℝ) ^ (k + 1) / (2 : ℝ) ^ k :=
                (le_div_iff₀ h2pos).mpr h1
              refine h2.trans_eq ?_
              rw [div_eq_mul_inv, one_div, inv_pow, mul_comm]
            calc (Nat.choose r (k + 1) : ℝ) * (r : ℝ) ^ (r - (k + 1))
                ≤ ((1 / 2 : ℝ) ^ k * (r : ℝ) ^ (k + 1)) * (r : ℝ) ^ (r - (k + 1)) :=
                  mul_le_mul_of_nonneg_right hch_le (by positivity)
              _ = (1 / 2 : ℝ) ^ k * ((r : ℝ) ^ (k + 1) * (r : ℝ) ^ (r - (k + 1))) := by ring
              _ = (1 / 2 : ℝ) ^ k * (r : ℝ) ^ r := by
                  rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hgeom : (∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k) ≤ 2 := by
            have hg := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) r
            rw [hg]
            have hrew : ((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ r := by ring
            rw [hrew]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
            linarith
          have hsum_le : (∑ k ∈ Finset.range r,
              (Nat.choose r (k + 1) : ℝ) * (r : ℝ) ^ (r - (k + 1))) ≤ 2 * (r : ℝ) ^ r := by
            calc (∑ k ∈ Finset.range r,
                    (Nat.choose r (k + 1) : ℝ) * (r : ℝ) ^ (r - (k + 1)))
                ≤ ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k * (r : ℝ) ^ r :=
                  Finset.sum_le_sum hterm
              _ = (∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k) * (r : ℝ) ^ r := by
                  rw [Finset.sum_mul]
              _ ≤ 2 * (r : ℝ) ^ r := mul_le_mul_of_nonneg_right hgeom (by positivity)
          linarith
        calc ((r + 1 : ℕ) : ℝ) ^ (r + 1)
            = ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r := by rw [pow_succ']
          _ ≤ ((r + 1 : ℕ) : ℝ) * (3 * (r : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ ((r + 1 : ℕ) : ℝ) * (3 * (3 ^ r * (Nat.factorial r : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
          _ = 3 ^ (r + 1) * (Nat.factorial (r + 1) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

/-- Minsky–Papert parabolic target block weights `w_i(t) = (2 i + 1 - t)²` for `0 ≤ t ≤ 2 r`. -/
def mpTargetWt (r t : ℕ) (i : Fin r) : ℕ :=
  Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) ^ 2

/-- Every parabolic target weight `mpTargetWt r t i` is strictly less than `4 * r ^ 2` for `t ≤ 2 r`. -/
theorem mpTargetWt_lt {r t : ℕ} (ht : t ≤ 2 * r) (i : Fin r) :
    mpTargetWt r t i < 4 * r ^ 2 := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
  have habs : Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) ≤ 2 * r - 1 := by
    rcases le_or_gt 0 ((2 * i.val + 1 : ℤ) - (t : ℤ)) with hnn | hneg
    · have hz : (Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) : ℤ) ≤ ((2 * r - 1 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hnn]
        have hi : i.val < r := i.isLt
        omega
      exact Int.ofNat_le.mp hz
    · have hz : (Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) : ℤ) ≤ ((2 * r - 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)]
        have hi : i.val < r := i.isLt
        omega
      exact Int.ofNat_le.mp hz
  have hsq := Nat.pow_le_pow_left habs 2
  have hlt : (2 * r - 1) ^ 2 < 4 * r ^ 2 := by
    zify [show 1 ≤ 2 * r by omega]
    nlinarith
  exact lt_of_le_of_lt hsq hlt

/-- Parity characterization of `mpTargetWt r t`: even `t` has all weights positive, while odd
`t ≤ 2 r` hits zero on block `(t - 1) / 2`. -/
theorem mpTargetWt_even_pos {r t : ℕ} (ht : Even t) (i : Fin r) :
    0 < mpTargetWt r t i := by
  obtain ⟨s, rfl⟩ := ht
  have hne : (2 * i.val + 1 : ℤ) - ((s + s : ℕ) : ℤ) ≠ 0 := by omega
  exact Nat.pow_pos (Int.natAbs_pos.mpr hne)

/-- For odd `t ≤ 2 r`, `mpTargetWt r t` hits zero on block `(t - 1) / 2`. -/
theorem mpTargetWt_odd_zero {r t : ℕ} (ht : t ≤ 2 * r) (hodd : Odd t) :
    ∃ i : Fin r, mpTargetWt r t i = 0 := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : s < r := by omega
  refine ⟨⟨s, hs⟩, ?_⟩
  dsimp only [mpTargetWt]
  have hzero : (2 * s + 1 : ℤ) - ((2 * s + 1 : ℕ) : ℤ) = 0 := by omega
  rw [hzero]
  rfl

/-- Uniform distribution `mpSliceDist r t` on `{u : Fin (4 r³) → Bool | wtProfile r u = mpTargetWt r t}`. -/
noncomputable def mpSliceDist (r t : ℕ) (u : Fin (r * (4 * r ^ 2)) → Bool) : ℝ :=
  if wtProfile r u = mpTargetWt r t then (sliceCard r (mpTargetWt r t))⁻¹ else 0

/-- `mpSliceDist r t` is pointwise non-negative. -/
theorem mpSliceDist_nonneg (r t : ℕ) (u : Fin (r * (4 * r ^ 2)) → Bool) :
    0 ≤ mpSliceDist r t u := by
  dsimp only [mpSliceDist]
  split_ifs
  · have hnn : 0 ≤ sliceCard r (mpTargetWt r t) :=
      Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    exact inv_nonneg.mpr hnn
  · exact le_rfl

/-- `mpSliceDist r t` sums to `1` over all `4 r³`-bit inputs for every `t ≤ 2 r`. -/
theorem mpSliceDist_sum_one {r t : ℕ} (ht : t ≤ 2 * r) :
    (∑ u : Fin (r * (4 * r ^ 2)) → Bool, mpSliceDist r t u) = 1 := by
  have hsc_pos : 0 < sliceCard r (mpTargetWt r t) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (mpTargetWt_lt ht i)))
  dsimp only [mpSliceDist]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_wtProfile_eq r (mpTargetWt r t)]
  exact mul_inv_cancel₀ (ne_of_gt hsc_pos)

/-- Explicit base Minsky–Papert dual polynomial `mpBaseDual r` on `4 r³` Boolean variables:
`ν^(r)(u) = 2^(-2 r) ∑_{t = 0}^{2 r} (-1)^(t + 1) C(2 r, t) mpSliceDist r t u`. -/
noncomputable def mpBaseDual (r : ℕ) (u : Fin (r * (4 * r ^ 2)) → Bool) : ℝ :=
  ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
    ∑ t ∈ Finset.range (2 * r + 1),
      (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u

/-- Pointwise sign-product identity for `mpBaseDual r`: every nonzero summand at `u` has the
same sign as `sgnFn (mpBool r) u`, eliminating cancellation completely. -/
theorem mpBaseDual_mul_sgnFn (r : ℕ) (u : Fin (r * (4 * r ^ 2)) → Bool) :
    mpBaseDual r u * sgnFn (mpBool r) u =
      ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (2 * r + 1),
          (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u := by
  dsimp only [mpBaseDual]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_le : t ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  by_cases hwt : wtProfile r u = mpTargetWt r t
  · rcases Nat.even_or_odd t with hev | hod
    · have htrue : mpBool r u = true := by
        rw [mpBool_eq_true_iff_pos_wt]
        intro i
        have := congrFun hwt i
        dsimp only [wtProfile] at this
        rw [this]
        exact mpTargetWt_even_pos hev i
      have hsgn : sgnFn (mpBool r) u = -1 := by simp [sgnFn, htrue, sgn]
      obtain ⟨s, rfl⟩ := hev
      have hpow : (-1 : ℝ) ^ (s + s + 1) = -1 := by
        rw [pow_succ, ← two_mul, pow_mul]; norm_num
      rw [hsgn, hpow]; ring
    · have hfalse : mpBool r u = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        rw [mpBool_eq_true_iff_pos_wt] at htrue
        obtain ⟨i, hi⟩ := mpTargetWt_odd_zero ht_le hod
        have hpos := htrue i
        have := congrFun hwt i
        dsimp only [wtProfile] at this
        omega
      have hsgn : sgnFn (mpBool r) u = 1 := by simp [sgnFn, hfalse, sgn]
      obtain ⟨s, rfl⟩ := hod
      have hpow : (-1 : ℝ) ^ (2 * s + 1 + 1) = 1 := by
        have : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
        rw [this, pow_mul]; norm_num
      rw [hsgn, hpow]; ring
  · have hzero : mpSliceDist r t u = 0 := by simp [mpSliceDist, hwt]
    rw [hzero]; ring

/-- Everywhere sign agreement, exact `ℓ₁`-norm `1`, and `|mpBaseDual r u|` formula. -/
theorem mpBaseDual_sign_and_abs (r : ℕ) (u : Fin (r * (4 * r ^ 2)) → Bool) :
    0 ≤ mpBaseDual r u * sgnFn (mpBool r) u ∧
    |mpBaseDual r u| =
      ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (2 * r + 1),
          (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u := by
  have hnn : 0 ≤ ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.range (2 * r + 1), (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
      mul_nonneg (Nat.cast_nonneg _) (mpSliceDist_nonneg r t u))
  have heq := mpBaseDual_mul_sgnFn r u
  refine ⟨heq ▸ hnn, ?_⟩
  have habs : |mpBaseDual r u| = |mpBaseDual r u * sgnFn (mpBool r) u| := by
    rw [abs_mul, abs_sgnFn, mul_one]
  rw [habs, heq, abs_of_nonneg hnn]

/-- Exact `ℓ₁`-norm of `mpBaseDual r` equals `1`. -/
theorem mpBaseDual_l1 (r : ℕ) :
    (∑ u : Fin (r * (4 * r ^ 2)) → Bool, |mpBaseDual r u|) = 1 := by
  simp_rw [(mpBaseDual_sign_and_abs r _).2, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.range (2 * r + 1),
      (∑ u : Fin (r * (4 * r ^ 2)) → Bool,
        (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u) = (Nat.choose (2 * r) t : ℝ) := by
    intro t ht
    rw [← Finset.mul_sum, mpSliceDist_sum_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), mul_one]
  rw [Finset.sum_congr rfl hinner]
  have hbinom : (∑ t ∈ Finset.range (2 * r + 1), (Nat.choose (2 * r) t : ℝ)) =
      ((2 ^ (2 * r) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_range_choose (2 * r)
  rw [hbinom]
  exact inv_mul_cancel₀ (by positivity)

/-- Exact orthogonality of `mpBaseDual r` to every polynomial in `polySubmodule (r * (4 * r²)) (r - 1)`
whenever `1 ≤ r`. -/
theorem mpBaseDual_orth {r : ℕ} (hr : 1 ≤ r) {p : (Fin (r * (4 * r ^ 2)) → Bool) → ℝ}
    (hp : p ∈ polySubmodule (r * (4 * r ^ 2)) (r - 1)) :
    (∑ u : Fin (r * (4 * r ^ 2)) → Bool, mpBaseDual r u * p u) = 0 := by
  let kr := 4 * r ^ 2
  let wPoly : Fin r → ℝ[X] := fun i => (C ((2 * i.val + 1 : ℕ) : ℝ) - X) ^ 2
  have hwdeg : ∀ i : Fin r, (wPoly i).natDegree ≤ 2 := by
    intro i
    dsimp only [wPoly]
    have hlin : (C ((2 * i.val + 1 : ℕ) : ℝ) - X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
        Polynomial.natDegree_X_le)
    exact Polynomial.natDegree_pow_le.trans (by omega)
  obtain ⟨R, hRdeg, hRavg⟩ := block_symmetrize_univariate_exists hp wPoly hwdeg
  have hslice_avg : ∀ t ∈ Finset.range (2 * r + 1),
      (∑ u : Fin (r * kr) → Bool, mpSliceDist r t u * p u) = R.eval (t : ℝ) := by
    intro t ht
    have ht_le : t ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hwk : ∀ i : Fin r, mpTargetWt r t i ≤ kr := fun i => le_of_lt (mpTargetWt_lt ht_le i)
    have hwx : ∀ i : Fin r, (wPoly i).eval (t : ℝ) = (mpTargetWt r t i : ℝ) := by
      intro i
      simp only [wPoly, mpTargetWt, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Nat.cast_pow]
      rcases le_or_gt 0 ((2 * i.val + 1 : ℤ) - (t : ℤ)) with hnn | hneg
      · have hz : (Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) : ℤ) =
            (2 * i.val + 1 : ℤ) - (t : ℤ) := Int.natAbs_of_nonneg hnn
        have hr' : (Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) : ℝ) =
            ((2 * i.val + 1 : ℕ) : ℝ) - (t : ℝ) := by
          rw [← Int.cast_natCast, hz]; push_cast; rfl
        rw [hr']
      · have hz : (Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) : ℤ) =
            -((2 * i.val + 1 : ℤ) - (t : ℤ)) := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        have hr' : (Int.natAbs ((2 * i.val + 1 : ℤ) - (t : ℤ)) : ℝ) =
            -(((2 * i.val + 1 : ℕ) : ℝ) - (t : ℝ)) := by
          rw [← Int.cast_natCast, hz]; push_cast; ring
        rw [hr', neg_sq]
    have havg := hRavg (t : ℝ) (mpTargetWt r t) hwk hwx
    let e : (Fin (r * kr) → Bool) ≃ (Fin r → Fin kr → Bool) :=
      { toFun := blockUnflatten
        invFun := blockFlatten
        left_inv := blockFlatten_unflatten
        right_inv := blockUnflatten_flatten }
    have hsum_eq : (∑ u ∈ Finset.univ.filter (fun u : Fin (r * kr) → Bool =>
        wtProfile r u = mpTargetWt r t), p u) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin r → Fin kr → Bool =>
          ∀ i : Fin r, hammingWeight (z i) = mpTargetWt r t i), p (blockFlatten z) := by
      refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => congrFun (Finset.mem_filter.mp hu).2 i⟩
      · intro u₁ _ u₂ _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
        funext i
        change hammingWeight (blockUnflatten (blockFlatten z) i) = mpTargetWt r t i
        rw [blockUnflatten_flatten]
        exact (Finset.mem_filter.mp hz).2 i
      · intro u _
        change p u = p (blockFlatten (blockUnflatten u))
        rw [blockFlatten_unflatten]
    have hsc_pos : 0 < sliceCard r (mpTargetWt r t) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (hwk i))
    have hterm : ∀ u : Fin (r * kr) → Bool,
        mpSliceDist r t u * p u =
          if wtProfile r u = mpTargetWt r t then (sliceCard r (mpTargetWt r t))⁻¹ * p u else 0 := by
      intro u; dsimp only [mpSliceDist]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [hsum_eq, ← havg]
    change (sliceCard r (mpTargetWt r t))⁻¹ * (sliceCard r (mpTargetWt r t) * R.eval (t : ℝ)) = _
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsc_pos), one_mul]
  have h1 : (∑ u : Fin (r * (4 * r ^ 2)) → Bool, mpBaseDual r u * p u) =
      ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (2 * r + 1), ∑ u : Fin (r * (4 * r ^ 2)) → Bool,
          (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u * p u := by
    dsimp only [mpBaseDual]
    have hpt : ∀ u : Fin (r * (4 * r ^ 2)) → Bool,
        ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
            (∑ t ∈ Finset.range (2 * r + 1),
              (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u) * p u =
          ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.range (2 * r + 1),
              (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u * p u := by
      intro u; rw [mul_assoc, Finset.sum_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hrewrite : (∑ t ∈ Finset.range (2 * r + 1), ∑ u : Fin (r * (4 * r ^ 2)) → Bool,
      (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u * p u) =
      -(∑ t ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ t * (Nat.choose (2 * r) t : ℝ) * R.eval (t : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmul_sum : (∑ u : Fin (r * (4 * r ^ 2)) → Bool,
        (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u * p u) =
        (-1 : ℝ) ^ (t + 1) * (Nat.choose (2 * r) t : ℝ) *
          ∑ u : Fin (r * (4 * r ^ 2)) → Bool, mpSliceDist r t u * p u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hmul_sum, hslice_avg t ht, pow_succ]
    ring
  rw [h1, hrewrite, alt_binom_sum_poly_eq_zero (2 * r) R (by omega), neg_zero, mul_zero]

/-- `mpBaseDual r` is an exact threshold-degree dual witness for `mpBool r` up to degree `r - 1`. -/
theorem mpBaseDual_isThresholdDual {r : ℕ} (hr : 1 ≤ r) :
    IsThresholdDual (sgnFn (mpBool r)) (r - 1) (mpBaseDual r) := by
  refine ⟨mpBaseDual_l1 r, fun S hS => ?_, fun u => (mpBaseDual_sign_and_abs r u).1⟩
  exact mpBaseDual_orth hr (walshChi_mem_polySubmodule hS)

/-- **Base Dual `t = 0` First-Bit Mass Bound (`mpBaseDual_t0_firstBit_mass`):**
For every `r ≥ 1`, the total `|mpBaseDual r|` mass on inputs `u` with `wtProfile r u = mpTargetWt r 0`
and first bit `true` in every block (`∀ i : Fin r, blockUnflatten u i ⟨0, _⟩ = true`) is at least
`(1 / 144 : ℝ) ^ r`. -/
theorem mpBaseDual_t0_firstBit_mass {r : ℕ} (hr : 1 ≤ r) :
    (1 / 144 : ℝ) ^ r ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin (r * (4 * r ^ 2)) → Bool =>
          wtProfile r u = mpTargetWt r 0 ∧
            ∀ i : Fin r, blockUnflatten u i ⟨0, by positivity⟩ = true),
        |mpBaseDual r u| := by
  let kr := 4 * r ^ 2
  have hkr_pos : 0 < kr := by positivity
  let S0 := Finset.univ.filter fun u : Fin (r * kr) → Bool =>
    wtProfile r u = mpTargetWt r 0 ∧ ∀ i : Fin r, blockUnflatten u i ⟨0, hkr_pos⟩ = true
  -- Lower bound each `|mpBaseDual r u|` by the `t = 0` summand `(4^r)⁻¹ * (sliceCard r w₀)⁻¹`.
  have hpt : ∀ u ∈ S0, ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * (sliceCard r (mpTargetWt r 0))⁻¹ ≤
      |mpBaseDual r u| := by
    intro u hu
    rw [(mpBaseDual_sign_and_abs r u).2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmem0 : (0 : ℕ) ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    have hterm_nn : ∀ t ∈ Finset.range (2 * r + 1),
        0 ≤ (Nat.choose (2 * r) t : ℝ) * mpSliceDist r t u := fun t _ =>
      mul_nonneg (Nat.cast_nonneg _) (mpSliceDist_nonneg r t u)
    have hle := Finset.single_le_sum hterm_nn hmem0
    have hwt : wtProfile r u = mpTargetWt r 0 := (Finset.mem_filter.mp hu).2.1
    simpa [mpSliceDist, hwt] using hle
  -- Compute `|S0| = ∏ i : Fin r, C(kr - 1, mpTargetWt r 0 i - 1)`.
  have hcard_block : ∀ (w : ℕ), 1 ≤ w → w ≤ kr →
      ((Finset.univ.filter fun v : Fin kr → Bool =>
          hammingWeight v = w ∧ v ⟨0, hkr_pos⟩ = true).card : ℝ) * (kr : ℝ) =
        (w : ℝ) * (Nat.choose kr w : ℝ) := by
    intro w hw1 hwk
    let e : {v : Fin kr → Bool // hammingWeight v = w ∧ v ⟨0, hkr_pos⟩ = true} ≃
        {B : Finset (Fin (kr - 1)) // B.card = w - 1} :=
      { toFun := fun v =>
          ⟨Finset.univ.filter fun j : Fin (kr - 1) => v.1 ⟨j.val + 1, by omega⟩ = true, by
            have htot : hammingWeight v.1 = 1 +
                (Finset.univ.filter fun j : Fin (kr - 1) => v.1 ⟨j.val + 1, by omega⟩ = true).card := by
              let T := Finset.univ.filter fun j : Fin kr => v.1 j = true
              have h0mem : (⟨0, hkr_pos⟩ : Fin kr) ∈ T :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2.2⟩
              have herase : (T.erase ⟨0, hkr_pos⟩).card =
                  (Finset.univ.filter fun j : Fin (kr - 1) => v.1 ⟨j.val + 1, by omega⟩ = true).card := by
                refine Finset.card_bij (fun j hj => ⟨j.val - 1, by
                    have hne : j ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj
                    have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
                    omega⟩) ?_ ?_ ?_
                · intro j hj
                  have hne : j ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj
                  have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
                  have hmem := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  convert hmem using 2; ext; dsimp only; omega
                · intro j₁ hj₁ j₂ hj₂ h
                  have hne1 : j₁ ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj₁
                  have hne2 : j₂ ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj₂
                  have hp1 : 0 < j₁.val := Nat.pos_of_ne_zero fun h0 => hne1 (Fin.ext h0)
                  have hp2 : 0 < j₂.val := Nat.pos_of_ne_zero fun h0 => hne2 (Fin.ext h0)
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  exact Fin.ext (by omega)
                · intro j hj
                  have hmem := (Finset.mem_filter.mp hj).2
                  refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; simp [Fin.ext_iff] at h,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩, ?_⟩
                  ext; dsimp only; omega
              have hc := Finset.card_erase_add_one h0mem
              change T.card = 1 + _
              rw [← hc, herase]; omega
            have hwv := v.2.1
            omega⟩
        invFun := fun B =>
          ⟨fun j => if h0 : j.val = 0 then true
            else decide ((⟨j.val - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) j.isLt⟩ :
              Fin (kr - 1)) ∈ B.1), by
            refine ⟨?_, by simp⟩
            let T := Finset.univ.filter fun j : Fin kr =>
              (if h0 : j.val = 0 then true
                else decide ((⟨j.val - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) j.isLt⟩ :
                  Fin (kr - 1)) ∈ B.1)) = true
            have h0mem : (⟨0, hkr_pos⟩ : Fin kr) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
            have herase : (T.erase ⟨0, hkr_pos⟩).card = B.1.card := by
              refine Finset.card_bij (fun j hj => ⟨j.val - 1, by
                  have hne : j ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj
                  have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
                  omega⟩) ?_ ?_ ?_
              · intro j hj
                have hne : j ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj
                have hnz : j.val ≠ 0 := fun h0 => hne (Fin.ext h0)
                have hmem := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
                simp only [hnz, ↓reduceDIte, decide_eq_true_eq] at hmem
                exact hmem
              · intro j₁ hj₁ j₂ hj₂ h
                have hne1 : j₁ ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj₁
                have hne2 : j₂ ≠ ⟨0, hkr_pos⟩ := Finset.ne_of_mem_erase hj₂
                have hp1 : 0 < j₁.val := Nat.pos_of_ne_zero fun h0 => hne1 (Fin.ext h0)
                have hp2 : 0 < j₂.val := Nat.pos_of_ne_zero fun h0 => hne2 (Fin.ext h0)
                have hv := congrArg Fin.val h
                dsimp only at hv
                exact Fin.ext (by omega)
              · intro j hj
                refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr
                  ⟨by intro h; simp [Fin.ext_iff] at h,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩⟩, ?_⟩
                ext; dsimp only; omega
            have hc := Finset.card_erase_add_one h0mem
            change T.card = w
            rw [← hc, herase, B.2]; omega⟩
        left_inv := fun v => by
          apply Subtype.ext; funext j
          by_cases h0 : j.val = 0
          · have hj0 : j = ⟨0, hkr_pos⟩ := Fin.ext h0
            subst hj0; simp [v.2.2]
          · simp only [h0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            have hjp : 0 < j.val := Nat.pos_of_ne_zero h0
            have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin kr) = j := Fin.ext (by dsimp only; omega)
            rw [heq]; cases v.1 j <;> simp
        right_inv := fun B => by
          apply Subtype.ext; ext j
          simp }
    have hcard_nat : (Finset.univ.filter fun v : Fin kr → Bool =>
        hammingWeight v = w ∧ v ⟨0, hkr_pos⟩ = true).card = Nat.choose (kr - 1) (w - 1) := by
      have h1 : (Finset.univ.filter fun v : Fin kr → Bool =>
          hammingWeight v = w ∧ v ⟨0, hkr_pos⟩ = true).card =
          Fintype.card {v : Fin kr → Bool // hammingWeight v = w ∧ v ⟨0, hkr_pos⟩ = true} :=
        (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_subtype]
      have hpow : (Finset.univ.filter fun B : Finset (Fin (kr - 1)) => B.card = w - 1) =
          Finset.powersetCard (w - 1) Finset.univ := by
        ext B; simp [Finset.mem_powersetCard]
      rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_nat]
    have hident : Nat.choose (kr - 1) (w - 1) * kr = w * Nat.choose kr w := by
      obtain ⟨kr', hkr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkr_pos)
      obtain ⟨w', hw'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
      rw [hkr', hw', Nat.succ_sub_one, Nat.succ_sub_one]
      have h := Nat.add_one_mul_choose_eq kr' w'
      linarith
    exact_mod_cast hident
  have hS0_ratio : (S0.card : ℝ) / sliceCard r (mpTargetWt r 0) =
      ∏ i : Fin r, ((2 * i.val + 1 : ℝ) ^ 2 / (kr : ℝ)) := by
    let e : (Fin (r * kr) → Bool) ≃ (Fin r → Fin kr → Bool) :=
      { toFun := blockUnflatten
        invFun := blockFlatten
        left_inv := blockFlatten_unflatten
        right_inv := blockUnflatten_flatten }
    have hcard_S0 : S0.card =
        (Fintype.piFinset fun i : Fin r =>
          Finset.univ.filter fun v : Fin kr → Bool =>
            hammingWeight v = mpTargetWt r 0 i ∧ v ⟨0, hkr_pos⟩ = true).card := by
      refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
      · intro u hu
        have ⟨hwt, hbit⟩ := (Finset.mem_filter.mp hu).2
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hwt i, hbit i⟩
      · intro u₁ _ u₂ _ h; exact e.injective h
      · intro z hz
        rw [Fintype.mem_piFinset] at hz
        refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply z⟩
        · funext i
          change hammingWeight (blockUnflatten (blockFlatten z) i) = mpTargetWt r 0 i
          rw [blockUnflatten_flatten]
          exact (Finset.mem_filter.mp (hz i)).2.1
        · intro i
          change blockUnflatten (blockFlatten z) i ⟨0, hkr_pos⟩ = true
          rw [blockUnflatten_flatten]
          exact (Finset.mem_filter.mp (hz i)).2.2
    rw [hcard_S0, Fintype.card_piFinset]
    dsimp only [sliceCard]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hw0 : mpTargetWt r 0 i = (2 * i.val + 1) ^ 2 := by
      dsimp only [mpTargetWt]
      have h0 : (2 * i.val + 1 : ℤ) - ((0 : ℕ) : ℤ) = ((2 * i.val + 1 : ℕ) : ℤ) := by omega
      rw [h0, Int.natAbs_natCast]
    have hw1 : 1 ≤ mpTargetWt r 0 i := by rw [hw0]; exact Nat.one_le_pow 2 _ (by omega)
    have hwk : mpTargetWt r 0 i ≤ kr := le_of_lt (mpTargetWt_lt (Nat.zero_le _) i)
    have hcb := hcard_block (mpTargetWt r 0 i) hw1 hwk
    have hch_pos : (0 : ℝ) < (Nat.choose kr (mpTargetWt r 0 i) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hwk)
    have hkr_rpos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr hkr_pos
    rw [div_eq_div_iff (ne_of_gt hch_pos) (ne_of_gt hkr_rpos)]
    rw [hcb, hw0]
    push_cast; ring
  have hprod_ge : (1 / 36 : ℝ) ^ r ≤ ∏ i : Fin r, ((2 * i.val + 1 : ℝ) ^ 2 / (kr : ℝ)) := by
    have h1 : (∏ i : Fin r, ((2 * i.val + 1 : ℝ) ^ 2 / (kr : ℝ))) =
        (∏ i : Fin r, ((2 * i.val + 1 : ℝ) / (2 * (r : ℝ)))) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [kr]
      push_cast; rw [div_pow]; ring
    rw [h1]
    have hfact_prod : (Nat.factorial r : ℝ) ≤ ∏ i : Fin r, (2 * (i.val : ℝ) + 1) := by
      have hnat_le : Nat.factorial r ≤ ∏ i : Fin r, (2 * i.val + 1) := by
        have hfac_eq : Nat.factorial r = ∏ i : Fin r, (i.val + 1) := by
          have hnat : ∀ n : ℕ, Nat.factorial n = ∏ i ∈ Finset.range n, (i + 1) := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn => rw [Finset.prod_range_succ, ← ihn, Nat.factorial_succ, mul_comm]
          rw [hnat r, ← Fin.prod_univ_eq_prod_range]
        rw [hfac_eq]
        exact Finset.prod_le_prod fun i _ => by omega
      exact_mod_cast hnat_le
    have hlin_ge : (1 / 6 : ℝ) ^ r ≤ ∏ i : Fin r, ((2 * (i.val : ℝ) + 1) / (2 * (r : ℝ))) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hden_pos : (0 : ℝ) < (2 * (r : ℝ)) ^ r := by positivity
      rw [le_div_iff₀ hden_pos]
      have h3f := pow_le_three_pow_mul_factorial r
      calc (1 / 6 : ℝ) ^ r * (2 * (r : ℝ)) ^ r
          = (r : ℝ) ^ r / 3 ^ r := by
              rw [← mul_pow, ← div_pow]; congr 1; ring
        _ ≤ (Nat.factorial r : ℝ) := (div_le_iff₀' (by positivity)).mpr h3f
        _ ≤ ∏ i : Fin r, (2 * (i.val : ℝ) + 1) := hfact_prod
    have hsq := pow_le_pow_left₀ (by positivity) hlin_ge 2
    refine le_trans ?_ hsq
    rw [← pow_mul, mul_comm r 2, pow_mul]
    norm_num
  have hsum_lb : ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * ((S0.card : ℝ) / sliceCard r (mpTargetWt r 0)) ≤
      ∑ u ∈ S0, |mpBaseDual r u| := by
    calc ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * ((S0.card : ℝ) / sliceCard r (mpTargetWt r 0))
        = (S0.card : ℝ) * (((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * (sliceCard r (mpTargetWt r 0))⁻¹) := by
            rw [div_eq_mul_inv]; ring
      _ = ∑ _u ∈ S0, (((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * (sliceCard r (mpTargetWt r 0))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ S0, |mpBaseDual r u| := Finset.sum_le_sum hpt
  calc (1 / 144 : ℝ) ^ r
      = ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * (1 / 36 : ℝ) ^ r := by
          push_cast; rw [pow_mul (2 : ℝ) 2 r, ← inv_pow, ← mul_pow]
          congr 1; norm_num
    _ ≤ ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * ∏ i : Fin r, ((2 * (i.val : ℝ) + 1) ^ 2 / (kr : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    _ = ((2 ^ (2 * r) : ℕ) : ℝ)⁻¹ * ((S0.card : ℝ) / sliceCard r (mpTargetWt r 0)) := by
        rw [hS0_ratio]
    _ ≤ ∑ u ∈ S0, |mpBaseDual r u| := hsum_lb

/-! ## Section 4: Coordinate-Grouping Embedding, Smooth Dual, & Pattern-Matrix Lifting -/

/-- Coordinate-grouping block embedding `mpEmbedBlock m a i u`: for `i < r := m / 2`, repeats
`u i 0` across the first `s_i := a i - (2 i + 1)² + 1` coordinates, places `u i 1 .. u i (4 r² - 1)`
in the next `4 r² - 1` coordinates, and pads with `false`; for `i ≥ r`, places `a i` copies of
`true` followed by `false`. -/
def mpEmbedBlock (m : ℕ) (a : Fin m → ℕ) (i : Fin m)
    (u : Fin (m / 2) → Fin (4 * (m / 2) ^ 2) → Bool) : Fin (4 * m ^ 2) → Bool :=
  let r := m / 2
  let kr := 4 * r ^ 2
  if hi : i.val < r then
    let i' : Fin r := ⟨i.val, hi⟩
    let s := a i - (2 * i.val + 1) ^ 2 + 1
    fun j =>
      if j.val < s then
        if hkr : 0 < kr then u i' ⟨0, hkr⟩ else false
      else if hj2 : j.val - s + 1 < kr then
        u i' ⟨j.val - s + 1, hj2⟩
      else false
  else
    fun j => decide (j.val < a i)

/-- Flattened coordinate-grouping embedding `mpEmbed m a : (Fin (4 r³) → Bool) → (Fin (4 m³) → Bool)`. -/
def mpEmbed (m : ℕ) (a : Fin m → ℕ) (u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool) :
    Fin (m * (4 * m ^ 2)) → Bool :=
  blockFlatten (fun i => mpEmbedBlock m a i (blockUnflatten u))

/-- Exact Hamming-weight formula for `mpEmbedBlock m a i`: linear (degree `≤ 1`) in the bits of `u`. -/
theorem hammingWeight_mpEmbedBlock {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ} (ha : a ∈ mpGoodProfile m)
    (i : Fin m) (u : Fin (m / 2) → Fin (4 * (m / 2) ^ 2) → Bool) :
    (hammingWeight (mpEmbedBlock m a i u) : ℝ) =
      if hi : i.val < m / 2 then
        let i' : Fin (m / 2) := ⟨i.val, hi⟩
        let hkr : 0 < 4 * (m / 2) ^ 2 := by
          have hr : 1 ≤ m / 2 := by omega
          positivity
        ((a i - (2 * i.val + 1) ^ 2 : ℕ) : ℝ) * (if u i' ⟨0, hkr⟩ = true then 1 else 0) +
          (hammingWeight (u i') : ℝ)
      else (a i : ℝ) := by
  let k := 4 * m ^ 2
  have hr : 1 ≤ m / 2 := by omega
  have hkr : 0 < 4 * (m / 2) ^ 2 := by positivity
  have h4r2_le : 4 * (m / 2) ^ 2 ≤ m ^ 2 := by
    have h2r : 2 * (m / 2) ≤ m := by omega
    have hsq := Nat.pow_le_pow_left h2r 2
    nlinarith
  have hai := (mem_mpGoodProfile_iff m a).mp ha i
  by_cases hi : i.val < m / 2
  · simp only [hi, ↓reduceDIte]
    let i' : Fin (m / 2) := ⟨i.val, hi⟩
    have hw0_lt : (2 * i.val + 1) ^ 2 < 4 * (m / 2) ^ 2 := by
      have h1 : 2 * i.val + 1 ≤ 2 * (m / 2) - 1 := by omega
      have hsq := Nat.pow_le_pow_left h1 2
      have hlt : (2 * (m / 2) - 1) ^ 2 < 4 * (m / 2) ^ 2 := by
        zify [show 1 ≤ 2 * (m / 2) by omega]; nlinarith
      exact lt_of_le_of_lt hsq hlt
    have hw0_le_a : (2 * i.val + 1) ^ 2 ≤ a i := le_trans (le_of_lt hw0_lt) (le_trans h4r2_le hai.1)
    let s := a i - (2 * i.val + 1) ^ 2 + 1
    have hs_end : s + (4 * (m / 2) ^ 2 - 1) ≤ k := by
      dsimp only [s, k]
      have h1 : 1 ≤ (2 * i.val + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    -- Split true positions in `Fin k` into `j < s` and `s ≤ j < s + (4 * (m/2)^2 - 1)`.
    let T := Finset.univ.filter fun j : Fin k => mpEmbedBlock m a i u j = true
    let T1 := T.filter fun j : Fin k => j.val < s
    let T2 := T.filter fun j : Fin k => s ≤ j.val
    have hT_card : T.card = T1.card + T2.card := by
      have hdisj : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext j
      simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hT; by_cases hlt : j.val < s
        · exact Or.inl ⟨hT, hlt⟩
        · exact Or.inr ⟨hT, by omega⟩
      · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
    have hT1_card : T1.card = if u i' ⟨0, hkr⟩ = true then s else 0 := by
      cases hu0 : u i' ⟨0, hkr⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hlt : j.val < a i - (2 * i.val + 1) ^ 2 + 1 := (Finset.mem_filter.mp hj).2
        dsimp only [mpEmbedBlock] at hmem
        simp only [hi, ↓reduceDIte, hlt, ↓reduceIte, hkr] at hmem
        change u i' ⟨0, hkr⟩ = true at hmem
        rw [hu0] at hmem; cases hmem
      · simp only [↓reduceIte]
        rw [← Finset.card_range s]
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro t ht
          have ht' : t < s := Finset.mem_range.mp ht
          have ht'' : t < a i - (2 * i.val + 1) ^ 2 + 1 := ht'
          refine ⟨⟨t, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ht'⟩, rfl⟩
          dsimp only [mpEmbedBlock]
          simp only [hi, ↓reduceDIte, ht'', ↓reduceIte, hkr]
          exact hu0
    have hT2_card : T2.card =
        (Finset.univ.filter fun l : Fin (4 * (m / 2) ^ 2) => 0 < l.val ∧ u i' l = true).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val - s + 1, by
          have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hge := (Finset.mem_filter.mp hj).2
          have hnot : ¬ (j.val < a i - (2 * i.val + 1) ^ 2 + 1) := by dsimp only [s] at hge; omega
          dsimp only [mpEmbedBlock] at hmem
          simp only [hi, ↓reduceDIte, hnot, ↓reduceIte] at hmem
          by_contra hbad
          have hbad' : ¬ (j.val - (a i - (2 * i.val + 1) ^ 2 + 1) + 1 < 4 * (m / 2) ^ 2) := hbad
          simp only [hbad', ↓reduceDIte] at hmem
          cases hmem⟩) ?_ ?_ ?_
      · intro j hj
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hge := (Finset.mem_filter.mp hj).2
        have hnot : ¬ (j.val < a i - (2 * i.val + 1) ^ 2 + 1) := by dsimp only [s] at hge; omega
        dsimp only [mpEmbedBlock] at hmem
        simp only [hi, ↓reduceDIte, hnot, ↓reduceIte] at hmem
        have hlt : j.val - (a i - (2 * i.val + 1) ^ 2 + 1) + 1 < 4 * (m / 2) ^ 2 := by
          by_contra hbad
          simp only [hbad, ↓reduceDIte] at hmem
          cases hmem
        simp only [hlt, ↓reduceDIte] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, hmem⟩
      · intro j₁ hj₁ j₂ hj₂ h
        have hge1 := (Finset.mem_filter.mp hj₁).2
        have hge2 := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro l hl
        have ⟨hlpos, hltrue⟩ := (Finset.mem_filter.mp hl).2
        have hjlt : s + l.val - 1 < k := by omega
        have hge : s ≤ s + l.val - 1 := by omega
        have hnot : ¬ (s + l.val - 1 < a i - (2 * i.val + 1) ^ 2 + 1) := by dsimp only [s]; omega
        have hsub : s + l.val - 1 - (a i - (2 * i.val + 1) ^ 2 + 1) + 1 = l.val := by
          dsimp only [s]; omega
        refine ⟨⟨s + l.val - 1, hjlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hge⟩, by ext; dsimp only; omega⟩
        dsimp only [mpEmbedBlock]
        simp only [hi, ↓reduceDIte, hnot, ↓reduceIte, hsub, l.isLt]
        exact hltrue
    have hwt_split : hammingWeight (u i') =
        (if u i' ⟨0, hkr⟩ = true then 1 else 0) +
          (Finset.univ.filter fun l : Fin (4 * (m / 2) ^ 2) => 0 < l.val ∧ u i' l = true).card := by
      let U := Finset.univ.filter fun l : Fin (4 * (m / 2) ^ 2) => u i' l = true
      have herase : U.erase ⟨0, hkr⟩ =
          Finset.univ.filter fun l : Fin (4 * (m / 2) ^ 2) => 0 < l.val ∧ u i' l = true := by
        ext l
        simp only [U, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, ht⟩; exact ⟨Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0), ht⟩
        · rintro ⟨hpos, ht⟩; exact ⟨fun h0 => Nat.ne_of_gt hpos (congrArg Fin.val h0), ht⟩
      have hU_eq : hammingWeight (u i') = U.card := rfl
      rw [hU_eq, ← herase]
      cases hu0 : u i' ⟨0, hkr⟩
      · have hnot : (⟨0, hkr⟩ : Fin (4 * (m / 2) ^ 2)) ∉ U := by simp [U, hu0]
        rw [Finset.erase_eq_of_notMem hnot]; simp
      · have hmem : (⟨0, hkr⟩ : Fin (4 * (m / 2) ^ 2)) ∈ U := by simp [U, hu0]
        have := Finset.card_erase_add_one hmem
        simp only [↓reduceIte]; omega
    have hT_eq : hammingWeight (mpEmbedBlock m a i u) = T.card := rfl
    rw [hT_eq, hT_card, hT1_card, hT2_card, hwt_split]
    cases u i' ⟨0, hkr⟩
    · simp [s]
    · simp [s]; ring
  · simp only [hi, ↓reduceDIte]
    have ha_le_k : a i ≤ k := le_trans hai.2 (by dsimp only [k]; nlinarith)
    have hcard : hammingWeight (mpEmbedBlock m a i u) = a i := by
      dsimp only [hammingWeight, mpEmbedBlock]
      simp only [hi, ↓reduceDIte]
      conv_rhs => rw [← Finset.card_range (a i)]
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro t ht
        have ht' : t < a i := Finset.mem_range.mp ht
        exact ⟨⟨t, lt_of_lt_of_le ht' ha_le_k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht'⟩, rfl⟩
    exact_mod_cast hcard

/-- Exact `mpBool` preservation under `mpEmbed m a`: `mpBool m (mpEmbed m a u) = mpBool (m / 2) u`. -/
theorem mpBool_mpEmbed {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ} (ha : a ∈ mpGoodProfile m)
    (u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool) :
    mpBool m (mpEmbed m a u) = mpBool (m / 2) u := by
  have hr : 1 ≤ m / 2 := by omega
  have hkr : 0 < 4 * (m / 2) ^ 2 := by positivity
  apply Bool.eq_iff_iff.mpr
  rw [mpBool_eq_true_iff_pos_wt, mpBool_eq_true_iff_pos_wt]
  constructor
  · intro h i'
    have hi : i'.val < m := by omega
    have hpos := h ⟨i'.val, hi⟩
    have hwt := hammingWeight_mpEmbedBlock hm ha ⟨i'.val, hi⟩ (blockUnflatten u)
    dsimp only [mpEmbed] at hpos
    rw [blockUnflatten_flatten] at hpos
    simp only [i'.isLt, ↓reduceDIte] at hwt
    have hposR : (0 : ℝ) < (hammingWeight (mpEmbedBlock m a ⟨i'.val, hi⟩ (blockUnflatten u)) : ℝ) :=
      Nat.cast_pos.mpr hpos
    rw [hwt] at hposR
    by_contra h0
    have hzero : hammingWeight (blockUnflatten u i') = 0 := by omega
    have hu0 : blockUnflatten u i' ⟨0, hkr⟩ = false := by
      cases hbit : blockUnflatten u i' ⟨0, hkr⟩
      · rfl
      · have : 0 < hammingWeight (blockUnflatten u i') :=
          Finset.card_pos.mpr ⟨⟨0, hkr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩⟩
        omega
    simp [hu0, hzero] at hposR
  · intro h i
    dsimp only [mpEmbed]
    rw [blockUnflatten_flatten]
    have hwt := hammingWeight_mpEmbedBlock hm ha i (blockUnflatten u)
    suffices hposR : (0 : ℝ) < (hammingWeight (mpEmbedBlock m a i (blockUnflatten u)) : ℝ) from
      Nat.cast_pos.mp hposR
    rw [hwt]
    split_ifs with hi
    · have h1 : (0 : ℝ) < (hammingWeight (blockUnflatten u ⟨i.val, hi⟩) : ℝ) :=
        Nat.cast_pos.mpr (h ⟨i.val, hi⟩)
      have h2 : (0 : ℝ) ≤ ((a i - (2 * i.val + 1) ^ 2 : ℕ) : ℝ) *
          (if blockUnflatten u ⟨i.val, hi⟩ ⟨0, hkr⟩ = true then 1 else 0) := by
        split_ifs <;> positivity
      linarith
    · have hai := (mem_mpGoodProfile_iff m a).mp ha i
      have hm2 : 0 < m ^ 2 := by positivity
      exact Nat.cast_pos.mpr (lt_of_lt_of_le hm2 hai.1)

/-- Exact weight match at `t = 0` with first bit `true`: `wtProfile m (mpEmbed m a u) = a`. -/
theorem wtProfile_mpEmbed_t0 {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ} (ha : a ∈ mpGoodProfile m)
    {u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool}
    (hwt : wtProfile (m / 2) u = mpTargetWt (m / 2) 0)
    (hbit : ∀ i' : Fin (m / 2), blockUnflatten u i' ⟨0, by
      have h1 : 1 ≤ m / 2 := by omega
      exact Nat.mul_pos (by decide) (Nat.pow_pos h1)⟩ = true) :
    wtProfile m (mpEmbed m a u) = a := by
  funext i
  dsimp only [wtProfile, mpEmbed]
  rw [blockUnflatten_flatten]
  have hreal := hammingWeight_mpEmbedBlock hm ha i (blockUnflatten u)
  apply Nat.cast_injective (R := ℝ)
  rw [hreal]
  split_ifs with hi
  · let i' : Fin (m / 2) := ⟨i.val, hi⟩
    have hkr : 0 < 4 * (m / 2) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have h4r2 : 4 * (m / 2) ^ 2 ≤ m ^ 2 := by
      have h2r : 2 * (m / 2) ≤ m := by omega
      have := Nat.pow_le_pow_left h2r 2; nlinarith
    have hnat : ((2 * (i'.val : ℤ) + 1) - ((0 : ℕ) : ℤ)).natAbs = 2 * i.val + 1 := by
      dsimp only [i']; omega
    have hw0_lt : (2 * i.val + 1) ^ 2 < 4 * (m / 2) ^ 2 := by
      have := mpTargetWt_lt (r := m / 2) (t := 0) (Nat.zero_le _) i'
      simp only [mpTargetWt, hnat] at this
      exact this
    have hai := (mem_mpGoodProfile_iff m a).mp ha i
    have hle : (2 * i.val + 1) ^ 2 ≤ a i := le_trans (le_of_lt hw0_lt) (le_trans h4r2 hai.1)
    have hu_wt : hammingWeight (blockUnflatten u ⟨i.val, hi⟩) = (2 * i.val + 1) ^ 2 := by
      have := congrFun hwt i'
      simp only [wtProfile, mpTargetWt, hnat] at this
      exact this
    have h0 : blockUnflatten u ⟨i.val, hi⟩ ⟨0, hkr⟩ = true := hbit i'
    simp only [h0, ↓reduceIte, mul_one, hu_wt]
    rw [Nat.cast_sub hle]
    ring
  · rfl

/-- The block Hamming weight `u ↦ (wtProfile m (mpEmbed m a u) i : ℝ)` lies in `polySubmodule _ 1`. -/
theorem wtProfile_mpEmbed_mem_polySubmodule_one {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ}
    (ha : a ∈ mpGoodProfile m) (i : Fin m) :
    (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
      (wtProfile m (mpEmbed m a u) i : ℝ)) ∈
      polySubmodule ((m / 2) * (4 * (m / 2) ^ 2)) 1 := by
  have hr : 1 ≤ m / 2 := by omega
  have hkr : 0 < 4 * (m / 2) ^ 2 := by positivity
  have hconst : ∀ c : ℝ,
      (fun _ : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool => c) ∈
        polySubmodule ((m / 2) * (4 * (m / 2) ^ 2)) 1 := by
    intro c
    have heq : (fun _ : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool => c) =
        c • walshChi (n := (m / 2) * (4 * (m / 2) ^ 2)) ∅ := by
      ext u; simp [walshChi_empty]
    rw [heq]
    exact Submodule.smul_mem _ c (walshChi_mem_polySubmodule (by simp))
  have hbit : ∀ (p : Fin ((m / 2) * (4 * (m / 2) ^ 2))),
      (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool => if u p = true then (1 : ℝ) else 0) ∈
        polySubmodule ((m / 2) * (4 * (m / 2) ^ 2)) 1 := by
    intro p
    have heq : (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
        if u p = true then (1 : ℝ) else 0) =
        mlMonomial ({p} : Finset (Fin ((m / 2) * (4 * (m / 2) ^ 2)))) := by
      ext u; simp [mlMonomial]
    rw [heq]
    exact mlMonomial_mem_polySubmodule (by simp)
  by_cases hi : i.val < m / 2
  · let i' : Fin (m / 2) := ⟨i.val, hi⟩
    let idx (j : Fin (4 * (m / 2) ^ 2)) : Fin ((m / 2) * (4 * (m / 2) ^ 2)) :=
      ⟨i'.val * (4 * (m / 2) ^ 2) + j.val, by
        calc i'.val * (4 * (m / 2) ^ 2) + j.val
            < i'.val * (4 * (m / 2) ^ 2) + 4 * (m / 2) ^ 2 := Nat.add_lt_add_left j.isLt _
          _ = (i'.val + 1) * (4 * (m / 2) ^ 2) := (Nat.succ_mul _ _).symm
          _ ≤ (m / 2) * (4 * (m / 2) ^ 2) := Nat.mul_le_mul_right _ i'.isLt⟩
    have heq : (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
          (wtProfile m (mpEmbed m a u) i : ℝ)) =
        ((a i - (2 * i.val + 1) ^ 2 : ℕ) : ℝ) •
          (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
            if u (idx ⟨0, hkr⟩) = true then (1 : ℝ) else 0) +
        ∑ j : Fin (4 * (m / 2) ^ 2),
          (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
            if u (idx j) = true then (1 : ℝ) else 0) := by
      ext u
      simp only [wtProfile, mpEmbed, blockUnflatten_flatten, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply]
      rw [hammingWeight_mpEmbedBlock hm ha i (blockUnflatten u)]
      simp only [hi, ↓reduceDIte]
      have hwt_sum : (hammingWeight (blockUnflatten u i') : ℝ) =
          ∑ j : Fin (4 * (m / 2) ^ 2), if u (idx j) = true then (1 : ℝ) else 0 := by
        dsimp only [hammingWeight]
        rw [← Finset.sum_boole]
        rfl
      rw [hwt_sum]
      rfl
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hbit (idx ⟨0, hkr⟩)))
      (Submodule.sum_mem _ fun j _ => hbit (idx j))
  · have heq : (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
          (wtProfile m (mpEmbed m a u) i : ℝ)) =
        fun _ => (a i : ℝ) := by
      ext u
      simp only [wtProfile, mpEmbed, blockUnflatten_flatten]
      rw [hammingWeight_mpEmbedBlock hm ha i (blockUnflatten u)]
      simp only [hi, ↓reduceDIte]
    rw [heq]
    exact hconst (a i : ℝ)

/-- Block-symmetrized pushforward dual `mpPointwiseDual m a` for a fixed profile `a ∈ mpGoodProfile m`. -/
noncomputable def mpPointwiseDual (m : ℕ) (a : Fin m → ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) : ℝ :=
  (sliceCard m (wtProfile m z))⁻¹ *
    ∑ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
        wtProfile m (mpEmbed m a u) = wtProfile m z),
      mpBaseDual (m / 2) u

/-- Everywhere sign agreement and exact absolute-value formula for `mpPointwiseDual m a`. -/
theorem mpPointwiseDual_sign_and_abs {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ}
    (ha : a ∈ mpGoodProfile m) (z : Fin (m * (4 * m ^ 2)) → Bool) :
    0 ≤ mpPointwiseDual m a z * sgnFn (mpBool m) z ∧
    |mpPointwiseDual m a z| =
      (sliceCard m (wtProfile m z))⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
            wtProfile m (mpEmbed m a u) = wtProfile m z),
          |mpBaseDual (m / 2) u| := by
  have hsc_pos : 0 < sliceCard m (wtProfile m z) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (by
      dsimp only [wtProfile, hammingWeight]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
  have hmp_same : ∀ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
      wtProfile m (mpEmbed m a u) = wtProfile m z),
      sgnFn (mpBool m) z = sgnFn (mpBool (m / 2)) u := by
    intro u hu
    have hwt := (Finset.mem_filter.mp hu).2
    have hmp : mpBool m z = mpBool m (mpEmbed m a u) := by
      apply Bool.eq_iff_iff.mpr
      rw [mpBool_eq_true_iff_pos_wt, mpBool_eq_true_iff_pos_wt]
      constructor <;> intro h i
      · have := congrFun hwt i; dsimp only [wtProfile] at this; rw [this]; exact h i
      · have := congrFun hwt i; dsimp only [wtProfile] at this; rw [← this]; exact h i
    rw [sgnFn, sgnFn, hmp, mpBool_mpEmbed hm ha u]
  have hprod : mpPointwiseDual m a z * sgnFn (mpBool m) z =
      (sliceCard m (wtProfile m z))⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
            wtProfile m (mpEmbed m a u) = wtProfile m z),
          |mpBaseDual (m / 2) u| := by
    dsimp only [mpPointwiseDual]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hmp_same u hu]
    have hnn := (mpBaseDual_sign_and_abs (m / 2) u).1
    have habs : |mpBaseDual (m / 2) u| = |mpBaseDual (m / 2) u * sgnFn (mpBool (m / 2)) u| := by
      rw [abs_mul, abs_sgnFn, mul_one]
    rw [habs, abs_of_nonneg hnn]
  have hnn : 0 ≤ (sliceCard m (wtProfile m z))⁻¹ *
      ∑ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
          wtProfile m (mpEmbed m a u) = wtProfile m z),
        |mpBaseDual (m / 2) u| :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hsc_pos)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨hprod ▸ hnn, ?_⟩
  have habs : |mpPointwiseDual m a z| = |mpPointwiseDual m a z * sgnFn (mpBool m) z| := by
    rw [abs_mul, abs_sgnFn, mul_one]
  rw [habs, hprod, abs_of_nonneg hnn]

/-- Exact `ℓ₁`-norm of `mpPointwiseDual m a` equals `1`. -/
theorem mpPointwiseDual_l1 {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ} (ha : a ∈ mpGoodProfile m) :
    (∑ z : Fin (m * (4 * m ^ 2)) → Bool, |mpPointwiseDual m a z|) = 1 := by
  simp_rw [(mpPointwiseDual_sign_and_abs hm ha _).2]
  have hswap : (∑ z : Fin (m * (4 * m ^ 2)) → Bool,
      (sliceCard m (wtProfile m z))⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
            wtProfile m (mpEmbed m a u) = wtProfile m z),
          |mpBaseDual (m / 2) u|) =
      ∑ u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool,
        |mpBaseDual (m / 2) u| *
          ∑ z ∈ Finset.univ.filter (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
              wtProfile m z = wtProfile m (mpEmbed m a u)),
            (sliceCard m (wtProfile m z))⁻¹ := by
    have h1 : ∀ z : Fin (m * (4 * m ^ 2)) → Bool,
        (sliceCard m (wtProfile m z))⁻¹ *
          (∑ u ∈ Finset.univ.filter (fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
              wtProfile m (mpEmbed m a u) = wtProfile m z), |mpBaseDual (m / 2) u|) =
          ∑ u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool,
            if wtProfile m (mpEmbed m a u) = wtProfile m z then
              (sliceCard m (wtProfile m z))⁻¹ * |mpBaseDual (m / 2) u| else 0 := by
      intro z
      rw [Finset.mul_sum, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h1 h2 h3
    · exact mul_comm _ _
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  rw [hswap]
  have hinner : ∀ u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool,
      (∑ z ∈ Finset.univ.filter (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
          wtProfile m z = wtProfile m (mpEmbed m a u)),
        (sliceCard m (wtProfile m z))⁻¹) = 1 := by
    intro u
    let w := wtProfile m (mpEmbed m a u)
    have hsc_pos : 0 < sliceCard m w :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (by
        dsimp only [w, wtProfile, hammingWeight]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
    have hcongr : (∑ z ∈ Finset.univ.filter (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
        wtProfile m z = w), (sliceCard m (wtProfile m z))⁻¹) =
        ∑ _z ∈ Finset.univ.filter (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
          wtProfile m z = w), (sliceCard m w)⁻¹ :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_wtProfile_eq m w]
    exact mul_inv_cancel₀ (ne_of_gt hsc_pos)
  simp_rw [hinner, mul_one]
  exact mpBaseDual_l1 (m / 2)

/-- Exact block-slice average of a single multilinear monomial `mlMonomial T` expressed via `descPoly`. -/
private theorem sum_mlMonomial_wtProfile {m : ℕ} (T : Finset (Fin (m * (4 * m ^ 2))))
    (w : Fin m → ℕ) (hw : ∀ i : Fin m, w i ≤ 4 * m ^ 2) :
    let k := 4 * m ^ 2
    let sliceT (i : Fin m) : Finset (Fin k) :=
      Finset.univ.filter fun j : Fin k =>
        (⟨i.val * k + j.val, by
          calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩ : Fin (m * k)) ∈ T
    (∑ z ∈ Finset.univ.filter (fun z : Fin (m * k) → Bool => wtProfile m z = w),
        mlMonomial T z) =
      sliceCard m w *
        ∏ i : Fin m, ((descPoly (sliceT i).card).eval (w i : ℝ) /
          (Nat.descFactorial k (sliceT i).card : ℝ)) := by
  intro k sliceT
  let e : (Fin (m * k) → Bool) ≃ (Fin m → Fin k → Bool) :=
    { toFun := blockUnflatten
      invFun := blockFlatten
      left_inv := blockFlatten_unflatten
      right_inv := blockUnflatten_flatten }
  have hmono_split : ∀ (z : Fin m → Fin k → Bool),
      mlMonomial T (blockFlatten z) = ∏ i : Fin m, mlMonomial (sliceT i) (z i) := by
    intro z
    simp only [mlMonomial]
    by_cases hall : ∀ i : Fin m, ∀ j ∈ sliceT i, z i j = true
    · have hT : ∀ q ∈ T, blockFlatten z q = true := by
        intro q hq
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 q
        have hk_pos : 0 < k := by dsimp only [k]; positivity
        have hmem : ⟨q.val % k, Nat.mod_lt q.val hk_pos⟩ ∈ sliceT
            ⟨q.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ q.isLt)⟩ := by
          simp only [sliceT, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hq using 1
          apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod q.val k
        exact hall _ _ hmem
      split_ifs with h1
      · symm
        exact Finset.prod_eq_one fun i _ => by
          split_ifs with hi
          · rfl
          · exact absurd (hall i) hi
      · exact absurd hT h1
    · push Not at hall
      obtain ⟨i₀, j₀, hj₀, hz₀⟩ := hall
      have hj₀_mem := (Finset.mem_filter.mp hj₀).2
      have hnotT : ¬ ∀ q ∈ T, blockFlatten z q = true := by
        intro hT
        have hval := hT _ hj₀_mem
        have hbf : blockFlatten z ⟨i₀.val * k + j₀.val, by
            calc i₀.val * k + j₀.val < i₀.val * k + k := Nat.add_lt_add_left j₀.isLt _
              _ = (i₀.val + 1) * k := (Nat.succ_mul _ _).symm
              _ ≤ m * k := Nat.mul_le_mul_right k i₀.isLt⟩ = z i₀ j₀ := by
          have := congrFun (congrFun (blockUnflatten_flatten z) i₀) j₀
          exact this
        rw [hbf] at hval; exact hz₀ hval
      simp only [hnotT, ↓reduceIte]
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      have : ¬ ∀ j ∈ sliceT i₀, z i₀ j = true := fun h => hz₀ (h j₀ hj₀)
      simp [this]
  have hsum_eq : (∑ z ∈ Finset.univ.filter (fun z : Fin (m * k) → Bool => wtProfile m z = w),
      mlMonomial T z) =
      ∑ u ∈ Fintype.piFinset (fun i : Fin m =>
        Finset.univ.filter fun v : Fin k → Bool => hammingWeight v = w i),
        mlMonomial T (blockFlatten u) := by
    refine Finset.sum_bij (fun z _ => e z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hz).2 i⟩
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro u hu
      rw [Fintype.mem_piFinset] at hu
      refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply u⟩
      funext i
      change hammingWeight (blockUnflatten (blockFlatten u) i) = w i
      rw [blockUnflatten_flatten]
      exact (Finset.mem_filter.mp (hu i)).2
    · intro z _
      change mlMonomial T z = mlMonomial T (blockFlatten (blockUnflatten z))
      rw [blockFlatten_unflatten]
  rw [hsum_eq]
  simp_rw [hmono_split]
  rw [(Finset.prod_univ_sum _ (fun i v => mlMonomial (sliceT i) v)).symm]
  dsimp only [sliceCard]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  -- Single-block average of `mlMonomial (sliceT i)` over weight-`w i` vectors.
  have hmono_mem : mlMonomial (sliceT i) ∈ polySubmodule k (sliceT i).card :=
    mlMonomial_mem_polySubmodule le_rfl
  -- Direct counting via `single_symmetrize_exists` / binomial identity.
  let Ti := sliceT i
  have hTi_le : Ti.card ≤ k := (Finset.card_le_univ Ti).trans_eq (Fintype.card_fin k)
  have hdesc_pos : (Nat.descFactorial k Ti.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hTi_le))
  have hcard_sup : (Finset.univ.filter fun v : Fin k → Bool =>
      hammingWeight v = w i ∧ ∀ r ∈ Ti, v r = true).card =
      if w i < Ti.card then 0 else Nat.choose (k - Ti.card) (w i - Ti.card) := by
    let eB : (Fin k → Bool) ≃ Finset (Fin k) :=
      { toFun := fun v => Finset.univ.filter fun r => v r = true
        invFun := fun A r => decide (r ∈ A)
        left_inv := fun v => funext fun r => by cases h : v r <;> simp [h]
        right_inv := fun A => by ext r; simp }
    have h1 : (Finset.univ.filter fun v : Fin k → Bool =>
        hammingWeight v = w i ∧ ∀ r ∈ Ti, v r = true).card =
        (Finset.univ.filter fun A : Finset (Fin k) => A.card = w i ∧ Ti ⊆ A).card := by
      refine Finset.card_bij (fun v _ => eB v) ?_ ?_ ?_
      · intro v hv
        have ⟨hwv, hsub⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, fun r hr => by simp [eB, hsub r hr]⟩
      · intro v₁ _ v₂ _ h; exact eB.injective h
      · intro A hA
        have ⟨hc, hsub⟩ := (Finset.mem_filter.mp hA).2
        refine ⟨eB.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r hr => by
          simp [eB, hsub hr]⟩, eB.apply_symm_apply A⟩
        have : Finset.univ.filter (fun r : Fin k => eB.symm A r = true) = A := by ext r; simp [eB]
        dsimp only [hammingWeight]; rw [this]; exact hc
    rw [h1]
    by_cases hlt : w i < Ti.card
    · simp only [hlt, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A _ ⟨hc, hsub⟩; have := Finset.card_le_card hsub; omega
    · simp only [hlt, ↓reduceIte]
      have hcomp : (Finset.univ.filter fun A : Finset (Fin k) => A.card = w i ∧ Ti ⊆ A).card =
          (Finset.powersetCard (w i - Ti.card) (Finset.univ \ Ti)).card := by
        refine Finset.card_bij (fun A _ => A \ Ti) ?_ ?_ ?_
        · intro A hA
          have ⟨hc, hsub⟩ := (Finset.mem_filter.mp hA).2
          rw [Finset.mem_powersetCard]
          exact ⟨fun r hr => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hr).2⟩,
            by rw [Finset.card_sdiff_of_subset hsub, hc]⟩
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1 := (Finset.mem_filter.mp hA₁).2.2
          have h2 := (Finset.mem_filter.mp hA₂).2.2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
        · intro B hB
          rw [Finset.mem_powersetCard] at hB
          have hdisj : Disjoint B Ti := Finset.disjoint_left.mpr fun r hr =>
            (Finset.mem_sdiff.mp (hB.1 hr)).2
          refine ⟨B ∪ Ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega, Finset.subset_union_right⟩,
            Finset.union_sdiff_cancel_right hdisj⟩
      rw [hcomp, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ Ti),
        Finset.card_univ, Fintype.card_fin]
  have hfilter : (∑ v ∈ Finset.univ.filter (fun v : Fin k → Bool => hammingWeight v = w i),
      mlMonomial Ti v) =
      ((Finset.univ.filter fun v : Fin k → Bool =>
        hammingWeight v = w i ∧ ∀ r ∈ Ti, v r = true).card : ℝ) := by
    have h1 : ∀ v : Fin k → Bool, mlMonomial Ti v = if ∀ r ∈ Ti, v r = true then 1 else 0 :=
      fun _ => rfl
    simp_rw [h1, Finset.sum_boole]
    congr 2; ext v; simp [Finset.mem_filter]
  rw [hfilter, hcard_sup, descPoly_eval_nat]
  have hid : ((if w i < Ti.card then 0 else Nat.choose (k - Ti.card) (w i - Ti.card) : ℕ) : ℝ) *
      (Nat.descFactorial k Ti.card : ℝ) =
      (Nat.choose k (w i) : ℝ) * (Nat.descFactorial (w i) Ti.card : ℝ) := by
    by_cases hlt : w i < Ti.card
    · simp [hlt, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp only [hlt, ↓reduceIte]
      have hsw : Ti.card ≤ w i := by omega
      have hwi : w i ≤ k := hw i
      have h1 := Nat.choose_mul_factorial_mul_factorial hwi
      have h2 := Nat.choose_mul_factorial_mul_factorial (show w i - Ti.card ≤ k - Ti.card by omega)
      have h3 := Nat.factorial_mul_descFactorial hTi_le
      have h4 := Nat.factorial_mul_descFactorial hsw
      have hsub : k - Ti.card - (w i - Ti.card) = k - w i := by omega
      rw [hsub] at h2
      have hnat : (k - Ti.card).choose (w i - Ti.card) * k.descFactorial Ti.card =
          k.choose (w i) * (w i).descFactorial Ti.card := by
        have hpos : 0 < (k - Ti.card).factorial * (w i - Ti.card).factorial * (k - w i).factorial := by
          positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc (k - Ti.card).choose (w i - Ti.card) * k.descFactorial Ti.card *
              ((k - Ti.card).factorial * (w i - Ti.card).factorial * (k - w i).factorial)
            = ((k - Ti.card).choose (w i - Ti.card) * (w i - Ti.card).factorial * (k - w i).factorial) *
                ((k - Ti.card).factorial * k.descFactorial Ti.card) := by ring
          _ = (k - Ti.card).factorial * k.factorial := by rw [h2, h3]
          _ = (k - Ti.card).factorial * (k.choose (w i) * (w i).factorial * (k - w i).factorial) := by
                rw [← h1]
          _ = (k - Ti.card).factorial * (k.choose (w i) *
                ((w i - Ti.card).factorial * (w i).descFactorial Ti.card) * (k - w i).factorial) := by
                rw [← h4]
          _ = k.choose (w i) * (w i).descFactorial Ti.card *
                ((k - Ti.card).factorial * (w i - Ti.card).factorial * (k - w i).factorial) := by ring
      exact_mod_cast hnat
  rw [← mul_div_assoc, eq_div_iff hdesc_pos]
  exact hid

/-- Product of `polySubmodule` elements across a `Finset` sums their degree bounds. -/
private theorem prod_mem_polySubmodule {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → (Fin n → Bool) → ℝ) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ polySubmodule n (deg i)) :
    (fun x : Fin n → Bool => ∏ i ∈ s, f i x) ∈ polySubmodule n (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have heq : (fun _ : Fin n → Bool => (1 : ℝ)) = walshChi (n := n) ∅ := by
        ext x; simp [walshChi_empty]
      rw [heq]
      exact walshChi_mem_polySubmodule le_rfl
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_mem_polySubmodule h1 h2

/-- Exact orthogonality of `mpPointwiseDual m a` to every polynomial of degree `≤ m / 2 - 1`. -/
theorem mpPointwiseDual_orth {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ} (ha : a ∈ mpGoodProfile m)
    {S : Finset (Fin (m * (4 * m ^ 2)))} (hS : S.card ≤ m / 2 - 1) :
    (∑ z : Fin (m * (4 * m ^ 2)) → Bool, mpPointwiseDual m a z * walshChi S z) = 0 := by
  let k := 4 * m ^ 2
  let r := m / 2
  let kr := 4 * r ^ 2
  have hr : 1 ≤ r := by omega
  -- Rewrite via `mem_polySubmodule_iff_mlSum` so it suffices to check each monomial `mlMonomial T`
  -- with `T.card ≤ r - 1`.
  suffices hmono : ∀ T : Finset (Fin (m * k)), T.card ≤ r - 1 →
      (∑ z : Fin (m * k) → Bool, mpPointwiseDual m a z * mlMonomial T z) = 0 by
    have hmem : walshChi S ∈ polySubmodule (m * k) (r - 1) := walshChi_mem_polySubmodule hS
    obtain ⟨c, hc⟩ := (mem_polySubmodule_iff_mlSum (walshChi S)).mp hmem
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTd : T.card ≤ r - 1 := (Finset.mem_filter.mp hT).2
    have hpull : (∑ z : Fin (m * k) → Bool, mpPointwiseDual m a z * (c T * mlMonomial T z)) =
        c T * ∑ z : Fin (m * k) → Bool, mpPointwiseDual m a z * mlMonomial T z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hpull, hmono T hTd, mul_zero]
  intro T hTd
  -- Swap sums over `z` and `u`.
  have hswap : (∑ z : Fin (m * k) → Bool, mpPointwiseDual m a z * mlMonomial T z) =
      ∑ u : Fin (r * kr) → Bool,
        mpBaseDual r u *
          ((sliceCard m (wtProfile m (mpEmbed m a u)))⁻¹ *
            ∑ z ∈ Finset.univ.filter (fun z : Fin (m * k) → Bool =>
                wtProfile m z = wtProfile m (mpEmbed m a u)),
              mlMonomial T z) := by
    have h1 : ∀ z : Fin (m * k) → Bool,
        mpPointwiseDual m a z * mlMonomial T z =
          ∑ u : Fin (r * kr) → Bool,
            if wtProfile m (mpEmbed m a u) = wtProfile m z then
              mpBaseDual r u * ((sliceCard m (wtProfile m z))⁻¹ * mlMonomial T z)
            else 0 := by
      intro z
      dsimp only [mpPointwiseDual]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h1 h2 h3
    · rw [h1]
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  rw [hswap]
  let sliceT (i : Fin m) : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k =>
      (⟨i.val * k + j.val, by
        calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩ : Fin (m * k)) ∈ T
  have hslice_sum : (∑ i : Fin m, (sliceT i).card) = T.card := by
    let eIdx : Fin m × Fin k ≃ Fin (m * k) :=
      { toFun := fun p => ⟨p.1.val * k + p.2.val, by
          calc p.1.val * k + p.2.val < p.1.val * k + k := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * k := (Nat.succ_mul _ _).symm
            _ ≤ m * k := Nat.mul_le_mul_right k p.1.isLt⟩
        invFun := fun q =>
          have hk_pos : 0 < k := by dsimp only [k]; positivity
          (⟨q.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ q.isLt)⟩,
           ⟨q.val % k, Nat.mod_lt q.val hk_pos⟩)
        left_inv := fun ⟨i, j⟩ => by
          have hk_pos : 0 < k := by dsimp only [k]; positivity
          ext
          · dsimp only
            rw [Nat.mul_comm i.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          · dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun q => Fin.ext (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod q.val k) }
    have hT_card : T.card = (Finset.univ.filter fun p : Fin m × Fin k => eIdx p ∈ T).card := by
      refine (Finset.card_bij (fun p _ => eIdx p) ?_ ?_ ?_).symm
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h; exact eIdx.injective h
      · intro q hq; exact ⟨eIdx.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [eIdx.apply_symm_apply]⟩, eIdx.apply_symm_apply q⟩
    have hfib : (∑ i : Fin m, (sliceT i).card) =
        (Finset.univ : Finset (Σ i : Fin m, {j : Fin k // eIdx (i, j) ∈ T})).card := by
      rw [Finset.card_univ, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun i _ =>
        (Fintype.card_subtype (fun j : Fin k => eIdx (i, j) ∈ T)).symm
    rw [hfib, hT_card]
    refine Finset.card_bij (fun p _ => (p.1, p.2.1)) ?_ ?_ ?_
    · rintro ⟨i, ⟨j, hj⟩⟩ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · rintro ⟨i₁, ⟨j₁, _⟩⟩ _ ⟨i₂, ⟨j₂, _⟩⟩ _ heq; cases heq; rfl
    · rintro ⟨i, j⟩ hij; exact ⟨⟨i, ⟨j, (Finset.mem_filter.mp hij).2⟩⟩, Finset.mem_univ _, rfl⟩
  let q : (Fin (r * kr) → Bool) → ℝ := fun u =>
    ∏ i : Fin m, ((descPoly (sliceT i).card).eval (wtProfile m (mpEmbed m a u) i : ℝ) /
      (Nat.descFactorial k (sliceT i).card : ℝ))
  have havg_eq : ∀ u : Fin (r * kr) → Bool,
      (sliceCard m (wtProfile m (mpEmbed m a u)))⁻¹ *
        (∑ z ∈ Finset.univ.filter (fun z : Fin (m * k) → Bool =>
            wtProfile m z = wtProfile m (mpEmbed m a u)), mlMonomial T z) = q u := by
    intro u
    have hw : ∀ i : Fin m, wtProfile m (mpEmbed m a u) i ≤ k := fun i => by
      dsimp only [wtProfile, hammingWeight]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hsc_pos : 0 < sliceCard m (wtProfile m (mpEmbed m a u)) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (hw i))
    rw [sum_mlMonomial_wtProfile T _ hw, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsc_pos), one_mul]
  simp_rw [havg_eq]
  have hq_mem : q ∈ polySubmodule (r * kr) (r - 1) := by
    refine polySubmodule_mono (hslice_sum.symm ▸ hTd) ?_
    refine prod_mem_polySubmodule Finset.univ
      (fun i u => (descPoly (sliceT i).card).eval (wtProfile m (mpEmbed m a u) i : ℝ) /
        (Nat.descFactorial k (sliceT i).card : ℝ))
      (fun i => (sliceT i).card) fun i _ => ?_
    have hcomp := poly_comp_mem_polySubmodule (descPoly (sliceT i).card)
      (wtProfile_mpEmbed_mem_polySubmodule_one hm ha i)
    have hdeg_le : (descPoly (sliceT i).card).natDegree * 1 ≤ (sliceT i).card := by
      rw [mul_one]; exact descPoly_natDegree_le _
    have hmem_i := polySubmodule_mono hdeg_le hcomp
    have hscale : (fun u : Fin (r * kr) → Bool =>
        (descPoly (sliceT i).card).eval (wtProfile m (mpEmbed m a u) i : ℝ) /
          (Nat.descFactorial k (sliceT i).card : ℝ)) =
        ((Nat.descFactorial k (sliceT i).card : ℝ)⁻¹) •
          (fun u => (descPoly (sliceT i).card).eval (wtProfile m (mpEmbed m a u) i : ℝ)) := by
      ext u; simp [div_eq_inv_mul]
    rw [hscale]
    exact Submodule.smul_mem _ _ hmem_i
  exact mpBaseDual_orth hr hq_mem

/-- Pointwise smoothness lower bound for `mpPointwiseDual m a` on its target slice `wtProfile m z = a`. -/
theorem mpPointwiseDual_on_target_slice {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ}
    (ha : a ∈ mpGoodProfile m) {z : Fin (m * (4 * m ^ 2)) → Bool} (hz : wtProfile m z = a) :
    (sliceCard m a)⁻¹ * (1 / 144 : ℝ) ^ (m / 2) ≤ |mpPointwiseDual m a z| := by
  have hr : 1 ≤ m / 2 := by omega
  have hkr : 0 < 4 * (m / 2) ^ 2 := by positivity
  rw [(mpPointwiseDual_sign_and_abs hm ha z).2, hz]
  have hsc_pos : 0 < sliceCard m a :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (by
      have hai := (mem_mpGoodProfile_iff m a).mp ha i
      nlinarith))
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hsc_pos))
  have hsub : (Finset.univ.filter fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
      wtProfile (m / 2) u = mpTargetWt (m / 2) 0 ∧
        ∀ i' : Fin (m / 2), blockUnflatten u i' ⟨0, hkr⟩ = true) ⊆
      Finset.univ.filter fun u : Fin ((m / 2) * (4 * (m / 2) ^ 2)) → Bool =>
        wtProfile m (mpEmbed m a u) = a := by
    intro u hu
    have ⟨hwt, hbit⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, wtProfile_mpEmbed_t0 hm ha hwt hbit⟩
  exact (mpBaseDual_t0_firstBit_mass hr).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)

/-- **Razborov–Sherstov Smooth Threshold Dual Polynomial (`rs10SmoothDual m`):**
Cardinality-weighted average of `mpPointwiseDual m a` over `a ∈ mpGoodProfile m`, normalized by
`mpGoodFrac m`. -/
noncomputable def rs10SmoothDual (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) : ℝ :=
  (mpGoodFrac m)⁻¹ *
    ∑ a ∈ mpGoodProfile m,
      (sliceCard m a / ((2 ^ (m * (4 * m ^ 2)) : ℕ) : ℝ)) * mpPointwiseDual m a z

/-- **Main Smooth Threshold Dual Theorem (`rs10SmoothDual_spec`):**
For every `m ≥ 2`, `rs10SmoothDual m` is an exact threshold-degree dual witness
(`IsThresholdDual (sgnFn (mpBool m)) (m / 2 - 1)`) that simultaneously satisfies the uniform
pointwise smoothness lower bound
`(1 / 144 : ℝ) ^ (m / 2) / (2 ^ (m * (4 * m ^ 2)) : ℝ) ≤ |rs10SmoothDual m z|`
at every good input `z ∈ mpGoodInputs m`. -/
theorem rs10SmoothDual_spec {m : ℕ} (hm : 2 ≤ m) :
    IsThresholdDual (sgnFn (mpBool m)) (m / 2 - 1) (rs10SmoothDual m) ∧
    ∀ z ∈ mpGoodInputs m,
      (1 / 144 : ℝ) ^ (m / 2) / ((2 ^ (m * (4 * m ^ 2)) : ℕ) : ℝ) ≤ |rs10SmoothDual m z| := by
  let N2 : ℝ := ((2 ^ (m * (4 * m ^ 2)) : ℕ) : ℝ)
  have hN2_pos : 0 < N2 := by positivity
  obtain ⟨hZ_gt, hZ_le⟩ := mpGoodFrac_bounds hm
  have hZ_pos : 0 < mpGoodFrac m := by linarith
  have hsc_nn : ∀ a ∈ mpGoodProfile m, 0 ≤ sliceCard m a / N2 := fun a _ =>
    div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hN2_pos)
  have hsign_abs : ∀ z : Fin (m * (4 * m ^ 2)) → Bool,
      0 ≤ rs10SmoothDual m z * sgnFn (mpBool m) z ∧
      |rs10SmoothDual m z| =
        (mpGoodFrac m)⁻¹ *
          ∑ a ∈ mpGoodProfile m, (sliceCard m a / N2) * |mpPointwiseDual m a z| := by
    intro z
    have hprod : rs10SmoothDual m z * sgnFn (mpBool m) z =
        (mpGoodFrac m)⁻¹ *
          ∑ a ∈ mpGoodProfile m, (sliceCard m a / N2) * |mpPointwiseDual m a z| := by
      dsimp only [rs10SmoothDual]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [mul_assoc]
      congr 1
      have hnn := (mpPointwiseDual_sign_and_abs hm ha z).1
      have habs : |mpPointwiseDual m a z| = |mpPointwiseDual m a z * sgnFn (mpBool m) z| := by
        rw [abs_mul, abs_sgnFn, mul_one]
      rw [habs, abs_of_nonneg hnn]
    have hnn : 0 ≤ (mpGoodFrac m)⁻¹ *
        ∑ a ∈ mpGoodProfile m, (sliceCard m a / N2) * |mpPointwiseDual m a z| :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt hZ_pos))
        (Finset.sum_nonneg fun a ha => mul_nonneg (hsc_nn a ha) (abs_nonneg _))
    refine ⟨hprod ▸ hnn, ?_⟩
    have habs : |rs10SmoothDual m z| = |rs10SmoothDual m z * sgnFn (mpBool m) z| := by
      rw [abs_mul, abs_sgnFn, mul_one]
    rw [habs, hprod, abs_of_nonneg hnn]
  refine ⟨⟨?_, ?_, fun z => (hsign_abs z).1⟩, ?_⟩
  · -- `ℓ₁`-norm equals `1`.
    simp_rw [(hsign_abs _).2, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ mpGoodProfile m,
        (∑ z : Fin (m * (4 * m ^ 2)) → Bool, (sliceCard m a / N2) * |mpPointwiseDual m a z|) =
          sliceCard m a / N2 := by
      intro a ha
      rw [← Finset.mul_sum, mpPointwiseDual_l1 hm ha, mul_one]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, sum_sliceCard_good m]
    exact inv_mul_cancel₀ (ne_of_gt hZ_pos)
  · -- Exact orthogonality to all `S.card ≤ m / 2 - 1`.
    intro S hS
    dsimp only [rs10SmoothDual]
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hzero : (∑ a ∈ mpGoodProfile m, ∑ z : Fin (m * (4 * m ^ 2)) → Bool,
        (sliceCard m a / N2) * mpPointwiseDual m a z * walshChi S z) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hpull : (∑ z : Fin (m * (4 * m ^ 2)) → Bool,
          (sliceCard m a / N2) * mpPointwiseDual m a z * walshChi S z) =
          (sliceCard m a / N2) *
            ∑ z : Fin (m * (4 * m ^ 2)) → Bool, mpPointwiseDual m a z * walshChi S z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, mpPointwiseDual_orth hm ha hS, mul_zero]
    rw [hzero, mul_zero]
  · -- Smoothness on `mpGoodInputs m`.
    intro z hz
    have hprof : wtProfile m z ∈ mpGoodProfile m := (Finset.mem_filter.mp hz).2
    rw [(hsign_abs z).2]
    have hsingle := Finset.single_le_sum
      (f := fun a => (sliceCard m a / N2) * |mpPointwiseDual m a z|)
      (fun a ha => mul_nonneg (hsc_nn a ha) (abs_nonneg _)) hprof
    have hslice := mpPointwiseDual_on_target_slice hm hprof (z := z) rfl
    have hsc_pos : 0 < sliceCard m (wtProfile m z) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (by
        have hai := (mem_mpGoodProfile_iff m (wtProfile m z)).mp hprof i
        nlinarith))
    have hterm_ge : (1 / 144 : ℝ) ^ (m / 2) / N2 ≤
        (sliceCard m (wtProfile m z) / N2) * |mpPointwiseDual m (wtProfile m z) z| := by
      calc (1 / 144 : ℝ) ^ (m / 2) / N2
          = (sliceCard m (wtProfile m z) / N2) *
              ((sliceCard m (wtProfile m z))⁻¹ * (1 / 144 : ℝ) ^ (m / 2)) := by
              field_simp [ne_of_gt hsc_pos, ne_of_gt hN2_pos]
        _ ≤ (sliceCard m (wtProfile m z) / N2) * |mpPointwiseDual m (wtProfile m z) z| :=
              mul_le_mul_of_nonneg_left hslice (hsc_nn _ hprof)
    have hinv_ge : (1 : ℝ) ≤ (mpGoodFrac m)⁻¹ := (one_le_inv₀ hZ_pos).mpr hZ_le
    calc (1 / 144 : ℝ) ^ (m / 2) / N2
        = 1 * ((1 / 144 : ℝ) ^ (m / 2) / N2) := (one_mul _).symm
      _ ≤ (mpGoodFrac m)⁻¹ * ((1 / 144 : ℝ) ^ (m / 2) / N2) :=
            mul_le_mul_of_nonneg_right hinv_ge (by positivity)
      _ ≤ (mpGoodFrac m)⁻¹ *
            ((sliceCard m (wtProfile m z) / N2) * |mpPointwiseDual m (wtProfile m z) z|) :=
            mul_le_mul_of_nonneg_left hterm_ge (by positivity)
      _ ≤ (mpGoodFrac m)⁻¹ *
            ∑ a ∈ mpGoodProfile m, (sliceCard m a / N2) * |mpPointwiseDual m a z| :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)

/-- Lifted exceptional entry set for the pattern matrix `PM(4 m³ t, 4 m³, mpBool m)`:
pairs `(x, vw)` whose extracted input `pmExtract x vw` lies in `mpBadInputs m`. -/
def rs10LiftedBadEntries (m t : ℕ) :
    Finset (PMRow (m * (4 * m ^ 2)) t × PMCol (m * (4 * m ^ 2)) t) :=
  Finset.univ.filter fun p => pmExtract p.1 p.2 ∈ mpBadInputs m

/-- Exact cardinality of `rs10LiftedBadEntries m t`:
`|(rs10LiftedBadEntries m t)| / (|PMRow| * |PMCol|) = |mpBadInputs m| / 2^(4 m³)`. -/
theorem card_rs10LiftedBadEntries (m : ℕ) {t : ℕ} (ht : 0 < t) :
    ((rs10LiftedBadEntries m t).card : ℝ) =
      (Fintype.card (PMRow (m * (4 * m ^ 2)) t) : ℝ) * (t ^ (m * (4 * m ^ 2)) : ℝ) *
        ((mpBadInputs m).card : ℝ) := by
  let n := m * (4 * m ^ 2)
  have hsum : ((rs10LiftedBadEntries m t).card : ℝ) =
      ∑ x : PMRow n t, ∑ V : PMChoice n t, ∑ w : Fin n → Bool,
        if pmExtract x (V, w) ∈ mpBadInputs m then (1 : ℝ) else 0 := by
    have h1 : ((rs10LiftedBadEntries m t).card : ℝ) =
        ∑ p : PMRow n t × PMCol n t, if pmExtract p.1 p.2 ∈ mpBadInputs m then (1 : ℝ) else 0 := by
      dsimp only [rs10LiftedBadEntries]
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rfl
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
  have hinner : ∀ (x : PMRow n t) (V : PMChoice n t),
      (∑ w : Fin n → Bool, if pmExtract x (V, w) ∈ mpBadInputs m then (1 : ℝ) else 0) =
        ((mpBadInputs m).card : ℝ) := by
    intro x V
    let eW : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun w i => xor (x i (V i)) (w i)
        invFun := fun z i => xor (x i (V i)) (z i)
        left_inv := fun w => funext fun i => by dsimp only; cases x i (V i) <;> cases w i <;> rfl
        right_inv := fun z => funext fun i => by dsimp only; cases x i (V i) <;> cases z i <;> rfl }
    exact (Fintype.sum_equiv eW
      (fun w => if pmExtract x (V, w) ∈ mpBadInputs m then (1 : ℝ) else 0)
      (fun z => if z ∈ mpBadInputs m then (1 : ℝ) else 0) (fun _ => rfl)).trans (by simp)
  rw [hsum]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_pmChoice, nsmul_eq_mul]
  have _ := ht
  push_cast; ring

/-- **Complete Lifted Pattern-Matrix Smooth Dual Package (`rs10_lifted_smooth_dual_package`):**
For every `m ≥ 2` and `t ≥ 1`, letting `n := m * (4 * m ^ 2)` and
`Q := pmDualMatrix n t (rs10SmoothDual m)`, the matrix `Q` satisfies all four hypotheses of
`RS10ForsterSignRankCore.rs10_theorem_2_1_signRank_lb`:
1. `HasOpNormLe Q (Real.sqrt ((1 / (t : ℝ)) ^ (m / 2)) / Real.sqrt (|PMRow n t| * |PMCol n t|))`,
2. Exact everywhere sign agreement `0 ≤ sgn (mpBool m (pmExtract x vw)) * Q x vw`,
3. Uniform entry lower bound `(1 / 144 : ℝ) ^ (m / 2) / (|PMRow n t| * |PMCol n t|) ≤ |Q x vw|`
   outside `rs10LiftedBadEntries m t`,
4. Exceptional-set density bound
   `|(rs10LiftedBadEntries m t)| ≤ 2 m (16 / 27)^(m²) * (|PMRow n t| * |PMCol n t|)`. -/
theorem rs10_lifted_smooth_dual_package {m t : ℕ} (hm : 2 ≤ m) (ht : 0 < t) :
    let n := m * (4 * m ^ 2)
    let Q := pmDualMatrix n t (rs10SmoothDual m)
    let dims : ℝ := (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)
    HasOpNormLe Q (Real.sqrt ((1 / (t : ℝ)) ^ (m / 2)) / Real.sqrt dims) ∧
    (∀ x vw, 0 ≤ sgn (mpBool m (pmExtract x vw)) * Q x vw) ∧
    (∀ x vw, (x, vw) ∉ rs10LiftedBadEntries m t →
      (1 / 144 : ℝ) ^ (m / 2) / dims ≤ |Q x vw|) ∧
    ((rs10LiftedBadEntries m t).card : ℝ) ≤
      2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * dims := by
  intro n Q dims
  obtain ⟨⟨hl1, horth, hsign⟩, hsmooth⟩ := rs10SmoothDual_spec hm
  have hd_succ : m / 2 - 1 + 1 = m / 2 := by omega
  have ⟨_, _, hspec⟩ := patternMatrix_dual_spectral_bound n ht hl1 horth
  rw [hd_succ] at hspec
  have hdims_pos : 0 < dims := by
    dsimp only [dims]
    rw [card_pmRow, card_pmCol]
    positivity
  have hsqrt_pos : 0 < Real.sqrt dims := Real.sqrt_pos.mpr hdims_pos
  have hdenom_pos : (0 : ℝ) < ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ) := by
    rw [card_pmRow]; positivity
  have hdims_eq : dims = ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) := by
    dsimp only [dims]
    rw [card_pmRow, card_pmCol]
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Operator norm bound `HasOpNormLe`.
    intro u v
    have hsp := hspec u v
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hsqrt_pos]
    exact hsp
  · -- Everywhere sign agreement.
    intro x vw
    dsimp only [Q, pmDualMatrix, Matrix.smul_apply, smul_eq_mul, patternMatrix]
    have hs := hsign (pmExtract x vw)
    dsimp only [sgnFn] at hs
    have heq : sgn (mpBool m (pmExtract x vw)) *
        (((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)⁻¹ * rs10SmoothDual m (pmExtract x vw)) =
        ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)⁻¹ *
          (rs10SmoothDual m (pmExtract x vw) * sgn (mpBool m (pmExtract x vw))) := by ring
    rw [heq]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hdenom_pos)) hs
  · -- Uniform entry lower bound outside `rs10LiftedBadEntries m t`.
    intro x vw hnotbad
    have hgood : pmExtract x vw ∈ mpGoodInputs m := by
      by_contra hng
      apply hnotbad
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hng⟩⟩
    have hsm := hsmooth (pmExtract x vw) hgood
    dsimp only [Q, pmDualMatrix, Matrix.smul_apply, smul_eq_mul, patternMatrix]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos)]
    calc (1 / 144 : ℝ) ^ (m / 2) / dims
        = ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)⁻¹ *
            ((1 / 144 : ℝ) ^ (m / 2) / ((2 ^ n : ℕ) : ℝ)) := by
            rw [hdims_eq]; field_simp [ne_of_gt hdenom_pos]
      _ ≤ ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)⁻¹ * |rs10SmoothDual m (pmExtract x vw)| :=
            mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr (le_of_lt hdenom_pos))
  · -- Exceptional-set cardinality bound.
    rw [card_rs10LiftedBadEntries m ht]
    have hbad := mpBadInputs_card_le m
    have hfac : 0 ≤ (Fintype.card (PMRow n t) : ℝ) * (t ^ n : ℝ) := by positivity
    calc (Fintype.card (PMRow n t) : ℝ) * (t ^ n : ℝ) * ((mpBadInputs m).card : ℝ)
        ≤ (Fintype.card (PMRow n t) : ℝ) * (t ^ n : ℝ) *
            (2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * ((2 ^ n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbad hfac
      _ = 2 * (m : ℝ) * (16 / 27 : ℝ) ^ (m ^ 2) * dims := by
          rw [hdims_eq]; push_cast; ring

end PNP.RS10SmoothDualMPPolyCore
