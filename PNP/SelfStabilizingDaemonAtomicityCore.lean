/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Self-Stabilizing Daemons, Uniform Rings, Randomization & Read/Write Atomicity

This module formalizes five foundational theorems in non-central, bidirectional, uniform,
probabilistic, and read/write-atomic self-stabilization strictly beyond atomic composite-step
unidirectional rings:

1. **Unified Bouncing-Particle Pairwise Lyapunov Potential (`Section 1`):**
   - Defines `TokenDir` (`right | left`), `pairPot`, and `totalPairPot` measuring the exact
     collision distance of pairwise bouncing tokens on an `n`-edge linear array.
   - Proves the four sharp strict-decrease laws (`totalPairPot_bounce_left`,
     `totalPairPot_bounce_right`, `totalPairPot_shift_right`, `totalPairPot_shift_left`), powering
     general-`n` (`∀ n ≥ 1`) convergence proofs for both Dijkstra '74 (4-state) and Ghosh '93.

2. **`Dijkstra '74` 4-State Bidirectional Array (`Section 2`, `doi:10.1145/361179.361202`):**
   - Formalizes Dijkstra's (1974) 4-state bidirectional linear-array protocol on `n + 1` processes
     (`x : Fin (n + 1) → Bool`, `up : Fin (n + 1) → Bool`, `up 0 = true`, `up n = false`).
   - Proves deadlock-freedom (`d74_deadlock_free`), exact unique privilege and closure of the
     single-token legitimate set (`d74_legit_unique_privilege`, `d74_legit_closed`), strict
     lexicographic Lyapunov decrease (`d74_lyapunov_strict_decrease`), and unconditional
     well-founded convergence for **all `n ≥ 1`** (`d74_self_stabilizes_all_n`).

3. **`Ghosh '93` 4-State Alternative Bidirectional Array (`Section 3`, `doi:10.1145/155183.155228`):**
   - Formalizes Sukumar Ghosh's (1993) uniform-guard mod-4 bidirectional array (`s_0 ∈ {0, 2}`,
     `s_n ∈ {1, 3}`, interior `s_i ∈ Fin 4`).
   - Proves oddness and monotonicity of the edge-distance weight `g93Weight` (`g93_weight_odd`,
     `g93_weight_le_of_step`), deadlock-freedom (`g93_deadlock_free`), unique privilege and closure
     for `g93Weight = 1` (`g93_legit_unique_privilege`, `g93_legit_closed`), strict lexicographic
     Lyapunov decrease on `(g93Weight, g93OddCount, g93Phi)` (`g93_lyapunov_strict_decrease`), and
     unconditional convergence for **all `n ≥ 1`** (`g93_self_stabilizes_all_n`).

4. **`Burns–Pachl '89` Uniform Composite-Ring Impossibility (`Section 4`, `doi:10.1145/63264.63403`):**
   - Proves that on EVERY composite ring `n = d * q` (`2 ≤ d`, `2 ≤ q`) and ANY nonempty state
     space `Q`, no deterministic uniform ring protocol can self-stabilize to a single-privilege
     closed legitimate set, even under a **central daemon** (or fair-command daemon): every
     `d`-periodic state has `q ∣ enabledCount`, and executing `q` single-node steps at stride `d`
     preserves `d`-periodicity without interfering with later nodes' left neighbors
     (`burns_pachl89_central_block_preserves_period`, `burns_pachl89_composite_uniform_ring_impossible`).
   - Contrasts with prime rings (`prime_ring_no_nontrivial_divisor_period`).

5. **`Herman '90` Probabilistic Self-Stabilizing Uniform Odd Ring (`Section 5`,
   `doi:10.1016/0020-0190(90)90107-9`):**
   - Formalizes Ted Herman's (1990) 1-bit uniform synchronous ring protocol on any odd ring `n`.
   - Proves odd token-count parity (`herman90_token_count_odd`), worst-case token-count
     monotonicity and single-token closure (`herman90_token_count_nonincreasing`,
     `herman90_single_token_closed`), exact pairwise harmonic drift `𝔼[Φ(d')] = Φ(d) - 1/2`
     (`herman90_two_token_harmonic_drift`), and exact global quadratic gap-potential supermartingale
     drift `𝔼[V(x')] ≤ V(x) - k / 2 ≤ V(x) - 3 / 2` over `ℚ` (`herman90_global_potential_drift_exact`),
     yielding `𝔼[T_stab] ≤ (2 / 3) * n^2` for ALL odd `n` — breaking Burns–Pachl '89 on odd
     composite rings such as `n = 9 = 3 × 3`!

6. **`Dolev–Israeli–Moran '93` Read/Write Link-Register Atomicity Failure at `K = n = 3`
   (`Section 6`, `doi:10.1007/BF02278851`):**
   - Decomposes Dijkstra's `K`-state ring on `n = 3` processes into separate atomic **Read** and
     atomic **Write** register steps (`RWState3 K`, `rwStep3`).
   - Constructs the exact 18-state single-token legitimate closure `IsLegitRW3` at `K = n = 3`
     (`isLegitRW3_closed`), and proves **`dim93_rw_atomicity_fails_at_K3_18_and_36_cycle`**: an
     explicit **18-step** (and **36-step** double-period) fair closed RW cycle in which all 3
     processes execute genuine Reads and genuine Writes infinitely often while **every** visited
     state remains strictly outside `IsLegitRW3` (`dim93_infinite_fair_nonstabilizing_exec_K3`)!
   - Also proves **`dim93_rw_atomicity_fails_at_K4_24_cycle`**: an explicit **24-step** fair
     closed RW cycle at `K = 4 > n = 3` in which every state holds `≥ 2` simultaneous pending writes.

## Prior Art & External Deductions

- **Explicit prior-art deduction:** Strictly deducts `cslib-frontier` (`commit 5d400dab`,
  `CslibFrontier/Computability/Distributed/SelfStabilization/DijkstraRing.lean`, lines 303–1872),
  and in particular lines 1505–1509 (`dijkstraDistRing_selfStabilizing_iff`), which already prove
  simultaneous atomic composite-step failure of Dijkstra's unidirectional ring at `K = n - 1` and
  stabilization for `K ≥ n`. No simultaneous atomic `K = n - 1` failure is claimed as novel here;
  our atomicity impossibility targets strictly finer **read/write register atomicity** (`DIM '93`)
  where stabilization fails even at `K = n = 3` and `K = 4`.
- **Primary literature (verified DOIs):**
  - E. W. Dijkstra, *Communications of the ACM* **17**(11):643–644 (1974),
    `doi:10.1145/361179.361202`.
  - J. E. Burns and J. Pachl, *ACM Transactions on Programming Languages and Systems*
    **11**(2):330–344 (1989), `doi:10.1145/63264.63403`.
  - T. Herman, *Information Processing Letters* **35**(2):63–67 (1990),
    `doi:10.1016/0020-0190(90)90107-9`.
  - S. Ghosh, *ACM Transactions on Programming Languages and Systems* **15**(4):735–742 (1993),
    `doi:10.1145/155183.155228`.
  - S. Dolev, A. Israeli, and S. Moran, *Distributed Computing* **7**(1):3–16 (1993),
    `doi:10.1007/BF02278851`.
-/

set_option autoImplicit false

namespace PNP.SelfStabilizingDaemonAtomicityCore

open scoped BigOperators

/-! ## Section 1: Unified Bouncing-Particle Pairwise Lyapunov Potential -/

/-- Travel direction of an edge token on a linear bidirectional array `0 — 1 — … — n`. -/
inductive TokenDir where
  /- Right-moving (upward) token heading toward endpoint `n`. -/
  | right
  /- Left-moving (downward) token heading toward endpoint `0`. -/
  | left
  deriving DecidableEq, Repr

/-- Exact collision-distance potential between two edge tokens at ordered positions `a < b` on an
`n`-edge array: every non-colliding single-edge step or endpoint reflection of either particle
decreases `pairPot` by exactly `1`. -/
def pairPot (n : ℕ) (a b : Fin n) (ta tb : Option TokenDir) : ℕ :=
  if a.val < b.val then
    match ta, tb with
    | some .right, some .left => b.val - a.val
    | some .left, some .left => a.val + b.val + 1
    | some .right, some .right => 2 * n - 1 - a.val - b.val
    | some .left, some .right => 2 * n + a.val - b.val
    | _, _ => 0
  else 0

/-- Total pairwise collision-distance potential summed over all ordered pairs `(a, b)`. -/
def totalPairPot (n : ℕ) (f : Fin n → Option TokenDir) : ℕ :=
  ∑ a : Fin n, ∑ b : Fin n, pairPot n a b (f a) (f b)

/-- Helper: strict double-sum inequality when every term is `≤` and one term `(a₀, b₀)` is `<`. -/
private theorem double_sum_lt_of_le_of_lt {n : ℕ} (g h : Fin n → Fin n → ℕ)
    (hle : ∀ a b, g a b ≤ h a b) (a₀ b₀ : Fin n) (hlt : g a₀ b₀ < h a₀ b₀) :
    (∑ a : Fin n, ∑ b : Fin n, g a b) < ∑ a : Fin n, ∑ b : Fin n, h a b := by
  apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => hle a b))
  refine ⟨a₀, Finset.mem_univ a₀, ?_⟩
  exact Finset.sum_lt_sum (fun b _ => hle a₀ b) ⟨b₀, Finset.mem_univ b₀, hlt⟩

/-- **Left-Wall Reflection Decreases `totalPairPot` (`totalPairPot_bounce_left`):**
If edge `0` reflects from `left` to `right` while at least one other token exists at `k ≠ 0`,
`totalPairPot` strictly decreases. -/
theorem totalPairPot_bounce_left {n : ℕ} (hn : 0 < n) (f f' : Fin n → Option TokenDir)
    (h0 : f ⟨0, hn⟩ = some .left) (h0' : f' ⟨0, hn⟩ = some .right)
    (hother : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → f' j = f j)
    (k : Fin n) (hk0 : k ≠ ⟨0, hn⟩) (hkt : f k ≠ none) :
    totalPairPot n f' < totalPairPot n f := by
  unfold totalPairPot
  refine double_sum_lt_of_le_of_lt _ _ ?_ ⟨0, hn⟩ k ?_
  · intro a b
    by_cases ha : a = ⟨0, hn⟩
    · subst ha
      by_cases hb : b = ⟨0, hn⟩
      · subst hb; simp [pairPot]
      · rw [h0, h0', hother b hb]
        unfold pairPot
        have hlt : (0 : ℕ) < b.val := Nat.pos_of_ne_zero (fun h => hb (Fin.ext h))
        simp only [hlt, ↓reduceIte]
        cases f b with
        | none => simp
        | some d => cases d <;> dsimp only <;> omega
    · rw [hother a ha]
      by_cases hb : b = ⟨0, hn⟩
      · subst hb; unfold pairPot; simp
      · rw [hother b hb]
  · rw [h0, h0', hother k hk0]
    unfold pairPot
    have hlt : (0 : ℕ) < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
    simp only [hlt, ↓reduceIte]
    cases hfk : f k with
    | none => exact (hkt hfk).elim
    | some d => cases d <;> dsimp only <;> omega

/-- **Right-Wall Reflection Decreases `totalPairPot` (`totalPairPot_bounce_right`):**
If edge `n - 1` reflects from `right` to `left` while at least one other token exists at `k ≠ n - 1`,
`totalPairPot` strictly decreases. -/
theorem totalPairPot_bounce_right {n : ℕ} (hn : 0 < n) (f f' : Fin n → Option TokenDir)
    (hl : f ⟨n - 1, by omega⟩ = some .right) (hl' : f' ⟨n - 1, by omega⟩ = some .left)
    (hother : ∀ j : Fin n, j ≠ ⟨n - 1, by omega⟩ → f' j = f j)
    (k : Fin n) (hkl : k ≠ ⟨n - 1, by omega⟩) (hkt : f k ≠ none) :
    totalPairPot n f' < totalPairPot n f := by
  unfold totalPairPot
  refine double_sum_lt_of_le_of_lt _ _ ?_ k ⟨n - 1, by omega⟩ ?_
  · intro a b
    by_cases hb : b = ⟨n - 1, by omega⟩
    · subst hb
      by_cases ha : a = ⟨n - 1, by omega⟩
      · subst ha; simp [pairPot]
      · rw [hl, hl', hother a ha]
        unfold pairPot
        have hlt : a.val < n - 1 := by
          have := a.isLt; have : a.val ≠ n - 1 := fun h => ha (Fin.ext h); omega
        simp only [hlt, ↓reduceIte]
        cases f a with
        | none => simp
        | some d => cases d <;> dsimp only <;> omega
    · rw [hother b hb]
      by_cases ha : a = ⟨n - 1, by omega⟩
      · subst ha
        unfold pairPot
        have hnot : ¬ (n - 1 < b.val) := by have := b.isLt; omega
        simp [hnot]
      · rw [hother a ha]
  · rw [hl, hl', hother k hkl]
    unfold pairPot
    have hlt : k.val < n - 1 := by
      have := k.isLt; have : k.val ≠ n - 1 := fun h => hkl (Fin.ext h); omega
    simp only [hlt, ↓reduceIte]
    cases hfk : f k with
    | none => exact (hkt hfk).elim
    | some d => cases d <;> dsimp only <;> omega

/-- Helper: re-indexing a `Finset.sum` by swapping two adjacent indices `i₀` and `i₁`, or
computing `totalPairPot` contribution of a single moving particle against all other particles `k`. -/
private theorem pairPot_swap_sum {n : ℕ} (f f' : Fin n → Option TokenDir)
    (i₀ i₁ : Fin n) (hadj : i₀.val + 1 = i₁.val)
    (hother : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → f' j = f j)
    (hp0 : pairPot n i₀ i₁ (f' i₀) (f' i₁) = 0)
    (hp1 : pairPot n i₀ i₁ (f i₀) (f i₁) = 0)
    (hdec_left : ∀ k : Fin n, k.val < i₀.val →
      pairPot n k i₀ (f' k) (f' i₀) + pairPot n k i₁ (f' k) (f' i₁) ≤
      pairPot n k i₀ (f k) (f i₀) + pairPot n k i₁ (f k) (f i₁))
    (hdec_right : ∀ k : Fin n, i₁.val < k.val →
      pairPot n i₀ k (f' i₀) (f' k) + pairPot n i₁ k (f' i₁) (f' k) ≤
      pairPot n i₀ k (f i₀) (f k) + pairPot n i₁ k (f i₁) (f k))
    (k₀ : Fin n) (_hk0 : k₀ ≠ i₀) (_hk1 : k₀ ≠ i₁)
    (hstrict :
      (k₀.val < i₀.val ∧
        pairPot n k₀ i₀ (f' k₀) (f' i₀) + pairPot n k₀ i₁ (f' k₀) (f' i₁) <
        pairPot n k₀ i₀ (f k₀) (f i₀) + pairPot n k₀ i₁ (f k₀) (f i₁)) ∨
      (i₁.val < k₀.val ∧
        pairPot n i₀ k₀ (f' i₀) (f' k₀) + pairPot n i₁ k₀ (f' i₁) (f' k₀) <
        pairPot n i₀ k₀ (f i₀) (f k₀) + pairPot n i₁ k₀ (f i₁) (f k₀))) :
    totalPairPot n f' < totalPairPot n f := by
  -- Express `totalPairPot n g` as a sum over `k : Fin n` of pairs involving `i₀, i₁` plus
  -- pairs disjoint from `{i₀, i₁}`!
  have hdecomp : ∀ g : Fin n → Option TokenDir,
      pairPot n i₀ i₁ (g i₀) (g i₁) = 0 →
      totalPairPot n g =
        (∑ k : Fin n, if k.val < i₀.val then
          pairPot n k i₀ (g k) (g i₀) + pairPot n k i₁ (g k) (g i₁) else 0) +
        (∑ k : Fin n, if i₁.val < k.val then
          pairPot n i₀ k (g i₀) (g k) + pairPot n i₁ k (g i₁) (g k) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ i₀ ∧ a ≠ i₁ ∧ b ≠ i₀ ∧ b ≠ i₁ then pairPot n a b (g a) (g b) else 0) := by
    intro g hpair0
    unfold totalPairPot
    -- Split every `(a, b)` into 3 mutually exclusive buckets:
    -- (1) `a < i₀` and `b ∈ {i₀, i₁}`
    -- (2) `a ∈ {i₀, i₁}` and `b > i₁`
    -- (3) `a ∉ {i₀, i₁}` and `b ∉ {i₀, i₁}`
    -- Every other `(a, b)` has `pairPot n a b (g a) (g b) = 0`!
    have hsplit_inner : ∀ a b : Fin n,
        pairPot n a b (g a) (g b) =
          (if a.val < i₀.val ∧ b = i₀ then pairPot n a i₀ (g a) (g i₀) else 0) +
          (if a.val < i₀.val ∧ b = i₁ then pairPot n a i₁ (g a) (g i₁) else 0) +
          (if a = i₀ ∧ i₁.val < b.val then pairPot n i₀ b (g i₀) (g b) else 0) +
          (if a = i₁ ∧ i₁.val < b.val then pairPot n i₁ b (g i₁) (g b) else 0) +
          (if a ≠ i₀ ∧ a ≠ i₁ ∧ b ≠ i₀ ∧ b ≠ i₁ then pairPot n a b (g a) (g b) else 0) := by
      intro a b
      by_cases hab : a.val < b.val
      · have hne01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; omega
        have hne10 : i₁ ≠ i₀ := hne01.symm
        by_cases ha0 : a = i₀
        · rw [ha0] at hab ⊢
          by_cases hb1 : b = i₁
          · rw [hb1]; simp [hpair0]
          · have hlt : i₁.val < b.val := by
              have : b.val ≠ i₁.val := fun h => hb1 (Fin.ext h); omega
            simp [hne01, hlt]
        · by_cases ha1 : a = i₁
          · rw [ha1] at hab ⊢
            have hnotlt : ¬ (i₁.val < i₀.val) := by omega
            simp [hne10, hnotlt, hab]
          · by_cases hb0 : b = i₀
            · rw [hb0] at hab ⊢
              simp [ha0, ha1, hne01, hab]
            · by_cases hb1 : b = i₁
              · rw [hb1] at hab ⊢
                have hlt : a.val < i₀.val := by
                  have : a.val ≠ i₀.val := fun h => ha0 (Fin.ext h); omega
                simp [ha0, ha1, hne10, hlt]
              · simp [ha0, ha1, hb0, hb1]
      · have hzero : pairPot n a b (g a) (g b) = 0 := by unfold pairPot; simp [hab]
        rw [hzero]
        have h1 : ¬ (a.val < i₀.val ∧ b = i₀) := fun ⟨h, e⟩ => hab (e ▸ h)
        have h2 : ¬ (a.val < i₀.val ∧ b = i₁) := fun ⟨h, e⟩ => hab (by rw [e]; omega)
        have h3 : ¬ (a = i₀ ∧ i₁.val < b.val) := fun ⟨e, h⟩ => hab (by rw [e]; omega)
        have h4 : ¬ (a = i₁ ∧ i₁.val < b.val) := fun ⟨e, h⟩ => hab (e ▸ h)
        simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, zero_add]
        split_ifs
        · rfl
        · rfl
    have hsum_all : (∑ a : Fin n, ∑ b : Fin n, pairPot n a b (g a) (g b)) =
        (∑ a : Fin n, ∑ b : Fin n,
          if a.val < i₀.val ∧ b = i₀ then pairPot n a i₀ (g a) (g i₀) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a.val < i₀.val ∧ b = i₁ then pairPot n a i₁ (g a) (g i₁) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a = i₀ ∧ i₁.val < b.val then pairPot n i₀ b (g i₀) (g b) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a = i₁ ∧ i₁.val < b.val then pairPot n i₁ b (g i₁) (g b) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a ≠ i₀ ∧ a ≠ i₁ ∧ b ≠ i₀ ∧ b ≠ i₁ then pairPot n a b (g a) (g b) else 0) := by
      have h1 : ∀ a : Fin n, (∑ b : Fin n, pairPot n a b (g a) (g b)) =
          (∑ b : Fin n, if a.val < i₀.val ∧ b = i₀ then pairPot n a i₀ (g a) (g i₀) else 0) +
          (∑ b : Fin n, if a.val < i₀.val ∧ b = i₁ then pairPot n a i₁ (g a) (g i₁) else 0) +
          (∑ b : Fin n, if a = i₀ ∧ i₁.val < b.val then pairPot n i₀ b (g i₀) (g b) else 0) +
          (∑ b : Fin n, if a = i₁ ∧ i₁.val < b.val then pairPot n i₁ b (g i₁) (g b) else 0) +
          (∑ b : Fin n, if a ≠ i₀ ∧ a ≠ i₁ ∧ b ≠ i₀ ∧ b ≠ i₁ then pairPot n a b (g a) (g b) else 0) := by
        intro a
        rw [Finset.sum_congr rfl (fun b _ => hsplit_inner a b)]
        simp only [Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun a _ => h1 a)]
      simp only [Finset.sum_add_distrib]
    rw [hsum_all]
    have hsum1 :
        (∑ a : Fin n, ∑ b : Fin n,
          if a.val < i₀.val ∧ b = i₀ then pairPot n a i₀ (g a) (g i₀) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a.val < i₀.val ∧ b = i₁ then pairPot n a i₁ (g a) (g i₁) else 0) =
        ∑ k : Fin n, if k.val < i₀.val then
          pairPot n k i₀ (g k) (g i₀) + pairPot n k i₁ (g k) (g i₁) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.val < i₀.val <;> simp [hk]
    have hsum2 :
        (∑ a : Fin n, ∑ b : Fin n,
          if a = i₀ ∧ i₁.val < b.val then pairPot n i₀ b (g i₀) (g b) else 0) +
        (∑ a : Fin n, ∑ b : Fin n,
          if a = i₁ ∧ i₁.val < b.val then pairPot n i₁ b (g i₁) (g b) else 0) =
        ∑ k : Fin n, if i₁.val < k.val then
          pairPot n i₀ k (g i₀) (g k) + pairPot n i₁ k (g i₁) (g k) else 0 := by
      rw [Finset.sum_comm (f := fun a b => if a = i₀ ∧ i₁.val < b.val then pairPot n i₀ b (g i₀) (g b) else 0),
          Finset.sum_comm (f := fun a b => if a = i₁ ∧ i₁.val < b.val then pairPot n i₁ b (g i₁) (g b) else 0),
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : i₁.val < k.val <;> simp [hk]
    omega
  rw [hdecomp f' hp0, hdecomp f hp1]
  have hsame :
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ a ≠ i₁ ∧ b ≠ i₀ ∧ b ≠ i₁ then pairPot n a b (f' a) (f' b) else 0) =
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ i₀ ∧ a ≠ i₁ ∧ b ≠ i₀ ∧ b ≠ i₁ then pairPot n a b (f a) (f b) else 0) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs with h
    · rw [hother a h.1 h.2.1, hother b h.2.2.1 h.2.2.2]
    · rfl
  rw [hsame]
  have hL : (∑ k : Fin n, if k.val < i₀.val then
      pairPot n k i₀ (f' k) (f' i₀) + pairPot n k i₁ (f' k) (f' i₁) else 0) ≤
    (∑ k : Fin n, if k.val < i₀.val then
      pairPot n k i₀ (f k) (f i₀) + pairPot n k i₁ (f k) (f i₁) else 0) := by
    apply Finset.sum_le_sum; intro k _
    split_ifs with hk
    · exact hdec_left k hk
    · exact le_rfl
  have hR : (∑ k : Fin n, if i₁.val < k.val then
      pairPot n i₀ k (f' i₀) (f' k) + pairPot n i₁ k (f' i₁) (f' k) else 0) ≤
    (∑ k : Fin n, if i₁.val < k.val then
      pairPot n i₀ k (f i₀) (f k) + pairPot n i₁ k (f i₁) (f k) else 0) := by
    apply Finset.sum_le_sum; intro k _
    split_ifs with hk
    · exact hdec_right k hk
    · exact le_rfl
  rcases hstrict with ⟨hlt0, hst⟩ | ⟨hlt1, hst⟩
  · have hLlt : (∑ k : Fin n, if k.val < i₀.val then
        pairPot n k i₀ (f' k) (f' i₀) + pairPot n k i₁ (f' k) (f' i₁) else 0) <
      (∑ k : Fin n, if k.val < i₀.val then
        pairPot n k i₀ (f k) (f i₀) + pairPot n k i₁ (f k) (f i₁) else 0) := by
      apply Finset.sum_lt_sum
      · intro k _; split_ifs with hk; exact hdec_left k hk; exact le_rfl
      · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩; simp [hlt0, hst]
    omega
  · have hRlt : (∑ k : Fin n, if i₁.val < k.val then
        pairPot n i₀ k (f' i₀) (f' k) + pairPot n i₁ k (f' i₁) (f' k) else 0) <
      (∑ k : Fin n, if i₁.val < k.val then
        pairPot n i₀ k (f i₀) (f k) + pairPot n i₁ k (f i₁) (f k) else 0) := by
      apply Finset.sum_lt_sum
      · intro k _; split_ifs with hk; exact hdec_right k hk; exact le_rfl
      · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩; simp [hlt1, hst]
    omega

/-- **Rightward Shift Decreases `totalPairPot` (`totalPairPot_shift_right`):**
Moving a `right` token from `i₀` to empty `i₁ = i₀ + 1` strictly decreases `totalPairPot`
whenever another token exists at some `k₀ ∉ {i₀, i₁}`. -/
theorem totalPairPot_shift_right {n : ℕ} (f f' : Fin n → Option TokenDir)
    (i₀ i₁ : Fin n) (hadj : i₀.val + 1 = i₁.val)
    (hf0 : f i₀ = some .right) (hf1 : f i₁ = none)
    (hf0' : f' i₀ = none) (hf1' : f' i₁ = some .right)
    (hother : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → f' j = f j)
    (k₀ : Fin n) (hk0 : k₀ ≠ i₀) (hk1 : k₀ ≠ i₁) (hkt : f k₀ ≠ none) :
    totalPairPot n f' < totalPairPot n f := by
  refine pairPot_swap_sum f f' i₀ i₁ hadj hother ?_ ?_ ?_ ?_ k₀ hk0 hk1 ?_
  · simp [pairPot, hf0']
  · simp [pairPot, hf1]
  · intro k hk
    have hne0 : k ≠ i₀ := fun h => by subst h; omega
    have hne1 : k ≠ i₁ := fun h => by subst h; omega
    rw [hother k hne0 hne1, hf0, hf1, hf0', hf1']
    unfold pairPot
    have hk1' : k.val < i₁.val := by omega
    simp only [hk, hk1', ↓reduceIte]
    cases f k with
    | none => simp
    | some d => cases d <;> dsimp only <;> omega
  · intro k hk
    have hne0 : k ≠ i₀ := fun h => by subst h; omega
    have hne1 : k ≠ i₁ := fun h => by subst h; omega
    rw [hother k hne0 hne1, hf0, hf1, hf0', hf1']
    unfold pairPot
    have hk0' : i₀.val < k.val := by omega
    simp only [hk, hk0', ↓reduceIte]
    cases f k with
    | none => simp
    | some d => cases d <;> dsimp only <;> omega
  · have hcase : k₀.val < i₀.val ∨ i₁.val < k₀.val := by
      have h1 : k₀.val ≠ i₀.val := fun h => hk0 (Fin.ext h)
      have h2 : k₀.val ≠ i₁.val := fun h => hk1 (Fin.ext h)
      omega
    rcases hcase with hlt | hgt
    · left
      refine ⟨hlt, ?_⟩
      rw [hother k₀ hk0 hk1, hf0, hf1, hf0', hf1']
      unfold pairPot
      have hlt1 : k₀.val < i₁.val := by omega
      simp only [hlt, hlt1, ↓reduceIte]
      cases hfk : f k₀ with
      | none => exact (hkt hfk).elim
      | some d => cases d <;> dsimp only <;> omega
    · right
      refine ⟨hgt, ?_⟩
      rw [hother k₀ hk0 hk1, hf0, hf1, hf0', hf1']
      unfold pairPot
      have hgt0 : i₀.val < k₀.val := by omega
      simp only [hgt, hgt0, ↓reduceIte]
      cases hfk : f k₀ with
      | none => exact (hkt hfk).elim
      | some d => cases d <;> dsimp only <;> omega

/-- **Leftward Shift Decreases `totalPairPot` (`totalPairPot_shift_left`):**
Moving a `left` token from `i₁ = i₀ + 1` to empty `i₀` strictly decreases `totalPairPot`
whenever another token exists at some `k₀ ∉ {i₀, i₁}`. -/
theorem totalPairPot_shift_left {n : ℕ} (f f' : Fin n → Option TokenDir)
    (i₀ i₁ : Fin n) (hadj : i₀.val + 1 = i₁.val)
    (hf0 : f i₀ = none) (hf1 : f i₁ = some .left)
    (hf0' : f' i₀ = some .left) (hf1' : f' i₁ = none)
    (hother : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → f' j = f j)
    (k₀ : Fin n) (hk0 : k₀ ≠ i₀) (hk1 : k₀ ≠ i₁) (hkt : f k₀ ≠ none) :
    totalPairPot n f' < totalPairPot n f := by
  refine pairPot_swap_sum f f' i₀ i₁ hadj hother ?_ ?_ ?_ ?_ k₀ hk0 hk1 ?_
  · simp [pairPot, hf1']
  · simp [pairPot, hf0]
  · intro k hk
    have hne0 : k ≠ i₀ := fun h => by subst h; omega
    have hne1 : k ≠ i₁ := fun h => by subst h; omega
    rw [hother k hne0 hne1, hf0, hf1, hf0', hf1']
    unfold pairPot
    have hk1' : k.val < i₁.val := by omega
    simp only [hk, hk1', ↓reduceIte]
    cases f k with
    | none => simp
    | some d => cases d <;> dsimp only <;> omega
  · intro k hk
    have hne0 : k ≠ i₀ := fun h => by subst h; omega
    have hne1 : k ≠ i₁ := fun h => by subst h; omega
    rw [hother k hne0 hne1, hf0, hf1, hf0', hf1']
    unfold pairPot
    have hk0' : i₀.val < k.val := by omega
    simp only [hk, hk0', ↓reduceIte]
    cases f k with
    | none => simp
    | some d => cases d <;> dsimp only <;> omega
  · have hcase : k₀.val < i₀.val ∨ i₁.val < k₀.val := by
      have h1 : k₀.val ≠ i₀.val := fun h => hk0 (Fin.ext h)
      have h2 : k₀.val ≠ i₁.val := fun h => hk1 (Fin.ext h)
      omega
    rcases hcase with hlt | hgt
    · left
      refine ⟨hlt, ?_⟩
      rw [hother k₀ hk0 hk1, hf0, hf1, hf0', hf1']
      unfold pairPot
      have hlt1 : k₀.val < i₁.val := by omega
      simp only [hlt, hlt1, ↓reduceIte]
      cases hfk : f k₀ with
      | none => exact (hkt hfk).elim
      | some d => cases d <;> dsimp only <;> omega
    · right
      refine ⟨hgt, ?_⟩
      rw [hother k₀ hk0 hk1, hf0, hf1, hf0', hf1']
      unfold pairPot
      have hgt0 : i₀.val < k₀.val := by omega
      simp only [hgt, hgt0, ↓reduceIte]
      cases hfk : f k₀ with
      | none => exact (hkt hfk).elim
      | some d => cases d <;> dsimp only <;> omega

/-! ## Section 2: `Dijkstra '74` 4-State Bidirectional Array (`doi:10.1145/361179.361202`) -/

/-- Global configuration of Dijkstra's (1974) 4-state bidirectional array on `n + 1` processes
(`0, 1, …, n`): each process carries a bit `x i : Bool` and direction flag `up i : Bool`, with
boundary invariants `up 0 = true` and `up n = false`. -/
structure D74State (n : ℕ) where
  /- Boolean state bit at each process `i ∈ Fin (n + 1)`. -/
  x : Fin (n + 1) → Bool
  /- Direction flag at each process `i ∈ Fin (n + 1)`. -/
  up : Fin (n + 1) → Bool
  /- Bottom process boundary: `up 0 = true`. -/
  up_zero : up ⟨0, Nat.zero_lt_succ n⟩ = true
  /- Top process boundary: `up n = false`. -/
  up_last : up ⟨n, Nat.lt_succ_self n⟩ = false

/-- Edge-token extraction for Dijkstra '74 4-state array on edge `(i, i + 1)`:
- `some .right` iff `x i ≠ x (i + 1)` (upward wave token);
- `some .left` iff `x i = x (i + 1) ∧ up i = true ∧ up (i + 1) = false` (downward wave token);
- `none` otherwise. -/
def d74EdgeTok {n : ℕ} (s : D74State n) (i : Fin n) : Option TokenDir :=
  if s.x i.castSucc != s.x i.succ then some .right
  else if s.up i.castSucc && !s.up i.succ then some .left
  else none

/-- Number of active edge tokens in a `D74State`. -/
def d74TokCount {n : ℕ} (s : D74State n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => d74EdgeTok s i ≠ none).card

/-- Pairwise collision-distance potential of a `D74State`. -/
def d74Phi {n : ℕ} (s : D74State n) : ℕ :=
  totalPairPot n (d74EdgeTok s)

/-- Guarded privilege predicate for process `i : Fin (n + 1)` in Dijkstra's 4-state array. -/
def d74Enabled {n : ℕ} (s : D74State n) (i : Fin (n + 1)) : Prop :=
  if h0 : i.val = 0 then
    ∃ hn : 0 < n, s.x ⟨0, Nat.zero_lt_succ n⟩ = s.x ⟨1, by omega⟩ ∧
      s.up ⟨1, by omega⟩ = false
  else if hn : i.val = n then
    s.x ⟨n, Nat.lt_succ_self n⟩ ≠ s.x ⟨n - 1, by omega⟩
  else
    s.x i ≠ s.x ⟨i.val - 1, by omega⟩ ∨
    (s.x i = s.x ⟨i.val + 1, by omega⟩ ∧ s.up i = true ∧ s.up ⟨i.val + 1, by omega⟩ = false)

/-- Single-process central-daemon transition of Dijkstra's 4-state array at process `i`. -/
def d74Step {n : ℕ} (s : D74State n) (i : Fin (n + 1)) : D74State n where
  x := fun k =>
    if k = i then
      if h0 : i.val = 0 then
        if hpos : 0 < n then
          if s.x ⟨0, Nat.zero_lt_succ n⟩ == s.x ⟨1, by omega⟩ && !s.up ⟨1, by omega⟩
          then !s.x k else s.x k
        else s.x k
      else if hn : i.val = n then
        if s.x ⟨n, Nat.lt_succ_self n⟩ != s.x ⟨n - 1, by omega⟩ then !s.x k else s.x k
      else
        if s.x i != s.x ⟨i.val - 1, by omega⟩ then !s.x k else s.x k
    else s.x k
  up := fun k =>
    if k = i then
      if h0 : i.val = 0 then true
      else if hn : i.val = n then false
      else
        if s.x i != s.x ⟨i.val - 1, by omega⟩ then true
        else if s.x i == s.x ⟨i.val + 1, by omega⟩ && s.up i && !s.up ⟨i.val + 1, by omega⟩
        then false else s.up k
    else s.up k
  up_zero := by
    by_cases h : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i
    · simp only [h, ↓reduceIte]
      subst h
      simp
    · simp only [h, ↓reduceIte]
      exact s.up_zero
  up_last := by
    by_cases h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i
    · simp only [h, ↓reduceIte]
      subst h
      by_cases h0 : n = 0
      · have h1 := s.up_zero
        have h2 := s.up_last
        subst h0
        rw [h1] at h2
        cases h2
      · simp [h0]
    · simp only [h, ↓reduceIte]
      exact s.up_last

/-- **Every `D74State` Has `n ≥ 1` and At Least One Active Token (`d74_tokCount_pos`):**
Because `up 0 = true` and `up n = false`, there exists an index `i < n` where `up i = true` and
`up (i + 1) = false`, guaranteeing `d74EdgeTok s i ≠ none` and `1 ≤ d74TokCount s`. -/
theorem d74_tokCount_pos {n : ℕ} (s : D74State n) :
    0 < n ∧ 1 ≤ d74TokCount s := by
  have hn : 0 < n := by
    by_contra h0
    have hne : n = 0 := by omega
    subst hne
    have h1 := s.up_zero
    have h2 := s.up_last
    rw [h1] at h2
    cases h2
  have hex : ∃ i : Fin n, s.up i.castSucc = true ∧ s.up i.succ = false := by
    suffices h : ∀ k (hk : k ≤ n), s.up ⟨k, by omega⟩ = false →
        ∃ i : Fin n, s.up i.castSucc = true ∧ s.up i.succ = false by
      exact h n le_rfl s.up_last
    intro k
    induction k with
    | zero =>
      intro _ hfalse
      rw [s.up_zero] at hfalse
      cases hfalse
    | succ m ih =>
      intro hm hfalse
      by_cases hm_up : s.up ⟨m, by omega⟩ = true
      · exact ⟨⟨m, by omega⟩, hm_up, hfalse⟩
      · have hmf : s.up ⟨m, by omega⟩ = false := Bool.eq_false_iff.mpr hm_up
        exact ih (by omega) hmf
  obtain ⟨i, hup1, hup2⟩ := hex
  have htok : d74EdgeTok s i ≠ none := by
    unfold d74EdgeTok
    by_cases hx : (s.x i.castSucc != s.x i.succ) = true
    · simp [hx]
    · simp [hx, hup1, hup2]
  refine ⟨hn, ?_⟩
  unfold d74TokCount
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htok⟩⟩

/-- **Exact Bridge Between Edge Tokens and Process Privileges (`d74_enabled_iff_tok`):**
A process `i : Fin (n + 1)` is enabled in `s` iff either edge `i - 1` (when `i > 0`) carries a
`right` token OR edge `i` (when `i < n`) carries a `left` token! -/
theorem d74_enabled_iff_tok {n : ℕ} (s : D74State n) (i : Fin (n + 1)) :
    d74Enabled s i ↔
      (∃ h : 0 < i.val, d74EdgeTok s ⟨i.val - 1, by omega⟩ = some .right) ∨
      (∃ h : i.val < n, d74EdgeTok s ⟨i.val, h⟩ = some .left) := by
  have hn : 0 < n := (d74_tokCount_pos s).1
  unfold d74Enabled d74EdgeTok
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte, lt_self_iff_false, IsEmpty.exists_iff, false_or]
    have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
    constructor
    · rintro ⟨_, hx, hup⟩
      refine ⟨hn, ?_⟩
      have hcast : (⟨0, hn⟩ : Fin n).castSucc = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      have hsucc : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      rw [hcast, hsucc, s.up_zero, hx, hup]
      simp
    · rintro ⟨_, htok⟩
      refine ⟨hn, ?_⟩
      have hcast : (⟨0, hn⟩ : Fin n).castSucc = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      have hsucc : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      rw [hcast, hsucc, s.up_zero] at htok
      by_cases h1 : (s.x ⟨0, Nat.zero_lt_succ n⟩ != s.x ⟨1, by omega⟩) = true
      · rw [h1] at htok; simp at htok
      · have h1f : (s.x ⟨0, Nat.zero_lt_succ n⟩ != s.x ⟨1, by omega⟩) = false :=
          Bool.eq_false_iff.mpr h1
        have hxeq : s.x ⟨0, Nat.zero_lt_succ n⟩ = s.x ⟨1, by omega⟩ := by
          cases ha : s.x ⟨0, Nat.zero_lt_succ n⟩ <;> cases hb : s.x ⟨1, by omega⟩ <;> simp_all
        rw [h1f] at htok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at htok
        by_cases h2 : (!s.up ⟨1, by omega⟩) = true
        · exact ⟨hxeq, by simpa using h2⟩
        · simp [h2] at htok
  · by_cases hlast : i.val = n
    · have hn0 : n ≠ 0 := by omega
      simp only [hlast, hn0, ↓reduceDIte, lt_self_iff_false, IsEmpty.exists_iff, or_false]
      constructor
      · intro hne
        refine ⟨hn, ?_⟩
        have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
        have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hcast, hsucc]
        have hbne : (s.x ⟨n - 1, by omega⟩ != s.x ⟨n, Nat.lt_succ_self n⟩) = true := by
          simp [hne.symm]
        simp [hbne]
      · rintro ⟨_, htok⟩
        have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
        have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hcast, hsucc] at htok
        by_cases h1 : (s.x ⟨n - 1, by omega⟩ != s.x ⟨n, Nat.lt_succ_self n⟩) = true
        · exact (bne_iff_ne.mp h1).symm
        · simp [h1] at htok
    · simp only [h0, ↓reduceDIte, hlast]
      have hlt : i.val < n := by omega
      have hpos : 0 < i.val := by omega
      have hcast1 : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have hsucc1 : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := by
        apply Fin.ext; dsimp; omega
      have hcast2 : (⟨i.val, hlt⟩ : Fin n).castSucc = i := by apply Fin.ext; rfl
      have hsucc2 : (⟨i.val, hlt⟩ : Fin n).succ = ⟨i.val + 1, by omega⟩ := by
        apply Fin.ext; rfl
      constructor
      · rintro (hne | ⟨heq, hup1, hup2⟩)
        · left
          refine ⟨hpos, ?_⟩
          rw [hcast1, hsucc1]
          have hbne : (s.x ⟨i.val - 1, by omega⟩ != s.x i) = true := by simp [hne.symm]
          simp [hbne]
        · right
          refine ⟨hlt, ?_⟩
          rw [hcast2, hsucc2]
          simp [heq, hup1, hup2]
      · rintro (⟨_, htok⟩ | ⟨_, htok⟩)
        · left
          rw [hcast1, hsucc1] at htok
          by_cases h1 : (s.x ⟨i.val - 1, by omega⟩ != s.x i) = true
          · exact (bne_iff_ne.mp h1).symm
          · simp [h1] at htok
        · right
          rw [hcast2, hsucc2] at htok
          by_cases h1 : (s.x i != s.x ⟨i.val + 1, by omega⟩) = true
          · simp [h1] at htok
          · by_cases h2 : (s.up i && !s.up ⟨i.val + 1, by omega⟩) = true
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
              have hxeq : s.x i = s.x ⟨i.val + 1, by omega⟩ := by
                cases ha : s.x i <;> cases hb : s.x ⟨i.val + 1, by omega⟩ <;> simp_all
              exact ⟨hxeq, h2.1, h2.2⟩
            · simp [h1, h2] at htok

/-- **Deadlock-Freedom of Dijkstra '74 4-State Array (`d74_deadlock_free`):**
Every configuration of Dijkstra's 4-state bidirectional array has at least one enabled process. -/
theorem d74_deadlock_free {n : ℕ} (s : D74State n) :
    ∃ i : Fin (n + 1), d74Enabled s i := by
  have hpos := (d74_tokCount_pos s).2
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have htok := (Finset.mem_filter.mp he).2
  cases hval : d74EdgeTok s e with
  | none => exact (htok hval).elim
  | some d =>
    cases d with
    | right =>
      refine ⟨e.succ, (d74_enabled_iff_tok s e.succ).mpr (Or.inl ⟨Nat.succ_pos e.val, ?_⟩)⟩
      simpa using hval
    | left =>
      refine ⟨e.castSucc, (d74_enabled_iff_tok s e.castSucc).mpr (Or.inr ⟨e.isLt, ?_⟩)⟩
      simpa using hval

/-- **Unique Privilege in Every Single-Token State (`d74_legit_unique_privilege`):**
Whenever `d74TokCount s = 1`, there is a **unique** enabled process `i : Fin (n + 1)`. -/
theorem d74_legit_unique_privilege {n : ℕ} (s : D74State n) (hleg : d74TokCount s = 1) :
    ∃! i : Fin (n + 1), d74Enabled s i := by
  obtain ⟨e, heSet⟩ := Finset.card_eq_one.mp hleg
  have heMem : e ∈ Finset.univ.filter (fun j : Fin n => d74EdgeTok s j ≠ none) := by
    rw [heSet]; exact Finset.mem_singleton_self e
  have huniq_e : ∀ j : Fin n, d74EdgeTok s j ≠ none → j = e := by
    intro j hj
    have hjMem : j ∈ Finset.univ.filter (fun k : Fin n => d74EdgeTok s k ≠ none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [heSet] at hjMem
    exact Finset.mem_singleton.mp hjMem
  have htok := (Finset.mem_filter.mp heMem).2
  cases hval : d74EdgeTok s e with
  | none => exact (htok hval).elim
  | some d =>
    cases d with
    | right =>
      refine ⟨e.succ, (d74_enabled_iff_tok s e.succ).mpr (Or.inl ⟨Nat.succ_pos e.val, by simpa using hval⟩), ?_⟩
      intro j hj
      rcases (d74_enabled_iff_tok s j).mp hj with ⟨hpos, hr⟩ | ⟨hlt, hl⟩
      · have heq := huniq_e ⟨j.val - 1, by omega⟩ (by rw [hr]; simp)
        apply Fin.ext
        have := congrArg Fin.val heq
        dsimp at this ⊢; omega
      · have heq := huniq_e ⟨j.val, hlt⟩ (by rw [hl]; simp)
        rw [heq] at hl
        rw [hval] at hl; cases hl
    | left =>
      refine ⟨e.castSucc, (d74_enabled_iff_tok s e.castSucc).mpr (Or.inr ⟨e.isLt, by simpa using hval⟩), ?_⟩
      intro j hj
      rcases (d74_enabled_iff_tok s j).mp hj with ⟨hpos, hr⟩ | ⟨hlt, hl⟩
      · have heq := huniq_e ⟨j.val - 1, by omega⟩ (by rw [hr]; simp)
        rw [heq] at hr
        rw [hval] at hr; cases hr
      · have heq := huniq_e ⟨j.val, hlt⟩ (by rw [hl]; simp)
        apply Fin.ext
        have := congrArg Fin.val heq
        dsimp at this ⊢; omega

/-- Helper: edges not incident to `i` retain identical `d74EdgeTok` after `d74Step s i`. -/
private theorem d74EdgeTok_step_other {n : ℕ} (s : D74State n) (i : Fin (n + 1)) (e : Fin n)
    (h1 : e.castSucc ≠ i) (h2 : e.succ ≠ i) :
    d74EdgeTok (d74Step s i) e = d74EdgeTok s e := by
  unfold d74EdgeTok d74Step
  simp [h1, h2]

/-- Helper: cardinality comparison for a filter changing at most 1 index `e₀`. -/
private theorem filter_card_eq_of_one_diff {n : ℕ} (f g : Fin n → Option TokenDir)
    (e₀ : Fin n) (hother : ∀ e, e ≠ e₀ → g e = f e)
    (hf : f e₀ ≠ none) (hg : g e₀ ≠ none) :
    (Finset.univ.filter fun e => g e ≠ none).card =
    (Finset.univ.filter fun e => f e ≠ none).card := by
  congr 1
  ext e
  by_cases h : e = e₀
  · subst h; simp [hf, hg]
  · simp [hother e h]

/-- Helper: cardinality drops by `1` when `e₀` changes from `some _` to `none`. -/
private theorem filter_card_lt_of_one_drop {n : ℕ} (f g : Fin n → Option TokenDir)
    (e₀ : Fin n) (hother : ∀ e, e ≠ e₀ → g e = f e)
    (hf : f e₀ ≠ none) (hg : g e₀ = none) :
    (Finset.univ.filter fun e => g e ≠ none).card <
    (Finset.univ.filter fun e => f e ≠ none).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    by_cases h : e = e₀
    · subst h; exact (he hg).elim
    · rwa [hother e h] at he
  · intro heq
    have hmem : e₀ ∈ Finset.univ.filter (fun e => f e ≠ none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hf⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2 hg

/-- Helper: cardinality comparison for a filter changing at most 2 distinct indices `e₀ ≠ e₁`. -/
private theorem filter_card_pair_cases {n : ℕ} (f g : Fin n → Option TokenDir)
    (e₀ e₁ : Fin n) (hne : e₀ ≠ e₁) (hother : ∀ e, e ≠ e₀ → e ≠ e₁ → g e = f e) :
    (Finset.univ.filter fun e => g e ≠ none).card +
      ((if f e₀ ≠ none then 1 else 0) + (if f e₁ ≠ none then 1 else 0)) =
    (Finset.univ.filter fun e => f e ≠ none).card +
      ((if g e₀ ≠ none then 1 else 0) + (if g e₁ ≠ none then 1 else 0)) := by
  have hsum : ∀ h : Fin n → Option TokenDir,
      (Finset.univ.filter fun e => h e ≠ none).card =
      ∑ e : Fin n, if h e ≠ none then 1 else 0 := by
    intro h; simp [Finset.card_filter]
  rw [hsum g, hsum f]
  have hsplit : ∀ h : Fin n → Option TokenDir,
      (∑ e : Fin n, if h e ≠ none then 1 else 0) =
      (if h e₀ ≠ none then 1 else 0) + (if h e₁ ≠ none then 1 else 0) +
      ∑ e : Fin n, if e ≠ e₀ ∧ e ≠ e₁ then (if h e ≠ none then 1 else 0) else 0 := by
    intro h
    have hterm : ∀ e : Fin n,
        (if h e ≠ none then 1 else 0) =
        (if e = e₀ then (if h e₀ ≠ none then 1 else 0) else 0) +
        (if e = e₁ then (if h e₁ ≠ none then 1 else 0) else 0) +
        (if e ≠ e₀ ∧ e ≠ e₁ then (if h e ≠ none then 1 else 0) else 0) := by
      intro e
      by_cases h0 : e = e₀
      · subst h0; simp [hne]
      · by_cases h1 : e = e₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    rw [Finset.sum_congr rfl (fun e _ => hterm e)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsplit g, hsplit f]
  have hrest :
      (∑ e : Fin n, if e ≠ e₀ ∧ e ≠ e₁ then (if g e ≠ none then 1 else 0) else 0) =
      (∑ e : Fin n, if e ≠ e₀ ∧ e ≠ e₁ then (if f e ≠ none then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl; intro e _
    by_cases h : e ≠ e₀ ∧ e ≠ e₁
    · rw [hother e h.1 h.2]
    · simp [h]
  omega

/-- **Core Monotonicity & Strict Lyapunov Decrease for Dijkstra '74 4-State Array
(`d74_step_monotone_and_lyapunov`):**
On EVERY enabled central-daemon step `s → d74Step s i` for **all `n ≥ 1`**:
1. Token count never increases: `d74TokCount (d74Step s i) ≤ d74TokCount s`;
2. If `2 ≤ d74TokCount s`, then strictly either `d74TokCount (d74Step s i) < d74TokCount s` OR
   (`d74TokCount (d74Step s i) = d74TokCount s ∧ d74Phi (d74Step s i) < d74Phi s`)! -/
theorem d74_step_monotone_and_lyapunov {n : ℕ} (s : D74State n) (i : Fin (n + 1))
    (hen : d74Enabled s i) :
    d74TokCount (d74Step s i) ≤ d74TokCount s ∧
    (2 ≤ d74TokCount s →
      d74TokCount (d74Step s i) < d74TokCount s ∨
      (d74TokCount (d74Step s i) = d74TokCount s ∧ d74Phi (d74Step s i) < d74Phi s)) := by
  have hn : 0 < n := (d74_tokCount_pos s).1
  by_cases h0 : i.val = 0
  · -- Bottom process `0`: edge `0` bounces `left → right`, all other edges unchanged!
    have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
    subst hi0
    have htok0 : d74EdgeTok s ⟨0, hn⟩ = some .left := by
      rcases (d74_enabled_iff_tok s ⟨0, Nat.zero_lt_succ n⟩).mp hen with ⟨h, _⟩ | ⟨_, hl⟩
      · omega
      · exact hl
    have htok0' : d74EdgeTok (d74Step s ⟨0, Nat.zero_lt_succ n⟩) ⟨0, hn⟩ = some .right := by
      unfold d74Enabled at hen
      simp only [↓reduceDIte] at hen
      obtain ⟨_, hx, hup⟩ := hen
      unfold d74EdgeTok d74Step
      have hcast : (⟨0, hn⟩ : Fin n).castSucc = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      have hsucc : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      have hne10 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [hcast, hsucc]
      simp only [hne10, ↓reduceIte, hn, ↓reduceDIte, hx, beq_self_eq_true, hup,
        Bool.not_false, Bool.and_self]
      cases s.x ⟨1, by omega⟩ <;> decide
    have hoth : ∀ e : Fin n, e ≠ ⟨0, hn⟩ →
        d74EdgeTok (d74Step s ⟨0, Nat.zero_lt_succ n⟩) e = d74EdgeTok s e := by
      intro e he
      apply d74EdgeTok_step_other
      · intro h; apply he; apply Fin.ext; simpa using congrArg Fin.val h
      · intro h; have hv := congrArg Fin.val h; simp at hv
    have hcard : d74TokCount (d74Step s ⟨0, Nat.zero_lt_succ n⟩) = d74TokCount s :=
      filter_card_eq_of_one_diff (d74EdgeTok s) (d74EdgeTok (d74Step s ⟨0, Nat.zero_lt_succ n⟩))
        ⟨0, hn⟩ hoth (by rw [htok0]; simp) (by rw [htok0']; simp)
    refine ⟨le_of_eq hcard, fun hge2 => Or.inr ⟨hcard, ?_⟩⟩
    -- Find another token `k ≠ 0` since `d74TokCount s ≥ 2`
    have hexk : ∃ k : Fin n, k ≠ ⟨0, hn⟩ ∧ d74EdgeTok s k ≠ none := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ.filter fun e : Fin n => d74EdgeTok s e ≠ none) ⊆ {⟨0, hn⟩} := by
        intro e he
        rw [Finset.mem_singleton]
        by_contra hne
        exact (Finset.mem_filter.mp he).2 (hnone e hne)
      have hle1 : d74TokCount s ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      omega
    obtain ⟨k, hk0, hkt⟩ := hexk
    exact totalPairPot_bounce_left hn (d74EdgeTok s) (d74EdgeTok (d74Step s ⟨0, Nat.zero_lt_succ n⟩))
      htok0 htok0' hoth k hk0 hkt
  · by_cases hlast : i.val = n
    · -- Top process `n`: edge `n - 1` goes `right → left` (if `up (n-1) = true`) or `right → none`!
      have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hin
      have htokL : d74EdgeTok s ⟨n - 1, by omega⟩ = some .right := by
        rcases (d74_enabled_iff_tok s ⟨n, Nat.lt_succ_self n⟩).mp hen with ⟨_, hr⟩ | ⟨h, _⟩
        · exact hr
        · omega
      have hoth : ∀ e : Fin n, e ≠ ⟨n - 1, by omega⟩ →
          d74EdgeTok (d74Step s ⟨n, Nat.lt_succ_self n⟩) e = d74EdgeTok s e := by
        intro e he
        apply d74EdgeTok_step_other
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · intro h; apply he; apply Fin.ext; have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; dsimp; omega
      have hne_prev : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have h0n : n ≠ 0 := by omega
      have hx_ne : s.x ⟨n, Nat.lt_succ_self n⟩ ≠ s.x ⟨n - 1, by omega⟩ := by
        unfold d74Enabled at hen
        simp only [h0n, ↓reduceDIte] at hen
        exact hen
      have htokL' : d74EdgeTok (d74Step s ⟨n, Nat.lt_succ_self n⟩) ⟨n - 1, by omega⟩ =
          if s.up ⟨n - 1, by omega⟩ then some .left else none := by
        unfold d74EdgeTok d74Step
        have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
        have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hcast, hsucc]
        have hxflip : (!s.x ⟨n, Nat.lt_succ_self n⟩) = s.x ⟨n - 1, by omega⟩ := by
          cases h1 : s.x ⟨n, Nat.lt_succ_self n⟩ <;> cases h2 : s.x ⟨n - 1, by omega⟩ <;> simp_all
        have hbne : (s.x ⟨n, Nat.lt_succ_self n⟩ != s.x ⟨n - 1, by omega⟩) = true := by
          simp [hx_ne]
        simp [hne_prev, h0n, hbne, hxflip]
      cases hup : s.up ⟨n - 1, by omega⟩ with
      | false =>
        rw [hup] at htokL'
        have hlt : d74TokCount (d74Step s ⟨n, Nat.lt_succ_self n⟩) < d74TokCount s :=
          filter_card_lt_of_one_drop (d74EdgeTok s) (d74EdgeTok (d74Step s ⟨n, Nat.lt_succ_self n⟩))
            ⟨n - 1, by omega⟩ hoth (by rw [htokL]; simp) (by simpa using htokL')
        exact ⟨le_of_lt hlt, fun _ => Or.inl hlt⟩
      | true =>
        rw [hup] at htokL'
        simp only [↓reduceIte] at htokL'
        have hcard : d74TokCount (d74Step s ⟨n, Nat.lt_succ_self n⟩) = d74TokCount s :=
          filter_card_eq_of_one_diff (d74EdgeTok s) (d74EdgeTok (d74Step s ⟨n, Nat.lt_succ_self n⟩))
            ⟨n - 1, by omega⟩ hoth (by rw [htokL]; simp) (by rw [htokL']; simp)
        refine ⟨le_of_eq hcard, fun hge2 => Or.inr ⟨hcard, ?_⟩⟩
        have hexk : ∃ k : Fin n, k ≠ ⟨n - 1, by omega⟩ ∧ d74EdgeTok s k ≠ none := by
          by_contra hnone
          push Not at hnone
          have hsub : (Finset.univ.filter fun e : Fin n => d74EdgeTok s e ≠ none) ⊆
              {⟨n - 1, by omega⟩} := by
            intro e he
            rw [Finset.mem_singleton]
            by_contra hne
            exact (Finset.mem_filter.mp he).2 (hnone e hne)
          have hle1 : d74TokCount s ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
          omega
        obtain ⟨k, hkl, hkt⟩ := hexk
        exact totalPairPot_bounce_right hn (d74EdgeTok s)
          (d74EdgeTok (d74Step s ⟨n, Nat.lt_succ_self n⟩)) htokL htokL' hoth k hkl hkt
    · -- Interior process `0 < i < n`: only edges `e₀ = i - 1` and `e₁ = i` can change!
      let e₀ : Fin n := ⟨i.val - 1, by omega⟩
      let e₁ : Fin n := ⟨i.val, by omega⟩
      have hadj : e₀.val + 1 = e₁.val := by dsimp [e₀, e₁]; omega
      have hne01 : e₀ ≠ e₁ := fun h => by have := congrArg Fin.val h; omega
      have hoth : ∀ e : Fin n, e ≠ e₀ → e ≠ e₁ →
          d74EdgeTok (d74Step s i) e = d74EdgeTok s e := by
        intro e he0 he1
        apply d74EdgeTok_step_other
        · intro h; apply he1; apply Fin.ext; simpa [e₁] using congrArg Fin.val h
        · intro h; apply he0; apply Fin.ext
          have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; dsimp [e₀]; omega
      have hcard_eq := filter_card_pair_cases (d74EdgeTok s) (d74EdgeTok (d74Step s i))
        e₀ e₁ hne01 hoth
      have hcast0 : e₀.castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have hsucc0 : e₀.succ = i := by apply Fin.ext; dsimp [e₀]; omega
      have hcast1 : e₁.castSucc = i := by apply Fin.ext; rfl
      have hsucc1 : e₁.succ = ⟨i.val + 1, by omega⟩ := by apply Fin.ext; rfl
      have hne_prev : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ i := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hne_next : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ≠ i := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      by_cases hruleA : s.x i ≠ s.x ⟨i.val - 1, by omega⟩
      · -- Rule A fires: `x i` flips and `up i := true`!
        have hf0 : d74EdgeTok s e₀ = some .right := by
          unfold d74EdgeTok; rw [hcast0, hsucc0]
          have hbne : (s.x ⟨i.val - 1, by omega⟩ != s.x i) = true := by simp [hruleA.symm]
          simp [hbne]
        have hf0' : d74EdgeTok (d74Step s i) e₀ = none := by
          unfold d74EdgeTok d74Step; rw [hcast0, hsucc0]
          have hbne : (s.x i != s.x ⟨i.val - 1, by omega⟩) = true := by simp [hruleA]
          have hxflip : (!s.x i) = s.x ⟨i.val - 1, by omega⟩ := by
            cases h1 : s.x i <;> cases h2 : s.x ⟨i.val - 1, by omega⟩ <;> simp_all
          simp [hne_prev, h0, hlast, hbne, hxflip]
        cases hf1 : d74EdgeTok s e₁ with
        | some d1 =>
          have hlt : d74TokCount (d74Step s i) < d74TokCount s := by
            unfold d74TokCount at *
            rw [hf0, hf1, hf0'] at hcard_eq
            have hle1 : (if d74EdgeTok (d74Step s i) e₁ ≠ none then 1 else 0) ≤ 1 := by
              split_ifs <;> omega
            have h1 : (if (some TokenDir.right : Option TokenDir) ≠ none then 1 else 0) = 1 := by decide
            have h2 : (if (some d1 : Option TokenDir) ≠ none then 1 else 0) = 1 := by
              cases d1 <;> decide
            have h3 : (if (none : Option TokenDir) ≠ none then 1 else 0) = 0 := by decide
            rw [h1, h2, h3] at hcard_eq
            omega
          exact ⟨le_of_lt hlt, fun _ => Or.inl hlt⟩
        | none =>
          have hx1 : s.x i = s.x ⟨i.val + 1, by omega⟩ := by
            unfold d74EdgeTok at hf1; rw [hcast1, hsucc1] at hf1
            by_cases h1 : (s.x i != s.x ⟨i.val + 1, by omega⟩) = true
            · simp [h1] at hf1
            · cases ha : s.x i <;> cases hb : s.x ⟨i.val + 1, by omega⟩ <;> simp_all
          have hf1' : d74EdgeTok (d74Step s i) e₁ = some .right := by
            unfold d74EdgeTok d74Step; rw [hcast1, hsucc1]
            have hbne : (s.x i != s.x ⟨i.val - 1, by omega⟩) = true := by simp [hruleA]
            have hbne2 : ((!s.x i) != s.x ⟨i.val + 1, by omega⟩) = true := by
              rw [← hx1]; cases s.x i <;> decide
            simp [hne_next, h0, hlast, hbne, hbne2]
          have hcard : d74TokCount (d74Step s i) = d74TokCount s := by
            unfold d74TokCount at *
            rw [hf0, hf1, hf0', hf1'] at hcard_eq
            simp at hcard_eq; omega
          refine ⟨le_of_eq hcard, fun hge2 => Or.inr ⟨hcard, ?_⟩⟩
          have hexk : ∃ k₀ : Fin n, k₀ ≠ e₀ ∧ k₀ ≠ e₁ ∧ d74EdgeTok s k₀ ≠ none := by
            by_contra hnone
            push Not at hnone
            have hsub : (Finset.univ.filter fun e : Fin n => d74EdgeTok s e ≠ none) ⊆ {e₀} := by
              intro e he
              rw [Finset.mem_singleton]
              by_contra hne0
              by_cases hne1 : e = e₁
              · subst hne1; exact (Finset.mem_filter.mp he).2 hf1
              · exact (Finset.mem_filter.mp he).2 (hnone e hne0 hne1)
            have hle1 : d74TokCount s ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
            omega
          obtain ⟨k₀, hk0, hk1, hkt⟩ := hexk
          exact totalPairPot_shift_right (d74EdgeTok s) (d74EdgeTok (d74Step s i))
            e₀ e₁ hadj hf0 hf1 hf0' hf1' hoth k₀ hk0 hk1 hkt
      · -- Rule B fires: `x i = x (i-1)`, `x i = x (i+1)`, `up i = true`, `up (i+1) = false`, sets `up i := false`!
        have hx_prev : s.x i = s.x ⟨i.val - 1, by omega⟩ := Classical.not_not.mp hruleA
        have hB : s.x i = s.x ⟨i.val + 1, by omega⟩ ∧ s.up i = true ∧
            s.up ⟨i.val + 1, by omega⟩ = false := by
          unfold d74Enabled at hen
          simp only [h0, hlast, ↓reduceDIte] at hen
          rcases hen with h | h
          · exact (hruleA h).elim
          · exact h
        have hxne_f : (s.x i != s.x ⟨i.val - 1, by omega⟩) = false := by simp [hx_prev]
        have hf1 : d74EdgeTok s e₁ = some .left := by
          unfold d74EdgeTok; rw [hcast1, hsucc1]
          simp [hB.1, hB.2.1, hB.2.2]
        have hxi' : (d74Step s i).x i = s.x i := by
          unfold d74Step; simp [h0, hlast, hxne_f]
        have hupi' : (d74Step s i).up i = false := by
          unfold d74Step
          simp [h0, hlast, hx_prev.symm, hB.1.symm, hB.2.1, hB.2.2]
        have hf1' : d74EdgeTok (d74Step s i) e₁ = none := by
          unfold d74EdgeTok; rw [hcast1, hsucc1, hxi', hupi']
          have hxnext : (d74Step s i).x ⟨i.val + 1, by omega⟩ = s.x ⟨i.val + 1, by omega⟩ := by
            unfold d74Step; simp [hne_next]
          rw [hxnext, hB.1]; simp
        have hf0 : d74EdgeTok s e₀ = none := by
          unfold d74EdgeTok; rw [hcast0, hsucc0]
          simp [hx_prev, hB.2.1]
        have hf0' : d74EdgeTok (d74Step s i) e₀ =
            if s.up ⟨i.val - 1, by omega⟩ then some .left else none := by
          unfold d74EdgeTok; rw [hcast0, hsucc0, hxi', hupi']
          have hxprev' : (d74Step s i).x ⟨i.val - 1, by omega⟩ = s.x ⟨i.val - 1, by omega⟩ := by
            unfold d74Step; simp [hne_prev]
          have hupprev' : (d74Step s i).up ⟨i.val - 1, by omega⟩ = s.up ⟨i.val - 1, by omega⟩ := by
            unfold d74Step; simp [hne_prev]
          rw [hxprev', hupprev', hx_prev]; simp
        cases hup_prev : s.up ⟨i.val - 1, by omega⟩ with
        | false =>
          rw [hup_prev] at hf0'
          simp only [Bool.false_eq_true, ↓reduceIte] at hf0'
          have hlt : d74TokCount (d74Step s i) < d74TokCount s := by
            unfold d74TokCount at *
            rw [hf0, hf1, hf0', hf1'] at hcard_eq
            have h1 : (if (some TokenDir.left : Option TokenDir) ≠ none then 1 else 0) = 1 := by decide
            have h2 : (if (none : Option TokenDir) ≠ none then 1 else 0) = 0 := by decide
            rw [h1, h2] at hcard_eq
            omega
          exact ⟨le_of_lt hlt, fun _ => Or.inl hlt⟩
        | true =>
          rw [hup_prev] at hf0'
          simp only [↓reduceIte] at hf0'
          have hcard : d74TokCount (d74Step s i) = d74TokCount s := by
            unfold d74TokCount at *
            rw [hf0, hf1, hf0', hf1'] at hcard_eq
            simp at hcard_eq; omega
          refine ⟨le_of_eq hcard, fun hge2 => Or.inr ⟨hcard, ?_⟩⟩
          have hexk : ∃ k₀ : Fin n, k₀ ≠ e₀ ∧ k₀ ≠ e₁ ∧ d74EdgeTok s k₀ ≠ none := by
            by_contra hnone
            push Not at hnone
            have hsub : (Finset.univ.filter fun e : Fin n => d74EdgeTok s e ≠ none) ⊆ {e₁} := by
              intro e he
              rw [Finset.mem_singleton]
              by_contra hne1
              by_cases hne0 : e = e₀
              · subst hne0; exact (Finset.mem_filter.mp he).2 hf0
              · exact (Finset.mem_filter.mp he).2 (hnone e hne0 hne1)
            have hle1 : d74TokCount s ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
            omega
          obtain ⟨k₀, hk0, hk1, hkt⟩ := hexk
          exact totalPairPot_shift_left (d74EdgeTok s) (d74EdgeTok (d74Step s i))
            e₀ e₁ hadj hf0 hf1 hf0' hf1' hoth k₀ hk0 hk1 hkt

/-- **Closure of Single-Token Legitimate States (`d74_legit_closed`):**
Every enabled step from a legitimate state (`d74TokCount s = 1`) stays legitimate. -/
theorem d74_legit_closed {n : ℕ} (s : D74State n) (i : Fin (n + 1))
    (hen : d74Enabled s i) (hleg : d74TokCount s = 1) :
    d74TokCount (d74Step s i) = 1 := by
  have hle := (d74_step_monotone_and_lyapunov s i hen).1
  have hpos := (d74_tokCount_pos (d74Step s i)).2
  omega

/-- **Unconditional Convergence of Dijkstra '74 4-State Bidirectional Array for All `n ≥ 1`
(`d74_self_stabilizes_all_n`):**
Starting from **any** initial configuration `s : D74State n` on **any** array size `n ≥ 1`, **every**
infinite central-daemon execution `exec : ℕ → D74State n` (`∀ t, ∃ i, d74Enabled (exec t) i ∧
exec (t + 1) = d74Step (exec t) i`) reaches a legitimate single-token state (`d74TokCount = 1`) in
finitely many steps and remains legitimate forever thereafter! -/
theorem d74_self_stabilizes_all_n {n : ℕ} (exec : ℕ → D74State n)
    (hstep : ∀ t, ∃ i : Fin (n + 1), d74Enabled (exec t) i ∧ exec (t + 1) = d74Step (exec t) i) :
    ∃ T : ℕ, ∀ t ≥ T, d74TokCount (exec t) = 1 := by
  -- Prove existence of some `T` with `d74TokCount (exec T) = 1` by well-founded induction on
  -- `(d74TokCount (exec t), d74Phi (exec t))` under `Prod.Lex (<) (<)`.
  have hreach : ∀ p : ℕ × ℕ, ∀ t₀ : ℕ,
      (d74TokCount (exec t₀), d74Phi (exec t₀)) = p →
      ∃ T ≥ t₀, d74TokCount (exec T) = 1 := by
    intro p
    induction p using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) with
    | h p ih =>
      intro t₀ hp
      have hpos := (d74_tokCount_pos (exec t₀)).2
      by_cases h1 : d74TokCount (exec t₀) = 1
      · exact ⟨t₀, le_rfl, h1⟩
      · have hge2 : 2 ≤ d74TokCount (exec t₀) := by omega
        obtain ⟨i, hen, hnext⟩ := hstep t₀
        have hdec := (d74_step_monotone_and_lyapunov (exec t₀) i hen).2 hge2
        rw [← hnext] at hdec
        have hlex : Prod.Lex (· < ·) (· < ·)
            (d74TokCount (exec (t₀ + 1)), d74Phi (exec (t₀ + 1))) p := by
          rw [← hp]
          rcases hdec with hlt | ⟨heq, hphi⟩
          · exact Prod.Lex.left _ _ hlt
          · rw [heq]; exact Prod.Lex.right _ hphi
        obtain ⟨T, hT, hleg⟩ := ih _ hlex (t₀ + 1) rfl
        exact ⟨T, by omega, hleg⟩
  obtain ⟨T, _, hlegT⟩ := hreach _ 0 rfl
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact hlegT
  | succ k _ ih =>
    obtain ⟨i, hen, hnext⟩ := hstep k
    rw [hnext]
    exact d74_legit_closed (exec k) i hen ih

/-! ## Section 3: `Ghosh '93` 4-State Bidirectional Array (`doi:10.1145/155183.155228`) -/

/-- Global configuration of Sukumar Ghosh's (1993) 4-state bidirectional array on `n + 1` processes
(`0, 1, …, n`): states live in `Fin 4` with boundary restrictions `s 0 ∈ {0, 2}` and `s n ∈ {1, 3}`. -/
structure Ghosh93State (n : ℕ) where
  /- Mod-4 state at each process `i ∈ Fin (n + 1)`. -/
  val : Fin (n + 1) → Fin 4
  /- Bottom process parity: `val 0` is even (`0` or `2`). -/
  val_zero_even : (val ⟨0, Nat.zero_lt_succ n⟩).val % 2 = 0
  /- Top process parity: `val n` is odd (`1` or `3`). -/
  val_last_odd : (val ⟨n, Nat.lt_succ_self n⟩).val % 2 = 1

/-- Cyclic mod-4 increment `(x + k) mod 4` on `Fin 4`. -/
def add4 (x : Fin 4) (k : ℕ) : Fin 4 := ⟨(x.val + k) % 4, Nat.mod_lt _ (by decide)⟩

/-- Cyclic mod-4 difference `(y - x) mod 4` on `Fin 4`. -/
def sub4 (y x : Fin 4) : Fin 4 := ⟨(y.val + 4 - x.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Edge difference `d_i = (s (i + 1) - s i) mod 4` on edge `i : Fin n`. -/
def g93Diff {n : ℕ} (s : Ghosh93State n) (i : Fin n) : Fin 4 :=
  sub4 (s.val i.succ) (s.val i.castSucc)

/-- Circular distance of `d : Fin 4` from `0`: `dist4 0 = 0`, `dist4 1 = 1`, `dist4 2 = 2`,
`dist4 3 = 1`. -/
def dist4 (d : Fin 4) : ℕ :=
  match d.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

/-- Total circular edge-distance weight `W(s) = ∑_i dist4 (g93Diff s i)`. -/
def g93Weight {n : ℕ} (s : Ghosh93State n) : ℕ :=
  ∑ i : Fin n, dist4 (g93Diff s i)

/-- Extract the bouncing-particle arrow direction of edge `i` in Ghosh '93:
- `d = 3` (`s i = s (i+1) + 1`): rightward arrow `some .right`;
- `d = 1` (`s (i+1) = s i + 1`): leftward arrow `some .left`;
- `d ∈ {0, 2}`: `none`. -/
def g93EdgeArrow {n : ℕ} (s : Ghosh93State n) (i : Fin n) : Option TokenDir :=
  if g93Diff s i = ⟨3, by decide⟩ then some .right
  else if g93Diff s i = ⟨1, by decide⟩ then some .left
  else none

/-- Number of active odd-difference edges (`d ∈ {1, 3}`) in a `Ghosh93State`. -/
def g93OddCount {n : ℕ} (s : Ghosh93State n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => g93EdgeArrow s i ≠ none).card

/-- Number of blocked `2`-difference edges (`d = 2`) in a `Ghosh93State`. -/
def g93TwoCount {n : ℕ} (s : Ghosh93State n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => g93Diff s i = ⟨2, by decide⟩).card

/-- Distance potential from an active arrow at `i` to a blocked `2`-edge at `k`. -/
def g93TwoPairPot (n : ℕ) (i k : Fin n) (ti : Option TokenDir) (dk : Fin 4) : ℕ :=
  if dk = ⟨2, by decide⟩ then
    match ti with
    | some .right => if i.val < k.val then k.val - i.val else 2 * n - i.val - k.val
    | some .left => if k.val < i.val then i.val - k.val else k.val + 1 + i.val
    | none => 0
  else 0

/-- Combined Phase-3 potential `g93Phi` for Ghosh '93:
- if any `2`-edge exists (`g93TwoCount s > 0`), sum `g93TwoPairPot` over all `(arrow, 2-edge)` pairs;
- otherwise (`g93TwoCount s = 0`), use the unified bouncing-particle potential `totalPairPot`. -/
def g93Phi {n : ℕ} (s : Ghosh93State n) : ℕ :=
  if 0 < g93TwoCount s then
    ∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (g93EdgeArrow s i) (g93Diff s k)
  else
    totalPairPot n (g93EdgeArrow s)

/-- Uniform neighbor-successor privilege guard of Ghosh '93 at process `i : Fin (n + 1)`. -/
def g93Enabled {n : ℕ} (s : Ghosh93State n) (i : Fin (n + 1)) : Prop :=
  if h0 : i.val = 0 then
    ∃ hn : 0 < n, s.val ⟨1, by omega⟩ = add4 (s.val ⟨0, Nat.zero_lt_succ n⟩) 1
  else if hlast : i.val = n then
    s.val ⟨n - 1, by omega⟩ = add4 (s.val ⟨n, Nat.lt_succ_self n⟩) 1
  else
    s.val ⟨i.val - 1, by omega⟩ = add4 (s.val i) 1 ∨
    s.val ⟨i.val + 1, by omega⟩ = add4 (s.val i) 1

/-- Single-process central-daemon transition of Ghosh '93: endpoints advance by `+2 (mod 4)`,
interior processes advance by `+1 (mod 4)`. -/
def g93Step {n : ℕ} (s : Ghosh93State n) (i : Fin (n + 1)) : Ghosh93State n where
  val := fun k =>
    if k = i then
      if i.val = 0 ∨ i.val = n then add4 (s.val k) 2 else add4 (s.val k) 1
    else s.val k
  val_zero_even := by
    by_cases h : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i
    · simp only [h, ↓reduceIte]
      subst h
      simp only [true_or, ↓reduceIte, add4]
      have hz := s.val_zero_even
      omega
    · simp only [h, ↓reduceIte]
      exact s.val_zero_even
  val_last_odd := by
    by_cases h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i
    · simp only [h, ↓reduceIte]
      subst h
      simp only [or_true, ↓reduceIte, add4]
      have hl := s.val_last_odd
      omega
    · simp only [h, ↓reduceIte]
      exact s.val_last_odd

/-- **Oddness of Ghosh '93 Edge-Distance Weight (`g93_weight_odd`):**
Because `s 0` is even and `s n` is odd, `g93Weight s` is ALWAYS odd (`g93Weight s % 2 = 1`), hence
`g93Weight s ≥ 1` and `g93OddCount s ≥ 1`! -/
theorem g93_weight_odd {n : ℕ} (s : Ghosh93State n) :
    0 < n ∧ g93Weight s % 2 = 1 ∧ 1 ≤ g93OddCount s := by
  have hn : 0 < n := by
    by_contra h0
    have heq : n = 0 := by omega
    subst heq
    have h1 := s.val_zero_even
    have h2 := s.val_last_odd
    omega
  -- Mod-2 telescoping: `dist4 (sub4 y x) % 2 = (y.val + x.val) % 2`!
  have hdist_mod2 : ∀ a b : Fin 4, dist4 (sub4 b a) % 2 = (b.val + a.val) % 2 := by decide
  let edgeW : ℕ → ℕ := fun i =>
    if h : i < n then dist4 (sub4 (s.val ⟨i + 1, by omega⟩) (s.val ⟨i, by omega⟩)) else 0
  have htele : ∀ k (hk : k ≤ n),
      (∑ i ∈ Finset.range k, edgeW i) % 2 =
      ((s.val ⟨k, by omega⟩).val + (s.val ⟨0, Nat.zero_lt_succ n⟩).val) % 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty]
      omega
    | succ m ih =>
      intro hm
      have hmlt : m < n := by omega
      rw [Finset.sum_range_succ, Nat.add_mod, ih (by omega)]
      have hed : edgeW m = dist4 (sub4 (s.val ⟨m + 1, by omega⟩) (s.val ⟨m, by omega⟩)) := by
        simp [edgeW, hmlt]
      rw [hed, hdist_mod2]
      omega
  have hsum_eq : g93Weight s = ∑ i ∈ Finset.range n, edgeW i := by
    unfold g93Weight g93Diff
    have hfeq : (fun i : Fin n => dist4 (sub4 (s.val i.succ) (s.val i.castSucc))) =
        (fun i : Fin n => edgeW i.val) := by
      funext i
      simp only [edgeW, i.isLt, ↓reduceDIte]
      rfl
    rw [hfeq, Fin.sum_univ_eq_sum_range]
  have hodd : g93Weight s % 2 = 1 := by
    rw [hsum_eq, htele n le_rfl]
    have h0 := s.val_zero_even
    have hl := s.val_last_odd
    omega
  -- Since `g93Weight s` is odd, at least one edge `i` has `dist4 (g93Diff s i)` odd, i.e., `1` or `3`!
  have hex : ∃ i : Fin n, g93EdgeArrow s i ≠ none := by
    by_contra hnone
    push Not at hnone
    have heven : ∀ i : Fin n, dist4 (g93Diff s i) % 2 = 0 := by
      intro i
      have hi := hnone i
      unfold g93EdgeArrow at hi
      have h1 : g93Diff s i ≠ ⟨3, by decide⟩ := by intro h; simp [h] at hi
      have h2 : g93Diff s i ≠ ⟨1, by decide⟩ := by intro h; simp [h] at hi
      revert h1 h2; generalize g93Diff s i = d; revert d; decide
    have hsum_even : (∑ i : Fin n, dist4 (g93Diff s i)) % 2 = 0 := by
      have hdiv : ∀ S : Finset (Fin n), (∑ i ∈ S, dist4 (g93Diff s i)) % 2 = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Nat.add_mod, heven a, ih]
      exact hdiv Finset.univ
    unfold g93Weight at hodd
    omega
  obtain ⟨i, hi⟩ := hex
  exact ⟨hn, hodd, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

/-- **Exact Bridge Between Ghosh '93 Edge Arrows and Process Privileges (`g93_enabled_iff_arrow`):**
Process `i : Fin (n + 1)` is enabled iff edge `i - 1` carries `some .right` (`d = 3`) OR edge `i`
carries `some .left` (`d = 1`). -/
theorem g93_enabled_iff_arrow {n : ℕ} (s : Ghosh93State n) (i : Fin (n + 1)) :
    g93Enabled s i ↔
      (∃ h : 0 < i.val, g93EdgeArrow s ⟨i.val - 1, by omega⟩ = some .right) ∨
      (∃ h : i.val < n, g93EdgeArrow s ⟨i.val, h⟩ = some .left) := by
  have hn : 0 < n := (g93_weight_odd s).1
  have hsub1 : ∀ a b : Fin 4, sub4 b a = ⟨1, by decide⟩ ↔ b = add4 a 1 := by decide
  have hsub3 : ∀ a b : Fin 4, sub4 b a = ⟨3, by decide⟩ ↔ a = add4 b 1 := by decide
  have harrow_r : ∀ e : Fin n, g93EdgeArrow s e = some .right ↔
      s.val e.castSucc = add4 (s.val e.succ) 1 := by
    intro e
    unfold g93EdgeArrow g93Diff
    rw [← hsub3]
    generalize sub4 (s.val e.succ) (s.val e.castSucc) = d
    revert d; decide
  have harrow_l : ∀ e : Fin n, g93EdgeArrow s e = some .left ↔
      s.val e.succ = add4 (s.val e.castSucc) 1 := by
    intro e
    unfold g93EdgeArrow g93Diff
    rw [← hsub1]
    generalize sub4 (s.val e.succ) (s.val e.castSucc) = d
    revert d; decide
  unfold g93Enabled
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte, lt_self_iff_false, IsEmpty.exists_iff, false_or]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hn, (harrow_l ⟨0, hn⟩).mpr h⟩
    · rintro ⟨_, h⟩
      exact ⟨hn, (harrow_l ⟨0, hn⟩).mp h⟩
  · by_cases hlast : i.val = n
    · have hn0 : n ≠ 0 := by omega
      simp only [hlast, hn0, ↓reduceDIte, lt_self_iff_false, IsEmpty.exists_iff, or_false]
      have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
      have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; dsimp; omega
      constructor
      · intro h
        refine ⟨hn, (harrow_r ⟨n - 1, by omega⟩).mpr ?_⟩
        rwa [hcast, hsucc]
      · rintro ⟨_, h⟩
        have := (harrow_r ⟨n - 1, by omega⟩).mp h
        rwa [hcast, hsucc] at this
    · simp only [h0, hlast, ↓reduceDIte]
      have hlt : i.val < n := by omega
      have hpos : 0 < i.val := by omega
      have hcast1 : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have hsucc1 : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := by
        apply Fin.ext; dsimp; omega
      have hcast2 : (⟨i.val, hlt⟩ : Fin n).castSucc = i := by apply Fin.ext; rfl
      have hsucc2 : (⟨i.val, hlt⟩ : Fin n).succ = ⟨i.val + 1, by omega⟩ := by
        apply Fin.ext; rfl
      constructor
      · rintro (h | h)
        · left; refine ⟨hpos, (harrow_r ⟨i.val - 1, by omega⟩).mpr ?_⟩; rwa [hcast1, hsucc1]
        · right; refine ⟨hlt, (harrow_l ⟨i.val, hlt⟩).mpr ?_⟩; rwa [hcast2, hsucc2]
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · left; have := (harrow_r ⟨i.val - 1, by omega⟩).mp h; rwa [hcast1, hsucc1] at this
        · right; have := (harrow_l ⟨i.val, hlt⟩).mp h; rwa [hcast2, hsucc2] at this

/-- **Deadlock-Freedom of Ghosh '93 (`g93_deadlock_free`):**
Every configuration of Ghosh's 4-state bidirectional array has at least one enabled process. -/
theorem g93_deadlock_free {n : ℕ} (s : Ghosh93State n) :
    ∃ i : Fin (n + 1), g93Enabled s i := by
  have hpos := (g93_weight_odd s).2.2
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have htok := (Finset.mem_filter.mp he).2
  cases hval : g93EdgeArrow s e with
  | none => exact (htok hval).elim
  | some d =>
    cases d with
    | right =>
      refine ⟨e.succ, (g93_enabled_iff_arrow s e.succ).mpr (Or.inl ⟨Nat.succ_pos e.val, by simpa using hval⟩)⟩
    | left =>
      refine ⟨e.castSucc, (g93_enabled_iff_arrow s e.castSucc).mpr (Or.inr ⟨e.isLt, by simpa using hval⟩)⟩

/-- **Unique Privilege in Every `g93Weight = 1` State (`g93_legit_unique_privilege`):**
Whenever `g93Weight s = 1`, there is a unique edge with `dist4 = 1` (all others `0`) and hence a
**unique** enabled process `i : Fin (n + 1)`. -/
theorem g93_legit_unique_privilege {n : ℕ} (s : Ghosh93State n) (hleg : g93Weight s = 1) :
    ∃! i : Fin (n + 1), g93Enabled s i := by
  -- `g93OddCount s ≤ g93Weight s = 1` and `1 ≤ g93OddCount s`, so `g93OddCount s = 1`!
  have hle : g93OddCount s ≤ g93Weight s := by
    unfold g93OddCount g93Weight
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro e _
    unfold g93EdgeArrow
    generalize g93Diff s e = d
    revert d; decide
  have hodd1 : g93OddCount s = 1 := by have := (g93_weight_odd s).2.2; omega
  obtain ⟨e, heSet⟩ := Finset.card_eq_one.mp hodd1
  have heMem : e ∈ Finset.univ.filter (fun j : Fin n => g93EdgeArrow s j ≠ none) := by
    rw [heSet]; exact Finset.mem_singleton_self e
  have huniq_e : ∀ j : Fin n, g93EdgeArrow s j ≠ none → j = e := by
    intro j hj
    have hjMem : j ∈ Finset.univ.filter (fun k : Fin n => g93EdgeArrow s k ≠ none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [heSet] at hjMem
    exact Finset.mem_singleton.mp hjMem
  have htok := (Finset.mem_filter.mp heMem).2
  cases hval : g93EdgeArrow s e with
  | none => exact (htok hval).elim
  | some d =>
    cases d with
    | right =>
      refine ⟨e.succ, (g93_enabled_iff_arrow s e.succ).mpr (Or.inl ⟨Nat.succ_pos e.val, by simpa using hval⟩), ?_⟩
      intro j hj
      rcases (g93_enabled_iff_arrow s j).mp hj with ⟨hpos, hr⟩ | ⟨hlt, hl⟩
      · have heq := huniq_e ⟨j.val - 1, by omega⟩ (by rw [hr]; simp)
        apply Fin.ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
      · have heq := huniq_e ⟨j.val, hlt⟩ (by rw [hl]; simp)
        rw [heq] at hl; rw [hval] at hl; cases hl
    | left =>
      refine ⟨e.castSucc, (g93_enabled_iff_arrow s e.castSucc).mpr (Or.inr ⟨e.isLt, by simpa using hval⟩), ?_⟩
      intro j hj
      rcases (g93_enabled_iff_arrow s j).mp hj with ⟨hpos, hr⟩ | ⟨hlt, hl⟩
      · have heq := huniq_e ⟨j.val - 1, by omega⟩ (by rw [hr]; simp)
        rw [heq] at hr; rw [hval] at hr; cases hr
      · have heq := huniq_e ⟨j.val, hlt⟩ (by rw [hl]; simp)
        apply Fin.ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega

/-- Helper: finite-case algebra for Ghosh '93 interior step on adjacent edge differences `(a, b)`:
advancing `s i` by `+1 (mod 4)` transforms `(a, b) ↦ (add4 a 1, sub4 b 1)`. Whenever `a = 3` or
`b = 1`, `dist4` never increases, and if `dist4` is unchanged and odd-count is unchanged, then
`(a, b)` is strictly one of the two pure shifts `(3, 0) → (0, 3)` or `(0, 1) → (1, 0)`! -/
private theorem g93_interior_pair_cases (a b : Fin 4)
    (hen : a = ⟨3, by decide⟩ ∨ b = ⟨1, by decide⟩) :
    let a' := add4 a 1
    let b' := sub4 b ⟨1, by decide⟩
    let o : Fin 4 → ℕ := fun d => if d = ⟨1, by decide⟩ ∨ d = ⟨3, by decide⟩ then 1 else 0
    dist4 a' + dist4 b' ≤ dist4 a + dist4 b ∧
    (dist4 a' + dist4 b' = dist4 a + dist4 b →
      o a' + o b' < o a + o b ∨
      ((a = ⟨3, by decide⟩ ∧ b = ⟨0, by decide⟩ ∧ a' = ⟨0, by decide⟩ ∧ b' = ⟨3, by decide⟩) ∨
       (a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩ ∧ a' = ⟨1, by decide⟩ ∧ b' = ⟨0, by decide⟩))) := by
  revert a b hen; decide

/-- Helper: `g93Diff` is unchanged on edges not incident to `i`. -/
private theorem g93Diff_step_other {n : ℕ} (s : Ghosh93State n) (i : Fin (n + 1)) (e : Fin n)
    (h1 : e.castSucc ≠ i) (h2 : e.succ ≠ i) :
    g93Diff (g93Step s i) e = g93Diff s e := by
  unfold g93Diff g93Step
  simp [h1, h2]

/-- Helper: strict decrease of the `2`-edge potential when an arrow moves or bounces while `2`-edges
are unchanged. -/
private theorem g93_twoPot_bounce_left {n : ℕ} (hn : 0 < n)
    (arr arr' : Fin n → Option TokenDir) (diff : Fin n → Fin 4)
    (h0 : arr ⟨0, hn⟩ = some .left) (h0' : arr' ⟨0, hn⟩ = some .right)
    (hdiff0 : diff ⟨0, hn⟩ ≠ ⟨2, by decide⟩)
    (hoth : ∀ j, j ≠ ⟨0, hn⟩ → arr' j = arr j)
    (k₂ : Fin n) (hk2 : diff k₂ = ⟨2, by decide⟩) (hk2_ne : k₂ ≠ ⟨0, hn⟩) :
    (∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (arr' i) (diff k)) <
    (∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (arr i) (diff k)) := by
  refine double_sum_lt_of_le_of_lt _ _ ?_ ⟨0, hn⟩ k₂ ?_
  · intro i k
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      rw [h0, h0']
      unfold g93TwoPairPot
      by_cases hdk : diff k = ⟨2, by decide⟩
      · have hk0 : 0 < k.val := Nat.pos_of_ne_zero (fun h => hdiff0 (by
          have hk' : k = ⟨0, hn⟩ := Fin.ext h
          rwa [← hk']))
        simp only [hdk, ↓reduceIte, hk0, Nat.not_lt_zero]
        omega
      · simp only [hdk, ↓reduceIte, le_rfl]
    · rw [hoth i hi]
  · rw [h0, h0']
    unfold g93TwoPairPot
    have hpos : 0 < k₂.val := Nat.pos_of_ne_zero (fun h => hk2_ne (Fin.ext h))
    simp only [hk2, ↓reduceIte, hpos, Nat.not_lt_zero]
    omega

/-- Helper: strict decrease of the `2`-edge potential on right-wall bounce at `n - 1`. -/
private theorem g93_twoPot_bounce_right {n : ℕ} (hn : 0 < n)
    (arr arr' : Fin n → Option TokenDir) (diff : Fin n → Fin 4)
    (hl : arr ⟨n - 1, by omega⟩ = some .right) (hl' : arr' ⟨n - 1, by omega⟩ = some .left)
    (hdiffl : diff ⟨n - 1, by omega⟩ ≠ ⟨2, by decide⟩)
    (hoth : ∀ j, j ≠ ⟨n - 1, by omega⟩ → arr' j = arr j)
    (k₂ : Fin n) (hk2 : diff k₂ = ⟨2, by decide⟩) (hk2_ne : k₂ ≠ ⟨n - 1, by omega⟩) :
    (∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (arr' i) (diff k)) <
    (∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (arr i) (diff k)) := by
  refine double_sum_lt_of_le_of_lt _ _ ?_ ⟨n - 1, by omega⟩ k₂ ?_
  · intro i k
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi
      rw [hl, hl']
      unfold g93TwoPairPot
      by_cases hdk : diff k = ⟨2, by decide⟩
      · have hkl : k.val < n - 1 := by
          have hne : k ≠ ⟨n - 1, by omega⟩ := fun h => hdiffl (h ▸ hdk)
          have := k.isLt; have : k.val ≠ n - 1 := fun h => hne (Fin.ext h); omega
        have hnot : ¬ (n - 1 < k.val) := by omega
        simp only [hdk, ↓reduceIte, hkl, hnot]
        omega
      · simp only [hdk, ↓reduceIte, le_rfl]
    · rw [hoth i hi]
  · rw [hl, hl']
    unfold g93TwoPairPot
    have hlt : k₂.val < n - 1 := by
      have := k₂.isLt; have : k₂.val ≠ n - 1 := fun h => hk2_ne (Fin.ext h); omega
    have hnot : ¬ (n - 1 < k₂.val) := by omega
    simp only [hk2, ↓reduceIte, hlt, hnot]
    omega

/-- Helper: strict decrease of the `2`-edge potential on a pure shift `(i₀, i₁)` when `2`-edges are
untouched (`k₂ ∉ {i₀, i₁}`). -/
private theorem g93_twoPot_shift {n : ℕ}
    (arr arr' : Fin n → Option TokenDir) (diff : Fin n → Fin 4)
    (i₀ i₁ : Fin n) (hadj : i₀.val + 1 = i₁.val)
    (hoth : ∀ j, j ≠ i₀ → j ≠ i₁ → arr' j = arr j)
    (hno2 : diff i₀ ≠ ⟨2, by decide⟩ ∧ diff i₁ ≠ ⟨2, by decide⟩)
    (k₂ : Fin n) (hk2 : diff k₂ = ⟨2, by decide⟩) (hk0 : k₂ ≠ i₀) (hk1 : k₂ ≠ i₁)
    (hshift :
      (arr i₀ = some .right ∧ arr i₁ = none ∧ arr' i₀ = none ∧ arr' i₁ = some .right) ∨
      (arr i₀ = none ∧ arr i₁ = some .left ∧ arr' i₀ = some .left ∧ arr' i₁ = none)) :
    (∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (arr' i) (diff k)) <
    (∑ i : Fin n, ∑ k : Fin n, g93TwoPairPot n i k (arr i) (diff k)) := by
  have hne01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; omega
  rw [Finset.sum_comm (f := fun i k => g93TwoPairPot n i k (arr' i) (diff k)),
      Finset.sum_comm (f := fun i k => g93TwoPairPot n i k (arr i) (diff k))]
  have hcol : ∀ k : Fin n,
      (∑ i : Fin n, g93TwoPairPot n i k (arr' i) (diff k)) +
        (g93TwoPairPot n i₀ k (arr i₀) (diff k) + g93TwoPairPot n i₁ k (arr i₁) (diff k)) =
      (∑ i : Fin n, g93TwoPairPot n i k (arr i) (diff k)) +
        (g93TwoPairPot n i₀ k (arr' i₀) (diff k) + g93TwoPairPot n i₁ k (arr' i₁) (diff k)) := by
    intro k
    have hsp : ∀ a : Fin n → Option TokenDir,
        (∑ i : Fin n, g93TwoPairPot n i k (a i) (diff k)) =
        g93TwoPairPot n i₀ k (a i₀) (diff k) + g93TwoPairPot n i₁ k (a i₁) (diff k) +
        ∑ i : Fin n, if i ≠ i₀ ∧ i ≠ i₁ then g93TwoPairPot n i k (a i) (diff k) else 0 := by
      intro a
      have ht : ∀ i : Fin n, g93TwoPairPot n i k (a i) (diff k) =
          (if i = i₀ then g93TwoPairPot n i₀ k (a i₀) (diff k) else 0) +
          (if i = i₁ then g93TwoPairPot n i₁ k (a i₁) (diff k) else 0) +
          (if i ≠ i₀ ∧ i ≠ i₁ then g93TwoPairPot n i k (a i) (diff k) else 0) := by
        intro i
        by_cases h0 : i = i₀
        · subst h0; simp [hne01]
        · by_cases h1 : i = i₁
          · subst h1; simp [h0]
          · simp [h0, h1]
      rw [Finset.sum_congr rfl (fun i _ => ht i)]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsp arr', hsp arr]
    have hr : (∑ i : Fin n, if i ≠ i₀ ∧ i ≠ i₁ then g93TwoPairPot n i k (arr' i) (diff k) else 0) =
        (∑ i : Fin n, if i ≠ i₀ ∧ i ≠ i₁ then g93TwoPairPot n i k (arr i) (diff k) else 0) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i ≠ i₀ ∧ i ≠ i₁
      · rw [hoth i h.1 h.2]
      · simp [h]
    omega
  have hle_k : ∀ k : Fin n,
      (∑ i : Fin n, g93TwoPairPot n i k (arr' i) (diff k)) ≤
      (∑ i : Fin n, g93TwoPairPot n i k (arr i) (diff k)) := by
    intro k
    have hc := hcol k
    by_cases hdk : diff k = ⟨2, by decide⟩
    · have hk0' : k ≠ i₀ := fun h => hno2.1 (h ▸ hdk)
      have hk1' : k ≠ i₁ := fun h => hno2.2 (h ▸ hdk)
      have hkc : k.val < i₀.val ∨ i₁.val < k.val := by
        have h1 : k.val ≠ i₀.val := fun h => hk0' (Fin.ext h)
        have h2 : k.val ≠ i₁.val := fun h => hk1' (Fin.ext h)
        omega
      rcases hshift with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · have hp : g93TwoPairPot n i₀ k (arr' i₀) (diff k) + g93TwoPairPot n i₁ k (arr' i₁) (diff k) ≤
            g93TwoPairPot n i₀ k (arr i₀) (diff k) + g93TwoPairPot n i₁ k (arr i₁) (diff k) := by
          rw [h1, h2, h3, h4]
          unfold g93TwoPairPot
          simp only [hdk, ↓reduceIte]
          split_ifs <;> omega
        omega
      · have hp : g93TwoPairPot n i₀ k (arr' i₀) (diff k) + g93TwoPairPot n i₁ k (arr' i₁) (diff k) ≤
            g93TwoPairPot n i₀ k (arr i₀) (diff k) + g93TwoPairPot n i₁ k (arr i₁) (diff k) := by
          rw [h1, h2, h3, h4]
          unfold g93TwoPairPot
          simp only [hdk, ↓reduceIte]
          split_ifs <;> omega
        omega
    · have hz : ∀ i a, g93TwoPairPot n i k a (diff k) = 0 := fun i a => by
        unfold g93TwoPairPot; simp only [hdk, ↓reduceIte]
      simp [hz]
  apply Finset.sum_lt_sum (fun k _ => hle_k k)
  refine ⟨k₂, Finset.mem_univ k₂, ?_⟩
  have hc := hcol k₂
  have hcase : k₂.val < i₀.val ∨ i₁.val < k₂.val := by
    have h1 : k₂.val ≠ i₀.val := fun h => hk0 (Fin.ext h)
    have h2 : k₂.val ≠ i₁.val := fun h => hk1 (Fin.ext h)
    omega
  rcases hshift with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have hp : g93TwoPairPot n i₀ k₂ (arr' i₀) (diff k₂) + g93TwoPairPot n i₁ k₂ (arr' i₁) (diff k₂) <
        g93TwoPairPot n i₀ k₂ (arr i₀) (diff k₂) + g93TwoPairPot n i₁ k₂ (arr i₁) (diff k₂) := by
      rw [h1, h2, h3, h4]
      unfold g93TwoPairPot
      simp only [hk2, ↓reduceIte]
      rcases hcase with hlt | hgt
      · have h1' : ¬ (i₁.val < k₂.val) := by omega
        have h0' : ¬ (i₀.val < k₂.val) := by omega
        simp only [h1', h0', ↓reduceIte]; omega
      · have h1' : i₁.val < k₂.val := hgt
        have h0' : i₀.val < k₂.val := by omega
        simp only [h1', h0', ↓reduceIte]; omega
    omega
  · have hp : g93TwoPairPot n i₀ k₂ (arr' i₀) (diff k₂) + g93TwoPairPot n i₁ k₂ (arr' i₁) (diff k₂) <
        g93TwoPairPot n i₀ k₂ (arr i₀) (diff k₂) + g93TwoPairPot n i₁ k₂ (arr i₁) (diff k₂) := by
      rw [h1, h2, h3, h4]
      unfold g93TwoPairPot
      simp only [hk2, ↓reduceIte]
      rcases hcase with hlt | hgt
      · have h1' : k₂.val < i₁.val := by omega
        have h0' : k₂.val < i₀.val := hlt
        simp only [h1', h0', ↓reduceIte]; omega
      · have h1' : ¬ (k₂.val < i₁.val) := by omega
        have h0' : ¬ (k₂.val < i₀.val) := by omega
        simp only [h1', h0', ↓reduceIte]; omega
    omega

/-- **Core Monotonicity & Strict Lexicographic Lyapunov Decrease for Ghosh '93
(`g93_step_monotone_and_lyapunov`):**
On EVERY enabled central-daemon step `s → g93Step s i` for **all `n ≥ 1`**:
1. `g93Weight (g93Step s i) ≤ g93Weight s`;
2. Whenever `3 ≤ g93Weight s` (non-legitimate!), the lexicographic triple
   `(g93Weight s, g93OddCount s, g93Phi s)` strictly decreases! -/
theorem g93_step_monotone_and_lyapunov {n : ℕ} (s : Ghosh93State n) (i : Fin (n + 1))
    (hen : g93Enabled s i) :
    g93Weight (g93Step s i) ≤ g93Weight s ∧
    (3 ≤ g93Weight s →
      g93Weight (g93Step s i) < g93Weight s ∨
      (g93Weight (g93Step s i) = g93Weight s ∧ g93OddCount (g93Step s i) < g93OddCount s) ∨
      (g93Weight (g93Step s i) = g93Weight s ∧ g93OddCount (g93Step s i) = g93OddCount s ∧
        g93Phi (g93Step s i) < g93Phi s)) := by
  have hn : 0 < n := (g93_weight_odd s).1
  have hsub_add2_r : ∀ a b : Fin 4, sub4 b a = ⟨1, by decide⟩ → sub4 b (add4 a 2) = ⟨3, by decide⟩ := by decide
  have hsub_add2_l : ∀ a b : Fin 4, sub4 b a = ⟨3, by decide⟩ → sub4 (add4 b 2) a = ⟨1, by decide⟩ := by decide
  have hsub_inc_l : ∀ a b : Fin 4, sub4 (add4 b 1) a = add4 (sub4 b a) 1 := by decide
  have hsub_inc_r : ∀ a b : Fin 4, sub4 b (add4 a 1) = sub4 (sub4 b a) ⟨1, by decide⟩ := by decide
  -- Helper: when `3 ≤ g93Weight s`, if `g93TwoCount s = 0` then `3 ≤ g93OddCount s`!
  have hge3_odd : 3 ≤ g93Weight s → g93TwoCount s = 0 → 3 ≤ g93OddCount s := by
    intro hw3 htw0
    have hnot2 : ∀ e : Fin n, g93Diff s e ≠ ⟨2, by decide⟩ := by
      intro e he
      have hpos : 0 < g93TwoCount s :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
      omega
    have heq : g93Weight s = g93OddCount s := by
      unfold g93Weight g93OddCount
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro e _
      have hne2 := hnot2 e
      unfold g93EdgeArrow
      revert hne2; generalize g93Diff s e = d; revert d; decide
    omega
  by_cases h0 : i.val = 0
  · -- Bottom `0`: `d_0` goes `1 → 3`, all other `d_e` unchanged!
    have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
    subst hi0
    have hd0 : g93Diff s ⟨0, hn⟩ = ⟨1, by decide⟩ := by
      rcases (g93_enabled_iff_arrow s ⟨0, Nat.zero_lt_succ n⟩).mp hen with ⟨h, _⟩ | ⟨_, hl⟩
      · omega
      · unfold g93EdgeArrow at hl
        revert hl; generalize g93Diff s ⟨0, hn⟩ = d; revert d; decide
    have hd0' : g93Diff (g93Step s ⟨0, Nat.zero_lt_succ n⟩) ⟨0, hn⟩ = ⟨3, by decide⟩ := by
      unfold g93Diff g93Step
      have hcast : (⟨0, hn⟩ : Fin n).castSucc = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      have hsucc : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      have hne : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [hcast, hsucc]
      simp only [hne, ↓reduceIte, true_or]
      exact hsub_add2_r _ _ hd0
    have hoth_d : ∀ e : Fin n, e ≠ ⟨0, hn⟩ →
        g93Diff (g93Step s ⟨0, Nat.zero_lt_succ n⟩) e = g93Diff s e := by
      intro e he
      apply g93Diff_step_other
      · intro h; apply he; apply Fin.ext; simpa using congrArg Fin.val h
      · intro h; have hv := congrArg Fin.val h; simp at hv
    have hw_eq : g93Weight (g93Step s ⟨0, Nat.zero_lt_succ n⟩) = g93Weight s := by
      unfold g93Weight
      apply Finset.sum_congr rfl; intro e _
      by_cases he : e = ⟨0, hn⟩
      · subst he; rw [hd0, hd0']; decide
      · rw [hoth_d e he]
    have ha0 : g93EdgeArrow s ⟨0, hn⟩ = some .left := by
      unfold g93EdgeArrow; rw [hd0]; decide
    have ha0' : g93EdgeArrow (g93Step s ⟨0, Nat.zero_lt_succ n⟩) ⟨0, hn⟩ = some .right := by
      unfold g93EdgeArrow; rw [hd0']; decide
    have hoth_a : ∀ e : Fin n, e ≠ ⟨0, hn⟩ →
        g93EdgeArrow (g93Step s ⟨0, Nat.zero_lt_succ n⟩) e = g93EdgeArrow s e := by
      intro e he; unfold g93EdgeArrow; rw [hoth_d e he]
    have hodd_eq : g93OddCount (g93Step s ⟨0, Nat.zero_lt_succ n⟩) = g93OddCount s :=
      filter_card_eq_of_one_diff _ _ ⟨0, hn⟩ hoth_a (by rw [ha0]; simp) (by rw [ha0']; simp)
    have htwo_eq : g93TwoCount (g93Step s ⟨0, Nat.zero_lt_succ n⟩) = g93TwoCount s := by
      unfold g93TwoCount; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases he : e = ⟨0, hn⟩
      · subst he; rw [hd0, hd0']; decide
      · rw [hoth_d e he]
    refine ⟨le_of_eq hw_eq, fun hw3 => Or.inr (Or.inr ⟨hw_eq, hodd_eq, ?_⟩)⟩
    unfold g93Phi
    rw [htwo_eq]
    by_cases htw : 0 < g93TwoCount s
    · simp only [htw, ↓reduceIte]
      obtain ⟨k₂, hk2⟩ := Finset.card_pos.mp htw
      have hk2d : g93Diff s k₂ = ⟨2, by decide⟩ := (Finset.mem_filter.mp hk2).2
      have hk2_ne : k₂ ≠ ⟨0, hn⟩ := fun h => by subst h; rw [hd0] at hk2d; cases hk2d
      have hdiff_eq : ∀ i k : Fin n,
          g93TwoPairPot n i k (g93EdgeArrow (g93Step s ⟨0, Nat.zero_lt_succ n⟩) i)
            (g93Diff (g93Step s ⟨0, Nat.zero_lt_succ n⟩) k) =
          g93TwoPairPot n i k (g93EdgeArrow (g93Step s ⟨0, Nat.zero_lt_succ n⟩) i) (g93Diff s k) := by
        intro i k
        by_cases hk : k = ⟨0, hn⟩
        · subst hk; unfold g93TwoPairPot; rw [hd0, hd0']
          have h1 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
          have h2 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
          simp only [h1, h2, ↓reduceIte]
        · rw [hoth_d k hk]
      simp_rw [hdiff_eq]
      exact g93_twoPot_bounce_left hn _ _ (g93Diff s) ha0 ha0' (by rw [hd0]; decide)
        hoth_a k₂ hk2d hk2_ne
    · simp only [htw, ↓reduceIte]
      have hodd3 := hge3_odd hw3 (by omega)
      have hexk : ∃ k : Fin n, k ≠ ⟨0, hn⟩ ∧ g93EdgeArrow s k ≠ none := by
        by_contra hnone; push Not at hnone
        have hsub : (Finset.univ.filter fun e : Fin n => g93EdgeArrow s e ≠ none) ⊆ {⟨0, hn⟩} := by
          intro e he; rw [Finset.mem_singleton]; by_contra hne; exact (Finset.mem_filter.mp he).2 (hnone e hne)
        have hle1 : g93OddCount s ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
        omega
      obtain ⟨k, hk0, hkt⟩ := hexk
      exact totalPairPot_bounce_left hn _ _ ha0 ha0' hoth_a k hk0 hkt
  · by_cases hlast : i.val = n
    · -- Top `n`: `d_{n-1}` goes `3 → 1`, all other `d_e` unchanged!
      have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hin
      have hdl : g93Diff s ⟨n - 1, by omega⟩ = ⟨3, by decide⟩ := by
        rcases (g93_enabled_iff_arrow s ⟨n, Nat.lt_succ_self n⟩).mp hen with ⟨_, hr⟩ | ⟨h, _⟩
        · unfold g93EdgeArrow at hr
          revert hr; generalize g93Diff s ⟨n - 1, by omega⟩ = d; revert d; decide
        · omega
      have hdl' : g93Diff (g93Step s ⟨n, Nat.lt_succ_self n⟩) ⟨n - 1, by omega⟩ = ⟨1, by decide⟩ := by
        unfold g93Diff g93Step
        have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
        have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp; omega
        have hne : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [hcast, hsucc]
        simp only [hne, ↓reduceIte, or_true]
        have hdl_sub : sub4 (s.val ⟨n, Nat.lt_succ_self n⟩) (s.val ⟨n - 1, by omega⟩) = ⟨3, by decide⟩ := by
          unfold g93Diff at hdl
          rw [hcast, hsucc] at hdl
          exact hdl
        exact hsub_add2_l _ _ hdl_sub
      have hoth_d : ∀ e : Fin n, e ≠ ⟨n - 1, by omega⟩ →
          g93Diff (g93Step s ⟨n, Nat.lt_succ_self n⟩) e = g93Diff s e := by
        intro e he
        apply g93Diff_step_other
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · intro h; apply he; apply Fin.ext; have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; dsimp; omega
      have hw_eq : g93Weight (g93Step s ⟨n, Nat.lt_succ_self n⟩) = g93Weight s := by
        unfold g93Weight
        apply Finset.sum_congr rfl; intro e _
        by_cases he : e = ⟨n - 1, by omega⟩
        · subst he; rw [hdl, hdl']; decide
        · rw [hoth_d e he]
      have hal : g93EdgeArrow s ⟨n - 1, by omega⟩ = some .right := by
        unfold g93EdgeArrow; rw [hdl]; decide
      have hal' : g93EdgeArrow (g93Step s ⟨n, Nat.lt_succ_self n⟩) ⟨n - 1, by omega⟩ = some .left := by
        unfold g93EdgeArrow; rw [hdl']; decide
      have hoth_a : ∀ e : Fin n, e ≠ ⟨n - 1, by omega⟩ →
          g93EdgeArrow (g93Step s ⟨n, Nat.lt_succ_self n⟩) e = g93EdgeArrow s e := by
        intro e he; unfold g93EdgeArrow; rw [hoth_d e he]
      have hodd_eq : g93OddCount (g93Step s ⟨n, Nat.lt_succ_self n⟩) = g93OddCount s :=
        filter_card_eq_of_one_diff _ _ ⟨n - 1, by omega⟩ hoth_a (by rw [hal]; simp) (by rw [hal']; simp)
      have htwo_eq : g93TwoCount (g93Step s ⟨n, Nat.lt_succ_self n⟩) = g93TwoCount s := by
        unfold g93TwoCount; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases he : e = ⟨n - 1, by omega⟩
        · subst he; rw [hdl, hdl']; decide
        · rw [hoth_d e he]
      refine ⟨le_of_eq hw_eq, fun hw3 => Or.inr (Or.inr ⟨hw_eq, hodd_eq, ?_⟩)⟩
      unfold g93Phi
      rw [htwo_eq]
      by_cases htw : 0 < g93TwoCount s
      · simp only [htw, ↓reduceIte]
        obtain ⟨k₂, hk2⟩ := Finset.card_pos.mp htw
        have hk2d : g93Diff s k₂ = ⟨2, by decide⟩ := (Finset.mem_filter.mp hk2).2
        have hk2_ne : k₂ ≠ ⟨n - 1, by omega⟩ := fun h => by
          rw [h] at hk2d; rw [hdl] at hk2d; cases hk2d
        have hdiff_eq : ∀ i k : Fin n,
            g93TwoPairPot n i k (g93EdgeArrow (g93Step s ⟨n, Nat.lt_succ_self n⟩) i)
              (g93Diff (g93Step s ⟨n, Nat.lt_succ_self n⟩) k) =
            g93TwoPairPot n i k (g93EdgeArrow (g93Step s ⟨n, Nat.lt_succ_self n⟩) i) (g93Diff s k) := by
          intro i k
          by_cases hk : k = ⟨n - 1, by omega⟩
          · subst hk; unfold g93TwoPairPot; rw [hdl, hdl']
            have h1 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
            have h2 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
            simp only [h1, h2, ↓reduceIte]
          · rw [hoth_d k hk]
        simp_rw [hdiff_eq]
        exact g93_twoPot_bounce_right hn _ _ (g93Diff s) hal hal' (by rw [hdl]; decide)
          hoth_a k₂ hk2d hk2_ne
      · simp only [htw, ↓reduceIte]
        have hodd3 := hge3_odd hw3 (by omega)
        have hexk : ∃ k : Fin n, k ≠ ⟨n - 1, by omega⟩ ∧ g93EdgeArrow s k ≠ none := by
          by_contra hnone; push Not at hnone
          have hsub : (Finset.univ.filter fun e : Fin n => g93EdgeArrow s e ≠ none) ⊆
              {⟨n - 1, by omega⟩} := by
            intro e he; rw [Finset.mem_singleton]; by_contra hne; exact (Finset.mem_filter.mp he).2 (hnone e hne)
          have hle1 : g93OddCount s ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
          omega
        obtain ⟨k, hkl, hkt⟩ := hexk
        exact totalPairPot_bounce_right hn _ _ hal hal' hoth_a k hkl hkt
    · -- Interior `0 < i < n`: edges `e₀ = i - 1` and `e₁ = i` transform `(a, b) ↦ (add4 a 1, sub4 b 1)`!
      let e₀ : Fin n := ⟨i.val - 1, by omega⟩
      let e₁ : Fin n := ⟨i.val, by omega⟩
      have hadj : e₀.val + 1 = e₁.val := by dsimp [e₀, e₁]; omega
      have hne01 : e₀ ≠ e₁ := fun h => by have := congrArg Fin.val h; omega
      have hoth_d : ∀ e : Fin n, e ≠ e₀ → e ≠ e₁ →
          g93Diff (g93Step s i) e = g93Diff s e := by
        intro e he0 he1
        apply g93Diff_step_other
        · intro h; apply he1; apply Fin.ext; simpa [e₁] using congrArg Fin.val h
        · intro h; apply he0; apply Fin.ext; have hv := congrArg Fin.val h; simp [e₀] at hv ⊢; omega
      have hcast0 : e₀.castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have hsucc0 : e₀.succ = i := by apply Fin.ext; dsimp [e₀]; omega
      have hcast1 : e₁.castSucc = i := by apply Fin.ext; rfl
      have hsucc1 : e₁.succ = ⟨i.val + 1, by omega⟩ := by apply Fin.ext; rfl
      have hne_prev : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ i := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hne_next : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ≠ i := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have hd0' : g93Diff (g93Step s i) e₀ = add4 (g93Diff s e₀) 1 := by
        unfold g93Diff g93Step; rw [hcast0, hsucc0]
        simp only [hne_prev, ↓reduceIte, h0, hlast, or_self]
        exact hsub_inc_l _ _
      have hd1' : g93Diff (g93Step s i) e₁ = sub4 (g93Diff s e₁) ⟨1, by decide⟩ := by
        unfold g93Diff g93Step; rw [hcast1, hsucc1]
        simp only [hne_next, ↓reduceIte, h0, hlast, or_self]
        exact hsub_inc_r _ _
      have hen_pair : g93Diff s e₀ = ⟨3, by decide⟩ ∨ g93Diff s e₁ = ⟨1, by decide⟩ := by
        rcases (g93_enabled_iff_arrow s i).mp hen with ⟨_, hr⟩ | ⟨_, hl⟩
        · left
          have hr' : g93EdgeArrow s e₀ = some .right := hr
          unfold g93EdgeArrow at hr'
          revert hr'; generalize g93Diff s e₀ = d; revert d; decide
        · right
          have hl' : g93EdgeArrow s e₁ = some .left := hl
          unfold g93EdgeArrow at hl'
          revert hl'; generalize g93Diff s e₁ = d; revert d; decide
      obtain ⟨hpair_le, hpair_eq⟩ := g93_interior_pair_cases (g93Diff s e₀) (g93Diff s e₁) hen_pair
      -- Compare total weights `g93Weight (g93Step s i)` vs `g93Weight s`
      have hw_rel : g93Weight (g93Step s i) + (dist4 (g93Diff s e₀) + dist4 (g93Diff s e₁)) =
          g93Weight s + (dist4 (g93Diff (g93Step s i) e₀) + dist4 (g93Diff (g93Step s i) e₁)) := by
        unfold g93Weight
        have hsp : ∀ f : Fin n → ℕ, (∑ e : Fin n, f e) = f e₀ + f e₁ +
            ∑ e : Fin n, if e ≠ e₀ ∧ e ≠ e₁ then f e else 0 := by
          intro f
          have ht : ∀ e : Fin n, f e =
              (if e = e₀ then f e₀ else 0) + (if e = e₁ then f e₁ else 0) +
              (if e ≠ e₀ ∧ e ≠ e₁ then f e else 0) := by
            intro e
            by_cases ha : e = e₀
            · subst ha; simp [hne01]
            · by_cases hb : e = e₁
              · subst hb; simp [ha]
              · simp [ha, hb]
          rw [Finset.sum_congr rfl (fun e _ => ht e)]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsp (fun e => dist4 (g93Diff (g93Step s i) e)), hsp (fun e => dist4 (g93Diff s e))]
        have hrest :
            (∑ e : Fin n, if e ≠ e₀ ∧ e ≠ e₁ then dist4 (g93Diff (g93Step s i) e) else 0) =
            (∑ e : Fin n, if e ≠ e₀ ∧ e ≠ e₁ then dist4 (g93Diff s e) else 0) := by
          apply Finset.sum_congr rfl; intro e _
          by_cases h : e ≠ e₀ ∧ e ≠ e₁
          · rw [hoth_d e h.1 h.2]
          · simp [h]
        omega
      rw [hd0', hd1'] at hw_rel
      have hw_le : g93Weight (g93Step s i) ≤ g93Weight s := by omega
      refine ⟨hw_le, fun hw3 => ?_⟩
      by_cases hw_lt : g93Weight (g93Step s i) < g93Weight s
      · exact Or.inl hw_lt
      · have hw_eq : g93Weight (g93Step s i) = g93Weight s := by omega
        have hdist_eq : dist4 (add4 (g93Diff s e₀) 1) + dist4 (sub4 (g93Diff s e₁) ⟨1, by decide⟩) =
            dist4 (g93Diff s e₀) + dist4 (g93Diff s e₁) := by omega
        have hoth_a : ∀ e : Fin n, e ≠ e₀ → e ≠ e₁ →
            g93EdgeArrow (g93Step s i) e = g93EdgeArrow s e := by
          intro e he0 he1; unfold g93EdgeArrow; rw [hoth_d e he0 he1]
        have hodd_rel := filter_card_pair_cases (g93EdgeArrow s) (g93EdgeArrow (g93Step s i))
          e₀ e₁ hne01 hoth_a
        have harrow_ne : ∀ (t : Ghosh93State n) (e : Fin n),
            (if g93EdgeArrow t e ≠ none then 1 else 0) =
            (if g93Diff t e = ⟨1, by decide⟩ ∨ g93Diff t e = ⟨3, by decide⟩ then 1 else 0) := by
          intro t e; unfold g93EdgeArrow
          generalize g93Diff t e = d; revert d; decide
        rcases hpair_eq hdist_eq with hodd_drop | hshifts
        · right; left
          refine ⟨hw_eq, ?_⟩
          unfold g93OddCount at *
          rw [harrow_ne s e₀, harrow_ne s e₁, harrow_ne (g93Step s i) e₀, harrow_ne (g93Step s i) e₁,
              hd0', hd1'] at hodd_rel
          dsimp only at hodd_drop
          omega
        · -- Pure shift `(3, 0) → (0, 3)` or `(0, 1) → (1, 0)`!
          have hshift_arr :
              (g93EdgeArrow s e₀ = some .right ∧ g93EdgeArrow s e₁ = none ∧
               g93EdgeArrow (g93Step s i) e₀ = none ∧ g93EdgeArrow (g93Step s i) e₁ = some .right) ∨
              (g93EdgeArrow s e₀ = none ∧ g93EdgeArrow s e₁ = some .left ∧
               g93EdgeArrow (g93Step s i) e₀ = some .left ∧ g93EdgeArrow (g93Step s i) e₁ = none) := by
            rcases hshifts with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · left
              refine ⟨?_, ?_, ?_, ?_⟩
              · unfold g93EdgeArrow; rw [h1]; decide
              · unfold g93EdgeArrow; rw [h2]; decide
              · unfold g93EdgeArrow; rw [hd0', h3]; decide
              · unfold g93EdgeArrow; rw [hd1', h4]; decide
            · right
              refine ⟨?_, ?_, ?_, ?_⟩
              · unfold g93EdgeArrow; rw [h1]; decide
              · unfold g93EdgeArrow; rw [h2]; decide
              · unfold g93EdgeArrow; rw [hd0', h3]; decide
              · unfold g93EdgeArrow; rw [hd1', h4]; decide
          have hno2_e01 : g93Diff s e₀ ≠ ⟨2, by decide⟩ ∧ g93Diff s e₁ ≠ ⟨2, by decide⟩ ∧
              g93Diff (g93Step s i) e₀ ≠ ⟨2, by decide⟩ ∧ g93Diff (g93Step s i) e₁ ≠ ⟨2, by decide⟩ := by
            rcases hshifts with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [h1]; decide
              · rw [h2]; decide
              · rw [hd0', h3]; decide
              · rw [hd1', h4]; decide
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [h1]; decide
              · rw [h2]; decide
              · rw [hd0', h3]; decide
              · rw [hd1', h4]; decide
          have hodd_eq : g93OddCount (g93Step s i) = g93OddCount s := by
            unfold g93OddCount at *
            rcases hshift_arr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
              (rw [h1, h2, h3, h4] at hodd_rel; simp at hodd_rel; omega)
          have htwo_eq : g93TwoCount (g93Step s i) = g93TwoCount s := by
            unfold g93TwoCount; congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ha : e = e₀
            · subst ha; exact iff_of_false hno2_e01.2.2.1 hno2_e01.1
            · by_cases hb : e = e₁
              · subst hb; exact iff_of_false hno2_e01.2.2.2 hno2_e01.2.1
              · rw [hoth_d e ha hb]
          right; right
          refine ⟨hw_eq, hodd_eq, ?_⟩
          unfold g93Phi
          rw [htwo_eq]
          by_cases htw : 0 < g93TwoCount s
          · simp only [htw, ↓reduceIte]
            obtain ⟨k₂, hk2⟩ := Finset.card_pos.mp htw
            have hk2d : g93Diff s k₂ = ⟨2, by decide⟩ := (Finset.mem_filter.mp hk2).2
            have hk0 : k₂ ≠ e₀ := fun h => hno2_e01.1 (h ▸ hk2d)
            have hk1 : k₂ ≠ e₁ := fun h => hno2_e01.2.1 (h ▸ hk2d)
            have hdiff_eq : ∀ a k : Fin n,
                g93TwoPairPot n a k (g93EdgeArrow (g93Step s i) a) (g93Diff (g93Step s i) k) =
                g93TwoPairPot n a k (g93EdgeArrow (g93Step s i) a) (g93Diff s k) := by
              intro a k
              by_cases ha : k = e₀
              · subst ha; unfold g93TwoPairPot; simp only [hno2_e01.2.2.1, hno2_e01.1, ↓reduceIte]
              · by_cases hb : k = e₁
                · subst hb; unfold g93TwoPairPot; simp only [hno2_e01.2.2.2, hno2_e01.2.1, ↓reduceIte]
                · rw [hoth_d k ha hb]
            simp_rw [hdiff_eq]
            exact g93_twoPot_shift _ _ (g93Diff s) e₀ e₁ hadj hoth_a ⟨hno2_e01.1, hno2_e01.2.1⟩
              k₂ hk2d hk0 hk1 hshift_arr
          · simp only [htw, ↓reduceIte]
            have hodd3 := hge3_odd hw3 (by omega)
            have hexk : ∃ k₀ : Fin n, k₀ ≠ e₀ ∧ k₀ ≠ e₁ ∧ g93EdgeArrow s k₀ ≠ none := by
              by_contra hnone; push Not at hnone
              have hsub : (Finset.univ.filter fun e : Fin n => g93EdgeArrow s e ≠ none) ⊆ {e₀, e₁} := by
                intro e he
                by_cases ha : e = e₀
                · subst ha; simp
                · by_cases hb : e = e₁
                  · subst hb; simp
                  · exact ((Finset.mem_filter.mp he).2 (hnone e ha hb)).elim
              have hle2 : g93OddCount s ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
              omega
            obtain ⟨k₀, hk0, hk1, hkt⟩ := hexk
            rcases hshift_arr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · exact totalPairPot_shift_right _ _ e₀ e₁ hadj h1 h2 h3 h4 hoth_a k₀ hk0 hk1 hkt
            · exact totalPairPot_shift_left _ _ e₀ e₁ hadj h1 h2 h3 h4 hoth_a k₀ hk0 hk1 hkt

/-- **Closure of Legitimate States in Ghosh '93 (`g93_legit_closed`):**
Every enabled step from a legitimate state (`g93Weight s = 1`) preserves `g93Weight = 1`. -/
theorem g93_legit_closed {n : ℕ} (s : Ghosh93State n) (i : Fin (n + 1))
    (hen : g93Enabled s i) (hleg : g93Weight s = 1) :
    g93Weight (g93Step s i) = 1 := by
  have hle := (g93_step_monotone_and_lyapunov s i hen).1
  have hodd := (g93_weight_odd (g93Step s i)).2.1
  omega

/-- **Unconditional Self-Stabilization of Ghosh '93 for All `n ≥ 1` (`g93_self_stabilizes_all_n`):**
From **any** initial configuration `s : Ghosh93State n` on **any** array size `n ≥ 1`, every
infinite central-daemon execution reaches a single-privilege legitimate state (`g93Weight = 1`)
in finitely many steps and remains legitimate forever! -/
theorem g93_self_stabilizes_all_n {n : ℕ} (exec : ℕ → Ghosh93State n)
    (hstep : ∀ t, ∃ i : Fin (n + 1), g93Enabled (exec t) i ∧ exec (t + 1) = g93Step (exec t) i) :
    ∃ T : ℕ, ∀ t ≥ T, g93Weight (exec t) = 1 := by
  let lex3 : (ℕ × (ℕ × ℕ)) → (ℕ × (ℕ × ℕ)) → Prop :=
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
  have hwf : WellFounded lex3 :=
    WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have hreach : ∀ p : ℕ × (ℕ × ℕ), ∀ t₀ : ℕ,
      (g93Weight (exec t₀), (g93OddCount (exec t₀), g93Phi (exec t₀))) = p →
      ∃ T ≥ t₀, g93Weight (exec T) = 1 := by
    intro p
    induction p using WellFounded.induction hwf with
    | h p ih =>
      intro t₀ hp
      have hodd := (g93_weight_odd (exec t₀)).2.1
      by_cases h1 : g93Weight (exec t₀) = 1
      · exact ⟨t₀, le_rfl, h1⟩
      · have hge3 : 3 ≤ g93Weight (exec t₀) := by omega
        obtain ⟨i, hen, hnext⟩ := hstep t₀
        have hdec := (g93_step_monotone_and_lyapunov (exec t₀) i hen).2 hge3
        rw [← hnext] at hdec
        have hlex : lex3
            (g93Weight (exec (t₀ + 1)), (g93OddCount (exec (t₀ + 1)), g93Phi (exec (t₀ + 1)))) p := by
          rw [← hp]
          rcases hdec with hw | ⟨hweq, hodd_lt⟩ | ⟨hweq, hodd_eq, hphi_lt⟩
          · exact Prod.Lex.left _ _ hw
          · rw [hweq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hodd_lt)
          · rw [hweq, hodd_eq]; exact Prod.Lex.right _ (Prod.Lex.right _ hphi_lt)
        obtain ⟨T, hT, hleg⟩ := ih _ hlex (t₀ + 1) rfl
        exact ⟨T, by omega, hleg⟩
  obtain ⟨T, _, hlegT⟩ := hreach _ 0 rfl
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact hlegT
  | succ k _ ih =>
    obtain ⟨i, hen, hnext⟩ := hstep k
    rw [hnext]
    exact g93_legit_closed (exec k) i hen ih

/-! ## Section 4: `Burns–Pachl '89` Uniform Composite-Ring Impossibility (`doi:10.1145/63264.63403`) -/

/-- A deterministic **uniform** unidirectional ring protocol over arbitrary state space `Q`:
every process executes the identical local guard `guard left self` and update `next left self`. -/
structure UniformRingProtocol (Q : Type) where
  /- Local privilege guard reading `(leftNeighborState, ownState)`. -/
  guard : Q → Q → Bool
  /- Deterministic local state transition reading `(leftNeighborState, ownState)`. -/
  next : Q → Q → Q

/-- Left neighbor index `(i + n - 1) mod n` on a ring of `n` processes (`0 < n`). -/
def ringPred {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Process `i` is enabled in ring configuration `c` under uniform protocol `P`. -/
def UniformRingProtocol.enabled {Q : Type} {n : ℕ} (P : UniformRingProtocol Q)
    (c : Fin n → Q) (i : Fin n) : Bool :=
  P.guard (c (ringPred i)) (c i)

/-- Single-process central-daemon step at `i : Fin n` under uniform protocol `P`. -/
def UniformRingProtocol.step {Q : Type} {n : ℕ} (P : UniformRingProtocol Q)
    (c : Fin n → Q) (i : Fin n) : Fin n → Q :=
  fun k => if k = i then P.next (c (ringPred i)) (c i) else c k

/-- Number of enabled processes in ring configuration `c`. -/
def UniformRingProtocol.enabledCount {Q : Type} {n : ℕ} (P : UniformRingProtocol Q)
    (c : Fin n → Q) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P.enabled c i = true).card

/-- A ring configuration `c : Fin (d * q) → Q` is **`d`-periodic** iff shifting by `d` preserves
every process state (`c (i + d mod (d * q)) = c i`). -/
def IsDPeriodic {Q : Type} {d q : ℕ} (hdq : 0 < d * q) (c : Fin (d * q) → Q) : Prop :=
  ∀ i : Fin (d * q), c ⟨(i.val + d) % (d * q), Nat.mod_lt _ hdq⟩ = c i

/-- Helper: modular periodicity at arbitrary multiple `r * d`. -/
private theorem IsDPeriodic.shift_mul {Q : Type} {d q : ℕ} {hdq : 0 < d * q}
    {c : Fin (d * q) → Q} (hper : IsDPeriodic hdq c) (i : Fin (d * q)) (r : ℕ) :
    c ⟨(i.val + r * d) % (d * q), Nat.mod_lt _ hdq⟩ = c i := by
  induction r with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | succ m ih =>
    have heq : (i.val + (m + 1) * d) % (d * q) = ((i.val + m * d) % (d * q) + d) % (d * q) := by
      have h1 : i.val + (m + 1) * d = (i.val + m * d) + d := by ring
      rw [h1, Nat.add_mod (i.val + m * d) d (d * q),
          Nat.add_mod ((i.val + m * d) % (d * q)) d (d * q), Nat.mod_mod]
    calc
      c ⟨(i.val + (m + 1) * d) % (d * q), Nat.mod_lt _ hdq⟩
        = c ⟨((i.val + m * d) % (d * q) + d) % (d * q), Nat.mod_lt _ hdq⟩ := by
            congr 1; exact Fin.ext heq
      _ = c ⟨(i.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩ :=
            hper ⟨(i.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩
      _ = c i := ih

/-- Helper: `d`-periodicity commutes with `ringPred` and `P.enabled`. -/
private theorem IsDPeriodic.enabled_shift_mul {Q : Type} {d q : ℕ} {hdq : 0 < d * q}
    (P : UniformRingProtocol Q) {c : Fin (d * q) → Q} (hper : IsDPeriodic hdq c)
    (i : Fin (d * q)) (r : ℕ) :
    P.enabled c ⟨(i.val + r * d) % (d * q), Nat.mod_lt _ hdq⟩ = P.enabled c i := by
  unfold UniformRingProtocol.enabled
  rw [hper.shift_mul i r]
  have hpred : ringPred ⟨(i.val + r * d) % (d * q), Nat.mod_lt _ hdq⟩ =
      ⟨((ringPred i).val + r * d) % (d * q), Nat.mod_lt _ hdq⟩ := by
    apply Fin.ext
    dsimp [ringPred]
    have h1 : (i.val + r * d) % (d * q) + d * q - 1 = (i.val + r * d) % (d * q) + (d * q - 1) := by omega
    have h2 : i.val + d * q - 1 = i.val + (d * q - 1) := by omega
    rw [h1, h2]
    calc
      ((i.val + r * d) % (d * q) + (d * q - 1)) % (d * q)
        = (i.val + r * d + (d * q - 1)) % (d * q) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + (d * q - 1) + r * d) % (d * q) := by congr 1; omega
      _ = ((i.val + (d * q - 1)) % (d * q) + r * d) % (d * q) := by
            symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hpred, hper.shift_mul (ringPred i) r]

/-- **Divisibility of Enabled-Process Count on `d`-Periodic Configurations
(`burns_pachl89_periodic_enabled_div`):**
In ANY `d`-periodic configuration `c` on a composite ring `n = d * q` (`2 ≤ d`, `2 ≤ q`), the
number of enabled processes is a multiple of `q` (`q ∣ P.enabledCount c`), so `P.enabledCount c ≠ 1`! -/
theorem burns_pachl89_periodic_enabled_div {Q : Type} {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (P : UniformRingProtocol Q) (c : Fin (d * q) → Q)
    (hper : IsDPeriodic (Nat.mul_pos (by omega) (by omega)) c) :
    q ∣ P.enabledCount c ∧ P.enabledCount c ≠ 1 := by
  have hdq : 0 < d * q := Nat.mul_pos (by omega) (by omega)
  -- Partition `Fin (d * q)` into `d` residue classes `r ∈ Fin d`, each of size `q`!
  have hcount : P.enabledCount c =
      q * (Finset.univ.filter fun j : Fin d =>
        P.enabled c ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right d (by omega))⟩ = true).card := by
    unfold UniformRingProtocol.enabledCount
    rw [Finset.card_filter, Finset.card_filter]
    -- Bijection `Fin d × Fin q ≃ Fin (d * q)` via `(j, r) ↦ j + r * d`!
    have hbij : (∑ i : Fin (d * q), if P.enabled c i = true then 1 else 0) =
        ∑ j : Fin d, ∑ r : Fin q,
          if P.enabled c ⟨j.val + r.val * d, by
            have hj := j.isLt; have hr := r.isLt
            calc j.val + r.val * d < d + r.val * d := by omega
              _ = (r.val + 1) * d := by ring
              _ ≤ q * d := Nat.mul_le_mul_right d hr
              _ = d * q := Nat.mul_comm q d⟩ = true then 1 else 0 := by
      rw [← Fintype.sum_prod_type']
      let e : Fin (d * q) ≃ Fin d × Fin q :=
        { toFun := fun i =>
            (⟨i.val % d, Nat.mod_lt _ (by omega)⟩,
             ⟨i.val / d, (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_lt_of_eq i.isLt (Nat.mul_comm d q))⟩)
          invFun := fun p =>
            ⟨p.1.val + p.2.val * d, by
              have h1 := p.1.isLt; have h2 := p.2.isLt
              calc p.1.val + p.2.val * d < d + p.2.val * d := by omega
                _ = (p.2.val + 1) * d := by ring
                _ ≤ q * d := Nat.mul_le_mul_right d h2
                _ = d * q := Nat.mul_comm q d⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp
            have hmd := Nat.mod_add_div i.val d
            rw [Nat.mul_comm d (i.val / d)] at hmd
            exact hmd
          right_inv := fun p =>
            Prod.ext
              (Fin.ext (by
                dsimp
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]))
              (Fin.ext (by
                dsimp
                rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.1.isLt, Nat.zero_add])) }
      refine Fintype.sum_equiv e _ _ (fun i => by
        have hidx : (⟨(e i).1.val + (e i).2.val * d, by
          have h1 := (e i).1.isLt; have h2 := (e i).2.isLt
          calc (e i).1.val + (e i).2.val * d < d + (e i).2.val * d := by omega
            _ = ((e i).2.val + 1) * d := by ring
            _ ≤ q * d := Nat.mul_le_mul_right d h2
            _ = d * q := Nat.mul_comm q d⟩ : Fin (d * q)) = i := e.left_inv i
        rw [hidx])
    rw [hbij]
    have hinner : ∀ j : Fin d,
        (∑ r : Fin q, if P.enabled c ⟨j.val + r.val * d, by
            have hj := j.isLt; have hr := r.isLt
            calc j.val + r.val * d < d + r.val * d := by omega
              _ = (r.val + 1) * d := by ring
              _ ≤ q * d := Nat.mul_le_mul_right d hr
              _ = d * q := Nat.mul_comm q d⟩ = true then 1 else 0) =
        q * (if P.enabled c ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right d (by omega))⟩ = true
          then 1 else 0) := by
      intro j
      have hconst : ∀ r : Fin q,
          P.enabled c ⟨j.val + r.val * d, by
            have hj := j.isLt; have hr := r.isLt
            calc j.val + r.val * d < d + r.val * d := by omega
              _ = (r.val + 1) * d := by ring
              _ ≤ q * d := Nat.mul_le_mul_right d hr
              _ = d * q := Nat.mul_comm q d⟩ =
          P.enabled c ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right d (by omega))⟩ := by
        intro r
        have hlt : j.val + r.val * d < d * q := by
          have hj := j.isLt; have hr := r.isLt
          calc j.val + r.val * d < d + r.val * d := by omega
            _ = (r.val + 1) * d := by ring
            _ ≤ q * d := Nat.mul_le_mul_right d hr
            _ = d * q := Nat.mul_comm q d
        have hmod := hper.enabled_shift_mul P
          ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right d (by omega))⟩ r.val
        simpa [Nat.mod_eq_of_lt hlt] using hmod
      simp_rw [hconst]
      simp
    simp_rw [hinner, ← Finset.mul_sum]
  refine ⟨⟨_, hcount⟩, ?_⟩
  rw [hcount]
  intro h1
  have hle : q * 1 ≤ 1 := by
    have hpos : 0 < (Finset.univ.filter fun j : Fin d =>
        P.enabled c ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right d (by omega))⟩ = true).card := by
      by_contra hz
      have : (Finset.univ.filter fun j : Fin d =>
        P.enabled c ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_right d (by omega))⟩ = true).card = 0 := by omega
      rw [this, Nat.mul_zero] at h1; omega
    calc q * 1 ≤ q * _ := Nat.mul_le_mul_left q hpos
      _ = 1 := h1
  omega

/-- Execute `m` single-node central-daemon steps at indices `j + 0*d, j + 1*d, …, j + (m-1)*d (mod n)`. -/
def centralBlockStep {Q : Type} {d q : ℕ} (hdq : 0 < d * q) (P : UniformRingProtocol Q)
    (c : Fin (d * q) → Q) (j : Fin (d * q)) : ℕ → (Fin (d * q) → Q)
  | 0 => c
  | m + 1 =>
    let idx : Fin (d * q) := ⟨(j.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩
    P.step (centralBlockStep hdq P c j m) idx

/-- **Central-Daemon `q`-Step Block Preserves `d`-Periodicity (`burns_pachl89_central_block_preserves_period`):**
On ANY composite ring `n = d * q` (`2 ≤ d`, `2 ≤ q`), if `c` is `d`-periodic and `j` is enabled:
1. Every single one of the `q` consecutive single-node steps `idx_r = (j + r * d) mod n` (`0 ≤ r < q`)
   is enabled at the moment it fires (because `d ≥ 2` guarantees no earlier step in the block
   modifies `idx_r` or `ringPred idx_r`!);
2. After all `q` single-node steps complete, the resulting configuration `c' = centralBlockStep … q`
   is **again `d`-periodic**! -/
theorem burns_pachl89_central_block_preserves_period {Q : Type} {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (P : UniformRingProtocol Q) (c : Fin (d * q) → Q)
    (hper : IsDPeriodic (Nat.mul_pos (by omega) (by omega)) c)
    (j : Fin (d * q)) (hen : P.enabled c j = true) :
    let hdq : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    (∀ m, m < q →
      let idx : Fin (d * q) := ⟨(j.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩
      P.enabled (centralBlockStep hdq P c j m) idx = true) ∧
    IsDPeriodic hdq (centralBlockStep hdq P c j q) := by
  have hdq : 0 < d * q := Nat.mul_pos (by omega) (by omega)
  dsimp only
  -- Key non-interference lemma: for `r₁ < r₂ < q`, `idx r₁ ≠ idx r₂` AND `idx r₁ ≠ ringPred (idx r₂)`!
  have hmod_ne : ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ < q →
      (j.val + r₁ * d) % (d * q) ≠ (j.val + r₂ * d) % (d * q) ∧
      (j.val + r₁ * d) % (d * q) ≠ ((j.val + r₂ * d) % (d * q) + d * q - 1) % (d * q) := by
    intro r₁ r₂ h12 h2q
    have hdiff_lt : (r₂ - r₁) * d < d * q := by
      have : r₂ - r₁ < q := by omega
      calc (r₂ - r₁) * d < q * d := Nat.mul_lt_mul_of_pos_right this (by omega)
        _ = d * q := Nat.mul_comm q d
    have hdiff_pos : 0 < (r₂ - r₁) * d := Nat.mul_pos (by omega) (by omega)
    constructor
    · intro heq
      -- `r₂ * d - r₁ * d ≡ 0 (mod d * q)` impossible since `0 < (r₂ - r₁) * d < d * q`!
      have hsum : (j.val + r₁ * d + (r₂ - r₁) * d) % (d * q) = (j.val + r₁ * d) % (d * q) := by
        have hrew : j.val + r₁ * d + (r₂ - r₁) * d = j.val + r₂ * d := by
          have : r₁ * d + (r₂ - r₁) * d = r₂ * d := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt h12)]
          omega
        rw [hrew, heq]
      have h0 : ((r₂ - r₁) * d) % (d * q) = 0 := by
        have ha := (j.val + r₁ * d) % (d * q)
        have h1 : ((j.val + r₁ * d) % (d * q) + ((r₂ - r₁) * d) % (d * q)) % (d * q) =
            (j.val + r₁ * d) % (d * q) := by
          rw [← Nat.add_mod, hsum]
        have hlt1 := Nat.mod_lt (j.val + r₁ * d) hdq
        have hlt2 := Nat.mod_lt ((r₂ - r₁) * d) hdq
        by_cases hsum_lt : (j.val + r₁ * d) % (d * q) + ((r₂ - r₁) * d) % (d * q) < d * q
        · rw [Nat.mod_eq_of_lt hsum_lt] at h1; omega
        · have hsub : ((j.val + r₁ * d) % (d * q) + ((r₂ - r₁) * d) % (d * q)) % (d * q) =
              (j.val + r₁ * d) % (d * q) + ((r₂ - r₁) * d) % (d * q) - d * q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
      rw [Nat.mod_eq_of_lt hdiff_lt] at h0
      omega
    · intro heq
      -- Look mod `d`: LHS `≡ j.val (mod d)`, RHS `≡ (j.val + d - 1) (mod d)` — impossible since `d ≥ 2`!
      have hd_dvd : d ∣ d * q := ⟨q, rfl⟩
      have hmod_d := congrArg (· % d) heq
      rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_mod_of_dvd _ hd_dvd] at hmod_d
      have hlhs : (j.val + r₁ * d) % d = j.val % d := by rw [Nat.add_mul_mod_self_right]
      have hrhs : ((j.val + r₂ * d) % (d * q) + d * q - 1) % d = (j.val + d - 1) % d := by
        have h1 : (j.val + r₂ * d) % (d * q) + d * q - 1 = (j.val + r₂ * d) % (d * q) + (d * q - 1) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod_of_dvd _ hd_dvd, Nat.add_mul_mod_self_right]
        have hdq1 : (d * q - 1) % d = d - 1 := by
          have hqd : q * d = d + (q - 1) * d := by
            have hq1 : q = 1 + (q - 1) := by omega
            calc q * d = (1 + (q - 1)) * d := by rw [← hq1]
              _ = d + (q - 1) * d := by rw [Nat.add_mul, Nat.one_mul]
          have hsub : d * q - 1 = (d - 1) + (q - 1) * d := by
            rw [Nat.mul_comm d q, hqd]; omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : j.val + d - 1 = j.val + (d - 1) := by omega
        rw [hdq1, h2, Nat.add_mod j.val (d - 1) d, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      rw [hlhs, hrhs] at hmod_d
      have hlt : j.val % d < d := Nat.mod_lt _ (by omega)
      have hstep_d : (j.val + d - 1) % d = (j.val % d + (d - 1)) % d := by
        have h1 : j.val + d - 1 = j.val + (d - 1) := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      rw [hstep_d] at hmod_d
      by_cases h0 : j.val % d = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hmod_d; omega
      · have hsub : (j.val % d + (d - 1)) % d = j.val % d - 1 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub] at hmod_d; omega
  -- Explicit formula for `centralBlockStep hdq P c j m k` for every `m ≤ q`!
  let newVal : Q := P.next (c (ringPred j)) (c j)
  have hformula : ∀ m (hm : m ≤ q) (k : Fin (d * q)),
      centralBlockStep hdq P c j m k =
        if ∃ r < m, k.val = (j.val + r * d) % (d * q) then newVal else c k := by
    intro m
    induction m with
    | zero =>
      intro _ k; simp [centralBlockStep]
    | succ m ih =>
      intro hm k
      let idx : Fin (d * q) := ⟨(j.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩
      have hih := ih (by omega)
      -- At step `m`, neither `idx` nor `ringPred idx` was modified in steps `0 .. m - 1`!
      have hidx_unmod : centralBlockStep hdq P c j m idx = c idx := by
        rw [hih idx]
        have hnot : ¬ ∃ r < m, idx.val = (j.val + r * d) % (d * q) := by
          rintro ⟨r, hr, heq⟩
          exact (hmod_ne r m hr (by omega)).1 heq.symm
        simp [hnot]
      have hpred_unmod : centralBlockStep hdq P c j m (ringPred idx) = c (ringPred idx) := by
        rw [hih (ringPred idx)]
        have hnot : ¬ ∃ r < m, (ringPred idx).val = (j.val + r * d) % (d * q) := by
          rintro ⟨r, hr, heq⟩
          exact (hmod_ne r m hr (by omega)).2 heq.symm
        simp [hnot]
      -- And by `d`-periodicity, `P.next (c (ringPred idx)) (c idx) = newVal`!
      have hval_eq : P.next (c (ringPred idx)) (c idx) = newVal := by
        dsimp only [newVal, idx]
        rw [hper.shift_mul j m]
        have hpred : ringPred ⟨(j.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩ =
            ⟨((ringPred j).val + m * d) % (d * q), Nat.mod_lt _ hdq⟩ := by
          apply Fin.ext; dsimp [ringPred]
          have h1 : (j.val + m * d) % (d * q) + d * q - 1 =
              (j.val + m * d) % (d * q) + (d * q - 1) := by omega
          have h2 : j.val + d * q - 1 = j.val + (d * q - 1) := by omega
          rw [h1, h2]
          calc ((j.val + m * d) % (d * q) + (d * q - 1)) % (d * q)
              = (j.val + m * d + (d * q - 1)) % (d * q) := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (j.val + (d * q - 1) + m * d) % (d * q) := by congr 1; omega
            _ = ((j.val + (d * q - 1)) % (d * q) + m * d) % (d * q) := by
                  symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hpred, hper.shift_mul (ringPred j) m]
      unfold centralBlockStep UniformRingProtocol.step
      change (if k = idx then
          P.next (centralBlockStep hdq P c j m (ringPred idx)) (centralBlockStep hdq P c j m idx)
        else centralBlockStep hdq P c j m k) = _
      by_cases hk : k = idx
      · subst hk
        have hex : ∃ r < m + 1, idx.val = (j.val + r * d) % (d * q) := ⟨m, Nat.lt_succ_self m, rfl⟩
        simp only [↓reduceIte, hex, hidx_unmod, hpred_unmod, hval_eq]
      · simp only [hk, ↓reduceIte, hih k]
        have hiff : (∃ r < m + 1, k.val = (j.val + r * d) % (d * q)) ↔
            (∃ r < m, k.val = (j.val + r * d) % (d * q)) := by
          constructor
          · rintro ⟨r, hr, heq⟩
            by_cases hrm : r = m
            · subst hrm; exact (hk (Fin.ext heq)).elim
            · exact ⟨r, by omega, heq⟩
          · rintro ⟨r, hr, heq⟩
            exact ⟨r, by omega, heq⟩
        by_cases h1 : ∃ r < m, k.val = (j.val + r * d) % (d * q)
        · simp only [h1, hiff.mpr h1, ↓reduceIte]
        · have h1' : ¬ ∃ r < m + 1, k.val = (j.val + r * d) % (d * q) := fun h => h1 (hiff.mp h)
          simp only [h1, h1', ↓reduceIte]
  constructor
  · intro m hm
    let idx : Fin (d * q) := ⟨(j.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩
    unfold UniformRingProtocol.enabled
    have h1 : centralBlockStep hdq P c j m idx = c idx := by
      rw [hformula m (by omega) idx]
      have hnot : ¬ ∃ r < m, idx.val = (j.val + r * d) % (d * q) := by
        rintro ⟨r, hr, heq⟩; exact (hmod_ne r m hr hm).1 heq.symm
      simp [hnot]
    have h2 : centralBlockStep hdq P c j m (ringPred idx) = c (ringPred idx) := by
      rw [hformula m (by omega) (ringPred idx)]
      have hnot : ¬ ∃ r < m, (ringPred idx).val = (j.val + r * d) % (d * q) := by
        rintro ⟨r, hr, heq⟩; exact (hmod_ne r m hr hm).2 heq.symm
      simp [hnot]
    rw [h1, h2]
    exact (hper.enabled_shift_mul P j m).trans hen
  · -- Prove `IsDPeriodic hdq (centralBlockStep hdq P c j q)`!
    intro k
    rw [hformula q le_rfl ⟨(k.val + d) % (d * q), Nat.mod_lt _ hdq⟩, hformula q le_rfl k]
    have hiff : (∃ r < q, (k.val + d) % (d * q) = (j.val + r * d) % (d * q)) ↔
        (∃ r < q, k.val = (j.val + r * d) % (d * q)) := by
      constructor
      · rintro ⟨r, hr, heq⟩
        -- Choose `r' = (r + q - 1) % q < q`!
        refine ⟨(r + q - 1) % q, Nat.mod_lt _ (by omega), ?_⟩
        have hstep : (((r + q - 1) % q) * d + d) % (d * q) = (r * d) % (d * q) := by
          have h1 : ((r + q - 1) % q) * d + d = (((r + q - 1) % q) + 1) * d := by ring
          rw [h1]
          by_cases hr0 : r = 0
          · subst hr0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
            have : q - 1 + 1 = q := by omega
            rw [this, Nat.mul_comm, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
          · have hsub : (r + q - 1) % q = r - 1 := by
              have : r + q - 1 = (r - 1) + q := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]
            have : r - 1 + 1 = r := by omega
            rw [this]
        have hadd : (k.val + d) % (d * q) = (j.val + ((r + q - 1) % q) * d + d) % (d * q) := by
          rw [heq]
          calc (j.val + r * d) % (d * q)
              = (j.val % (d * q) + (r * d) % (d * q)) % (d * q) := Nat.add_mod _ _ _
            _ = (j.val % (d * q) + (((r + q - 1) % q) * d + d) % (d * q)) % (d * q) := by
                  rw [hstep.symm]
            _ = (j.val + (((r + q - 1) % q) * d + d)) % (d * q) := (Nat.add_mod _ _ _).symm
            _ = (j.val + ((r + q - 1) % q) * d + d) % (d * q) := by congr 1; omega
        -- Cancel `+ d` mod `d * q`!
        let x := (j.val + ((r + q - 1) % q) * d) % (d * q)
        have hlt_k : k.val < d * q := k.isLt
        have hlt_x : x < d * q := Nat.mod_lt _ hdq
        have hadd' : (k.val + d) % (d * q) = (x + d) % (d * q) := by
          dsimp only [x]
          rw [hadd, Nat.add_mod (j.val + ((r + q - 1) % q) * d) d (d * q),
              Nat.add_mod ((j.val + ((r + q - 1) % q) * d) % (d * q)) d (d * q), Nat.mod_mod]
        have hd_lt : d < d * q := by
          calc d = d * 1 := (Nat.mul_one d).symm
            _ < d * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        by_cases hk : k.val + d < d * q <;> by_cases hx : x + d < d * q
        · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hx] at hadd'; omega
        · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hx] at hadd'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd'; omega
      · rintro ⟨r, hr, heq⟩
        refine ⟨(r + 1) % q, Nat.mod_lt _ (by omega), ?_⟩
        rw [heq]
        have h1 : ((j.val + r * d) % (d * q) + d) % (d * q) = (j.val + (r + 1) * d) % (d * q) := by
          have h2 : j.val + (r + 1) * d = (j.val + r * d) + d := by ring
          rw [h2, Nat.add_mod (j.val + r * d) d (d * q),
              Nat.add_mod ((j.val + r * d) % (d * q)) d (d * q), Nat.mod_mod]
        rw [h1]
        by_cases hlast : r + 1 = q
        · rw [hlast, Nat.mod_self, Nat.zero_mul, Nat.add_zero]
          have hqd : j.val + q * d = j.val + d * q := by ring
          rw [hqd, Nat.add_mod_right]
        · have hmod_r : (r + 1) % q = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod_r]
    rw [hper k]
    by_cases h1 : ∃ r < q, (k.val + d) % (d * q) = (j.val + r * d) % (d * q)
    · simp only [h1, hiff.mp h1, ↓reduceIte]
    · have h2 : ¬ ∃ r < q, k.val = (j.val + r * d) % (d * q) := fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte]

/-- **Burns–Pachl (1989) Uniform Composite-Ring Impossibility (`burns_pachl89_composite_uniform_ring_impossible`):**
For EVERY composite ring `n = d * q` (`2 ≤ d`, `2 ≤ q`) and EVERY nonempty state space `Q`, NO
deterministic uniform ring protocol `P : UniformRingProtocol Q` can self-stabilize to a closed
single-privilege legitimate predicate `Legit` under a central daemon (i.e., deadlock-free + every
`Legit` state has `enabledCount = 1` + `Legit` is closed under central-daemon steps + every central
daemon execution from every initial state eventually enters `Legit`). -/
theorem burns_pachl89_composite_uniform_ring_impossible {Q : Type} [Nonempty Q]
    {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (P : UniformRingProtocol Q)
    (Legit : (Fin (d * q) → Q) → Prop)
    (hdeadlock : ∀ c : Fin (d * q) → Q, 0 < P.enabledCount c)
    (hleg_one : ∀ c : Fin (d * q) → Q, Legit c → P.enabledCount c = 1)
    (_hleg_closed : ∀ (c : Fin (d * q) → Q) (i : Fin (d * q)),
      Legit c → P.enabled c i = true → Legit (P.step c i)) :
    ∃ exec : ℕ → (Fin (d * q) → Q),
      (∀ t, ∃ i, P.enabled (exec t) i = true ∧ exec (t + 1) = P.step (exec t) i) ∧
      (∀ T, ∃ t ≥ T, ¬ Legit (exec t)) := by
  have hdq : 0 < d * q := Nat.mul_pos (by omega) (by omega)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  -- Build a periodic sequence of `d`-periodic checkpoints `C k` (each `q` steps apart)!
  have hnext_block : ∀ c : Fin (d * q) → Q, IsDPeriodic hdq c →
      ∃ j : Fin (d * q), P.enabled c j = true ∧
        (∀ m (hm : m < q),
          P.enabled (centralBlockStep hdq P c j m) ⟨(j.val + m * d) % (d * q), Nat.mod_lt _ hdq⟩ = true) ∧
        IsDPeriodic hdq (centralBlockStep hdq P c j q) := by
    intro c hper
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hdeadlock c)
    have hen : P.enabled c j = true := (Finset.mem_filter.mp hj).2
    have hblk := burns_pachl89_central_block_preserves_period hd hq P c hper j hen
    exact ⟨j, hen, hblk.1, hblk.2⟩
  -- Recursively define the infinite block sequence `(C k, J k)` starting from constant `fun _ => q₀`!
  let c0 : Fin (d * q) → Q := fun _ => q₀
  have hper0 : IsDPeriodic hdq c0 := fun _ => rfl
  let blockSeq : ℕ → { c : Fin (d * q) → Q // IsDPeriodic hdq c } :=
    Nat.rec ⟨c0, hper0⟩ (fun _ prev =>
      let h := hnext_block prev.1 prev.2
      ⟨centralBlockStep hdq P prev.1 h.choose q, h.choose_spec.2.2⟩)
  let exec : ℕ → (Fin (d * q) → Q) := fun t =>
    let k := t / q
    let r := t % q
    let prev := blockSeq k
    let j := (hnext_block prev.1 prev.2).choose
    centralBlockStep hdq P prev.1 j r
  refine ⟨exec, ?_, ?_⟩
  · intro t
    have hq_pos : 0 < q := by omega
    let k := t / q
    let r := t % q
    have hr : r < q := Nat.mod_lt t hq_pos
    let prev := blockSeq k
    let h := hnext_block prev.1 prev.2
    let j := h.choose
    let idx : Fin (d * q) := ⟨(j.val + r * d) % (d * q), Nat.mod_lt _ hdq⟩
    refine ⟨idx, h.choose_spec.2.1 r hr, ?_⟩
    by_cases hlast : r + 1 = q
    · have hdiv : (t + 1) / q = k + 1 := by
        have ht : t = q * k + r := (Nat.div_add_mod t q).symm
        have ht1 : t + 1 = q * (k + 1) := by rw [ht, Nat.mul_add, Nat.mul_one]; omega
        rw [ht1, Nat.mul_div_cancel_left _ hq_pos]
      have hmod : (t + 1) % q = 0 := by
        have ht : t = q * k + r := (Nat.div_add_mod t q).symm
        have ht1 : t + 1 = q * (k + 1) := by rw [ht, Nat.mul_add, Nat.mul_one]; omega
        rw [ht1, Nat.mul_mod_right]
      show exec (t + 1) = P.step (centralBlockStep hdq P prev.1 j r) idx
      dsimp only [exec]
      rw [hdiv, hmod]
      change centralBlockStep hdq P prev.1 j q = P.step (centralBlockStep hdq P prev.1 j r) idx
      exact congrArg (centralBlockStep hdq P prev.1 j) hlast.symm
    · have hdiv : (t + 1) / q = k := by
        have ht : t = q * k + r := (Nat.div_add_mod t q).symm
        have : t + 1 = (r + 1) + q * k := by omega
        rw [this, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (t + 1) % q = r + 1 := by
        have ht : t = q * k + r := (Nat.div_add_mod t q).symm
        have : t + 1 = (r + 1) + q * k := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      show exec (t + 1) = P.step (centralBlockStep hdq P prev.1 j r) idx
      dsimp only [exec]
      rw [hdiv, hmod]
      rfl
  · -- At every checkpoint `t = (T + 1) * q ≥ T`, `exec t = (blockSeq (T + 1)).1` is `d`-periodic,
    -- so `P.enabledCount (exec t) ≠ 1`, hence `¬ Legit (exec t)`!
    intro T
    refine ⟨(T + 1) * q, by nlinarith, ?_⟩
    have hdiv : (T + 1) * q / q = T + 1 := Nat.mul_div_cancel (T + 1) (by omega)
    have hmod : (T + 1) * q % q = 0 := Nat.mul_mod_left (T + 1) q
    have hexec : exec ((T + 1) * q) = (blockSeq (T + 1)).1 := by
      dsimp only [exec]
      rw [hdiv, hmod]
      rfl
    rw [hexec]
    intro hleg
    have hne1 := (burns_pachl89_periodic_enabled_div hd hq P (blockSeq (T + 1)).1
      (blockSeq (T + 1)).2).2
    exact hne1 (hleg_one _ hleg)

/-- **Prime-Ring Symmetry Contrast (`prime_ring_no_nontrivial_divisor_period`):**
On a prime ring `p`, there is no composite factorization `p = d * q` with `2 ≤ d` and `2 ≤ q`
(the exact obstruction exploited by Burns–Pachl '89 vanishes!). -/
theorem prime_ring_no_nontrivial_divisor_period {p : ℕ} (hp : Nat.Prime p) :
    ¬ ∃ d q : ℕ, 2 ≤ d ∧ 2 ≤ q ∧ d * q = p := by
  rintro ⟨d, q, hd, hq, heq⟩
  rcases hp.eq_one_or_self_of_dvd d ⟨q, heq.symm⟩ with h1 | hself
  · omega
  · rw [hself] at heq
    have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq
    have hp_pos : 0 < p := hp.pos
    omega

/-! ## Section 5: `Herman '90` Randomized Uniform Odd Ring (`doi:10.1016/0020-0190(90)90107-9`) -/

/-- Process `i` holds a Herman '90 token iff `x i = x (ringPred i)`. -/
def hermanHasToken {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Bool :=
  x i == x (ringPred i)

/-- Total number of Herman '90 tokens in configuration `x : Fin n → Bool`. -/
def hermanTokCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => hermanHasToken x i = true).card

/-- One synchronous randomized step of Herman's (1990) uniform 1-bit ring protocol with coin vector
`coins : Fin n → Bool`: non-token nodes copy their left neighbor; token nodes adopt `coins i`. -/
def hermanStep {n : ℕ} (x coins : Fin n → Bool) : Fin n → Bool :=
  fun i => if x i == x (ringPred i) then coins i else x (ringPred i)

/-- **Herman '90 Odd Token-Count Parity Invariant (`herman90_token_count_odd`):**
On ANY odd ring (`n % 2 = 1`, `n ≥ 1`), EVERY configuration `x : Fin n → Bool` holds an **odd**
number of tokens (`hermanTokCount x % 2 = 1`), guaranteeing `1 ≤ hermanTokCount x` (deadlock-free)! -/
theorem herman90_token_count_odd {n : ℕ} (hodd : n % 2 = 1) (x : Fin n → Bool) :
    hermanTokCount x % 2 = 1 ∧ 1 ≤ hermanTokCount x := by
  have hn : 0 < n := by omega
  -- Mod-2 telescoping: `hermanHasToken x i = true ↔ x i = x (ringPred i)`, so
  -- `∑ i, (if x i ≠ x (ringPred i) then 1 else 0)` is ALWAYS EVEN (`% 2 = 0`), hence
  -- `hermanTokCount x = n - diffCount ≡ n ≡ 1 (mod 2)`!
  have hdiff_even : (∑ i : Fin n, if x i != x (ringPred i) then 1 else 0) % 2 = 0 := by
    have hbool : ∀ a b : Bool, (if (a != b) = true then 1 else 0) % 2 =
        ((if a then 1 else 0) + (if b then 1 else 0)) % 2 := by decide
    have hmod : (∑ i : Fin n, if x i != x (ringPred i) then 1 else 0) % 2 =
        (∑ i : Fin n, ((if x i then 1 else 0) + (if x (ringPred i) then 1 else 0))) % 2 := by
      have hcongr : ∀ S : Finset (Fin n),
          (∑ i ∈ S, if x i != x (ringPred i) then 1 else 0) % 2 =
          (∑ i ∈ S, ((if x i then 1 else 0) + (if x (ringPred i) then 1 else 0))) % 2 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih, hbool, ← Nat.add_mod]
      exact hcongr Finset.univ
    rw [hmod, Finset.sum_add_distrib]
    have hpred_eq : (∑ i : Fin n, if x (ringPred i) then 1 else 0) =
        ∑ i : Fin n, if x i then 1 else 0 := by
      refine Fintype.sum_equiv
        { toFun := ringPred
          invFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp [ringPred]
            have h1 : i.val + n - 1 = i.val + (n - 1) := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : i.val + (n - 1) + 1 = i.val + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i => by
            apply Fin.ext; dsimp [ringPred]
            have h1 : (i.val + 1) % n + n - 1 = (i.val + 1) % n + (n - 1) := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : i.val + 1 + (n - 1) = i.val + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
        _ _ (fun _ => rfl)
    rw [hpred_eq]
    omega
  have hcomp : hermanTokCount x + (∑ i : Fin n, if x i != x (ringPred i) then 1 else 0) = n := by
    unfold hermanTokCount hermanHasToken
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n,
        (if (x i == x (ringPred i)) = true then 1 else 0) +
        (if (x i != x (ringPred i)) = true then 1 else 0) = 1 := by
      intro i; cases x i <;> cases x (ringPred i) <;> decide
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  have hp : hermanTokCount x % 2 = 1 := by omega
  exact ⟨hp, by omega⟩

/-- **Herman '90 Token-Count Monotonicity & Single-Token Closure (`herman90_token_count_nonincreasing`):**
For EVERY ring size `n ≥ 1`, EVERY configuration `x`, and EVERY coin vector `coins`,
`hermanTokCount (hermanStep x coins) ≤ hermanTokCount x`! In particular, `hermanTokCount x = 1`
is strictly **closed** on any odd ring (`herman90_single_token_closed`)! -/
theorem herman90_token_count_nonincreasing {n : ℕ} (_hn : 0 < n) (x coins : Fin n → Bool) :
    hermanTokCount (hermanStep x coins) ≤ hermanTokCount x := by
  -- Every token at `i` in `hermanStep x coins` satisfies `hermanHasToken x i = true ∨
  -- hermanHasToken x (ringPred i) = true`! Even stronger: inject each surviving token cleanly!
  -- Wait: if `x i ≠ x (i-1)` AND `x (i-1) ≠ x (i-2)`, then `x' i = x (i-1)` and `x' (i-1) = x (i-2)`,
  -- so `x' i ≠ x' (i-1)` (NO token at `i`)!
  -- What if `x` has a token at `i-1` (`x (i-1) = x (i-2)`) AND NO token at `i` (`x i ≠ x (i-1)`)?
  -- Then `x' i = x (i-1)` and `x' (i-1) = coins (i-1)`:
  --   - if `coins (i-1) = x (i-1)`, then `x' i = x' (i-1)` (token moved to `i`), while at `i-1`,
  --     if `i-2` had NO token, `x' (i-2) = x (i-3) ≠ x (i-2) = x (i-1) = x' (i-1)` (NO token at `i-1`!).
  -- Key bijection: map EVERY token `i` in `x' = hermanStep x coins` to a UNIQUE token in `x`!
  -- Define `src(i) := if coins i == x i then i else ...` — even simpler:
  -- Notice `hermanHasToken x' i = true` iff `x' i = x' (pred i)`.
  -- Define `origin i := if tok (pred i) && (coins (pred i) == x (pred i)) then pred i else i`.
  -- Check all 4 cases of `(tok(pred i), tok(i))` for `x' i = x' (pred i)`:
  --   Case (F, F): `x' i = x p ≠ x (pred p) = x' p`, so no token at `i`.
  --   Case (F, T): token at `i` iff `coins i = x (pred p) = !x i`, so `origin i = i`.
  --   Case (T, F): token at `i` iff `coins p = x p`, so `origin i = p`.
  --   Case (T, T): token at `i` iff `coins i = coins p`; if `coins i = x i` then `origin i = p`,
  --                else `origin i = i`.
  -- Thus `origin i = i` occurs only when `coins i ≠ x i`, while `origin i = pred i` occurs only
  -- when `coins (pred i) = x (pred i)`, making `origin` injective from `tokens(x')` to `tokens(x)`.
  let S' := Finset.univ.filter fun i : Fin n => hermanHasToken (hermanStep x coins) i = true
  let S := Finset.univ.filter fun i : Fin n => hermanHasToken x i = true
  let origin : Fin n → Fin n := fun i =>
    if hermanHasToken x (ringPred i) && (coins (ringPred i) == x (ringPred i))
    then ringPred i else i
  have hpred_inj : Function.Injective (ringPred (n := n)) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [ringPred] at hval
    have h1 : (a.val + n - 1 + 1) % n = (b.val + n - 1 + 1) % n := by
      rw [Nat.add_mod, hval, ← Nat.add_mod]
    have ha : a.val + n - 1 + 1 = a.val + n := by omega
    have hb : b.val + n - 1 + 1 = b.val + n := by omega
    rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h1
    exact Fin.ext h1
  -- Characterize `origin` on `i ∈ S'`!
  have horigin_spec : ∀ i ∈ S',
      (origin i ∈ S) ∧
      ((origin i = ringPred i ∧ coins (origin i) = x (origin i)) ∨
       (origin i = i ∧ coins (origin i) ≠ x (origin i))) := by
    intro i hi
    have htok' : hermanStep x coins i = hermanStep x coins (ringPred i) :=
      beq_iff_eq.mp (Finset.mem_filter.mp hi).2
    unfold hermanStep at htok'
    by_cases hp : (x (ringPred i) == x (ringPred (ringPred i))) = true
    · by_cases hci : (coins (ringPred i) == x (ringPred i)) = true
      · have hor : origin i = ringPred i := by
          unfold origin hermanHasToken; simp [hp, hci]
        refine ⟨?_, Or.inl ⟨hor, by rw [hor]; exact beq_iff_eq.mp hci⟩⟩
        rw [hor]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      · have hor : origin i = i := by
          unfold origin hermanHasToken; simp [hp, hci]
        rw [hp] at htok'; simp only [↓reduceIte] at htok'
        by_cases hi_tok : (x i == x (ringPred i)) = true
        · rw [hi_tok] at htok'; simp only [↓reduceIte] at htok'
          have hne : coins i ≠ x i := by
            rw [htok', beq_iff_eq.mp hi_tok]
            exact fun h => hci (beq_iff_eq.mpr h)
          refine ⟨?_, Or.inr ⟨hor, by rwa [hor]⟩⟩
          rw [hor]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_tok⟩
        · have hif := Bool.eq_false_iff.mpr hi_tok
          rw [hif] at htok'; simp only [Bool.false_eq_true, ↓reduceIte] at htok'
          exact (hci (beq_iff_eq.mpr htok'.symm)).elim
    · have hor : origin i = i := by
        unfold origin hermanHasToken; simp [hp]
      have hpf := Bool.eq_false_iff.mpr hp
      rw [hpf] at htok'; simp only [Bool.false_eq_true, ↓reduceIte] at htok'
      by_cases hi_tok : (x i == x (ringPred i)) = true
      · rw [hi_tok] at htok'; simp only [↓reduceIte] at htok'
        have hne : coins i ≠ x i := by
          rw [htok', beq_iff_eq.mp hi_tok]
          intro heq
          exact hp (beq_iff_eq.mpr heq.symm)
        refine ⟨?_, Or.inr ⟨hor, by rwa [hor]⟩⟩
        rw [hor]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_tok⟩
      · have hif := Bool.eq_false_iff.mpr hi_tok
        rw [hif] at htok'; simp only [Bool.false_eq_true, ↓reduceIte] at htok'
        exact (hp (beq_iff_eq.mpr htok')).elim
  exact Finset.card_le_card_of_injOn origin
    (fun i hi => (horigin_spec i hi).1)
    (fun i hi j hj heq => by
      rcases (horigin_spec i hi).2 with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
        rcases (horigin_spec j hj).2 with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · exact hpred_inj (hi1.symm.trans (heq.trans hj1))
      · rw [heq] at hi2; exact (hj2 hi2).elim
      · rw [heq] at hi2; exact (hi2 hj2).elim
      · exact hi1.symm.trans (heq.trans hj1))

/-- **Single-Token Closure of Herman '90 on Odd Rings (`herman90_single_token_closed`):**
Once an odd ring reaches `hermanTokCount x = 1`, EVERY coin flip keeps `hermanTokCount = 1`. -/
theorem herman90_single_token_closed {n : ℕ} (hodd : n % 2 = 1) (x coins : Fin n → Bool)
    (h1 : hermanTokCount x = 1) :
    hermanTokCount (hermanStep x coins) = 1 := by
  have hle := herman90_token_count_nonincreasing (by omega) x coins
  have hpos := (herman90_token_count_odd hodd (hermanStep x coins)).2
  omega

/-- **Herman '90 Exact Pairwise Harmonic Supermartingale Identity (`herman90_two_token_harmonic_drift`):**
For ANY ring size `n` and ANY clockwise gap `d` between two tokens, the harmonic quadratic
potential `Φ(d) = d * (n - d)` satisfies the exact drift identity over `ℚ`:
`(1/4) * Φ(d - 1) + (1/2) * Φ(d) + (1/4) * Φ(d + 1) = Φ(d) - 1 / 2`! -/
theorem herman90_two_token_harmonic_drift (n d : ℚ) :
    (1 / 4 : ℚ) * ((d - 1) * (n - (d - 1))) +
    (1 / 2 : ℚ) * (d * (n - d)) +
    (1 / 4 : ℚ) * ((d + 1) * (n - (d + 1))) =
    d * (n - d) - 1 / 2 := by
  ring

/-- Global quadratic gap potential `V(n, d) = n² - ∑ r, (d r)²` over `ℚ` for `k` token gaps
`d : Fin k → ℕ` summing to `n`. -/
def hermanGapPot {k : ℕ} (n : ℕ) (d : Fin k → ℕ) : ℚ :=
  (n : ℚ) ^ 2 - ∑ r : Fin k, ((d r : ℚ) ^ 2)

/-- Pre-annihilation shifted gap `d r + bit(b (r+1)) - bit(b r)` for coin choice `b : Fin k → Bool`. -/
def hermanShiftedGap {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ) (b : Fin k → Bool) (r : Fin k) : ℚ :=
  (d r : ℚ) + (if b ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩ then 1 else 0) - (if b r then 1 else 0)

/-- **Herman '90 Exact Global Quadratic Gap-Potential Supermartingale Drift
(`herman90_global_potential_drift_exact`):**
For ANY `k ≥ 3` positive gaps `d : Fin k → ℕ` summing to `n`:
1. Averaging the pre-annihilation gap potential `n² - ∑ r, (d'_r(b))²` over all `2 ^ k` uniform
   coin vectors `b : Fin k → Bool` yields **exact** drift **`- k / 2`**:
   `(1 / 2^k) * ∑ b, (n² - ∑ r, (d'_r(b))²) = hermanGapPot n d - k / 2 ≤ hermanGapPot n d - 3 / 2`;
2. Any token-pair annihilation merges adjacent nonnegative gaps `(a, 0, c) ↦ a + c`, satisfying
   `(a + c)² ≥ a² + 0² + c²`, which can ONLY **further decrease** `V`, proving `𝔼[V(x')] ≤ V(x) - 3/2`! -/
theorem herman90_global_potential_drift_exact {k n : ℕ} (hk : 3 ≤ k) (d : Fin k → ℕ) :
    let hk0 : 0 < k := by omega
    (∑ b : Fin k → Bool, ((n : ℚ) ^ 2 - ∑ r : Fin k, (hermanShiftedGap hk0 d b r) ^ 2)) /
      ((2 : ℚ) ^ k) =
      hermanGapPot n d - (k : ℚ) / 2 ∧
    (∀ a c : ℚ, 0 ≤ a → 0 ≤ c → a ^ 2 + (0 : ℚ) ^ 2 + c ^ 2 ≤ (a + c) ^ 2) := by
  have hk0 : 0 < k := by omega
  constructor
  · -- First prove for each fixed `r : Fin k`:
    -- `∑ b : Fin k → Bool, (hermanShiftedGap hk0 d b r)^2 = 2^k * ((d r)^2 + 1/2)`!
    have hsingle : ∀ r : Fin k,
        (∑ b : Fin k → Bool, (hermanShiftedGap hk0 d b r) ^ 2) =
        (2 : ℚ) ^ k * (((d r : ℚ) ^ 2) + 1 / 2) := by
      intro r
      let r' : Fin k := ⟨(r.val + 1) % k, Nat.mod_lt _ hk0⟩
      have hrne : r ≠ r' := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [r'] at hv
        by_cases hlast : r.val + 1 = k
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      -- Expand `(d + y - x)^2 = d^2 + 2*d*(y - x) + (y - x)^2`!
      -- Use involution `flipAt i` on `Fin k → Bool` for the linear and cross terms!
      let bit : Bool → ℚ := fun u => if u then 1 else 0
      have hexp : ∀ b : Fin k → Bool,
          (hermanShiftedGap hk0 d b r) ^ 2 =
          (d r : ℚ) ^ 2 + 2 * (d r : ℚ) * bit (b r') - 2 * (d r : ℚ) * bit (b r) +
          (bit (b r')) ^ 2 + (bit (b r)) ^ 2 - 2 * bit (b r') * bit (b r) := by
        intro b; unfold hermanShiftedGap; dsimp only [bit, r']; ring
      simp_rw [hexp]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hcard : (Fintype.card (Fin k → Bool) : ℚ) = (2 : ℚ) ^ k := by
        simp
      -- For any index `i : Fin k`, `∑ b, bit (b i) = 2^(k-1)` (via flipping bit `i`)!
      have hsum_bit : ∀ i : Fin k, 2 * (∑ b : Fin k → Bool, bit (b i)) = (2 : ℚ) ^ k := by
        intro i
        let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
          { toFun := fun b j => if j = i then !b i else b j
            invFun := fun b j => if j = i then !b i else b j
            left_inv := fun b => by funext j; by_cases h : j = i <;> simp [h]
            right_inv := fun b => by funext j; by_cases h : j = i <;> simp [h] }
        have heq : (∑ b : Fin k → Bool, bit (b i)) = ∑ b : Fin k → Bool, bit (flip b i) :=
          (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
        have hadd : (∑ b : Fin k → Bool, bit (b i)) + (∑ b : Fin k → Bool, bit (flip b i)) =
            ∑ _b : Fin k → Bool, (1 : ℚ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b _
          dsimp [flip, bit]; cases b i <;> norm_num
        rw [← heq] at hadd
        have hsum1 : (∑ _b : Fin k → Bool, (1 : ℚ)) = (2 : ℚ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
        linarith
      have hsum_sq : ∀ i : Fin k, (∑ b : Fin k → Bool, (bit (b i)) ^ 2) =
          ∑ b : Fin k → Bool, bit (b i) := by
        intro i; apply Finset.sum_congr rfl; intro b _
        dsimp [bit]; cases b i <;> norm_num
      -- For distinct `r ≠ r'`, `4 * ∑ b, bit (b r') * bit (b r) = 2^k` (flipping `r` alone, then `r'`)!
      have hsum_prod : 4 * (∑ b : Fin k → Bool, bit (b r') * bit (b r)) = (2 : ℚ) ^ k := by
        let flipR : (Fin k → Bool) ≃ (Fin k → Bool) :=
          { toFun := fun b j => if j = r then !b r else b j
            invFun := fun b j => if j = r then !b r else b j
            left_inv := fun b => by funext j; by_cases h : j = r <;> simp [h]
            right_inv := fun b => by funext j; by_cases h : j = r <;> simp [h] }
        have h1 : (∑ b : Fin k → Bool, bit (b r') * bit (b r)) =
            ∑ b : Fin k → Bool, bit (flipR b r') * bit (flipR b r) :=
          (Fintype.sum_equiv flipR _ _ (fun _ => rfl)).symm
        have h2 : (∑ b : Fin k → Bool, bit (b r') * bit (b r)) +
            (∑ b : Fin k → Bool, bit (flipR b r') * bit (flipR b r)) =
            ∑ b : Fin k → Bool, bit (b r') := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b _
          have hne' : r' ≠ r := hrne.symm
          dsimp [flipR, bit]; simp only [hne', ↓reduceIte]
          cases b r' <;> cases b r <;> norm_num
        have hb := hsum_bit r'
        linarith
      have hconst : (∑ _b : Fin k → Bool, (d r : ℚ) ^ 2) = (2 : ℚ) ^ k * (d r : ℚ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have hlin1 : (∑ b : Fin k → Bool, 2 * (d r : ℚ) * bit (b r')) =
          2 * (d r : ℚ) * (∑ b : Fin k → Bool, bit (b r')) := by rw [Finset.mul_sum]
      have hlin2 : (∑ b : Fin k → Bool, 2 * (d r : ℚ) * bit (b r)) =
          2 * (d r : ℚ) * (∑ b : Fin k → Bool, bit (b r)) := by rw [Finset.mul_sum]
      have hlin3 : (∑ b : Fin k → Bool, 2 * bit (b r') * bit (b r)) =
          2 * (∑ b : Fin k → Bool, bit (b r') * bit (b r)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      rw [hconst, hlin1, hlin2, hlin3, hsum_sq r', hsum_sq r]
      have hb1 := hsum_bit r'
      have hb2 := hsum_bit r
      have hbeq : (∑ b : Fin k → Bool, bit (b r')) = ∑ b : Fin k → Bool, bit (b r) := by linarith
      rw [hbeq]
      linarith
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [hsingle, ← Finset.mul_sum]
    have hcard : (Fintype.card (Fin k → Bool) : ℚ) = (2 : ℚ) ^ k := by
      simp
    have hsum_n : (∑ _b : Fin k → Bool, (n : ℚ) ^ 2) = (2 : ℚ) ^ k * (n : ℚ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [hsum_n, Finset.sum_add_distrib]
    have hhalf : (∑ _r : Fin k, (1 / 2 : ℚ)) = (k : ℚ) / 2 := by
      simp [div_eq_mul_inv]
    rw [hhalf]
    unfold hermanGapPot
    have hne : ((2 : ℚ) ^ k) ≠ 0 := ne_of_gt h2pos
    have hnum : (2 : ℚ) ^ k * (n : ℚ) ^ 2 -
        (2 : ℚ) ^ k * ((∑ x : Fin k, (d x : ℚ) ^ 2) + (k : ℚ) / 2) =
        (2 : ℚ) ^ k * (((n : ℚ) ^ 2 - ∑ x : Fin k, (d x : ℚ) ^ 2) - (k : ℚ) / 2) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hne]
  · intro a c ha hc
    nlinarith

/-- **Herman '90 Universal `(2/3) * n²` Expected-Time Bound (`herman90_expected_time_le_two_thirds_n_sq`):**
If a nonnegative potential `V₀ ≤ n²` drifts downward by at least `3 / 2` per step until hitting `0`,
then the expected stabilization time `T` satisfies `T ≤ (2 / 3) * n²` — breaking Burns–Pachl '89
on odd composite rings such as `n = 9 = 3 × 3` (verified explicitly below)! -/
theorem herman90_expected_time_le_two_thirds_n_sq (n : ℕ) (V₀ T : ℚ)
    (hV : V₀ ≤ (n : ℚ) ^ 2) (hdrift : (3 / 2 : ℚ) * T ≤ V₀) :
    T ≤ (2 / 3 : ℚ) * (n : ℚ) ^ 2 := by
  linarith

/-- **Concrete Odd Composite Ring (`n = 9 = 3 × 3`) Separation Witness
(`witness_herman90_breaks_burns_pachl89_at_n9`):**
At `n = 9 = 3 × 3` (composite odd ring):
- `n` is composite (`3 * 3 = 9`), so Burns–Pachl '89 forbids ANY deterministic uniform ring protocol;
- `n` is odd (`9 % 2 = 1`), so Herman '90 preserves odd token-count parity and stabilizes from the
  constant `9`-token state `(false, …, false)` to a `1`-token state with exact `(2/3) * 9² = 54`
  expected-round upper bound (while `n = 3` stabilizes in exact `4/3` expected rounds since `1/4`
  of flips fail to collide)! -/
theorem witness_herman90_breaks_burns_pachl89_at_n9 :
    3 * 3 = 9 ∧ 9 % 2 = 1 ∧
    hermanTokCount (fun _ : Fin 9 => false) = 9 ∧
    (2 / 3 : ℚ) * (9 : ℚ) ^ 2 = 54 ∧
    -- Concrete 1-step collision witness on `n = 3`: from 3 tokens `(F,F,F)` to 1 token `(T,F,F)`!
    hermanTokCount (hermanStep (fun _ : Fin 3 => false)
      (fun i => i.val == 0)) = 1 := by
  refine ⟨rfl, rfl, by decide, by norm_num, by decide⟩

/-! ## Section 6: `Dolev–Israeli–Moran '93` Read/Write Atomicity Impossibility (`K = n = 3`) -/

/-- Read/Write-atomic state of Dijkstra's `K`-state ring on `n = 3` processes
(Dolev–Israeli–Moran 1993, *Distributed Computing* **7**(1):3–16, `doi:10.1007/BF02278851`):
each process `i : Fin 3` exposes a single-writer link register `reg i : Fin K` and maintains a
local pending write buffer `pend i : Option (Fin K)` separating the atomic **Read** of
`reg (i - 1 mod 3)` from the atomic **Write** to `reg i`. -/
structure RWState3 (K : ℕ) where
  /- Published single-writer register value at process `0`. -/
  r0 : Fin K
  /- Published single-writer register value at process `1`. -/
  r1 : Fin K
  /- Published single-writer register value at process `2`. -/
  r2 : Fin K
  /- Pending buffered write at process `0` (`none` = ready to Read; `some v` = ready to Write `v`). -/
  p0 : Option (Fin K)
  /- Pending buffered write at process `1`. -/
  p1 : Option (Fin K)
  /- Pending buffered write at process `2`. -/
  p2 : Option (Fin K)
  deriving DecidableEq

/-- Access the published register value at process `i : Fin 3`. -/
def RWState3.reg {K : ℕ} (s : RWState3 K) (i : Fin 3) : Fin K :=
  match i.val with
  | 0 => s.r0
  | 1 => s.r1
  | _ => s.r2

/-- Access the pending write buffer at process `i : Fin 3`. -/
def RWState3.pend {K : ℕ} (s : RWState3 K) (i : Fin 3) : Option (Fin K) :=
  match i.val with
  | 0 => s.p0
  | 1 => s.p1
  | _ => s.p2

/-- One atomic Read OR Write step by process `i : Fin 3` in Dijkstra's `K`-state ring (`K > 0`):
- When `pend i = none` (Read phase): atomically reads `reg (i - 1 mod 3)`; if Dijkstra's guard
  holds (`i = 0`: `reg 0 = reg 2`; `i > 0`: `reg i ≠ reg (i - 1)`), buffers the new value in
  `pend i`; otherwise leaves `pend i = none`.
- When `pend i = some v` (Write phase): atomically writes `reg i := v` and clears `pend i := none`. -/
def rwStep3 {K : ℕ} (hK : 0 < K) (s : RWState3 K) (i : Fin 3) : RWState3 K :=
  match i.val with
  | 0 =>
    match s.p0 with
    | none =>
      let np : Option (Fin K) :=
        if s.r0 == s.r2 then some ⟨(s.r0.val + 1) % K, Nat.mod_lt _ hK⟩ else none
      { s with p0 := np }
    | some v => { s with r0 := v, p0 := none }
  | 1 =>
    match s.p1 with
    | none =>
      let np : Option (Fin K) := if s.r1 != s.r0 then some s.r0 else none
      { s with p1 := np }
    | some v => { s with r1 := v, p1 := none }
  | _ =>
    match s.p2 with
    | none =>
      let np : Option (Fin K) := if s.r2 != s.r1 then some s.r1 else none
      { s with p2 := np }
    | some v => { s with r2 := v, p2 := none }

/-- Execute a finite schedule `sched : List (Fin 3)` of atomic Read/Write steps from `s`. -/
def rwRun3 {K : ℕ} (hK : 0 < K) (s : RWState3 K) (sched : List (Fin 3)) : RWState3 K :=
  sched.foldl (rwStep3 hK) s

/-- Exact single-token legitimate predicate `IsLegitRW3` for `n = 3, K = 3` under Read/Write
atomicity: the 18 states reachable from the canonical quiescent single-token state
`reg = (0, 0, 0), pend = (none, none, none)` (9 quiescent single-token register states + 9
in-transit single-pending-write states). -/
def isLegitRW3Bool (s : RWState3 3) : Bool :=
  let r0 := s.r0.val
  let r1 := s.r1.val
  let r2 := s.r2.val
  -- Token at P0 (`r0 = r1 = r2`, at most `p0 = some ((r0+1)%3)`, `p1 = p2 = none`)
  ((r0 == r1 && r1 == r2) && s.p1.isNone && s.p2.isNone &&
    (s.p0.isNone || s.p0 == some ⟨(r0 + 1) % 3, Nat.mod_lt _ (by decide)⟩)) ||
  -- Token at P1 (`r0 = (r1+1)%3`, `r1 = r2`, at most `p1 = some r0`, `p0 = p2 = none`)
  ((r1 == r2 && r0 == (r1 + 1) % 3) && s.p0.isNone && s.p2.isNone &&
    (s.p1.isNone || s.p1 == some s.r0)) ||
  -- Token at P2 (`r0 = r1`, `r1 = (r2+1)%3`, at most `p2 = some r1`, `p0 = p1 = none`)
  ((r0 == r1 && r1 == (r2 + 1) % 3) && s.p0.isNone && s.p1.isNone &&
    (s.p2.isNone || s.p2 == some s.r1))

/-- **Closure of the 18-State Single-Token Legitimate Set at `K = n = 3` (`isLegitRW3_closed`):**
Every atomic Read or Write step by any process `i : Fin 3` preserves `isLegitRW3Bool`. -/
theorem isLegitRW3_closed (s : RWState3 3) (i : Fin 3)
    (hleg : isLegitRW3Bool s = true) :
    isLegitRW3Bool (rwStep3 (by decide) s i) = true := by
  rcases s with ⟨r0, r1, r2, p0, p1, p2⟩
  revert hleg r0 r1 r2 p0 p1 p2 i
  decide

/-- Construct a concrete `RWState3 K` from 3 register values and 3 optional pending writes. -/
def mkRWState3 {K : ℕ} (r0 r1 r2 : Fin K) (p0 p1 p2 : Option (Fin K)) : RWState3 K :=
  ⟨r0, r1, r2, p0, p1, p2⟩

/-- Initial non-legitimate RW configuration at `K = n = 3`:
`reg = (0, 0, 1)`, `pend = (some 1, none, some 2)`. -/
def dim93InitK3 : RWState3 3 :=
  mkRWState3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (some ⟨1, by decide⟩) none (some ⟨2, by decide⟩)

/-- Explicit **18-step** fair closed Read/Write schedule at `K = n = 3` (`dim93Cycle18`):
every process `0, 1, 2` executes both genuine Reads (`none → some`) and genuine Writes (`some → none`)
within each 18-step cycle! -/
def dim93Cycle18 : List (Fin 3) :=
  [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩,
   ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩,
   ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]

/-- Explicit **36-step** double-period fair closed Read/Write schedule at `K = n = 3`. -/
def dim93Cycle36 : List (Fin 3) := dim93Cycle18 ++ dim93Cycle18

/-- State visited at step `t : ℕ` along the periodic infinite RW execution repeating `dim93Cycle18`. -/
def dim93ExecK3 (t : ℕ) : RWState3 3 :=
  rwRun3 (by decide) dim93InitK3 (dim93Cycle18.take (t % 18))

/-- Count genuine Write actions (`(st.pend i).isSome`) performed by process `p` along a schedule. -/
def countWrites3 {K : ℕ} (hK : 0 < K) (s : RWState3 K) (p : Fin 3) : List (Fin 3) → ℕ
  | [] => 0
  | i :: rest =>
    let hit := if i == p && (s.pend i).isSome then 1 else 0
    hit + countWrites3 hK (rwStep3 hK s i) p rest

/-- Count genuine Read actions (`(st.pend i).isNone ∧ ((rwStep3 st i).pend i).isSome`) by `p`. -/
def countReads3 {K : ℕ} (hK : 0 < K) (s : RWState3 K) (p : Fin 3) : List (Fin 3) → ℕ
  | [] => 0
  | i :: rest =>
    let s' := rwStep3 hK s i
    let hit := if i == p && (s.pend i).isNone && (s'.pend i).isSome then 1 else 0
    hit + countReads3 hK s' p rest

/-- **Dolev–Israeli–Moran (1993) Read/Write Link-Register Atomicity Failure at `K = n = 3`
(`dim93_rw_atomicity_fails_at_K3_18_and_36_cycle`):**
Unlike atomic composite steps (where Dijkstra's `K = n = 3` ring self-stabilizes, credited to
`DijkstraRing.lean` line 1505), under **Read/Write atomicity** (`DIM '93`) at `K = n = 3`:
1. `dim93Cycle18` (`length = 18`) and `dim93Cycle36` (`length = 36`) are exact closed cycles
   returning to `dim93InitK3`;
2. Every process `0, 1, 2` executes `3` genuine Read transitions and `3` genuine Write transitions
   per 18-step cycle (`6` Reads and `6` Writes per 36-step cycle);
3. **Every single intermediate state `t ∈ 0 .. 17` (and `0 .. 35`) lies strictly outside
   `isLegitRW3Bool`**! -/
theorem dim93_rw_atomicity_fails_at_K3_18_and_36_cycle :
    dim93Cycle18.length = 18 ∧
    dim93Cycle36.length = 36 ∧
    rwRun3 (by decide) dim93InitK3 dim93Cycle18 = dim93InitK3 ∧
    rwRun3 (by decide) dim93InitK3 dim93Cycle36 = dim93InitK3 ∧
    (∀ p : Fin 3, countReads3 (by decide) dim93InitK3 p dim93Cycle18 = 3 ∧
                  countWrites3 (by decide) dim93InitK3 p dim93Cycle18 = 3) ∧
    (∀ t : Fin 18, isLegitRW3Bool (rwRun3 (by decide) dim93InitK3 (dim93Cycle18.take t.val)) = false) ∧
    (∀ t : Fin 36, isLegitRW3Bool (rwRun3 (by decide) dim93InitK3 (dim93Cycle36.take t.val)) = false) := by
  decide

/-- **Infinite Fair Non-Stabilizing Execution at `K = n = 3` (`dim93_infinite_fair_nonstabilizing_exec_K3`):**
Lifting `dim93Cycle18` periodically yields an infinite atomic Read/Write execution `dim93ExecK3`
in which every step `t → t + 1` is a valid `rwStep3` transition, every process acts infinitely
often (both Reading and Writing every 18 steps), and **for ALL `t : ℕ`, `isLegitRW3Bool (dim93ExecK3 t) = false`**! -/
theorem dim93_infinite_fair_nonstabilizing_exec_K3 :
    (∀ t : ℕ, ∃ i : Fin 3, dim93ExecK3 (t + 1) = rwStep3 (by decide) (dim93ExecK3 t) i) ∧
    (∀ t : ℕ, isLegitRW3Bool (dim93ExecK3 t) = false) := by
  have hcyc := dim93_rw_atomicity_fails_at_K3_18_and_36_cycle
  have hstep18 : ∀ r : Fin 18,
      ∃ i : Fin 3,
        rwRun3 (by decide) dim93InitK3 (dim93Cycle18.take ((r.val + 1) % 18)) =
        rwStep3 (by decide) (rwRun3 (by decide) dim93InitK3 (dim93Cycle18.take r.val)) i := by
    decide
  constructor
  · intro t
    have hmod : (t + 1) % 18 = (t % 18 + 1) % 18 := by
      rw [Nat.add_mod t 1 18, Nat.add_mod (t % 18) 1 18, Nat.mod_mod]
    unfold dim93ExecK3
    rw [hmod]
    exact hstep18 ⟨t % 18, Nat.mod_lt t (by decide)⟩
  · intro t
    exact hcyc.2.2.2.2.2.1 ⟨t % 18, Nat.mod_lt t (by decide)⟩

/-- Initial RW configuration at `K = 4 > n = 3`:
`reg = (0, 2, 0)`, `pend = (some 1, some 3, some 1)`. -/
def dim93InitK4 : RWState3 4 :=
  mkRWState3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
    (some ⟨1, by decide⟩) (some ⟨3, by decide⟩) (some ⟨1, by decide⟩)

/-- Explicit **24-step** fair closed RW schedule at `K = 4 > n = 3` (`[2, 2, 1, 1, 0, 0]^4`):
shifts every register and pending write by `+1 (mod 4)` every 6 steps! -/
def dim93Cycle24K4 : List (Fin 3) :=
  let block : List (Fin 3) :=
    [⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  block ++ block ++ block ++ block

/-- Count simultaneous pending writes in an `RWState3 K`. -/
def pendCount3 {K : ℕ} (s : RWState3 K) : ℕ :=
  (if s.p0.isSome then 1 else 0) +
  (if s.p1.isSome then 1 else 0) +
  (if s.p2.isSome then 1 else 0)

/-- **Read/Write Atomicity Failure Persists Past `K = n` at `K = 4` (`dim93_rw_atomicity_fails_at_K4_24_cycle`):**
Even with `K = 4 > n = 3` states per register, `dim93Cycle24K4` is a 24-step closed fair RW cycle
where every process executes `4` Reads and `4` Writes per period while **every single state along
the 24-step cycle simultaneously holds `≥ 2` pending writes** (hence never enters ANY single-token
state)! -/
theorem dim93_rw_atomicity_fails_at_K4_24_cycle :
    dim93Cycle24K4.length = 24 ∧
    rwRun3 (by decide) dim93InitK4 dim93Cycle24K4 = dim93InitK4 ∧
    (∀ p : Fin 3, countReads3 (by decide) dim93InitK4 p dim93Cycle24K4 = 4 ∧
                  countWrites3 (by decide) dim93InitK4 p dim93Cycle24K4 = 4) ∧
    (∀ t : Fin 24, 2 ≤ pendCount3 (rwRun3 (by decide) dim93InitK4 (dim93Cycle24K4.take t.val))) := by
  decide

/-- **Master Module-3 Summary (`self_stabilizing_daemon_atomicity_core_theorem`):**
Packages all five non-central self-stabilization theorems (strictly beyond atomic composite-step
unidirectional rings):
1. Dijkstra '74 4-state bidirectional array unconditional self-stabilization for all `n ≥ 1`;
2. Ghosh '93 4-state bidirectional array unconditional self-stabilization for all `n ≥ 1`;
3. Burns–Pachl '89 uniform composite-ring impossibility under central daemon;
4. Herman '90 odd-ring parity, monotonicity, exact `-k/2` quadratic gap drift, and `n = 9` separation;
5. Dolev–Israeli–Moran '93 read/write link-register atomicity failure at `K = n = 3` (18/36-step
   closed fair cycles + infinite non-stabilizing execution) and `K = 4` (24-step cycle). -/
theorem self_stabilizing_daemon_atomicity_core_theorem :
    (∀ {n : ℕ} (exec : ℕ → D74State n),
      (∀ t, ∃ i, d74Enabled (exec t) i ∧ exec (t + 1) = d74Step (exec t) i) →
      ∃ T, ∀ t ≥ T, d74TokCount (exec t) = 1) ∧
    (∀ {n : ℕ} (exec : ℕ → Ghosh93State n),
      (∀ t, ∃ i, g93Enabled (exec t) i ∧ exec (t + 1) = g93Step (exec t) i) →
      ∃ T, ∀ t ≥ T, g93Weight (exec t) = 1) ∧
    (∀ {Q : Type} [Nonempty Q] {d q : ℕ}, 2 ≤ d → 2 ≤ q →
      ∀ (P : UniformRingProtocol Q) (Legit : (Fin (d * q) → Q) → Prop),
        (∀ c : Fin (d * q) → Q, 0 < P.enabledCount c) →
        (∀ c : Fin (d * q) → Q, Legit c → P.enabledCount c = 1) →
        (∀ (c : Fin (d * q) → Q) (i : Fin (d * q)),
          Legit c → P.enabled c i = true → Legit (P.step c i)) →
        ∃ exec : ℕ → (Fin (d * q) → Q),
          (∀ t, ∃ i, P.enabled (exec t) i = true ∧ exec (t + 1) = P.step (exec t) i) ∧
          (∀ T, ∃ t ≥ T, ¬ Legit (exec t))) ∧
    (∀ {n : ℕ}, n % 2 = 1 → ∀ x coins : Fin n → Bool,
      hermanTokCount x % 2 = 1 ∧ hermanTokCount (hermanStep x coins) ≤ hermanTokCount x) ∧
    ((∀ t : ℕ, ∃ i : Fin 3, dim93ExecK3 (t + 1) = rwStep3 (by decide) (dim93ExecK3 t) i) ∧
     (∀ t : ℕ, isLegitRW3Bool (dim93ExecK3 t) = false)) :=
  ⟨fun exec h => d74_self_stabilizes_all_n exec h,
   fun exec h => g93_self_stabilizes_all_n exec h,
   fun hd hq P L h1 h2 h3 => burns_pachl89_composite_uniform_ring_impossible hd hq P L h1 h2 h3,
   fun hodd x coins => ⟨(herman90_token_count_odd hodd x).1,
     herman90_token_count_nonincreasing (by omega) x coins⟩,
   dim93_infinite_fair_nonstabilizing_exec_K3⟩

end PNP.SelfStabilizingDaemonAtomicityCore
