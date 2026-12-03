/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HG91NOFAndCliqueThresholdLB
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.ThresholdGateRestrictionCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.RossmanAverageCaseKCliqueMonotoneLB
import PNP.STConnMonotoneKWGameCore

/-!
# Håstad–Goldmann Depth-2 vs. Depth-3 and Monotone Threshold Circuit Separations

This module establishes Håstad and Goldmann's depth-hierarchy separations for non-monotone
small-depth threshold circuits together with unconditional exponential lower bounds for monotone
small-depth threshold circuits (*Comput. Complexity* 1(2):113–129, 1991,
`doi:10.1007/bf01272517`; preliminary *FOCS 1990*, pp. 610–618):

1. **Non-Monotone Depth-1, Depth-2, and Depth-3 Threshold Separations (`Section 1`, HG91
   Theorem 4):**
   - **`IP_2 = GIP_{n, 2}` (`hg91_thm4_ip2_depth2_vs_depth3_sep`):** unconditional exponential
     lower bounds in **three** depth-2 classes — unbounded-fan-in `MAJ ∘ AND` (`2 ^ (n / 2) ≤ 4 s + 1`),
     `MAJ ∘ SYM ∘ ARB_1` (`2 ^ (n / 32) ≤ C.size` for `n ≥ 48`), and polynomial-weight depth-2
     `MAJ ∘ LTF` (`2 ^ (n / 2) ≤ (s + 1) (2 W + 1)`) — contrasted with linear-size depth-3
     `MAJ ∘ SYM ∘ AND_2` (`n + 1`), `THR_{±1} ∘ MAJ ∘ AND_2` (`n + n ^ 2`), and unit-weight
     depth-`≤ 3` `TC⁰_3` (`≤ 4 n + 2` gates).
   - **`GIP_{n, 3}` (`hg91_thm4_gip3_sep`):** linear size `n + 1` in `MAJ ∘ SYM ∘ AND_3` versus
     `2 ^ (n / 192)` in `MAJ ∘ SYM ∘ ARB_2` (`n ≥ 256`).
   - **`Comparison_n` (`cmpFn n`):** computed by a single exponential-weight threshold gate
     (`cmpFn_single_thr_ub`) and by a polynomial-size unit-weight `MAJ ∘ MAJ ∘ ARB_2` circuit of
     size `≤ (n + 1) ^ 2` (`cmpFn_depth3_maj_maj_arb2_ub`), whereas every single integer-weighted
     threshold gate requires weight sum at least `2 ^ n - 1` (`cmpFn_single_ltf_exp_weight_lb`)
     and every depth-2 `OR ∘ AND` (DNF) requires at least `2 ^ (n - 1)` terms (`cmpFn_dnf_exp_lb`).
   - **`PARITY_n` (`hg91_thm4_depth1_vs_depth2_parity`):** depth-1 arbitrary-weight `THR`
     impossibility (`n ≥ 2`) versus depth-2 unit-weight `MAJ ∘ MAJ` (`n + 1` gates).

2. **Arbitrary-Real-Weight Monotone `THR^+ ∘ AND` Exponential Lower Bounds (`Section 2`, HG91
   Section 4):**
   - **`k`-Clique (`real_mono_thr_and_kclique_lb`, `real_mono_thr_and_kclique_exp_lb`):** for every
     `k ≥ 2` and `3 * k ≤ n`, **every** arbitrary-real-weight monotone depth-2 `THR^+ ∘ AND`
     circuit (`w_i : ℝ`, `0 ≤ w_i`, **no weight bound**, unbounded bottom `AND` fan-in) separating
     `k`-cliques from `(k - 1)`-colorings requires `n.choose (3 * k) ≤ C.s * (n - k).choose (2 * k)`,
     hence `(n / (3 * k)) ^ k ≤ C.s` — giving `2 ^ k ≤ C.s` (`2 ^ (n / 6)`) at `n = 6 * k`!
   - **Layered `s-t` Connectivity in `mNL` (`real_mono_thr_and_layeredSTConn_exp_lb`):** for every
     `L ≥ 2`, **every** arbitrary-real-weight monotone `THR^+ ∘ AND` circuit computing
     `layeredSTConn L (2 * L)` (a polynomial-size `mNL ⊆ mNC²` function on `O(L ^ 3)` edges!)
     requires `2 ^ (L - 1) ≤ C.s` (`2 ^ Ω(N ^ (1 / 3))`).

3. **Polynomial-Weight Monotone Depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` & `MAJ^+ ∘ OR ∘ AND` Lower Bounds
   (`Section 3`, HG91 Section 4):**
   - Exact verified monotone dynamic-programming compiler `monoDepth3ToCircuit` translating any
     `MonoDepth3Circuit (Fin n)` into a well-formed negation-free `MonotoneCircuit n` of size at
     most `C.bottomWires + 2 * (∑ j, (C.mid j).weightSum ^ 2) + 2 * C.topWeight ^ 2`
     (`monoDepth3ToCircuit_spec`).
   - Composing with Razborov–Alon–Boppana (`razborov_alon_boppana_exp_bound`,
     `razborov_alon_boppana_superpoly`) proves an unconditional exponential `2 ^ Ω(n ^ (1 / 8))`
     and superpolynomial lower bound (`hg91_thm5_mono_depth3_clique_exp_lb`,
     `hg91_thm5_mono_depth3_clique_superpoly`) for `k`-Clique against all polynomial-weight
     monotone depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` and `MAJ^+ ∘ OR ∘ AND` circuits.
   - Composing with Rossman's constant-`k` average-case lower bound (`rossman_monotone_kclique_size_lb`)
     and `bruteForceKCliqueCircuit_exists` (`hg91_thm5_mono_depth3_const_k_clique_lb`) contrasts
     `Ω(n ^ (k / 4))` monotone threshold complexity against `O(n ^ k)` `mNC¹` upper bounds.

## Scope Notes

- Arbitrary-real-weight monotone lower bounds (`Section 2`) require zero weight bounds at the top
  `THR^+` gate for depth-2 `THR^+ ∘ AND` on both `k`-Clique (`2 ^ (n / 6)`) and `layeredSTConn`
  (`2 ^ (L - 1)`).
- Monotone depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` and `MAJ^+ ∘ OR ∘ AND` lower bounds (`Section 3`) bound
  the polynomial weight-expanded monotone circuit size `monoDepth3CompiledSize C` via exact DP
  threshold simulation; unrestricted exponential-weight monotone depth-3 `THR^+ ∘ THR^+ ∘ AND`
  circuits lie outside the DP weight-expansion bound.

## References

- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991, `doi:10.1007/bf01272517`.
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán, *Threshold
  circuits of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993.
- Alexander A. Razborov (1985); Noga Alon and Ravi B. Boppana (1987); Benjamin Rossman (2014).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.HG91Depth3ThresholdSeparation

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore
open PNP.NOFThresholdSimulationCore
open PNP.HG91SmallDepthThresholdCore
open PNP.HG91NOFAndCliqueThresholdLB
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RossmanThresholdGraphPatternCore
open PNP.RossmanAverageCaseKCliqueMonotoneLB
open PNP.STConnMonotoneKWGameCore

/-! ## Section 1: Theorem 4 — Depth-1, Depth-2, and Depth-3 Threshold Separations -/

/-- **HG91 Theorem 4a (`IP_2` Depth-2 vs. Depth-3 Separation, `hg91_thm4_ip2_depth2_vs_depth3_sep`):**
inner product mod 2 (`GIP_{n, 2}` / `ip2`) separates depth-3 threshold circuits from all three
depth-2 models (`MAJ ∘ AND` of unbounded fan-in, `MAJ ∘ SYM ∘ ARB_1`, and polynomial-weight
`MAJ ∘ LTF`):
1. Every normalized unbounded-fan-in `MAJ ∘ AND` circuit computing `GIP_{n, 2}` has
   `2 ^ (n / 2) ≤ 4 * C.s + 1`.
2. For `48 ≤ n`, every normalized `MAJ ∘ SYM ∘ ARB_1` circuit computing `GIP_{n, 2}` has
   `2 ^ (n / 32) ≤ C.size`.
3. Every depth-2 `MAJ ∘ LTF` circuit of max weight sum `≤ W` computing `ip2` on `n`-bit pairs
   has `2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)`.
4. Simultaneously, `GIP_{n, 2}` has an `(n + 1)`-size `MAJ ∘ SYM ∘ AND_2` circuit, an
   `(n + n ^ 2)`-size `THR_{±1} ∘ MAJ ∘ AND_2` circuit, and a depth-`≤ 3`, `≤ 4 * n + 2`-gate,
   unit-weight `TC⁰_3` circuit (`ip2TC0Depth3Circuit (2 * n)`). -/
theorem hg91_thm4_ip2_depth2_vs_depth3_sep (n : Nat) :
    (∀ C : Depth2ThrAndCircuit (Fin 2 × Fin n), C.IsNormalizedMajTop →
      (∀ y, C.eval (nofAssign y) = gip 2 n y) → 2 ^ (n / 2) ≤ 4 * C.s + 1) ∧
    (48 ≤ n → ∀ C : HG91Depth3Circuit (Fin 2 × Fin n), C.IsNormalizedMajTop → C.BottomFaninLe 1 →
      (∀ y, C.eval (nofAssign y) = gip 2 n y) → 2 ^ (n / 32) ≤ C.size) ∧
    (∀ (W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    ((gipSymCircuit 2 n).BottomFaninLe 2 ∧ (gipSymCircuit 2 n).size = n + 1 ∧
      ∀ y, (gipSymCircuit 2 n).eval (nofAssign y) = gip 2 n y) ∧
    ((gipMajCircuit 2 n).BottomFaninLe 2 ∧ (∀ t, ((gipMajCircuit 2 n).mid t).IsMaj) ∧
      (gipMajCircuit 2 n).size = n + n * n ∧
      ∀ y, (gipMajCircuit 2 n).eval (nofAssign y) = gip 2 n y) ∧
    ((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
      (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      ∀ z : PNP.ThresholdAndNaturalProofsFrontier.Word, z.length = 2 * n →
        (ip2TC0Depth3Circuit (2 * n)).eval z = ip2Word z) := by
  refine ⟨fun C hmaj hC => maj_and_unbounded_ip2_lb C hmaj hC,
    fun hn C hmaj hfan hC => hg91_thm1_gip_exp_lb (m := 1) (le_refl 1) (by omega) C hmaj hfan hC,
    fun W C hW hC => (ip2_depth2_tc0_exp_lower_bound n W C hW hC).2,
    ⟨(gipSymCircuit_shape 2 n).1, (gipSymCircuit_shape 2 n).2.2.1, gipSymCircuit_computes 2 n⟩,
    ⟨(gipMajCircuit_shape 2 n).1, (gipMajCircuit_shape 2 n).2.1,
      (gipMajCircuit_shape 2 n).2.2.1, gipMajCircuit_computes 2 n⟩, ?_⟩
  obtain ⟨hwf, _, hdep, hsz, hmw, hev⟩ := ip2_in_TC0_depth3 (2 * n)
  exact ⟨hwf, hdep, by omega, hmw, hev⟩

/-- **HG91 Theorem 4b (`GIP_{n, 3}` Depth-3 Separation, `hg91_thm4_gip3_sep`):** for `256 ≤ n`,
`GIP_{n, 3}` has size `n + 1` in `MAJ ∘ SYM ∘ AND_3` and size `n + n ^ 2` in
`THR_{±1} ∘ MAJ ∘ AND_3`, while requiring size at least `2 ^ (n / 192)` in `MAJ ∘ SYM ∘ ARB_2`. -/
theorem hg91_thm4_gip3_sep {n : Nat} (hn : 256 ≤ n) :
    ((gipSymCircuit 3 n).BottomFaninLe 3 ∧ (gipSymCircuit 3 n).size = n + 1 ∧
      ∀ y, (gipSymCircuit 3 n).eval (nofAssign y) = gip 3 n y) ∧
    ((gipMajCircuit 3 n).BottomFaninLe 3 ∧ (∀ t, ((gipMajCircuit 3 n).mid t).IsMaj) ∧
      (gipMajCircuit 3 n).size = n + n * n ∧
      ∀ y, (gipMajCircuit 3 n).eval (nofAssign y) = gip 3 n y) ∧
    (∀ C : HG91Depth3Circuit (Fin 3 × Fin n), C.IsNormalizedMajTop → C.BottomFaninLe 2 →
      (∀ y, C.eval (nofAssign y) = gip 3 n y) → 2 ^ (n / 192) ≤ C.size) :=
  ⟨⟨(gipSymCircuit_shape 3 n).1, (gipSymCircuit_shape 3 n).2.2.1, gipSymCircuit_computes 3 n⟩,
   ⟨(gipMajCircuit_shape 3 n).1, (gipMajCircuit_shape 3 n).2.1,
     (gipMajCircuit_shape 3 n).2.2.1, gipMajCircuit_computes 3 n⟩,
   fun C hmaj hfan hC => hg91_thm1_gip_exp_lb (m := 2) (by omega) (by omega) C hmaj hfan hC⟩

/-- Unsigned binary value `∑_{i < n} 2^i · [x_i]` of an `n`-bit vector. -/
def binVal {n : Nat} (x : Fin n → Bool) : Nat :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- Binary comparison `Comparison_n(x, y) = [binVal y ≤ binVal x]`. -/
def cmpFn (n : Nat) (x y : Fin n → Bool) : Bool :=
  decide (binVal y ≤ binVal x)

/-- Pack a pair of `n`-bit vectors `(x, y)` into `Fin (2 * n) → Bool`. -/
def pairBits {n : Nat} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun p => if hp : p.val < n then x ⟨p.val, hp⟩ else y ⟨p.val - n, by omega⟩

/-- Bridge between `ThresholdAndNaturalProofsFrontier.intSum (List.finRange m)` and `Finset.sum`. -/
private theorem intSum_finRange_eq_sum {m : Nat} (f : Fin m → Int) :
    intSum (List.finRange m) f = ∑ i : Fin m, f i := by
  have hgen : ∀ l : List (Fin m), intSum l f = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hgen, Fin.sum_univ_def]

/-- Bridge between `ThresholdAndNaturalProofsFrontier.natSum (List.finRange m)` and `Finset.sum`. -/
private theorem natSum_finRange_eq_sum {m : Nat} (f : Fin m → Nat) :
    natSum (List.finRange m) f = ∑ i : Fin m, f i := by
  have hgen : ∀ l : List (Fin m), natSum l f = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hgen, Fin.sum_univ_def]

/-- Partition a `Fin (2 * n)` sum into its lower `n` indices and upper `n` indices. -/
private theorem sum_fin_two_mul {α : Type} [AddCommMonoid α] (n : Nat) (f : Fin (2 * n) → α) :
    ∑ p : Fin (2 * n), f p =
      (∑ i : Fin n, f ⟨i.val, by omega⟩) + (∑ i : Fin n, f ⟨n + i.val, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (2 * n) => p.val < n)]
  congr 1
  · refine Finset.sum_bij (fun p hp => ⟨p.val, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    · intro i _
      exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    · intro _ _; rfl
  · refine Finset.sum_bij (fun p hp => ⟨p.val - n, by
        have h1 := p.isLt; have h2 : ¬ p.val < n := (Finset.mem_filter.mp hp).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have h1 : ¬ a.val < n := (Finset.mem_filter.mp ha).2
      have h2 : ¬ b.val < n := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro i _
      exact ⟨⟨n + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro p hp
      have hge : ¬ p.val < n := (Finset.mem_filter.mp hp).2
      congr 1; apply Fin.ext; dsimp only; omega

/-- Split `LTFGate.weightedSum` on `pairBits x y` into the `x`-half and `y`-half sums. -/
private theorem ltf_weightedSum_pairBits {n : Nat} (g : LTFGate (2 * n)) (x y : Fin n → Bool) :
    g.weightedSum (pairBits x y) =
      (∑ i : Fin n, if x i then g.weights ⟨i.val, by omega⟩ else 0) +
      (∑ i : Fin n, if y i then g.weights ⟨n + i.val, by omega⟩ else 0) := by
  unfold LTFGate.weightedSum
  rw [intSum_finRange_eq_sum, sum_fin_two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [pairBits, i.isLt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ n + i.val < n := by omega
    simp [pairBits, hge]

/-- Split `LTFGate.weightSum` over `2 * n` wires into the `x`-half and `y`-half sums. -/
private theorem ltf_weightSum_split {n : Nat} (g : LTFGate (2 * n)) :
    g.weightSum = ∑ i : Fin n, ((g.weights ⟨i.val, by omega⟩).natAbs +
      (g.weights ⟨n + i.val, by omega⟩).natAbs) := by
  unfold LTFGate.weightSum
  rw [natSum_finRange_eq_sum, sum_fin_two_mul, Finset.sum_add_distrib]

/-- Explicit single exponential-weight linear threshold gate computing `cmpFn n`. -/
def cmpSingleThrGate (n : Nat) : LTFGate (2 * n) where
  weights := fun p => if p.val < n then ((2 ^ p.val : Nat) : Int) else -((2 ^ (p.val - n) : Nat) : Int)
  threshold := 0

/-- **Depth-1 `THR` upper bound for `Comparison_n` (`cmpFn_single_thr_ub`):** `cmpSingleThrGate n`
computes `cmpFn n` in a single gate of exponential weights `±2^i`. -/
theorem cmpFn_single_thr_ub (n : Nat) (x y : Fin n → Bool) :
    (cmpSingleThrGate n).eval (pairBits x y) = cmpFn n x y := by
  unfold LTFGate.eval cmpFn
  rw [ltf_weightedSum_pairBits]
  have hx : (∑ i : Fin n, if x i then (cmpSingleThrGate n).weights ⟨i.val, by omega⟩ else 0) =
      (binVal x : Int) := by
    unfold binVal cmpSingleThrGate
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  have hy : (∑ i : Fin n, if y i then (cmpSingleThrGate n).weights ⟨n + i.val, by omega⟩ else 0) =
      -(binVal y : Int) := by
    unfold binVal cmpSingleThrGate
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ n + i.val < n := by omega
    cases y i <;> simp [hge]
  rw [hx, hy]
  show decide ((0 : Int) ≤ (binVal x : Int) + -(binVal y : Int)) = decide (binVal y ≤ binVal x)
  exact decide_eq_decide.mpr (by omega)

/-- Sum of powers of two: `∑_{j < k} 2^j = 2^k - 1`. -/
private theorem sum_range_two_pow (k : Nat) : ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.pow_succ, Nat.mul_two]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- **Depth-1 `MAJ` vs. `THR` exponential weight lower bound (`cmpFn_single_ltf_exp_weight_lb`):**
every single integer-weighted threshold gate `g : LTFGate (2 * n)` computing `cmpFn n` has total
weight sum `2 ^ n - 1 ≤ g.weightSum` (witnessing `MAJ ⊊ THR` at depth 1). -/
theorem cmpFn_single_ltf_exp_weight_lb (n : Nat) (g : LTFGate (2 * n))
    (hg : ∀ x y : Fin n → Bool, g.eval (pairBits x y) = cmpFn n x y) :
    2 ^ n - 1 ≤ g.weightSum := by
  let wX : Fin n → Int := fun i => g.weights ⟨i.val, by omega⟩
  let wY : Fin n → Int := fun i => g.weights ⟨n + i.val, by omega⟩
  have hdiff : ∀ k : Fin n,
      1 + (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < k.val, (wX j - wY j)) ≤ wX k - wY k := by
    intro k
    let xK : Fin n → Bool := fun i => decide (i.val = k.val)
    let yK : Fin n → Bool := fun i => decide (i.val < k.val)
    have hbx : binVal xK = 2 ^ k.val := by
      unfold binVal xK
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        have hne : b.val ≠ k.val := fun h => hbk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hby : binVal yK = 2 ^ k.val - 1 := by
      unfold binVal yK
      have heq : (∑ i : Fin n, if decide (i.val < k.val) = true then 2 ^ i.val else 0) =
          ∑ j ∈ Finset.range k.val, 2 ^ j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp hi).2)
        · intro a _ b _ h; exact Fin.ext h
        · intro j hj
          have hjk := Finset.mem_range.mp hj
          exact ⟨⟨j, lt_trans hjk k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hjk]⟩, rfl⟩
        · intro _ _; rfl
      rw [heq, sum_range_two_pow]
    have hpos_eval := hg xK yK
    have hneg_eval := hg yK xK
    have hcmp1 : cmpFn n xK yK = true := by
      unfold cmpFn; rw [hbx, hby]; exact decide_eq_true (Nat.sub_le _ _)
    have hcmp0 : cmpFn n yK xK = false := by
      unfold cmpFn; rw [hbx, hby]
      have hpos : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
      exact decide_eq_false (by omega)
    rw [hcmp1] at hpos_eval
    rw [hcmp0] at hneg_eval
    unfold LTFGate.eval at hpos_eval hneg_eval
    rw [ltf_weightedSum_pairBits] at hpos_eval hneg_eval
    have hge : g.threshold ≤ (∑ i : Fin n, if xK i then wX i else 0) +
        (∑ i : Fin n, if yK i then wY i else 0) := of_decide_eq_true hpos_eval
    have hlt : ¬ g.threshold ≤ (∑ i : Fin n, if yK i then wX i else 0) +
        (∑ i : Fin n, if xK i then wY i else 0) := of_decide_eq_false hneg_eval
    have hsx : ∀ f : Fin n → Int, (∑ i : Fin n, if xK i then f i else 0) = f k := fun f => by
      rw [Finset.sum_eq_single k]
      · simp [xK]
      · intro b _ hbk
        have hne : b.val ≠ k.val := fun h => hbk (Fin.ext h)
        simp [xK, hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsy : ∀ f : Fin n → Int, (∑ i : Fin n, if yK i then f i else 0) =
        ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < k.val, f j := fun f => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [yK]
    rw [hsx wX, hsy wY] at hge
    rw [hsy wX, hsx wY] at hlt
    rw [Finset.sum_sub_distrib]
    linarith
  have hpow : ∀ m : Nat, ∀ (hm : m < n), ((2 ^ m : Nat) : Int) ≤ wX ⟨m, hm⟩ - wY ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro hm
        have hd := hdiff ⟨m, hm⟩
        have hsum_le : ((∑ j ∈ Finset.range m, 2 ^ j : Nat) : Int) ≤
            ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < m, (wX j - wY j) := by
          rw [Nat.cast_sum]
          have hbij : ∑ j ∈ Finset.range m, ((2 ^ j : Nat) : Int) =
              ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < m, ((2 ^ j.val : Nat) : Int) := by
            symm
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro a _ b _ h; exact Fin.ext h
            · intro j hj
              have hjm := Finset.mem_range.mp hj
              exact ⟨⟨j, lt_trans hjm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
            · intro _ _; rfl
          rw [hbij]
          exact Finset.sum_le_sum fun j hj => ih j.val (Finset.mem_filter.mp hj).2 j.isLt
        rw [sum_range_two_pow] at hsum_le
        have h1 : (1 : Int) ≤ ((2 ^ m : Nat) : Int) := by exact_mod_cast Nat.one_le_two_pow
        have hcast : ((2 ^ m - 1 : Nat) : Int) = ((2 ^ m : Nat) : Int) - 1 := by
          omega
        rw [hcast] at hsum_le
        linarith
  have hterm : ∀ i : Fin n, 2 ^ i.val ≤ (wX i).natAbs + (wY i).natAbs := by
    intro i
    have h1 := hpow i.val i.isLt
    have h2 : wX i - wY i ≤ ((wX i).natAbs : Int) + ((wY i).natAbs : Int) := by
      have ha := le_abs_self (wX i)
      have hb := neg_le_abs (wY i)
      rw [← Int.natCast_natAbs] at ha hb
      linarith
    exact_mod_cast h1.trans h2
  rw [ltf_weightSum_split]
  have hsum2 : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n, sum_range_two_pow]
  rw [← hsum2]
  exact Finset.sum_le_sum fun i _ => hterm i

/-- **Depth-2 `OR ∘ AND` (DNF) exponential lower bound for `Comparison_n` (`cmpFn_dnf_exp_lb`):**
for every `n ≥ 1`, every DNF (`s` `AndGate (Fin 2 × Fin n)` terms whose disjunction computes
`cmpFn n`) requires at least `2 ^ (n - 1)` bottom `AND` gates. -/
theorem cmpFn_dnf_exp_lb {n s : Nat} (hn : 1 ≤ n)
    (ands : Fin s → AndGate (Fin 2 × Fin n))
    (hcomp : ∀ x y : Fin n → Bool,
      (∃ j : Fin s, (ands j).eval (nofAssign (fun p => if p.val = 0 then x else y)) = true) ↔
        cmpFn n x y = true) :
    2 ^ (n - 1) ≤ s := by
  classical
  let xOf : (Fin (n - 1) → Bool) → Fin n → Bool := fun a i =>
    if hi : i.val = 0 then true else a ⟨i.val - 1, by omega⟩
  let yOf : (Fin (n - 1) → Bool) → Fin n → Bool := fun a i =>
    if hi : i.val = 0 then false else a ⟨i.val - 1, by omega⟩
  have hbin : ∀ a : Fin (n - 1) → Bool, binVal (xOf a) = binVal (yOf a) + 1 := by
    intro a
    unfold binVal
    let i0 : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0, (if xOf a i then 2 ^ i.val else 0) =
        ∑ i ∈ Finset.univ.erase i0, (if yOf a i then 2 ^ i.val else 0) :=
      Finset.sum_congr rfl fun i hi => by
        have hne : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        simp [xOf, yOf, hne]
    rw [hrest]
    simp [xOf, yOf, i0, Nat.add_comm]
  have htrue : ∀ a, cmpFn n (xOf a) (yOf a) = true := fun a => by
    unfold cmpFn; rw [hbin a]; exact decide_eq_true (by omega)
  choose idx hidx using fun a => (hcomp (xOf a) (yOf a)).mpr (htrue a)
  have hinj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have hex : ∃ j : Fin (n - 1), a j ≠ b j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    -- Ensure `a'` has `false` at `j` and `b'` has `true` at `j`.
    have hcontra : ∀ (a' b' : Fin (n - 1) → Bool), idx a' = idx b' → a' j = false → b' j = true →
        False := by
      intro a' b' heq ha' hb'
      let k : Fin n := ⟨j.val + 1, by omega⟩
      let y' : Fin n → Bool := Function.update (yOf a') k true
      have hevalA := hidx a'
      have hevalB := hidx b'
      rw [heq] at hevalA
      have hy'_sat : (ands (idx b')).eval
          (nofAssign (fun p => if p.val = 0 then xOf a' else y')) = true := by
        rw [AndGate.eval_eq_true_iff] at hevalA hevalB ⊢
        intro l hl
        have hA := hevalA l hl
        have hB := hevalB l hl
        by_cases hvar : l.var = (⟨1, by decide⟩, k)
        · rw [hvar] at hA hB
          simp only [nofAssign, yOf, k] at hA hB
          have hne0 : ¬ j.val + 1 = 0 := by omega
          have hsub : j.val + 1 - 1 = j.val := by omega
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hne0, hsub, Fin.eta, ha', hb'] at hA hB
          rw [← hA] at hB
          cases hB
        · simp only [nofAssign] at hA ⊢
          by_cases hp : l.var.1.val = 0
          · simp only [hp, ↓reduceIte] at hA ⊢
            exact hA
          · have hp1 : l.var.1 = ⟨1, by decide⟩ := Fin.ext (by have := l.var.1.isLt; dsimp only; omega)
            have hk_ne : l.var.2 ≠ k := fun hk => hvar (Prod.ext hp1 hk)
            simp only [hp, ↓reduceIte, y', Function.update_of_ne hk_ne] at hA ⊢
            exact hA
      have hcmp_true := (hcomp (xOf a') y').mp ⟨idx b', hy'_sat⟩
      have hby' : binVal y' = binVal (yOf a') + 2 ^ k.val := by
        unfold binVal
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hrest : ∑ i ∈ Finset.univ.erase k, (if y' i then 2 ^ i.val else 0) =
            ∑ i ∈ Finset.univ.erase k, (if yOf a' i then 2 ^ i.val else 0) :=
          Finset.sum_congr rfl fun i hi => by simp [y', Finset.ne_of_mem_erase hi]
        have hyk : yOf a' k = false := by
          simp only [yOf, k, show ¬ j.val + 1 = 0 by omega, ↓reduceDIte,
            show j.val + 1 - 1 = j.val by omega, Fin.eta, ha']
        rw [hrest, hyk]
        simp [y', Nat.add_comm]
      have h2k : 2 ≤ 2 ^ k.val := by
        have hk1 : 1 ≤ k.val := by dsimp only [k]; omega
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by decide) hk1
      unfold cmpFn at hcmp_true
      have hle := of_decide_eq_true hcmp_true
      rw [hby', hbin a'] at hle
      omega
    cases ha : a j <;> cases hb : b j
    · exact hj (ha.trans hb.symm)
    · exact hcontra a b hab ha hb
    · exact hcontra b a hab.symm hb ha
    · exact hj (ha.trans hb.symm)
  have hcard := Fintype.card_le_of_injective idx hinj
  simpa using hcard

/-- Fan-in-2 bottom gate `x_i ∧ ¬y_i` on `Fin 2 × Fin n`. -/
def cmpGtSmallGate (n : Nat) (i : Fin n) : SmallGate (Fin 2 × Fin n) where
  inputs := [(⟨0, by decide⟩, i), (⟨1, by decide⟩, i)]
  eval := fun a => a (⟨0, by decide⟩, i) && !a (⟨1, by decide⟩, i)
  dependsOnly := fun a b h => by
    rw [h _ (List.mem_cons_self), h _ (List.mem_cons_of_mem _ List.mem_cons_self)]

/-- Fan-in-2 bottom gate `x_i == y_i` on `Fin 2 × Fin n`. -/
def cmpEqSmallGate (n : Nat) (i : Fin n) : SmallGate (Fin 2 × Fin n) where
  inputs := [(⟨0, by decide⟩, i), (⟨1, by decide⟩, i)]
  eval := fun a => a (⟨0, by decide⟩, i) == a (⟨1, by decide⟩, i)
  dependsOnly := fun a b h => by
    rw [h _ (List.mem_cons_self), h _ (List.mem_cons_of_mem _ List.mem_cons_self)]

/-- Bitwise lexicographic characterization of `binVal y ≤ binVal x`. -/
private theorem cmpFn_iff_lex (n : Nat) (x y : Fin n → Bool) :
    cmpFn n x y = true ↔
      (∀ i : Fin n, x i = y i) ∨
      ∃ i : Fin n, x i = true ∧ y i = false ∧ ∀ j : Fin n, i.val < j.val → x j = y j := by
  unfold cmpFn
  rw [decide_eq_true_eq]
  constructor
  · intro hle
    by_cases heq : ∀ i : Fin n, x i = y i
    · exact Or.inl heq
    · right
      let D : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
      have hDne : D.Nonempty := by
        push Not at heq
        obtain ⟨i, hi⟩ := heq
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let iMax := D.max' hDne
      have hiMax_mem : iMax ∈ D := Finset.max'_mem D hDne
      have hne_i : x iMax ≠ y iMax := (Finset.mem_filter.mp hiMax_mem).2
      have hhi : ∀ j : Fin n, iMax.val < j.val → x j = y j := by
        intro j hj
        by_contra hnej
        have hmem : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnej⟩
        have hle' : j ≤ iMax := Finset.le_max' D j hmem
        exact absurd hj (not_lt.mpr hle')
      refine ⟨iMax, ?_, ?_, hhi⟩
      · by_contra hx0
        have hxf : x iMax = false := Bool.eq_false_iff.mpr hx0
        have hyt : y iMax = true := by cases h : y iMax <;> simp_all
        -- Then `binVal x < binVal y`, contradicting `hle`.
        have hsplitX : binVal x =
            (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if x j then 2 ^ j.val else 0) +
            (∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if x j then 2 ^ j.val else 0) := by
          unfold binVal
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMax), hxf]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase iMax)
            (fun j : Fin n => j.val < iMax.val)]
          congr 1
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun h => ⟨fun heq => by rw [heq] at h; exact lt_irrefl _ h, h⟩⟩
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and, not_lt]
            constructor
            · rintro ⟨hne, hge⟩; exact lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
            · intro hlt; exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, le_of_lt hlt⟩
        have hsplitY : binVal y = 2 ^ iMax.val +
            (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if y j then 2 ^ j.val else 0) +
            (∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if y j then 2 ^ j.val else 0) := by
          unfold binVal
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMax), hyt]
          simp only [↓reduceIte]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase iMax)
            (fun j : Fin n => j.val < iMax.val), Nat.add_assoc]
          congr 1
          congr 1
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun h => ⟨fun heq => by rw [heq] at h; exact lt_irrefl _ h, h⟩⟩
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and, not_lt]
            constructor
            · rintro ⟨hne, hge⟩; exact lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
            · intro hlt; exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, le_of_lt hlt⟩
        have htop_eq : (∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if x j then 2 ^ j.val else 0) =
            ∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if y j then 2 ^ j.val else 0 :=
          Finset.sum_congr rfl fun j hj => by rw [hhi j (Finset.mem_filter.mp hj).2]
        have hlow_lt : (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if x j then 2 ^ j.val else 0) < 2 ^ iMax.val := by
          have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if x j then 2 ^ j.val else 0) ≤
              ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val, 2 ^ j.val :=
            Finset.sum_le_sum fun j _ => by split_ifs <;> simp
          have h2 : ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val, 2 ^ j.val =
              ∑ j ∈ Finset.range iMax.val, 2 ^ j := by
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro a _ b _ h; exact Fin.ext h
            · intro j hj
              have hji := Finset.mem_range.mp hj
              exact ⟨⟨j, lt_trans hji iMax.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
            · intro _ _; rfl
          rw [h2, sum_range_two_pow] at h1
          have hpos : 1 ≤ 2 ^ iMax.val := Nat.one_le_two_pow
          omega
        omega
      · by_contra hy1
        have hyt : y iMax = true := by cases h : y iMax <;> simp_all
        have hxf : x iMax = false := by cases h : x iMax <;> simp_all
        -- Same contradiction as above.
        have hlt_pow : (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if x j then 2 ^ j.val else 0) < 2 ^ iMax.val := by
          have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if x j then 2 ^ j.val else 0) ≤ ∑ j ∈ Finset.range iMax.val, 2 ^ j := by
            calc _ ≤ ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val, 2 ^ j.val :=
                  Finset.sum_le_sum fun j _ => by split_ifs <;> simp
              _ = ∑ j ∈ Finset.range iMax.val, 2 ^ j := by
                  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
                  · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                  · intro a _ b _ h; exact Fin.ext h
                  · intro j hj
                    have hji := Finset.mem_range.mp hj
                    exact ⟨⟨j, lt_trans hji iMax.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
                  · intro _ _; rfl
          rw [sum_range_two_pow] at h1
          have hpos : 1 ≤ 2 ^ iMax.val := Nat.one_le_two_pow
          omega
        have htop_eq : (∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if x j then 2 ^ j.val else 0) =
            ∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if y j then 2 ^ j.val else 0 :=
          Finset.sum_congr rfl fun j hj => by rw [hhi j (Finset.mem_filter.mp hj).2]
        have hbx_le : binVal x ≤
            (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < iMax.val,
              if x j then 2 ^ j.val else 0) +
            (∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if x j then 2 ^ j.val else 0) := by
          unfold binVal
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMax), hxf]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase iMax)
            (fun j : Fin n => j.val < iMax.val)]
          apply le_of_eq
          congr 1
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun h => ⟨fun heq => by rw [heq] at h; exact lt_irrefl _ h, h⟩⟩
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and, not_lt]
            constructor
            · rintro ⟨hne, hge⟩; exact lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
            · intro hlt; exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, le_of_lt hlt⟩
        have hby_ge : 2 ^ iMax.val +
            (∑ j ∈ Finset.univ.filter fun j : Fin n => iMax.val < j.val,
              if y j then 2 ^ j.val else 0) ≤ binVal y := by
          unfold binVal
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMax), hyt]
          simp only [↓reduceIte]
          apply Nat.add_le_add_left
          exact Finset.sum_le_sum_of_subset fun j hj =>
            Finset.mem_erase.mpr ⟨fun heq => by
              have := (Finset.mem_filter.mp hj).2; rw [heq] at this; exact lt_irrefl _ this,
              Finset.mem_univ _⟩
        omega
  · rintro (heq | ⟨i, hxi, hyi, hhi⟩)
    · have : x = y := funext heq
      rw [this]
    · have htop_eq : (∑ j ∈ Finset.univ.filter fun j : Fin n => i.val < j.val,
            if x j then 2 ^ j.val else 0) =
          ∑ j ∈ Finset.univ.filter fun j : Fin n => i.val < j.val,
            if y j then 2 ^ j.val else 0 :=
        Finset.sum_congr rfl fun j hj => by rw [hhi j (Finset.mem_filter.mp hj).2]
      have hlow_lt : (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < i.val,
            if y j then 2 ^ j.val else 0) < 2 ^ i.val := by
        have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < i.val,
            if y j then 2 ^ j.val else 0) ≤ ∑ j ∈ Finset.range i.val, 2 ^ j := by
          calc _ ≤ ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < i.val, 2 ^ j.val :=
                Finset.sum_le_sum fun j _ => by split_ifs <;> simp
            _ = ∑ j ∈ Finset.range i.val, 2 ^ j := by
                refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
                · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                · intro a _ b _ h; exact Fin.ext h
                · intro j hj
                  have hji := Finset.mem_range.mp hj
                  exact ⟨⟨j, lt_trans hji i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
                · intro _ _; rfl
        rw [sum_range_two_pow] at h1
        have hpos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
        omega
      have hby_le : binVal y ≤
          (∑ j ∈ Finset.univ.filter fun j : Fin n => j.val < i.val,
            if y j then 2 ^ j.val else 0) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n => i.val < j.val,
            if y j then 2 ^ j.val else 0) := by
        unfold binVal
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hyi]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
          (fun j : Fin n => j.val < i.val)]
        apply le_of_eq
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => by rw [heq] at h; exact lt_irrefl _ h, h⟩⟩
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
          constructor
          · rintro ⟨hne, hge⟩; exact lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
          · intro hlt; exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, le_of_lt hlt⟩
      have hbx_ge : 2 ^ i.val +
          (∑ j ∈ Finset.univ.filter fun j : Fin n => i.val < j.val,
            if x j then 2 ^ j.val else 0) ≤ binVal x := by
        unfold binVal
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hxi]
        simp only [↓reduceIte]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset fun j hj =>
          Finset.mem_erase.mpr ⟨fun heq => by
            have := (Finset.mem_filter.mp hj).2; rw [heq] at this; exact lt_irrefl _ this,
            Finset.mem_univ _⟩
      omega

/-- Explicit depth-3 unit-weight `MAJ ∘ MAJ ∘ ARB_2` circuit for `Comparison_n`: middle gate `i < n`
tests `(x_i > y_i) ∧ ∀ j > i, x_j = y_j`, middle gate `n` tests `∀ j, x_j = y_j`, and the top gate
is unweighted `OR` (`wt = 1`, `θ = 1`). -/
def cmpDepth3Circuit (n : Nat) : HG91Depth3Circuit (Fin 2 × Fin n) where
  s := n + 1
  mid := fun idx =>
    if h : idx.val < n then
      { fanin := n - idx.val
        bottoms := fun t =>
          if ht : t.val = 0 then cmpGtSmallGate n ⟨idx.val, h⟩
          else cmpEqSmallGate n ⟨idx.val + t.val, by omega⟩
        φ := fun c => decide (n - idx.val ≤ c) }
    else
      { fanin := n
        bottoms := fun t => cmpEqSmallGate n t
        φ := fun c => decide (n ≤ c) }
  wt := fun _ => 1
  θ := 1

/-- **Depth-3 `MAJ ∘ MAJ ∘ ARB_2` upper bound for `Comparison_n` (`cmpFn_depth3_maj_maj_arb2_ub`):**
`cmpDepth3Circuit n` is a normalized `MAJ ∘ MAJ ∘ ARB_2` circuit of bottom fan-in `2` and size
`≤ (n + 1) ^ 2` computing `cmpFn n`. -/
theorem cmpFn_depth3_maj_maj_arb2_ub (n : Nat) :
    (cmpDepth3Circuit n).IsNormalizedMajTop ∧
    (cmpDepth3Circuit n).IsMajMajArb ∧
    (cmpDepth3Circuit n).BottomFaninLe 2 ∧
    (cmpDepth3Circuit n).size ≤ (n + 1) ^ 2 ∧
    ∀ x y : Fin n → Bool,
      (cmpDepth3Circuit n).eval (nofAssign fun p => if p.val = 0 then x else y) = cmpFn n x y := by
  refine ⟨⟨fun _ => rfl, show (0 : Int) ≤ 1 by decide, by show (1 : Int) ≤ (n + 1 : Nat) + 1; omega⟩,
    ⟨fun _ => rfl, fun idx => ?_⟩, fun idx t => ?_, ?_, fun x y => ?_⟩
  · unfold cmpDepth3Circuit HG91MidGate.IsMaj
    dsimp only
    split_ifs <;> exact ⟨_, rfl⟩
  · revert t
    by_cases h : idx.val < n
    · have hmid_eq : (cmpDepth3Circuit n).mid idx =
          { fanin := n - idx.val
            bottoms := fun t =>
              if ht : t.val = 0 then cmpGtSmallGate n ⟨idx.val, h⟩
              else cmpEqSmallGate n ⟨idx.val + t.val, by omega⟩
            φ := fun c => decide (n - idx.val ≤ c) } := by
        unfold cmpDepth3Circuit; simp [h]
      rw [hmid_eq]
      intro t
      dsimp only
      split_ifs <;> simp [cmpGtSmallGate, cmpEqSmallGate, SmallGate.fanin]
    · have hmid_eq : (cmpDepth3Circuit n).mid idx =
          { fanin := n
            bottoms := fun t => cmpEqSmallGate n t
            φ := fun c => decide (n ≤ c) } := by
        unfold cmpDepth3Circuit; simp [h]
      rw [hmid_eq]
      intro t
      simp [cmpEqSmallGate, SmallGate.fanin]
  · unfold HG91Depth3Circuit.size cmpDepth3Circuit
    dsimp only
    have hsum : ∑ idx : Fin (n + 1),
        (if h : idx.val < n then
          ({ fanin := n - idx.val
             bottoms := fun t =>
               if ht : t.val = 0 then cmpGtSmallGate n ⟨idx.val, h⟩
               else cmpEqSmallGate n ⟨idx.val + t.val, by omega⟩
             φ := fun c => decide (n - idx.val ≤ c) } : HG91MidGate (Fin 2 × Fin n))
        else
          { fanin := n
            bottoms := fun t => cmpEqSmallGate n t
            φ := fun c => decide (n ≤ c) }).fanin ≤ (n + 1) * n := by
      calc _ ≤ ∑ _idx : Fin (n + 1), n := Finset.sum_le_sum fun idx _ => by split_ifs <;> simp
        _ = (n + 1) * n := by simp
    have hsq : (n + 1) ^ 2 = (n + 1) + (n + 1) * n := by ring
    omega
  · apply Bool.eq_iff_iff.mpr
    rw [cmpFn_iff_lex]
    let a : Fin 2 × Fin n → Bool := nofAssign fun p => if p.val = 0 then x else y
    have htop : (cmpDepth3Circuit n).eval a = true ↔
        ∃ idx : Fin (n + 1), ((cmpDepth3Circuit n).mid idx).eval a = true := by
      unfold HG91Depth3Circuit.eval HG91Depth3Circuit.linForm
      simp only [decide_eq_true_eq]
      have hlin : (∑ j : Fin (cmpDepth3Circuit n).s,
            (cmpDepth3Circuit n).wt j * boolInt (((cmpDepth3Circuit n).mid j).eval a)) =
          ∑ j : Fin (n + 1), boolInt (((cmpDepth3Circuit n).mid j).eval a) := by
        refine Finset.sum_congr rfl fun j _ => by simp [cmpDepth3Circuit]
      change (1 : Int) ≤ ∑ j : Fin (cmpDepth3Circuit n).s,
            (cmpDepth3Circuit n).wt j * boolInt (((cmpDepth3Circuit n).mid j).eval a) ↔ _
      rw [hlin]
      constructor
      · intro hge
        by_contra hnone
        push Not at hnone
        have h0 : ∑ idx : Fin (n + 1), boolInt (((cmpDepth3Circuit n).mid idx).eval a) = 0 :=
          Finset.sum_eq_zero fun idx _ => by
            have hf : ((cmpDepth3Circuit n).mid idx).eval a = false :=
              Bool.eq_false_iff.mpr (hnone idx)
            simp [hf, boolInt]
        omega
      · rintro ⟨idx, hidx⟩
        have h1 : (1 : Int) = boolInt (((cmpDepth3Circuit n).mid idx).eval a) := by
          rw [hidx]; rfl
        rw [h1]
        exact Finset.single_le_sum
          (f := fun j : Fin (n + 1) => boolInt (((cmpDepth3Circuit n).mid j).eval a))
          (fun j _ => by cases ((cmpDepth3Circuit n).mid j).eval a <;> decide)
          (Finset.mem_univ idx)
    rw [htop]
    have hmid_all : ∀ g : HG91MidGate (Fin 2 × Fin n), g.φ = (fun c => decide (g.fanin ≤ c)) →
        (g.eval a = true ↔ ∀ t : Fin g.fanin, (g.bottoms t).eval a = true) := by
      intro g hφ
      unfold HG91MidGate.eval HG91MidGate.count
      rw [hφ, decide_eq_true_eq]
      constructor
      · intro hcard t
        have heq : (Finset.univ.filter fun i : Fin g.fanin => (g.bottoms i).eval a = true) =
            Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard)
        have hmem : t ∈ Finset.univ.filter fun i : Fin g.fanin => (g.bottoms i).eval a = true := by
          rw [heq]; exact Finset.mem_univ t
        exact (Finset.mem_filter.mp hmem).2
      · intro hall
        have heq : (Finset.univ.filter fun i : Fin g.fanin => (g.bottoms i).eval a = true) =
            Finset.univ := Finset.filter_true_of_mem fun i _ => hall i
        rw [heq]
        simp
    constructor
    · rintro ⟨idx, hidx⟩
      by_cases hlt : idx.val < n
      · right
        have hmid_eq : (cmpDepth3Circuit n).mid idx =
            { fanin := n - idx.val
              bottoms := fun t =>
                if ht : t.val = 0 then cmpGtSmallGate n ⟨idx.val, hlt⟩
                else cmpEqSmallGate n ⟨idx.val + t.val, by omega⟩
              φ := fun c => decide (n - idx.val ≤ c) } := by
          unfold cmpDepth3Circuit; simp [hlt]
        rw [hmid_eq, hmid_all _ rfl] at hidx
        dsimp only at hidx
        have h0 := hidx ⟨0, by omega⟩
        simp only [↓reduceDIte, cmpGtSmallGate, a, nofAssign, Bool.and_eq_true, Bool.not_eq_true'] at h0
        refine ⟨⟨idx.val, hlt⟩, h0.1, h0.2, fun j hj => ?_⟩
        have hj' : idx.val < j.val := hj
        have ht := hidx ⟨j.val - idx.val, by have := j.isLt; omega⟩
        have hne0 : ¬ j.val - idx.val = 0 := by omega
        simp only [hne0, ↓reduceDIte, cmpEqSmallGate, a, nofAssign, beq_iff_eq] at ht
        simpa [show idx.val + (j.val - idx.val) = j.val by omega] using ht
      · left
        have hmid_eq : (cmpDepth3Circuit n).mid idx =
            { fanin := n
              bottoms := fun t => cmpEqSmallGate n t
              φ := fun c => decide (n ≤ c) } := by
          unfold cmpDepth3Circuit; simp [hlt]
        rw [hmid_eq, hmid_all _ rfl] at hidx
        intro i
        have hi := hidx i
        simpa [cmpEqSmallGate, a, nofAssign] using hi
    · rintro (heq | ⟨i, hxi, hyi, hhi⟩)
      · let idx : Fin (cmpDepth3Circuit n).s := ⟨n, Nat.lt_succ_self n⟩
        refine ⟨idx, ?_⟩
        have hmid_eq : (cmpDepth3Circuit n).mid idx =
            { fanin := n
              bottoms := fun t => cmpEqSmallGate n t
              φ := fun c => decide (n ≤ c) } := by
          unfold cmpDepth3Circuit; simp [idx]
        rw [hmid_eq, hmid_all _ rfl]
        intro t
        simpa [cmpEqSmallGate, a, nofAssign] using heq t
      · let idx : Fin (cmpDepth3Circuit n).s := ⟨i.val, by show i.val < n + 1; omega⟩
        refine ⟨idx, ?_⟩
        have hmid_eq : (cmpDepth3Circuit n).mid idx =
            { fanin := n - i.val
              bottoms := fun t =>
                if ht : t.val = 0 then cmpGtSmallGate n i
                else cmpEqSmallGate n ⟨i.val + t.val, by omega⟩
              φ := fun c => decide (n - i.val ≤ c) } := by
          unfold cmpDepth3Circuit; simp [idx, i.isLt]
        rw [hmid_eq, hmid_all _ rfl]
        intro t
        dsimp only
        by_cases ht0 : t.val = 0
        · simp [ht0, cmpGtSmallGate, a, nofAssign, hxi, hyi]
        · simp only [ht0, ↓reduceDIte, cmpEqSmallGate, a, nofAssign, beq_iff_eq]
          have htlt : t.val < n - i.val := t.isLt
          exact hhi ⟨i.val + t.val, by omega⟩ (show i.val < i.val + t.val by omega)

/-- **Depth-1 `THR` vs. Depth-2 `MAJ ∘ MAJ` Separation (`hg91_thm4_depth1_vs_depth2_parity`):**
for `n ≥ 2`, `PARITY_n` cannot be computed by any depth-1 arbitrary-weight threshold circuit, yet
is computed by a depth-2 unit-weight circuit of `n + 1` gates and `n * n + n` wires. -/
theorem hg91_thm4_depth1_vs_depth2_parity {n : Nat} (hn : 2 ≤ n) :
    (∀ C : PNP.ThresholdGateRestrictionCore.Circuit n, C.depth ≤ 1 →
      ¬ ∀ x, C.eval x = PNP.ThresholdGateRestrictionCore.parity x) ∧
    (∃ C : PNP.ThresholdGateRestrictionCore.Circuit n,
      C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
      ∀ x, C.eval x = PNP.ThresholdGateRestrictionCore.parity x) :=
  ⟨fun C hd hall => PNP.ThresholdGateRestrictionCore.depth_le_one_not_parity hn C hd false
      (fun x => by rw [hall x]; cases PNP.ThresholdGateRestrictionCore.parity x <;> rfl),
   PNP.ThresholdGateRestrictionCore.parity_depth2_linear_gates n⟩

/-! ## Section 2: Arbitrary-Real-Weight Monotone `THR^+ ∘ AND` Lower Bounds (`k`-Clique & `STCONN`) -/

/-- Vertex support of a monotone `AND` gate over `UndirEdge n`. -/
def monoGateVerts {n : Nat} (A : MonoAndGate (UndirEdge n)) : Finset (Fin n) :=
  A.toFinset.biUnion fun e => ({e.val.1, e.val.2} : Finset (Fin n))

/-- A monotone `AND` gate `A` accepts `cliqueGraph S` iff `monoGateVerts A ⊆ S`. -/
theorem monoAndGate_eval_cliqueGraph_iff {n : Nat} (A : MonoAndGate (UndirEdge n))
    (S : Finset (Fin n)) :
    A.eval (cliqueGraph S) = true ↔ monoGateVerts A ⊆ S := by
  rw [MonoAndGate.eval_eq_true_iff]
  unfold monoGateVerts cliqueGraph edgesToGraph
  simp only [mem_cliqueEdges, decide_eq_true_eq, Finset.biUnion_subset, List.mem_toFinset]
  constructor
  · intro h e he
    have := h e he
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · exact this.1
    · rw [Finset.mem_singleton.mp hv2]; exact this.2
  · intro h e he
    exact ⟨h e he (Finset.mem_insert_self _ _),
      h e he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- Exact count of `k`-element subsets of `Fin m` containing a fixed subset `V`: equals
`(m - V.card).choose (k - V.card)` when `V.card ≤ k`. -/
theorem card_powersetCard_superset {m k : Nat} (V : Finset (Fin m)) (hVk : V.card ≤ k) :
    ((Finset.univ : Finset (Fin m)).powersetCard k |>.filter fun S => V ⊆ S).card =
      (m - V.card).choose (k - V.card) := by
  classical
  have hbij : ((Finset.univ : Finset (Fin m)).powersetCard k |>.filter fun S => V ⊆ S).card =
      ((Finset.univ \ V).powersetCard (k - V.card)).card := by
    refine Finset.card_bij (fun S _ => S \ V) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T V := Finset.disjoint_of_subset_left hT.1 disjoint_sdiff_self_left
      refine ⟨T ∪ V, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hVk]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ V),
    Finset.card_univ, Fintype.card_fin]

/-- Complete `c`-partite graph on `Fin n` induced by a vertex coloring `col : Fin n → Fin c`. -/
def coloringUGraph {n c : Nat} (col : Fin n → Fin c) : UGraph n :=
  fun e => decide (col e.val.1 ≠ col e.val.2)

/-- If `col` is injective on `monoGateVerts A`, then `A` accepts `coloringUGraph col`. -/
theorem monoAndGate_eval_coloringUGraph_of_injOn {n c : Nat} (A : MonoAndGate (UndirEdge n))
    (col : Fin n → Fin c) (hinj : Set.InjOn col (monoGateVerts A : Set (Fin n))) :
    A.eval (coloringUGraph col) = true := by
  rw [MonoAndGate.eval_eq_true_iff]
  intro e he
  unfold coloringUGraph
  rw [decide_eq_true_eq]
  intro hcol
  have h1 : e.val.1 ∈ monoGateVerts A :=
    Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, Finset.mem_insert_self _ _⟩
  have h2 : e.val.2 ∈ monoGateVerts A :=
    Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  exact ne_of_lt e.property (hinj h1 h2 hcol)

/-- Exact count of colorings `col : Fin m → Fin c` that are injective on a fixed subset `V`:
equals `c.descFactorial V.card * c ^ (m - V.card)`. -/
theorem card_colorings_injOn {m c : Nat} (V : Finset (Fin m)) :
    (Finset.univ.filter fun col : Fin m → Fin c => Set.InjOn col (V : Set (Fin m))).card =
      c.descFactorial V.card * c ^ (m - V.card) := by
  classical
  let α := {u : Fin m // u ∈ V}
  let β := {u : Fin m // u ∉ V}
  let e : {col : Fin m → Fin c // Set.InjOn col (V : Set (Fin m))} ≃ ((α ↪ Fin c) × (β → Fin c)) :=
    { toFun := fun ⟨col, hcol⟩ =>
        (⟨fun u => col u.val, fun a b h => Subtype.ext (hcol a.property b.property h)⟩,
         fun u => col u.val)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun u => if hu : u ∈ V then f ⟨u, hu⟩ else g ⟨u, hu⟩, by
          intro a ha b hb h
          simp only [Finset.mem_coe] at ha hb
          simp only [ha, hb, ↓reduceDIte] at h
          exact congrArg Subtype.val (f.injective h)⟩
      left_inv := fun ⟨col, _⟩ => by
        apply Subtype.ext
        funext u
        by_cases hu : u ∈ V
        · simp only [hu, ↓reduceDIte]; rfl
        · simp only [hu, ↓reduceDIte]
      right_inv := fun ⟨f, g⟩ =>
        Prod.ext (DFunLike.ext _ _ fun u => by simp)
          (funext fun u => by simp [u.property]) }
  have hcard1 : (Finset.univ.filter fun col : Fin m → Fin c => Set.InjOn col (V : Set (Fin m))).card =
      Fintype.card {col : Fin m → Fin c // Set.InjOn col (V : Set (Fin m))} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun]
  have hα : Fintype.card α = V.card := Fintype.card_coe V
  have hβ : Fintype.card β = m - V.card := by
    have hcomp : Fintype.card β = (Finset.univ \ V).card := by
      rw [Fintype.card_subtype]
      congr 1; ext u; simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin]
  rw [hα, hβ, Fintype.card_fin]

/-- Elementary binomial absorption identity: `(n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1)`. -/
private theorem succ_mul_choose_eq_hg : ∀ n k : Nat,
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
      simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_eq_hg n k
      have ih2 := succ_mul_choose_eq_hg n (k + 1)
      have h1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      have h2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      rw [h1, h2]
      nlinarith

/-- Exact binomial-descending-factorial identity:
`m.choose k * k.descFactorial v = (m - v).choose (k - v) * m.descFactorial v`. -/
private theorem choose_mul_descFactorial {m k v : Nat} (hvk : v ≤ k) (hkm : k ≤ m) :
    m.choose k * k.descFactorial v = (m - v).choose (k - v) * m.descFactorial v := by
  induction v with
  | zero => simp
  | succ v ih =>
      have ih' := ih (Nat.le_of_succ_le hvk)
      have h1 : k.descFactorial (v + 1) = (k - v) * k.descFactorial v := by
        rw [Nat.descFactorial_succ, Nat.mul_comm]
      have h2 : m.descFactorial (v + 1) = (m - v) * m.descFactorial v := by
        rw [Nat.descFactorial_succ, Nat.mul_comm]
      have h3 : (m - v).choose (k - v) * (k - v) = (m - v) * (m - (v + 1)).choose (k - (v + 1)) := by
        have hm1 : m - v = (m - (v + 1)) + 1 := by omega
        have hk1 : k - v = (k - (v + 1)) + 1 := by omega
        rw [hm1, hk1]
        have := succ_mul_choose_eq_hg (m - (v + 1)) (k - (v + 1))
        linarith
      calc m.choose k * k.descFactorial (v + 1)
          = (k - v) * (m.choose k * k.descFactorial v) := by rw [h1]; ring
        _ = (k - v) * ((m - v).choose (k - v) * m.descFactorial v) := by rw [ih']
        _ = ((m - v).choose (k - v) * (k - v)) * m.descFactorial v := by ring
        _ = ((m - v) * (m - (v + 1)).choose (k - (v + 1))) * m.descFactorial v := by rw [h3]
        _ = (m - (v + 1)).choose (k - (v + 1)) * m.descFactorial (v + 1) := by rw [h2]; ring

/-- Elementary bound `v + 1 ≤ 2 ^ v` for all `v ≥ 1`. -/
private theorem add_one_le_two_pow {v : Nat} (hv : 1 ≤ v) : v + 1 ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ v hv ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Descending factorial lower bound: `(m - v + 1) ^ v ≤ m.descFactorial v` for `v ≤ m`. -/
private theorem pow_le_descFactorial {m v : Nat} (hvm : v ≤ m) :
    (m - v + 1) ^ v ≤ m.descFactorial v := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [Nat.descFactorial_succ, Nat.pow_succ, Nat.mul_comm _ (m - (v + 1) + 1)]
      have hstep : (m - (v + 1) + 1) ^ v ≤ (m - v + 1) ^ v :=
        Nat.pow_le_pow_left (by omega) v
      exact Nat.mul_le_mul (by omega) (hstep.trans (ih (by omega)))

/-- **Pure-`Nat` small-gate averaging inequality for `k`-cliques vs. `(k - 1)`-colorings:**
for `k ≥ 2`, `3 * k ≤ m`, and `v ≤ k - 1`, a gate on `v` vertices has acceptance rate on uniform
`k`-cliques at most its acceptance rate on uniform `(k - 1)`-colorings. -/
theorem clique_vs_coloring_rate_ineq {m k v : Nat} (hk : 2 ≤ k) (hmk : 3 * k ≤ m)
    (hv : v ≤ k - 1) :
    (m - v).choose (k - v) * (k - 1) ^ m ≤
      m.choose k * ((k - 1).descFactorial v * (k - 1) ^ (m - v)) := by
  rcases Nat.eq_zero_or_pos v with rfl | hvpos
  · simp
  · have hpow_split : (k - 1) ^ m = (k - 1) ^ v * (k - 1) ^ (m - v) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow_split, ← Nat.mul_assoc, ← Nat.mul_assoc]
    refine Nat.mul_le_mul_right ((k - 1) ^ (m - v)) ?_
    -- Show `(m - v).choose (k - v) * (k - 1) ^ v ≤ m.choose k * (k - 1).descFactorial v`.
    have hkd_pos : 0 < k.descFactorial v :=
      Nat.descFactorial_pos.mpr (by omega)
    apply Nat.le_of_mul_le_mul_right _ hkd_pos
    have hident := choose_mul_descFactorial (m := m) (k := k) (v := v) (by omega) (by omega)
    -- Rewrite RHS using `m.choose k * k.descFactorial v = (m - v).choose (k - v) * m.descFactorial v`.
    have hrhs : m.choose k * (k - 1).descFactorial v * k.descFactorial v =
        (m - v).choose (k - v) * (m.descFactorial v * (k - 1).descFactorial v) := by
      calc m.choose k * (k - 1).descFactorial v * k.descFactorial v
          = (m.choose k * k.descFactorial v) * (k - 1).descFactorial v := by ring
        _ = (m - v).choose (k - v) * m.descFactorial v * (k - 1).descFactorial v := by rw [hident]
        _ = (m - v).choose (k - v) * (m.descFactorial v * (k - 1).descFactorial v) := by ring
    rw [hrhs, Nat.mul_assoc]
    refine Nat.mul_le_mul_left ((m - v).choose (k - v)) ?_
    -- Cancel `(k - 1).descFactorial (v - 1)` from `k.descFactorial v` and `(k - 1).descFactorial v`.
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    have hk_df : k.descFactorial (v' + 1) = k * (k - 1).descFactorial v' := by
      have hk1 : k = (k - 1) + 1 := by omega
      have h := Nat.succ_descFactorial_succ (k - 1) v'
      rwa [← hk1] at h
    have hkm1_df : (k - 1).descFactorial (v' + 1) = (k - 1 - v') * (k - 1).descFactorial v' := by
      rw [Nat.descFactorial_succ]
    rw [hk_df, hkm1_df]
    have hcancel : (k - 1) ^ (v' + 1) * k ≤ m.descFactorial (v' + 1) * (k - 1 - v') := by
      have h2v : v' + 2 ≤ 2 ^ (v' + 1) := add_one_le_two_pow (Nat.succ_pos v')
      have hk_le : k ≤ 2 ^ (v' + 1) * (k - 1 - v') := by
        have hkv : 1 ≤ k - 1 - v' := by omega
        have hmul : (2 ^ (v' + 1) - 1) * 1 ≤ (2 ^ (v' + 1) - 1) * (k - 1 - v') :=
          Nat.mul_le_mul_left _ hkv
        have hsplit : 2 ^ (v' + 1) * (k - 1 - v') =
            (k - 1 - v') + (2 ^ (v' + 1) - 1) * (k - 1 - v') := by
          have h1 : 1 ≤ 2 ^ (v' + 1) := Nat.one_le_two_pow
          calc 2 ^ (v' + 1) * (k - 1 - v') = (1 + (2 ^ (v' + 1) - 1)) * (k - 1 - v') := by
                rw [Nat.add_sub_cancel' h1]
            _ = (k - 1 - v') + (2 ^ (v' + 1) - 1) * (k - 1 - v') := by
                rw [Nat.add_mul, Nat.one_mul]
        omega
      have hmdf : (2 * k) ^ (v' + 1) ≤ m.descFactorial (v' + 1) := by
        refine (Nat.pow_le_pow_left ?_ (v' + 1)).trans (pow_le_descFactorial (by omega))
        omega
      calc (k - 1) ^ (v' + 1) * k ≤ k ^ (v' + 1) * k :=
            Nat.mul_le_mul_right k (Nat.pow_le_pow_left (Nat.sub_le k 1) _)
        _ ≤ k ^ (v' + 1) * (2 ^ (v' + 1) * (k - 1 - v')) := Nat.mul_le_mul_left _ hk_le
        _ = (2 * k) ^ (v' + 1) * (k - 1 - v') := by rw [Nat.mul_pow]; ring
        _ ≤ m.descFactorial (v' + 1) * (k - 1 - v') := Nat.mul_le_mul_right _ hmdf
    calc (k - 1) ^ (v' + 1) * (k * (k - 1).descFactorial v')
        = ((k - 1) ^ (v' + 1) * k) * (k - 1).descFactorial v' := by ring
      _ ≤ (m.descFactorial (v' + 1) * (k - 1 - v')) * (k - 1).descFactorial v' :=
          Nat.mul_le_mul_right _ hcancel
      _ = m.descFactorial (v' + 1) * ((k - 1 - v') * (k - 1).descFactorial v') := by ring

/-- **HG91 Theorem 5a (Arbitrary-Real-Weight Monotone `THR^+ ∘ AND` Lower Bound for `k`-Clique,
`real_mono_thr_and_kclique_lb`):** for every `k ≥ 2` and `3 * k ≤ n`, every arbitrary-real-weight
monotone depth-2 `THR^+ ∘ AND` circuit (`0 ≤ wt j : ℝ`, no weight bound, unbounded bottom fan-in)
separating `k`-cliques from `(k - 1)`-colorings satisfies
`n.choose (3 * k) ≤ C.s * (n - k).choose (2 * k)` and `(n / (3 * k)) ^ k ≤ C.s`. -/
theorem real_mono_thr_and_kclique_lb {n k : Nat} (hk : 2 ≤ k) (hnk : 3 * k ≤ n)
    (C : RealMonoThrAndCircuit (UndirEdge n))
    (hpos : ∀ S : Finset (Fin n), S.card = k → C.θ ≤ C.linForm (cliqueGraph S))
    (hneg : ∀ col : Fin n → Fin (k - 1), C.linForm (coloringUGraph col) < C.θ) :
    n.choose (3 * k) ≤ C.s * (n - k).choose (2 * k) ∧ (n / (3 * k)) ^ k ≤ C.s := by
  classical
  have hchoose : n.choose (3 * k) ≤ C.s * (n - k).choose (2 * k) := by
    by_contra hlt
    push Not at hlt
    -- Pick a `k`-subset `T j ⊆ monoGateVerts (C.ands j)` for each heavy gate.
    let heavy : Finset (Fin C.s) := Finset.univ.filter fun j => k ≤ (monoGateVerts (C.ands j)).card
    have hexT : ∀ j : Fin C.s, ∃ T : Finset (Fin n),
        T.card = k ∧ (k ≤ (monoGateVerts (C.ands j)).card → T ⊆ monoGateVerts (C.ands j)) := by
      intro j
      by_cases hj : k ≤ (monoGateVerts (C.ands j)).card
      · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hj
        exact ⟨T, hTcard, fun _ => hTsub⟩
      · obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
          (by simp; omega : k ≤ (Finset.univ : Finset (Fin n)).card)
        exact ⟨T, hTcard, fun h => absurd h hj⟩
    choose T hTcard hTsub using hexT
    let allU := (Finset.univ : Finset (Fin n)).powersetCard (3 * k)
    let badU := heavy.biUnion fun j => allU.filter fun U => T j ⊆ U
    have hbad_lt : badU.card < allU.card := by
      have h1 : badU.card ≤ ∑ j ∈ heavy, (allU.filter fun U => T j ⊆ U).card :=
        Finset.card_biUnion_le
      have h2 : ∑ j ∈ heavy, (allU.filter fun U => T j ⊆ U).card =
          heavy.card * (n - k).choose (2 * k) := by
        have heach : ∀ j ∈ heavy, (allU.filter fun U => T j ⊆ U).card = (n - k).choose (2 * k) := by
          intro j _
          have hc := card_powersetCard_superset (m := n) (k := 3 * k) (T j) (by rw [hTcard j]; omega)
          rw [hTcard j, show 3 * k - k = 2 * k by omega] at hc
          exact hc
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
      have h3 : heavy.card ≤ C.s := (Finset.card_le_univ heavy).trans (by simp)
      have hall : allU.card = n.choose (3 * k) := by simp [allU, Finset.card_powersetCard]
      rw [hall]
      calc badU.card ≤ heavy.card * (n - k).choose (2 * k) := h2 ▸ h1
        _ ≤ C.s * (n - k).choose (2 * k) := Nat.mul_le_mul_right _ h3
        _ < n.choose (3 * k) := hlt
    have hexU : ∃ U ∈ allU, U ∉ badU := by
      by_contra hsub
      push Not at hsub
      have := Finset.card_le_card (show allU ⊆ badU from hsub)
      omega
    obtain ⟨U, hUmem, hUnotbad⟩ := hexU
    have hUcard : U.card = 3 * k := (Finset.mem_powersetCard.mp hUmem).2
    have hno_heavy : ∀ j : Fin C.s, monoGateVerts (C.ands j) ⊆ U →
        (monoGateVerts (C.ands j)).card ≤ k - 1 := by
      intro j hsub
      by_contra hge
      have hkj : k ≤ (monoGateVerts (C.ands j)).card := by omega
      apply hUnotbad
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩,
        Finset.mem_filter.mpr ⟨hUmem, (hTsub j hkj).trans hsub⟩⟩
    -- Identify `U ≃ Fin (3 * k)` and restrict `C` to graphs supported on `U`.
    let eqU : Fin (3 * k) ≃ {u : Fin n // u ∈ U} :=
      (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    let emb : Fin (3 * k) ↪ Fin n :=
      ⟨fun i => (eqU i).val, fun a b h => eqU.injective (Subtype.ext h)⟩
    let liftGraph : UGraph (3 * k) → UGraph n := fun G e =>
      if h : e.val.1 ∈ U ∧ e.val.2 ∈ U then
        G (mkUndirEdge (eqU.symm ⟨e.val.1, h.1⟩) (eqU.symm ⟨e.val.2, h.2⟩)
          (fun heq => ne_of_lt e.property (congrArg Subtype.val (eqU.symm.injective heq))))
      else false
    have hlift_clique : ∀ S : Finset (Fin (3 * k)),
        liftGraph (cliqueGraph S) = cliqueGraph (S.map emb) := by
      intro S
      funext e
      unfold liftGraph cliqueGraph edgesToGraph
      by_cases hU : e.val.1 ∈ U ∧ e.val.2 ∈ U
      · rw [dite_eq_left_of_eq_true (eq_true hU)]
        simp only [mem_cliqueEdges, decide_eq_decide]
        have hmk : ∀ (a b : Fin (3 * k)) (hab : a ≠ b),
            (mkUndirEdge a b hab).val.1 ∈ S ∧ (mkUndirEdge a b hab).val.2 ∈ S ↔ a ∈ S ∧ b ∈ S := by
          intro a b hab; unfold mkUndirEdge; split_ifs <;> [exact Iff.rfl; exact and_comm]
        rw [hmk]
        have hmem : ∀ u (hu : u ∈ U), eqU.symm ⟨u, hu⟩ ∈ S ↔ u ∈ S.map emb := by
          intro u hu
          rw [Finset.mem_map]
          constructor
          · intro h
            exact ⟨eqU.symm ⟨u, hu⟩, h, congrArg Subtype.val (eqU.apply_symm_apply ⟨u, hu⟩)⟩
          · rintro ⟨a, ha, hau⟩
            have : eqU.symm ⟨u, hu⟩ = a := by
              apply eqU.injective
              rw [eqU.apply_symm_apply]
              exact Subtype.ext hau.symm
            rwa [this]
        rw [hmem e.val.1 hU.1, hmem e.val.2 hU.2]
      · simp only [hU, ↓reduceDIte, mem_cliqueEdges]
        symm
        apply decide_eq_false
        intro ⟨h1, h2⟩
        apply hU
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h1
        obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
        exact ⟨ha ▸ (eqU a).property, hb ▸ (eqU b).property⟩
    let extCol : (Fin (3 * k) → Fin (k - 1)) → (Fin n → Fin (k - 1)) := fun col u =>
      if hu : u ∈ U then col (eqU.symm ⟨u, hu⟩) else ⟨0, by omega⟩
    have hlift_col : ∀ (col : Fin (3 * k) → Fin (k - 1)) (e : UndirEdge n),
        liftGraph (coloringUGraph col) e = true → coloringUGraph (extCol col) e = true := by
      intro col e he
      unfold liftGraph at he
      split_ifs at he with hU
      unfold coloringUGraph at he ⊢
      rw [decide_eq_true_eq] at he ⊢
      simp only [extCol, hU.1, hU.2, ↓reduceDIte]
      intro hEq
      apply he
      unfold mkUndirEdge
      split_ifs
      · exact hEq
      · exact hEq.symm
    -- Positive sample `P`: `k`-cliques inside `Fin (3 * k)`.
    -- Negative sample `N`: `(k - 1)`-colorings of `Fin (3 * k)`.
    let P := (Finset.univ : Finset (Fin (3 * k))).powersetCard k
    let N : Finset (Fin (3 * k) → Fin (k - 1)) := Finset.univ
    have hPne : P.Nonempty := by
      obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (3 * k)))) (n := k) (by simp; omega)
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    have hNne : N.Nonempty := ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
    have hdisc := real_mono_discriminator_exists P N hPne hNne
      (fun j S => (C.ands j).eval (liftGraph (cliqueGraph S)))
      (fun j col => (C.ands j).eval (liftGraph (coloringUGraph col)))
      C.wt C.wtNonneg C.θ
      (fun S hS => by
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hmap := hpos (S.map emb) (by rw [Finset.card_map, hScard])
        simpa only [RealMonoThrAndCircuit.linForm, hlift_clique S] using hmap)
      (fun col _ => by
        have hneg' := hneg (extCol col)
        have hle : C.linForm (liftGraph (coloringUGraph col)) ≤ C.linForm (coloringUGraph (extCol col)) := by
          unfold RealMonoThrAndCircuit.linForm
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (C.wtNonneg j)
          by_cases hj : (C.ands j).eval (liftGraph (coloringUGraph col)) = true
          · rw [hj, MonoAndGate.eval_mono _ (hlift_col col) hj]
          · have hf : (C.ands j).eval (liftGraph (coloringUGraph col)) = false :=
              Bool.eq_false_iff.mpr hj
            rw [hf]
            cases (C.ands j).eval (coloringUGraph (extCol col)) <;> simp [boolReal]
        exact lt_of_le_of_lt hle hneg')
    obtain ⟨j, _, hstrict⟩ := hdisc
    by_cases hsubU : monoGateVerts (C.ands j) ⊆ U
    · -- Surviving gate `j`: pull its vertex support back to `V ⊆ Fin (3 * k)` with `V.card ≤ k - 1`.
      let V : Finset (Fin (3 * k)) := Finset.univ.filter fun i => emb i ∈ monoGateVerts (C.ands j)
      have hemb_symm : ∀ (u : Fin n) (hu : u ∈ U), emb (eqU.symm ⟨u, hu⟩) = u := fun u hu => by
        show (eqU (eqU.symm ⟨u, hu⟩)).val = u
        rw [Equiv.apply_symm_apply]
      have hVmap : V.map emb = monoGateVerts (C.ands j) := by
        ext u
        simp only [Finset.mem_map, V, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hu
          exact ⟨eqU.symm ⟨u, hsubU hu⟩, by rw [hemb_symm u (hsubU hu)]; exact hu,
            hemb_symm u (hsubU hu)⟩
      have hVcard : V.card ≤ k - 1 := by
        have := hno_heavy j hsubU
        rwa [← hVmap, Finset.card_map] at this
      have hPcnt : (P.filter fun S => (C.ands j).eval (liftGraph (cliqueGraph S)) = true).card =
          (3 * k - V.card).choose (k - V.card) := by
        have heq : (P.filter fun S => (C.ands j).eval (liftGraph (cliqueGraph S)) = true) =
            (P.filter fun S => V ⊆ S) := by
          ext S
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          rw [hlift_clique S, monoAndGate_eval_cliqueGraph_iff, ← hVmap]
          exact Finset.map_subset_map
        rw [heq]
        exact card_powersetCard_superset V (by omega)
      have hNcnt : (k - 1).descFactorial V.card * (k - 1) ^ (3 * k - V.card) ≤
          (N.filter fun col => (C.ands j).eval (liftGraph (coloringUGraph col)) = true).card := by
        rw [← card_colorings_injOn V]
        refine Finset.card_le_card fun col hcol => ?_
        rw [Finset.mem_filter] at hcol ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [MonoAndGate.eval_eq_true_iff]
        intro e he
        have h1 : e.val.1 ∈ monoGateVerts (C.ands j) :=
          Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, Finset.mem_insert_self _ _⟩
        have h2 : e.val.2 ∈ monoGateVerts (C.ands j) :=
          Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hu1 : e.val.1 ∈ U := hsubU h1
        have hu2 : e.val.2 ∈ U := hsubU h2
        unfold liftGraph
        simp only [hu1, hu2, and_self, ↓reduceDIte]
        unfold coloringUGraph
        rw [decide_eq_true_eq]
        let i1 := eqU.symm ⟨e.val.1, hu1⟩
        let i2 := eqU.symm ⟨e.val.2, hu2⟩
        have hi1 : i1 ∈ V := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hemb_symm e.val.1 hu1]; exact h1⟩
        have hi2 : i2 ∈ V := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hemb_symm e.val.2 hu2]; exact h2⟩
        have hine : i1 ≠ i2 := fun h => ne_of_lt e.property
          (congrArg Subtype.val (eqU.symm.injective h))
        have hcolne : col i1 ≠ col i2 := fun hc => hine (hcol.2 hi1 hi2 hc)
        unfold mkUndirEdge
        split_ifs
        · exact hcolne
        · exact Ne.symm hcolne
      have hPcard : P.card = (3 * k).choose k := by simp [P, Finset.card_powersetCard]
      have hNcard : N.card = (k - 1) ^ (3 * k) := by simp [N]
      have hineq := clique_vs_coloring_rate_ineq (m := 3 * k) hk (le_refl _) hVcard
      have hnat : N.card * (P.filter fun S => (C.ands j).eval (liftGraph (cliqueGraph S)) = true).card ≤
          P.card * (N.filter fun col => (C.ands j).eval (liftGraph (coloringUGraph col)) = true).card := by
        rw [hPcard, hNcard, hPcnt, Nat.mul_comm ((k - 1) ^ (3 * k))]
        exact hineq.trans (Nat.mul_le_mul_left _ hNcnt)
      have hreal : (N.card : ℝ) * ((P.filter fun S =>
            (C.ands j).eval (liftGraph (cliqueGraph S)) = true).card : ℝ) ≤
          (P.card : ℝ) * ((N.filter fun col =>
            (C.ands j).eval (liftGraph (coloringUGraph col)) = true).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    · -- Dead gate `j`: has a vertex outside `U`, so it never fires on any clique inside `U`!
      have hPzero : (P.filter fun S => (C.ands j).eval (liftGraph (cliqueGraph S)) = true).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_false_of_mem
        intro S _ hev
        rw [hlift_clique S, monoAndGate_eval_cliqueGraph_iff] at hev
        apply hsubU
        intro u hu
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hev hu)
        exact (eqU a).property
      rw [hPzero] at hstrict
      simp only [Nat.cast_zero, mul_zero] at hstrict
      have hnn : (0 : ℝ) ≤ (P.card : ℝ) * ((N.filter fun col =>
          (C.ands j).eval (liftGraph (coloringUGraph col)) = true).card : ℝ) := by positivity
      linarith
  refine ⟨hchoose, ?_⟩
  -- Deduce `(n / (3 * k)) ^ k ≤ C.s` from `n.choose (3 * k) ≤ C.s * (n - k).choose (2 * k)`.
  have hratio : (n / (3 * k)) ^ k * (n - k).choose (2 * k) ≤ n.choose (3 * k) := by
    have hident := choose_mul_descFactorial (m := n) (k := 3 * k) (v := k) (by omega) hnk
    rw [show 3 * k - k = 2 * k by omega] at hident
    have hdf_pos : 0 < (3 * k).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
    apply Nat.le_of_mul_le_mul_right _ hdf_pos
    rw [hident, Nat.mul_assoc]
    have hterm : (n / (3 * k)) ^ k * (3 * k).descFactorial k ≤ n.descFactorial k := by
      have hgen : ∀ v : Nat, v ≤ k → (n / (3 * k)) ^ v * (3 * k).descFactorial v ≤ n.descFactorial v := by
        intro v hv
        induction v with
        | zero => simp
        | succ v ih =>
            rw [Nat.pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
            have hq : n / (3 * k) * (3 * k - v) ≤ n - v := by
              have hq1 : 1 ≤ n / (3 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have hqmul : n / (3 * k) * (3 * k) ≤ n := Nat.div_mul_le_self n (3 * k)
              have hsub : n / (3 * k) * (3 * k - v) + n / (3 * k) * v = n / (3 * k) * (3 * k) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have hvle : v ≤ n / (3 * k) * v := Nat.le_mul_of_pos_left v hq1
              omega
            calc (n / (3 * k)) ^ v * (n / (3 * k)) * ((3 * k - v) * (3 * k).descFactorial v)
                = (n / (3 * k) * (3 * k - v)) * ((n / (3 * k)) ^ v * (3 * k).descFactorial v) := by ring
              _ ≤ (n - v) * n.descFactorial v := Nat.mul_le_mul hq (ih (by omega))
      exact hgen k (le_refl k)
    calc (n / (3 * k)) ^ k * ((n - k).choose (2 * k) * (3 * k).descFactorial k)
        = (n - k).choose (2 * k) * ((n / (3 * k)) ^ k * (3 * k).descFactorial k) := by ring
      _ ≤ (n - k).choose (2 * k) * n.descFactorial k := Nat.mul_le_mul_left _ hterm
  have hposC : 0 < (n - k).choose (2 * k) := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (hratio.trans hchoose) hposC

/-- **Exponential `2 ^ k` Corollary for Arbitrary-Real-Weight Monotone `THR^+ ∘ AND` on `k`-Clique
(`real_mono_thr_and_kclique_exp_lb`):** at `n = 6 * k` (`k ≥ 2`), every arbitrary-real-weight
monotone `THR^+ ∘ AND` circuit separating `k`-cliques from `(k - 1)`-colorings has size
`2 ^ k ≤ C.s` (`2 ^ (n / 6)`). -/
theorem real_mono_thr_and_kclique_exp_lb {k : Nat} (hk : 2 ≤ k)
    (C : RealMonoThrAndCircuit (UndirEdge (6 * k)))
    (hpos : ∀ S : Finset (Fin (6 * k)), S.card = k → C.θ ≤ C.linForm (cliqueGraph S))
    (hneg : ∀ col : Fin (6 * k) → Fin (k - 1), C.linForm (coloringUGraph col) < C.θ) :
    2 ^ k ≤ C.s := by
  have h := (real_mono_thr_and_kclique_lb hk (by omega) C hpos hneg).2
  have hdiv : 6 * k / (3 * k) = 2 := by
    have : 6 * k = 2 * (3 * k) := by ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rwa [hdiv] at h

/-- Target internal vertex in layer `r : Fin (L - 1)` touched by an edge in edge-layer `r` of
`layeredSTConn L W`. -/
def layeredEdgeVertex {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (e : Fin (layeredNumVars L W)) : Fin (L - 1) × Fin W :=
  if hw : e.val < W then (⟨0, by omega⟩, ⟨e.val, hw⟩)
  else if hmid : e.val < W + (L - 2) * (W * W) then
    let idx := e.val - W
    let i := idx / (W * W)
    let rem := idx % (W * W)
    (⟨1 + i, by
      have hWW : 0 < W * W := Nat.mul_pos hW hW
      have hi : i < L - 2 := (Nat.div_lt_iff_lt_mul hWW).mpr (by omega)
      omega⟩,
     ⟨rem % W, Nat.mod_lt _ hW⟩)
  else (⟨L - 2, by omega⟩, ⟨e.val - (W + (L - 2) * (W * W)), by
    have := e.isLt; unfold layeredNumVars at this; omega⟩)

/-- A single `s-t` path assignment in `layeredSTConn L W` specified by internal vertices
`p : Fin (L - 1) → Fin W`. -/
def layeredPathAssign {L W : Nat} (hL : 2 ≤ L) (p : Fin (L - 1) → Fin W) :
    Assignment (layeredNumVars L W) := fun e =>
  decide (e = layeredStartVar L W (p ⟨0, by omega⟩) ∨
    e = layeredEndVar L W (p ⟨L - 2, by omega⟩) ∨
    ∃ i : Fin (L - 2), e = layeredMidVar L W i (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩))

/-- Every `layeredPathAssign` evaluates `layeredSTConn L W` to `true`. -/
theorem layeredSTConn_layeredPathAssign {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (p : Fin (L - 1) → Fin W) :
    layeredSTConn L W hL hW (layeredPathAssign hL p) = true := by
  have hreach : ∀ (d : Nat) (hd : d < L - 1),
      layeredReachAt (layeredPathAssign hL p) d hd (p ⟨d, hd⟩) = true := by
    intro d
    induction d with
    | zero =>
        intro hd
        simp [layeredReachAt, layeredPathAssign]
    | succ d ih =>
        intro hd
        dsimp only [layeredReachAt]
        refine List.any_eq_true.mpr ⟨p ⟨d, by omega⟩, List.mem_finRange _,
          Bool.and_eq_true_iff.mpr ⟨ih (by omega), ?_⟩⟩
        unfold layeredPathAssign
        rw [decide_eq_true_eq]
        exact Or.inr (Or.inr ⟨⟨d, by omega⟩, rfl⟩)
  unfold layeredSTConn
  refine List.any_eq_true.mpr ⟨p ⟨L - 2, by omega⟩, List.mem_finRange _,
    Bool.and_eq_true_iff.mpr ⟨hreach (L - 2) (by omega), by simp [layeredPathAssign]⟩⟩

/-- Single-layer-cut assignment in `layeredSTConn L W`: all edges present except edge-layer `r`. -/
def layeredLayerCutAssign {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W) (r : Fin L) :
    Assignment (layeredNumVars L W) := fun e =>
  decide (layeredVarLayer hL hW e ≠ r)

/-- Every `layeredLayerCutAssign` evaluates `layeredSTConn L W` to `false`. -/
theorem layeredSTConn_layeredLayerCutAssign {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W) (r : Fin L) :
    layeredSTConn L W hL hW (layeredLayerCutAssign hL hW r) = false := by
  have hblock : ∀ (d : Nat) (hd : d < L - 1), r.val ≤ d →
      ∀ w : Fin W, layeredReachAt (layeredLayerCutAssign hL hW r) d hd w = false := by
    intro d
    induction d with
    | zero =>
        intro hd hr0 w
        have hr : r = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp [layeredReachAt, layeredLayerCutAssign, hr]
    | succ d ih =>
        intro hd hrd w
        dsimp only [layeredReachAt]
        apply Bool.eq_false_iff.mpr
        intro htrue
        obtain ⟨u, _, hpair⟩ := List.any_eq_true.mp htrue
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
        by_cases hreq : r.val = d + 1
        · have hr : r = ⟨1 + d, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp [layeredLayerCutAssign, hr] at h2
        · have hle : r.val ≤ d := by omega
          rw [ih (by omega) hle u] at h1
          cases h1
  unfold layeredSTConn
  apply Bool.eq_false_iff.mpr
  intro htrue
  obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp htrue
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
  by_cases hrlast : r.val = L - 1
  · have hr : r = ⟨L - 1, by omega⟩ := Fin.ext hrlast
    simp [layeredLayerCutAssign, hr] at h2
  · have hrlt : r.val < L := r.isLt
    rw [hblock (L - 2) (by omega) (by omega) w] at h1
    cases h1

/-- If `layeredPathAssign hL p` activates edge `e`, then `p` must pass through `layeredEdgeVertex e`. -/
theorem layeredPathAssign_eq_true_imp_vertex {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (p : Fin (L - 1) → Fin W) (e : Fin (layeredNumVars L W))
    (he : layeredPathAssign hL p e = true) :
    p (layeredEdgeVertex hL hW e).1 = (layeredEdgeVertex hL hW e).2 := by
  unfold layeredPathAssign at he
  rw [decide_eq_true_eq] at he
  rcases he with rfl | rfl | ⟨i, rfl⟩
  · unfold layeredEdgeVertex layeredStartVar
    simp [(p ⟨0, by omega⟩).isLt]
  · unfold layeredEdgeVertex layeredEndVar
    have h1 : ¬ W + (L - 2) * (W * W) + (p ⟨L - 2, by omega⟩).val < W := by omega
    have h2 : ¬ W + (L - 2) * (W * W) + (p ⟨L - 2, by omega⟩).val < W + (L - 2) * (W * W) := by omega
    simp [h1, h2]
  · unfold layeredEdgeVertex layeredMidVar
    have hWW : 0 < W * W := Nat.mul_pos hW hW
    set u := p ⟨i.val, by omega⟩
    set v := p ⟨i.val + 1, by omega⟩
    have huv : u.val * W + v.val < W * W := by
      have h1 : u.val * W + v.val < (u.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right W u.isLt)
    have hmid : W + i.val * (W * W) + u.val * W + v.val < W + (L - 2) * (W * W) := by
      have h1 : i.val * (W * W) + (u.val * W + v.val) < (i.val + 1) * (W * W) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (i.val + 1) * (W * W) ≤ (L - 2) * (W * W) := Nat.mul_le_mul_right _ i.isLt
      omega
    have hnotW : ¬ W + i.val * (W * W) + u.val * W + v.val < W := by omega
    simp only [hnotW, hmid, ↓reduceDIte]
    have hsub : W + i.val * (W * W) + u.val * W + v.val - W = i.val * (W * W) + (u.val * W + v.val) := by
      omega
    have hdiv : (W + i.val * (W * W) + u.val * W + v.val - W) / (W * W) = i.val := by
      rw [hsub, Nat.mul_comm i.val (W * W), Nat.mul_add_div hWW, Nat.div_eq_of_lt huv, Nat.add_zero]
    have hrem : (W + i.val * (W * W) + u.val * W + v.val - W) % (W * W) = u.val * W + v.val := by
      rw [hsub, Nat.mul_comm i.val (W * W), Nat.mul_add_mod, Nat.mod_eq_of_lt huv]
    have hmodW : (u.val * W + v.val) % W = v.val := by
      rw [Nat.mul_comm u.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simp only [hdiv, hrem, hmodW, Fin.eta]
    have hidx : (⟨1 + i.val, by have := i.isLt; omega⟩ : Fin (L - 1)) =
        ⟨i.val + 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]

/-- Exact central-binomial halving identity: `2 * (2 * L - 1).choose (L - 1) = (2 * L).choose L`
for `1 ≤ L`. -/
private theorem two_mul_choose_pred_eq {L : Nat} (hL : 1 ≤ L) :
    2 * (2 * L - 1).choose (L - 1) = (2 * L).choose L := by
  have h := succ_mul_choose_eq_hg (2 * L - 1) (L - 1)
  have h1 : 2 * L - 1 + 1 = 2 * L := by omega
  have h2 : L - 1 + 1 = L := by omega
  rw [h1, h2] at h
  have h3 : L * ((2 * L).choose L) = L * (2 * (2 * L - 1).choose (L - 1)) := by
    calc L * ((2 * L).choose L) = 2 * L * (2 * L - 1).choose (L - 1) := by linarith
      _ = L * (2 * (2 * L - 1).choose (L - 1)) := by ring
  exact (Nat.eq_of_mul_eq_mul_left hL h3).symm

/-- **HG91 Theorem 5b (Arbitrary-Real-Weight Monotone `THR^+ ∘ AND` Exponential Lower Bound for
`s-t` Connectivity in `mNL`, `real_mono_thr_and_layeredSTConn_exp_lb`):** for every `L ≥ 2`, every
arbitrary-real-weight monotone depth-2 `THR^+ ∘ AND` circuit (`0 ≤ wt j : ℝ`, no weight bound!)
computing `layeredSTConn L (2 * L)` requires at least `2 ^ (L - 1)` bottom `AND` gates. -/
theorem real_mono_thr_and_layeredSTConn_exp_lb {L : Nat} (hL : 2 ≤ L)
    (C : RealMonoThrAndCircuit (Fin (layeredNumVars L (2 * L))))
    (hpos : ∀ z : Assignment (layeredNumVars L (2 * L)),
      layeredSTConn L (2 * L) hL (by omega) z = true → C.θ ≤ C.linForm z)
    (hneg : ∀ z : Assignment (layeredNumVars L (2 * L)),
      layeredSTConn L (2 * L) hL (by omega) z = false → C.linForm z < C.θ) :
    2 ^ (L - 1) ≤ C.s := by
  classical
  have h2L : 1 ≤ 2 * L := by omega
  by_contra hlt
  push Not at hlt
  -- Choice space: `U : Fin (L - 1) → {S : Finset (Fin (2 * L)) // S.card = L}`.
  let SubL := {S : Finset (Fin (2 * L)) // S.card = L}
  let allU := (Finset.univ : Finset (Fin (L - 1) → SubL))
  have hcardSub : Fintype.card SubL = (2 * L).choose L := by
    have heq : Fintype.card SubL = ((Finset.univ : Finset (Fin (2 * L))).powersetCard L).card := by
      rw [Fintype.card_subtype]
      congr 1; ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcardAll : allU.card = ((2 * L).choose L) ^ (L - 1) := by
    simp [allU, hcardSub]
  -- Gate `j` is `heavy` if it has an edge in every edge-layer `0 .. L - 2` (so hits every internal layer).
  let hitsLayer (j : Fin C.s) (r : Fin (L - 1)) : Prop :=
    ∃ e ∈ C.ands j, (layeredEdgeVertex hL h2L e).1 = r
  let heavy : Finset (Fin C.s) := Finset.univ.filter fun j => ∀ r : Fin (L - 1), hitsLayer j r
  have hpick : ∀ j : Fin C.s, ∃ v : Fin (L - 1) → Fin (2 * L),
      (∀ r, hitsLayer j r) → ∀ r, ∃ e ∈ C.ands j, layeredEdgeVertex hL h2L e = (r, v r) := by
    intro j
    by_cases hj : ∀ r : Fin (L - 1), hitsLayer j r
    · choose e he her using hj
      refine ⟨fun r => (layeredEdgeVertex hL h2L (e r)).2, fun _ r =>
        ⟨e r, he r, Prod.ext (her r) rfl⟩⟩
    · exact ⟨fun _ => ⟨0, by omega⟩, fun h => absurd h hj⟩
  choose vPick hvPick using hpick
  -- A choice `U` is bad for heavy gate `j` if `vPick j r ∈ (U r).val` for every `r : Fin (L - 1)`.
  let badSet (j : Fin C.s) : Finset (Fin (L - 1) → SubL) :=
    allU.filter fun U => ∀ r : Fin (L - 1), vPick j r ∈ (U r).val
  have hbad_card : ∀ j : Fin C.s, (badSet j).card = ((2 * L - 1).choose (L - 1)) ^ (L - 1) := by
    intro j
    have hpi : badSet j = Fintype.piFinset fun r : Fin (L - 1) =>
        Finset.univ.filter fun S : SubL => vPick j r ∈ S.val := by
      ext U
      simp [badSet, allU, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    have hfac : ∀ r : Fin (L - 1),
        (Finset.univ.filter fun S : SubL => vPick j r ∈ S.val).card = (2 * L - 1).choose (L - 1) := by
      intro r
      have h1 : (Finset.univ.filter fun S : SubL => vPick j r ∈ S.val).card =
          ((Finset.univ : Finset (Fin (2 * L))).powersetCard L |>.filter
            fun S => ({vPick j r} : Finset (Fin (2 * L))) ⊆ S).card := by
        refine Finset.card_bij (fun S _ => S.val) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter] at hS ⊢
          exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩,
            Finset.singleton_subset_iff.mpr hS.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          exact ⟨⟨S, hS.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.singleton_subset_iff.mp hS.2⟩, rfl⟩
      rw [h1, card_powersetCard_superset _ (by simp; omega)]
      simp
    simp [hfac]
  let badAll := heavy.biUnion badSet
  have hbad_lt : badAll.card < allU.card := by
    have h1 : badAll.card ≤ ∑ j ∈ heavy, (badSet j).card := Finset.card_biUnion_le
    rw [Finset.sum_congr rfl fun j _ => hbad_card j, Finset.sum_const, smul_eq_mul] at h1
    have h2 : heavy.card ≤ C.s := (Finset.card_le_univ heavy).trans (by simp)
    rw [hcardAll, ← two_mul_choose_pred_eq (by omega : 1 ≤ L), Nat.mul_pow]
    have hpos_ch : 0 < ((2 * L - 1).choose (L - 1)) ^ (L - 1) :=
      Nat.pow_pos (Nat.choose_pos (by omega))
    calc badAll.card ≤ heavy.card * ((2 * L - 1).choose (L - 1)) ^ (L - 1) := h1
      _ ≤ C.s * ((2 * L - 1).choose (L - 1)) ^ (L - 1) := Nat.mul_le_mul_right _ h2
      _ < 2 ^ (L - 1) * ((2 * L - 1).choose (L - 1)) ^ (L - 1) := Nat.mul_lt_mul_of_pos_right hlt hpos_ch
  have hexU : ∃ U ∈ allU, U ∉ badAll := by
    by_contra hsub
    push Not at hsub
    have := Finset.card_le_card (show allU ⊆ badAll from hsub)
    omega
  obtain ⟨U, _, hUgood⟩ := hexU
  -- Choose bijections `eqU r : Fin L ≃ {u // u ∈ (U r).val}` for each internal layer `r`.
  have heqU : ∀ r : Fin (L - 1), Nonempty (Fin L ≃ {u : Fin (2 * L) // u ∈ (U r).val}) := fun r =>
    ⟨(Fintype.equivFinOfCardEq (by simp [(U r).property])).symm⟩
  let eqU : (r : Fin (L - 1)) → Fin L ≃ {u : Fin (2 * L) // u ∈ (U r).val} :=
    fun r => Classical.choice (heqU r)
  -- Lift any `layeredSTConn L L` assignment `z` into `layeredSTConn L (2 * L)` inside `U`.
  let liftEdge : Fin (layeredNumVars L (2 * L)) → Option (Fin (layeredNumVars L L)) := fun e =>
    if hw : e.val < 2 * L then
      let v : Fin (2 * L) := ⟨e.val, hw⟩
      if hv : v ∈ (U ⟨0, by omega⟩).val then
        some (layeredStartVar L L ((eqU ⟨0, by omega⟩).symm ⟨v, hv⟩))
      else none
    else if hmid : e.val < 2 * L + (L - 2) * (2 * L * (2 * L)) then
      let idx := e.val - 2 * L
      let i := idx / (2 * L * (2 * L))
      let rem := idx % (2 * L * (2 * L))
      let u : Fin (2 * L) := ⟨rem / (2 * L),
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩
      let v : Fin (2 * L) := ⟨rem % (2 * L), Nat.mod_lt _ (by omega)⟩
      have hi : i < L - 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (by omega)
      if hpair : u ∈ (U ⟨i, by omega⟩).val ∧ v ∈ (U ⟨1 + i, by omega⟩).val then
        some (layeredMidVar L L ⟨i, hi⟩
          ((eqU ⟨i, by omega⟩).symm ⟨u, hpair.1⟩) ((eqU ⟨1 + i, by omega⟩).symm ⟨v, hpair.2⟩))
      else none
    else
      let v : Fin (2 * L) := ⟨e.val - (2 * L + (L - 2) * (2 * L * (2 * L))), by
        have := e.isLt; unfold layeredNumVars at this; omega⟩
      if hv : v ∈ (U ⟨L - 2, by omega⟩).val then
        some (layeredEndVar L L ((eqU ⟨L - 2, by omega⟩).symm ⟨v, hv⟩))
      else none
  let liftAssign : Assignment (layeredNumVars L L) → Assignment (layeredNumVars L (2 * L)) :=
    fun z e => match liftEdge e with | some e' => z e' | none => false
  -- Verify `liftEdge` sends `layeredEdgeVertex` outside `U` to `none`.
  have hlift_none_of_not_mem : ∀ e : Fin (layeredNumVars L (2 * L)),
      (layeredEdgeVertex hL h2L e).2 ∉ (U (layeredEdgeVertex hL h2L e).1).val →
      liftEdge e = none := by
    intro e hnot
    unfold layeredEdgeVertex at hnot
    unfold liftEdge
    by_cases hw : e.val < 2 * L
    · simp only [hw, ↓reduceDIte] at hnot ⊢
      split_ifs with hv
      · exact absurd hv hnot
      · rfl
    · simp only [hw, ↓reduceDIte] at hnot ⊢
      by_cases hmid : e.val < 2 * L + (L - 2) * (2 * L * (2 * L))
      · simp only [hmid, ↓reduceDIte] at hnot ⊢
        split_ifs with hpair
        · exact absurd hpair.2 hnot
        · rfl
      · simp only [hmid, ↓reduceDIte] at hnot ⊢
        split_ifs with hv
        · exact absurd hv hnot
        · rfl
  -- Every lifted path is a valid `layeredSTConn L (2 * L)` path.
  have hlift_path : ∀ p : Fin (L - 1) → Fin L,
      layeredSTConn L (2 * L) hL h2L (liftAssign (layeredPathAssign hL p)) = true := by
    intro p
    let p2 : Fin (L - 1) → Fin (2 * L) := fun r => (eqU r (p r)).val
    have hle : ∀ e, layeredPathAssign hL p2 e = true →
        liftAssign (layeredPathAssign hL p) e = true := by
      intro e he
      unfold layeredPathAssign at he
      rw [decide_eq_true_eq] at he
      rcases he with rfl | rfl | ⟨i, rfl⟩
      · have hmem : p2 ⟨0, by omega⟩ ∈ (U ⟨0, by omega⟩).val := (eqU ⟨0, by omega⟩ _).property
        have hlt : (p2 ⟨0, by omega⟩).val < 2 * L := (p2 _).isLt
        unfold liftAssign liftEdge layeredStartVar
        simp only [hlt, ↓reduceDIte, Fin.eta, hmem]
        have hsym : (eqU ⟨0, by omega⟩).symm ⟨p2 ⟨0, by omega⟩, hmem⟩ = p ⟨0, by omega⟩ :=
          Equiv.symm_apply_apply (eqU ⟨0, by omega⟩) (p ⟨0, by omega⟩)
        rw [hsym]
        simp [layeredPathAssign, layeredStartVar]
      · have hmem : p2 ⟨L - 2, by omega⟩ ∈ (U ⟨L - 2, by omega⟩).val := (eqU ⟨L - 2, by omega⟩ _).property
        unfold liftAssign liftEdge layeredEndVar
        have h1 : ¬ 2 * L + (L - 2) * (2 * L * (2 * L)) + (p2 ⟨L - 2, by omega⟩).val < 2 * L := by omega
        have h2 : ¬ 2 * L + (L - 2) * (2 * L * (2 * L)) + (p2 ⟨L - 2, by omega⟩).val <
            2 * L + (L - 2) * (2 * L * (2 * L)) := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hmem]
        have hsym : (eqU ⟨L - 2, by omega⟩).symm ⟨p2 ⟨L - 2, by omega⟩, hmem⟩ = p ⟨L - 2, by omega⟩ :=
          Equiv.symm_apply_apply (eqU ⟨L - 2, by omega⟩) (p ⟨L - 2, by omega⟩)
        unfold layeredPathAssign
        rw [decide_eq_true_eq]
        right; left
        apply Fin.ext
        dsimp only [layeredEndVar]
        rw [hsym]
      · have hWW : 0 < 2 * L * (2 * L) := Nat.mul_pos (by omega) (by omega)
        set u := p2 ⟨i.val, by omega⟩
        set v := p2 ⟨i.val + 1, by omega⟩
        have hidx : (⟨1 + i.val, by omega⟩ : Fin (L - 1)) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hu_mem : u ∈ (U ⟨i.val, by omega⟩).val := (eqU ⟨i.val, by omega⟩ _).property
        have hv_mem : v ∈ (U ⟨1 + i.val, by omega⟩).val := by
          rw [hidx]; exact (eqU ⟨i.val + 1, by omega⟩ _).property
        have huv : u.val * (2 * L) + v.val < 2 * L * (2 * L) := by
          have ha : u.val * (2 * L) + v.val < (u.val + 1) * (2 * L) := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact lt_of_lt_of_le ha (Nat.mul_le_mul_right (2 * L) u.isLt)
        have hmid : 2 * L + i.val * (2 * L * (2 * L)) + u.val * (2 * L) + v.val <
            2 * L + (L - 2) * (2 * L * (2 * L)) := by
          have ha : i.val * (2 * L * (2 * L)) + (u.val * (2 * L) + v.val) <
              (i.val + 1) * (2 * L * (2 * L)) := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hb : (i.val + 1) * (2 * L * (2 * L)) ≤ (L - 2) * (2 * L * (2 * L)) :=
            Nat.mul_le_mul_right _ i.isLt
          omega
        have hnotW : ¬ 2 * L + i.val * (2 * L * (2 * L)) + u.val * (2 * L) + v.val < 2 * L := by omega
        unfold liftAssign liftEdge layeredMidVar
        simp only [hnotW, hmid, ↓reduceDIte]
        have hsub : 2 * L + i.val * (2 * L * (2 * L)) + u.val * (2 * L) + v.val - 2 * L =
            i.val * (2 * L * (2 * L)) + (u.val * (2 * L) + v.val) := by omega
        have hdiv : (2 * L + i.val * (2 * L * (2 * L)) + u.val * (2 * L) + v.val - 2 * L) /
            (2 * L * (2 * L)) = i.val := by
          rw [hsub, Nat.mul_comm i.val _, Nat.mul_add_div hWW, Nat.div_eq_of_lt huv, Nat.add_zero]
        have hrem : (2 * L + i.val * (2 * L * (2 * L)) + u.val * (2 * L) + v.val - 2 * L) %
            (2 * L * (2 * L)) = u.val * (2 * L) + v.val := by
          rw [hsub, Nat.mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt huv]
        have hdu : (u.val * (2 * L) + v.val) / (2 * L) = u.val := by
          rw [Nat.mul_comm u.val (2 * L), Nat.mul_add_div (by omega), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
        have hmv : (u.val * (2 * L) + v.val) % (2 * L) = v.val := by
          rw [Nat.mul_comm u.val (2 * L), Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
        simp only [hdiv, hrem, hdu, hmv, Fin.eta, hu_mem, hv_mem, and_self, ↓reduceDIte]
        have hsu : ∀ (r : Fin (L - 1)) (hr : r = ⟨i.val, by omega⟩) (hu' : u ∈ (U r).val),
            (eqU r).symm ⟨u, hu'⟩ = p ⟨i.val, by omega⟩ := by
          intro r hr hu'; subst hr
          exact Equiv.symm_apply_apply (eqU ⟨i.val, by omega⟩) (p ⟨i.val, by omega⟩)
        have hsv : ∀ (r : Fin (L - 1)) (hr : r = ⟨i.val + 1, by omega⟩) (hv' : v ∈ (U r).val),
            (eqU r).symm ⟨v, hv'⟩ = p ⟨i.val + 1, by omega⟩ := by
          intro r hr hv'; subst hr
          exact Equiv.symm_apply_apply (eqU ⟨i.val + 1, by omega⟩) (p ⟨i.val + 1, by omega⟩)
        unfold layeredPathAssign
        rw [decide_eq_true_eq]
        refine Or.inr (Or.inr ⟨i, Fin.ext ?_⟩)
        dsimp only [layeredMidVar]
        rw [hsu _ (Fin.ext (by dsimp only; exact hdiv)) _,
          hsv _ (Fin.ext (by dsimp only; rw [hdiv]; omega)) _]
    exact layeredSTConn_monotone L (2 * L) hL h2L _ _ hle (layeredSTConn_layeredPathAssign hL h2L p2)
  -- Every lifted layer cut stays below the corresponding `2 * L`-width layer cut, hence evaluates to `false`.
  have hlift_layer : ∀ (e : Fin (layeredNumVars L (2 * L))) (e' : Fin (layeredNumVars L L)),
      liftEdge e = some e' → layeredVarLayer hL (by omega) e' = layeredVarLayer hL h2L e := by
    intro e e' he
    unfold liftEdge at he
    by_cases hw : e.val < 2 * L
    · simp only [hw, ↓reduceDIte] at he
      split_ifs at he with hv
      · cases he
        rw [layeredVarLayer_start]
        unfold layeredVarLayer
        simp only [hw, ↓reduceDIte]
    · simp only [hw, ↓reduceDIte] at he
      by_cases hmid : e.val < 2 * L + (L - 2) * (2 * L * (2 * L))
      · simp only [hmid, ↓reduceDIte] at he
        split_ifs at he with hpair
        · cases he
          rw [layeredVarLayer_mid]
          unfold layeredVarLayer
          simp only [hw, hmid, ↓reduceDIte]
      · simp only [hmid, ↓reduceDIte] at he
        split_ifs at he with hv
        · cases he
          rw [layeredVarLayer_end]
          unfold layeredVarLayer
          simp only [hw, hmid, ↓reduceDIte]
  have hlift_cut : ∀ r : Fin L,
      layeredSTConn L (2 * L) hL h2L (liftAssign (layeredLayerCutAssign hL (by omega) r)) = false := by
    intro r
    have hle : ∀ e, liftAssign (layeredLayerCutAssign hL (by omega) r) e = true →
        layeredLayerCutAssign hL h2L r e = true := by
      intro e he
      unfold liftAssign at he
      cases hle' : liftEdge e with
      | none => rw [hle'] at he; cases he
      | some e' =>
          rw [hle'] at he
          dsimp only at he
          unfold layeredLayerCutAssign at he ⊢
          rwa [hlift_layer e e' hle'] at he
    cases h : layeredSTConn L (2 * L) hL h2L (liftAssign (layeredLayerCutAssign hL (by omega) r)) with
    | false => rfl
    | true =>
        have := layeredSTConn_monotone L (2 * L) hL h2L _ _ hle h
        rw [layeredSTConn_layeredLayerCutAssign] at this
        cases this
  -- Apply `real_mono_discriminator_exists` on `P = Fin (L - 1) → Fin L` and `N = Fin L`.
  let P : Finset (Fin (L - 1) → Fin L) := Finset.univ
  let N : Finset (Fin L) := Finset.univ
  have hPne : P.Nonempty := ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hNne : N.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hstrict⟩ := real_mono_discriminator_exists P N hPne hNne
    (fun j p => (C.ands j).eval (liftAssign (layeredPathAssign hL p)))
    (fun j r => (C.ands j).eval (liftAssign (layeredLayerCutAssign hL (by omega) r)))
    C.wt C.wtNonneg C.θ
    (fun p _ => hpos _ (hlift_path p))
    (fun r _ => hneg _ (hlift_cut r))
  -- Check gate `j`: either dead (some edge lifts to `none`), empty, or misses some internal layer!
  by_cases hdead : ∃ e ∈ C.ands j, liftEdge e = none
  · obtain ⟨e, he, hnone⟩ := hdead
    have hP0 : (P.filter fun p => (C.ands j).eval (liftAssign (layeredPathAssign hL p)) = true).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_false_of_mem
      intro p _ hsat
      rw [MonoAndGate.eval_eq_true_iff] at hsat
      have := hsat e he
      simp [liftAssign, hnone] at this
    rw [hP0] at hstrict
    simp only [Nat.cast_zero, mul_zero] at hstrict
    have hnn : (0 : ℝ) ≤ (P.card : ℝ) * ((N.filter fun r =>
        (C.ands j).eval (liftAssign (layeredLayerCutAssign hL (by omega) r)) = true).card : ℝ) := by
      positivity
    linarith
  · push Not at hdead
    cases hA : C.ands j with
    | nil =>
        have hPfull : (P.filter fun p => MonoAndGate.eval []
            (liftAssign (layeredPathAssign hL p)) = true).card = P.card := by
          simp [MonoAndGate.eval]
        have hNfull : (N.filter fun r => MonoAndGate.eval []
            (liftAssign (layeredLayerCutAssign hL (by omega) r)) = true).card = N.card := by
          simp [MonoAndGate.eval]
        rw [hA, hPfull, hNfull] at hstrict
        linarith
    | cons e₀ rest =>
        -- Gate `j` is nonempty and survives in `U`, so it CANNOT be heavy (by `hUgood`)!
        have hnot_heavy : j ∉ heavy := by
          intro hjh
          apply hUgood
          refine Finset.mem_biUnion.mpr ⟨j, hjh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩⟩
          obtain ⟨e, he, hev⟩ := hvPick j (Finset.mem_filter.mp hjh).2 r
          by_contra hnot
          have hnone := hlift_none_of_not_mem e (by rw [hev]; exact hnot)
          exact hdead e he hnone
        have hmiss_int : ∃ r : Fin (L - 1), ¬ hitsLayer j r := by
          by_contra hall
          push Not at hall
          exact hnot_heavy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        -- Look at layer `r0 = ⟨r.val, by omega⟩ : Fin L`: Wait — for `r = 0..L-2`, `e` has
        -- `layeredVarLayer e = r` iff `e` is start (`r=0`, target layer `0`) or mid (`r=1+i`, target `1+i`);
        -- if `r = L - 2`, an end edge also has `layeredEdgeVertex.1 = L - 2`!
        -- Therefore `¬ hitsLayer j r` implies NO edge of `C.ands j` has `layeredVarLayer e = ⟨r.val, _⟩`!
        obtain ⟨r0, hr0⟩ := hmiss_int
        have hcut_sat : (C.ands j).eval
            (liftAssign (layeredLayerCutAssign hL (by omega) ⟨r0.val, by omega⟩)) = true := by
          rw [MonoAndGate.eval_eq_true_iff]
          intro e he
          have hsome : ∃ e', liftEdge e = some e' := Option.ne_none_iff_exists'.mp (hdead e he)
          obtain ⟨e', he'⟩ := hsome
          unfold liftAssign
          rw [he']
          unfold layeredLayerCutAssign
          rw [decide_eq_true_eq, hlift_layer e e' he']
          intro hlay
          apply hr0
          refine ⟨e, he, ?_⟩
          have hlay_eq : (layeredEdgeVertex hL h2L e).1.val = (layeredVarLayer hL h2L e).val ∨
              (layeredVarLayer hL h2L e).val = L - 1 := by
            unfold layeredEdgeVertex layeredVarLayer
            split_ifs <;> simp
          rcases hlay_eq with h1 | h2
          · apply Fin.ext; rw [h1, hlay]
          · exfalso
            have hv : (layeredVarLayer hL h2L e).val = r0.val := congrArg Fin.val hlay
            have hrlt : r0.val < L - 1 := r0.isLt
            omega
        have hN_ge1 : 1 ≤ (N.filter fun r =>
            (C.ands j).eval (liftAssign (layeredLayerCutAssign hL (by omega) r)) = true).card := by
          exact Finset.card_pos.mpr ⟨⟨r0.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_sat⟩⟩
        -- Upper bound on `P`: `e₀ ∈ C.ands j` lifts to `some e₀'`, forcing `p r* = w*`!
        have he₀_mem : e₀ ∈ C.ands j := by rw [hA]; exact List.mem_cons_self
        obtain ⟨e₀', he₀'⟩ := Option.ne_none_iff_exists'.mp (hdead e₀ he₀_mem)
        let rwStar := layeredEdgeVertex hL (by omega : 1 ≤ L) e₀'
        have hP_le : (P.filter fun p =>
            (C.ands j).eval (liftAssign (layeredPathAssign hL p)) = true).card ≤ L ^ (L - 2) := by
          have hsub : (P.filter fun p =>
              (C.ands j).eval (liftAssign (layeredPathAssign hL p)) = true) ⊆
              P.filter fun p => p rwStar.1 = rwStar.2 := by
            intro p hp
            rw [Finset.mem_filter] at hp ⊢
            refine ⟨hp.1, ?_⟩
            rw [MonoAndGate.eval_eq_true_iff] at hp
            have h1 := hp.2 e₀ he₀_mem
            unfold liftAssign at h1
            rw [he₀'] at h1
            exact layeredPathAssign_eq_true_imp_vertex hL (by omega) p e₀' h1
          refine (Finset.card_le_card hsub).trans ?_
          have hpi : (P.filter fun p : Fin (L - 1) → Fin L => p rwStar.1 = rwStar.2) =
              Fintype.piFinset fun r : Fin (L - 1) =>
                if r = rwStar.1 then {rwStar.2} else Finset.univ := by
            ext p
            simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, Fintype.mem_piFinset]
            constructor
            · intro h r; split_ifs with hr <;> [subst hr; skip] <;> simp [h]
            · intro h; simpa using h rwStar.1
          rw [hpi, Fintype.card_piFinset,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rwStar.1)]
          have hrest : ∏ r ∈ Finset.univ.erase rwStar.1,
              (if r = rwStar.1 then ({rwStar.2} : Finset (Fin L)) else Finset.univ).card =
              L ^ (L - 2) := by
            have hc : ∀ r ∈ Finset.univ.erase rwStar.1,
                (if r = rwStar.1 then ({rwStar.2} : Finset (Fin L)) else Finset.univ).card = L := by
              intro r hr; simp [Finset.ne_of_mem_erase hr]
            rw [Finset.prod_congr rfl hc, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            congr 1
          rw [hrest]
          simp
        have hPcard : P.card = L ^ (L - 1) := by simp [P]
        have hNcard : N.card = L := by simp [N]
        have hnat : N.card * (P.filter fun p =>
              (C.ands j).eval (liftAssign (layeredPathAssign hL p)) = true).card ≤
            P.card * (N.filter fun r =>
              (C.ands j).eval (liftAssign (layeredLayerCutAssign hL (by omega) r)) = true).card := by
          rw [hPcard, hNcard]
          have hpow : L * L ^ (L - 2) = L ^ (L - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          calc L * (P.filter fun p =>
                (C.ands j).eval (liftAssign (layeredPathAssign hL p)) = true).card
              ≤ L * L ^ (L - 2) := Nat.mul_le_mul_left L hP_le
            _ = L ^ (L - 1) * 1 := by rw [hpow, Nat.mul_one]
            _ ≤ L ^ (L - 1) * (N.filter fun r =>
                (C.ands j).eval (liftAssign (layeredLayerCutAssign hL (by omega) r)) = true).card :=
                Nat.mul_le_mul_left _ hN_ge1
        have hreal : (N.card : ℝ) * ((P.filter fun p =>
              (C.ands j).eval (liftAssign (layeredPathAssign hL p)) = true).card : ℝ) ≤
            (P.card : ℝ) * ((N.filter fun r =>
              (C.ands j).eval (liftAssign (layeredLayerCutAssign hL (by omega) r)) = true).card : ℝ) := by
          exact_mod_cast hnat
        linarith

/-! ## Section 3: Monotone Depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` DP Compiler and `k`-Clique Lower Bounds -/

/-- Monotone circuit builder state: list of `MonoGate n`s with acyclicity invariant. -/
private structure MonoBld (n : Nat) where
  gates : List (MonoGate n)
  wf : ∀ (i : Nat) (hi : i < gates.length), gates[i].valid i = true

/-- Prefix invariance of `evalMonoGates`: appending more gates does not alter earlier wire values. -/
private theorem evalMonoGates_getD_prefix {n : Nat} (z : Assignment n)
    (gs : List (MonoGate n)) (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    (evalMonoGates z gs acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalMonoGates, List.foldl_cons] at ih ⊢
      rw [ih (acc ++ [g.eval z acc]) (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Wire evaluation stability when extending a gate list `gs` with `gs'`. -/
private theorem monoWire_eval_append {n : Nat} (z : Assignment n)
    (gs gs' : List (MonoGate n)) (w : MonoWire n) (hw : w.valid gs.length = true) :
    w.eval z (evalMonoGates z (gs ++ gs') []) = w.eval z (evalMonoGates z gs []) := by
  cases w with
  | const _ | var _ => rfl
  | gate idx =>
      have hidx : idx < gs.length := of_decide_eq_true hw
      rw [evalMonoGates_append]
      exact evalMonoGates_getD_prefix z gs' (evalMonoGates z gs [])
        (by rw [evalMonoGates_length]; simpa using hidx)

/-- Append one valid `MonoGate n` to a `MonoBld n`, returning the updated builder and new wire. -/
private def MonoBld.push {n : Nat} (b : MonoBld n) (g : MonoGate n)
    (hg : g.valid b.gates.length = true) : MonoBld n × MonoWire n :=
  ({ gates := b.gates ++ [g]
     wf := fun i hi => by
       by_cases hlt : i < b.gates.length
       · rw [List.getElem_append_left hlt]; exact b.wf i hlt
       · have heq : i = b.gates.length := by simp at hi; omega
         subst heq
         rw [List.getElem_append_right (le_refl _)]
         simpa using hg },
   .gate b.gates.length)

/-- Evaluation of the wire returned by `MonoBld.push`. -/
private theorem MonoBld.push_eval {n : Nat} (b : MonoBld n) (g : MonoGate n)
    (hg : g.valid b.gates.length = true) (z : Assignment n) :
    (b.push g hg).2.eval z (evalMonoGates z (b.push g hg).1.gates []) =
      g.eval z (evalMonoGates z b.gates []) := by
  unfold MonoBld.push MonoWire.eval
  dsimp only
  have h1 : evalMonoGates z [g] (evalMonoGates z b.gates []) =
      evalMonoGates z b.gates [] ++ [g.eval z (evalMonoGates z b.gates [])] := rfl
  have hlen : (evalMonoGates z b.gates []).length = b.gates.length := by
    rw [evalMonoGates_length]; simp
  rw [evalMonoGates_append, h1, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

/-- Compile a monotone `AND` gate `A : MonoAndGate (Fin n)` into a `MonoBld n` using at most
`A.length` binary `AND` gates. -/
private def compileMonoAnd {n : Nat} (b : MonoBld n) (A : MonoAndGate (Fin n)) :
    {res : MonoBld n × MonoWire n //
      b.gates.length ≤ res.1.gates.length ∧
      res.1.gates.length ≤ b.gates.length + A.length ∧
      res.2.valid res.1.gates.length = true ∧
      (∀ z, ∀ w : MonoWire n, w.valid b.gates.length = true →
        w.eval z (evalMonoGates z res.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
      (∀ z, res.2.eval z (evalMonoGates z res.1.gates []) = A.eval z)} := by
  induction A generalizing b with
  | nil =>
      exact ⟨(b, .const true), le_refl _, by simp, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | cons v vs ih =>
      obtain ⟨⟨b1, w1⟩, hge1, hlen1, hval1, hstab1, hev1⟩ := ih b
      dsimp only at hge1 hlen1 hval1 hstab1 hev1
      have hgval : (MonoGate.and (.var v) w1).valid b1.gates.length = true := by
        dsimp only [MonoGate.valid]
        rw [hval1]
        rfl
      let p := b1.push (.and (.var v) w1) hgval
      have hplen : p.1.gates.length = b1.gates.length + 1 := by simp [p, MonoBld.push]
      refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · simp only [List.length_cons]; omega
      · simp [p, MonoBld.push, MonoWire.valid]
      · intro z w hw
        have hw1 : w.valid b1.gates.length = true := MonoWire.valid_mono hge1 hw
        show w.eval z (evalMonoGates z (b1.gates ++ [MonoGate.and (.var v) w1]) []) = _
        rw [monoWire_eval_append z b1.gates _ w hw1, hstab1 z w hw]
      · intro z
        rw [MonoBld.push_eval]
        simp only [MonoGate.eval, MonoAndGate.eval, List.all_cons]
        rw [hev1 z]
        rfl

/-- One dynamic-programming row step updating `dp[0..θ]` upon adding one Boolean wire `w`. -/
private def dpStepRow {n : Nat} (b : MonoBld n) (w : MonoWire n) (hw : w.valid b.gates.length = true)
    (θ : Nat) (row : Fin (θ + 1) → MonoWire n)
    (hrow_val : ∀ c, (row c).valid b.gates.length = true) :
    {res : MonoBld n × (Fin (θ + 1) → MonoWire n) //
      b.gates.length ≤ res.1.gates.length ∧
      res.1.gates.length ≤ b.gates.length + 2 * θ ∧
      (∀ c, (res.2 c).valid res.1.gates.length = true) ∧
      (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
        u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
      (∀ z, (res.2 ⟨0, Nat.succ_pos θ⟩).eval z (evalMonoGates z res.1.gates []) = true) ∧
      (∀ z (c : Nat) (hc : c < θ),
        (res.2 ⟨c + 1, by omega⟩).eval z (evalMonoGates z res.1.gates []) =
          ((row ⟨c + 1, by omega⟩).eval z (evalMonoGates z b.gates []) ||
            (w.eval z (evalMonoGates z b.gates []) &&
              (row ⟨c, by omega⟩).eval z (evalMonoGates z b.gates []))))} := by
  have hbuild : ∀ (k : Nat) (hk : k ≤ θ),
      {res : MonoBld n × (Fin (k + 1) → MonoWire n) //
        b.gates.length ≤ res.1.gates.length ∧
        res.1.gates.length ≤ b.gates.length + 2 * k ∧
        (∀ c, (res.2 c).valid res.1.gates.length = true) ∧
        (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
          u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
        (∀ z, (res.2 ⟨0, Nat.succ_pos k⟩).eval z (evalMonoGates z res.1.gates []) = true) ∧
        (∀ z (c : Nat) (hc : c < k),
          (res.2 ⟨c + 1, by omega⟩).eval z (evalMonoGates z res.1.gates []) =
            ((row ⟨c + 1, by omega⟩).eval z (evalMonoGates z b.gates []) ||
              (w.eval z (evalMonoGates z b.gates []) &&
                (row ⟨c, by omega⟩).eval z (evalMonoGates z b.gates []))))} := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨(b, fun _ => .const true), le_refl _, by simp, fun _ => rfl, fun _ _ _ => rfl,
          fun _ => rfl, fun _ _ hc => absurd hc (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        obtain ⟨⟨b1, r1⟩, hge1, hlen1, hval1, hstab1, h0_1, hstep1⟩ := ih (by omega)
        dsimp only at hge1 hlen1 hval1 hstab1 h0_1 hstep1
        have hw1 : w.valid b1.gates.length = true := MonoWire.valid_mono hge1 hw
        have hrc1 : (row ⟨k, by omega⟩).valid b1.gates.length = true :=
          MonoWire.valid_mono hge1 (hrow_val ⟨k, by omega⟩)
        have hand_val : (MonoGate.and w (row ⟨k, by omega⟩)).valid b1.gates.length = true := by
          simp [MonoGate.valid, hw1, hrc1]
        let pAnd := b1.push (.and w (row ⟨k, by omega⟩)) hand_val
        have hpAnd_len : pAnd.1.gates.length = b1.gates.length + 1 := by
          simp [pAnd, MonoBld.push]
        have hge2 : b1.gates.length ≤ pAnd.1.gates.length := by omega
        have hrc2 : (row ⟨k + 1, by omega⟩).valid pAnd.1.gates.length = true :=
          MonoWire.valid_mono (hge1.trans hge2) (hrow_val ⟨k + 1, by omega⟩)
        have hpAnd_wval : pAnd.2.valid pAnd.1.gates.length = true := by
          simp [pAnd, MonoBld.push, MonoWire.valid]
        have hor_val : (MonoGate.or (row ⟨k + 1, by omega⟩) pAnd.2).valid pAnd.1.gates.length = true := by
          simp [MonoGate.valid, hrc2, hpAnd_wval]
        let pOr := pAnd.1.push (.or (row ⟨k + 1, by omega⟩) pAnd.2) hor_val
        have hpOr_len : pOr.1.gates.length = b1.gates.length + 2 := by
          simp [pOr, MonoBld.push, hpAnd_len]
        have hstab_b1_pOr : ∀ z (u : MonoWire n), u.valid b1.gates.length = true →
            u.eval z (evalMonoGates z pOr.1.gates []) = u.eval z (evalMonoGates z b1.gates []) := by
          intro z u hu
          have h1 : u.eval z (evalMonoGates z pAnd.1.gates []) = u.eval z (evalMonoGates z b1.gates []) :=
            monoWire_eval_append z b1.gates _ u hu
          have h2 : u.eval z (evalMonoGates z pOr.1.gates []) = u.eval z (evalMonoGates z pAnd.1.gates []) :=
            monoWire_eval_append z pAnd.1.gates _ u (MonoWire.valid_mono hge2 hu)
          exact h2.trans h1
        let rNew : Fin (k + 2) → MonoWire n := fun c =>
          if hc : c.val < k + 1 then r1 ⟨c.val, hc⟩ else pOr.2
        refine ⟨(pOr.1, rNew), by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_⟩
        · intro c
          dsimp only [rNew]
          by_cases hc : c.val < k + 1
          · simp only [hc, ↓reduceDIte]
            exact MonoWire.valid_mono (by omega : b1.gates.length ≤ pOr.1.gates.length) (hval1 _)
          · simp only [hc, ↓reduceDIte, pOr, MonoBld.push, MonoWire.valid]
            simp
        · intro z u hu
          exact (hstab_b1_pOr z u (MonoWire.valid_mono hge1 hu)).trans (hstab1 z u hu)
        · intro z
          have hlt0 : 0 < k + 1 := Nat.succ_pos k
          dsimp only [rNew]
          simp only [hlt0, ↓reduceDIte]
          rw [hstab_b1_pOr z _ (hval1 ⟨0, hlt0⟩), h0_1 z]
        · intro z c hc
          dsimp only [rNew]
          by_cases hck : c < k
          · have hlt : c + 1 < k + 1 := by omega
            simp only [hlt, ↓reduceDIte]
            rw [hstab_b1_pOr z _ (hval1 ⟨c + 1, hlt⟩)]
            exact hstep1 z c hck
          · have hceq : c = k := by omega
            subst c
            have hnot : ¬ k + 1 < k + 1 := lt_irrefl _
            simp only [hnot, ↓reduceDIte]
            rw [MonoBld.push_eval]
            dsimp only [MonoGate.eval]
            have hrow_k1 : (row ⟨k + 1, by omega⟩).eval z (evalMonoGates z pAnd.1.gates []) =
                (row ⟨k + 1, by omega⟩).eval z (evalMonoGates z b.gates []) := by
              dsimp only [pAnd, MonoBld.push]
              rw [monoWire_eval_append z b1.gates _ _ (MonoWire.valid_mono hge1 (hrow_val ⟨k + 1, by omega⟩)),
                hstab1 z _ (hrow_val ⟨k + 1, by omega⟩)]
            have hpAnd_ev : pAnd.2.eval z (evalMonoGates z pAnd.1.gates []) =
                (w.eval z (evalMonoGates z b.gates []) &&
                  (row ⟨k, by omega⟩).eval z (evalMonoGates z b.gates [])) := by
              rw [MonoBld.push_eval]
              dsimp only [MonoGate.eval]
              rw [hstab1 z w hw, hstab1 z _ (hrow_val ⟨k, by omega⟩)]
            rw [hrow_k1, hpAnd_ev]
  exact hbuild θ (le_refl θ)

/-- Compile a monotone threshold test `[θ ≤ countTrue ws]` over valid wires `ws` into `MonoBld n`
using at most `2 * ws.length ^ 2` binary gates. -/
private def compileMonoThreshold {n : Nat} (b : MonoBld n) (ws : List (MonoWire n))
    (hws : ∀ w ∈ ws, w.valid b.gates.length = true) (θ : Nat) :
    {res : MonoBld n × MonoWire n //
      b.gates.length ≤ res.1.gates.length ∧
      res.1.gates.length ≤ b.gates.length + 2 * ws.length * ws.length ∧
      res.2.valid res.1.gates.length = true ∧
      (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
        u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
      (∀ z, res.2.eval z (evalMonoGates z res.1.gates []) =
        decide (θ ≤ (ws.filter fun w => w.eval z (evalMonoGates z b.gates [])).length))} := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    exact ⟨(b, .const true), le_refl _, by dsimp only; omega, rfl, fun _ _ _ => rfl,
      fun _ => by simp [MonoWire.eval]⟩
  · by_cases hbig : ws.length < θ
    · refine ⟨(b, .const false), le_refl _, by dsimp only; omega, rfl, fun _ _ _ => rfl, fun z => ?_⟩
      have hle : (ws.filter fun w => w.eval z (evalMonoGates z b.gates [])).length ≤ ws.length :=
        List.length_filter_le _ _
      change false = decide (θ ≤ (ws.filter fun w => w.eval z (evalMonoGates z b.gates [])).length)
      symm
      exact decide_eq_false (by omega)
    · have hθle : θ ≤ ws.length := by omega
      -- Run `dpStepRow` over `ws`, keeping `dp[c] = decide (c ≤ countTrue prefix)`.
      have hdp : ∀ (l : List (MonoWire n)), (∀ w ∈ l, w.valid b.gates.length = true) →
          {res : MonoBld n × (Fin (θ + 1) → MonoWire n) //
            b.gates.length ≤ res.1.gates.length ∧
            res.1.gates.length ≤ b.gates.length + 2 * θ * l.length ∧
            (∀ c, (res.2 c).valid res.1.gates.length = true) ∧
            (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
              u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
            (∀ z (c : Fin (θ + 1)),
              (res.2 c).eval z (evalMonoGates z res.1.gates []) =
                decide (c.val ≤ (l.filter fun w => w.eval z (evalMonoGates z b.gates [])).length))} := by
        intro l
        induction l with
        | nil =>
            intro _
            let r0 : Fin (θ + 1) → MonoWire n := fun c => if c.val = 0 then .const true else .const false
            refine ⟨(b, r0), le_refl _, by simp, fun c => by dsimp only [r0]; split_ifs <;> rfl,
              fun _ _ _ => rfl, fun z c => ?_⟩
            dsimp only [r0]
            by_cases hc : c.val = 0
            · simp [hc, MonoWire.eval]
            · simp [hc, MonoWire.eval]
        | cons w rest ih =>
            intro hl
            have hw_val : w.valid b.gates.length = true := hl w List.mem_cons_self
            obtain ⟨⟨b1, r1⟩, hge1, hlen1, hval1, hstab1, hev1⟩ :=
              ih fun u hu => hl u (List.mem_cons_of_mem w hu)
            dsimp only at hge1 hlen1 hval1 hstab1 hev1
            have hw1 : w.valid b1.gates.length = true := MonoWire.valid_mono hge1 hw_val
            obtain ⟨⟨b2, r2⟩, hge2, hlen2, hval2, hstab2, h0_2, hstep2⟩ :=
              dpStepRow b1 w hw1 θ r1 hval1
            dsimp only at hge2 hlen2 hval2 hstab2 h0_2 hstep2
            refine ⟨(b2, r2), hge1.trans hge2, ?_, hval2, ?_, ?_⟩
            · dsimp only; simp only [List.length_cons, Nat.mul_succ]; omega
            · intro z u hu
              exact (hstab2 z u (MonoWire.valid_mono hge1 hu)).trans (hstab1 z u hu)
            · intro z c
              cases hc : c.val with
              | zero =>
                  have hc0 : c = ⟨0, Nat.succ_pos θ⟩ := Fin.ext hc
                  rw [hc0, h0_2 z]
                  simp
              | succ c' =>
                  have hc'lt : c' < θ := by omega
                  have hceq : c = ⟨c' + 1, by omega⟩ := Fin.ext hc
                  rw [hceq, hstep2 z c' hc'lt, hev1 z ⟨c' + 1, by omega⟩, hev1 z ⟨c', by omega⟩,
                    hstab1 z w hw_val]
                  cases hwz : w.eval z (evalMonoGates z b.gates []) with
                  | false => simp [hwz]
                  | true =>
                      simp only [List.filter_cons, hwz, ↓reduceIte, Bool.true_and, List.length_cons]
                      set cnt := (rest.filter fun u => u.eval z (evalMonoGates z b.gates [])).length
                      by_cases h1 : c' + 1 ≤ cnt
                      · have hle0 : c' ≤ cnt := by omega
                        have hle1 : c' + 1 ≤ cnt + 1 := by omega
                        simp only [h1, hle0, hle1, decide_true, Bool.or_self]
                      · by_cases h2 : c' ≤ cnt
                        · have hle1 : c' + 1 ≤ cnt + 1 := by omega
                          simp only [h1, h2, hle1, decide_false, decide_true, Bool.false_or]
                        · have hnot1 : ¬ c' + 1 ≤ cnt + 1 := by omega
                          simp only [h1, h2, hnot1, decide_false, Bool.or_self]
      obtain ⟨⟨bFin, rFin⟩, hgeF, hlenF, hvalF, hstabF, hevF⟩ := hdp ws hws
      dsimp only at hgeF hlenF hvalF hstabF hevF
      have hmul : 2 * θ * ws.length ≤ 2 * ws.length * ws.length :=
        Nat.mul_le_mul_right ws.length (Nat.mul_le_mul_left 2 hθle)
      exact ⟨(bFin, rFin ⟨θ, Nat.lt_succ_self θ⟩), hgeF, by dsimp only; omega, hvalF _, hstabF,
        fun z => hevF z ⟨θ, Nat.lt_succ_self θ⟩⟩

/-- Compile a `Fin t`-indexed family of `MonoAndGate`s sequentially into `MonoBld n`. -/
private def compileMonoAnds {n t : Nat} (b : MonoBld n) (ands : Fin t → MonoAndGate (Fin n)) :
    {res : MonoBld n × (Fin t → MonoWire n) //
      b.gates.length ≤ res.1.gates.length ∧
      res.1.gates.length ≤ b.gates.length + ∑ i : Fin t, (ands i).length ∧
      (∀ i, (res.2 i).valid res.1.gates.length = true) ∧
      (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
        u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
      (∀ z i, (res.2 i).eval z (evalMonoGates z res.1.gates []) = (ands i).eval z)} := by
  induction t generalizing b with
  | zero =>
      exact ⟨(b, Fin.elim0), le_refl _, by simp, fun i => Fin.elim0 i, fun _ _ _ => rfl,
        fun _ i => Fin.elim0 i⟩
  | succ t ih =>
      obtain ⟨⟨b1, ws1⟩, hge1, hlen1, hval1, hstab1, hev1⟩ := ih b (fun i => ands i.castSucc)
      dsimp only at hge1 hlen1 hval1 hstab1 hev1
      obtain ⟨⟨b2, wLast⟩, hge2, hlen2, hval2, hstab2, hev2⟩ := compileMonoAnd b1 (ands (Fin.last t))
      dsimp only at hge2 hlen2 hval2 hstab2 hev2
      let ws : Fin (t + 1) → MonoWire n := Fin.snoc ws1 wLast
      refine ⟨(b2, ws), hge1.trans hge2, ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [Fin.sum_univ_castSucc]
        omega
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [ws] using hval2
        · intro j
          simpa [ws] using MonoWire.valid_mono hge2 (hval1 j)
      · intro z u hu
        exact (hstab2 z u (MonoWire.valid_mono hge1 hu)).trans (hstab1 z u hu)
      · intro z i
        refine Fin.lastCases ?_ ?_ i
        · simpa [ws] using hev2 z
        · intro j
          simp only [ws, Fin.snoc_castSucc]
          rw [hstab2 z _ (hval1 j), hev1 z j]

/-- Expand a weighted list of wires `(i : Fin t, wt i)` by repeating wire `i` exactly `wt i` times. -/
private def expandWeightedWires {n t : Nat} (ws : Fin t → MonoWire n) (wt : Fin t → Nat) :
    List (MonoWire n) :=
  (List.finRange t).flatMap fun i => List.replicate (wt i) (ws i)

/-- Length of `expandWeightedWires` equals `∑ i, wt i`. -/
private theorem length_expandWeightedWires {n t : Nat} (ws : Fin t → MonoWire n) (wt : Fin t → Nat) :
    (expandWeightedWires ws wt).length = ∑ i : Fin t, wt i := by
  unfold expandWeightedWires
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp

/-- Count of true wires in `expandWeightedWires` equals the weighted integer sum `∑ i, if ... then wt i else 0`. -/
private theorem filter_length_expandWeightedWires {n t : Nat} (ws : Fin t → MonoWire n)
    (wt : Fin t → Nat) (p : MonoWire n → Bool) :
    ((expandWeightedWires ws wt).filter p).length = ∑ i : Fin t, if p (ws i) then wt i else 0 := by
  unfold expandWeightedWires
  have hgen : ∀ l : List (Fin t),
      ((l.flatMap fun i => List.replicate (wt i) (ws i)).filter p).length =
        (l.map fun i => if p (ws i) then wt i else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
          List.sum_cons, ih]
        congr 1
        cases hp : p (ws a)
        · have hf : (List.replicate (wt a) (ws a)).filter p = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x hx
            rw [List.eq_of_mem_replicate hx, hp]
            decide
          simp [hf]
        · have ht : (List.replicate (wt a) (ws a)).filter p = List.replicate (wt a) (ws a) := by
            apply List.filter_eq_self.mpr
            intro x hx
            rw [List.eq_of_mem_replicate hx, hp]
          simp [ht]
  rw [hgen, Fin.sum_univ_def]

/-- Compile a single `MonoMidGate (Fin n)` into `MonoBld n`. -/
private def compileMonoMidGate {n : Nat} (b : MonoBld n) (g : MonoMidGate (Fin n)) :
    {res : MonoBld n × MonoWire n //
      b.gates.length ≤ res.1.gates.length ∧
      res.1.gates.length ≤ b.gates.length + (∑ i, (g.ands i).length) + 2 * g.weightSum ^ 2 ∧
      res.2.valid res.1.gates.length = true ∧
      (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
        u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
      (∀ z, res.2.eval z (evalMonoGates z res.1.gates []) = g.eval z)} := by
  obtain ⟨⟨b1, ws1⟩, hge1, hlen1, hval1, hstab1, hev1⟩ := compileMonoAnds b g.ands
  dsimp only at hge1 hlen1 hval1 hstab1 hev1
  let expanded := expandWeightedWires ws1 g.wt
  have hexp_val : ∀ w ∈ expanded, w.valid b1.gates.length = true := by
    intro w hw
    obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp hw
    rw [List.eq_of_mem_replicate hmem]
    exact hval1 i
  obtain ⟨⟨b2, wOut⟩, hge2, hlen2, hval2, hstab2, hev2⟩ :=
    compileMonoThreshold b1 expanded hexp_val g.θ
  dsimp only at hge2 hlen2 hval2 hstab2 hev2
  refine ⟨(b2, wOut), hge1.trans hge2, ?_, hval2, ?_, ?_⟩
  · dsimp only
    have hlenE : expanded.length = g.weightSum := length_expandWeightedWires ws1 g.wt
    rw [hlenE, Nat.mul_assoc] at hlen2
    have hsq : g.weightSum ^ 2 = g.weightSum * g.weightSum := Nat.pow_two _
    rw [hsq]
    omega
  · intro z u hu
    exact (hstab2 z u (MonoWire.valid_mono hge1 hu)).trans (hstab1 z u hu)
  · intro z
    rw [hev2 z, filter_length_expandWeightedWires]
    unfold MonoMidGate.eval
    apply congrArg (fun c : Nat => decide (g.θ ≤ c))
    refine Finset.sum_congr rfl fun i _ => by rw [hev1 z i]

/-- Compile all `s` middle gates of a `MonoDepth3Circuit (Fin n)` sequentially into `MonoBld n`. -/
private def compileMonoMidGates {n s : Nat} (b : MonoBld n) (mid : Fin s → MonoMidGate (Fin n)) :
    {res : MonoBld n × (Fin s → MonoWire n) //
      b.gates.length ≤ res.1.gates.length ∧
      res.1.gates.length ≤ b.gates.length +
        (∑ j, ∑ i, ((mid j).ands i).length) + 2 * ∑ j, (mid j).weightSum ^ 2 ∧
      (∀ j, (res.2 j).valid res.1.gates.length = true) ∧
      (∀ z, ∀ u : MonoWire n, u.valid b.gates.length = true →
        u.eval z (evalMonoGates z res.1.gates []) = u.eval z (evalMonoGates z b.gates [])) ∧
      (∀ z j, (res.2 j).eval z (evalMonoGates z res.1.gates []) = (mid j).eval z)} := by
  induction s generalizing b with
  | zero =>
      exact ⟨(b, Fin.elim0), le_refl _, by simp, fun j => Fin.elim0 j, fun _ _ _ => rfl,
        fun _ j => Fin.elim0 j⟩
  | succ s ih =>
      obtain ⟨⟨b1, ws1⟩, hge1, hlen1, hval1, hstab1, hev1⟩ := ih b (fun j => mid j.castSucc)
      dsimp only at hge1 hlen1 hval1 hstab1 hev1
      obtain ⟨⟨b2, wLast⟩, hge2, hlen2, hval2, hstab2, hev2⟩ :=
        compileMonoMidGate b1 (mid (Fin.last s))
      dsimp only at hge2 hlen2 hval2 hstab2 hev2
      let ws : Fin (s + 1) → MonoWire n := Fin.snoc ws1 wLast
      refine ⟨(b2, ws), hge1.trans hge2, ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        omega
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [ws] using hval2
        · intro k
          simpa [ws] using MonoWire.valid_mono hge2 (hval1 k)
      · intro z u hu
        exact (hstab2 z u (MonoWire.valid_mono hge1 hu)).trans (hstab1 z u hu)
      · intro z j
        refine Fin.lastCases ?_ ?_ j
        · simpa [ws] using hev2 z
        · intro k
          simp only [ws, Fin.snoc_castSucc]
          rw [hstab2 z _ (hval1 k), hev1 z k]

/-- Polynomial compiled-size bound for translating a `MonoDepth3Circuit (Fin n)` into a binary
negation-free `MonotoneCircuit n`. -/
def monoDepth3CompiledSize {n : Nat} (C : MonoDepth3Circuit (Fin n)) : Nat :=
  C.bottomWires + 2 * (∑ j, (C.mid j).weightSum ^ 2) + 2 * C.topWeight ^ 2

/-- **Exact verified DP compiler (`monoDepth3ToCircuit`):** every monotone depth-3 threshold
circuit `C : MonoDepth3Circuit (Fin n)` compiles to a well-formed negation-free `MonotoneCircuit n`
computing the identical Boolean function with size at most `monoDepth3CompiledSize C`. -/
theorem monoDepth3ToCircuit_spec {n : Nat} (C : MonoDepth3Circuit (Fin n)) :
    ∃ M : MonotoneCircuit n,
      M.WellFormed ∧ M.size ≤ monoDepth3CompiledSize C ∧
      ∀ z : Assignment n, M.eval z = C.eval z := by
  let b0 : MonoBld n := ⟨[], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨⟨b1, wsMid⟩, _, hlen1, hval1, _, hev1⟩ := compileMonoMidGates b0 C.mid
  dsimp only at hlen1 hval1 hev1
  let expanded := expandWeightedWires wsMid C.wt
  have hexp_val : ∀ w ∈ expanded, w.valid b1.gates.length = true := by
    intro w hw
    obtain ⟨j, _, hmem⟩ := List.mem_flatMap.mp hw
    rw [List.eq_of_mem_replicate hmem]
    exact hval1 j
  obtain ⟨⟨b2, wOut⟩, _, hlen2, hval2, _, hev2⟩ :=
    compileMonoThreshold b1 expanded hexp_val C.θ
  dsimp only at hlen2 hval2 hev2
  refine ⟨⟨b2.gates, wOut⟩, ⟨hval2, b2.wf⟩, ?_, fun z => ?_⟩
  · unfold MonotoneCircuit.size monoDepth3CompiledSize MonoDepth3Circuit.bottomWires
      MonoDepth3Circuit.topWeight
    dsimp only
    have hlenE : expanded.length = ∑ j, C.wt j := length_expandWeightedWires wsMid C.wt
    rw [hlenE, Nat.mul_assoc] at hlen2
    have hsq : (∑ j, C.wt j) ^ 2 = (∑ j, C.wt j) * (∑ j, C.wt j) := Nat.pow_two _
    rw [hsq]
    simp only [b0, List.length_nil, Nat.zero_add] at hlen1
    omega
  · unfold MonotoneCircuit.eval
    rw [hev2 z, filter_length_expandWeightedWires]
    unfold MonoDepth3Circuit.eval
    apply congrArg (fun c : Nat => decide (C.θ ≤ c))
    refine Finset.sum_congr rfl fun j _ => by rw [hev1 z j]

/-- **HG91 Theorem 5c (Exponential Monotone Depth-3 Threshold Lower Bound for `k`-Clique,
`hg91_thm5_mono_depth3_clique_exp_lb`):** for every `t ≥ 2` and `256 * t ^ 8 ≤ n`, every
`MonoDepth3Circuit (Fin (n * n))` (covering `MAJ^+ ∘ MAJ^+ ∘ AND` and `MAJ^+ ∘ OR ∘ AND`)
separating `(t ^ 2 + 1)`-cliques from `t ^ 2`-colorings satisfies
`2 ^ t ≤ monoDepth3CompiledSize C` (`2 ^ Ω(n ^ (1 / 8))`). -/
theorem hg91_thm5_mono_depth3_clique_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (C : MonoDepth3Circuit (Fin (n * n)))
    (hpos : ∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → C.eval (cliqueAssign S) = true)
    (hneg : ∀ col : Fin n → Fin (t ^ 2), C.eval (coloringAssign col) = false) :
    2 ^ t ≤ monoDepth3CompiledSize C := by
  obtain ⟨M, _, hsz, hev⟩ := monoDepth3ToCircuit_spec C
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1) M :=
    ⟨fun S hS => by rw [hev, hpos S hS], fun col => by rw [hev, hneg col]⟩
  exact (razborov_alon_boppana_exp_bound ht hn hsep).trans hsz

/-- **Superpolynomial Monotone Depth-3 Threshold Lower Bound for `k`-Clique
(`hg91_thm5_mono_depth3_clique_superpoly`):** no polynomial-size, polynomial-weight monotone
depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` (or `MAJ^+ ∘ OR ∘ AND`) family computes `CLIQUE`. -/
theorem hg91_thm5_mono_depth3_clique_superpoly (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ C : MonoDepth3Circuit (Fin (n * n)),
          (∀ S : Finset (Fin n), S.card = k → C.eval (cliqueAssign S) = true) →
          (∀ col : Fin n → Fin (k - 1), C.eval (coloringAssign col) = false) →
            A * n ^ d < monoDepth3CompiledSize C := by
  obtain ⟨N, hN⟩ := razborov_alon_boppana_superpoly A d
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hkn, hk⟩ := hN n hn
  refine ⟨k, hkn, fun C hpos hneg => ?_⟩
  obtain ⟨M, _, hsz, hev⟩ := monoDepth3ToCircuit_spec C
  have hsep : SeparatesCliqueColoring n k M :=
    ⟨fun S hS => by rw [hev, hpos S hS], fun col => by rw [hev, hneg col]⟩
  exact lt_of_lt_of_le (hk M hsep) hsz

/-- **Constant-`k` Monotone Depth-3 Threshold Lower Bound vs. `mNC¹` Upper Bound
(`hg91_thm5_mono_depth3_const_k_clique_lb`):** for every constant `k ≥ 4`, any monotone depth-3
threshold circuit `C : MonoDepth3Circuit (Fin (n * n))` accepting at least an `ε`-fraction of
uniform `k`-cliques while rejecting `G(n, c₀ n^{-2/(k-1)})` with probability `> n^{-k}` has
`(n : ℝ) ^ ((k : ℝ) / 4) < (monoDepth3CompiledSize C : ℝ)`, while exact `k`-Clique lies in `mNC¹`
with size at most `(k.choose 2 + 1) * n.choose k`. -/
theorem hg91_thm5_mono_depth3_const_k_clique_lb {n k : Nat} (hk : 4 ≤ k) (hn2k : 2 * k ≤ n)
    {c₀ p ε : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hε : 0 < ε)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hn_thresh : 2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8))
    (C : MonoDepth3Circuit (Fin (n * n)))
    (haccept_cliques : ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true))
    (hreject_er : (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false)) :
    (n : ℝ) ^ ((k : ℝ) / 4) < (monoDepth3CompiledSize C : ℝ) ∧
    ∃ U : MonotoneCircuit (n * n), U.WellFormed ∧
      (∀ G : UGraph n, U.eval (graphToAssign G) = kCliqueBool n k G) ∧
      U.size ≤ (k.choose 2 + 1) * n.choose k := by
  obtain ⟨M, hWF, hsz, hev⟩ := monoDepth3ToCircuit_spec C
  have hlb := rossman_monotone_kclique_size_lb hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh M hWF
    (by simpa [hev] using haccept_cliques) (by simpa [hev] using hreject_er)
  have hszR : (M.size : ℝ) ≤ (monoDepth3CompiledSize C : ℝ) := by exact_mod_cast hsz
  obtain ⟨U, hUwf, hUev, hUsz, _⟩ := bruteForceKCliqueCircuit_exists n k
  exact ⟨lt_of_lt_of_le hlb.2 hszR, ⟨U, hUwf, hUev, hUsz⟩⟩

end PNP.HG91Depth3ThresholdSeparation

