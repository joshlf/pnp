/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RW92DisjointnessToMatchingRedCore
import PNP.STConnMonotoneDepthLowerBound

/-!
# Monotone Circuits for Matching Require Linear Depth

This module states and proves the main theorems of Ran Raz and Avi Wigderson, *Monotone circuits
for matching require linear depth* (*J. ACM* 39(3):736–744, 1992, `doi:10.1145/146637.146684`;
preliminary version *STOC 1990*, `doi:10.1145/100216.100253`), with explicit constants.

1. **Linear monotone depth (`rw92_matching_linear_monotone_depth`).** Every monotone formula or
   well-formed monotone circuit computing bipartite perfect matching on `K_{n,n}` (`bipPMFn n`),
   or general perfect matching on `n + n` vertices (`pmFn (n + n)`), has depth `d` with
   `n ≤ 46080 * d + 1343`. In particular `n ≤ 92160 * d` for all `n ≥ 2686`
   (`rw92_bipPM_depth_ge_linear`, `rw92_pm_depth_ge_linear`).
2. **Exponential monotone formula size (`rw92_matching_exp_monotone_formula_size`).** Every
   monotone formula computing either function has leaf size at least `2 ^ ((n - 231743) / 184320)`
   (via `n ≤ 184320 * Nat.log2 (monoLeafSize φ) + 231743`).
3. **`k`-matching (`rw92_k_matching_depth_lb`).** For `k ≤ n`, every monotone formula or circuit
   deciding whether `K_{n,n}` contains `k` vertex-disjoint edges has depth `d` with
   `k ≤ 46080 * d + 1343`.
4. **Outside every level of monotone `NC` (`bipPM_not_in_mNC`).** The length-indexed family
   `bipPMFamily` is monotone and `¬ InMonotoneNCLevel i bipPMFamily` for every `i`, whereas
   `s-t` connectivity lies in `mNC²` (`stConnFamily_in_mNC2`); see
   `matching_vs_stConn_monotone_depth_separation`.

The lower bounds rest on the Raz–Wigderson reduction (`rw92_kw_bipPM_linear`) and the published
Karchmer–Wigderson compilation of formulas and circuits into protocols.
-/

set_option linter.unusedSectionVars false

namespace PNP.RW92LinearMatchingDepthLBTheorem

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula KWProtocol)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily ComputesMonoFn circuitDepth InMonotoneNCLevel)
open PNP.SemiMonotoneKRWComposition (monoLeafSize monoLeafSize_pos)
open PNP.STConnMonotoneKWGameCore (stConnFamily stConnFamily_in_mNC2)
open PNP.STConnMonotoneDepthLowerBound (nat_log_le_of_le_pow stConn_not_in_mNC1)
open PNP.RW92MatchingKWGameCore
open PNP.RW92DisjointnessToMatchingRedCore (rw92_kw_bipPM_linear)

/-! ## Section 1: Bipartite perfect matching -/

/-- **Monotone formula depth of bipartite matching.** Every monotone formula computing
`bipPMFn n` has depth `d` with `n ≤ 46080 * d + 1343`. -/
theorem rw92_bipPM_monotone_formula_depth (n : Nat) (φ : MonoFormula (n * n))
    (hφ : ∀ x, φ.eval x = bipPMFn n x) : n ≤ 46080 * φ.depth + 1343 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  obtain ⟨π, hdep, hsol⟩ := kw_of_monoFormula (Nat.mul_pos hn hn) φ hφ
  have := rw92_kw_bipPM_linear hsol
  omega

/-- **Monotone circuit depth of bipartite matching.** Every well-formed monotone circuit computing
`bipPMFn n` has depth `d` with `n ≤ 46080 * d + 1343`. -/
theorem rw92_bipPM_monotone_circuit_depth (n : Nat) (C : MonotoneCircuit (n * n))
    (hC : ComputesMonoFn C (bipPMFn n)) : n ≤ 46080 * circuitDepth C + 1343 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  obtain ⟨π, hdep, hsol⟩ := kw_of_monotoneCircuit (Nat.mul_pos hn hn) C hC
  have := rw92_kw_bipPM_linear hsol
  omega

/-- **Logarithm of monotone formula size of bipartite matching.** Every monotone formula computing
`bipPMFn n` satisfies `n ≤ 184320 * Nat.log2 (monoLeafSize φ) + 231743`. -/
theorem rw92_bipPM_monotone_formula_log_size (n : Nat) (φ : MonoFormula (n * n))
    (hφ : ∀ x, φ.eval x = bipPMFn n x) :
    n ≤ 184320 * Nat.log2 (monoLeafSize φ) + 231743 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  obtain ⟨π, hdep, hsol⟩ := kw_of_monoFormula_leafSize (Nat.mul_pos hn hn) φ hφ
  have := rw92_kw_bipPM_linear hsol
  omega

/-- From a lower bound on `Nat.log2 L` to an exponential lower bound on `L ≥ 1`. -/
theorem two_pow_le_of_le_log2 {L e : Nat} (hL : 0 < L) (h : e ≤ Nat.log2 L) : 2 ^ e ≤ L := by
  rw [Nat.log2_eq_log_two] at h
  exact Nat.le_trans (Nat.pow_le_pow_right (by norm_num) h) (Nat.pow_log_le_self 2 (by omega))

/-- **Exponential monotone formula size of bipartite matching.** Every monotone formula computing
`bipPMFn n` has leaf size at least `2 ^ ((n - 231743) / 184320)`. -/
theorem rw92_bipPM_monotone_formula_size (n : Nat) (φ : MonoFormula (n * n))
    (hφ : ∀ x, φ.eval x = bipPMFn n x) :
    2 ^ ((n - 231743) / 184320) ≤ monoLeafSize φ := by
  have h := rw92_bipPM_monotone_formula_log_size n φ hφ
  exact two_pow_le_of_le_log2 (monoLeafSize_pos φ) (by omega)

/-- Clean linear form for bipartite matching: for `n ≥ 2686`, every monotone circuit computing
`bipPMFn n` has depth at least `n / 92160`, i.e. `n ≤ 92160 * circuitDepth C`. -/
theorem rw92_bipPM_depth_ge_linear (n : Nat) (hn : 2686 ≤ n) (C : MonotoneCircuit (n * n))
    (hC : ComputesMonoFn C (bipPMFn n)) : n ≤ 92160 * circuitDepth C := by
  have := rw92_bipPM_monotone_circuit_depth n C hC
  omega

/-! ## Section 2: General perfect matching on `n + n` vertices -/

/-- **Matching game for general graphs.** Every protocol for the monotone Karchmer–Wigderson game
of `pmFn (n + n)` has depth `d` with `n ≤ 46080 * d + 1343`. -/
theorem rw92_kw_pm_linear {n : Nat} {π : KWProtocol ((n + n) * (n + n))}
    (hπ : π.SolvesMonoKW (pmFn (n + n))) : n ≤ 46080 * π.depth + 1343 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  obtain ⟨π', hdep, hsol⟩ := kw_pm_to_bipPM hn hπ
  have := rw92_kw_bipPM_linear hsol
  omega

/-- **Monotone formula depth of general perfect matching.** Every monotone formula computing
`pmFn (n + n)` has depth `d` with `n ≤ 46080 * d + 1343`. -/
theorem rw92_pm_monotone_formula_depth (n : Nat) (φ : MonoFormula ((n + n) * (n + n)))
    (hφ : ∀ x, φ.eval x = pmFn (n + n) x) : n ≤ 46080 * φ.depth + 1343 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have hpos : 0 < (n + n) * (n + n) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨π, hdep, hsol⟩ := kw_of_monoFormula hpos φ hφ
  have := rw92_kw_pm_linear hsol
  omega

/-- **Monotone circuit depth of general perfect matching.** Every well-formed monotone circuit
computing `pmFn (n + n)` has depth `d` with `n ≤ 46080 * d + 1343`. -/
theorem rw92_pm_monotone_circuit_depth (n : Nat) (C : MonotoneCircuit ((n + n) * (n + n)))
    (hC : ComputesMonoFn C (pmFn (n + n))) : n ≤ 46080 * circuitDepth C + 1343 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have hpos : 0 < (n + n) * (n + n) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨π, hdep, hsol⟩ := kw_of_monotoneCircuit hpos C hC
  have := rw92_kw_pm_linear hsol
  omega

/-- **Logarithm of monotone formula size of general perfect matching.** -/
theorem rw92_pm_monotone_formula_log_size (n : Nat) (φ : MonoFormula ((n + n) * (n + n)))
    (hφ : ∀ x, φ.eval x = pmFn (n + n) x) :
    n ≤ 184320 * Nat.log2 (monoLeafSize φ) + 231743 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have hpos : 0 < (n + n) * (n + n) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨π, hdep, hsol⟩ := kw_of_monoFormula_leafSize hpos φ hφ
  have := rw92_kw_pm_linear hsol
  omega

/-- **Exponential monotone formula size of general perfect matching.** -/
theorem rw92_pm_monotone_formula_size (n : Nat) (φ : MonoFormula ((n + n) * (n + n)))
    (hφ : ∀ x, φ.eval x = pmFn (n + n) x) :
    2 ^ ((n - 231743) / 184320) ≤ monoLeafSize φ := by
  have h := rw92_pm_monotone_formula_log_size n φ hφ
  exact two_pow_le_of_le_log2 (monoLeafSize_pos φ) (by omega)

/-- Clean linear form for general matching on `N = n + n` vertices: for `n ≥ 2686`, every
monotone circuit computing `pmFn (n + n)` satisfies `n ≤ 92160 * circuitDepth C`. -/
theorem rw92_pm_depth_ge_linear (n : Nat) (hn : 2686 ≤ n) (C : MonotoneCircuit ((n + n) * (n + n)))
    (hC : ComputesMonoFn C (pmFn (n + n))) : n ≤ 92160 * circuitDepth C := by
  have := rw92_pm_monotone_circuit_depth n C hC
  omega

/-! ## Section 3: `k`-matching -/

/-- **Matching game for `k`-matching.** For `k ≤ n`, every protocol for the monotone game of
`kBipMatchFn n k` has depth `d` with `k ≤ 46080 * d + 1343`. -/
theorem rw92_kw_kMatch_linear {n k : Nat} (hk : k ≤ n) {π : KWProtocol (n * n)}
    (hπ : π.SolvesMonoKW (kBipMatchFn n k)) : k ≤ 46080 * π.depth + 1343 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · omega
  obtain ⟨π', hdep, hsol⟩ := kw_kMatch_to_bipPM hk0 hk hπ
  have := rw92_kw_bipPM_linear hsol
  omega

/-- **Monotone formula depth of `k`-matching** (`k ≤ n`): `k ≤ 46080 * φ.depth + 1343`. -/
theorem rw92_kMatch_monotone_formula_depth {n k : Nat} (hk : k ≤ n) (φ : MonoFormula (n * n))
    (hφ : ∀ x, φ.eval x = kBipMatchFn n k x) : k ≤ 46080 * φ.depth + 1343 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · omega
  obtain ⟨π, hdep, hsol⟩ := kw_of_monoFormula (Nat.mul_pos (by omega) (by omega)) φ hφ
  have := rw92_kw_kMatch_linear hk hsol
  omega

/-- **Monotone circuit depth of `k`-matching** (`k ≤ n`): `k ≤ 46080 * circuitDepth C + 1343`. -/
theorem rw92_kMatch_monotone_circuit_depth {n k : Nat} (hk : k ≤ n) (C : MonotoneCircuit (n * n))
    (hC : ComputesMonoFn C (kBipMatchFn n k)) : k ≤ 46080 * circuitDepth C + 1343 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · omega
  obtain ⟨π, hdep, hsol⟩ := kw_of_monotoneCircuit (Nat.mul_pos (by omega) (by omega)) C hC
  have := rw92_kw_kMatch_linear hk hsol
  omega

/-! ## Section 4: Bipartite matching lies outside every level of monotone `NC` -/

/-- Length-indexed family for bipartite perfect matching: at input length `N`, set
`n = Nat.sqrt N` and evaluate `bipPMFn n` on the first `n * n ≤ N` bits. -/
def bipPMFamily : BoolFamily :=
  fun N z => bipPMFn (Nat.sqrt N) (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le N)⟩)

/-- At square input lengths, `bipPMFamily (n * n) = bipPMFn n`. -/
theorem bipPMFamily_at_sq (n : Nat) (z : Assignment (n * n)) :
    bipPMFamily (n * n) z = bipPMFn n z := by
  dsimp only [bipPMFamily]
  have hcast : ∀ (n' : Nat) (heq : n' = n),
      bipPMFn n' (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (heq ▸ Nat.le_refl _)⟩) =
        bipPMFn n z := by
    intro n' heq; subst heq; rfl
  exact hcast (Nat.sqrt (n * n)) (Nat.sqrt_eq n)

/-- `bipPMFamily` is a monotone Boolean family. -/
theorem isMonotone_bipPMFamily : IsMonotoneFamily bipPMFamily := by
  intro N x y hxy hx
  exact bipPMFn_monotone _ _ _ (fun i => hxy _) hx

/-- `k + 1 ≤ 2 ^ k`. -/
theorem succ_le_two_pow (k : Nat) : k + 1 ≤ 2 ^ k :=
  Nat.lt_two_pow_self

/-- For every `c`, some `s` has `c * s + c < 2 ^ s` (take `s = 2 k` with `k = 2 c + 1`). -/
theorem exists_linear_lt_two_pow (c : Nat) : ∃ s, c * s + c < 2 ^ s := by
  refine ⟨2 * (2 * c + 1), ?_⟩
  have hk := succ_le_two_pow (2 * c + 1)
  have hsq : 2 ^ (2 * (2 * c + 1)) = 2 ^ (2 * c + 1) * 2 ^ (2 * c + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsq]
  nlinarith

/-- **Polylogarithmic versus exponential.** For every `A` and `i`, some `s ≥ 1` satisfies
`A * (2 * s + 1) ^ i + A < 2 ^ s`. -/
theorem exists_polylog_lt_two_pow (A i : Nat) : ∃ s, 1 ≤ s ∧ A * (2 * s + 1) ^ i + A < 2 ^ s := by
  obtain ⟨t, ht⟩ := exists_linear_lt_two_pow (A + 2 * i + 2)
  refine ⟨2 ^ t, Nat.one_le_two_pow, ?_⟩
  have h1 : 2 * 2 ^ t + 1 ≤ 2 ^ (t + 2) := by
    have : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [Nat.pow_add]; ring
    have := Nat.one_le_two_pow (n := t)
    omega
  have h2 : (2 * 2 ^ t + 1) ^ i ≤ 2 ^ ((t + 2) * i) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h1 i
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  have h3 : A * (2 * 2 ^ t + 1) ^ i + A < 2 ^ A * 2 ^ ((t + 2) * i) * 2 := by
    have hpos : 1 ≤ 2 ^ ((t + 2) * i) := Nat.one_le_two_pow
    calc A * (2 * 2 ^ t + 1) ^ i + A ≤ A * 2 ^ ((t + 2) * i) + A * 2 ^ ((t + 2) * i) := by
          have := Nat.mul_le_mul_left A h2
          have := Nat.mul_le_mul_left A hpos
          omega
      _ = A * 2 ^ ((t + 2) * i) * 2 := by ring
      _ < 2 ^ A * 2 ^ ((t + 2) * i) * 2 := by
          apply Nat.mul_lt_mul_of_pos_right _ (by norm_num)
          exact Nat.mul_lt_mul_of_pos_right hA (by omega)
  have h4 : 2 ^ A * 2 ^ ((t + 2) * i) * 2 = 2 ^ (A + (t + 2) * i + 1) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have h5 : A + (t + 2) * i + 1 ≤ 2 ^ t := by
    have : A + (t + 2) * i + 1 ≤ (A + 2 * i + 2) * t + (A + 2 * i + 2) := by nlinarith
    omega
  calc A * (2 * 2 ^ t + 1) ^ i + A < 2 ^ (A + (t + 2) * i + 1) := h4 ▸ h3
    _ ≤ 2 ^ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h5

/-- **Bipartite matching is outside `mNC^i` for every `i`.** No polynomial-size monotone circuit
family of depth `O((log N)^i)` computes `bipPMFamily`, for any fixed `i`. -/
theorem bipPM_not_in_mNC (i : Nat) : ¬ InMonotoneNCLevel i bipPMFamily := by
  rintro ⟨cS, kS, cD, d0, C, hC⟩
  obtain ⟨s, hs, hlt⟩ := exists_polylog_lt_two_pow (46080 * (cD + d0) + 1343) i
  let n := 2 ^ s
  obtain ⟨hcomp, _, hdep⟩ := hC (n * n)
  have hcomp' : ComputesMonoFn (C (n * n)) (bipPMFn n) :=
    ⟨hcomp.1, fun z => (hcomp.2 z).trans (bipPMFamily_at_sq n z)⟩
  have hlb := rw92_bipPM_monotone_circuit_depth n (C (n * n)) hcomp'
  have hlog : Nat.log 2 (n * n + 2) ≤ 2 * s + 1 := by
    apply nat_log_le_of_le_pow
    have hnn : n * n = 2 ^ (2 * s) := by
      dsimp only [n]; rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ≤ 2 ^ (2 * s) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hnn, Nat.pow_succ]
    omega
  have hpow : (Nat.log 2 (n * n + 2)) ^ i ≤ (2 * s + 1) ^ i := Nat.pow_le_pow_left hlog i
  have hdep' : circuitDepth (C (n * n)) ≤ cD * (2 * s + 1) ^ i + d0 :=
    Nat.le_trans hdep (Nat.add_le_add_right (Nat.mul_le_mul_left cD hpow) d0)
  have hP : 1 ≤ (2 * s + 1) ^ i := Nat.one_le_pow _ _ (by omega)
  have hfinal : n ≤ (46080 * (cD + d0) + 1343) * (2 * s + 1) ^ i + (46080 * (cD + d0) + 1343) := by
    have : 46080 * circuitDepth (C (n * n)) ≤ 46080 * (cD * (2 * s + 1) ^ i + d0) :=
      Nat.mul_le_mul_left _ hdep'
    have : d0 ≤ d0 * (2 * s + 1) ^ i := Nat.le_mul_of_pos_right _ hP
    nlinarith
  exact absurd hfinal (by dsimp only [n]; omega)

/-- **Monotone depth separation between matching and connectivity.** `s-t` connectivity is in
`mNC²` but not in `mNC¹`, whereas bipartite perfect matching (also monotone) is in no level
`mNC^i` at all. -/
theorem matching_vs_stConn_monotone_depth_separation :
    InMonotoneNCLevel 2 stConnFamily ∧ ¬ InMonotoneNCLevel 1 stConnFamily ∧
      IsMonotoneFamily bipPMFamily ∧ ∀ i, ¬ InMonotoneNCLevel i bipPMFamily :=
  ⟨stConnFamily_in_mNC2, stConn_not_in_mNC1, isMonotone_bipPMFamily, bipPM_not_in_mNC⟩

/-! ## Section 5: Headline theorems -/

/-- **Raz–Wigderson Main Theorem (linear monotone depth).** For every `n`, every monotone formula
and every well-formed monotone circuit computing bipartite perfect matching on `K_{n,n}`, or
general perfect matching on `n + n` vertices, has depth `d` with `n ≤ 46080 * d + 1343`. -/
theorem rw92_matching_linear_monotone_depth :
    (∀ (n : Nat) (C : MonotoneCircuit (n * n)), ComputesMonoFn C (bipPMFn n) →
      n ≤ 46080 * circuitDepth C + 1343) ∧
    (∀ (n : Nat) (C : MonotoneCircuit ((n + n) * (n + n))), ComputesMonoFn C (pmFn (n + n)) →
      n ≤ 46080 * circuitDepth C + 1343) ∧
    (∀ (n : Nat) (φ : MonoFormula (n * n)), (∀ x, φ.eval x = bipPMFn n x) →
      n ≤ 46080 * φ.depth + 1343) ∧
    (∀ (n : Nat) (φ : MonoFormula ((n + n) * (n + n))), (∀ x, φ.eval x = pmFn (n + n) x) →
      n ≤ 46080 * φ.depth + 1343) :=
  ⟨rw92_bipPM_monotone_circuit_depth, rw92_pm_monotone_circuit_depth,
    rw92_bipPM_monotone_formula_depth, rw92_pm_monotone_formula_depth⟩

/-- **Raz–Wigderson Main Corollary (exponential monotone formula size).** Every monotone formula
computing bipartite perfect matching on `K_{n,n}` or general perfect matching on `n + n` vertices
has leaf size at least `2 ^ ((n - 231743) / 184320)`. -/
theorem rw92_matching_exp_monotone_formula_size :
    (∀ (n : Nat) (φ : MonoFormula (n * n)), (∀ x, φ.eval x = bipPMFn n x) →
      2 ^ ((n - 231743) / 184320) ≤ monoLeafSize φ) ∧
    (∀ (n : Nat) (φ : MonoFormula ((n + n) * (n + n))), (∀ x, φ.eval x = pmFn (n + n) x) →
      2 ^ ((n - 231743) / 184320) ≤ monoLeafSize φ) :=
  ⟨rw92_bipPM_monotone_formula_size, rw92_pm_monotone_formula_size⟩

/-- **Raz–Wigderson `k`-matching extension.** For `k ≤ n`, every monotone circuit or formula
deciding whether `K_{n,n}` has `k` vertex-disjoint edges has depth `d` with
`k ≤ 46080 * d + 1343`. -/
theorem rw92_k_matching_depth_lb :
    (∀ (n k : Nat), k ≤ n → ∀ C : MonotoneCircuit (n * n), ComputesMonoFn C (kBipMatchFn n k) →
      k ≤ 46080 * circuitDepth C + 1343) ∧
    (∀ (n k : Nat), k ≤ n → ∀ φ : MonoFormula (n * n), (∀ x, φ.eval x = kBipMatchFn n k x) →
      k ≤ 46080 * φ.depth + 1343) :=
  ⟨fun _ _ hk C hC => rw92_kMatch_monotone_circuit_depth hk C hC,
    fun _ _ hk φ hφ => rw92_kMatch_monotone_formula_depth hk φ hφ⟩

end PNP.RW92LinearMatchingDepthLBTheorem
