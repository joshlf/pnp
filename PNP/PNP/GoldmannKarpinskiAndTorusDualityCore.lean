/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Lemmas
import PNP.BS94ComplexModPolyCore
import PNP.WeightedVsMajorityThresholdGHR92Atlas

/-!
# Goldmann–Karpinski Depth-2 Simulation and `ℝ/ℤ` Torus Polynomial Duality

This module develops three related threads about simulating threshold and modular gates by
low-weight or low-degree objects:

1. **Goldmann–Karpinski '98 Residue Layer (`Section 1`):** the deterministic small-weight indicator
   `[∑ (w_i mod m) x_i ≡ r (mod m)]` as an exact integer combination of `2 (n + 1)` threshold gates of
   maximum weight `≤ (n + 1) m` (`modResidueIndicatorSum_eq`, `residueGeGate_maxWeight_le`), Chinese
   remainder uniqueness for distinct prime moduli (`crt_unique_of_distinct_primes`), and the product
   bound `(B + 1)^T ≤ ∏ p_t` (`prime_prod_ge_pow`). These are combined with the published GHR
   collapse `LT_1 ⊆ \widehat{LT}_2` in `gk98_lt1_subset_hat_lt2_deterministic`.
2. **BHLR '19 Torus Polynomials (`Section 2`):** the distance to the nearest integer `torusDist`, its
   bridge to Barrington–Straubing complex roots of unity (`modRoot_zpow_eq_one_iff_torusDist_zero`,
   `complexExpModRep_iff_torusDist_zero`), Beigel–Tarui amplification `A_k` with exact divisibility
   (`beigelTarui_mod_zero`, `beigelTarui_mod_one`), the modular-to-torus conversion
   `bhlr_modPoly_to_torusApprox` (BHLR Lemma 2.2), the symmetric counting bound
   `bhlr_sym_torus_counting_lb` (BHLR Lemma 3.1), and the majority padding reduction
   `bhlr_sym_maj_to_all_sym_lb` (BHLR Lemma 3.2), giving `2^(n+1) ≤ (4 (d+1) (n+1)^d + 1)^(d+1)`
   for every `1 / (16 (n + 1))`-torus approximation of `MAJ_{2n+1}` of degree `d`.
3. **Krishan–Vishwanathan Torus Duality, Scoped (`Section 3`):** integral dual witnesses
   (`TorusDualWitness`), weak duality (`kv_dual_weak_duality`), the odd-inner-product obstruction
   (`kv_odd_int_dual_witness`), and the Möbius dual of `AND_n` giving the torus degree lower bound
   `kv_and_torus_deg_lb` and the sharpness pair `kv_and_full_deg_sharpness` / `kv_and_exact_deg_n`.
4. **Concrete Finite Witnesses (`Section 4`):** decidable checks for Beigel–Tarui divisibility, the
   Möbius dual of `AND_3`, the binomial null-space identity, and a residue indicator instance.

## Scope Notes
- Section 1 formalizes the residue-indicator layer and CRT recovery; the full depth-2 simulation of
  arbitrary `LT_1` gates is routed through the published `ghr_theorem4_circuit` and
  `lt1_subset_hat_lt2` rather than re-derived.
- Section 2 proves the symmetric lower bound for torus polynomials of `MAJ_{2n+1}` only through the
  counting argument over all symmetric functions; it does not address non-symmetric polynomials.
- Section 3 is limited to the `AND_n` dual and a binomial null-space witness. Whether `MAJ ∉ ACC⁰`
  (the conjecture motivating torus polynomials) holds remains **open**; nothing here resolves it.

## Attribution & References
- Mikael Goldmann & Marek Karpinski, *SIAM J. Comput.* 27(5):1238–1255, 1998,
  `doi:10.1137/S0097539794274519`.
- Abhishek Bhrushundi, Kaave Hosseini, Shachar Lovett & Sankeerth Rao, *Torus polynomials: an
  algebraic approach to ACC lower bounds*, `arXiv:1804.08176`.
- Krishan & Vishwanathan, torus polynomial duality, `arXiv:2607.12346` (symmetric gap only).
- Richard Beigel & Jun Tarui, *On ACC*, Comput. Complexity 4(4):350–366, 1994.
-/

namespace PNP.GoldmannKarpinskiAndTorusDualityCore

open scoped BigOperators
open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.BS94ComplexModPolyCore
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate)
open PNP.GHRWeightBoundMurogaCore (bitInt ltfMaxWeight ltfGate_weightedSum_eq_sum)

/-! ## Section 1: Goldmann–Karpinski '98 Residue Indicators and CRT Recovery -/

/-- Sum of the reduced weights `w_i mod m` over the true coordinates of `x`. -/
def residueSum {n : Nat} (m : Nat) (w : Fin n → Nat) (x : Fin n → Bool) : Nat :=
  ∑ i, if x i then w i % m else 0

/-- Threshold gate `[t ≤ ∑ (w_i mod m) x_i]` with reduced weights `w_i mod m < m`. -/
def residueGeGate {n : Nat} (m : Nat) (w : Fin n → Nat) (t : ℤ) : LTFGate n :=
  ⟨fun i => ((w i % m : Nat) : ℤ), t⟩

/-- The residue gate fires exactly when `t ≤ residueSum m w x`. -/
theorem residueGeGate_eval {n : Nat} (m : Nat) (w : Fin n → Nat) (t : ℤ) (x : Fin n → Bool) :
    (residueGeGate m w t).eval x = decide (t ≤ (residueSum m w x : ℤ)) := by
  unfold LTFGate.eval
  rw [ltfGate_weightedSum_eq_sum]
  congr 2
  simp only [residueGeGate, residueSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [bitInt]

/-- Every residue gate with threshold `0 ≤ t ≤ (n + 1) m` has maximum weight `≤ (n + 1) m`. -/
theorem residueGeGate_maxWeight_le {n m : Nat} (hm : 1 ≤ m) (w : Fin n → Nat) (t : Nat)
    (ht : t ≤ (n + 1) * m) : ltfMaxWeight (residueGeGate m w (t : ℤ)) ≤ (n + 1) * m := by
  unfold ltfMaxWeight
  refine max_le (Finset.sup_le fun i _ => ?_) (by simpa [residueGeGate] using ht)
  simp only [residueGeGate, Int.natAbs_natCast]
  have := Nat.mod_lt (w i) (by omega : 0 < m)
  nlinarith

/-- The reduced weight sum is at most `n (m - 1)`, hence below `(n + 1) m` when `1 ≤ m`. -/
theorem residueSum_lt {n : Nat} {m : Nat} (hm : 1 ≤ m) (w : Fin n → Nat) (x : Fin n → Bool) :
    residueSum m w x < (n + 1) * m := by
  have hle : residueSum m w x ≤ ∑ _i : Fin n, (m - 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := Nat.mod_lt (w i) (by omega : 0 < m)
    split <;> omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have : n * (m - 1) < (n + 1) * m := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp; omega
    · have : n * (m - 1) ≤ n * m := Nat.mul_le_mul_left n (by omega)
      nlinarith
  omega

/-- Telescoped residue indicator: an integer combination of the `2 (n + 1)` residue gates with
thresholds `k m + r` and `k m + r + 1` for `k ≤ n`. -/
def modResidueIndicatorSum {n : Nat} (m r : Nat) (w : Fin n → Nat) (x : Fin n → Bool) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (bitInt ((residueGeGate m w ((k * m + r : Nat) : ℤ)).eval x) -
      bitInt ((residueGeGate m w ((k * m + r + 1 : Nat) : ℤ)).eval x))

/-- **Goldmann–Karpinski residue indicator:** for `r < m`, the telescoped combination of residue
gates equals the indicator of `∑ (w_i mod m) x_i ≡ r (mod m)`. -/
theorem modResidueIndicatorSum_eq {n m r : Nat} (hr : r < m) (w : Fin n → Nat) (x : Fin n → Bool) :
    modResidueIndicatorSum m r w x = if residueSum m w x % m = r then 1 else 0 := by
  set S := residueSum m w x with hS
  have hterm : ∀ k : Nat,
      bitInt ((residueGeGate m w ((k * m + r : Nat) : ℤ)).eval x) -
        bitInt ((residueGeGate m w ((k * m + r + 1 : Nat) : ℤ)).eval x) =
      if S = k * m + r then 1 else 0 := by
    intro k
    simp only [residueGeGate_eval, ← hS, Nat.cast_le, bitInt]
    by_cases h1 : k * m + r ≤ S <;> by_cases h2 : k * m + r + 1 ≤ S <;>
      by_cases h3 : S = k * m + r <;> simp [h1, h2, h3] <;> omega
  unfold modResidueIndicatorSum
  simp only [hterm]
  have hm : 1 ≤ m := by omega
  have hlt := residueSum_lt hm w x
  rw [← hS] at hlt
  by_cases hres : S % m = r
  · rw [ite_eq_left hres]
    have hk : S / m < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
    rw [Finset.sum_eq_single (S / m)]
    · rw [ite_eq_left]; have := Nat.div_add_mod S m; rw [hres] at this; linarith
    · intro k _ hk'
      rw [ite_eq_right]; intro hEq
      apply hk'
      rw [hEq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < m), Nat.div_eq_of_lt hr,
        Nat.zero_add]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right hres]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]; intro hEq; apply hres
    rw [hEq, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr

/-- **Chinese remainder uniqueness for distinct primes:** two integers that agree modulo every
prime of an injective family and differ by less than the product of the primes are equal. -/
theorem crt_unique_of_distinct_primes {T : Nat} (ps : Fin T → Nat) (hinj : Function.Injective ps)
    (hp : ∀ t, (ps t).Prime) {a b : ℤ} (hcong : ∀ t, a ≡ b [ZMOD (ps t : ℤ)])
    (hlt : |a - b| < ∏ t, (ps t : ℤ)) : a = b := by
  have hdvd : (∏ t, (ps t : ℤ)) ∣ a - b := by
    refine Finset.prod_dvd_of_coprime ?_ fun t _ => (Int.ModEq.dvd (hcong t).symm)
    intro s _ t _ hst
    exact Nat.Coprime.isCoprime ((Nat.coprime_primes (hp s) (hp t)).mpr (fun h => hst (hinj h)))
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt)

/-- Product bound: `T` primes, each larger than `B`, have product at least `(B + 1)^T`. -/
theorem prime_prod_ge_pow {T B : Nat} (ps : Fin T → Nat) (hB : ∀ t, B < ps t) :
    (B + 1) ^ T ≤ ∏ t, ps t := by
  have := Finset.pow_card_le_prod (Finset.univ : Finset (Fin T)) ps (B + 1) fun t _ => hB t
  simpa using this

/-- **Goldmann–Karpinski '98 deterministic depth-2 package:** (i) the residue indicator is an
exact combination of small-weight gates, (ii) distinct primes larger than `B` exist with product at
least `(B + 1)^T` and recover integers of smaller spread by CRT, and (iii) every `LT_1` language
lies in `\widehat{LT}_2` (via the published GHR collapse). -/
theorem gk98_lt1_subset_hat_lt2_deterministic :
    (∀ {n m r : Nat}, r < m → ∀ (w : Fin n → Nat) (x : Fin n → Bool),
      modResidueIndicatorSum m r w x = (if residueSum m w x % m = r then 1 else 0) ∧
      ∀ k ≤ n, ltfMaxWeight (residueGeGate m w ((k * m + r + 1 : Nat) : ℤ)) ≤ (n + 1) * m) ∧
    (∀ B T : Nat, ∃ ps : Fin T → Nat, Function.Injective ps ∧ (∀ t, (ps t).Prime ∧ B < ps t) ∧
      (B + 1) ^ T ≤ ∏ t, ps t ∧
      ∀ a b : ℤ, (∀ t, a ≡ b [ZMOD (ps t : ℤ)]) → |a - b| < ((B + 1) ^ T : Nat) → a = b) ∧
    (∀ L, PNP.GHRWeightBoundMurogaCore.InLT1 L →
      PNP.GHRWeightBoundMurogaCore.InHatLTd 1 L ∧
        PNP.GHRWeightBoundMurogaCore.InUnweightedMajDepth 1 L) := by
  refine ⟨fun {n m r} hr w x => ⟨modResidueIndicatorSum_eq hr w x, fun k hk => ?_⟩, fun B T => ?_,
    fun _ h => PNP.GHRWeightedToUnweightedMajCore.lt1_subset_hat_lt2 h⟩
  · refine residueGeGate_maxWeight_le (by omega) _ _ ?_
    nlinarith [Nat.mul_le_mul_right m hk]
  · obtain ⟨ps, hinj, hps⟩ := PNP.GHRWeightedToUnweightedMajCore.exists_distinct_primes_gt_bound B T
    have hprod := prime_prod_ge_pow ps fun t => (hps t).2.1
    refine ⟨ps, hinj, fun t => ⟨(hps t).1, (hps t).2.1⟩, hprod, fun a b hcong hlt => ?_⟩
    refine crt_unique_of_distinct_primes ps hinj (fun t => (hps t).1) hcong (lt_of_lt_of_le hlt ?_)
    exact_mod_cast hprod

/-! ## Section 2: BHLR '19 Torus Polynomials -/

/-- Distance from `x` to the nearest integer, i.e. the norm of `x` in `ℝ/ℤ`. -/
noncomputable def torusDist (x : ℝ) : ℝ := |x - round x|

/-- `torusDist` is nonnegative. -/
theorem torusDist_nonneg (x : ℝ) : 0 ≤ torusDist x := abs_nonneg _

/-- `torusDist` never exceeds `1 / 2`. -/
theorem torusDist_le_half (x : ℝ) : torusDist x ≤ 1 / 2 := abs_sub_round x

/-- `torusDist x` is at most the distance from `x` to any particular integer. -/
theorem torusDist_le_abs_sub_int (x : ℝ) (z : ℤ) : torusDist x ≤ |x - z| := round_le x z

/-- `torusDist x ≤ |x|`. -/
theorem torusDist_le_abs (x : ℝ) : torusDist x ≤ |x| := by
  simpa using torusDist_le_abs_sub_int x 0

/-- `torusDist` is invariant under integer translation. -/
theorem torusDist_add_int (x : ℝ) (z : ℤ) : torusDist (x + z) = torusDist x := by
  apply le_antisymm
  · calc torusDist (x + z) ≤ |x + z - ((round x + z : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
      _ = torusDist x := by unfold torusDist; push_cast; congr 1; ring
  · calc torusDist x ≤ |x - ((round (x + z) - z : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
      _ = torusDist (x + z) := by unfold torusDist; push_cast; congr 1; ring

/-- `torusDist` is symmetric. -/
theorem torusDist_neg (x : ℝ) : torusDist (-x) = torusDist x := by
  have key : ∀ y : ℝ, torusDist (-y) ≤ torusDist y := fun y => by
    calc torusDist (-y) ≤ |-y - ((-round y : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
      _ = torusDist y := by unfold torusDist; push_cast; rw [← abs_neg]; congr 1; ring
  exact le_antisymm (key x) (by simpa using key (-x))

/-- Triangle inequality for `torusDist`. -/
theorem torusDist_add_le (x y : ℝ) : torusDist (x + y) ≤ torusDist x + torusDist y := by
  calc torusDist (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; congr 1; ring
    _ ≤ torusDist x + torusDist y := abs_add_le _ _

/-- Triangle inequality for differences. -/
theorem torusDist_sub_le (x y : ℝ) : torusDist (x - y) ≤ torusDist x + torusDist y := by
  simpa [sub_eq_add_neg, torusDist_neg] using torusDist_add_le x (-y)

/-- `torusDist x = 0` exactly when `x` is an integer. -/
theorem torusDist_eq_zero_iff (x : ℝ) : torusDist x = 0 ↔ ∃ z : ℤ, x = z := by
  constructor
  · intro h
    exact ⟨round x, by unfold torusDist at h; linarith [sub_eq_zero.mp (abs_eq_zero.mp h)]⟩
  · rintro ⟨z, rfl⟩; simp [torusDist, round_intCast]

/-- Integers have torus distance `0`. -/
theorem torusDist_intCast (z : ℤ) : torusDist z = 0 := (torusDist_eq_zero_iff _).2 ⟨z, rfl⟩

/-- `torusDist (k x) ≤ k · torusDist x` for natural `k`. -/
theorem torusDist_nat_mul_le (k : Nat) (x : ℝ) : torusDist (k * x) ≤ k * torusDist x := by
  induction k with
  | zero => simpa using (torusDist_intCast 0).le
  | succ k ih =>
    calc torusDist (((k + 1 : Nat) : ℝ) * x) = torusDist (k * x + x) := by push_cast; ring_nf
      _ ≤ torusDist (k * x) + torusDist x := torusDist_add_le _ _
      _ ≤ k * torusDist x + torusDist x := by linarith
      _ = ((k + 1 : Nat) : ℝ) * torusDist x := by push_cast; ring

/-- Subadditivity of `torusDist` over finite sums. -/
theorem torusDist_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    torusDist (∑ i ∈ s, g i) ≤ ∑ i ∈ s, torusDist (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (torusDist_intCast 0).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (torusDist_add_le _ _) (by linarith)

/-- Every integer lies at distance at least `1 / 2` from `1 / 2`. -/
theorem half_le_abs_half_sub_int (w : ℤ) : (1 : ℝ) / 2 ≤ |1 / 2 - (w : ℝ)| := by
  rcases le_or_gt w 0 with h | h
  · have : (w : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ w := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Half-integers are at maximal torus distance `1 / 2`. -/
theorem torusDist_half_add_int (z : ℤ) : torusDist (1 / 2 + z) = 1 / 2 := by
  apply le_antisymm (torusDist_le_half _)
  unfold torusDist
  have := half_le_abs_half_sub_int (round ((1 : ℝ) / 2 + z) - z)
  push_cast at this
  convert this using 2; ring

/-- **Bridge to Barrington–Straubing roots of unity:** `ω_m^a = 1` exactly when `a / m` is at
torus distance `0`. -/
theorem modRoot_zpow_eq_one_iff_torusDist_zero {m : Nat} (hm : 1 ≤ m) (a : ℤ) :
    (modRoot m) ^ a = 1 ↔ torusDist ((a : ℝ) / m) = 0 := by
  rw [modRoot_zpow_eq_one_iff hm, torusDist_eq_zero_iff]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, by push_cast; field_simp⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have : (a : ℝ) = (m : ℝ) * z := by field_simp at hz; linarith
    exact_mod_cast this

/-- **Complex exponential representations are torus representations:** `P` represents `f` in the
Barrington–Straubing complex sense iff `f x = false` exactly when `P(x) / m` is an integer point of
the torus. -/
theorem complexExpModRep_iff_torusDist_zero {m n : Nat} (hm : 1 ≤ m) (f : (Fin n → Bool) → Bool)
    (P : ZModMLPoly m n) :
    ComplexExpModRep m n f P ↔
      ∀ x, f x = false ↔ torusDist (((P.evalBool x).val : ℝ) / m) = 0 := by
  unfold ComplexExpModRep complexExpEval
  refine forall_congr' fun x => ?_
  have h := modRoot_zpow_eq_one_iff_torusDist_zero hm ((P.evalBool x).val : ℤ)
  rw [zpow_natCast, Int.cast_natCast] at h
  rw [h]

/-- Real encoding `b ↦ b / 2` of a Boolean value as a point of the torus. -/
noncomputable def halfBit (b : Bool) : ℝ := if b then 1 / 2 else 0

/-- **BHLR torus approximation:** `P` has degree `≤ d` and `P(x)` is within torus distance `ε` of
`f(x) / 2` on every Boolean input. -/
def TorusApprox {n : Nat} (d : Nat) (ε : ℝ) (f : (Fin n → Bool) → Bool) (P : MultilinearPoly ℝ n) :
    Prop :=
  P.degLe d ∧ ∀ x, torusDist (evalBoolPoly P x - halfBit (f x)) ≤ ε

/-- One Beigel–Tarui summand `C(2k-1, j) y^j (1 - y)^(2k-1-j)`. -/
def btTerm (k j : Nat) (y : ℤ) : ℤ := ((2 * k - 1).choose j : ℤ) * y ^ j * (1 - y) ^ (2 * k - 1 - j)

/-- Beigel–Tarui amplifier `A_k(y) = ∑_{k ≤ j < 2k} C(2k-1, j) y^j (1 - y)^(2k-1-j)`. -/
def beigelTaruiEval (k : Nat) (y : ℤ) : ℤ := ∑ j ∈ Finset.Ico k (2 * k), btTerm k j y

/-- The full binomial sum of Beigel–Tarui summands is `1`. -/
theorem btTerm_sum_range (k : Nat) (y : ℤ) : ∑ j ∈ Finset.range (2 * k - 1 + 1), btTerm k j y = 1 := by
  have h := add_pow y (1 - y) (2 * k - 1)
  rw [show y + (1 - y) = 1 by ring, one_pow] at h
  rw [h]; exact Finset.sum_congr rfl fun j _ => by unfold btTerm; ring

/-- **Beigel–Tarui, zero case:** `m ∣ y` implies `m^k ∣ A_k(y)`. -/
theorem beigelTarui_mod_zero {m y : ℤ} (k : Nat) (h : m ∣ y) : m ^ k ∣ beigelTaruiEval k y := by
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have hy : m ^ k ∣ y ^ j := (pow_dvd_pow_of_dvd h k).trans (pow_dvd_pow y hj.1)
  exact (hy.mul_left _).mul_right _

/-- **Beigel–Tarui, one case:** `m ∣ 1 - y` implies `m^k ∣ 1 - A_k(y)`. -/
theorem beigelTarui_mod_one {m y : ℤ} (k : Nat) (h : m ∣ 1 - y) : m ^ k ∣ 1 - beigelTaruiEval k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => btTerm k j y) (show k ≤ 2 * k by omega)
  have htot : ∑ j ∈ Finset.range (2 * k), btTerm k j y = 1 := by
    have := btTerm_sum_range k y; rwa [show 2 * k - 1 + 1 = 2 * k by omega] at this
  have hrw : 1 - beigelTaruiEval k y = ∑ j ∈ Finset.range k, btTerm k j y := by
    unfold beigelTaruiEval; linarith
  rw [hrw]
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact ((pow_dvd_pow_of_dvd h k).trans (pow_dvd_pow _ (by omega))).mul_left _

/-- Multilinear Beigel–Tarui composition `A_k(P)` built from `pow01`, `compl`, and `mul01`. -/
noncomputable def btMLPoly {n : Nat} (k : Nat) (P : MultilinearPoly ℝ n) : MultilinearPoly ℝ n :=
  MultilinearPoly.sumFin (Finset.Ico k (2 * k)) fun j =>
    MultilinearPoly.smul (((2 * k - 1).choose j : Nat) : ℝ)
      (MultilinearPoly.mul01 (MultilinearPoly.pow01 P j)
        (MultilinearPoly.pow01 (MultilinearPoly.compl P) (2 * k - 1 - j)))

/-- `A_k(P)` has degree at most `(2k - 1) d` when `P` has degree at most `d`. -/
theorem degLe_btMLPoly {n d : Nat} (k : Nat) {P : MultilinearPoly ℝ n} (hP : P.degLe d) :
    (btMLPoly k P).degLe ((2 * k - 1) * d) := by
  refine MultilinearPoly.degLe_sumFin _ _ fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  refine MultilinearPoly.degLe_smul _ (MultilinearPoly.degLe_mono
    (MultilinearPoly.degLe_mul01 (MultilinearPoly.degLe_pow01 hP j)
      (MultilinearPoly.degLe_pow01 (MultilinearPoly.degLe_compl hP) (2 * k - 1 - j))) ?_)
  rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

/-- Boolean embeddings into `ℝ` are idempotent. -/
theorem boolVecToReal_idem {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    MultilinearPoly.boolVecToRing (R := ℝ) x i * MultilinearPoly.boolVecToRing (R := ℝ) x i =
      MultilinearPoly.boolVecToRing (R := ℝ) x i := by
  unfold MultilinearPoly.boolVecToRing MultilinearPoly.boolToRing; split <;> simp

/-- Evaluating the real lift of an integer polynomial gives the real cast of its value. -/
theorem evalBoolPoly_castReal {n : Nat} (P : IntMLPoly n) (x : Fin n → Bool) :
    evalBoolPoly (MultilinearPoly.mapRingHom (Int.castRingHom ℝ) P) x = ((evalBoolPoly P x : ℤ) : ℝ) := by
  have hx : MultilinearPoly.boolVecToRing (R := ℝ) x =
      fun i => Int.castRingHom ℝ (MultilinearPoly.boolVecToRing (R := ℤ) x i) := by
    funext i; unfold MultilinearPoly.boolVecToRing MultilinearPoly.boolToRing; split <;> simp
  unfold evalBoolPoly
  rw [hx, MultilinearPoly.eval_mapRingHom]; rfl

/-- `A_k(P)` evaluates to the real cast of the integer amplifier `A_k(P(x))`. -/
theorem evalBoolPoly_btMLPoly {n : Nat} (k : Nat) (P : IntMLPoly n) (x : Fin n → Bool) :
    evalBoolPoly (btMLPoly k (MultilinearPoly.mapRingHom (Int.castRingHom ℝ) P)) x =
      (beigelTaruiEval k (evalBoolPoly P x) : ℝ) := by
  unfold evalBoolPoly btMLPoly
  rw [MultilinearPoly.eval_sumFin]
  have hP := evalBoolPoly_castReal P x
  unfold evalBoolPoly at hP
  unfold beigelTaruiEval btTerm
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MultilinearPoly.eval_smul, MultilinearPoly.eval_mul01 _ _ _ (boolVecToReal_idem x),
    MultilinearPoly.eval_pow01 _ _ (boolVecToReal_idem x),
    MultilinearPoly.eval_pow01 _ _ (boolVecToReal_idem x), MultilinearPoly.eval_compl, hP]
  ring

/-- The BHLR torus polynomial `⌊m^k / 2⌋ / m^k · A_k(P)`. -/
noncomputable def bhlrTorusPoly {n : Nat} (m k : Nat) (P : IntMLPoly n) : MultilinearPoly ℝ n :=
  MultilinearPoly.smul (((m ^ k / 2 : Nat) : ℝ) / (m : ℝ) ^ k)
    (btMLPoly k (MultilinearPoly.mapRingHom (Int.castRingHom ℝ) P))

/-- `⌊M / 2⌋ / M` is within `1 / (2 M)` of `1 / 2`. -/
theorem abs_halfFloor_div_sub_half {M : Nat} (hM : 1 ≤ M) :
    |((M / 2 : Nat) : ℝ) / M - 1 / 2| ≤ 1 / (2 * M) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (M : ℝ) - 1 ≤ 2 * ((M / 2 : Nat) : ℝ) ∧ 2 * ((M / 2 : Nat) : ℝ) ≤ M := by
    constructor
    · have : M ≤ 2 * (M / 2) + 1 := by omega
      have : (M : ℝ) ≤ 2 * ((M / 2 : Nat) : ℝ) + 1 := by exact_mod_cast this
      linarith
    · have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      exact_mod_cast this
  have hrw : ((M / 2 : Nat) : ℝ) / M - 1 / 2 = (2 * ((M / 2 : Nat) : ℝ) - M) / (2 * M) := by
    field_simp
  rw [hrw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * M),
    div_le_div_iff_of_pos_right (by positivity), abs_le]
  constructor <;> linarith [h2.1, h2.2]

/-- **BHLR Lemma 2.2 (modular to torus):** if an integer polynomial `P` of degree `≤ d` is `≡ 1`
modulo `m` on `f⁻¹(1)` and `≡ 0` on `f⁻¹(0)`, then `⌊m^k / 2⌋ / m^k · A_k(P)` is a degree
`(2k - 1) d` torus approximation of `f` with error `1 / (2 m^k)`. -/
theorem bhlr_modPoly_to_torusApprox {n m d : Nat} (k : Nat) (hm : 1 ≤ m)
    (f : (Fin n → Bool) → Bool) (P : IntMLPoly n) (hP : P.degLe d)
    (hrep : ∀ x, (f x = true → (m : ℤ) ∣ evalBoolPoly P x - 1) ∧
      (f x = false → (m : ℤ) ∣ evalBoolPoly P x)) :
    TorusApprox ((2 * k - 1) * d) (1 / (2 * ((m ^ k : Nat) : ℝ))) f (bhlrTorusPoly m k P) := by
  refine ⟨MultilinearPoly.degLe_smul _ (degLe_btMLPoly k
    (MultilinearPoly.degLe_mapRingHom _ hP)), fun x => ?_⟩
  have hMk : 1 ≤ m ^ k := Nat.one_le_pow _ _ (by omega)
  have hMpos : (0 : ℝ) < ((m ^ k : Nat) : ℝ) := by exact_mod_cast hMk
  have hev : evalBoolPoly (bhlrTorusPoly m k P) x =
      ((m ^ k / 2 : Nat) : ℝ) / ((m ^ k : Nat) : ℝ) * (beigelTaruiEval k (evalBoolPoly P x) : ℝ) := by
    unfold bhlrTorusPoly evalBoolPoly
    rw [MultilinearPoly.eval_smul]
    have := evalBoolPoly_btMLPoly k P x
    unfold evalBoolPoly at this
    rw [this]; push_cast; ring
  rw [hev]
  set c : ℝ := ((m ^ k / 2 : Nat) : ℝ) with hc
  set Mr : ℝ := ((m ^ k : Nat) : ℝ) with hMr
  have hb0 : halfBit false = 0 := rfl
  have hb1 : halfBit true = 1 / 2 := rfl
  have hmk : ((m : ℤ) ^ k : ℤ) = ((m ^ k : Nat) : ℤ) := by push_cast; ring
  cases hfx : f x
  · obtain ⟨t, ht⟩ := beigelTarui_mod_zero k ((hrep x).2 hfx)
    have hval : c / Mr * (beigelTaruiEval k (evalBoolPoly P x) : ℝ) - halfBit false =
        ((((m ^ k / 2 : Nat) : ℤ) * t : ℤ) : ℝ) := by
      rw [ht, hb0, hmk, Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, ← hc, ← hMr]
      field_simp; ring
    rw [hval, torusDist_intCast]; positivity
  · obtain ⟨t, ht⟩ := beigelTarui_mod_one k (dvd_sub_comm.mp ((hrep x).1 hfx))
    have hA : (beigelTaruiEval k (evalBoolPoly P x) : ℝ) = 1 - Mr * t := by
      have : beigelTaruiEval k (evalBoolPoly P x) = 1 - ((m ^ k : Nat) : ℤ) * t := by
        rw [← hmk]; linarith
      rw [this, Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_natCast]
    have hval : c / Mr * (beigelTaruiEval k (evalBoolPoly P x) : ℝ) - halfBit true =
        (c / Mr - 1 / 2) + ((-(((m ^ k / 2 : Nat) : ℤ) * t) : ℤ) : ℝ) := by
      rw [hA, hb1, Int.cast_neg, Int.cast_mul, Int.cast_natCast, ← hc]
      field_simp; ring
    rw [hval, torusDist_add_int]
    exact le_trans (torusDist_le_abs _) (abs_halfFloor_div_sub_half hMk)

/-! ### BHLR §3: Symmetric Torus Polynomials -/

/-- A univariate real polynomial `p` of degree `≤ d` is an `ε`-torus approximation of the symmetric
function `f` (given by its values on Hamming weights `0..n`). -/
def SymTorusApprox (n d : Nat) (ε : ℝ) (f : Fin (n + 1) → Bool) (p : Polynomial ℝ) : Prop :=
  p.natDegree ≤ d ∧ ∀ w : Fin (n + 1), torusDist (p.eval (w.val : ℝ) - halfBit (f w)) ≤ ε

/-- Discretized fractional part `⌊M · frac(c)⌋ ∈ {0, …, M - 1}`. -/
noncomputable def fracCode (M : Nat) (hM : 0 < M) (c : ℝ) : Fin M :=
  ⟨(⌊(M : ℝ) * Int.fract c⌋).toNat, by
    have h1 : (M : ℝ) * Int.fract c < M := by
      have := Int.fract_lt_one c
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      nlinarith
    have h2 : ⌊(M : ℝ) * Int.fract c⌋ < M := by
      rw [Int.floor_lt]; exact_mod_cast h1
    omega⟩

/-- Equal codes force fractional parts within `1 / M`. -/
theorem abs_fract_sub_lt_of_fracCode_eq {M : Nat} (hM : 0 < M) {a b : ℝ}
    (h : fracCode M hM a = fracCode M hM b) : |Int.fract a - Int.fract b| < 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hnn : ∀ c : ℝ, 0 ≤ ⌊(M : ℝ) * Int.fract c⌋ := fun c =>
    Int.floor_nonneg.mpr (mul_nonneg hM'.le (Int.fract_nonneg c))
  have hfl : ⌊(M : ℝ) * Int.fract a⌋ = ⌊(M : ℝ) * Int.fract b⌋ := by
    have := congrArg Fin.val h
    simp only [fracCode] at this
    have ha := Int.toNat_of_nonneg (hnn a)
    have hb := Int.toNat_of_nonneg (hnn b)
    omega
  have := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  rw [← mul_sub, abs_mul, abs_of_pos hM'] at this
  rw [lt_div_iff₀ hM']; linarith

/-- Monomials of degree `≤ d` at Hamming weights `w ≤ n` are bounded by `(n + 1)^d`. -/
theorem pow_le_succ_pow {n d j : Nat} (w : Fin (n + 1)) (hj : j ≤ d) :
    ((w.val : ℝ)) ^ j ≤ ((n + 1 : Nat) : ℝ) ^ d := by
  have hw : (w.val : ℝ) ≤ ((n + 1 : Nat) : ℝ) := by
    have := w.isLt; exact_mod_cast this.le
  calc (w.val : ℝ) ^ j ≤ ((n + 1 : Nat) : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hw j
    _ ≤ ((n + 1 : Nat) : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) hj

/-- **BHLR Lemma 3.1 (symmetric counting bound):** if every symmetric function on `n` bits has a
degree-`d` `ε`-torus approximation and `2 ε + (d + 1)(n + 1)^d / M < 1 / 2`, then
`2^(n+1) ≤ M^(d+1)`. -/
theorem bhlr_sym_torus_counting_lb (n d M : Nat) (hM : 0 < M) (ε : ℝ)
    (happrox : ∀ f : Fin (n + 1) → Bool, ∃ p, SymTorusApprox n d ε f p)
    (hgap : 2 * ε + (d + 1) * ((n + 1 : Nat) : ℝ) ^ d / M < 1 / 2) :
    2 ^ (n + 1) ≤ M ^ (d + 1) := by
  classical
  choose p hp using happrox
  let code : (Fin (n + 1) → Bool) → (Fin (d + 1) → Fin M) :=
    fun f j => fracCode M hM ((p f).coeff j)
  have hinj : Function.Injective code := by
    intro f g hfg
    funext w
    by_contra hne
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hcoef : ∀ j : Fin (d + 1),
        |Int.fract ((p f).coeff j) - Int.fract ((p g).coeff j)| < 1 / M := fun j =>
      abs_fract_sub_lt_of_fracCode_eq hM (congrFun hfg j)
    have hevf := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp f).1) (w.val : ℝ)
    have hevg := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp g).1) (w.val : ℝ)
    let Z : ℤ := ∑ j ∈ Finset.range (d + 1),
      (⌊(p f).coeff j⌋ - ⌊(p g).coeff j⌋) * (w.val : ℤ) ^ j
    let E : ℝ := ∑ j ∈ Finset.range (d + 1),
      (Int.fract ((p f).coeff j) - Int.fract ((p g).coeff j)) * (w.val : ℝ) ^ j
    have hsplit : (p f).eval (w.val : ℝ) - (p g).eval (w.val : ℝ) = E + Z := by
      rw [hevf, hevg, ← Finset.sum_sub_distrib]
      simp only [E, Z]; push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.floor_add_fract ((p f).coeff j), ← Int.floor_add_fract ((p g).coeff j)]
      simp only [Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_fract, add_zero,
        Int.fract_fract]
      ring
    have hE : |E| ≤ (d + 1) * ((n + 1 : Nat) : ℝ) ^ d / M := by
      calc |E| ≤ ∑ j ∈ Finset.range (d + 1),
            |Int.fract ((p f).coeff j) - Int.fract ((p g).coeff j)| * (w.val : ℝ) ^ j := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) w.val) j)]
        _ ≤ ∑ _j ∈ Finset.range (d + 1), (1 / (M : ℝ)) * ((n + 1 : Nat) : ℝ) ^ d := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            exact mul_le_mul (hcoef ⟨j, hj⟩).le (pow_le_succ_pow w (by omega)) (by positivity)
              (by positivity)
        _ = (d + 1) * ((n + 1 : Nat) : ℝ) ^ d / M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h05 : torusDist (2⁻¹ : ℝ) = 2⁻¹ := by simpa using torusDist_half_add_int 0
    have hhalf : torusDist (halfBit (f w) - halfBit (g w)) = 1 / 2 := by
      cases hf : f w <;> cases hg : g w <;> simp_all [halfBit, torusDist_neg]
    have hdecomp : halfBit (f w) - halfBit (g w) =
        -((p f).eval (w.val : ℝ) - halfBit (f w)) + (E + Z) +
          ((p g).eval (w.val : ℝ) - halfBit (g w)) := by
      rw [← hsplit]; ring
    have hbound : torusDist (halfBit (f w) - halfBit (g w)) ≤ ε + |E| + ε := by
      rw [hdecomp]
      refine le_trans (torusDist_add_le _ _) (add_le_add (le_trans (torusDist_add_le _ _)
        (add_le_add (by rw [torusDist_neg]; exact (hp f).2 w) ?_)) ((hp g).2 w))
      rw [torusDist_add_int]; exact torusDist_le_abs E
    linarith
  have := Fintype.card_le_of_injective code hinj
  simpa [Fintype.card_fun] using this

/-- Symmetric majority on `2N + 1` bits as a function of the Hamming weight. -/
def majSym (N : Nat) (W : Fin (2 * N + 1 + 1)) : Bool := decide (N + 1 ≤ W.val)

/-- Shifted difference `P(X + n + 1 - t) - P(X + n - t)`, the majority-padding approximation of the
indicator of Hamming weight `t`. -/
noncomputable def symDeltaPoly (n t : Nat) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.X + Polynomial.C ((n + 1 - t : Nat) : ℝ)) -
    P.comp (Polynomial.X + Polynomial.C ((n - t : Nat) : ℝ))

/-- Composition with an affine shift preserves the degree bound. -/
theorem natDegree_comp_shift_le {P : Polynomial ℝ} {d : Nat} (hP : P.natDegree ≤ d) (s : ℝ) :
    (P.comp (Polynomial.X + Polynomial.C s)).natDegree ≤ d := by
  refine le_trans Polynomial.natDegree_comp_le ?_
  have : (Polynomial.X + Polynomial.C s : Polynomial ℝ).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  calc P.natDegree * (Polynomial.X + Polynomial.C s).natDegree ≤ d * 1 :=
        Nat.mul_le_mul hP this
    _ = d := Nat.mul_one d

/-- **BHLR majority padding:** a degree-`d` `ε`-torus approximation of `MAJ_{2n+1}` yields, for
every symmetric `f` on `n` bits, a degree-`d` `2 (n + 1) ε`-torus approximation of `f`. -/
theorem bhlr_maj_padding_approx {n d : Nat} {ε : ℝ} {P : Polynomial ℝ}
    (hP : SymTorusApprox (2 * n + 1) d ε (majSym n) P) (f : Fin (n + 1) → Bool) :
    SymTorusApprox n d (2 * (n + 1) * ε)
      f (∑ t : Fin (n + 1), if f t then symDeltaPoly n t.val P else 0) := by
  classical
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_, fun w => ?_⟩
  · split
    · exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (natDegree_comp_shift_le hP.1 _) (natDegree_comp_shift_le hP.1 _))
    · simp
  -- Approximation at each shifted point.
  have happ : ∀ s : Nat, w.val + s ≤ 2 * n + 1 →
      torusDist (P.eval ((w.val : ℝ) + s) - halfBit (decide (n + 1 ≤ w.val + s))) ≤ ε := by
    intro s hs
    have := hP.2 ⟨w.val + s, by omega⟩
    simpa [majSym] using this
  have hterm : ∀ t : Fin (n + 1),
      (if f t then (symDeltaPoly n t.val P).eval (w.val : ℝ) else 0) -
        (if f t then halfBit (decide (w.val = t.val)) else 0) =
      if f t then
        (P.eval ((w.val : ℝ) + ((n + 1 - t.val : Nat) : ℝ)) -
            halfBit (decide (n + 1 ≤ w.val + (n + 1 - t.val)))) -
          (P.eval ((w.val : ℝ) + ((n - t.val : Nat) : ℝ)) -
            halfBit (decide (n + 1 ≤ w.val + (n - t.val))))
      else 0 := by
    intro t
    split
    · simp only [symDeltaPoly, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have ht := t.isLt
      have hw := w.isLt
      by_cases hwt : w.val = t.val
      · simp [hwt, halfBit, show ¬ (n + 1 ≤ t.val + (n - t.val)) by omega]
        ring
      · by_cases hlt : t.val < w.val
        · simp [hwt, halfBit, show n + 1 ≤ w.val + (n + 1 - t.val) by omega,
            show n + 1 ≤ w.val + (n - t.val) by omega]
        · simp [hwt, halfBit, show ¬ (n + 1 ≤ w.val + (n + 1 - t.val)) by omega,
            show ¬ (n + 1 ≤ w.val + (n - t.val)) by omega]
    · simp
  have hsumHalf : (∑ t : Fin (n + 1), if f t then halfBit (decide (w.val = t.val)) else 0) =
      halfBit (f w) := by
    rw [Finset.sum_eq_single w]
    · cases f w <;> simp [halfBit]
    · intro t _ htw
      have : w.val ≠ t.val := fun h => htw (Fin.ext h).symm
      simp [this, halfBit]
    · simp
  rw [Polynomial.eval_finsetSum, ← hsumHalf]
  have hpush : (∑ t : Fin (n + 1), (if f t then symDeltaPoly n t.val P else 0).eval (w.val : ℝ)) =
      ∑ t : Fin (n + 1), if f t then (symDeltaPoly n t.val P).eval (w.val : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp
  rw [hpush, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun t _ => hterm t]
  refine le_trans (torusDist_sum_le _ _) ?_
  calc ∑ t : Fin (n + 1), torusDist (if f t then
          (P.eval ((w.val : ℝ) + ((n + 1 - t.val : Nat) : ℝ)) -
              halfBit (decide (n + 1 ≤ w.val + (n + 1 - t.val)))) -
            (P.eval ((w.val : ℝ) + ((n - t.val : Nat) : ℝ)) -
              halfBit (decide (n + 1 ≤ w.val + (n - t.val))))
        else 0)
      ≤ ∑ _t : Fin (n + 1), (ε + ε) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have ht := t.isLt
        have hw := w.isLt
        split
        · exact le_trans (torusDist_sub_le _ _)
            (add_le_add (happ _ (by omega)) (happ _ (by omega)))
        · have hε : 0 ≤ ε := le_trans (torusDist_nonneg _) (hP.2 0)
          have h0 : torusDist 0 = 0 := by simpa using torusDist_intCast 0
          rw [h0]; linarith
    _ = 2 * (n + 1) * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **BHLR Lemma 3.2 (majority to all symmetric functions):** a degree-`d` torus approximation of
`MAJ_{2n+1}` with error `ε ≤ 1 / (16 (n + 1))` forces `2^(n+1) ≤ (4 (d + 1)(n + 1)^d + 1)^(d+1)`,
so `d = Ω(√(n / log n))`. -/
theorem bhlr_sym_maj_to_all_sym_lb {n d : Nat} {ε : ℝ} {P : Polynomial ℝ}
    (hP : SymTorusApprox (2 * n + 1) d ε (majSym n) P) (hε : 16 * (n + 1) * ε ≤ 1) :
    2 ^ (n + 1) ≤ (4 * (d + 1) * (n + 1) ^ d + 1) ^ (d + 1) := by
  set M := 4 * (d + 1) * (n + 1) ^ d + 1 with hMdef
  have hMpos : 0 < M := by omega
  refine bhlr_sym_torus_counting_lb n d M hMpos (2 * (n + 1) * ε)
    (fun f => ⟨_, bhlr_maj_padding_approx hP f⟩) ?_
  have hM' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hK : (d + 1) * ((n + 1 : Nat) : ℝ) ^ d / M < 1 / 4 := by
    rw [div_lt_iff₀ hM']
    have : ((M : Nat) : ℝ) = 4 * (d + 1) * ((n + 1 : Nat) : ℝ) ^ d + 1 := by
      rw [hMdef]; push_cast; ring
    rw [this]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ ((n + 1 : Nat) : ℝ) by positivity) d]
  nlinarith

/-! ## Section 3: Krishan–Vishwanathan Torus Duality (Scoped) -/

/-- Integral dual witness: `γ` is orthogonal to every monomial of degree `≤ d` on `{0, 1}^n`. -/
def TorusDualWitness (n d : Nat) (γ : (Fin n → Bool) → ℤ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ d →
    ∑ x : Fin n → Bool, γ x * ∏ i ∈ S, MultilinearPoly.boolToRing (R := ℤ) (x i) = 0

/-- **Weak duality:** a dual witness annihilates every real polynomial of degree `≤ d`. -/
theorem kv_dual_weak_duality {n d : Nat} {γ : (Fin n → Bool) → ℤ} (hγ : TorusDualWitness n d γ)
    {P : MultilinearPoly ℝ n} (hP : P.degLe d) : ∑ x, (γ x : ℝ) * evalBoolPoly P x = 0 := by
  unfold evalBoolPoly MultilinearPoly.eval
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : d < S.card
  · simp [hP S hS]
  · have h := hγ S (by omega)
    have hcast : ∀ x : Fin n → Bool, ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := ℝ) x i =
        ((∏ i ∈ S, MultilinearPoly.boolToRing (R := ℤ) (x i) : ℤ) : ℝ) := by
      intro x; push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold MultilinearPoly.boolVecToRing MultilinearPoly.boolToRing; split <;> simp
    calc ∑ x, (γ x : ℝ) * (P S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := ℝ) x i)
        = P S * ((∑ x, γ x * ∏ i ∈ S, MultilinearPoly.boolToRing (R := ℤ) (x i) : ℤ) : ℝ) := by
          push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hcast]; push_cast; ring
      _ = 0 := by rw [h]; simp

/-- **Odd dual obstruction:** an integral dual witness with odd inner product against `f` rules out
every degree-`d` `ε`-torus approximation unless `1 ≤ 2 ε ∑ |γ|`. -/
theorem kv_odd_int_dual_witness {n d : Nat} {γ : (Fin n → Bool) → ℤ} (hγ : TorusDualWitness n d γ)
    {f : (Fin n → Bool) → Bool} (hodd : Odd (∑ x, γ x * (if f x then 1 else 0)))
    {ε : ℝ} {P : MultilinearPoly ℝ n} (hP : TorusApprox d ε f P) :
    1 ≤ 2 * ε * ∑ x, |(γ x : ℝ)| := by
  set r : (Fin n → Bool) → ℤ := fun x => round (evalBoolPoly P x - halfBit (f x))
  set e : (Fin n → Bool) → ℝ := fun x => evalBoolPoly P x - halfBit (f x) - r x
  have he : ∀ x, |e x| ≤ ε := fun x => hP.2 x
  have hzero := kv_dual_weak_duality hγ hP.1
  obtain ⟨K, hK⟩ := hodd
  set O := ∑ x, γ x * (if f x then 1 else 0)
  have hhalf : ∑ x, (γ x : ℝ) * halfBit (f x) = (O : ℝ) / 2 := by
    simp only [O]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f x <;> simp [halfBit]; ring
  have hsum : ∑ x, (γ x : ℝ) * e x = -((O : ℝ) / 2 + ((∑ x, γ x * r x : ℤ) : ℝ)) := by
    have : ∑ x, (γ x : ℝ) * e x =
        ∑ x, (γ x : ℝ) * evalBoolPoly P x - ∑ x, (γ x : ℝ) * halfBit (f x) -
          ∑ x, (γ x : ℝ) * (r x : ℝ) := by
      simp only [e, mul_sub, Finset.sum_sub_distrib]
    rw [this, hzero, hhalf]; push_cast; ring
  have hodd' : (1 : ℝ) / 2 ≤ |∑ x, (γ x : ℝ) * e x| := by
    rw [hsum, abs_neg]
    have hI : (O : ℝ) / 2 + ((∑ x, γ x * r x : ℤ) : ℝ) =
        ((2 * K + 1 + 2 * ∑ x, γ x * r x : ℤ) : ℝ) / 2 := by
      rw [← hK]; push_cast; ring
    rw [hI, abs_div, abs_two]
    have hne : (2 * K + 1 + 2 * ∑ x, γ x * r x : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |((2 * K + 1 + 2 * ∑ x, γ x * r x : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    linarith
  have hle : |∑ x, (γ x : ℝ) * e x| ≤ ε * ∑ x, |(γ x : ℝ)| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)
  linarith

/-- Sign factor `+1` for a true coordinate and `-1` for a false one. -/
def pmSign (b : Bool) : ℤ := if b then 1 else -1

/-- The low block `{i : i < d + 1}` of coordinates. -/
def lowBlock (n d : Nat) : Finset (Fin n) := Finset.univ.filter fun i => i.val < d + 1

/-- **Möbius dual of `AND_n`:** `(-1)^{#false coordinates among the first d + 1}` on inputs whose
remaining coordinates are all true, and `0` elsewhere. -/
def mobiusAndDual (n d : Nat) (x : Fin n → Bool) : ℤ :=
  if ∀ i : Fin n, d + 1 ≤ i.val → x i = true then ∏ i ∈ lowBlock n d, pmSign (x i) else 0

/-- Flip coordinate `j` of `x`. -/
def flipAt {n : Nat} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x j (!x j)

/-- Flipping a low coordinate negates the Möbius dual. -/
theorem mobiusAndDual_flipAt {n d : Nat} {j : Fin n} (hj : j.val < d + 1) (x : Fin n → Bool) :
    mobiusAndDual n d (flipAt j x) = -mobiusAndDual n d x := by
  classical
  have hsupp : (∀ i : Fin n, d + 1 ≤ i.val → flipAt j x i = true) ↔
      (∀ i : Fin n, d + 1 ≤ i.val → x i = true) := by
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have : i ≠ j := fun h => by subst h; omega
    simp [flipAt, this]
  have hjmem : j ∈ lowBlock n d := by
    simp only [lowBlock, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
  unfold mobiusAndDual
  rw [if_congr hsupp rfl rfl]
  split
  · rw [← Finset.mul_prod_erase _ _ hjmem, ← Finset.mul_prod_erase _ _ hjmem]
    have hrest : ∏ i ∈ (lowBlock n d).erase j, pmSign (flipAt j x i) =
        ∏ i ∈ (lowBlock n d).erase j, pmSign (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ≠ j := Finset.ne_of_mem_erase hi
      simp [flipAt, this]
    rw [hrest]
    simp only [flipAt, Function.update_self]
    cases x j <;> simp [pmSign]
  · simp

/-- The Möbius dual of `AND_n` is orthogonal to all monomials of degree `≤ d` when `d < n`. -/
theorem mobiusAndDual_witness {n d : Nat} (hd : d < n) : TorusDualWitness n d (mobiusAndDual n d) := by
  classical
  intro S hS
  obtain ⟨j, hjlow, hjS⟩ : ∃ j : Fin n, j.val < d + 1 ∧ j ∉ S := by
    by_contra hcon
    push Not at hcon
    have hinj : Set.InjOn (fun i : Fin (d + 1) => (Fin.castLE (by omega) i : Fin n))
        (Finset.univ : Finset (Fin (d + 1))) := by
      intro a _ b _ hab; exact Fin.castLE_injective _ hab
    have := Finset.card_le_card_of_injOn _ (fun i _ => hcon _ (by have := i.isLt; simp; omega)) hinj
    simp at this; omega
  refine Finset.sum_involution (fun x _ => flipAt j x) (fun x _ => ?_) (fun x _ _ => ?_)
    (fun _ _ => Finset.mem_univ _) (fun x _ => ?_)
  · have hprod : ∏ i ∈ S, MultilinearPoly.boolToRing (R := ℤ) (flipAt j x i) =
        ∏ i ∈ S, MultilinearPoly.boolToRing (R := ℤ) (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ≠ j := fun h => hjS (h ▸ hi)
      simp [flipAt, this]
    rw [hprod, mobiusAndDual_flipAt hjlow]; ring
  · intro h
    have := congrFun h j
    simp [flipAt] at this
  · funext i
    by_cases hij : i = j
    · subst hij; simp [flipAt]
    · simp [flipAt, hij]

/-- The Möbius dual has `L¹` norm at most `2^(d+1)`. -/
theorem mobiusAndDual_l1_le {n d : Nat} (hd : d < n) :
    ∑ x, |(mobiusAndDual n d x : ℝ)| ≤ 2 ^ (d + 1) := by
  classical
  let supp : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => ∀ i : Fin n, d + 1 ≤ i.val → x i = true
  have habs : ∀ x, |(mobiusAndDual n d x : ℝ)| = if x ∈ supp then 1 else 0 := by
    intro x
    have hpm : ∀ s : Finset (Fin n), |((∏ i ∈ s, pmSign (x i) : ℤ) : ℝ)| = 1 := by
      intro s; push_cast; rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [pmSign]
    unfold mobiusAndDual
    by_cases h : ∀ i : Fin n, d + 1 ≤ i.val → x i = true
    · have hx : x ∈ supp := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      rw [ite_eq_left h, ite_eq_left hx]; exact hpm _
    · have hx : x ∉ supp := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      rw [ite_eq_right h, ite_eq_right hx]; simp
  simp only [habs, Finset.sum_boole]
  have hinj : Set.InjOn (fun x : Fin n → Bool => fun i : Fin (d + 1) => x (Fin.castLE (by omega) i))
      (supp : Set (Fin n → Bool)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    funext i
    by_cases hi : i.val < d + 1
    · have := congrFun hxy ⟨i.val, hi⟩
      simpa using this
    · rw [hx i (by omega), hy i (by omega)]
  have := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  have hcard : (Finset.univ : Finset (Fin (d + 1) → Bool)).card = 2 ^ (d + 1) := by
    simp [Finset.card_univ]
  rw [hcard] at this
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast this

/-- The Möbius dual has inner product exactly `1` with `AND_n`. -/
theorem mobiusAndDual_inner_and (n d : Nat) :
    ∑ x, mobiusAndDual n d x * (if andFin n x then 1 else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [mobiusAndDual, andFin, pmSign]
  · intro x _ hx
    have : andFin n x = false := by
      rw [Bool.eq_false_iff]; intro h
      exact hx (funext fun i => (andFin_eq_true_iff x).mp h i)
    simp [this]
  · simp

/-- **KV Theorem 1.3 for `AND_n`:** for `d < n`, no degree-`d` torus polynomial approximates
`AND_n` with error `ε < 1 / 2^(d+2)`. -/
theorem kv_and_torus_deg_lb {n d : Nat} (hd : d < n) {ε : ℝ} (hε : ε < 1 / 2 ^ (d + 2))
    (P : MultilinearPoly ℝ n) : ¬ TorusApprox d ε (andFin n) P := by
  intro hP
  have hodd : Odd (∑ x, mobiusAndDual n d x * (if andFin n x then 1 else 0)) := by
    rw [mobiusAndDual_inner_and]; exact odd_one
  have h1 := kv_odd_int_dual_witness (mobiusAndDual_witness hd) hodd hP
  have hε0 : 0 ≤ ε := le_trans (torusDist_nonneg _) (hP.2 (fun _ => true))
  have hl1 := mobiusAndDual_l1_le (n := n) hd
  have h2 : 2 * ε * ∑ x, |(mobiusAndDual n d x : ℝ)| ≤ 2 * ε * 2 ^ (d + 1) :=
    mul_le_mul_of_nonneg_left hl1 (by positivity)
  have h3 : 2 * ε * (2 : ℝ) ^ (d + 1) = ε * 2 ^ (d + 2) := by ring
  have h4 : ε * (2 : ℝ) ^ (d + 2) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hε
  linarith

/-- **KV §4.1 sharpness:** an `ε`-torus approximation of `AND_n` with `ε < 1 / 2^(n+1)` must have
degree at least `n`. -/
theorem kv_and_full_deg_sharpness {n d : Nat} {ε : ℝ} (hε : ε < 1 / 2 ^ (n + 1))
    {P : MultilinearPoly ℝ n} (hP : TorusApprox d ε (andFin n) P) : n ≤ d := by
  by_contra hlt
  push Not at hlt
  refine kv_and_torus_deg_lb hlt (lt_of_lt_of_le hε ?_) P hP
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The exact degree-`n` torus representation `x_1 ⋯ x_n / 2` of `AND_n`. -/
noncomputable def andHalfPoly (n : Nat) : MultilinearPoly ℝ n :=
  fun S => if S = Finset.univ then 1 / 2 else 0

/-- **Upper bound matching `kv_and_full_deg_sharpness`:** `AND_n` has an exact (`ε = 0`) degree-`n`
torus representation. -/
theorem kv_and_exact_deg_n (n : Nat) : TorusApprox n 0 (andFin n) (andHalfPoly n) := by
  classical
  refine ⟨fun S hS => ?_, fun x => ?_⟩
  · have : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  · have hev : evalBoolPoly (andHalfPoly n) x = halfBit (andFin n x) := by
      unfold evalBoolPoly MultilinearPoly.eval andHalfPoly
      rw [Finset.sum_eq_single Finset.univ (fun S _ hS => by simp [hS]) (by simp)]
      rw [ite_eq_left rfl]
      by_cases h : ∀ i, x i = true
      · have ha : andFin n x = true := (andFin_eq_true_iff x).mpr h
        rw [ha, Finset.prod_eq_one fun i _ => by
          simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, h i]]
        simp [halfBit]
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have ha : andFin n x = false := by
          rw [Bool.eq_false_iff]; intro h'; exact hi ((andFin_eq_true_iff x).mp h' i)
        rw [ha, Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hi])]
        simp [halfBit]
    rw [hev, sub_self]; simpa using (torusDist_intCast 0).le

/-! ## Section 4: Concrete Finite Witnesses (`decide`) -/

/-- Beigel–Tarui divisibility at `k = 2`, `m = 3`: `9 ∣ A_2(y)` for `y ∈ {0, 3, 6}` and
`9 ∣ 1 - A_2(y)` for `y ∈ {1, 4, -2}`. -/
theorem beigelTarui_k2_divisibility_witness :
    beigelTaruiEval 2 0 % 9 = 0 ∧ beigelTaruiEval 2 3 % 9 = 0 ∧ beigelTaruiEval 2 6 % 9 = 0 ∧
      (1 - beigelTaruiEval 2 1) % 9 = 0 ∧ (1 - beigelTaruiEval 2 4) % 9 = 0 ∧
      (1 - beigelTaruiEval 2 (-2)) % 9 = 0 := by
  decide

/-- The Möbius dual of `AND_3` at `d = 1`: values on the all-true input and its low flips, and
vanishing off the support. -/
theorem kv_mobius_and3_dual_witness :
    mobiusAndDual 3 1 ![true, true, true] = 1 ∧ mobiusAndDual 3 1 ![false, true, true] = -1 ∧
      mobiusAndDual 3 1 ![true, false, true] = -1 ∧ mobiusAndDual 3 1 ![false, false, true] = 1 ∧
      mobiusAndDual 3 1 ![true, true, false] = 0 := by
  decide

/-- Binomial null-space identity `∑_{w ≤ 3} (-1)^w C(3, w) w^j = 0` for `j ∈ {0, 1, 2}`: the
symmetric dual `(-1)^w C(d + 1, w)` at `d = 2` annihilates every polynomial of degree `≤ 2`. -/
theorem kv_sym_binom_nullspace_witness :
    ∀ j : Fin 3, ∑ w ∈ Finset.range 4, (-1 : ℤ) ^ w * (Nat.choose 3 w : ℤ) * (w : ℤ) ^ j.val = 0 := by
  decide

/-- Residue indicator instance: weights `(4, 5, 7)` modulo `3` with residue `r = 1`. -/
theorem gk98_modResidue_k3_witness :
    modResidueIndicatorSum 3 1 ![4, 5, 7] ![true, false, false] = 1 ∧
      modResidueIndicatorSum 3 1 ![4, 5, 7] ![true, true, false] = 0 ∧
      modResidueIndicatorSum 3 1 ![4, 5, 7] ![true, true, true] = 1 := by
  decide

end PNP.GoldmannKarpinskiAndTorusDualityCore
