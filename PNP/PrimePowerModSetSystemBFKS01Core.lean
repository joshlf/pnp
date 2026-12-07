/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CompositeModulusPolynomialCore
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Babai–Frankl–Kutin–Štefankovič (`2001`) Prime-Power Modular Set Systems

This module formalizes the prime-power modular intersection theorems of Babai, Frankl, Kutin,
and Štefankovič (*J. Combin. Theory Ser. A* 95(1):157–173, 2001, `doi:10.1006/jcta.2000.3149`,
*"Set systems with restricted intersections modulo prime powers"*): although the ring `ZMod (p^a)`
has abundant zero divisors whenever `a ≥ 2`, prime-power moduli do **not** cause superpolynomial
set-system blowup (in stark contrast to composite moduli `m` with `ω(m) ≥ 2` such as `m = 6`,
formalized in `PNP.Grolmusz00CompositeModSetSystemCore`).

## Related Mechanizations & Scope

Constructively credits and extends prime-modulus and inclusion-matrix formalizations in
`google-deepmind/formal-papers` (`PaperLib/Combinatorics/SetFamily/ExtremalToolkit/`
`FisherRayChaudhuriWilson.lean`) and `cslib-community/cslib-frontier`
(`CslibFrontier/Foundations/Combinatorics/SetFamily/RayChaudhuriWilson.lean`,
`FranklWilsonInclusion.lean`), both of which treat prime moduli `p` (`k < p`). This module
proves the full prime-power (`q = p ^ a`) theory over `ZMod p` and `ℤ`/`ℚ`:

1. **Lucas-Binomial Divisibility Polynomial & Finite Witnesses (`Section 1`):**
   - `lucasBinomAlt q z := ∑ j ∈ Finset.range q, (-1 : Int) ^ (q - 1 - j) * Nat.choose z j`.
   - Proves the exact telescoping identity `lucasBinomAlt q z = Nat.choose (z - 1) (q - 1)` for
     `1 ≤ z` and `lucasBinomAlt (p ^ a) z ≡ 1_{p^a ∣ z} (mod p)` for every prime `p` and `a ≥ 1`.
   - Machine-checked `decide` witnesses for `q ∈ {4, 8, 9, 25}` (confirming zero divisors in
     `ZMod 4`, `ZMod 8`, `ZMod 9`, `ZMod 25` do not break Lucas divisibility) alongside the
     explicit composite mod-`6` collapse `lucasBinomAlt 6 8 = 21 ≡ 3 (mod 6)` (`6 ∤ 8`).
   - Shifted Vandermonde indicator `shiftedLucasPoly p a r n A` of degree `≤ p ^ a - 1` over
     `ZMod p` evaluating on `indicatorVec B` to `1` iff `|A ∩ B| ≡ r [MOD p ^ a]`.
2. **Low-Degree Multilinear Dimension & Single-Residue Prime-Power Bound (`Section 2`):**
   - Exact cardinality `card_lowDegSubsets_eq_sum_choose`: the number of subsets of `Fin n` of
     cardinality `≤ D` equals `∑ j ∈ Finset.range (D + 1), Nat.choose n j`.
   - `bfks01_primePow_single_residue_bound`: for any prime power `q = p ^ a` (`a ≥ 1`) and
     family `F` of subsets of `Fin n` whose diagonal residues `|A| mod q` avoid `L` while all
     off-diagonal intersections `|A ∩ B| mod q` lie in `L` (in particular, single diagonal
     residue `|A| ≡ r (mod q)` with `|A ∩ B| ≢ r (mod q)` for `A ≠ B`),
     `F.card ≤ ∑ j ∈ Finset.range q, Nat.choose n j`.
3. **General-`L` Ultrametric `p`-Adic Weight Theorem (`Section 3`):**
   - Explicit `p`-adic valuation `padicValInt p z` on nonzero integers with exact multiplicativity
     and ultrametric inequality.
   - For general `L ⊆ ZMod q` (arbitrary cardinality `|L|`) with `∀ A ∈ F, (A.card : ZMod q) ∉ L`
     and `∀ A ≠ B ∈ F, ((A ∩ B).card : ZMod q) ∈ L`, sorts `L` by increasing `p`-adic proximity
     `v_p(|A| - l)` and builds an integer multilinear polynomial of degree at most
     `bfksGeneralDeg q L := min (q - 1) (2 ^ L.card - 1)` (`≤ 2 ^ L.card - 1`) whose diagonal
     valuation is strictly smaller than every off-diagonal valuation.
   - Proves linear independence over `ℚ` directly via minimum `p`-adic valuation on integer
     combinations, yielding the unified prime-power bound
     `F.card ≤ ∑ j ∈ Finset.range (bfksGeneralDeg q L + 1), Nat.choose n j` (and hence
     `F.card ≤ (n + 1) ^ bfksGeneralDeg q L` with `bfksGeneralDeg q L ≤ 2 ^ L.card - 1`).
-/

namespace PNP.PrimePowerModSetSystemBFKS01Core

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open scoped BigOperators

/-! ## Section 1: Lucas-Binomial Divisibility Polynomial & Concrete Witnesses -/

/-- Exact integer Lucas-binomial alternating sum
`f_q(z) = ∑_{j = 0}^{q - 1} (-1)^{q - 1 - j} C(z, j)`. -/
def lucasBinomAlt (q z : Nat) : Int :=
  ∑ j ∈ Finset.range q, (-1 : Int) ^ (q - 1 - j) * (Nat.choose z j : Int)

/-- Telescoping Pascal identity for `lucasBinomAlt`: for every `q ≥ 1` and `z ≥ 1`,
`∑_{j = 0}^{q - 1} (-1)^{q - 1 - j} C(z, j) = C(z - 1, q - 1)` in `ℤ`. -/
theorem lucasBinomAlt_eq_choose_pred :
    ∀ (q z : Nat), 1 ≤ q → 1 ≤ z →
      lucasBinomAlt q z = (Nat.choose (z - 1) (q - 1) : Int)
  | 0, _, hq, _ => absurd hq (by omega)
  | 1, z, _, _ => by
      simp [lucasBinomAlt]
  | q + 2, z, _, hz => by
      have hq1 : 1 ≤ q + 1 := by omega
      have ih := lucasBinomAlt_eq_choose_pred (q + 1) z hq1 hz
      dsimp only [lucasBinomAlt] at ih ⊢
      rw [Finset.sum_range_succ]
      have hsub : q + 2 - 1 - (q + 1) = 0 := by omega
      rw [hsub, pow_zero, one_mul]
      have hneg :
          ∑ j ∈ Finset.range (q + 1), (-1 : Int) ^ (q + 2 - 1 - j) * (Nat.choose z j : Int) =
            -(∑ j ∈ Finset.range (q + 1), (-1 : Int) ^ (q + 1 - 1 - j) * (Nat.choose z j : Int)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < q + 1 := Finset.mem_range.mp hj
        have hexp : q + 2 - 1 - j = (q + 1 - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hneg, ih]
      obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      have hsub1 : z'.succ - 1 = z' := Nat.succ_sub_one z'
      have hsub2 : q + 1 - 1 = q := by omega
      have hsub3 : q + 2 - 1 = q + 1 := by omega
      rw [hsub1, hsub2, hsub3, Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- At `z = 0`, `lucasBinomAlt q 0 = (-1) ^ (q - 1)` for every `q ≥ 1`. -/
theorem lucasBinomAlt_zero {q : Nat} (hq : 1 ≤ q) :
    lucasBinomAlt q 0 = (-1 : Int) ^ (q - 1) := by
  dsimp only [lucasBinomAlt]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [Nat.choose_zero_succ_eq_zero hj0]
    simp
  · intro h0
    exact absurd (Finset.mem_range.mpr (by omega)) h0
where
  Nat.choose_zero_succ_eq_zero {j : Nat} (hj : j ≠ 0) : Nat.choose 0 j = 0 := by
    cases j with
    | zero => exact absurd rfl hj
    | succ k => exact Nat.choose_zero_succ k

private theorem neg_one_pow_primePow_sub_one {p : Nat} [Fact p.Prime] (a : Nat) :
    ((((-1 : Int) ^ (p ^ a - 1)) : Int) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hneg1 : ((-1 : Int) : ZMod 2) = (1 : ZMod 2) := by
      rw [Int.cast_neg, Int.cast_one, neg_eq_iff_add_eq_zero]
      rfl
    rw [Int.cast_pow, hneg1, one_pow]
  · have hpow_odd : Odd (p ^ a) := Odd.pow (Nat.odd_iff.mpr hodd)
    obtain ⟨m, hm⟩ := hpow_odd
    have heven : p ^ a - 1 = 2 * m := by omega
    rw [heven, pow_mul]
    norm_num

/-- **Lucas Prime-Power Divisibility Theorem for `lucasBinomAlt` (`lucasBinomAlt_mod_prime`):**
For every prime `p`, exponent `a ≥ 1`, and natural number `z`,
`lucasBinomAlt (p ^ a) z ≡ 1 (mod p)` if `p ^ a ∣ z` and `≡ 0 (mod p)` otherwise. -/
theorem lucasBinomAlt_mod_prime {p : Nat} [Fact p.Prime] {a : Nat} (_ha : 1 ≤ a) (z : Nat) :
    (lucasBinomAlt (p ^ a) z : ZMod p) = if p ^ a ∣ z then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ a := Nat.pow_pos hp.pos
  cases z with
  | zero =>
      rw [lucasBinomAlt_zero hq]
      simp only [dvd_zero, ↓reduceIte]
      exact neg_one_pow_primePow_sub_one (p := p) a
  | succ z' =>
      rw [lucasBinomAlt_eq_choose_pred (p ^ a) (z' + 1) hq (Nat.succ_pos z')]
      simp only [Nat.add_sub_cancel, Int.cast_natCast]
      have hlt : p ^ a - 1 < p ^ a := by omega
      have hper := lucas_choose_periodic_primePow (p := p) a z' (p ^ a - 1) hlt
      have heq : z' + p ^ a = (z' + 1) + (p ^ a - 1) := by omega
      rw [← hper, heq, lucas_choose_add_primePow_sub_one (p := p) a (z' + 1)]

/-- Concrete `decide` witnesses for prime powers `q ∈ {4, 8, 9, 25}`:
1. `ZMod 4`, `ZMod 8`, `ZMod 9`, `ZMod 25` all possess explicit nonzero zero divisors.
2. Nevertheless, `lucasBinomAlt q z` evaluates modulo `p` to the exact divisibility indicator
   `1_{q ∣ z}` across all `z < 3 * q` for `q ∈ {4, 8, 9, 25}`.
3. By contrast, at composite `m = 6 = 2 * 3`, `lucasBinomAlt 6 8 = 21 ≡ 3 ≠ 0 (mod 6)` even
   though `6 ∤ 8` (and `lucasBinomAlt 6 12 = 462 ≡ 0 ≠ 1 (mod 6)` even though `6 ∣ 12`). -/
theorem lucasBinomAlt_primePow_witnesses_and_mod6_failure :
    -- (1) Explicit zero divisors in ZMod (p^a) for q ∈ {4, 8, 9, 25}:
    (((2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0) ∧
     ((2 : ZMod 8) ≠ 0 ∧ (4 : ZMod 8) ≠ 0 ∧ (2 : ZMod 8) * 4 = 0) ∧
     ((3 : ZMod 9) ≠ 0 ∧ (3 : ZMod 9) * 3 = 0) ∧
     ((5 : ZMod 25) ≠ 0 ∧ (5 : ZMod 25) * 5 = 0)) ∧
    -- (2) Exact Lucas divisibility indicator for q ∈ {4, 8, 9, 25}:
    ((∀ z ∈ Finset.range 12, (lucasBinomAlt 4 z : ZMod 2) = if 4 ∣ z then 1 else 0) ∧
     (∀ z ∈ Finset.range 24, (lucasBinomAlt 8 z : ZMod 2) = if 8 ∣ z then 1 else 0) ∧
     (∀ z ∈ Finset.range 27, (lucasBinomAlt 9 z : ZMod 3) = if 9 ∣ z then 1 else 0) ∧
     (∀ z ∈ Finset.range 75, (lucasBinomAlt 25 z : ZMod 5) = if 25 ∣ z then 1 else 0)) ∧
    -- (3) Explicit composite mod-6 collapse at z = 8 (value 21 ≡ 3 mod 6) and z = 12 (value 462 ≡ 0 mod 6):
    (lucasBinomAlt 6 8 = 21 ∧ (lucasBinomAlt 6 8 : ZMod 6) = 3 ∧ ¬ (6 ∣ 8) ∧
     lucasBinomAlt 6 12 = 462 ∧ (lucasBinomAlt 6 12 : ZMod 6) = 0 ∧ (6 ∣ 12)) := by
  refine ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    refine ⟨fun z _ => ?_, fun z _ => ?_, fun z _ => ?_, fun z _ => ?_⟩
    · simpa using lucasBinomAlt_mod_prime (p := 2) (a := 2) (by decide) z
    · simpa using lucasBinomAlt_mod_prime (p := 2) (a := 3) (by decide) z
    · simpa using lucasBinomAlt_mod_prime (p := 3) (a := 2) (by decide) z
    · simpa using lucasBinomAlt_mod_prime (p := 5) (a := 2) (by decide) z
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Direct decidable verification of `lucasBinomAlt` on `q ∈ {4, 8, 9}` over `z < 2 * q`. -/
theorem lucasBinomAlt_decide_small_table :
    (∀ z : Fin 8, (lucasBinomAlt 4 z.val : ZMod 2) = if 4 ∣ z.val then 1 else 0) ∧
    (∀ z : Fin 16, (lucasBinomAlt 8 z.val : ZMod 2) = if 8 ∣ z.val then 1 else 0) ∧
    (∀ z : Fin 18, (lucasBinomAlt 9 z.val : ZMod 3) = if 9 ∣ z.val then 1 else 0) := by
  decide

/-- Elementary symmetric multilinear polynomial `e_j(x|_A)` restricted to variables in `A ⊆ Fin n`,
over any commutative ring `R`: its coefficient on `S` is `1` if `S ⊆ A` and `S.card = j`, else `0`. -/
def subsetElemSym (R : Type*) [Zero R] [One R] {n : Nat} (A : Finset (Fin n)) (j : Nat) :
    MultilinearPoly R n :=
  fun S => if S ⊆ A ∧ S.card = j then 1 else 0

/-- `subsetElemSym R A j` has multilinear degree at most `j`. -/
theorem subsetElemSym_degLe (R : Type*) [Zero R] [One R] {n : Nat} (A : Finset (Fin n)) (j : Nat) :
    (subsetElemSym R A j).degLe j := by
  intro S hS
  dsimp only [subsetElemSym]
  split_ifs with h
  · omega
  · rfl

/-- Evaluating `subsetElemSym R A j` on `indicatorVec B` yields `Nat.choose (A ∩ B).card j`. -/
theorem subsetElemSym_eval_indicatorVec {R : Type*} [CommRing R] {n : Nat}
    (A B : Finset (Fin n)) (j : Nat) :
    MultilinearPoly.eval (subsetElemSym R A j)
      (MultilinearPoly.boolVecToRing (indicatorVec B)) =
      ((Nat.choose (A ∩ B).card j : Nat) : R) := by
  dsimp only [MultilinearPoly.eval, subsetElemSym]
  have hterm : ∀ S : Finset (Fin n),
      (if S ⊆ A ∧ S.card = j then (1 : R) else 0) *
        ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (indicatorVec B) i =
      if S ∈ (A ∩ B).powersetCard j then (1 : R) else 0 := by
    intro S
    dsimp only [MultilinearPoly.boolVecToRing]
    rw [prod_indicatorVec S B]
    by_cases hSA : S ⊆ A ∧ S.card = j
    · by_cases hSB : S ⊆ B
      · have hmem : S ∈ (A ∩ B).powersetCard j :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_inter hSA.1 hSB, hSA.2⟩
        simp [hSA, hSB, hmem]
      · have hnot : S ∉ (A ∩ B).powersetCard j := fun hm =>
          hSB (Finset.Subset.trans (Finset.mem_powersetCard.mp hm).1 Finset.inter_subset_right)
        simp [hSA, hSB, hnot]
    · have hnot : S ∉ (A ∩ B).powersetCard j := fun hm => by
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hm
        exact hSA ⟨Finset.Subset.trans hsub Finset.inter_subset_left, hcard⟩
      simp [hSA, hnot]
  calc ∑ S : Finset (Fin n),
          (if S ⊆ A ∧ S.card = j then (1 : R) else 0) *
            ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (indicatorVec B) i
        = ∑ S : Finset (Fin n), if S ∈ (A ∩ B).powersetCard j then (1 : R) else 0 :=
          Finset.sum_congr rfl fun S _ => hterm S
    _ = ((A ∩ B).powersetCard j).card := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((Nat.choose (A ∩ B).card j : Nat) : R) := by
          rw [Finset.card_powersetCard]

/-- Shifted Lucas-binomial multilinear indicator polynomial over `ZMod p` for residue `r` modulo
`q = p ^ a`:
`∑_{j = 0}^{q - 1} C((q - r % q) + (q - 1), q - 1 - j) · e_j(x|_A)`. -/
def shiftedLucasPoly (p a r n : Nat) (A : Finset (Fin n)) : ZModMLPoly p n :=
  let q := p ^ a
  let shift := (q - r % q) % q
  MultilinearPoly.sumFin (Finset.range q) fun j =>
    MultilinearPoly.smul
      ((Nat.choose (shift + (q - 1)) (q - 1 - j) : Nat) : ZMod p)
      (subsetElemSym (ZMod p) A j)

/-- `shiftedLucasPoly p a r n A` has multilinear degree at most `p ^ a - 1`. -/
theorem shiftedLucasPoly_degLe (p a r n : Nat) (A : Finset (Fin n)) :
    (shiftedLucasPoly p a r n A).degLe (p ^ a - 1) := by
  dsimp only [shiftedLucasPoly]
  refine MultilinearPoly.degLe_sumFin _ _ fun j hj => ?_
  have hjlt : j < p ^ a := Finset.mem_range.mp hj
  exact MultilinearPoly.degLe_smul _
    (MultilinearPoly.degLe_mono (subsetElemSym_degLe (ZMod p) A j) (by omega))

/-- **Exact Evaluation of `shiftedLucasPoly`:** for prime `p` and `a ≥ 1`,
`shiftedLucasPoly p a r n A` evaluates at `indicatorVec B` to `1` in `ZMod p` iff
`(A ∩ B).card ≡ r [MOD p ^ a]`, and `0` otherwise. -/
theorem shiftedLucasPoly_eval_indicatorVec {p : Nat} [Fact p.Prime] {a : Nat} (_ha : 1 ≤ a)
    (r n : Nat) (A B : Finset (Fin n)) :
    (shiftedLucasPoly p a r n A).evalBool (indicatorVec B) =
      if ((A ∩ B).card : ZMod (p ^ a)) = (r : ZMod (p ^ a)) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  set q := p ^ a with hq_def
  have hq_pos : 0 < q := Nat.pow_pos hp.pos
  set shift := (q - r % q) % q with hshift_def
  dsimp only [ZModMLPoly.evalBool, shiftedLucasPoly]
  rw [MultilinearPoly.eval_sumFin]
  have hsum :
      ∑ j ∈ Finset.range q,
        MultilinearPoly.eval
          (MultilinearPoly.smul
            ((Nat.choose (shift + (q - 1)) (q - 1 - j) : Nat) : ZMod p)
            (subsetElemSym (ZMod p) A j))
          (MultilinearPoly.boolVecToRing (indicatorVec B)) =
      ((Nat.choose ((A ∩ B).card + (shift + (q - 1))) (q - 1) : Nat) : ZMod p) := by
    have hvand := Nat.add_choose_eq (A ∩ B).card (shift + (q - 1)) (q - 1)
    rw [hvand, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Nat.choose (A ∩ B).card i * Nat.choose (shift + (q - 1)) j)]
    have hq_eq : (q - 1).succ = q := by omega
    rw [hq_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MultilinearPoly.eval_smul, subsetElemSym_eval_indicatorVec, Nat.cast_mul, mul_comm]
  rw [hsum]
  have hassoc : (A ∩ B).card + (shift + (q - 1)) = ((A ∩ B).card + shift) + (p ^ a - 1) := by
    omega
  rw [hassoc, lucas_choose_add_primePow_sub_one (p := p) a ((A ∩ B).card + shift)]
  have hiff : p ^ a ∣ (A ∩ B).card + shift ↔
      ((A ∩ B).card : ZMod (p ^ a)) = (r : ZMod (p ^ a)) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, ← hq_def]
    have hshift_mod : (shift + r) % q = 0 := by
      dsimp only [shift]
      have hrm : r % q < q := Nat.mod_lt r hq_pos
      calc (((q - r % q) % q) + r) % q
          = (((q - r % q) % q) % q + r % q) % q := Nat.add_mod _ _ _
        _ = ((q - r % q) % q + (r % q) % q) % q := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = ((q - r % q) + r % q) % q := (Nat.add_mod _ _ _).symm
        _ = q % q := by congr 1; omega
        _ = 0 := Nat.mod_self q
    constructor
    · intro hdvd
      have hmod0 : ((A ∩ B).card + shift) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hsum1 : ((A ∩ B).card + shift + r) % q = r % q := by
        rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod]
      have hsum2 : ((A ∩ B).card + shift + r) % q = (A ∩ B).card % q := by
        rw [Nat.add_assoc, Nat.add_mod, hshift_mod, add_zero, Nat.mod_mod]
      exact hsum2.symm.trans hsum1
    · intro hmod
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod, ← Nat.add_mod, Nat.add_comm, hshift_mod]
  simp only [hiff]

/-! ## Section 2: Low-Degree Multilinear Dimension & Single-Residue Prime-Power Bound -/

/-- The finite set of all subsets of `Fin n` of cardinality at most `D`. -/
def lowDegSubs (n D : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D

/-- Exact cardinality of `lowDegSubs n D`: `∑_{j = 0}^{D} C(n, j)`. -/
theorem card_lowDegSubs_eq_sum_choose (n D : Nat) :
    (lowDegSubs n D).card = ∑ j ∈ Finset.range (D + 1), Nat.choose n j := by
  classical
  have hpart : lowDegSubs n D =
      (Finset.range (D + 1)).biUnion fun j => (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext S
    simp only [lowDegSubs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact Nat.lt_succ_iff.mp hj
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

private theorem succ_mul_choose_succ_eq :
    ∀ n D : Nat, (D + 1) * Nat.choose (n + 1) (D + 1) = (n + 1) * Nat.choose n D
  | 0, 0 => rfl
  | 0, d + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < d + 1)]
      simp
  | n + 1, 0 => by simp
  | n + 1, D + 1 => by
      have h1 := succ_mul_choose_succ_eq n (D + 1)
      have h2 := succ_mul_choose_succ_eq n D
      rw [Nat.choose_succ_succ (n + 1) (D + 1), Nat.mul_add, h1]
      rw [Nat.choose_succ_succ n D] at h2 ⊢
      linarith

/-- Polynomial upper bound `∑_{j = 0}^{D} C(n, j) ≤ (n + 1) ^ D`. -/
theorem sum_choose_le_pow (n D : Nat) :
    ∑ j ∈ Finset.range (D + 1), Nat.choose n j ≤ (n + 1) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hchoose : Nat.choose n (D + 1) ≤ n * (n + 1) ^ D := by
        have hstep : (D + 1) * Nat.choose n (D + 1) ≤ n * Nat.choose n D := by
          cases n with
          | zero => simp
          | succ n' =>
              have hle : Nat.choose n' D ≤ Nat.choose (n' + 1) D :=
                Nat.choose_le_choose D (Nat.le_succ n')
              calc (D + 1) * Nat.choose (n' + 1) (D + 1)
                  = (n' + 1) * Nat.choose n' D := succ_mul_choose_succ_eq n' D
                _ ≤ (n' + 1) * Nat.choose (n' + 1) D := Nat.mul_le_mul_left _ hle
        have hcd : Nat.choose n D ≤ (n + 1) ^ D := by
          have hmem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
          exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) ih
        have hmul : (D + 1) * Nat.choose n (D + 1) ≤ n * (n + 1) ^ D :=
          le_trans hstep (Nat.mul_le_mul_left n hcd)
        have h1 : Nat.choose n (D + 1) ≤ (D + 1) * Nat.choose n (D + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
        exact le_trans h1 hmul
      calc (∑ j ∈ Finset.range (D + 1), Nat.choose n j) + Nat.choose n (D + 1)
          ≤ (n + 1) ^ D + n * (n + 1) ^ D := Nat.add_le_add ih hchoose
        _ = (n + 1) ^ D * (n + 1) := by ring

/-- Submodule of multilinear polynomials over a field `K` of degree at most `D`. -/
def lowDegSubmodule (K : Type*) [Field K] (n D : Nat) :
    Submodule K (MultilinearPoly K n) :=
  { carrier := {P | P.degLe D}
    add_mem' := fun {P Q} hP hQ S hS => by
      change P S + Q S = 0
      rw [hP S hS, hQ S hS, add_zero]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ hP S hS => by
      change c * _ = 0
      rw [hP S hS, mul_zero] }

/-- Dimension bound for `lowDegSubmodule K n D`:
`Module.finrank K (lowDegSubmodule K n D) ≤ ∑_{j = 0}^{D} C(n, j)`. -/
theorem finrank_lowDegSubmodule_le (K : Type*) [Field K] (n D : Nat) :
    Module.finrank K (lowDegSubmodule K n D) ≤
      ∑ j ∈ Finset.range (D + 1), Nat.choose n j := by
  classical
  let basisFn : Finset (Fin n) → MultilinearPoly K n :=
    fun T S => if S = T then (1 : K) else 0
  have hmem : ∀ T ∈ lowDegSubs n D, basisFn T ∈ lowDegSubmodule K n D := by
    intro T hT S hS
    have hTle : T.card ≤ D := (Finset.mem_filter.mp hT).2
    dsimp only [basisFn]
    split_ifs with hST
    · subst hST; omega
    · rfl
  let gens : Finset (MultilinearPoly K n) := (lowDegSubs n D).image basisFn
  have hle_span : lowDegSubmodule K n D ≤ Submodule.span K (gens : Set (MultilinearPoly K n)) := by
    intro P hP
    have hsum : P = ∑ T ∈ lowDegSubs n D, P T • basisFn T := by
      ext S
      rw [Finset.sum_apply]
      by_cases hS : S.card ≤ D
      · have hSmem : S ∈ lowDegSubs n D := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
        rw [Finset.sum_eq_single S]
        · simp [basisFn]
        · intro T _ hTS
          simp [basisFn, Ne.symm hTS]
        · intro hnot; exact absurd hSmem hnot
      · have hgt : D < S.card := Nat.lt_of_not_ge hS
        rw [hP S hgt]
        symm
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTle : T.card ≤ D := (Finset.mem_filter.mp hT).2
        have hne : S ≠ T := fun h => by subst h; omega
        simp [basisFn, hne]
    rw [hsum]
    refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ (P T) (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
  have hfin_span : Module.finrank K (Submodule.span K (gens : Set (MultilinearPoly K n))) ≤
      (lowDegSubs n D).card := by
    have h1 := finrank_span_le_card (R := K) (gens : Set (MultilinearPoly K n))
    have h2 : (gens : Set (MultilinearPoly K n)).toFinset = gens := by ext x; simp
    rw [h2] at h1
    exact le_trans h1 Finset.card_image_le
  have hfin_fg : Module.Finite K (Submodule.span K (gens : Set (MultilinearPoly K n))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet gens)
  have hmono := Submodule.finrank_mono (R := K) hle_span
  rw [← card_lowDegSubs_eq_sum_choose]
  exact le_trans hmono hfin_span

/-- Linear-algebra dimension lemma for multilinear polynomials over a field `K`:
any family `P : ι → MultilinearPoly K n` of degree `≤ D` that is linearly independent over `K`
has cardinality `Fintype.card ι ≤ ∑_{j = 0}^{D} C(n, j)`. -/
theorem card_le_sum_choose_of_linearIndependent {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {n D : Nat} (P : ι → MultilinearPoly K n) (hdeg : ∀ i, (P i).degLe D)
    (hli : LinearIndependent K P) :
    Fintype.card ι ≤ ∑ j ∈ Finset.range (D + 1), Nat.choose n j := by
  let f : ι → lowDegSubmodule K n D := fun i => ⟨P i, hdeg i⟩
  have hli_sub : LinearIndependent K f := by
    refine LinearIndependent.of_comp (lowDegSubmodule K n D).subtype ?_
    exact hli
  have hfin : Module.Finite K (lowDegSubmodule K n D) := by
    classical
    let gens : Finset (MultilinearPoly K n) :=
      (lowDegSubs n D).image fun T S => if S = T then (1 : K) else 0
    have hle : lowDegSubmodule K n D ≤ Submodule.span K (gens : Set (MultilinearPoly K n)) := by
      intro Q hQ
      have hsum : Q = ∑ T ∈ lowDegSubs n D, Q T • (fun S => if S = T then (1 : K) else 0) := by
        ext S; rw [Finset.sum_apply]
        by_cases hS : S.card ≤ D
        · rw [Finset.sum_eq_single S]
          · simp
          · intro T _ hTS; simp [Ne.symm hTS]
          · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩) hn
        · rw [hQ S (Nat.lt_of_not_ge hS)]
          symm
          refine Finset.sum_eq_zero fun T hT => ?_
          have hTle : T.card ≤ D := (Finset.mem_filter.mp hT).2
          have hne : S ≠ T := fun h => by subst h; omega
          simp [hne]
      rw [hsum]
      refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ (Q T) (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
    have hfg : Module.Finite K (Submodule.span K (gens : Set (MultilinearPoly K n))) :=
      Module.Finite.span_of_finite K (Finset.finite_toSet gens)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact le_trans hli_sub.fintype_card_le_finrank (finrank_lowDegSubmodule_le K n D)

/-- A family `F` of subsets of `Fin n` is a **prime-power modular `L`-intersecting family**
modulo `q` if every `A ∈ F` has diagonal residue `(A.card : ZMod q) ∉ L` and every distinct pair
`A ≠ B ∈ F` has off-diagonal intersection residue `((A ∩ B).card : ZMod q) ∈ L`. -/
def IsModLIntersecting {n q : Nat} (L : Finset (ZMod q)) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, (A.card : ZMod q) ∉ L) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ((A ∩ B).card : ZMod q) ∈ L)

/-- **BFKS (`2001`) Prime-Power Modular Set-System Upper Bound via Lucas Polynomials
(`bfks01_primePow_lucas_bound`):**
For every prime `p`, exponent `a ≥ 1`, `q = p ^ a`, and modular `L`-intersecting family `F` on
`Fin n` (including single-residue `|L| = 1` as well as single diagonal residue `|L| = q - 1`),
`F.card ≤ ∑_{j = 0}^{q - 1} C(n, j)`. -/
theorem bfks01_primePow_lucas_bound {p a n : Nat} [Fact p.Prime] (ha : 1 ≤ a)
    (L : Finset (ZMod (p ^ a))) (F : Finset (Finset (Fin n)))
    (hF : IsModLIntersecting L F) :
    F.card ≤ ∑ j ∈ Finset.range (p ^ a), Nat.choose n j := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ a := Nat.pow_pos hp.pos
  let P : F → ZModMLPoly p n :=
    fun A => shiftedLucasPoly p a A.1.card n A.1
  have hdeg : ∀ A : F, (P A).degLe (p ^ a - 1) :=
    fun A => shiftedLucasPoly_degLe p a A.1.card n A.1
  have hli : LinearIndependent (ZMod p) (fun A : F => (P A : MultilinearPoly (ZMod p) n)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc B
    have hev : MultilinearPoly.eval (∑ A : F, c A • (P A : MultilinearPoly (ZMod p) n))
        (MultilinearPoly.boolVecToRing (indicatorVec B.1)) = 0 := by
      rw [hc]
      simp [MultilinearPoly.eval]
    have hlin : MultilinearPoly.eval (∑ A : F, c A • (P A : MultilinearPoly (ZMod p) n))
        (MultilinearPoly.boolVecToRing (indicatorVec B.1)) =
        ∑ A : F, c A * ZModMLPoly.evalBool (P A) (indicatorVec B.1) := by
      dsimp only [MultilinearPoly.eval, ZModMLPoly.evalBool]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum]
    rw [hlin] at hev
    have hsingle : ∑ A : F, c A * ZModMLPoly.evalBool (P A) (indicatorVec B.1) = c B := by
      rw [Finset.sum_eq_single B]
      · dsimp only [P]
        rw [shiftedLucasPoly_eval_indicatorVec ha]
        simp [Finset.inter_self]
      · intro A _ hAB
        dsimp only [P]
        rw [shiftedLucasPoly_eval_indicatorVec ha]
        have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
        have hmemL : ((A.1 ∩ B.1).card : ZMod (p ^ a)) ∈ L := hF.2 A.1 A.2 B.1 B.2 hne
        have hnotL : (A.1.card : ZMod (p ^ a)) ∉ L := hF.1 A.1 A.2
        have hneq : ((A.1 ∩ B.1).card : ZMod (p ^ a)) ≠ (A.1.card : ZMod (p ^ a)) :=
          fun heq => hnotL (heq ▸ hmemL)
        simp [hneq]
      · intro hnot
        exact absurd (Finset.mem_univ B) hnot
    rw [hsingle] at hev
    exact hev
  have hcard := card_le_sum_choose_of_linearIndependent
    (fun A : F => (P A : MultilinearPoly (ZMod p) n)) hdeg hli
  have hqeq : p ^ a - 1 + 1 = p ^ a := by omega
  rw [hqeq, Fintype.card_coe] at hcard
  exact hcard

/-- **Single-Diagonal-Residue Corollary (`bfks01_primePow_single_diag_residue_bound`):**
If every `A ∈ F` satisfies `|A| ≡ r (mod p ^ a)` and every distinct pair `A ≠ B ∈ F` satisfies
`|A ∩ B| ≢ r (mod p ^ a)`, then `F.card ≤ ∑_{j = 0}^{p ^ a - 1} C(n, j)`. -/
theorem bfks01_primePow_single_diag_residue_bound {p a r n : Nat} [Fact p.Prime] (ha : 1 ≤ a)
    (F : Finset (Finset (Fin n)))
    (hdiag : ∀ A ∈ F, (A.card : ZMod (p ^ a)) = (r : ZMod (p ^ a)))
    (hoff : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ((A ∩ B).card : ZMod (p ^ a)) ≠ (r : ZMod (p ^ a))) :
    F.card ≤ ∑ j ∈ Finset.range (p ^ a), Nat.choose n j := by
  classical
  let L : Finset (ZMod (p ^ a)) := Finset.univ.erase (r : ZMod (p ^ a))
  refine bfks01_primePow_lucas_bound ha L F ⟨fun A hA => ?_, fun A hA B hB hne => ?_⟩
  · rw [hdiag A hA]
    exact Finset.notMem_erase _ _
  · exact Finset.mem_erase.mpr ⟨hoff A hA B hB hne, Finset.mem_univ _⟩

/-! ## Section 3: General-`L` Ultrametric `p`-Adic Weight Theorem (`D(q, L) ≤ 2^{|L|} - 1`) -/

/-- Bounded `p`-adic valuation of a natural number `m` up to cap `fuel`: counts how many times `p`
divides `m`, terminating cleanly by structural recursion on `fuel`. -/
def padicValNatAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if p ∣ m then 1 + padicValNatAux p fuel (m / p) else 0

/-- Exact `p`-adic valuation of a nonzero natural number `m` (`0` at `m = 0` or `p ≤ 1`). -/
def padicValNat (p m : Nat) : Nat :=
  if 2 ≤ p ∧ 0 < m then padicValNatAux p m m else 0

/-- Exact `p`-adic valuation of an integer `z` via `z.natAbs`. -/
def padicValInt (p : Nat) (z : Int) : Nat :=
  padicValNat p z.natAbs

private theorem padicValNatAux_spec {p : Nat} (hp : 2 ≤ p) :
    ∀ (fuel m : Nat), 0 < m → m ≤ fuel →
      p ^ padicValNatAux p fuel m ∣ m ∧ ¬ (p ^ (padicValNatAux p fuel m + 1) ∣ m)
  | 0, m, hm, hle => by omega
  | fuel + 1, m, hm, hle => by
      dsimp only [padicValNatAux]
      by_cases hdvd : p ∣ m
      · simp only [hdvd, ↓reduceIte]
        have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
        have hdiv_lt : m / p < m := Nat.div_lt_self hm (by omega)
        have ih := padicValNatAux_spec hp fuel (m / p) hdiv_pos (by omega)
        obtain ⟨k, hk⟩ := hdvd
        have hdiv_eq : m / p = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv_eq] at ih ⊢
        constructor
        · rw [Nat.add_comm, pow_succ', hk]
          exact Nat.mul_dvd_mul_left p ih.1
        · intro hdiv2
          rw [Nat.add_comm 1, Nat.add_assoc, pow_succ', hk] at hdiv2
          exact ih.2 ((mul_dvd_mul_iff_left (by omega : p ≠ 0)).mp hdiv2)
      · simp [hdvd]

/-- Exact divisibility characterization of `padicValNat`: for prime `p` and `m ≠ 0`,
`p ^ padicValNat p m ∣ m` and `¬ (p ^ (padicValNat p m + 1) ∣ m)`. -/
theorem padicValNat_spec {p : Nat} (hp : p.Prime) {m : Nat} (hm : m ≠ 0) :
    p ^ padicValNat p m ∣ m ∧ ¬ (p ^ (padicValNat p m + 1) ∣ m) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hcond : 2 ≤ p ∧ 0 < m := ⟨hp.two_le, hmpos⟩
  dsimp only [padicValNat]
  simp only [hcond, and_self, ↓reduceIte]
  exact padicValNatAux_spec hp.two_le m m hmpos (le_refl m)

/-- For prime `p` and `m ≠ 0`, `p ^ e ∣ m ↔ e ≤ padicValNat p m`. -/
theorem pow_dvd_iff_le_padicValNat {p : Nat} (hp : p.Prime) {m : Nat} (hm : m ≠ 0) (e : Nat) :
    p ^ e ∣ m ↔ e ≤ padicValNat p m := by
  obtain ⟨hdvd, hndvd⟩ := padicValNat_spec hp hm
  constructor
  · intro h
    by_contra hlt
    have hge : padicValNat p m + 1 ≤ e := by omega
    exact hndvd (dvd_trans (Nat.pow_dvd_pow p hge) h)
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow p hle) hdvd

/-- Integer divisibility characterization: for prime `p` and `z ≠ 0`,
`(p : Int) ^ e ∣ z ↔ e ≤ padicValInt p z`. -/
theorem int_pow_dvd_iff_le_padicValInt {p : Nat} (hp : p.Prime) {z : Int} (hz : z ≠ 0) (e : Nat) :
    ((p : Int) ^ e ∣ z) ↔ e ≤ padicValInt p z := by
  have habs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rw [← Int.natCast_pow, Int.natCast_dvd]
  exact pow_dvd_iff_le_padicValNat hp habs e

/-- Exact multiplicativity of `padicValInt` for prime `p` and nonzero integers `x, y`. -/
theorem padicValInt_mul {p : Nat} (hp : p.Prime) {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt p (x * y) = padicValInt p x + padicValInt p y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hle1 : padicValInt p x + padicValInt p y ≤ padicValInt p (x * y) := by
    rw [← int_pow_dvd_iff_le_padicValInt hp hxy, pow_add]
    exact mul_dvd_mul ((int_pow_dvd_iff_le_padicValInt hp hx _).mpr (le_refl _))
      ((int_pow_dvd_iff_le_padicValInt hp hy _).mpr (le_refl _))
  have hle2 : padicValInt p (x * y) ≤ padicValInt p x + padicValInt p y := by
    by_contra hgt
    set vx := padicValInt p x
    set vy := padicValInt p y
    have hdvd : (p : Int) ^ (vx + vy + 1) ∣ x * y :=
      (int_pow_dvd_iff_le_padicValInt hp hxy _).mpr (by omega)
    obtain ⟨ux, hux⟩ := (int_pow_dvd_iff_le_padicValInt hp hx vx).mpr (le_refl _)
    obtain ⟨uy, huy⟩ := (int_pow_dvd_iff_le_padicValInt hp hy vy).mpr (le_refl _)
    have hpx : ¬ ((p : Int) ∣ ux) := by
      intro hpux
      have h1 : (p : Int) ^ (vx + 1) ∣ x := by
        rw [hux, pow_succ]
        exact mul_dvd_mul_left _ hpux
      have := (int_pow_dvd_iff_le_padicValInt hp hx _).mp h1
      omega
    have hpy : ¬ ((p : Int) ∣ uy) := by
      intro hpuy
      have h1 : (p : Int) ^ (vy + 1) ∣ y := by
        rw [huy, pow_succ]
        exact mul_dvd_mul_left _ hpuy
      have := (int_pow_dvd_iff_le_padicValInt hp hy _).mp h1
      omega
    have hrew : x * y = (p : Int) ^ (vx + vy) * (ux * uy) := by
      rw [hux, huy, pow_add]; ring
    rw [hrew, pow_succ] at hdvd
    have hpos : ((p : Int) ^ (vx + vy)) ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hpu : (p : Int) ∣ ux * uy := (mul_dvd_mul_iff_left hpos).mp hdvd
    have hprimeInt : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
    rcases hprimeInt.dvd_or_dvd hpu with h | h
    · exact hpx h
    · exact hpy h
  omega

/-- Exact power law `padicValInt p (x ^ k) = k * padicValInt p x` for prime `p` and `x ≠ 0`. -/
theorem padicValInt_pow {p : Nat} (hp : p.Prime) {x : Int} (hx : x ≠ 0) :
    ∀ k : Nat, padicValInt p (x ^ k) = k * padicValInt p x
  | 0 => by
      simp only [pow_zero, zero_mul]
      have h1 : (1 : Int) ≠ 0 := by decide
      have hndvd : ¬ ((p : Int) ^ 1 ∣ (1 : Int)) := by
        rw [pow_one]
        intro h
        have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
        have := Nat.le_of_dvd (by decide) hnat
        have := hp.two_le
        omega
      by_contra hne
      have hge : 1 ≤ padicValInt p 1 := by omega
      exact hndvd ((int_pow_dvd_iff_le_padicValInt hp h1 1).mpr hge)
  | k + 1 => by
      rw [pow_succ, padicValInt_mul hp (pow_ne_zero k hx) hx, padicValInt_pow hp hx k]
      ring

/-- Ultrametric inequality for `padicValInt`: if `z = x + y ≠ 0`, `x ≠ 0`, `y ≠ 0`, then
`min (padicValInt p x) (padicValInt p y) ≤ padicValInt p (x + y)`. -/
theorem min_le_padicValInt_add {p : Nat} (hp : p.Prime) {x y : Int}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (padicValInt p x) (padicValInt p y) ≤ padicValInt p (x + y) := by
  rw [← int_pow_dvd_iff_le_padicValInt hp hxy]
  exact dvd_add
    ((int_pow_dvd_iff_le_padicValInt hp hx _).mpr (min_le_left _ _))
    ((int_pow_dvd_iff_le_padicValInt hp hy _).mpr (min_le_right _ _))

/-- If `x` and `y` have distinct residues modulo `p ^ a`, then `padicValInt p (x - y) < a`. -/
theorem padicValInt_sub_lt_of_zmod_ne {p a : Nat} (hp : p.Prime) {x y : Nat}
    (hne : (x : ZMod (p ^ a)) ≠ (y : ZMod (p ^ a))) :
    padicValInt p ((x : Int) - (y : Int)) < a := by
  have hsub_ne : (x : Int) - (y : Int) ≠ 0 := fun h => hne (by
    have : x = y := by omega
    subst this; rfl)
  by_contra hge
  have ha : a ≤ padicValInt p ((x : Int) - (y : Int)) := by omega
  have hdvd : (p : Int) ^ a ∣ (x : Int) - (y : Int) :=
    (int_pow_dvd_iff_le_padicValInt hp hsub_ne a).mpr ha
  rw [← Int.natCast_pow] at hdvd
  have hcast : ((((x : Int) - (y : Int)) : Int) : ZMod (p ^ a)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : Int) - (y : Int)) (p ^ a)).mpr hdvd
  push_cast at hcast
  exact hne (sub_eq_zero.mp hcast)

/-- If `x` and `y` have the same residue modulo `p ^ a`, then `(p : Int) ^ a ∣ (x : Int) - (y : Int)`. -/
theorem int_pow_dvd_sub_of_zmod_eq {p a : Nat} {x y : Nat}
    (heq : (x : ZMod (p ^ a)) = (y : ZMod (p ^ a))) :
    (p : Int) ^ a ∣ (x : Int) - (y : Int) := by
  rw [← Int.natCast_pow]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp ?_
  push_cast
  exact sub_eq_zero.mpr heq

/-- Integer multilinear polynomial `∑_{u ∈ A} x_u - c` of degree at most `1`. -/
def linearInterSubPoly {n : Nat} (A : Finset (Fin n)) (c : Int) : MultilinearPoly Int n :=
  MultilinearPoly.sub
    (MultilinearPoly.sumFin A fun u => MultilinearPoly.var u)
    (MultilinearPoly.const c)

/-- `linearInterSubPoly A c` has multilinear degree at most `1`. -/
theorem linearInterSubPoly_degLe {n : Nat} (A : Finset (Fin n)) (c : Int) :
    (linearInterSubPoly A c).degLe 1 := by
  dsimp only [linearInterSubPoly]
  have h1 : (MultilinearPoly.sumFin A fun u => MultilinearPoly.var (R := Int) u).degLe 1 :=
    MultilinearPoly.degLe_sumFin A _ fun u _ => MultilinearPoly.degLe_var u
  have h2 : (MultilinearPoly.const (n := n) c).degLe 1 :=
    MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const c) (Nat.zero_le 1)
  simpa using MultilinearPoly.degLe_sub h1 h2

/-- Evaluating `linearInterSubPoly A c` at `indicatorVec B` equals `((A ∩ B).card : Int) - c`. -/
theorem linearInterSubPoly_eval_indicatorVec {n : Nat} (A B : Finset (Fin n)) (c : Int) :
    MultilinearPoly.eval (linearInterSubPoly A c)
      (MultilinearPoly.boolVecToRing (indicatorVec B)) = ((A ∩ B).card : Int) - c := by
  dsimp only [linearInterSubPoly]
  rw [MultilinearPoly.eval_sub, MultilinearPoly.eval_sumFin, MultilinearPoly.eval_const]
  congr 1
  have hterm : ∀ u ∈ A,
      MultilinearPoly.eval (MultilinearPoly.var (R := Int) u)
        (MultilinearPoly.boolVecToRing (indicatorVec B)) =
      if u ∈ B then (1 : Int) else 0 := by
    intro u _
    rw [MultilinearPoly.eval_var]
    dsimp only [MultilinearPoly.boolVecToRing, indicatorVec, MultilinearPoly.boolToRing]
    by_cases hu : u ∈ B <;> simp [hu]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Integer multilinear polynomial built from a weighted list of residues `(l_i, m_i)`:
`∏_i (∑_{u ∈ A} x_u - l_i) ^ m_i`, multilinearized on `{0, 1}^n` via `pow01` and `prod01List`. -/
def weightedInterPoly {n : Nat} (A : Finset (Fin n)) (terms : List (Nat × Nat)) :
    MultilinearPoly Int n :=
  MultilinearPoly.prod01List
    (terms.map fun tm => MultilinearPoly.pow01 (linearInterSubPoly A (tm.1 : Int)) tm.2)

/-- `weightedInterPoly A terms` has degree at most `(terms.map Prod.snd).sum`. -/
theorem weightedInterPoly_degLe {n : Nat} (A : Finset (Fin n)) :
    ∀ terms : List (Nat × Nat), (weightedInterPoly A terms).degLe (terms.map Prod.snd).sum
  | [] => by simpa [weightedInterPoly, MultilinearPoly.prod01List] using
      MultilinearPoly.degLe_const (n := n) (1 : Int)
  | (l, m) :: rest => by
      dsimp only [weightedInterPoly]
      rw [List.map_cons, MultilinearPoly.prod01List, List.map_cons, List.sum_cons]
      have h1 : (MultilinearPoly.pow01 (linearInterSubPoly A (l : Int)) m).degLe m := by
        simpa using MultilinearPoly.degLe_pow01 (linearInterSubPoly_degLe A (l : Int)) m
      exact MultilinearPoly.degLe_mul01 h1 (weightedInterPoly_degLe A rest)

/-- Evaluating `weightedInterPoly A terms` at `indicatorVec B` equals
`∏_{(l, m) ∈ terms} (((A ∩ B).card : Int) - l) ^ m`. -/
theorem weightedInterPoly_eval_indicatorVec {n : Nat} (A B : Finset (Fin n))
    (terms : List (Nat × Nat)) :
    MultilinearPoly.eval (weightedInterPoly A terms)
      (MultilinearPoly.boolVecToRing (indicatorVec B)) =
    (terms.map fun tm => (((A ∩ B).card : Int) - (tm.1 : Int)) ^ tm.2).prod := by
  dsimp only [weightedInterPoly]
  rw [MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent _), List.map_map]
  congr 1
  refine List.map_congr_left fun tm _ => ?_
  dsimp only [Function.comp_apply]
  rw [MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent _),
    linearInterSubPoly_eval_indicatorVec]

/-- Insertion sort on `List Nat` by an integer key `key : Nat → Nat` (ascending order). -/
def sortByKey (key : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortByKey key xs)
where
  insertSorted (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertSorted x ys

private theorem mem_insertSorted {key : Nat → Nat} (x a : Nat) :
    ∀ ys : List Nat, a ∈ sortByKey.insertSorted key x ys ↔ a = x ∨ a ∈ ys
  | [] => by simp [sortByKey.insertSorted]
  | y :: ys => by
      dsimp only [sortByKey.insertSorted]
      split_ifs
      · simp
      · simp [mem_insertSorted x a ys]; tauto

private theorem mem_sortByKey {key : Nat → Nat} (a : Nat) :
    ∀ xs : List Nat, a ∈ sortByKey key xs ↔ a ∈ xs
  | [] => by simp [sortByKey]
  | x :: xs => by
      dsimp only [sortByKey]
      rw [mem_insertSorted, mem_sortByKey a xs, List.mem_cons]

private theorem length_insertSorted {key : Nat → Nat} (x : Nat) :
    ∀ ys : List Nat, (sortByKey.insertSorted key x ys).length = ys.length + 1
  | [] => rfl
  | y :: ys => by
      dsimp only [sortByKey.insertSorted]
      split_ifs
      · rfl
      · simp [length_insertSorted x ys]

private theorem length_sortByKey {key : Nat → Nat} :
    ∀ xs : List Nat, (sortByKey key xs).length = xs.length
  | [] => rfl
  | x :: xs => by
      dsimp only [sortByKey]
      rw [length_insertSorted, length_sortByKey xs, List.length_cons]

private theorem pairwise_insertSorted {key : Nat → Nat} (x : Nat) :
    ∀ ys : List Nat, ys.Pairwise (fun u v => key u ≤ key v) →
      (sortByKey.insertSorted key x ys).Pairwise (fun u v => key u ≤ key v)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
      dsimp only [sortByKey.insertSorted]
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp h).1 z hmem)
      · obtain ⟨hy_all, hys⟩ := List.pairwise_cons.mp h
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_insertSorted x ys hys⟩
        rcases (mem_insertSorted x z ys).mp hz with rfl | hmem
        · omega
        · exact hy_all z hmem

private theorem pairwise_sortByKey (key : Nat → Nat) :
    ∀ xs : List Nat, (sortByKey key xs).Pairwise (fun u v => key u ≤ key v)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertSorted x _ (pairwise_sortByKey key xs)

/-- Assign decreasing power-of-two multiplicities `[2^{s - 1}, 2^{s - 2}, ..., 1]` to a list of
residues of length `s`, so the sum of multiplicities equals `2 ^ s - 1`. -/
def assignPow2Weights : List Nat → List (Nat × Nat)
  | [] => []
  | l :: rest => (l, 2 ^ rest.length) :: assignPow2Weights rest

/-- Sum of multiplicities assigned by `assignPow2Weights` equals `2 ^ ls.length - 1`. -/
theorem assignPow2Weights_sum :
    ∀ ls : List Nat, ((assignPow2Weights ls).map Prod.snd).sum = 2 ^ ls.length - 1
  | [] => by simp [assignPow2Weights]
  | l :: rest => by
      rw [assignPow2Weights, List.map_cons, List.sum_cons, assignPow2Weights_sum rest,
        List.length_cons, pow_succ]
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      omega

private theorem pow_dvd_prod_of_sum_le {p : Nat} :
    ∀ (xs : List Int) (es : List Nat) (hlen : xs.length = es.length),
      (∀ (i : Nat) (hi : i < xs.length), (p : Int) ^ (es[i]'(by omega)) ∣ xs[i]'hi) →
      (p : Int) ^ es.sum ∣ xs.prod
  | [], [], _, _ => by simp
  | x :: xs, e :: es, hlen, hall => by
      rw [List.sum_cons, List.prod_cons, pow_add]
      refine mul_dvd_mul (hall 0 (Nat.zero_lt_succ _)) ?_
      exact pow_dvd_prod_of_sum_le xs es (by simpa using hlen)
        (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))

private theorem mem_fst_of_mem_assignPow2Weights :
    ∀ (ls : List Nat) (tm : Nat × Nat), tm ∈ assignPow2Weights ls → tm.1 ∈ ls
  | [], _, h => by simp [assignPow2Weights] at h
  | _ :: rs, tm, h => by
      simp only [assignPow2Weights, List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_fst_of_mem_assignPow2Weights rs tm h')

/-- Core ultrametric valuation gap lemma for `assignPow2Weights`:
given a prime `p`, exponent `a ≥ 1`, diagonal size `k`, and a list `ls` of residues sorted by
ascending `d(l) = v_p(k - l) < a`, if `b ≡ l₀ (mod p ^ a)` for some `l₀ ∈ ls`, then
`p ^ (E + 1)` divides `∏_{(l, m) ∈ assignPow2Weights ls} (b - l) ^ m`, where
`E = ∑_{(l, m)} m * v_p(k - l)` is the exact `p`-adic valuation at `b = k`. -/
theorem bfks_ultrametric_gap {p a : Nat} (hp : p.Prime) (k b : Nat) :
    ∀ (ls : List Nat),
      ls.Pairwise (fun (u v : Nat) =>
        padicValInt p ((k : Int) - Int.ofNat u) ≤ padicValInt p ((k : Int) - Int.ofNat v)) →
      (∀ l ∈ ls, (k : ZMod (p ^ a)) ≠ (l : ZMod (p ^ a))) →
      (∃ l₀ ∈ ls, (b : ZMod (p ^ a)) = (l₀ : ZMod (p ^ a))) →
      (p : Int) ^ ((((assignPow2Weights ls).map fun tm =>
        tm.2 * padicValInt p ((k : Int) - (tm.1 : Int))).sum) + 1) ∣
      ((assignPow2Weights ls).map fun tm => ((b : Int) - (tm.1 : Int)) ^ tm.2).prod
  | [], _, _, ⟨_, hmem, _⟩ => absurd hmem (List.not_mem_nil)
  | l :: rest, hpw, hne, ⟨l₀, hl₀, hb⟩ => by
      obtain ⟨hl_le_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hne_l : (k : ZMod (p ^ a)) ≠ (l : ZMod (p ^ a)) := hne l List.mem_cons_self
      have hne_rest : ∀ u ∈ rest, (k : ZMod (p ^ a)) ≠ (u : ZMod (p ^ a)) :=
        fun u hu => hne u (List.mem_cons_of_mem l hu)
      have hdl_lt : padicValInt p ((k : Int) - (l : Int)) < a :=
        padicValInt_sub_lt_of_zmod_ne hp hne_l
      rcases List.mem_cons.mp hl₀ with hl₀_eq | hl₀_rest
      · -- Case 1: `b ≡ l (mod p^a)`, so the head factor gains `2^rest.length * (a - d(l))`,
        -- which strictly exceeds the worst-case loss `∑_{u ∈ rest} m_u * (d(u) - d(l))`.
        rw [hl₀_eq] at hb
        set d₀ := padicValInt p ((k : Int) - (l : Int)) with hd₀_def
        have hhead_dvd : (p : Int) ^ (2 ^ rest.length * a) ∣
            ((b : Int) - (l : Int)) ^ (2 ^ rest.length) := by
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd (int_pow_dvd_sub_of_zmod_eq hb) _
        have htail_each : ∀ tm ∈ assignPow2Weights rest,
            (p : Int) ^ (tm.2 * d₀) ∣ ((b : Int) - (tm.1 : Int)) ^ tm.2 := by
          intro tm htm
          have hu_mem : tm.1 ∈ rest := mem_fst_of_mem_assignPow2Weights rest tm htm
          have hd_le : d₀ ≤ padicValInt p ((k : Int) - (tm.1 : Int)) := hl_le_rest tm.1 hu_mem
          have hsub_ne : (k : Int) - (tm.1 : Int) ≠ 0 := fun h =>
            hne_rest tm.1 hu_mem (by rw [show k = tm.1 by omega])
          have hkl_ne : (k : Int) - (l : Int) ≠ 0 := fun h =>
            hne_l (by rw [show k = l by omega])
          have h1 : (p : Int) ^ d₀ ∣ (b : Int) - (l : Int) :=
            dvd_trans (pow_dvd_pow (p : Int) (le_of_lt hdl_lt)) (int_pow_dvd_sub_of_zmod_eq hb)
          have h2 : (p : Int) ^ d₀ ∣ (k : Int) - (l : Int) :=
            (int_pow_dvd_iff_le_padicValInt hp hkl_ne d₀).mpr (le_refl d₀)
          have h3 : (p : Int) ^ d₀ ∣ (k : Int) - (tm.1 : Int) :=
            (int_pow_dvd_iff_le_padicValInt hp hsub_ne d₀).mpr hd_le
          have hbu : (p : Int) ^ d₀ ∣ (b : Int) - (tm.1 : Int) := by
            have hdecomp : (b : Int) - (tm.1 : Int) =
                ((b : Int) - (l : Int)) - ((k : Int) - (l : Int)) + ((k : Int) - (tm.1 : Int)) := by
              ring
            rw [hdecomp]
            exact dvd_add (dvd_sub h1 h2) h3
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd hbu tm.2
        have htail_dvd :
            (p : Int) ^ ((assignPow2Weights rest).map fun tm => tm.2 * d₀).sum ∣
            ((assignPow2Weights rest).map fun tm => ((b : Int) - (tm.1 : Int)) ^ tm.2).prod := by
          let ws := assignPow2Weights rest
          refine pow_dvd_prod_of_sum_le _ _ (by simp) fun i hi => ?_
          have hi' : i < ws.length := by simpa [ws] using hi
          simpa [ws, List.getElem_map] using htail_each (ws[i]'hi') (List.getElem_mem hi')
        have htotal_dvd :
            (p : Int) ^ (2 ^ rest.length * a +
              ((assignPow2Weights rest).map fun tm => tm.2 * d₀).sum) ∣
            ((assignPow2Weights (l :: rest)).map fun tm => ((b : Int) - (tm.1 : Int)) ^ tm.2).prod := by
          rw [assignPow2Weights, List.map_cons, List.prod_cons, pow_add]
          exact mul_dvd_mul hhead_dvd htail_dvd
        -- Compare exponents:
        -- `2^rest.length * d₀ + ∑_{rest} m_u * d(u) + 1 ≤ 2^rest.length * a + ∑_{rest} m_u * d₀`
        -- since every `d(u) ≤ a - 1`, so
        -- `∑_{rest} m_u * (d(u) - d₀) ≤ (2^rest.length - 1) * (a - 1 - d₀) < 2^rest.length * (a - d₀)`.
        have hsum_ub :
            ((assignPow2Weights rest).map fun tm =>
              tm.2 * padicValInt p ((k : Int) - (tm.1 : Int))).sum ≤
            ((assignPow2Weights rest).map fun tm => tm.2 * (a - 1)).sum := by
          have hmem_rest : ∀ tm ∈ assignPow2Weights rest, tm.1 ∈ rest :=
            mem_fst_of_mem_assignPow2Weights rest
          have hle_list : ∀ ts : List (Nat × Nat),
              (∀ tm ∈ ts, padicValInt p ((k : Int) - (tm.1 : Int)) ≤ a - 1) →
              (ts.map fun tm => tm.2 * padicValInt p ((k : Int) - (tm.1 : Int))).sum ≤
              (ts.map fun tm => tm.2 * (a - 1)).sum := by
            intro ts
            induction ts with
            | nil => intro _; simp
            | cons tm tss iht =>
                intro h
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add
                  (Nat.mul_le_mul_left tm.2 (h tm List.mem_cons_self))
                  (iht fun u hu => h u (List.mem_cons_of_mem _ hu))
          refine hle_list _ fun tm htm => ?_
          have hlt := padicValInt_sub_lt_of_zmod_ne hp (hne_rest tm.1 (hmem_rest tm htm))
          omega
        have hsum_const : ∀ (ts : List (Nat × Nat)) (c : Nat),
            (ts.map fun tm => tm.2 * c).sum = (ts.map Prod.snd).sum * c := by
          intro ts c
          induction ts with
          | nil => simp
          | cons tm tss iht =>
              simp only [List.map_cons, List.sum_cons, iht]
              ring
        have hexp_le :
            (((assignPow2Weights (l :: rest)).map fun tm =>
              tm.2 * padicValInt p ((k : Int) - (tm.1 : Int))).sum) + 1 ≤
            2 ^ rest.length * a +
              ((assignPow2Weights rest).map fun tm => tm.2 * d₀).sum := by
          rw [assignPow2Weights, List.map_cons, List.sum_cons]
          have h1 := hsum_const (assignPow2Weights rest) (a - 1)
          have h2 := hsum_const (assignPow2Weights rest) d₀
          rw [assignPow2Weights_sum rest] at h1 h2
          rw [h2]
          rw [h1] at hsum_ub
          have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
          have hmul_sub : (2 ^ rest.length - 1) * (a - 1) + 2 ^ rest.length * d₀ + 1 ≤
              2 ^ rest.length * a + (2 ^ rest.length - 1) * d₀ := by
            set W := 2 ^ rest.length
            have hW : 1 ≤ W := hpos
            have hda : d₀ + 1 ≤ a := hdl_lt
            have h1' : (W - 1) * (a - 1) + (a - 1) = W * (a - 1) := by
              rw [Nat.sub_mul, Nat.one_mul]
              have : a - 1 ≤ W * (a - 1) := Nat.le_mul_of_pos_left _ hW
              omega
            have h2' : (W - 1) * d₀ + d₀ = W * d₀ := by
              rw [Nat.sub_mul, Nat.one_mul]
              have : d₀ ≤ W * d₀ := Nat.le_mul_of_pos_left _ hW
              omega
            have h3' : W * (a - 1) + W = W * a := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              have : W ≤ W * a := Nat.le_mul_of_pos_right W (by omega)
              omega
            nlinarith
          dsimp only [d₀] at hmul_sub ⊢
          omega
        exact dvd_trans (pow_dvd_pow (p : Int) hexp_le) htotal_dvd
      · -- Case 2: `b ≡ l₀ (mod p^a)` for some `l₀ ∈ rest`.
        -- Here `d(l) ≤ d(l₀)`, so `v_p(b - l) ≥ d(l)` (zero loss at the head!) and the tail
        -- gains at least `1` by the induction hypothesis on `rest`.
        have ih := bfks_ultrametric_gap hp k b rest hpw_rest hne_rest ⟨l₀, hl₀_rest, hb⟩
        set d₀ := padicValInt p ((k : Int) - (l : Int)) with hd₀_def
        have hd_le : d₀ ≤ padicValInt p ((k : Int) - (l₀ : Int)) := hl_le_rest l₀ hl₀_rest
        have hkl_ne : (k : Int) - (l : Int) ≠ 0 := fun h =>
          hne_l (by rw [show k = l by omega])
        have hkl0_ne : (k : Int) - (l₀ : Int) ≠ 0 := fun h =>
          hne_rest l₀ hl₀_rest (by rw [show k = l₀ by omega])
        have h1 : (p : Int) ^ d₀ ∣ (b : Int) - (l₀ : Int) :=
          dvd_trans (pow_dvd_pow (p : Int) (le_of_lt hdl_lt)) (int_pow_dvd_sub_of_zmod_eq hb)
        have h2 : (p : Int) ^ d₀ ∣ (k : Int) - (l₀ : Int) :=
          (int_pow_dvd_iff_le_padicValInt hp hkl0_ne d₀).mpr hd_le
        have h3 : (p : Int) ^ d₀ ∣ (k : Int) - (l : Int) :=
          (int_pow_dvd_iff_le_padicValInt hp hkl_ne d₀).mpr (le_refl d₀)
        have hbl : (p : Int) ^ d₀ ∣ (b : Int) - (l : Int) := by
          have hdecomp : (b : Int) - (l : Int) =
              ((b : Int) - (l₀ : Int)) - ((k : Int) - (l₀ : Int)) + ((k : Int) - (l : Int)) := by
            ring
          rw [hdecomp]
          exact dvd_add (dvd_sub h1 h2) h3
        have hhead : (p : Int) ^ (2 ^ rest.length * d₀) ∣
            ((b : Int) - (l : Int)) ^ (2 ^ rest.length) := by
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd hbl _
        rw [assignPow2Weights, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
          Nat.add_assoc, pow_add]
        exact mul_dvd_mul hhead ih

/-- Exact diagonal `p`-adic valuation of `weightedInterPoly A (assignPow2Weights ls)` evaluated at
`indicatorVec A` (where `A ∩ A = A`). -/
theorem bfks_diagonal_valuation {p a : Nat} (hp : p.Prime) (k : Nat) :
    ∀ (ls : List Nat),
      (∀ l ∈ ls, (k : ZMod (p ^ a)) ≠ (l : ZMod (p ^ a))) →
      ((assignPow2Weights ls).map fun tm => ((k : Int) - (tm.1 : Int)) ^ tm.2).prod ≠ 0 ∧
      padicValInt p
        (((assignPow2Weights ls).map fun tm => ((k : Int) - (tm.1 : Int)) ^ tm.2).prod) =
      ((assignPow2Weights ls).map fun tm =>
        tm.2 * padicValInt p ((k : Int) - (tm.1 : Int))).sum
  | [], _ => by
      simp only [assignPow2Weights, List.map_nil, List.prod_nil, List.sum_nil]
      refine ⟨by decide, ?_⟩
      have h1 : (1 : Int) ≠ 0 := by decide
      by_contra hne
      have hge : 1 ≤ padicValInt p 1 := by omega
      have hdvd := (int_pow_dvd_iff_le_padicValInt hp h1 1).mpr hge
      rw [pow_one] at hdvd
      have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      have := Nat.le_of_dvd (by decide) hnat
      have := hp.two_le
      omega
  | l :: rest, hne => by
      have hne_l : (k : ZMod (p ^ a)) ≠ (l : ZMod (p ^ a)) := hne l List.mem_cons_self
      have hkl_ne : (k : Int) - (l : Int) ≠ 0 := fun h =>
        hne_l (by rw [show k = l by omega])
      have hhead_ne : ((k : Int) - (l : Int)) ^ (2 ^ rest.length) ≠ 0 := pow_ne_zero _ hkl_ne
      obtain ⟨hrest_ne, hrest_val⟩ :=
        bfks_diagonal_valuation hp k rest (fun u hu => hne u (List.mem_cons_of_mem _ hu))
      rw [assignPow2Weights, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      refine ⟨mul_ne_zero hhead_ne hrest_ne, ?_⟩
      rw [padicValInt_mul hp hhead_ne hrest_ne, padicValInt_pow hp hkl_ne, hrest_val]

/-- Integer polynomial linear independence via strict `p`-adic diagonal dominance:
if `P : ι → MultilinearPoly Int n` evaluates on `x : ι → Fin n → Bool` so that for every `i`,
`P i` at `x i` is nonzero of `p`-adic valuation `E i`, and for every `j ≠ i`,
`(p : Int) ^ (E i + 1) ∣ eval (P i) (x j)`, then the rational lifts of `P i` are linearly
independent over `ℚ`. -/
theorem linearIndependent_rat_of_padic_diag_dom {p n : Nat} (hp : p.Prime)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → MultilinearPoly Int n) (x : ι → Fin n → Bool) (E : ι → Nat)
    (hdiag_ne : ∀ i, MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i)) ≠ 0)
    (hdiag_val : ∀ i, padicValInt p
      (MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i))) = E i)
    (hoff : ∀ i j, i ≠ j →
      (p : Int) ^ (E i + 1) ∣ MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x j))) :
    LinearIndependent ℚ (fun i => MultilinearPoly.mapRingHom (Int.castRingHom ℚ) (P i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnotzero
  have hex : ∃ i : ι, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnotzero hall
  -- Clear denominators to obtain integer coefficients `z : ι → Int` not all zero.
  let D : Nat := ∏ i : ι, (c i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  let z : ι → Int := fun i => (c i).num * ((D / (c i).den : Nat) : Int)
  have hz_cast : ∀ i : ι, (z i : ℚ) = (D : ℚ) * c i := by
    intro i
    set q := c i
    have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.pos)
    have hD_eq : ((D / q.den : Nat) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hnum : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := (div_mul_cancel₀ _ hden_ne).symm
        _ = q * (q.den : ℚ) := by rw [hnd]
    calc (z i : ℚ)
        = (q.num : ℚ) * ((D / q.den : Nat) : ℚ) := by
          dsimp only [z, q]; push_cast; rfl
      _ = (q * (q.den : ℚ)) * ((D / q.den : Nat) : ℚ) := by rw [hnum]
      _ = q * (((D / q.den : Nat) : ℚ) * (q.den : ℚ)) := by ring
      _ = q * (D : ℚ) := by rw [hD_eq]
      _ = (D : ℚ) * q := by ring
  have hz_sum_zero : ∀ j : ι,
      ∑ i : ι, z i * MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x j)) = 0 := by
    intro j
    have hev0 : MultilinearPoly.eval
        (∑ i : ι, c i • MultilinearPoly.mapRingHom (Int.castRingHom ℚ) (P i))
        (MultilinearPoly.boolVecToRing (R := ℚ) (x j)) = 0 := by
      rw [hc]; simp [MultilinearPoly.eval]
    have hlin : MultilinearPoly.eval
        (∑ i : ι, c i • MultilinearPoly.mapRingHom (Int.castRingHom ℚ) (P i))
        (MultilinearPoly.boolVecToRing (R := ℚ) (x j)) =
        ∑ i : ι, c i * ((MultilinearPoly.eval (P i)
          (MultilinearPoly.boolVecToRing (R := Int) (x j)) : Int) : ℚ) := by
      have hvec : (fun u => (Int.castRingHom ℚ)
          (MultilinearPoly.boolVecToRing (R := Int) (x j) u)) =
          MultilinearPoly.boolVecToRing (R := ℚ) (x j) := by
        funext u
        dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
        cases x j u <;> simp
      dsimp only [MultilinearPoly.eval]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hm := MultilinearPoly.eval_mapRingHom (Int.castRingHom ℚ) (P i)
        (MultilinearPoly.boolVecToRing (R := Int) (x j))
      rw [hvec] at hm
      simpa [MultilinearPoly.eval] using hm
    rw [hlin] at hev0
    have hq0 : ((∑ i : ι, z i * MultilinearPoly.eval (P i)
        (MultilinearPoly.boolVecToRing (x j)) : Int) : ℚ) = 0 := by
      push_cast
      have hrew : ∑ i : ι, (z i : ℚ) * ((MultilinearPoly.eval (P i)
          (MultilinearPoly.boolVecToRing (x j)) : Int) : ℚ) =
          (D : ℚ) * ∑ i : ι, c i * ((MultilinearPoly.eval (P i)
            (MultilinearPoly.boolVecToRing (x j)) : Int) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz_cast i, mul_assoc]
      rw [hrew, hev0, mul_zero]
    exact Int.cast_eq_zero.mp hq0
  -- Choose `i₀` with `z i₀ ≠ 0` minimizing `padicValInt p (z i) + E i`.
  let S : Finset ι := Finset.univ.filter fun i => z i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hz0 => ?_⟩⟩
    have h1 := hz_cast i
    rw [hz0, Int.cast_zero] at h1
    exact hi ((mul_eq_zero.mp h1.symm).resolve_left hDne)
  obtain ⟨i₀, hi₀S, hmin⟩ := S.exists_min_image (fun i => padicValInt p (z i) + E i) hSne
  have hzi₀ : z i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  set M := padicValInt p (z i₀) + E i₀ with hM_def
  -- Every term `i ≠ i₀` in `∑ i, z i * eval (P i) (x i₀) = 0` is divisible by `p ^ (M + 1)`.
  have hother_dvd : ∀ i ∈ Finset.univ.erase i₀,
      (p : Int) ^ (M + 1) ∣
        z i * MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i₀)) := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    by_cases hzi : z i = 0
    · rw [hzi, zero_mul]; exact dvd_zero _
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
      have hMle : M ≤ padicValInt p (z i) + E i := hmin i hiS
      have hdz : (p : Int) ^ padicValInt p (z i) ∣ z i :=
        (int_pow_dvd_iff_le_padicValInt hp hzi _).mpr (le_refl _)
      have hdp : (p : Int) ^ (E i + 1) ∣
          MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i₀)) := hoff i i₀ hne
      have hprod := mul_dvd_mul hdz hdp
      rw [← pow_add] at hprod
      exact dvd_trans (pow_dvd_pow (p : Int) (by omega)) hprod
  have hsum_other : (p : Int) ^ (M + 1) ∣
      ∑ i ∈ Finset.univ.erase i₀,
        z i * MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i₀)) :=
    Finset.dvd_sum hother_dvd
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i => z i * MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i₀)))
    (Finset.mem_univ i₀)
  rw [hz_sum_zero i₀] at hsplit
  have hdiag_dvd : (p : Int) ^ (M + 1) ∣
      z i₀ * MultilinearPoly.eval (P i₀) (MultilinearPoly.boolVecToRing (x i₀)) := by
    have heq : z i₀ * MultilinearPoly.eval (P i₀) (MultilinearPoly.boolVecToRing (x i₀)) =
        -(∑ i ∈ Finset.univ.erase i₀,
          z i * MultilinearPoly.eval (P i) (MultilinearPoly.boolVecToRing (x i₀))) := by
      linarith
    rw [heq]
    exact dvd_neg.mpr hsum_other
  have hterm_ne : z i₀ * MultilinearPoly.eval (P i₀) (MultilinearPoly.boolVecToRing (x i₀)) ≠ 0 :=
    mul_ne_zero hzi₀ (hdiag_ne i₀)
  have hval_le := (int_pow_dvd_iff_le_padicValInt hp hterm_ne (M + 1)).mp hdiag_dvd
  rw [padicValInt_mul hp hzi₀ (hdiag_ne i₀), hdiag_val i₀] at hval_le
  omega

/-- General-`L` BFKS (`2001`) degree exponent `D(q, L) := min (q - 1) (2 ^ |L| - 1)`. -/
def bfksGeneralDeg (q : Nat) (L : Finset (ZMod q)) : Nat :=
  min (q - 1) (2 ^ L.card - 1)

/-- Elementary upper bound `bfksGeneralDeg q L ≤ 2 ^ L.card - 1`. -/
theorem bfksGeneralDeg_le_two_pow_sub_one (q : Nat) (L : Finset (ZMod q)) :
    bfksGeneralDeg q L ≤ 2 ^ L.card - 1 :=
  min_le_right _ _

/-- Elementary upper bound `bfksGeneralDeg q L ≤ q - 1`. -/
theorem bfksGeneralDeg_le_pred (q : Nat) (L : Finset (ZMod q)) :
    bfksGeneralDeg q L ≤ q - 1 :=
  min_le_left _ _

/-- **BFKS (`2001`) General-`L` Ultrametric Polynomial Bound (`bfks01_primePow_general_L_pow2_bound`):**
For every prime `p`, exponent `a ≥ 1`, `q = p ^ a`, and modular `L`-intersecting family `F` on
`Fin n`, the `p`-adic weighted multilinear polynomials have degree at most `2 ^ L.card - 1`,
yielding `F.card ≤ ∑_{j = 0}^{2 ^ |L| - 1} C(n, j)` (independent of `q`!). -/
theorem bfks01_primePow_general_L_pow2_bound {p a n : Nat} [Fact p.Prime] (_ha : 1 ≤ a)
    (L : Finset (ZMod (p ^ a))) (F : Finset (Finset (Fin n)))
    (hF : IsModLIntersecting L F) :
    F.card ≤ ∑ j ∈ Finset.range (2 ^ L.card), Nat.choose n j := by
  classical
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < p ^ a := Nat.pow_pos hp.pos
  have : NeZero (p ^ a) := ⟨Nat.ne_of_gt hq_pos⟩
  let Lnat : List Nat := (L.toList).map ZMod.val
  have hLnat_len : Lnat.length = L.card := by
    simp [Lnat, Finset.length_toList]
  have hLnat_mem : ∀ l ∈ Lnat, (l : ZMod (p ^ a)) ∈ L := by
    intro l hl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
    simpa [ZMod.natCast_zmod_val] using Finset.mem_toList.mp hz
  have hmem_Lnat : ∀ z ∈ L, z.val ∈ Lnat := fun z hz =>
    List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
  let sortedFor (A : F) : List Nat :=
    sortByKey (fun l : Nat => padicValInt p ((A.1.card : Int) - Int.ofNat l)) Lnat
  let P : F → MultilinearPoly Int n :=
    fun A => weightedInterPoly A.1 (assignPow2Weights (sortedFor A))
  let E : F → Nat :=
    fun A => ((assignPow2Weights (sortedFor A)).map fun tm =>
      tm.2 * padicValInt p ((A.1.card : Int) - (tm.1 : Int))).sum
  have hdeg : ∀ A : F,
      (MultilinearPoly.mapRingHom (Int.castRingHom ℚ) (P A)).degLe (2 ^ L.card - 1) := by
    intro A
    have hlen : (sortedFor A).length = L.card := by
      rw [length_sortByKey, hLnat_len]
    have h1 : (P A).degLe (2 ^ L.card - 1) := by
      have hd := weightedInterPoly_degLe A.1 (assignPow2Weights (sortedFor A))
      rwa [assignPow2Weights_sum, hlen] at hd
    intro S hS
    change (Int.castRingHom ℚ) (P A S) = 0
    rw [h1 S hS, map_zero]
  have hne_list : ∀ A : F, ∀ l ∈ sortedFor A,
      (A.1.card : ZMod (p ^ a)) ≠ (l : ZMod (p ^ a)) := by
    intro A l hl heq
    have hlL : (l : ZMod (p ^ a)) ∈ L := hLnat_mem l ((mem_sortByKey l Lnat).mp hl)
    exact hF.1 A.1 A.2 (heq ▸ hlL)
  have hdiag_ne : ∀ A : F,
      MultilinearPoly.eval (P A) (MultilinearPoly.boolVecToRing (indicatorVec A.1)) ≠ 0 := by
    intro A
    dsimp only [P]
    rw [weightedInterPoly_eval_indicatorVec, Finset.inter_self]
    exact (bfks_diagonal_valuation hp A.1.card (sortedFor A) (hne_list A)).1
  have hdiag_val : ∀ A : F, padicValInt p
      (MultilinearPoly.eval (P A) (MultilinearPoly.boolVecToRing (indicatorVec A.1))) = E A := by
    intro A
    dsimp only [P, E]
    rw [weightedInterPoly_eval_indicatorVec, Finset.inter_self]
    exact (bfks_diagonal_valuation hp A.1.card (sortedFor A) (hne_list A)).2
  have hoff : ∀ A B : F, A ≠ B →
      (p : Int) ^ (E A + 1) ∣
        MultilinearPoly.eval (P A) (MultilinearPoly.boolVecToRing (indicatorVec B.1)) := by
    intro A B hAB
    dsimp only [P, E]
    rw [weightedInterPoly_eval_indicatorVec]
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hmem : ((A.1 ∩ B.1).card : ZMod (p ^ a)) ∈ L := hF.2 A.1 A.2 B.1 B.2 hne
    refine bfks_ultrametric_gap hp A.1.card (A.1 ∩ B.1).card (sortedFor A)
      (pairwise_sortByKey _ Lnat) (hne_list A) ?_
    refine ⟨((A.1 ∩ B.1).card : ZMod (p ^ a)).val, ?_, ?_⟩
    · exact (mem_sortByKey _ Lnat).mpr (hmem_Lnat _ hmem)
    · rw [ZMod.natCast_zmod_val]
  have hli := linearIndependent_rat_of_padic_diag_dom hp P (fun A => indicatorVec A.1) E
    hdiag_ne hdiag_val hoff
  have hcard := card_le_sum_choose_of_linearIndependent
    (fun A => MultilinearPoly.mapRingHom (Int.castRingHom ℚ) (P A)) hdeg hli
  have hpow_pos : 1 ≤ 2 ^ L.card := Nat.one_le_pow _ _ (by decide)
  have hrange : 2 ^ L.card - 1 + 1 = 2 ^ L.card := by omega
  rw [hrange, Fintype.card_coe] at hcard
  exact hcard

/-- **Unified BFKS (`2001`) Prime-Power Theorem (`bfks01_primePow_unified_bound`):**
Combines the Lucas-binomial bound (`degree ≤ q - 1`) and the ultrametric `p`-adic weight bound
(`degree ≤ 2 ^ |L| - 1`) into a single sharp prime-power bound with exponent
`D(q, L) = bfksGeneralDeg q L = min (q - 1) (2 ^ |L| - 1) ≤ 2 ^ |L| - 1`, yielding both
`F.card ≤ ∑_{j = 0}^{D(q, L)} C(n, j)` and the explicit polynomial bound
`F.card ≤ (n + 1) ^ D(q, L)`. -/
theorem bfks01_primePow_unified_bound {p a n : Nat} [Fact p.Prime] (ha : 1 ≤ a)
    (L : Finset (ZMod (p ^ a))) (F : Finset (Finset (Fin n)))
    (hF : IsModLIntersecting L F) :
    F.card ≤ ∑ j ∈ Finset.range (bfksGeneralDeg (p ^ a) L + 1), Nat.choose n j ∧
    F.card ≤ (n + 1) ^ bfksGeneralDeg (p ^ a) L ∧
    bfksGeneralDeg (p ^ a) L ≤ 2 ^ L.card - 1 := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ a := Nat.pow_pos hp.pos
  have hpow : 1 ≤ 2 ^ L.card := Nat.one_le_pow _ _ (by decide)
  have hmain : F.card ≤ ∑ j ∈ Finset.range (bfksGeneralDeg (p ^ a) L + 1), Nat.choose n j := by
    dsimp only [bfksGeneralDeg]
    by_cases hle : p ^ a - 1 ≤ 2 ^ L.card - 1
    · rw [min_eq_left hle, show p ^ a - 1 + 1 = p ^ a by omega]
      exact bfks01_primePow_lucas_bound ha L F hF
    · rw [min_eq_right (Nat.le_of_not_ge hle), show 2 ^ L.card - 1 + 1 = 2 ^ L.card by omega]
      exact bfks01_primePow_general_L_pow2_bound ha L F hF
  exact ⟨hmain, le_trans hmain (sum_choose_le_pow n _), bfksGeneralDeg_le_two_pow_sub_one _ _⟩

/-- **Single-Intersection-Residue Corollary (`|L| = 1`, `bfks01_primePow_single_L_linear_bound`):**
When `L = {r}` has cardinality `1` (`|A| ≢ r (mod p ^ a)` and `|A ∩ B| ≡ r (mod p ^ a)` for
`A ≠ B`), `bfksGeneralDeg (p ^ a) {r} ≤ 1`, so `F.card ≤ n + 1` (linear in `n`, matching the
Oddtown/Eventown regime even for arbitrarily large prime powers `p ^ a`). -/
theorem bfks01_primePow_single_L_linear_bound {p a n : Nat} [Fact p.Prime] (ha : 1 ≤ a)
    (r : ZMod (p ^ a)) (F : Finset (Finset (Fin n)))
    (hF : IsModLIntersecting ({r} : Finset (ZMod (p ^ a))) F) :
    F.card ≤ n + 1 := by
  have h := (bfks01_primePow_unified_bound ha {r} F hF).2.1
  have hdeg : bfksGeneralDeg (p ^ a) {r} ≤ 1 := by
    have h1 := bfksGeneralDeg_le_two_pow_sub_one (p ^ a) ({r} : Finset (ZMod (p ^ a)))
    simpa using h1
  calc F.card ≤ (n + 1) ^ bfksGeneralDeg (p ^ a) {r} := h
    _ ≤ (n + 1) ^ 1 := Nat.pow_le_pow_right (Nat.succ_pos n) hdeg
    _ = n + 1 := pow_one (n + 1)

end PNP.PrimePowerModSetSystemBFKS01Core
