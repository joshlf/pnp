/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPSSymmetricPolynomialReductionCore
import PNP.KnapsackCPVsSoSIncomparability
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Impagliazzo–Pudlák–Sgall Exact `⌈n / 2⌉ + 1` Polynomial Calculus Degree Bounds for Knapsack

This module proves the exact `⌈n / 2⌉ + 1` Polynomial Calculus (`PC_F` and `PCR_F`) degree lower
and upper bounds for the Boolean Subset-Sum / Knapsack polynomial system (`knapsackPolySys F n k`)
from Impagliazzo–Pudlák–Sgall (*Computational Complexity* 8(2):127–144, 1999):

1. **Exact `⌈n / 2⌉ + 1` `PC_F` & `PCR_F` Degree Lower Bounds (`ips_knapsack_pc_degree_lb`,
   `ips_knapsack_pcr_degree_lb`):**
   - Over any field `[Field F]` satisfying `KnapsackCharCondition F n` (`1, ..., n` nonzero in `F`,
     including every `[CharZero F]` and `ZMod p` for prime `p > n`) and every `n ≥ 1`, every
     `PCProof F (knapsackPolySys F n k)` (and every `PCProof F (knapsackLinSys F n k)` and twin
     `PCProof F (knapsackPCRPolySys F n k)`) has degree `≥ (n + 1) / 2 + 1 = ⌈n / 2⌉ + 1`
     (hence strictly `> n / 2`).
   - Static Nullstellensatz (`AlgNSRefutation F (knapsackPolySys F n k)`) requires degree `≥ n + 1`
     (`ips_knapsack_ns_degree_lb`), establishing an exact factor-of-2 dynamic-vs-static degree gap
     on Knapsack itself.

2. **Exact Matching `⌈n / 2⌉ + 1` `PC_F` Degree Upper Bound (`ips_knapsack_pc_degree_ub`):**
   - Over EVERY field `[Field F]` (without any characteristic restriction!) and every `k : F`
     satisfying `KnapsackUnsatParam F n k` (`k ∉ {0, 1, ..., n}`), constructs an explicit
     `PCProof F (knapsackPolySys F n k)` (and `PCProof F (knapsackLinSys F n k)`) of degree
     `≤ (n + 1) / 2 + 1` (`= 0` at `n = 0`).
   - Splits the variables into complementary halves `A` (`|A| = ⌈n / 2⌉`) and `B` (`|B| = ⌊n / 2⌋`),
     derives the univariate annihilating polynomials `∏_{a ≤ |A|} (S_A - a) = 0` and
     `∏_{b ≤ |B|} (k - b - S_A) = 0` in degree `≤ ⌈n / 2⌉ + 1`, and executes the univariate
     Euclidean algorithm in `PC_F` without exceeding degree `⌈n / 2⌉ + 1`.

3. **Exact Pinning & Sharp Contrast with `O(1)`-Line Cutting Planes (`ips_knapsack_pc_exact_degree`,
   `ips_knapsack_pc_vs_cp_contrast`):**
   - Pins the exact minimum `PC_F` refutation degree of `knapsackPolySys F n k` to `(n + 1) / 2 + 1`
     over `ℚ` (at `k = n + 1` and half-integers `k = r + 1 / 2`), every `[CharZero F]`, and
     `ZMod p` (`p > n + 1`), contrasting sharply with the `5`-line, `1`-division Cutting Planes
     refutation of `knapsackPolySystem n r`.

## References

- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall, *Lower bounds for the polynomial calculus
  and the Gröbner basis algorithm*, Computational Complexity 8(2):127–144, 1999
  (`doi:10.1007/s000370050024`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IPSKnapsackPCDegreeLowerBound

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.AlgebraicProofCore
open PNP.IPSSymmetricPolynomialReductionCore
open PNP.ChvatalGomoryRankCore (HasCGRefutation)
open PNP.KnapsackSymmetricPseudoExpCore (knapsackPolySystem)
open PNP.KnapsackCPVsSoSIncomparability (knapsackCPProof cp_knapsack_one_division_linear_refutation)

/-! ## Section 1: Degree & `PCProof` Line-Bound Helpers -/

private theorem totalDegree_neg_eq' {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext m
    simp [MvPolynomial.mem_support_iff]
  dsimp only [MvPolynomial.totalDegree]
  rw [hsupp]

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_sub_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  have h := MvPolynomial.totalDegree_add p (-q)
  rw [totalDegree_neg_eq'] at h
  exact h

private theorem polyDeg_smul_le' {R : Type} [CommRing R] {n : Nat}
    (c : R) (p : MvPolynomial (Fin n) R) : polyDeg (c • p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) (MvPolynomial.support_smul hm)

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_boolAx_le' {R : Type} [CommRing R] {n : Nat} (i : Fin n) :
    polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
  have h1 := polyDeg_sub_le' (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) (MvPolynomial.X i)
  have h2 : polyDeg (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) ≤ 2 := by
    have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
    have hx := polyDeg_X_le (R := R) i
    dsimp only [polyDeg] at hx ⊢
    omega
  have h3 := polyDeg_X_le (R := R) i
  omega

/-- Multiplying a nonzero polynomial over a field by variable `X v` strictly increases its
total degree by `1`. -/
theorem totalDegree_X_mul_of_ne_zero {F : Type} [Field F] {n : Nat} (v : Fin n)
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    (MvPolynomial.X v * p).totalDegree = p.totalDegree + 1 := by
  apply le_antisymm
  · have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v) p
    have hx := polyDeg_X_le (R := F) v
    dsimp only [polyDeg] at hx
    omega
  · have hne_supp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨m, hm_supp, hm_max⟩ := Finset.exists_max_image p.support
      (fun s : Fin n →₀ Nat => s.sum fun _ e => e) hne_supp
    have hdeg_eq : p.totalDegree = m.sum fun _ e => e := by
      apply le_antisymm
      · dsimp only [MvPolynomial.totalDegree]
        exact Finset.sup_le fun s hs => hm_max s hs
      · exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm_supp
    have hcoeff : (MvPolynomial.X v * p).coeff (Finsupp.single v 1 + m) = p.coeff m := by
      have hX : (MvPolynomial.X v : MvPolynomial (Fin n) F) =
          MvPolynomial.monomial (Finsupp.single v 1) 1 := by
        rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial]
      rw [hX, MvPolynomial.coeff_monomial_mul']
      simp [le_add_right]
    have hmem : Finsupp.single v 1 + m ∈ (MvPolynomial.X v * p).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.mp hm_supp
    have hle := Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
    have hsum : (Finsupp.single v 1 + m).sum (fun _ e => e) = (m.sum fun _ e => e) + 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
      simp [Finset.sum_ite_eq, add_comm]
    rw [hdeg_eq, ← hsum]
    exact hle

/-- Every element in `xs` is bounded by `xs.foldl max a`. -/
private theorem mem_le_foldl_max {xs : List Nat} {x a : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hle : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b := by
          intro l
          induction l with
          | nil => intro b; exact le_rfl
          | cons z zs ihz => intro b; exact le_trans (le_max_left b z) (ihz (max b z))
        exact le_trans (le_max_right a x) (hle ys (max a x))
      · exact ih hmem

/-- Upper bound for `xs.foldl max a` from an upper bound on `a` and all elements of `xs`. -/
private theorem foldl_max_le_of_all {xs : List Nat} {a M : Nat}
    (ha : a ≤ M) (hxs : ∀ x ∈ xs, x ≤ M) : xs.foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact ih (max_le ha (hxs y List.mem_cons_self))
        (fun x hx => hxs x (List.mem_cons_of_mem _ hx))

/-- Every polynomial line in a `PCProof` has total degree at most `π.deg`. -/
theorem totalDegree_le_pcProof_deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ pcLines axioms π.steps) :
    p.totalDegree ≤ π.deg :=
  mem_le_foldl_max (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- For `n ≥ 1`, `knapsackLinPoly F n k` has total degree exactly `1` over any field `F`. -/
theorem totalDegree_knapsackLinPoly_eq_one {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n) (k : F) :
    (knapsackLinPoly F n k).totalDegree = 1 := by
  apply le_antisymm (polyDeg_knapsackLinPoly_le F n k)
  let i0 : Fin n := ⟨0, by omega⟩
  have hcoeff : (knapsackLinPoly F n k).coeff (Finsupp.single i0 1) = 1 := by
    dsimp only [knapsackLinPoly, knapsackSumPoly]
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
    have hC0 : (MvPolynomial.C k : MvPolynomial (Fin n) F).coeff (Finsupp.single i0 1) = 0 := by
      rw [MvPolynomial.coeff_C]
      have hne : (0 : Fin n →₀ Nat) ≠ Finsupp.single i0 1 := by
        intro h
        have := congrFun (congrArg DFunLike.coe h) i0
        simp at this
      simp [hne]
    have hterm : ∀ i : Fin n,
        (MvPolynomial.X i : MvPolynomial (Fin n) F).coeff (Finsupp.single i0 1) =
          if i = i0 then 1 else 0 := by
      intro i
      rw [MvPolynomial.coeff_X]
      by_cases hi : i = i0
      · subst hi; simp
      · have hne : Finsupp.single i 1 ≠ Finsupp.single i0 1 := by
          intro h
          have := congrFun (congrArg DFunLike.coe h) i
          simp [hi] at this
        simp [hi, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', hC0]
    simp
  have hmem : Finsupp.single i0 1 ∈ (knapsackLinPoly F n k).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact one_ne_zero
  have hle := Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
  have hsum : (Finsupp.single i0 1).sum (fun _ e => e) = 1 := by simp
  rw [hsum] at hle
  exact hle

/-! ## Section 2: IPS Exact `⌈n / 2⌉ + 1` `PC_F`, `PCR_F`, & `n + 1` `NS_F` Lower Bounds -/

/-- Auxiliary invariance of `ipsSymReduce F n k hchar d hd` along any `PC` derivation from
`knapsackPolySys F n k` of degree at most `d`. -/
private theorem ipsSymReduce_pcLinesAux_zero {F : Type} [Field F] {n d : Nat} {k : F}
    (hchar : KnapsackCharCondition F n) (hd : 2 * d ≤ n + 1)
    (axioms : List (MvPolynomial (Fin n) F))
    (hax : ∀ f ∈ axioms, ipsSymReduce F n k hchar d hd f = 0) :
    ∀ (steps : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ acc, ipsSymReduce F n k hchar d hd p = 0) →
      (∀ p ∈ pcLinesAux axioms acc steps, p.totalDegree ≤ d) →
      ∀ p ∈ pcLinesAux axioms acc steps, ipsSymReduce F n k hchar d hd p = 0 := by
  intro steps
  induction steps with
  | nil =>
      intro acc hacc _ p hp
      exact hacc p hp
  | cons s ss ih =>
      intro acc hacc hdeg p hp
      let p_new := pcEvalStep axioms acc s
      have hp_new_mem : p_new ∈ pcLinesAux axioms acc (s :: ss) :=
        pcLinesAux_prefix_mem axioms (acc ++ [p_new]) ss p_new (by simp)
      have hp_new_deg : p_new.totalDegree ≤ d := hdeg p_new hp_new_mem
      have hp_new_zero : ipsSymReduce F n k hchar d hd p_new = 0 := by
        cases s with
        | axiomStep j =>
            dsimp only [p_new, pcEvalStep]
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact hax _ (List.getElem_mem hj)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero]
        | boolStep i =>
            exact ipsSymReduce_boolAx F n k hchar d hd i
        | lincomb a idx₁ b idx₂ =>
            dsimp only [p_new, pcEvalStep]
            have hget : ∀ idx, ipsSymReduce F n k hchar d hd (acc.getD idx 0) = 0 := by
              intro idx
              by_cases hi : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                exact hacc _ (List.getElem_mem hi)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, map_zero]
            rw [map_add, map_smul, map_smul, hget idx₁, hget idx₂, smul_zero, smul_zero, add_zero]
        | mulVar idx v =>
            dsimp only [p_new, pcEvalStep] at hp_new_deg ⊢
            set q := acc.getD idx 0 with hq_def
            have hq0 : ipsSymReduce F n k hchar d hd q = 0 := by
              rw [hq_def]
              by_cases hi : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                exact hacc _ (List.getElem_mem hi)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, map_zero]
            by_cases hqz : q = 0
            · rw [hqz, mul_zero, map_zero]
            · have hq_lt : q.totalDegree < d := by
                have heq := totalDegree_X_mul_of_ne_zero v hqz
                omega
              exact ipsSymReduce_mul_X_eq_zero F n k hchar d hd v hq_lt hq0
      apply ih (acc ++ [p_new]) _ hdeg p hp
      intro q hq
      rcases List.mem_append.mp hq with hq_acc | hq_last
      · exact hacc q hq_acc
      · rw [List.mem_singleton.mp hq_last]
        exact hp_new_zero

/-- **Impagliazzo–Pudlák–Sgall (1999) Exact `⌈n / 2⌉ + 1` `PC_F` Degree Lower Bound for Knapsack
(`ips_knapsack_pc_degree_lb`):**
over any field `[Field F]` satisfying `KnapsackCharCondition F n` (`1, ..., n` nonzero in `F`),
for every `n ≥ 1` and every `k : F`, every Polynomial Calculus refutation
`π : PCProof F (knapsackPolySys F n k)` has degree at least `(n + 1) / 2 + 1` (`= ⌈n / 2⌉ + 1`),
and in particular strictly greater than `n / 2`. -/
theorem ips_knapsack_pc_degree_lb {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : PCProof F (knapsackPolySys F n k)) :
    (n + 1) / 2 + 1 ≤ π.deg := by
  by_contra hlt
  have hle : π.deg ≤ (n + 1) / 2 := by omega
  let d := (n + 1) / 2
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hd : 2 * d ≤ n + 1 := by dsimp only [d]; omega
  have hax : ∀ f ∈ knapsackPolySys F n k, ipsSymReduce F n k hchar d hd f = 0 := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hbool
    · exact ipsSymReduce_knapsackLinPoly F n k hchar hd1 hd
    · rcases List.mem_map.mp hbool with ⟨i, _, rfl⟩
      exact ipsSymReduce_boolAx F n k hchar d hd i
  have hall_deg : ∀ p ∈ pcLines (knapsackPolySys F n k) π.steps, p.totalDegree ≤ d := fun p hp =>
    le_trans (totalDegree_le_pcProof_deg π hp) hle
  have hmem1 : (1 : MvPolynomial (Fin n) F) ∈ pcLines (knapsackPolySys F n k) π.steps :=
    List.mem_of_getLast? π.last_one
  have hzero1 := ipsSymReduce_pcLinesAux_zero hchar hd (knapsackPolySys F n k) hax
    π.steps [] (fun _ h => by cases h) hall_deg 1 hmem1
  rw [ipsSymReduce_one] at hzero1
  exact one_ne_zero hzero1

/-- Corollary: `n / 2 < π.deg` (i.e. `⌊n / 2⌋ + 1 ≤ π.deg`) for every `PCProof` of
`knapsackPolySys F n k`. -/
theorem ips_knapsack_pc_degree_gt_half {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : PCProof F (knapsackPolySys F n k)) :
    n / 2 < π.deg := by
  have h := ips_knapsack_pc_degree_lb hn hchar π
  omega

/-- Exact `⌈n / 2⌉ + 1` `PC_F` degree lower bound for the minimal Knapsack axiom list
`knapsackLinSys F n k = [∑ X i - k]`. -/
theorem ips_knapsack_linSys_pc_degree_lb {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : PCProof F (knapsackLinSys F n k)) :
    (n + 1) / 2 + 1 ≤ π.deg := by
  by_contra hlt
  have hle : π.deg ≤ (n + 1) / 2 := by omega
  let d := (n + 1) / 2
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hd : 2 * d ≤ n + 1 := by dsimp only [d]; omega
  have hax : ∀ f ∈ knapsackLinSys F n k, ipsSymReduce F n k hchar d hd f = 0 := by
    intro f hf
    rw [knapsackLinSys, List.mem_singleton] at hf
    subst hf
    exact ipsSymReduce_knapsackLinPoly F n k hchar hd1 hd
  have hall_deg : ∀ p ∈ pcLines (knapsackLinSys F n k) π.steps, p.totalDegree ≤ d := fun p hp =>
    le_trans (totalDegree_le_pcProof_deg π hp) hle
  have hmem1 : (1 : MvPolynomial (Fin n) F) ∈ pcLines (knapsackLinSys F n k) π.steps :=
    List.mem_of_getLast? π.last_one
  have hzero1 := ipsSymReduce_pcLinesAux_zero hchar hd (knapsackLinSys F n k) hax
    π.steps [] (fun _ h => by cases h) hall_deg 1 hmem1
  rw [ipsSymReduce_one] at hzero1
  exact one_ne_zero hzero1

/-- Under `pcrToPcHom F n`, every twin Boolean axiom `X idx ^ 2 - X idx` maps to a Boolean axiom
`X (pcrUnvar idx) ^ 2 - X (pcrUnvar idx)`. -/
private theorem pcrToPcHom_boolAx {F : Type} [CommRing F] {n : Nat} (idx : Fin (2 * n)) :
    pcrToPcHom F n (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) =
      MvPolynomial.X (pcrUnvar idx) ^ 2 - MvPolynomial.X (pcrUnvar idx) := by
  simp only [map_sub, map_pow, pcrToPcHom, MvPolynomial.aeval_X]
  by_cases hp : pcrPol idx = true
  · simp [hp]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    ring

/-- **Impagliazzo–Pudlák–Sgall Exact `⌈n / 2⌉ + 1` `PCR_F` Degree Lower Bound for Knapsack
(`ips_knapsack_pcr_degree_lb`):**
every twin-variable `PCR_F` refutation `π : PCProof F (knapsackPCRPolySys F n k)` has degree
at least `(n + 1) / 2 + 1` (`= ⌈n / 2⌉ + 1`). -/
theorem ips_knapsack_pcr_degree_lb {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : PCProof F (knapsackPCRPolySys F n k)) :
    (n + 1) / 2 + 1 ≤ π.deg := by
  by_contra hlt
  have hle : π.deg ≤ (n + 1) / 2 := by omega
  let d := (n + 1) / 2
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hd : 2 * d ≤ n + 1 := by dsimp only [d]; omega
  let R := ipsSymReduce F n k hchar d hd
  have hax : ∀ f ∈ knapsackPCRPolySys F n k, R (pcrToPcHom F n f) = 0 := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hrest
    · rw [pcrToPcHom_knapsackPCRLinPoly]
      exact ipsSymReduce_knapsackLinPoly F n k hchar hd1 hd
    · rcases List.mem_append.mp hrest with htwin | hbool
      · rcases List.mem_map.mp htwin with ⟨i, _, rfl⟩
        rw [IPSSymmetricPolynomialReductionCore.pcrToPcHom_twinBoolAx, map_zero]
      · rcases List.mem_map.mp hbool with ⟨idx, _, rfl⟩
        rw [pcrToPcHom_boolAx]
        exact ipsSymReduce_boolAx F n k hchar d hd (pcrUnvar idx)
  have hinv : ∀ (steps : List (PCStep F (2 * n))) (acc : List (MvPolynomial (Fin (2 * n)) F)),
      (∀ p ∈ acc, R (pcrToPcHom F n p) = 0) →
      (∀ p ∈ pcLinesAux (knapsackPCRPolySys F n k) acc steps, p.totalDegree ≤ d) →
      ∀ p ∈ pcLinesAux (knapsackPCRPolySys F n k) acc steps, R (pcrToPcHom F n p) = 0 := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact hacc p hp
    | cons s ss ih =>
        intro acc hacc hdeg p hp
        let p_new := pcEvalStep (knapsackPCRPolySys F n k) acc s
        have hp_new_mem : p_new ∈ pcLinesAux (knapsackPCRPolySys F n k) acc (s :: ss) :=
          pcLinesAux_prefix_mem _ (acc ++ [p_new]) ss p_new (by simp)
        have hp_new_deg : p_new.totalDegree ≤ d := hdeg p_new hp_new_mem
        have hp_new_zero : R (pcrToPcHom F n p_new) = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [p_new, pcEvalStep]
              by_cases hj : j < (knapsackPCRPolySys F n k).length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact hax _ (List.getElem_mem hj)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero, map_zero]
          | boolStep idx =>
              dsimp only [p_new, pcEvalStep]
              rw [pcrToPcHom_boolAx]
              exact ipsSymReduce_boolAx F n k hchar d hd (pcrUnvar idx)
          | lincomb a idx₁ b idx₂ =>
              dsimp only [p_new, pcEvalStep]
              have hget : ∀ idx, R (pcrToPcHom F n (acc.getD idx 0)) = 0 := by
                intro idx
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact hacc _ (List.getElem_mem hi)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero, map_zero]
              rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
                hget idx₁, hget idx₂, smul_zero, smul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [p_new, pcEvalStep] at hp_new_deg ⊢
              set q := acc.getD idx 0 with hq_def
              have hq0 : R (pcrToPcHom F n q) = 0 := by
                rw [hq_def]
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact hacc _ (List.getElem_mem hi)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero, map_zero]
              by_cases hqz : q = 0
              · rw [hqz, mul_zero, map_zero, map_zero]
              · have hq_lt : q.totalDegree < d := by
                  have heq := totalDegree_X_mul_of_ne_zero v hqz
                  omega
                have hhom_lt : (pcrToPcHom F n q).totalDegree < d :=
                  Nat.lt_of_le_of_lt (polyDeg_pcrToPcHom_le F q) hq_lt
                rw [map_mul]
                have hXv : pcrToPcHom F n (MvPolynomial.X v) =
                    if pcrPol v then MvPolynomial.X (pcrUnvar v)
                    else 1 - MvPolynomial.X (pcrUnvar v) := by
                  simp [pcrToPcHom]
                rw [hXv]
                by_cases hpol : pcrPol v = true
                · simp only [hpol, ↓reduceIte]
                  exact ipsSymReduce_mul_X_eq_zero F n k hchar d hd (pcrUnvar v) hhom_lt hq0
                · simp only [hpol, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul, map_sub]
                  rw [hq0, ipsSymReduce_mul_X_eq_zero F n k hchar d hd (pcrUnvar v) hhom_lt hq0,
                    sub_self]
        apply ih (acc ++ [p_new]) _ hdeg p hp
        intro q hq
        rcases List.mem_append.mp hq with hq_acc | hq_last
        · exact hacc q hq_acc
        · rw [List.mem_singleton.mp hq_last]
          exact hp_new_zero
  have hall_deg : ∀ p ∈ pcLines (knapsackPCRPolySys F n k) π.steps, p.totalDegree ≤ d :=
    fun p hp => le_trans (totalDegree_le_pcProof_deg π hp) hle
  have hmem1 : (1 : MvPolynomial (Fin (2 * n)) F) ∈ pcLines (knapsackPCRPolySys F n k) π.steps :=
    List.mem_of_getLast? π.last_one
  have hzero1 := hinv π.steps [] (fun _ h => by cases h) hall_deg 1 hmem1
  rw [map_one, ipsSymReduce_one] at hzero1
  exact one_ne_zero hzero1

/-- **Static Nullstellensatz Exact `n + 1` Degree Lower Bound for Knapsack
(`ips_knapsack_ns_degree_lb`):**
using the falling-factorial linear functional `ipsSymEval F n k`, every static
`AlgNSRefutation F (knapsackPolySys F n k)` requires degree at least `n + 1` (contrasting with the
dynamic `PC_F` degree `⌈n / 2⌉ + 1`). -/
theorem ips_knapsack_ns_degree_lb {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : AlgNSRefutation F (knapsackPolySys F n k)) :
    n + 1 ≤ π.deg := by
  let sys := knapsackPolySys F n k
  by_contra hlt
  have hle : π.deg ≤ n := by omega
  have hsum := congrArg (ipsSymEval F n k) π.sum_eq_one
  rw [ipsSymEval_one, map_add, map_sum, map_sum] at hsum
  have hbool0 : ∑ i : Fin n, ipsSymEval F n k
      (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ipsSymEval_mul_boolAx F k (π.boolPolys i) i
  have hax0 : ∑ j : Fin sys.length,
      ipsSymEval F n k ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        sys[j.val]) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj0 : j.val = 0
    · have hax_eq : sys[j.val] = knapsackLinPoly F n k := by
        simp [sys, knapsackPolySys, hj0]
      rw [hax_eq]
      let p0 := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      by_cases hp0 : p0 = 0
      · change ipsSymEval F n k (p0 * knapsackLinPoly F n k) = 0
        rw [hp0, zero_mul, map_zero]
      · have hax_ne : knapsackLinPoly F n k ≠ 0 := by
          intro hz
          have hdeg := totalDegree_knapsackLinPoly_eq_one hn k
          rw [hz, MvPolynomial.totalDegree_zero] at hdeg
          omega
        have hterm_le : polyDeg p0 + polyDeg (knapsackLinPoly F n k) ≤ π.deg := by
          have hsup := Finset.le_sup (s := (Finset.univ : Finset (Fin sys.length)))
            (f := fun idx : Fin sys.length =>
              let p := π.axPolys[idx.val]'(by rw [π.axLen]; exact idx.isLt)
              if p = 0 ∨ sys[idx.val] = 0 then 0
              else polyDeg p + polyDeg sys[idx.val])
            (Finset.mem_univ j)
          have hmax : (if p0 = 0 ∨ sys[j.val] = 0 then 0
              else polyDeg p0 + polyDeg sys[j.val]) ≤ π.deg :=
            le_trans hsup (le_max_left _ _)
          rw [hax_eq] at hmax
          simpa [hp0, hax_ne] using hmax
        have hdeg1 : polyDeg (knapsackLinPoly F n k) = 1 :=
          totalDegree_knapsackLinPoly_eq_one hn k
        have hp0_lt : p0.totalDegree < n := by
          dsimp only [polyDeg] at hterm_le hdeg1
          omega
        exact ipsSymEval_mul_knapsackLinPoly k hchar hp0_lt
    · let m := j.val - 1
      have hjm : j.val = m + 1 := by dsimp only [m]; omega
      have hm_lt : m < n := by
        have hjlt := j.isLt
        simp only [sys, knapsackPolySys, knapsackBoolAxioms, List.length_cons, List.length_map,
          List.length_finRange] at hjlt
        omega
      have hax_eq : sys[j.val] =
          MvPolynomial.X (⟨m, hm_lt⟩ : Fin n) ^ 2 - MvPolynomial.X ⟨m, hm_lt⟩ := by
        simp [sys, knapsackPolySys, knapsackBoolAxioms, hjm]
      rw [hax_eq]
      exact ipsSymEval_mul_boolAx F k _ ⟨m, hm_lt⟩
  rw [hax0, hbool0, add_zero] at hsum
  exact zero_ne_one hsum

/-! ## Section 3: Degree-Bounded `PC_F` Derivation Combinators (`DerivableInDeg`) -/

/-- Shift line reference indices inside a `PCStep` by offset `off`. -/
def shiftPCStep {R : Type} {n : Nat} (off : Nat) : PCStep R n → PCStep R n
  | .axiomStep j => .axiomStep j
  | .boolStep i => .boolStep i
  | .lincomb a i₁ b i₂ => .lincomb a (i₁ + off) b (i₂ + off)
  | .mulVar i v => .mulVar (i + off) v

/-- Shift all steps in a `PC` derivation by `off`. -/
def shiftPCSteps {R : Type} {n : Nat} (off : Nat) (steps : List (PCStep R n)) : List (PCStep R n) :=
  steps.map (shiftPCStep off)

/-- Shifting `steps` by `pfx.length` appends the exact derived lines of `steps` onto `pfx`. -/
theorem pcLinesAux_shift {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (pfx : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms (pfx ++ acc) (shiftPCSteps pfx.length steps) =
        pfx ++ pcLinesAux axioms acc steps := by
  intro steps
  induction steps with
  | nil =>
      intro acc
      simp [shiftPCSteps, pcLinesAux]
  | cons s ss ih =>
      intro acc
      simp only [shiftPCSteps, List.map_cons, pcLinesAux]
      have hev : pcEvalStep axioms (pfx ++ acc) (shiftPCStep pfx.length s) =
          pcEvalStep axioms acc s := by
        cases s with
        | axiomStep j => rfl
        | boolStep i => rfl
        | lincomb a i₁ b i₂ =>
            dsimp only [shiftPCStep, pcEvalStep]
            have hget : ∀ idx, (pfx ++ acc).getD (idx + pfx.length) 0 = acc.getD idx 0 := by
              intro idx
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_add_left pfx.length idx),
                Nat.add_sub_cancel]
            rw [hget i₁, hget i₂]
        | mulVar i v =>
            dsimp only [shiftPCStep, pcEvalStep]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_left pfx.length i),
              Nat.add_sub_cancel]
      rw [hev, List.append_assoc]
      exact ih (acc ++ [pcEvalStep axioms acc s])

/-- Proposition stating that polynomial `p` is derivable from `axioms` in `PC_R` using only
lines of total degree at most `D`. -/
def DerivableInDeg {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat) (p : MvPolynomial (Fin n) R) : Prop :=
  ∃ steps : List (PCStep R n),
    (∀ q ∈ pcLines axioms steps, polyDeg q ≤ D) ∧
    (pcLines axioms steps).getLast? = some p

/-- A `DerivableInDeg axioms D 1` witness immediately yields a `PCProof` of degree `≤ D`. -/
theorem pcProof_of_derivableInDeg_one {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat}
    (h : DerivableInDeg axioms D 1) :
    ∃ π : PCProof R axioms, π.deg ≤ D := by
  obtain ⟨steps, hdeg, hlast⟩ := h
  refine ⟨⟨steps, hlast⟩, ?_⟩
  dsimp only [PCProof.deg]
  refine foldl_max_le_of_all (Nat.zero_le D) fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  exact hdeg q hq

/-- Every polynomial derivable in degree `≤ D` has `polyDeg p ≤ D`. -/
theorem derivableInDeg_polyDeg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} {p : MvPolynomial (Fin n) R}
    (h : DerivableInDeg axioms D p) : polyDeg p ≤ D := by
  obtain ⟨steps, hdeg, hlast⟩ := h
  exact hdeg p (List.mem_of_getLast? hlast)

/-- Zero is derivable in every degree `D`. -/
theorem derivableInDeg_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat) :
    DerivableInDeg axioms D 0 := by
  refine ⟨[.lincomb 0 0 0 0], ?_, ?_⟩
  · intro q hq
    simp only [pcLines, pcLinesAux, pcEvalStep, zero_smul, add_zero, List.nil_append,
      List.mem_singleton] at hq
    subst hq
    simp [polyDeg]
  · simp [pcLines, pcLinesAux, pcEvalStep]

/-- Any axiom of degree `≤ D` is derivable in degree `≤ D`. -/
theorem derivableInDeg_axiom {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} {j : Nat}
    (hj : j < axioms.length) (hdeg : polyDeg axioms[j] ≤ D) :
    DerivableInDeg axioms D axioms[j] := by
  refine ⟨[.axiomStep j], ?_, ?_⟩
  · intro q hq
    simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.mem_singleton] at hq
    subst hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hdeg
  · simp [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]

/-- Every Boolean axiom `X i ^ 2 - X i` is derivable in any degree `D ≥ 2`. -/
theorem derivableInDeg_bool {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) {D : Nat} (hD : 2 ≤ D) (i : Fin n) :
    DerivableInDeg axioms D (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  refine ⟨[.boolStep i], ?_, ?_⟩
  · intro q hq
    simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.mem_singleton] at hq
    subst hq
    exact le_trans (polyDeg_boolAx_le' i) hD
  · simp [pcLines, pcLinesAux, pcEvalStep]

/-- Helper recovering `l.getD (l.length - 1) 0 = x` from `l.getLast? = some x`. -/
private theorem getD_last_of_getLast?_eq_some {α : Type*} (d : α) {l : List α} {x : α}
    (h : l.getLast? = some x) : 0 < l.length ∧ l.getD (l.length - 1) d = x := by
  cases l with
  | nil => simp at h
  | cons a as =>
      have hne : a :: as ≠ [] := List.cons_ne_nil _ _
      have hpos : 0 < (a :: as).length := Nat.succ_pos _
      refine ⟨hpos, ?_⟩
      rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [← h, List.getLast_eq_getElem]

/-- Closure of `DerivableInDeg axioms D` under linear combinations `a • p + b • q`. -/
theorem derivableInDeg_lincomb {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat}
    {p q : MvPolynomial (Fin n) R} (a b : R)
    (hp : DerivableInDeg axioms D p) (hq : DerivableInDeg axioms D q) :
    DerivableInDeg axioms D (a • p + b • q) := by
  obtain ⟨s₁, hdeg₁, hlast₁⟩ := hp
  obtain ⟨s₂, hdeg₂, hlast₂⟩ := hq
  let L₁ := pcLines axioms s₁
  let L₂ := pcLines axioms s₂
  obtain ⟨hpos₁, hget₁⟩ := getD_last_of_getLast?_eq_some (0 : MvPolynomial (Fin n) R) hlast₁
  obtain ⟨hpos₂, hget₂⟩ := getD_last_of_getLast?_eq_some (0 : MvPolynomial (Fin n) R) hlast₂
  let idx₁ := L₁.length - 1
  let idx₂ := L₁.length + (L₂.length - 1)
  let steps := s₁ ++ shiftPCSteps L₁.length s₂ ++ [.lincomb a idx₁ b idx₂]
  have hlines12 : pcLines axioms (s₁ ++ shiftPCSteps L₁.length s₂) = L₁ ++ L₂ := by
    dsimp only [pcLines]
    rw [pcLinesAux_append]
    have hshift := pcLinesAux_shift axioms L₁ s₂ []
    simpa [L₁, L₂, pcLines] using hshift
  have hget1' : (L₁ ++ L₂).getD idx₁ 0 = p := by
    have hlt1 : idx₁ < L₁.length := by dsimp only [idx₁, L₁]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hget₁
  have hget2' : (L₁ ++ L₂).getD idx₂ 0 = q := by
    dsimp only [idx₂]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right L₁.length _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact hget₂
  have hlines : pcLines axioms steps = (L₁ ++ L₂) ++ [a • p + b • q] := by
    dsimp only [steps, pcLines]
    rw [pcLinesAux_append]
    change pcLinesAux axioms (pcLines axioms (s₁ ++ shiftPCSteps L₁.length s₂))
      [.lincomb a idx₁ b idx₂] = _
    rw [hlines12]
    simp only [pcLinesAux, pcEvalStep, hget1', hget2']
  refine ⟨steps, ?_, ?_⟩
  · intro r hr
    rw [hlines] at hr
    rcases List.mem_append.mp hr with hr12 | hr_last
    · rcases List.mem_append.mp hr12 with hr1 | hr2
      · exact hdeg₁ r hr1
      · exact hdeg₂ r hr2
    · rw [List.mem_singleton.mp hr_last]
      have hpD : polyDeg p ≤ D := hdeg₁ p (List.mem_of_getLast? hlast₁)
      have hqD : polyDeg q ≤ D := hdeg₂ q (List.mem_of_getLast? hlast₂)
      exact le_trans (polyDeg_add_le' _ _)
        (max_le (le_trans (polyDeg_smul_le' a p) hpD) (le_trans (polyDeg_smul_le' b q) hqD))
  · rw [hlines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

/-- Closure of `DerivableInDeg axioms D` under addition. -/
theorem derivableInDeg_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : DerivableInDeg axioms D p) (hq : DerivableInDeg axioms D q) :
    DerivableInDeg axioms D (p + q) := by
  simpa using derivableInDeg_lincomb (1 : R) (1 : R) hp hq

/-- Closure of `DerivableInDeg axioms D` under subtraction. -/
theorem derivableInDeg_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : DerivableInDeg axioms D p) (hq : DerivableInDeg axioms D q) :
    DerivableInDeg axioms D (p - q) := by
  have h := derivableInDeg_lincomb (1 : R) (-1 : R) hp hq
  simpa [sub_eq_add_neg] using h

/-- Closure of `DerivableInDeg axioms D` under scalar multiplication. -/
theorem derivableInDeg_smul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} (a : R) {p : MvPolynomial (Fin n) R}
    (hp : DerivableInDeg axioms D p) :
    DerivableInDeg axioms D (a • p) := by
  simpa using derivableInDeg_lincomb a (0 : R) hp (derivableInDeg_zero axioms D)

/-- Closure of `DerivableInDeg axioms D` under finite sums. -/
theorem derivableInDeg_finset_sum {R ι : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, DerivableInDeg axioms D (f i)) :
    DerivableInDeg axioms D (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using derivableInDeg_zero axioms D
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact derivableInDeg_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `DerivableInDeg axioms D` under multiplication by a single variable `X v`. -/
theorem derivableInDeg_mul_X {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} {p : MvPolynomial (Fin n) R}
    (v : Fin n) (hp : DerivableInDeg axioms D p) (hdeg : polyDeg (MvPolynomial.X v * p) ≤ D) :
    DerivableInDeg axioms D (MvPolynomial.X v * p) := by
  obtain ⟨s, hdeg_s, hlast⟩ := hp
  let L := pcLines axioms s
  obtain ⟨_, hget⟩ := getD_last_of_getLast?_eq_some (0 : MvPolynomial (Fin n) R) hlast
  let steps := s ++ [.mulVar (L.length - 1) v]
  have hlines : pcLines axioms steps = L ++ [MvPolynomial.X v * p] := by
    dsimp only [steps, pcLines]
    rw [pcLinesAux_append]
    change pcLinesAux axioms L [.mulVar (L.length - 1) v] = L ++ [MvPolynomial.X v * p]
    simp only [pcLinesAux, pcEvalStep]
    dsimp only [L]
    rw [hget]
  refine ⟨steps, ?_, ?_⟩
  · intro q hq
    rw [hlines] at hq
    rcases List.mem_append.mp hq with hq0 | hq1
    · exact hdeg_s q hq0
    · rw [List.mem_singleton.mp hq1]; exact hdeg
  · rw [hlines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

/-- Closure of `DerivableInDeg axioms D` under multiplication by a product of variables `vs`. -/
private theorem derivableInDeg_mul_varList {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} :
    ∀ (vs : List (Fin n)) {p : MvPolynomial (Fin n) R},
      DerivableInDeg axioms D p → polyDeg p + vs.length ≤ D →
      DerivableInDeg axioms D ((vs.map MvPolynomial.X).prod * p)
  | [], p, hp, _ => by simpa using hp
  | v :: vs, p, hp, hdeg => by
      simp only [List.map_cons, List.prod_cons, List.length_cons] at hdeg ⊢
      rw [mul_assoc]
      have hrec := derivableInDeg_mul_varList vs hp (by omega)
      have hvs_deg : polyDeg ((vs.map MvPolynomial.X).prod * p) ≤ polyDeg p + vs.length := by
        have hm := polyDeg_mul_le' ((vs.map MvPolynomial.X).prod) p
        have hprod : polyDeg ((vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) R) ≤ vs.length := by
          clear hrec hp hdeg hm
          induction vs with
          | nil => simp [polyDeg]
          | cons u us ih =>
              simp only [List.map_cons, List.prod_cons, List.length_cons]
              have hm' := polyDeg_mul_le' (MvPolynomial.X u : MvPolynomial (Fin n) R)
                (us.map MvPolynomial.X).prod
              have hx := polyDeg_X_le (R := R) u
              omega
        omega
      have hX_deg : polyDeg (MvPolynomial.X v * ((vs.map MvPolynomial.X).prod * p)) ≤ D := by
        have hm := polyDeg_mul_le' (MvPolynomial.X v) ((vs.map MvPolynomial.X).prod * p)
        have hx := polyDeg_X_le (R := R) v
        omega
      exact derivableInDeg_mul_X v hrec hX_deg

/-- **General Polynomial Multiplication Rule (`derivableInDeg_mul_poly`):**
if `p` is derivable in degree `≤ D` and `polyDeg q + polyDeg p ≤ D`, then `q * p` is derivable
in degree `≤ D`. -/
theorem derivableInDeg_mul_poly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : DerivableInDeg axioms D p) (hdeg : polyDeg q + polyDeg p ≤ D) :
    DerivableInDeg axioms D (q * p) := by
  nth_rw 1 [MvPolynomial.as_sum q]
  rw [Finset.sum_mul]
  apply derivableInDeg_finset_sum
  intro μ hμ
  have hμ_le : (μ.sum fun _ e => e) ≤ polyDeg q :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ
  have hmono : MvPolynomial.monomial μ (q.coeff μ) * p =
      q.coeff μ • (((algCore_monoVars μ).map MvPolynomial.X).prod * p) := by
    rw [← algCore_mono_eq_vars_prod, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
  rw [hmono]
  apply derivableInDeg_smul
  apply derivableInDeg_mul_varList (algCore_monoVars μ) hp
  rw [algCore_monoVars_length]
  omega

/-! ## Section 4: Exact `⌈n / 2⌉ + 1` `PC_F` Upper Bound for Knapsack (All Fields!) -/

/-- Sum of variables indexed by a subset `A : Finset (Fin n)`: `∑ i ∈ A, X i`. -/
noncomputable def subsetSumPoly (R : Type) [CommRing R] {n : Nat} (A : Finset (Fin n)) :
    MvPolynomial (Fin n) R :=
  ∑ i ∈ A, MvPolynomial.X i

/-- `subsetSumPoly R A` has total degree at most `1`. -/
theorem polyDeg_subsetSumPoly_le (R : Type) [CommRing R] {n : Nat} (A : Finset (Fin n)) :
    polyDeg (subsetSumPoly R A) ≤ 1 := by
  dsimp only [subsetSumPoly, polyDeg]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro i _
  exact polyDeg_X_le (R := R) i

/-- Univariate falling-factorial polynomial `∏_{a < r} (T - C a)` in `Polynomial F`. -/
noncomputable def fallPoly (R : Type) [CommRing R] : Nat → Polynomial R
  | 0 => 1
  | r + 1 => fallPoly R r * (Polynomial.X - Polynomial.C (r : R))

/-- `natDegree` of `fallPoly R r` is at most `r`. -/
theorem natDegree_fallPoly_le (R : Type) [CommRing R] :
    ∀ r : Nat, (fallPoly R r).natDegree ≤ r
  | 0 => by simp [fallPoly]
  | r + 1 => by
      dsimp only [fallPoly]
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := natDegree_fallPoly_le R r
      have h2 : (Polynomial.X - Polynomial.C (r : R)).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        refine le_trans (Polynomial.natDegree_add_le Polynomial.X (-Polynomial.C (r : R))) ?_
        have hX : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
        have hC : (-Polynomial.C (r : R) : Polynomial R).natDegree = 0 := by simp
        omega
      omega

/-- Evaluation of `fallPoly R r` at `x : R` equals `fallingFactF R x r`. -/
theorem eval_fallPoly (R : Type) [CommRing R] (x : R) :
    ∀ r : Nat, (fallPoly R r).eval x = fallingFactF R x r
  | 0 => by simp [fallPoly, fallingFactF]
  | r + 1 => by
      dsimp only [fallPoly, fallingFactF]
      rw [Polynomial.eval_mul, eval_fallPoly R x r, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]

/-- For any polynomial `S` of degree `≤ 1` and any univariate `p : Polynomial R`,
`polyDeg (Polynomial.aeval S p) ≤ p.natDegree`. -/
theorem polyDeg_aeval_degOne_le {R : Type} [CommRing R] {n : Nat}
    {S : MvPolynomial (Fin n) R} (hS : polyDeg S ≤ 1) (p : Polynomial R) :
    polyDeg (Polynomial.aeval S p) ≤ p.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  dsimp only [polyDeg]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro i hi
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [MvPolynomial.algebraMap_eq]
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C (p.coeff i)) (S ^ i)
  have hC : (MvPolynomial.C (p.coeff i) : MvPolynomial (Fin n) R).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hp := MvPolynomial.totalDegree_pow S i
  dsimp only [polyDeg] at hS
  have hpi : (S ^ i).totalDegree ≤ i := le_trans hp (by simpa using Nat.mul_le_mul_left i hS)
  omega

/-- Multivariate falling-factorial polynomial `L(S, r) = ∏_{a < r} (S - C a)` in
`MvPolynomial (Fin n) R`. -/
noncomputable def mvFallPoly {R : Type} [CommRing R] {n : Nat}
    (S : MvPolynomial (Fin n) R) (r : Nat) : MvPolynomial (Fin n) R :=
  Polynomial.aeval S (fallPoly R r)

/-- Recurrence `mvFallPoly S (r + 1) = mvFallPoly S r * (S - C r)`. -/
theorem mvFallPoly_succ {R : Type} [CommRing R] {n : Nat}
    (S : MvPolynomial (Fin n) R) (r : Nat) :
    mvFallPoly S (r + 1) = mvFallPoly S r * (S - MvPolynomial.C (r : R)) := by
  dsimp only [mvFallPoly, fallPoly]
  rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- Degree bound `polyDeg (mvFallPoly S r) ≤ r` whenever `polyDeg S ≤ 1`. -/
theorem polyDeg_mvFallPoly_le {R : Type} [CommRing R] {n : Nat}
    {S : MvPolynomial (Fin n) R} (hS : polyDeg S ≤ 1) (r : Nat) :
    polyDeg (mvFallPoly S r) ≤ r :=
  le_trans (polyDeg_aeval_degOne_le hS (fallPoly R r)) (natDegree_fallPoly_le R r)

/-- Key Pascal-type Boolean-shift error identity: for any degree-`≤ 1` polynomial `S`, variable
`i : Fin n`, and `r ≥ 1`,
`mvFallPoly (S + X i) r - mvFallPoly S r - (r : R) • (X i * mvFallPoly S (r - 1))`
is derivable in `PC_R` of degree `≤ D` whenever `r ≤ D` and `2 ≤ D`. -/
theorem derivableInDeg_mvFallPoly_shift_err {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) {D : Nat} (hD2 : 2 ≤ D)
    {S : MvPolynomial (Fin n) R} (hS : polyDeg S ≤ 1) (i : Fin n) :
    ∀ r : Nat, 1 ≤ r → r ≤ D →
      DerivableInDeg axioms D
        (mvFallPoly (S + MvPolynomial.X i) r - mvFallPoly S r -
          ((r : R) • (MvPolynomial.X i * mvFallPoly S (r - 1)))) := by
  intro r
  induction r with
  | zero => intro h1; omega
  | succ r' ih =>
      cases r' with
      | zero =>
          intro _ _
          have heq : mvFallPoly (S + MvPolynomial.X i) 1 - mvFallPoly S 1 -
              ((1 : R) • (MvPolynomial.X i * mvFallPoly S 0)) = 0 := by
            simp only [mvFallPoly, fallPoly, map_mul, map_sub, map_one, Polynomial.aeval_X,
              Polynomial.aeval_C, Nat.cast_zero, one_mul, sub_zero, one_smul, mul_one]
            ring
          change DerivableInDeg axioms D
            (mvFallPoly (S + MvPolynomial.X i) 1 - mvFallPoly S 1 -
              (((1 : Nat) : R) • (MvPolynomial.X i * mvFallPoly S 0)))
          rw [Nat.cast_one, heq]
          exact derivableInDeg_zero axioms D
      | succ m =>
          intro _ hrD
          have hih := ih (by omega) (by omega)
          let Eprev := mvFallPoly (S + MvPolynomial.X i) (m + 1) - mvFallPoly S (m + 1) -
            (((m + 1 : Nat) : R) • (MvPolynomial.X i * mvFallPoly S m))
          have hEprev_deg : polyDeg Eprev ≤ m + 1 := by
            have hS1 : polyDeg (S + MvPolynomial.X i) ≤ 1 :=
              le_trans (polyDeg_add_le' S (MvPolynomial.X i)) (max_le hS (polyDeg_X_le i))
            have h1 := polyDeg_mvFallPoly_le hS1 (m + 1)
            have h2 := polyDeg_mvFallPoly_le hS (m + 1)
            have h3 : polyDeg (((m + 1 : Nat) : R) • (MvPolynomial.X i * mvFallPoly S m)) ≤ m + 1 := by
              refine le_trans (polyDeg_smul_le' _ _) ?_
              have hm := polyDeg_mul_le' (MvPolynomial.X i) (mvFallPoly S m)
              have hx := polyDeg_X_le (R := R) i
              have hf := polyDeg_mvFallPoly_le hS m
              omega
            exact le_trans (polyDeg_sub_le' _ _)
              (max_le (le_trans (polyDeg_sub_le' _ _) (max_le h1 h2)) h3)
          let linFac : MvPolynomial (Fin n) R :=
            S + MvPolynomial.X i - MvPolynomial.C ((m + 1 : Nat) : R)
          have hlin_deg : polyDeg linFac ≤ 1 := by
            dsimp only [linFac]
            have h1 := polyDeg_sub_le' (S + MvPolynomial.X i) (MvPolynomial.C ((m + 1 : Nat) : R))
            have h2 := polyDeg_add_le' S (MvPolynomial.X i)
            have hx := polyDeg_X_le (R := R) i
            have hC : polyDeg (MvPolynomial.C ((m + 1 : Nat) : R) : MvPolynomial (Fin n) R) = 0 :=
              MvPolynomial.totalDegree_C _
            omega
          have hterm1 : DerivableInDeg axioms D (linFac * Eprev) :=
            derivableInDeg_mul_poly hih (by omega)
          have hbool : DerivableInDeg axioms D (MvPolynomial.X i ^ 2 - MvPolynomial.X i) :=
            derivableInDeg_bool axioms hD2 i
          have hterm2 : DerivableInDeg axioms D
              ((((m + 1 : Nat) : R) • mvFallPoly S m) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
            refine derivableInDeg_mul_poly hbool ?_
            have h1 : polyDeg (((m + 1 : Nat) : R) • mvFallPoly S m) ≤ m :=
              le_trans (polyDeg_smul_le' _ _) (polyDeg_mvFallPoly_le hS m)
            have h2 := polyDeg_boolAx_le' (R := R) i
            omega
          have hident :
              mvFallPoly (S + MvPolynomial.X i) (m + 2) - mvFallPoly S (m + 2) -
                (((m + 2 : Nat) : R) • (MvPolynomial.X i * mvFallPoly S (m + 1))) =
              linFac * Eprev +
                (((m + 1 : Nat) : R) • mvFallPoly S m) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
            dsimp only [linFac, Eprev]
            rw [mvFallPoly_succ (S + MvPolynomial.X i) (m + 1), mvFallPoly_succ S (m + 1),
              mvFallPoly_succ S m]
            simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_add, Nat.cast_ofNat,
              Nat.cast_one, map_add, map_one, map_ofNat]
            ring
          change DerivableInDeg axioms D
            (mvFallPoly (S + MvPolynomial.X i) (m + 2) - mvFallPoly S (m + 2) -
              (((m + 2 : Nat) : R) • (MvPolynomial.X i * mvFallPoly S (m + 1))))
          rw [hident]
          exact derivableInDeg_add hterm1 hterm2

/-- **Boolean Subset-Sum Annihilator Derivation (`derivableInDeg_subsetSum_annihilator`):**
over ANY commutative ring `R`, for any variable subset `A : Finset (Fin n)` and degree bound
`D ≥ max 2 (A.card + 1)`, the annihilating polynomial `mvFallPoly (subsetSumPoly R A) (A.card + 1)`
is derivable in `PC_R` from the Boolean axioms alone in degree `≤ D`. -/
theorem derivableInDeg_subsetSum_annihilator {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (A : Finset (Fin n)) (D : Nat), 2 ≤ D → A.card + 1 ≤ D →
      DerivableInDeg axioms D (mvFallPoly (subsetSumPoly R A) (A.card + 1)) := by
  intro A
  induction A using Finset.induction with
  | empty =>
      intro D _ _
      have heq : mvFallPoly (subsetSumPoly R (∅ : Finset (Fin n))) 1 = 0 := by
        simp [subsetSumPoly, mvFallPoly, fallPoly]
      simpa [heq] using derivableInDeg_zero axioms D
  | @insert i B hi ih =>
      intro D hD2 hcardD
      rw [Finset.card_insert_of_notMem hi] at hcardD ⊢
      have hsum_ins : subsetSumPoly R (insert i B) = subsetSumPoly R B + MvPolynomial.X i := by
        dsimp only [subsetSumPoly]
        rw [Finset.sum_insert hi, add_comm]
      rw [hsum_ins]
      have hSB : polyDeg (subsetSumPoly R B) ≤ 1 := polyDeg_subsetSumPoly_le R B
      have hprev : DerivableInDeg axioms D (mvFallPoly (subsetSumPoly R B) (B.card + 1)) :=
        ih D hD2 (by omega)
      have herr := derivableInDeg_mvFallPoly_shift_err axioms hD2 hSB i (B.card + 2)
        (by omega) (by omega)
      let fac : MvPolynomial (Fin n) R :=
        (subsetSumPoly R B - MvPolynomial.C ((B.card + 1 : Nat) : R)) +
          (((B.card + 2 : Nat) : R) • MvPolynomial.X i)
      have hfac_deg : polyDeg fac ≤ 1 := by
        dsimp only [fac]
        have h1 := polyDeg_add_le' (subsetSumPoly R B - MvPolynomial.C ((B.card + 1 : Nat) : R))
          (((B.card + 2 : Nat) : R) • MvPolynomial.X i)
        have h2 := polyDeg_sub_le' (subsetSumPoly R B) (MvPolynomial.C ((B.card + 1 : Nat) : R))
        have hC : polyDeg (MvPolynomial.C ((B.card + 1 : Nat) : R) : MvPolynomial (Fin n) R) = 0 :=
          MvPolynomial.totalDegree_C _
        have h3 := le_trans (polyDeg_smul_le' ((B.card + 2 : Nat) : R) (MvPolynomial.X i))
          (polyDeg_X_le i)
        omega
      have hmul : DerivableInDeg axioms D (fac * mvFallPoly (subsetSumPoly R B) (B.card + 1)) :=
        derivableInDeg_mul_poly hprev (by
          have h := polyDeg_mvFallPoly_le hSB (B.card + 1)
          omega)
      have hcombine : mvFallPoly (subsetSumPoly R B + MvPolynomial.X i) (B.card + 2) =
          (mvFallPoly (subsetSumPoly R B + MvPolynomial.X i) (B.card + 2) -
            mvFallPoly (subsetSumPoly R B) (B.card + 2) -
            (((B.card + 2 : Nat) : R) • (MvPolynomial.X i * mvFallPoly (subsetSumPoly R B) (B.card + 1)))) +
          fac * mvFallPoly (subsetSumPoly R B) (B.card + 1) := by
        dsimp only [fac]
        rw [mvFallPoly_succ (subsetSumPoly R B) (B.card + 1)]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      rw [hcombine]
      exact derivableInDeg_add herr hmul

/-- Degree-preserving linear substitution along a derived degree-`≤ 1` equation `Y - Z = 0`:
for any univariate polynomial `q : Polynomial R` with `q.natDegree ≤ D`, `aeval Y q - aeval Z q`
is derivable in `PC_R` in degree `≤ D`. -/
theorem derivableInDeg_aeval_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {D : Nat}
    {Y Z : MvPolynomial (Fin n) R} (hY : polyDeg Y ≤ 1) (hZ : polyDeg Z ≤ 1)
    (hYZ : DerivableInDeg axioms D (Y - Z)) (q : Polynomial R) (hq : q.natDegree ≤ D) :
    DerivableInDeg axioms D (Polynomial.aeval Y q - Polynomial.aeval Z q) := by
  have hpow : ∀ m : Nat, m ≤ D → DerivableInDeg axioms D (Y ^ m - Z ^ m) := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa using derivableInDeg_zero axioms D
    | succ m' ihm =>
        intro hm
        have hstep : Y ^ (m' + 1) - Z ^ (m' + 1) = Y * (Y ^ m' - Z ^ m') + Z ^ m' * (Y - Z) := by
          ring
        rw [hstep]
        have h1 : DerivableInDeg axioms D (Y * (Y ^ m' - Z ^ m')) := by
          refine derivableInDeg_mul_poly (ihm (by omega)) ?_
          have hYm : polyDeg (Y ^ m') ≤ m' := by
            have hp := MvPolynomial.totalDegree_pow Y m'
            dsimp only [polyDeg] at hY ⊢
            exact le_trans hp (by simpa using Nat.mul_le_mul_left m' hY)
          have hZm : polyDeg (Z ^ m') ≤ m' := by
            have hp := MvPolynomial.totalDegree_pow Z m'
            dsimp only [polyDeg] at hZ ⊢
            exact le_trans hp (by simpa using Nat.mul_le_mul_left m' hZ)
          have hsub := polyDeg_sub_le' (Y ^ m') (Z ^ m')
          omega
        have h2 : DerivableInDeg axioms D (Z ^ m' * (Y - Z)) := by
          refine derivableInDeg_mul_poly hYZ ?_
          have hZm : polyDeg (Z ^ m') ≤ m' := by
            have hp := MvPolynomial.totalDegree_pow Z m'
            dsimp only [polyDeg] at hZ ⊢
            exact le_trans hp (by simpa using Nat.mul_le_mul_left m' hZ)
          have hsub := polyDeg_sub_le' Y Z
          omega
        exact derivableInDeg_add h1 h2
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  apply derivableInDeg_finset_sum
  intro i hi
  have hi_le : i ≤ D := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hq
  have hterm : MvPolynomial.C (q.coeff i) * Y ^ i - MvPolynomial.C (q.coeff i) * Z ^ i =
      q.coeff i • (Y ^ i - Z ^ i) := by
    rw [← mul_sub, MvPolynomial.smul_eq_C_mul]
  change DerivableInDeg axioms D
    (MvPolynomial.C (q.coeff i) * Y ^ i - MvPolynomial.C (q.coeff i) * Z ^ i)
  rw [hterm]
  exact derivableInDeg_smul (q.coeff i) (hpow i hi_le)

/-- Degree-preserving Euclidean GCD derivation in `PC_F`: if `aeval S p` and `aeval S q` are
derivable in degree `≤ D` (with `polyDeg S ≤ 1`, `p.natDegree ≤ D`, `q.natDegree ≤ D`), then
`aeval S (EuclideanDomain.gcd p q)` is derivable in degree `≤ D`. -/
theorem derivableInDeg_aeval_gcd {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {D : Nat}
    {S : MvPolynomial (Fin n) F} (hS : polyDeg S ≤ 1) :
    ∀ (m : Nat) (p q : Polynomial F),
      p.natDegree ≤ m → p.natDegree ≤ D → q.natDegree ≤ D →
      DerivableInDeg axioms D (Polynomial.aeval S p) →
      DerivableInDeg axioms D (Polynomial.aeval S q) →
      DerivableInDeg axioms D (Polynomial.aeval S (EuclideanDomain.gcd p q)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro p q hpm hpD hqD hdp hdq
      by_cases hpz : p = 0
      · subst hpz
        simpa [EuclideanDomain.gcd_zero_left] using hdq
      · by_cases hp0 : p.natDegree = 0
        · set c := p.coeff 0 with hc_def
          have hp_eq : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hp0
          have hc_ne : c ≠ 0 := by
            intro h0
            apply hpz
            rw [hp_eq, h0, map_zero]
          have hdvd : p ∣ q := by
            refine ⟨Polynomial.C c⁻¹ * q, ?_⟩
            rw [hp_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
          have hmod0 : q % p = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
          have hgcd_eq : EuclideanDomain.gcd p q = p := by
            rw [EuclideanDomain.gcd_val p q, hmod0, EuclideanDomain.gcd_zero_left]
          rw [hgcd_eq]
          exact hdp
        · have hmod_lt : (q % p).natDegree < p.natDegree := Polynomial.natDegree_mod_lt q hp0
          have hrem_eq : q % p = q - (q / p) * p := by
            have hdm := EuclideanDomain.div_add_mod q p
            rw [mul_comm] at hdm
            exact eq_sub_of_add_eq' hdm
          have hrem_der : DerivableInDeg axioms D (Polynomial.aeval S (q % p)) := by
            rw [hrem_eq, map_sub, map_mul]
            refine derivableInDeg_sub hdq ?_
            by_cases hdiv0 : q / p = 0
            · rw [hdiv0, map_zero, zero_mul]
              exact derivableInDeg_zero axioms D
            · refine derivableInDeg_mul_poly hdp ?_
              have h1 := polyDeg_aeval_degOne_le hS (q / p)
              have h2 := polyDeg_aeval_degOne_le hS p
              have hmul_deg : (p * (q / p)).natDegree = p.natDegree + (q / p).natDegree :=
                Polynomial.natDegree_mul hpz hdiv0
              have hadd_deg : (p * (q / p) + q % p).natDegree = (p * (q / p)).natDegree := by
                by_cases hr0 : q % p = 0
                · simp [hr0]
                · exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
              have hq_eq : (p * (q / p) + q % p).natDegree = q.natDegree := by
                rw [EuclideanDomain.div_add_mod q p]
              omega
          have hgcd_eq : EuclideanDomain.gcd p q = EuclideanDomain.gcd (q % p) p :=
            EuclideanDomain.gcd_val p q
          rw [hgcd_eq]
          exact ih (q % p).natDegree (by omega) (q % p) p le_rfl (by omega) hpD hrem_der hdp

/-- Coprimality of `fallPoly F (a + 1)` and `(fallPoly F (b + 1)).comp (C k - X)` whenever
`k ∉ {0, 1, ..., a + b}`. -/
private theorem isCoprime_fallPoly_shifted {F : Type} [Field F] {n a b : Nat} {k : F}
    (hab : a + b ≤ n) (hk : KnapsackUnsatParam F n k) :
    IsCoprime (fallPoly F (a + 1))
      ((fallPoly F (b + 1)).comp (Polynomial.C k - Polynomial.X)) := by
  let g : Polynomial F := (fallPoly F (b + 1)).comp (Polynomial.C k - Polynomial.X)
  suffices h : ∀ r : Nat, r ≤ a + 1 → IsCoprime (fallPoly F r) g from h (a + 1) le_rfl
  intro r
  induction r with
  | zero =>
      intro _
      dsimp only [fallPoly]
      exact isCoprime_one_left
  | succ r' ihr =>
      intro hr
      dsimp only [fallPoly]
      apply IsCoprime.mul_left (ihr (by omega))
      have hval_ne : g.eval (r' : F) ≠ 0 := by
        dsimp only [g]
        rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
          eval_fallPoly]
        have hff_ne : ∀ s : Nat, s ≤ b + 1 → fallingFactF F (k - (r' : F)) s ≠ 0 := by
          intro s
          induction s with
          | zero => intro _; exact one_ne_zero
          | succ s' ihs =>
              intro hs
              dsimp only [fallingFactF]
              refine mul_ne_zero (ihs (by omega)) ?_
              intro hz
              have hkeq : ((r' + s' : Nat) : F) = k := by
                push_cast
                apply eq_of_sub_eq_zero
                calc
                  (r' : F) + (s' : F) - k = -(k - (r' : F) - (s' : F)) := by ring
                  _ = 0 := by rw [hz, neg_zero]
              exact hk (r' + s') (by omega) hkeq
        exact hff_ne (b + 1) le_rfl
      exact (Polynomial.irreducible_X_sub_C (r' : F)).coprime_iff_not_dvd.mpr
        (by rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot])

/-- **Impagliazzo–Pudlák–Sgall Exact `⌈n / 2⌉ + 1` `PC_F` Degree Upper Bound for Knapsack
(`ips_knapsack_pc_degree_ub_linSys`):**
over EVERY field `[Field F]` (arbitrary characteristic) and every `k : F` with
`KnapsackUnsatParam F n k`, constructs an explicit `PCProof F (knapsackLinSys F n k)` of degree
at most `(n + 1) / 2 + 1` (and degree `0` when `n = 0`). -/
theorem ips_knapsack_pc_degree_ub_linSys {F : Type} [Field F] (n : Nat) (k : F)
    (hk : KnapsackUnsatParam F n k) :
    ∃ π : PCProof F (knapsackLinSys F n k), π.deg ≤ if n = 0 then 0 else (n + 1) / 2 + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k ≠ 0 := fun h => hk 0 le_rfl (by simpa using h.symm)
    have hax : knapsackLinPoly F 0 k = -MvPolynomial.C k := by
      simp [knapsackLinPoly, knapsackSumPoly]
    have hder_ax : DerivableInDeg (knapsackLinSys F 0 k) 0 (knapsackLinPoly F 0 k) := by
      refine derivableInDeg_axiom (j := 0) (by simp [knapsackLinSys]) ?_
      change polyDeg (knapsackLinPoly F 0 k) ≤ 0
      rw [hax]
      simp [polyDeg, totalDegree_neg_eq']
    have hder1 : DerivableInDeg (knapsackLinSys F 0 k) 0 1 := by
      have hsc := derivableInDeg_smul (-k⁻¹) hder_ax
      have heq : (-k⁻¹) • knapsackLinPoly F 0 k = (1 : MvPolynomial (Fin 0) F) := by
        rw [hax, MvPolynomial.smul_eq_C_mul, mul_neg, ← map_mul, neg_mul, inv_mul_cancel₀ hk0,
          map_neg, neg_neg, map_one]
      rwa [heq] at hsc
    simpa using pcProof_of_derivableInDeg_one hder1
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let m : Nat := (n + 1) / 2
    let D : Nat := m + 1
    have hD2 : 2 ≤ D := by dsimp only [D, m]; omega
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < m
    let B : Finset (Fin n) := Finset.univ \ A
    have hA_card : A.card = m := by
      have hbij : A.card = (Finset.range m).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
      simpa using hbij
    have hB_card : B.card = n - m := by
      dsimp only [B]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA_card]
    have hB_le_m : B.card ≤ m := by rw [hB_card]; dsimp only [m]; omega
    let SA : MvPolynomial (Fin n) F := subsetSumPoly F A
    let SB : MvPolynomial (Fin n) F := subsetSumPoly F B
    have hSA_deg : polyDeg SA ≤ 1 := polyDeg_subsetSumPoly_le F A
    have hSB_deg : polyDeg SB ≤ 1 := polyDeg_subsetSumPoly_le F B
    have hCkSA_deg : polyDeg (MvPolynomial.C k - SA) ≤ 1 := by
      have h1 := polyDeg_sub_le' (MvPolynomial.C k : MvPolynomial (Fin n) F) SA
      have hC : polyDeg (MvPolynomial.C k : MvPolynomial (Fin n) F) = 0 :=
        MvPolynomial.totalDegree_C k
      omega
    have hder_f : DerivableInDeg (knapsackLinSys F n k) D (Polynomial.aeval SA (fallPoly F (A.card + 1))) :=
      derivableInDeg_subsetSum_annihilator (knapsackLinSys F n k) A D hD2 (by omega)
    have hder_hB : DerivableInDeg (knapsackLinSys F n k) D (Polynomial.aeval SB (fallPoly F (B.card + 1))) :=
      derivableInDeg_subsetSum_annihilator (knapsackLinSys F n k) B D hD2 (by omega)
    have hder_lin : DerivableInDeg (knapsackLinSys F n k) D (SB - (MvPolynomial.C k - SA)) := by
      have hax_eq : SB - (MvPolynomial.C k - SA) = knapsackLinPoly F n k := by
        dsimp only [SB, SA, subsetSumPoly, knapsackLinPoly, knapsackSumPoly, B]
        have hpart := Finset.sum_sdiff (Finset.subset_univ A)
          (f := fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) F))
        rw [sub_sub_eq_add_sub, hpart]
      rw [hax_eq]
      refine derivableInDeg_axiom (j := 0) (by simp [knapsackLinSys]) ?_
      exact le_trans (polyDeg_knapsackLinPoly_le F n k) (by omega)
    have hder_sub := derivableInDeg_aeval_sub hSB_deg hCkSA_deg hder_lin
      (fallPoly F (B.card + 1)) (le_trans (natDegree_fallPoly_le F (B.card + 1)) (by omega))
    let g : Polynomial F := (fallPoly F (B.card + 1)).comp (Polynomial.C k - Polynomial.X)
    have hder_g : DerivableInDeg (knapsackLinSys F n k) D (Polynomial.aeval SA g) := by
      have hsub_eq : Polynomial.aeval SA g =
          Polynomial.aeval SB (fallPoly F (B.card + 1)) -
            (Polynomial.aeval SB (fallPoly F (B.card + 1)) -
              Polynomial.aeval (MvPolynomial.C k - SA) (fallPoly F (B.card + 1))) := by
        dsimp only [g]
        rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
        change Polynomial.aeval (MvPolynomial.C k - SA) (fallPoly F (B.card + 1)) = _
        ring
      rw [hsub_eq]
      exact derivableInDeg_sub hder_hB hder_sub
    have hf_deg : (fallPoly F (A.card + 1)).natDegree ≤ D :=
      le_trans (natDegree_fallPoly_le F (A.card + 1)) (by omega)
    have hg_deg : g.natDegree ≤ D := by
      dsimp only [g]
      have h1 := Polynomial.natDegree_comp_le (p := fallPoly F (B.card + 1))
        (q := Polynomial.C k - Polynomial.X)
      have h2 : (Polynomial.C k - Polynomial.X : Polynomial F).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        refine le_trans (Polynomial.natDegree_add_le (Polynomial.C k) (-Polynomial.X)) ?_
        simp
      have h3 := natDegree_fallPoly_le F (B.card + 1)
      have h4 : (fallPoly F (B.card + 1)).natDegree *
          (Polynomial.C k - Polynomial.X : Polynomial F).natDegree ≤ (B.card + 1) * 1 :=
        Nat.mul_le_mul h3 h2
      omega
    have hder_gcd : DerivableInDeg (knapsackLinSys F n k) D
        (Polynomial.aeval SA (EuclideanDomain.gcd (fallPoly F (A.card + 1)) g)) :=
      derivableInDeg_aeval_gcd hSA_deg (fallPoly F (A.card + 1)).natDegree
        (fallPoly F (A.card + 1)) g le_rfl hf_deg hg_deg hder_f hder_g
    have hcop : IsCoprime (fallPoly F (A.card + 1)) g :=
      isCoprime_fallPoly_shifted (by rw [hA_card, hB_card]; omega) hk
    have hunit : IsUnit (EuclideanDomain.gcd (fallPoly F (A.card + 1)) g) := by
      rcases hcop with ⟨u, v, huv⟩
      have hd1 : EuclideanDomain.gcd (fallPoly F (A.card + 1)) g ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) u)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) v)
      exact isUnit_of_dvd_one hd1
    rcases Polynomial.isUnit_iff.mp hunit with ⟨u, hu_unit, hu_eq⟩
    have hu_ne : u ≠ 0 := hu_unit.ne_zero
    have hder_one : DerivableInDeg (knapsackLinSys F n k) D 1 := by
      rw [← hu_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hder_gcd
      have hsc := derivableInDeg_smul u⁻¹ hder_gcd
      have heq : u⁻¹ • (MvPolynomial.C u : MvPolynomial (Fin n) F) = 1 := by
        rw [MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hu_ne, map_one]
      rwa [heq] at hsc
    simpa [hn0, D, m] using pcProof_of_derivableInDeg_one hder_one

/-- Lifting any `PCProof F (knapsackLinSys F n k)` into `PCProof F (knapsackPolySys F n k)`
preserving degree identically (since `knapsackLinPoly F n k` sits at index `0` of both). -/
theorem knapsackLinSys_to_knapsackPolySys {F : Type} [CommRing F] {n : Nat} {k : F}
    (π : PCProof F (knapsackLinSys F n k)) :
    ∃ π' : PCProof F (knapsackPolySys F n k), π'.deg ≤ π.deg := by
  let mapStep : PCStep F n → PCStep F n
    | .axiomStep 0 => .axiomStep 0
    | .axiomStep (_ + 1) => .lincomb 0 0 0 0
    | .boolStep i => .boolStep i
    | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
    | .mulVar i v => .mulVar i v
  have hlines : ∀ (steps : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      pcLinesAux (knapsackPolySys F n k) acc (steps.map mapStep) =
        pcLinesAux (knapsackLinSys F n k) acc steps := by
    intro steps
    induction steps with
    | nil => intro acc; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, pcLinesAux]
        have hev : pcEvalStep (knapsackPolySys F n k) acc (mapStep s) =
            pcEvalStep (knapsackLinSys F n k) acc s := by
          cases s with
          | axiomStep j =>
              cases j with
              | zero => rfl
              | succ m =>
                  simp [mapStep, pcEvalStep, knapsackLinSys]
          | boolStep i => rfl
          | lincomb a i₁ b i₂ => rfl
          | mulVar i v => rfl
        rw [hev]
        exact ih _
  refine ⟨⟨π.steps.map mapStep, ?_⟩, ?_⟩
  · change (pcLinesAux (knapsackPolySys F n k) [] (π.steps.map mapStep)).getLast? = some 1
    rw [hlines]
    exact π.last_one
  · dsimp only [PCProof.deg, pcLines]
    rw [hlines]

/-- **Impagliazzo–Pudlák–Sgall Exact `⌈n / 2⌉ + 1` `PC_F` Degree Upper Bound for
`knapsackPolySys F n k` (`ips_knapsack_pc_degree_ub`):**
over EVERY field `[Field F]` and every `k : F` with `KnapsackUnsatParam F n k`, there exists
`π : PCProof F (knapsackPolySys F n k)` of degree `≤ (n + 1) / 2 + 1` (`= 0` when `n = 0`). -/
theorem ips_knapsack_pc_degree_ub {F : Type} [Field F] (n : Nat) (k : F)
    (hk : KnapsackUnsatParam F n k) :
    ∃ π : PCProof F (knapsackPolySys F n k), π.deg ≤ if n = 0 then 0 else (n + 1) / 2 + 1 := by
  obtain ⟨π₀, hdeg₀⟩ := ips_knapsack_pc_degree_ub_linSys n k hk
  obtain ⟨π, hdeg⟩ := knapsackLinSys_to_knapsackPolySys π₀
  exact ⟨π, le_trans hdeg hdeg₀⟩

/-! ## Section 5: Exact Degree Pinning, Field Instantiations, & `CP` Contrast -/

/-- **Exact `⌈n / 2⌉ + 1` `PC_F` Degree Characterization for Knapsack
(`ips_knapsack_pc_exact_degree`):**
for every `n ≥ 1`, field `[Field F]` with `KnapsackCharCondition F n`, and `k : F` with
`KnapsackUnsatParam F n k`:
1. Every `PCProof F (knapsackPolySys F n k)` and every `PCProof F (knapsackPCRPolySys F n k)`
   has degree `≥ (n + 1) / 2 + 1` (`= ⌈n / 2⌉ + 1`).
2. There exists `π : PCProof F (knapsackPolySys F n k)` achieving degree exactly `(n + 1) / 2 + 1`. -/
theorem ips_knapsack_pc_exact_degree {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n) (hk : KnapsackUnsatParam F n k) :
    (∀ π : PCProof F (knapsackPolySys F n k), (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∀ π : PCProof F (knapsackPCRPolySys F n k), (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∃ π : PCProof F (knapsackPolySys F n k), π.deg = (n + 1) / 2 + 1) := by
  refine ⟨fun π => ips_knapsack_pc_degree_lb hn hchar π,
    fun π => ips_knapsack_pcr_degree_lb hn hchar π, ?_⟩
  obtain ⟨π, hub⟩ := ips_knapsack_pc_degree_ub n k hk
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at hub
  have hlb := ips_knapsack_pc_degree_lb hn hchar π
  exact ⟨π, le_antisymm hub hlb⟩

/-- Concrete `[CharZero F]` instantiation at `k = n + 1`: exact minimum `PC_F` degree is
`(n + 1) / 2 + 1` for every `n ≥ 1`. -/
theorem ips_knapsack_charZero_succ_exact_degree (F : Type) [Field F] [CharZero F]
    {n : Nat} (hn : 1 ≤ n) :
    (∀ π : PCProof F (knapsackPolySys F n ((n + 1 : Nat) : F)), (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∀ π : PCProof F (knapsackPCRPolySys F n ((n + 1 : Nat) : F)), (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∃ π : PCProof F (knapsackPolySys F n ((n + 1 : Nat) : F)), π.deg = (n + 1) / 2 + 1) :=
  ips_knapsack_pc_exact_degree hn (knapsackCharCondition_charZero F n)
    (knapsackUnsatParam_charZero_succ F n)

/-- Concrete `ZMod p` instantiation for prime `p > n + 1` at `k = n + 1`: exact minimum
`PC_{ZMod p}` degree is `(n + 1) / 2 + 1` for every `n ≥ 1`. -/
theorem ips_knapsack_zmod_succ_exact_degree {p n : Nat} [Fact (Nat.Prime p)]
    (hn : 1 ≤ n) (hnp : n + 1 < p) :
    (∀ π : PCProof (ZMod p) (knapsackPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
      (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∀ π : PCProof (ZMod p) (knapsackPCRPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
      (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∃ π : PCProof (ZMod p) (knapsackPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
      π.deg = (n + 1) / 2 + 1) :=
  ips_knapsack_pc_exact_degree hn (knapsackCharCondition_zmod (by omega))
    (knapsackUnsatParam_zmod_succ hnp)

/-- **Sharp Contrast on Half-Integer Knapsack (`ips_knapsack_pc_vs_cp_contrast`):**
for every `n ≥ 1` and `r : Nat`:
1. Cutting Planes refutes the integer linear encoding `knapsackPolySystem n r` in `5` lines and
   Chvátal–Gomory rank `1`.
2. Polynomial Calculus (`PC_ℚ` and `PCR_ℚ`) requires exact degree `(n + 1) / 2 + 1` on
   `knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)` (with matching exact-degree refutation), while
   static Nullstellensatz (`AlgNSRefutation`) requires degree `≥ n + 1`. -/
theorem ips_knapsack_pc_vs_cp_contrast {n : Nat} (hn : 1 ≤ n) (r : Nat) :
    ((knapsackCPProof n r).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n r)) ∧
    (∀ π : PCProof ℚ (knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∀ π : PCProof ℚ (knapsackPCRPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), (n + 1) / 2 + 1 ≤ π.deg) ∧
    (∃ π : PCProof ℚ (knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), π.deg = (n + 1) / 2 + 1) ∧
    (∀ π : AlgNSRefutation ℚ (knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), n + 1 ≤ π.deg) := by
  have hcp := (cp_knapsack_one_division_linear_refutation n r).1
  have hex := ips_knapsack_pc_exact_degree hn (knapsackCharCondition_charZero ℚ n)
    (knapsackUnsatParam_charZero_half ℚ n r)
  exact ⟨hcp, hex.1, hex.2.1, hex.2.2,
    fun π => ips_knapsack_ns_degree_lb hn (knapsackCharCondition_charZero ℚ n) π⟩

end PNP.IPSKnapsackPCDegreeLowerBound
