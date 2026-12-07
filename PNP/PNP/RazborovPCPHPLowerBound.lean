/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonDanceReduction
import PNP.TC0FregeSimulations
import PNP.IdealProofSystemAndValiant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Arbitrary-Field Polynomial Calculus & Nullstellensatz Lower Bounds for PHP and FPHP

This module completes the graded pigeon-dance reduction operator `pigeonDanceReduce` over
arbitrary fields `[Field F]` and establishes unconditional `> n / 2` degree lower bounds,
exponential (`2^{Ω(n)}`) monomial-size lower bounds, and exponential `NS_F, PC_F ⊊_p IPS_LIN_F`
proof-complexity separations on the Pigeonhole Principle (`PHP_n^m`) and Functional Pigeonhole
Principle (`FPHP_n^m`).

## Main Results

1. **Graded Complement & Pseudo-Reduction Operator (`pigeonDanceReduce`)**:
   - Graded ideal intersection theorem `M_space_inf_W_space` (`M_r ∩ W_{r-1} = M_{r-1}` for
     `2 * r ≤ n`) and soundness invariant `one_not_mem_M_space`.
   - `F`-linear pseudo-reduction operator `pigeonDanceReduce F m n d` preserving `1`, bounding
     total degree by `d`, annihilating all Boolean, collision, functionality, and pigeon axioms,
     and satisfying `pigeonDanceReduce d (X v * g) = pigeonDanceReduce d (X v * pigeonDanceReduce d g)`
     whenever `g.totalDegree < d`.
2. **Arbitrary-Field Degree Lower Bounds (`pc_fphp_degree_lower_bound`, `ns_fphp_degree_lower_bound`)**:
   - Every Nullstellensatz, Polynomial Calculus, and Polynomial Calculus with Resolution proof
     of `FPHP_n^m` (`n ≥ 1`, any `m`) or `PHP_n^m` over ANY `[Field F]` requires degree `> n / 2`.
3. **Exponential Monomial-Size Lower Bounds (`pc_php_exponential_monomial_size_lower_bound`)**:
   - Every `PC`/`PCR`/`NS` proof of `FPHP_n^{n+1}` (`PHP_n^{n+1}`) over any `[Field F]`
     requires `2^{Ω(n)}` monomials via partial-matching restriction and degree reduction.
4. **Unconditional `NS_F, PC_F ⊊_p IPS_LIN_F` Separations (`ips_lin_exponentially_beats_ns_and_pc_on_php`)**:
   - Over every `[Field F]` (including `Rat`, `ZMod 2`, and arbitrary characteristic), `IPS_LIN_F`
     polynomially simulates `NS_F` and `PC_F` while refuting `PHP_n^{n+1}` and `FPHP_n^{n+1}`
     in polynomial size `512 * (n + 2)^6`, establishing `NS_F, PC_F ⊊_p IPS_LIN_F` and bridging
     to `CP` / `TC⁰`-Frege.

## References and Provenance

This formalization draws inspiration from:
- `cslib-frontier` (`Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`,
  `Logics/Propositional/Algebraic/Nullstellensatz/*`, and
  `Logics/Propositional/Algebraic/PolynomialCalculus/*`),
- Søren Riis (`SR123/degree-profiles-linear-bounds`),
- `open-goat/pequalnp-proofs` (`L109`),
- Beame, Impagliazzo, Krajíček, Pitassi, and Pudlák (1996), *"Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs"*, Proc. LMS 73(1), 1–26,
- Razborov (1998), *"Lower bounds for the polynomial calculus"*, Computational Complexity 7, 291–324,
- Impagliazzo, Pudlák, and Sgall (1999), *"Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm"*, Computational Complexity 8, 127–144.
-/

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.PigeonDance
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem CPProof php_cuttingPlanes_poly_refutation)
open PNP.BussFregePHP (PSimulates exp_dominates_poly cnfSize cnfSize_phpCNF_le pkFregeSystem)
open PNP.TC0Frege (PKTRefutation tc0_frege_proves_php_poly_size frege_p_simulates_tc0_frege
  php_poly_of_p_simulates_tc0_frege)

namespace PNP.RazborovPCPHPLowerBound

/-! ## Section 1: Graded Ideal Intersection, Complement Chain, and `pigeonDanceReduce` -/

/-- Product of `mulAllJH Finset.univ i` over all pigeons `i ∈ T`. -/
noncomputable def mulAllSet {R : Type} [CommRing R] {m n : Nat} (T : Finset (Fin m)) :
    PartialInjPoly R m n →ₗ[R] PartialInjPoly R m n :=
  T.noncommProd (fun i => mulAllJH Finset.univ i)
    (fun i₁ _ i₂ _ _ => by
      change Commute (mulAllJH (R := R) Finset.univ i₁) (mulAllJH Finset.univ i₂)
      exact mulAllJH_comm Finset.univ i₁ i₂)

/-- `mulAllSet` on the empty finset acts as the identity. -/
@[simp] theorem mulAllSet_empty {R : Type} [CommRing R] {m n : Nat} (u : PartialInjPoly R m n) :
    mulAllSet (∅ : Finset (Fin m)) u = u := by
  unfold mulAllSet
  have h1 : (∅ : Finset (Fin m)).noncommProd
      (fun i => (mulAllJH (R := R) Finset.univ i : PartialInjPoly R m n →ₗ[R] PartialInjPoly R m n))
      (fun i₁ _ i₂ _ _ => mulAllJH_comm Finset.univ i₁ i₂) = 1 :=
    Finset.noncommProd_empty _ _
  rw [h1]
  rfl

/-- `mulAllSet` on `insert i T` applies `mulAllJH Finset.univ i` after `mulAllSet T`. -/
theorem mulAllSet_insert {R : Type} [CommRing R] {m n : Nat} {T : Finset (Fin m)} {i : Fin m}
    (hi : i ∉ T) (u : PartialInjPoly R m n) :
    mulAllSet (insert i T) u = mulAllJH Finset.univ i (mulAllSet T u) := by
  unfold mulAllSet
  have hcomm : (↑(insert i T) : Set (Fin m)).Pairwise
      (Function.onFun Commute fun p =>
        (mulAllJH (R := R) Finset.univ p : PartialInjPoly R m n →ₗ[R] PartialInjPoly R m n)) := by
    intro a _ b _ _; exact mulAllJH_comm Finset.univ a b
  rw [Finset.noncommProd_insert_of_notMem T i _ hcomm hi]
  rfl

/-- `mulVar i j` commutes with `mulAllSet T`. -/
theorem mulVar_mulAllSet_comm {R : Type} [CommRing R] {m n : Nat} (T : Finset (Fin m))
    (i : Fin m) (j : Fin n) (u : PartialInjPoly R m n) :
    mulVar i j (mulAllSet T u) = mulAllSet T (mulVar i j u) := by
  induction T using Finset.induction_on generalizing u with
  | empty => simp
  | insert p T hp ih =>
      rw [mulAllSet_insert hp, mulAllSet_insert hp]
      have h1 := LinearMap.congr_fun
        (mulVar_mulAllJH_comm (R := R) Finset.univ i j p) (mulAllSet T u)
      simpa [LinearMap.comp_apply] using h1.trans (congrArg (mulAllJH Finset.univ p) (ih u))

/-- Basis elements in `mulAllSet T (injBasis π)` have size `π.size + T.card` and domain `T ∪ π.dom`. -/
theorem mulAllSet_support_dom_and_size {R : Type} [CommRing R] {m n : Nat}
    (T : Finset (Fin m)) :
    ∀ (π : PartialInj m n), Disjoint T π.dom →
      ∀ σ ∈ (mulAllSet T (injBasis π : PartialInjPoly R m n)).support,
        σ.size = π.size + T.card ∧ σ.dom = T ∪ π.dom ∧
          ∀ p ∈ π.dom, σ.toFun p = π.toFun p := by
  induction T using Finset.induction_on with
  | empty =>
      intro π _ σ hσ
      rw [mulAllSet_empty, injBasis] at hσ
      have heq := Finsupp.support_single_subset hσ
      simp only [Finset.mem_singleton] at heq
      subst heq; simp
  | insert i T hi ih =>
      intro π hdisj σ hσ
      rw [Finset.disjoint_insert_left] at hdisj
      rw [mulAllSet_insert hi] at hσ
      have hex : ∃ τ ∈ (mulAllSet T (injBasis π : PartialInjPoly R m n)).support,
          ∃ j : Fin n, ∃ hc : τ.CompatPair i j, σ = τ.insertOrEq i j hc := by
        by_contra hnone; push Not at hnone
        apply (Finsupp.mem_support_iff.mp hσ)
        unfold mulAllJH
        simp only [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply']
        apply Finset.sum_eq_zero; intro j _
        by_contra hnz
        obtain ⟨τ, hτ, hc, rfl⟩ := mem_support_mulVar_exists (Finsupp.mem_support_iff.mpr hnz)
        exact hnone τ hτ j hc rfl
      obtain ⟨τ, hτ, j, hc, rfl⟩ := hex
      obtain ⟨hsz, hdom, hagree⟩ := ih π hdisj.2 τ hτ
      have hiτ : i ∉ τ.dom := by
        rw [hdom, Finset.mem_union]; rintro (h | h); exact hi h; exact hdisj.1 h
      have hτnone := toFun_eq_none_of_not_mem τ hiτ
      refine ⟨?_, ?_, ?_⟩
      · rw [PartialInj.size_insertOrEq_of_none τ i j hc hτnone, hsz, Finset.card_insert_of_notMem hi]
        omega
      · rw [PartialInj.dom_insertOrEq_of_none τ i j hc hτnone, hdom, Finset.insert_union]
      · intro p hp
        have hpi : p ≠ i := fun heq => hdisj.1 (heq ▸ hp)
        rw [PartialInj.insertOrEq_toFun_ne τ j hc hpi]
        exact hagree p hp

/-- Coefficient of any partial injection with domain `T` in `mulAllSet T (injBasis empty)` is `1`. -/
theorem mulAllSet_injBasis_coeff_eq_one {R : Type} [CommRing R] {m n : Nat}
    (T : Finset (Fin m)) (σ : PartialInj m n) (hdom : σ.dom = T) :
    (mulAllSet T (injBasis (PartialInj.empty m n) : PartialInjPoly R m n)) σ = 1 := by
  induction T using Finset.induction_on generalizing σ with
  | empty =>
      have hσ : σ = PartialInj.empty m n := by
        ext i
        cases hs : σ.toFun i with
        | none => simp [PartialInj.empty]
        | some j =>
            have hm : i ∈ σ.dom := (PartialInj.mem_dom_iff_exists σ i).mpr ⟨j, hs⟩
            rw [hdom] at hm; simp at hm
      subst hσ; simp [injBasis]
  | insert i T hi ih =>
      have hiσ : i ∈ σ.dom := hdom ▸ Finset.mem_insert_self i T
      obtain ⟨j₀, hj₀⟩ := (PartialInj.mem_dom_iff_exists σ i).mp hiσ
      let σ' := σ.erase i
      have hσ'dom : σ'.dom = T := by rw [PartialInj.dom_erase, hdom, Finset.erase_insert hi]
      have hsup : ∀ τ ∈ (mulAllSet T (injBasis (PartialInj.empty m n) : PartialInjPoly R m n)).support,
          i ∉ τ.dom := by
        intro τ hτ
        have hd := (mulAllSet_support_dom_and_size T (PartialInj.empty m n)
          (by simp [PartialInj.dom_empty]) τ hτ).2.1
        rw [hd, PartialInj.dom_empty, Finset.union_empty]
        exact hi
      rw [mulAllSet_insert hi]
      unfold mulAllJH
      simp only [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply']
      rw [Finset.sum_eq_single j₀]
      · rw [mulVar_apply_of_not_dom i j₀ _ hsup]
        simp only [hj₀, ↓reduceIte]
        exact ih σ' hσ'dom
      · intro j _ hjne
        rw [mulVar_apply_of_not_dom i j _ hsup]
        rw [hj₀]
        have hneq : some j₀ ≠ some j := fun h => hjne (Option.some.inj h).symm
        simp [hneq]
      · intro hn; exact False.elim (hn (Finset.mem_univ j₀))

/-- Sequential product of `mulVar i h` operators along a list of `(i, h)` pairs. -/
noncomputable def mulVarSeq {R : Type} [CommRing R] {m n : Nat} :
    List (Fin m × Fin n) → PartialInjPoly R m n →ₗ[R] PartialInjPoly R m n
  | [] => LinearMap.id
  | (i, h) :: ps => (mulVar i h).comp (mulVarSeq ps)

/-- Finset of pigeons occurring in a pair sequence. -/
def pairKeys {m n : Nat} : List (Fin m × Fin n) → Finset (Fin m)
  | [] => ∅
  | (i, _) :: ps => insert i (pairKeys ps)

/-- Finset of holes occurring in a pair sequence. -/
def pairVals {m n : Nat} : List (Fin m × Fin n) → Finset (Fin n)
  | [] => ∅
  | (_, h) :: ps => insert h (pairVals ps)

/-- Membership characterization for `pairKeys`. -/
theorem mem_pairKeys_iff {m n : Nat} (i : Fin m) :
    ∀ ps : List (Fin m × Fin n), i ∈ pairKeys ps ↔ ∃ x ∈ ps, i = x.1
  | [] => by simp [pairKeys]
  | x :: xs => by
      simp only [pairKeys, Finset.mem_insert, List.mem_cons, mem_pairKeys_iff i xs]
      constructor
      · rintro (rfl | ⟨y, hy, h⟩); exact ⟨x, Or.inl rfl, rfl⟩; exact ⟨y, Or.inr hy, h⟩
      · rintro ⟨y, rfl | hy, h⟩; exact Or.inl h; exact Or.inr ⟨y, hy, h⟩

/-- Membership characterization for `pairVals`. -/
theorem mem_pairVals_iff {m n : Nat} (h : Fin n) :
    ∀ ps : List (Fin m × Fin n), h ∈ pairVals ps ↔ ∃ x ∈ ps, h = x.2
  | [] => by simp [pairVals]
  | x :: xs => by
      simp only [pairVals, Finset.mem_insert, List.mem_cons, mem_pairVals_iff h xs]
      constructor
      · rintro (rfl | ⟨y, hy, h'⟩); exact ⟨x, Or.inl rfl, rfl⟩; exact ⟨y, Or.inr hy, h'⟩
      · rintro ⟨y, rfl | hy, h'⟩; exact Or.inl h'; exact Or.inr ⟨y, hy, h'⟩

/-- A pair sequence is valid over `(H, P)` when keys avoid `P`, values avoid `H`, and pairs are disjoint. -/
def ValidPairSeq {m n : Nat} (H : Finset (Fin n)) (P : Finset (Fin m)) :
    List (Fin m × Fin n) → Prop
  | [] => True
  | (i, h) :: ps =>
      i ∉ P ∧ h ∉ H ∧ (∀ x ∈ ps, i ≠ x.1 ∧ h ≠ x.2) ∧ ValidPairSeq H P ps

/-- Support properties of `mulVarSeq ps w` under a `ValidPairSeq H P ps`. -/
theorem mulVarSeq_support_prop {R : Type} [CommRing R] {m n : Nat}
    {H : Finset (Fin n)} {P : Finset (Fin m)} {w : PartialInjPoly R m n}
    (hw : ∀ σ ∈ w.support, σ.dom = P ∧ σ.ran ⊆ H) :
    ∀ {ps : List (Fin m × Fin n)}, ValidPairSeq H P ps →
      ∀ σ ∈ (mulVarSeq ps w : PartialInjPoly R m n).support,
        σ.dom = pairKeys ps ∪ P ∧ σ.ran ⊆ pairVals ps ∪ H ∧
          ∀ x ∈ ps, σ.toFun x.1 = some x.2
  | [], _, σ, hσ => by
      obtain ⟨h1, h2⟩ := hw σ hσ
      exact ⟨by simp [pairKeys, h1], by simp [pairVals, h2], fun x hx => by simp at hx⟩
  | (i, h) :: ps, ⟨hiP, hhH, hdisj, hrest⟩, σ, hσ => by
      rw [mulVarSeq, LinearMap.comp_apply] at hσ
      obtain ⟨τ, hτ, hc, rfl⟩ := mem_support_mulVar_exists hσ
      obtain ⟨hdom, hran, hfun⟩ := mulVarSeq_support_prop hw hrest τ hτ
      have hiτ : i ∉ τ.dom := by
        rw [hdom, Finset.mem_union, mem_pairKeys_iff]
        rintro (⟨x, hx, rfl⟩ | hm); exact (hdisj x hx).1 rfl; exact hiP hm
      have hτnone := toFun_eq_none_of_not_mem τ hiτ
      refine ⟨?_, ?_, ?_⟩
      · rw [PartialInj.dom_insertOrEq_of_none τ i h hc hτnone, hdom, pairKeys, Finset.insert_union]
      · rw [PartialInj.ran_insertOrEq, pairVals, Finset.insert_union]
        exact Finset.insert_subset_insert h hran
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact PartialInj.insertOrEq_toFun_self τ i h hc
        · have hxi : x.1 ≠ i := fun heq => (hdisj x hx').1 heq.symm
          rw [PartialInj.insertOrEq_toFun_ne τ h hc hxi]
          exact hfun x hx'

private theorem mulVarSeq_cube_peel (F : Type) [Field F] {m n : Nat}
    (xs : List (Fin m × Fin n × Fin n)) (hvalid : ValidCubeList Finset.univ xs) :
    ∀ (ps : List (Fin m × Fin n)), ValidPairSeq (cubeHoles xs) (cubePigeons xs) ps →
      ∀ (T : Finset (Fin m)) (π : PartialInj m n), Disjoint T π.dom →
        ((∃ x ∈ ps, x.1 ∉ T ∧ π.toFun x.1 ≠ some x.2) ∧
          dot (mulAllSet T (injBasis π : PartialInjPoly F m n)) (mulVarSeq ps (cubeVec xs)) = 0) ∨
        ((∀ x ∈ ps, x.1 ∈ T ∨ π.toFun x.1 = some x.2) ∧
          ∃ π' : PartialInj m n,
            Disjoint (T \ pairKeys ps) π'.dom ∧
            π'.size + (T \ pairKeys ps).card = π.size + T.card - ps.length ∧
            ((∀ x ∈ ps, x.1 ∈ T) → π' = π) ∧
            dot (mulAllSet T (injBasis π : PartialInjPoly F m n))
                (mulVarSeq ps (cubeVec xs)) =
              dot (mulAllSet (T \ pairKeys ps) (injBasis π')) (cubeVec xs))
  | [], _, T, π, hdisj => by
      right
      refine ⟨fun x hx => by simp at hx, π, by simpa [pairKeys] using hdisj,
        by simp [pairKeys], fun _ => rfl, by simp [mulVarSeq, pairKeys]⟩
  | (i, h) :: ps, ⟨hiP, hhH, hdisj, hrest⟩, T, π, hTdisj => by
      have hsup_ps : ∀ σ ∈ (mulVarSeq ps (cubeVec xs) : PartialInjPoly F m n).support,
          i ∉ σ.dom ∧ h ∉ σ.ran := by
        intro σ hσ
        obtain ⟨hdom, hran, _⟩ := mulVarSeq_support_prop
          (fun τ hτ => ⟨(cubeVec_support_prop (R := F) hvalid τ hτ).2.1,
            (cubeVec_support_prop (R := F) hvalid τ hτ).2.2⟩) hrest σ hσ
        refine ⟨?_, ?_⟩
        · rw [hdom, Finset.mem_union, mem_pairKeys_iff]
          rintro (⟨x, hx, rfl⟩ | hm); exact (hdisj x hx).1 rfl; exact hiP hm
        · intro hhr
          have hm := hran hhr
          rw [Finset.mem_union, mem_pairVals_iff] at hm
          rcases hm with ⟨x, hx, rfl⟩ | hm; exact (hdisj x hx).2 rfl; exact hhH hm
      have hi_notin_keys : i ∉ pairKeys ps := by
        rw [mem_pairKeys_iff]; rintro ⟨x, hx, rfl⟩; exact (hdisj x hx).1 rfl
      rw [mulVarSeq, LinearMap.comp_apply, dot_mulVar_eq_dot_shiftPair _ i h _ hsup_ps]
      by_cases hiT : i ∈ T
      · have hhiT : ¬ i ∈ T.erase i := Finset.notMem_erase i T
        have hdisj' : Disjoint (T.erase i) π.dom :=
          Finset.disjoint_of_subset_left (Finset.erase_subset i T) hTdisj
        have hshift : dot (shiftPair (mulAllSet T (injBasis π : PartialInjPoly F m n)) i h)
            (mulVarSeq ps (cubeVec xs)) =
            dot (mulAllSet (T.erase i) (injBasis π)) (mulVarSeq ps (cubeVec xs)) := by
          have hdiff : dot (shiftPair (mulAllSet T (injBasis π : PartialInjPoly F m n)) i h -
              mulAllSet (T.erase i) (injBasis π)) (mulVarSeq ps (cubeVec xs)) = 0 := by
            apply dot_eq_zero_of_disjoint
            intro σ
            by_cases hσ : σ ∈ (mulVarSeq ps (cubeVec xs) : PartialInjPoly F m n).support
            · left
              obtain ⟨hiσ, hhσ⟩ := hsup_ps σ hσ
              rw [Finsupp.sub_apply, sub_eq_zero, shiftPair_apply]
              split_ifs with hpa
              · have hcσ := σ.compatPair_of_not_mem hiσ hhσ
                have hTer : insert i (T.erase i) = T := Finset.insert_erase hiT
                conv_lhs => rw [← hTer, mulAllSet_insert hhiT]
                have hsup_u : ∀ τ ∈ (mulAllSet (T.erase i)
                    (injBasis π : PartialInjPoly F m n)).support, i ∉ τ.dom := by
                  intro τ hτ
                  have hd := (mulAllSet_support_dom_and_size (T.erase i) π hdisj' τ hτ).2.1
                  rw [hd, Finset.mem_union]
                  rintro (hm | hm)
                  · exact hhiT hm
                  · exact (Finset.disjoint_left.mp hTdisj hiT) hm
                unfold mulAllJH
                simp only [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply']
                rw [Finset.sum_eq_single h]
                · rw [mulVar_apply_of_not_dom i h _ hsup_u]
                  simp only [PartialInj.insertOrEq_toFun_self, ↓reduceIte,
                    erase_insertOrEq_self σ hiσ hcσ]
                · intro j _ hjne
                  rw [mulVar_apply_of_not_dom i j _ hsup_u]
                  rw [PartialInj.insertOrEq_toFun_self]
                  have hneq : some h ≠ some j := fun heq => hjne (Option.some.inj heq).symm
                  simp [hneq]
                · intro hn; exact False.elim (hn (Finset.mem_univ h))
              · exact False.elim (hpa ⟨hiσ, hhσ⟩)
            · right; exact Finsupp.notMem_support_iff.mp hσ
          rw [dot_sub_left, sub_eq_zero] at hdiff
          exact hdiff
        rw [hshift]
        rcases mulVarSeq_cube_peel F xs hvalid ps hrest (T.erase i) π hdisj' with
          ⟨⟨x, hx, hxnot, hxne⟩, hz⟩ | ⟨hall, π', hπ'd, hπ'sz, hpi_eq, heq⟩
        · left
          refine ⟨⟨x, List.mem_cons_of_mem _ hx, fun h' => hxnot (Finset.mem_erase.mpr ⟨?_, h'⟩),
            hxne⟩, hz⟩
          rintro rfl; exact (hdisj x hx).1 rfl
        · right
          have hsub_sdiff : T \ pairKeys ((i, h) :: ps) = T.erase i \ pairKeys ps := by
            ext q; simp only [Finset.mem_sdiff, Finset.mem_erase, pairKeys, Finset.mem_insert]
            tauto
          refine ⟨?_, π', ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inl hiT
            · rcases hall x hx' with h1 | h2
              · exact Or.inl (Finset.erase_subset _ _ h1)
              · exact Or.inr h2
          · rw [hsub_sdiff]; exact hπ'd
          · have hcT : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one hiT
            rw [hsub_sdiff, List.length_cons]
            omega
          · intro h_all
            apply hpi_eq
            intro x hx
            have hxT := h_all x (List.mem_cons_of_mem _ hx)
            exact Finset.mem_erase.mpr ⟨fun heq' => (hdisj x hx).1 heq'.symm, hxT⟩
          · rw [hsub_sdiff]; exact heq
      · by_cases hπi : π.toFun i = some h
        · have hdisj_tau : Disjoint T (π.erase i).dom :=
            Finset.disjoint_of_subset_right
              (by rw [PartialInj.dom_erase]; exact Finset.erase_subset _ _) hTdisj
          have hshift : dot (shiftPair (mulAllSet T (injBasis π : PartialInjPoly F m n)) i h)
              (mulVarSeq ps (cubeVec xs)) =
              dot (mulAllSet T (injBasis (π.erase i))) (mulVarSeq ps (cubeVec xs)) := by
            have hdiff : dot (shiftPair (mulAllSet T (injBasis π : PartialInjPoly F m n)) i h -
                mulAllSet T (injBasis (π.erase i))) (mulVarSeq ps (cubeVec xs)) = 0 := by
              apply dot_eq_zero_of_disjoint
              intro σ
              by_cases hσ : σ ∈ (mulVarSeq ps (cubeVec xs) : PartialInjPoly F m n).support
              · left
                obtain ⟨hiσ, hhσ⟩ := hsup_ps σ hσ
                rw [Finsupp.sub_apply, sub_eq_zero, shiftPair_apply]
                split_ifs with hpa
                · have hcσ := σ.compatPair_of_not_mem hiσ hhσ
                  have hπinj : (injBasis π : PartialInjPoly F m n) =
                      mulVar i h (injBasis (π.erase i)) := by
                    rw [mulVar_injBasis]
                    have hc₁ := PartialInj.compatPair_erase π hπi
                    simp only [hc₁, ↓reduceDIte, PartialInj.insertOrEq_erase π hπi]
                  rw [hπinj, ← mulVar_mulAllSet_comm T i h (injBasis (π.erase i))]
                  have hsup_u : ∀ τ ∈ (mulAllSet T
                      (injBasis (π.erase i) : PartialInjPoly F m n)).support, i ∉ τ.dom := by
                    intro τ hτ
                    have hd := (mulAllSet_support_dom_and_size T (π.erase i) hdisj_tau τ hτ).2.1
                    rw [hd, Finset.mem_union]
                    rintro (hm | hm)
                    · exact hiT hm
                    · rw [PartialInj.dom_erase] at hm; exact (Finset.mem_erase.mp hm).1 rfl
                  rw [mulVar_apply_of_not_dom i h _ hsup_u]
                  simp only [PartialInj.insertOrEq_toFun_self, ↓reduceIte,
                    erase_insertOrEq_self σ hiσ hcσ]
                · exact False.elim (hpa ⟨hiσ, hhσ⟩)
              · right; exact Finsupp.notMem_support_iff.mp hσ
            rw [dot_sub_left, sub_eq_zero] at hdiff
            exact hdiff
          rw [hshift]
          rcases mulVarSeq_cube_peel F xs hvalid ps hrest T (π.erase i) hdisj_tau with
            ⟨⟨x, hx, hxnot, hxne⟩, hz⟩ | ⟨hall, π', hπ'd, hπ'sz, _, heq⟩
          · left
            refine ⟨⟨x, List.mem_cons_of_mem _ hx, hxnot, ?_⟩, hz⟩
            have hxi : x.1 ≠ i := fun h' => (hdisj x hx).1 h'.symm
            simpa [PartialInj.erase_toFun_ne π hxi] using hxne
          · right
            have hsub_sdiff : T \ pairKeys ((i, h) :: ps) = T \ pairKeys ps := by
              ext q; simp only [Finset.mem_sdiff, pairKeys, Finset.mem_insert]
              exact ⟨fun ⟨hq, hn⟩ => ⟨hq, fun h' => hn (Or.inr h')⟩,
                fun ⟨hq, hn⟩ => ⟨hq, by rintro (rfl | h'); exact hiT hq; exact hn h'⟩⟩
            refine ⟨?_, π', ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inr hπi
              · rcases hall x hx' with h1 | h2
                · exact Or.inl h1
                · have hxi : x.1 ≠ i := fun h' => (hdisj x hx').1 h'.symm
                  exact Or.inr (by simpa [PartialInj.erase_toFun_ne π hxi] using h2)
            · rw [hsub_sdiff]; exact hπ'd
            · have hsz₁ : (π.erase i).size + 1 = π.size := PartialInj.size_erase_of_some π hπi
              rw [hsub_sdiff, List.length_cons]
              omega
            · intro h_all
              exact False.elim (hiT (h_all (i, h) (List.mem_cons_self ..)))
            · rw [hsub_sdiff]; exact heq
        · left
          refine ⟨⟨(i, h), List.mem_cons_self .., hiT, hπi⟩, ?_⟩
          apply dot_eq_zero_of_disjoint
          intro σ
          by_cases hσ : σ ∈ (mulVarSeq ps (cubeVec xs) : PartialInjPoly F m n).support
          · left
            obtain ⟨hiσ, hhσ⟩ := hsup_ps σ hσ
            rw [shiftPair_apply]
            split_ifs with hpa
            · by_contra hnz
              have hcσ := σ.compatPair_of_not_mem hiσ hhσ
              have hagree := (mulAllSet_support_dom_and_size T π hTdisj
                (σ.insertOrEq i h hcσ) (Finsupp.mem_support_iff.mpr hnz)).2.2
              by_cases hiπ : i ∈ π.dom
              · have := hagree i hiπ
                rw [PartialInj.insertOrEq_toFun_self] at this
                exact hπi this.symm
              · have hi_out : i ∉ T ∪ π.dom := fun h => by
                  rw [Finset.mem_union] at h; rcases h with h | h; exact hiT h; exact hiπ h
                have hd := (mulAllSet_support_dom_and_size T π hTdisj
                  (σ.insertOrEq i h hcσ) (Finsupp.mem_support_iff.mpr hnz)).2.1
                apply hi_out
                rw [← hd]
                exact (PartialInj.mem_dom_iff_exists _ i).mpr
                  ⟨h, PartialInj.insertOrEq_toFun_self σ i h hcσ⟩
            · exact False.elim (hpa ⟨hiσ, hhσ⟩)
          · right; exact Finsupp.notMem_support_iff.mp hσ

/-- Existence of a valid pair sequence of length `T₀.card` avoiding `(H, P)` when `T₀.card + H.card ≤ n`. -/
theorem exists_validPairSeq {m n : Nat} (H : Finset (Fin n)) (P T₀ : Finset (Fin m))
    (hdisj : Disjoint T₀ P) (hcard : T₀.card + H.card ≤ n) :
    ∃ ps : List (Fin m × Fin n),
      ValidPairSeq H P ps ∧ pairKeys ps = T₀ ∧ ps.length = T₀.card := by
  induction T₀ using Finset.induction_on with
  | empty => exact ⟨[], trivial, by simp [pairKeys], by simp⟩
  | insert i T hi ih =>
      rw [Finset.disjoint_insert_left] at hdisj
      have hcard' : T.card + H.card ≤ n := by
        rw [Finset.card_insert_of_notMem hi] at hcard; omega
      obtain ⟨ps, hvalid, hkeys, hlen⟩ := ih hdisj.2 hcard'
      have hex_h : ∃ h : Fin n, h ∉ pairVals ps ∪ H := by
        have hpv : (pairVals ps).card ≤ ps.length := by
          clear hvalid hkeys hlen hcard hcard' hi hdisj
          induction ps with
          | nil => simp [pairVals]
          | cons y ys ihys =>
              simp only [pairVals, List.length_cons]
              exact Nat.le_trans (Finset.card_insert_le y.2 (pairVals ys)) (Nat.add_le_add_right ihys 1)
        have hu : (Finset.univ : Finset (Fin n)).card = n := by simp
        have hlt : (pairVals ps ∪ H).card < (Finset.univ : Finset (Fin n)).card := by
          have hun := Finset.card_union_le (pairVals ps) H
          rw [Finset.card_insert_of_notMem hi] at hcard
          omega
        have hpos : 0 < (Finset.univ \ (pairVals ps ∪ H)).card := by
          have hsub := Finset.card_sdiff_add_card_inter Finset.univ (pairVals ps ∪ H)
          have hinter : (Finset.univ ∩ (pairVals ps ∪ H)).card ≤ (pairVals ps ∪ H).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_sdiff] at hh
        exact ⟨h, hh.2⟩
      obtain ⟨h, hh⟩ := hex_h
      rw [Finset.mem_union] at hh
      have hhH : h ∉ H := fun h' => hh (Or.inr h')
      have hhps : h ∉ pairVals ps := fun h' => hh (Or.inl h')
      have hdisj_ps : ∀ x ∈ ps, i ≠ x.1 ∧ h ≠ x.2 := by
        intro x hx
        refine ⟨?_, ?_⟩
        · intro h'; subst h'; apply hi; rw [← hkeys, mem_pairKeys_iff]; exact ⟨x, hx, rfl⟩
        · intro h'; subst h'; apply hhps; rw [mem_pairVals_iff]; exact ⟨x, hx, rfl⟩
      refine ⟨(i, h) :: ps, ⟨hdisj.1, hhH, hdisj_ps, hvalid⟩, ?_, ?_⟩
      · simp [pairKeys, hkeys]
      · rw [List.length_cons, hlen, Finset.card_insert_of_notMem hi]

/-- Dual-kernel orthogonality: `∑_{T : |T|=k} mulAllSet T (f T) = 0` places each `f T₀` in `N_space s`. -/
theorem dual_kernel_orthog_cubes (F : Type) [Field F] {m n s k r : Nat}
    (hsk : s + k = r) (hk : 1 ≤ k) (hr : 2 * r ≤ n)
    (f : Finset (Fin m) → PartialInjPoly F m n)
    (hf_supp : ∀ T : Finset (Fin m), T.card = k →
      ∀ π ∈ (f T).support, π.size = s ∧ Disjoint T π.dom)
    (hsum_zero : (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
      (fun T => mulAllSet T (f T)) = 0) :
    ∀ T₀ : Finset (Fin m), T₀.card = k → f T₀ ∈ N_space F m n s Finset.univ := by
  intro T₀ hT₀
  have hs_card : 2 * s ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  apply dual_cubes_mem_N F Finset.univ hs_card (f T₀)
  · intro π hπ; exact ⟨(hf_supp T₀ hT₀ π hπ).1, Finset.subset_univ _⟩
  · intro xs hvalid hlen
    by_cases hdisj : Disjoint T₀ (cubePigeons xs)
    · have hcard : T₀.card + (cubeHoles xs).card ≤ n := by
        have hch := card_cubeHoles_le xs; omega
      obtain ⟨ps, hps_valid, hps_keys, hps_len⟩ :=
        exists_validPairSeq (cubeHoles xs) (cubePigeons xs) T₀ hdisj hcard
      have hdot0 : dot ((Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
          (fun T => mulAllSet T (f T))) (mulVarSeq ps (cubeVec xs)) = 0 := by
        rw [hsum_zero, dot_zero_left]
      rw [dot_sum_left] at hdot0
      have hT₀_term : dot (mulAllSet T₀ (f T₀)) (mulVarSeq ps (cubeVec xs)) =
          dot (f T₀) (cubeVec xs) := by
        have hf_sum := eq_sum_injBasis (f T₀)
        conv_lhs => rw [hf_sum, map_sum, dot_sum_left]
        conv_rhs => rw [hf_sum, dot_sum_left]
        apply Finset.sum_congr rfl
        intro π hπ
        rw [map_smul, dot_smul_left, dot_smul_left]
        congr 1
        rcases mulVarSeq_cube_peel F xs hvalid ps hps_valid T₀ π (hf_supp T₀ hT₀ π hπ).2 with
          ⟨⟨x, hx, hxnot, _⟩, _⟩ | ⟨_, π', _, _, hpi_eq, heq⟩
        · exfalso; apply hxnot
          rw [← hps_keys, mem_pairKeys_iff]; exact ⟨x, hx, rfl⟩
        · have hπ'eq := hpi_eq (fun x hx => by rw [← hps_keys, mem_pairKeys_iff]; exact ⟨x, hx, rfl⟩)
          rw [heq, hps_keys, Finset.sdiff_self, hπ'eq, mulAllSet_empty]
      have hother_zero : ∀ T : Finset (Fin m), T.card = k → T ≠ T₀ →
          dot (mulAllSet T (f T)) (mulVarSeq ps (cubeVec xs)) = 0 := by
        intro T hT hne
        rw [eq_sum_injBasis (f T), map_sum, dot_sum_left]
        apply Finset.sum_eq_zero
        intro π hπ
        rw [map_smul, dot_smul_left]
        suffices hz : dot (mulAllSet T (injBasis π : PartialInjPoly F m n))
            (mulVarSeq ps (cubeVec xs)) = 0 by rw [hz, mul_zero]
        rcases mulVarSeq_cube_peel F xs hvalid ps hps_valid T π (hf_supp T hT π hπ).2 with
          ⟨_, hz⟩ | ⟨_, π', hπ'd, hπ'sz, _, heq⟩
        · exact hz
        · rw [heq]
          have hne_sdiff : (T \ pairKeys ps).Nonempty := by
            rw [hps_keys]
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hne (Finset.eq_of_subset_of_card_le hemp (by rw [hT, hT₀]))
          obtain ⟨p₀, hp₀⟩ := hne_sdiff
          let T' := (T \ pairKeys ps).erase p₀
          have hp₀_not : p₀ ∉ T' := Finset.notMem_erase p₀ _
          have hT'_ins : insert p₀ T' = T \ pairKeys ps := Finset.insert_erase hp₀
          rw [← hT'_ins, mulAllSet_insert hp₀_not]
          have hN : mulAllJH Finset.univ p₀ (mulAllSet T' (injBasis π' : PartialInjPoly F m n)) ∈
              N_space F m n s Finset.univ := by
            let u := mulAllSet T' (injBasis π' : PartialInjPoly F m n)
            change mulAllJH Finset.univ p₀ u ∈ N_space F m n s Finset.univ
            rw [eq_sum_injBasis u, map_sum]
            apply Submodule.sum_mem
            intro τ hτ
            rw [map_smul]
            apply Submodule.smul_mem
            have hdisjT' : Disjoint T' π'.dom :=
              Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hπ'd
            have hp_sup := mulAllSet_support_dom_and_size T' π' hdisjT' τ hτ
            have hp₀τ : p₀ ∉ τ.dom := by
              rw [hp_sup.2.1, Finset.mem_union]
              rintro (h | h)
              · exact hp₀_not h
              · exact (Finset.disjoint_left.mp hπ'd hp₀) h
            rw [← vExt_eq_mulAllJH Finset.univ τ hp₀τ]
            apply Submodule.subset_span
            have hT'card : T'.card + 1 = (T \ pairKeys ps).card :=
              Finset.card_erase_add_one hp₀
            have hπsz : π.size = s := (hf_supp T hT π hπ).1
            refine ⟨τ, p₀, ?_, Finset.subset_univ _, hp₀τ, rfl⟩
            dsimp [T'] at hp_sup hT'card ⊢
            omega
          exact dot_N_space_cubeVec_eq_zero F Finset.univ hN hvalid hlen
      rw [Finset.sum_eq_single T₀] at hdot0
      · rw [hT₀_term] at hdot0; exact hdot0
      · intro T hTm hne; rw [Finset.mem_filter] at hTm; exact hother_zero T hTm.2 hne
      · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩))
    · apply dot_eq_zero_of_disjoint
      intro σ
      by_cases hσ : σ ∈ (cubeVec xs : PartialInjPoly F m n).support
      · left
        have hdomσ := (cubeVec_support_prop (R := F) hvalid σ hσ).2.1
        by_contra hnz
        exact hdisj (by
          rw [Finset.disjoint_left]
          intro i hiT hiP
          rw [← hdomσ] at hiP
          exact (Finset.disjoint_left.mp (hf_supp T₀ hT₀ σ (Finsupp.mem_support_iff.mpr hnz)).2
            hiT) hiP)
      · right; exact Finsupp.notMem_support_iff.mp hσ


private noncomputable def restrictDisjointLM (F : Type) [Field F] {m n : Nat}
    (T : Finset (Fin m)) : PartialInjPoly F m n →ₗ[F] PartialInjPoly F m n where
  toFun u := u.sum fun π c => if Disjoint T π.dom then Finsupp.single π c else 0
  map_add' u₁ u₂ := by
    change (u₁ + u₂).sum _ = _
    rw [Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; split_ifs <;> simp [Finsupp.single_add]
  map_smul' a u := by
    change (a • u).sum _ = _
    rw [Finsupp.sum_smul_index', RingHom.id_apply, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun π _ => ?_
      split_ifs <;> simp [Finsupp.smul_single, smul_eq_mul]
    · intro _; simp

@[simp] private theorem restrictDisjointLM_apply (F : Type) [Field F] {m n : Nat}
    (T : Finset (Fin m)) (u : PartialInjPoly F m n) (π : PartialInj m n) :
    restrictDisjointLM F T u π = if Disjoint T π.dom then u π else 0 := by
  change (u.sum fun σ c => if Disjoint T σ.dom then Finsupp.single σ c else 0) π = _
  rw [Finsupp.sum, Finset.sum_apply']
  by_cases hπ : π ∈ u.support
  · rw [Finset.sum_eq_single π]
    · split_ifs <;> simp
    · intro σ _ hne; split_ifs <;> simp [hne]
    · intro hn; exact False.elim (hn hπ)
  · have hu0 : u π = 0 := Finsupp.notMem_support_iff.mp hπ
    have hz : (u.support.sum fun σ => (if Disjoint T σ.dom then Finsupp.single σ (u σ) else 0) π) = 0 := by
      apply Finset.sum_eq_zero; intro σ hσ
      have hne : σ ≠ π := fun h => hπ (h ▸ hσ)
      split_ifs <;> simp [hne]
    rw [hz, hu0]; split_ifs <;> rfl

private theorem decomposeN_disjoint (F : Type) [Field F] {m n s : Nat}
    (T : Finset (Fin m)) (u : PartialInjPoly F m n)
    (huN : u ∈ N_space F m n (s + 1) Finset.univ)
    (huDisj : ∀ π ∈ u.support, Disjoint T π.dom) :
    ∃ h : Fin m → PartialInjPoly F m n,
      (∀ q, (q ∉ T → ∀ π ∈ (h q).support, π.size = s ∧ Disjoint (insert q T) π.dom) ∧
        (q ∈ T → h q = 0)) ∧
      u = Finset.univ.sum fun q => mulAllJH Finset.univ q (h q) := by
  let S_T : Set (PartialInjPoly F m n) := { v |
    ∃ (π : PartialInj m n) (q : Fin m),
      π.size = s ∧ q ∉ π.dom ∧ q ∉ T ∧ Disjoint T π.dom ∧ v = vExt Finset.univ π q }
  have hu_eq : restrictDisjointLM F T u = u := by
    ext σ; rw [restrictDisjointLM_apply]
    split_ifs with h
    · rfl
    · symm; by_contra hnz; exact h (huDisj σ (Finsupp.mem_support_iff.mpr hnz))
  have hmap : Submodule.map (restrictDisjointLM F T) (N_space F m n (s + 1) Finset.univ) ≤
      Submodule.span F S_T := by
    rw [N_space, Submodule.map_span_le]
    rintro _ ⟨π, q, hsz, _, hq, rfl⟩
    have hπs : π.size = s := by omega
    by_cases hcond : q ∉ T ∧ Disjoint T π.dom
    · have hfix : restrictDisjointLM F T (vExt Finset.univ π q : PartialInjPoly F m n) =
          vExt Finset.univ π q := by
        ext σ; rw [restrictDisjointLM_apply]
        split_ifs with hd
        · rfl
        · symm; by_contra hnz
          have hsub := vExt_support_subset Finset.univ π hq (Finset.subset_univ _) hnz
          exact hd (hsub.2.2.1 ▸ Finset.disjoint_insert_right.mpr ⟨hcond.1, hcond.2⟩)
      rw [hfix]
      exact Submodule.subset_span ⟨π, q, hπs, hq, hcond.1, hcond.2, rfl⟩
    · have hzero : restrictDisjointLM F T (vExt Finset.univ π q : PartialInjPoly F m n) = 0 := by
        ext σ; rw [restrictDisjointLM_apply, Finsupp.zero_apply]
        split_ifs with hd
        · by_contra hnz
          have hsub := vExt_support_subset Finset.univ π hq (Finset.subset_univ _) hnz
          rw [hsub.2.2.1, Finset.disjoint_insert_right] at hd
          exact hcond hd
        · rfl
      rw [hzero]
      exact Submodule.zero_mem _
  have hu_sub : u ∈ Submodule.span F S_T := by
    rw [← hu_eq]; exact hmap (Submodule.mem_map_of_mem huN)
  clear huN huDisj hu_eq hmap
  induction hu_sub using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨π, q₀, hsz, hq₀, hq₀T, hTπ, rfl⟩ := hx
      refine ⟨fun q => if q = q₀ then injBasis π else 0, fun q => ⟨fun _ σ hσ => ?_, fun hqT => ?_⟩, ?_⟩
      · dsimp only at hσ
        split_ifs at hσ with heq
        · subst heq
          have heq' := Finsupp.support_single_subset hσ
          simp only [Finset.mem_singleton] at heq'; subst heq'
          exact ⟨hsz, Finset.disjoint_insert_left.mpr ⟨hq₀, hTπ⟩⟩
        · simp at hσ
      · dsimp only
        split_ifs with heq; exact False.elim (hq₀T (heq ▸ hqT)); rfl
      · rw [Finset.sum_eq_single q₀]
        · simp [vExt_eq_mulAllJH Finset.univ π hq₀]
        · intro q _ hne; simp [hne]
        · intro hn; exact False.elim (hn (Finset.mem_univ q₀))
  | zero => exact ⟨fun _ => 0, fun _ => ⟨fun _ _ h => by simp at h, fun _ => rfl⟩, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨hx, hxsup, hxeq⟩ := ihx
      obtain ⟨hy, hysup, hyeq⟩ := ihy
      refine ⟨fun q => hx q + hy q,
        fun q => ⟨fun hq π hπ => ?_, fun hq => by simp [(hxsup q).2 hq, (hysup q).2 hq]⟩, ?_⟩
      · rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_add hπ) with h1 | h2
        · exact (hxsup q).1 hq π h1
        · exact (hysup q).1 hq π h2
      · simp only [map_add, Finset.sum_add_distrib, ← hxeq, ← hyeq]
  | smul c x _ ihx =>
      obtain ⟨hx, hxsup, hxeq⟩ := ihx
      refine ⟨fun q => c • hx q, fun q => ⟨fun hq π hπ => ?_, fun hq => by simp [(hxsup q).2 hq]⟩, ?_⟩
      · have hπx : π ∈ (hx q).support := Finsupp.mem_support_iff.mpr fun hz =>
          (Finsupp.mem_support_iff.mp hπ) (by simp [hz])
        exact (hxsup q).1 hq π hπx
      · simp only [map_smul, ← Finset.smul_sum, ← hxeq]

private theorem sum_filter_card_succ_eq_sum_erase {m : Nat} {M : Type} [AddCommMonoid M]
    (k : Nat) (Φ : Finset (Fin m) → Fin m → M) :
    (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum
        (fun T' => T'.sum fun q => Φ (T'.erase q) q) =
      (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
        (fun T => (Finset.univ \ T).sum fun q => Φ T q) := by
  have hL : (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum
        (fun T' => T'.sum fun q => Φ (T'.erase q) q) =
      (Finset.univ : Finset (Fin m)).sum fun q =>
        (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1 ∧ q ∈ T').sum
          (fun T' => Φ (T'.erase q) q) := by
    have h1 : ∀ T' : Finset (Fin m), T'.sum (fun q => Φ (T'.erase q) q) =
        (Finset.univ : Finset (Fin m)).sum (fun q => if q ∈ T' then Φ (T'.erase q) q else 0) := by
      intro T'; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hR : (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
        (fun T => (Finset.univ \ T).sum fun q => Φ T q) =
      (Finset.univ : Finset (Fin m)).sum fun q =>
        (Finset.univ.filter fun T : Finset (Fin m) => T.card = k ∧ q ∉ T).sum
          (fun T => Φ T q) := by
    have h1 : ∀ T : Finset (Fin m), (Finset.univ \ T).sum (fun q => Φ T q) =
        (Finset.univ : Finset (Fin m)).sum (fun q => if q ∉ T then Φ T q else 0) := by
      intro T; rw [← Finset.sum_filter]
      congr 1; ext q; simp [Finset.mem_sdiff, Finset.mem_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro q _
  refine Finset.sum_bij (fun T' _ => T'.erase q) ?_ ?_ ?_ ?_
  · intro T' hT'
    rw [Finset.mem_filter] at hT' ⊢
    refine ⟨Finset.mem_univ _, ?_, Finset.notMem_erase q T'⟩
    have := Finset.card_erase_add_one hT'.2.2
    omega
  · intro T₁ h₁ T₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    have := congrArg (insert q) heq
    rwa [Finset.insert_erase h₁.2.2, Finset.insert_erase h₂.2.2] at this
  · intro T hT
    rw [Finset.mem_filter] at hT
    refine ⟨insert q T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self q T⟩,
      Finset.erase_insert hT.2.2⟩
    rw [Finset.card_insert_of_notMem hT.2.2, hT.2.1]
  · intro _ _; rfl

private theorem mulAllJH_mulAllSet_comm {R : Type} [CommRing R] {m n : Nat} (T : Finset (Fin m))
    (i : Fin m) (u : PartialInjPoly R m n) :
    mulAllJH Finset.univ i (mulAllSet T u) = mulAllSet T (mulAllJH Finset.univ i u) := by
  induction T using Finset.induction_on generalizing u with
  | empty => simp
  | insert p T hp ih =>
      rw [mulAllSet_insert hp, mulAllSet_insert hp]
      have h1 := LinearMap.congr_fun
        (mulAllJH_comm (R := R) Finset.univ i p) (mulAllSet T u)
      simpa [LinearMap.comp_apply] using h1.trans (congrArg (mulAllJH Finset.univ p) (ih u))

private theorem mulVarSeq_injBasis_empty_nonempty {F : Type} [Field F] {m n : Nat} :
    ∀ {ps : List (Fin m × Fin n)}, ValidPairSeq ∅ ∅ ps →
      ∃ σ : PartialInj m n,
        (mulVarSeq ps (injBasis (PartialInj.empty m n) : PartialInjPoly F m n)) σ = 1 ∧
        σ.dom = pairKeys ps
  | [], _ => ⟨PartialInj.empty m n, by simp [mulVarSeq, injBasis], by simp [pairKeys]⟩
  | (i, h) :: ps, ⟨_, _, hdisj, hrest⟩ => by
      obtain ⟨τ, hτ1, hτdom⟩ := mulVarSeq_injBasis_empty_nonempty (F := F) hrest
      have hiτ : i ∉ τ.dom := by
        rw [hτdom, mem_pairKeys_iff]; rintro ⟨x, hx, rfl⟩; exact (hdisj x hx).1 rfl
      have hsup : ∀ π ∈ (mulVarSeq ps (injBasis (PartialInj.empty m n) : PartialInjPoly F m n)).support,
          i ∉ π.dom := by
        intro π hπ
        have hd := (mulVarSeq_support_prop
          (fun σ hσ => by
            have := Finsupp.support_single_subset hσ
            simp only [Finset.mem_singleton] at this; subst this; simp) hrest π hπ).1
        rw [hd, Finset.union_empty, mem_pairKeys_iff]
        rintro ⟨x, hx, rfl⟩; exact (hdisj x hx).1 rfl
      have hhτ : h ∉ τ.ran := by
        intro hhr
        let w0 : PartialInjPoly F m n := injBasis (PartialInj.empty m n)
        have hτsupp : τ ∈ (mulVarSeq ps w0).support :=
          Finsupp.mem_support_iff.mpr (by rw [hτ1]; exact one_ne_zero)
        have hran := (mulVarSeq_support_prop (R := F)
          (fun σ hσ => by
            have := Finsupp.support_single_subset hσ
            simp only [Finset.mem_singleton] at this; subst this; simp) hrest τ hτsupp).2.1 hhr
        rw [Finset.union_empty, mem_pairVals_iff] at hran
        rcases hran with ⟨x, hx, rfl⟩; exact (hdisj x hx).2 rfl
      have hc := τ.compatPair_of_not_mem hiτ hhτ
      have hτnone := toFun_eq_none_of_not_mem τ hiτ
      refine ⟨τ.insertOrEq i h hc, ?_, ?_⟩
      · rw [mulVarSeq, LinearMap.comp_apply, mulVar_apply_of_not_dom i h _ hsup,
          PartialInj.insertOrEq_toFun_self]
        simp only [↓reduceIte, erase_insertOrEq_self τ hiτ hc]
        exact hτ1
      · rw [PartialInj.dom_insertOrEq_of_none τ i h hc hτnone, hτdom, pairKeys]

private theorem dual_kernel_mem_M (F : Type) [Field F] {m n r : Nat} (hr : 2 * r ≤ n) :
    ∀ (s k : Nat), s + k = r → 1 ≤ k →
      ∀ (f : Finset (Fin m) → PartialInjPoly F m n),
        (∀ T : Finset (Fin m), T.card = k →
          ∀ π ∈ (f T).support, π.size = s ∧ Disjoint T π.dom) →
        (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
          (fun T => mulAllSet T (f T)) = 0 →
        (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum f ∈ M_space F m n s
  | 0, k, hsk, hk, f, hf_supp, hsum_zero => by
      have hf0 : ∀ T₀ : Finset (Fin m), T₀.card = k → f T₀ = 0 := by
        intro T₀ hT₀
        have hc : T₀.card + (∅ : Finset (Fin n)).card ≤ n := by simp; omega
        obtain ⟨ps, hps_v, hps_k, _⟩ := exists_validPairSeq ∅ ∅ T₀ (Finset.disjoint_empty_right T₀) hc
        obtain ⟨σ₀, _, hσ₀dom⟩ := mulVarSeq_injBasis_empty_nonempty (F := F) hps_v
        rw [hps_k] at hσ₀dom
        have hf_eq : ∀ T : Finset (Fin m), T.card = k →
            f T = f T (PartialInj.empty m n) • injBasis (PartialInj.empty m n) := by
          intro T hT
          conv_lhs => rw [eq_sum_injBasis (f T)]
          by_cases hemp : PartialInj.empty m n ∈ (f T).support
          · rw [Finset.sum_eq_single (PartialInj.empty m n)]
            · intro π hπ hne
              exfalso; apply hne
              have hsz := (hf_supp T hT π hπ).1
              apply PartialInj.ext; funext i
              cases hs : π.toFun i with
              | none => simp [PartialInj.empty]
              | some j =>
                  have hm := (PartialInj.mem_dom_iff_exists π i).mpr ⟨j, hs⟩
                  exact False.elim (Finset.card_ne_zero_of_mem hm hsz)
            · intro hn; exact False.elim (hn hemp)
          · have h0 : f T (PartialInj.empty m n) = 0 := Finsupp.notMem_support_iff.mp hemp
            rw [h0, zero_smul]
            apply Finset.sum_eq_zero; intro π hπ
            exfalso; apply hemp
            have hsz := (hf_supp T hT π hπ).1
            have hpeq : π = PartialInj.empty m n := by
              apply PartialInj.ext; funext i
              cases hs : π.toFun i with
              | none => simp [PartialInj.empty]
              | some j =>
                  have hm := (PartialInj.mem_dom_iff_exists π i).mpr ⟨j, hs⟩
                  exact False.elim (Finset.card_ne_zero_of_mem hm hsz)
            exact hpeq ▸ hπ
        have hval := congrArg (fun g : PartialInjPoly F m n => g σ₀) hsum_zero
        simp only [Finset.sum_apply', Finsupp.zero_apply] at hval
        rw [Finset.sum_eq_single T₀] at hval
        · rw [hf_eq T₀ hT₀, map_smul, Finsupp.smul_apply, smul_eq_mul,
            mulAllSet_injBasis_coeff_eq_one T₀ σ₀ hσ₀dom, mul_one] at hval
          rw [hf_eq T₀ hT₀, hval, zero_smul]
        · intro T hTm hne
          rw [Finset.mem_filter] at hTm
          rw [hf_eq T hTm.2, map_smul, Finsupp.smul_apply, smul_eq_mul]
          have h0 : (mulAllSet T (injBasis (PartialInj.empty m n) : PartialInjPoly F m n)) σ₀ = 0 := by
            by_contra hnz
            have hd := (mulAllSet_support_dom_and_size T (PartialInj.empty m n)
              (by simp [PartialInj.dom_empty]) σ₀ (Finsupp.mem_support_iff.mpr hnz)).2.1
            rw [PartialInj.dom_empty, Finset.union_empty, hσ₀dom] at hd
            exact hne hd.symm
          rw [h0, mul_zero]
        · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩))
      rw [Finset.sum_eq_zero]
      · exact Submodule.zero_mem _
      · intro T hTm; rw [Finset.mem_filter] at hTm; exact hf0 T hTm.2
  | s + 1, k, hsk, hk, f, hf_supp, hsum_zero => by
      have hN : ∀ T : Finset (Fin m), T.card = k → f T ∈ N_space F m n (s + 1) Finset.univ :=
        dual_kernel_orthog_cubes F hsk hk hr f hf_supp hsum_zero
      let decomp : ∀ T : Finset (Fin m), { h : Fin m → PartialInjPoly F m n //
          T.card = k →
            (∀ q, (q ∉ T → ∀ π ∈ (h q).support, π.size = s ∧ Disjoint (insert q T) π.dom) ∧
              (q ∈ T → h q = 0)) ∧
            f T = Finset.univ.sum fun q => mulAllJH Finset.univ q (h q) } := fun T =>
        if hT : T.card = k then
          let ex := decomposeN_disjoint F T (f T) (hN T hT)
            (fun π hπ => (hf_supp T hT π hπ).2)
          ⟨ex.choose, fun _ => ex.choose_spec⟩
        else ⟨fun _ => 0, fun h => False.elim (hT h)⟩
      let h : Finset (Fin m) → Fin m → PartialInjPoly F m n := fun T => (decomp T).1
      have hh_spec : ∀ T : Finset (Fin m), T.card = k →
          (∀ q, (q ∉ T → ∀ π ∈ (h T q).support, π.size = s ∧ Disjoint (insert q T) π.dom) ∧
            (q ∈ T → h T q = 0)) ∧
          f T = Finset.univ.sum fun q => mulAllJH Finset.univ q (h T q) := fun T hT =>
        (decomp T).2 hT
      let f' : Finset (Fin m) → PartialInjPoly F m n := fun T' => T'.sum fun q => h (T'.erase q) q
      have hf'_supp : ∀ T' : Finset (Fin m), T'.card = k + 1 →
          ∀ π ∈ (f' T').support, π.size = s ∧ Disjoint T' π.dom := by
        intro T' hT' π hπ
        have hex : ∃ q ∈ T', π ∈ (h (T'.erase q) q).support := by
          by_contra hnone; push Not at hnone
          apply (Finsupp.mem_support_iff.mp hπ)
          simp only [f', Finset.sum_apply']
          apply Finset.sum_eq_zero; intro q hq
          exact Finsupp.notMem_support_iff.mp (hnone q hq)
        obtain ⟨q, hq, hπq⟩ := hex
        have hT'er : (T'.erase q).card = k := by
          have := Finset.card_erase_add_one hq; omega
        have hqnot : q ∉ T'.erase q := Finset.notMem_erase q T'
        have hspec := (hh_spec (T'.erase q) hT'er).1 q |>.1 hqnot π hπq
        rw [Finset.insert_erase hq] at hspec
        exact hspec
      have hf'_sum_zero : (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum
          (fun T' => mulAllSet T' (f' T')) = 0 := by
        simp_rw [f', map_sum]
        have hswap := sum_filter_card_succ_eq_sum_erase k
          (fun T q => mulAllSet (insert q T) (h T q))
        have hL_eq : (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum
              (fun T' => T'.sum fun q => mulAllSet T' (h (T'.erase q) q)) =
            (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum
              (fun T' => T'.sum fun q => mulAllSet (insert q (T'.erase q)) (h (T'.erase q) q)) := by
          apply Finset.sum_congr rfl; intro T' _
          apply Finset.sum_congr rfl; intro q hq
          rw [Finset.insert_erase hq]
        rw [hL_eq, hswap]
        calc
          (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
              (fun T => (Finset.univ \ T).sum fun q => mulAllSet (insert q T) (h T q))
            = (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
                (fun T => mulAllSet T (Finset.univ.sum fun q => mulAllJH Finset.univ q (h T q))) := by
                apply Finset.sum_congr rfl; intro T hTm
                rw [Finset.mem_filter] at hTm
                have hsplit : Finset.univ.sum (fun q => mulAllJH Finset.univ q (h T q)) =
                    (Finset.univ \ T).sum (fun q => mulAllJH Finset.univ q (h T q)) := by
                  rw [← Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (Finset.subset_univ T)]
                  have hzt : T.sum (fun q => mulAllJH Finset.univ q (h T q)) = 0 := by
                    apply Finset.sum_eq_zero; intro q hq
                    rw [(hh_spec T hTm.2).1 q |>.2 hq, map_zero]
                  rw [hzt, add_zero]
                rw [hsplit, map_sum]
                apply Finset.sum_congr rfl; intro q hq
                rw [Finset.mem_sdiff] at hq
                rw [mulAllSet_insert hq.2, mulAllJH_mulAllSet_comm]
          _ = (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum
                (fun T => mulAllSet T (f T)) := by
                apply Finset.sum_congr rfl; intro T hTm
                rw [Finset.mem_filter] at hTm
                rw [← (hh_spec T hTm.2).2]
          _ = 0 := hsum_zero
      have ih_mem := dual_kernel_mem_M F hr s (k + 1) (by omega) (by omega) f' hf'_supp hf'_sum_zero
      have hdiff_mem :
          (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum f -
            (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum f' ∈
              M_space F m n (s + 1) := by
        have hswap := sum_filter_card_succ_eq_sum_erase k h
        change _ - (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum
          (fun T' => T'.sum fun q => h (T'.erase q) q) ∈ M_space F m n (s + 1)
        rw [hswap, ← Finset.sum_sub_distrib]
        apply Submodule.sum_mem; intro T hTm
        rw [Finset.mem_filter] at hTm
        rw [(hh_spec T hTm.2).2]
        have hsplit : Finset.univ.sum (fun q => mulAllJH Finset.univ q (h T q)) =
            (Finset.univ \ T).sum (fun q => mulAllJH Finset.univ q (h T q)) := by
          rw [← Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (Finset.subset_univ T)]
          have hzt : T.sum (fun q => mulAllJH Finset.univ q (h T q)) = 0 := by
            apply Finset.sum_eq_zero; intro q hq
            rw [(hh_spec T hTm.2).1 q |>.2 hq, map_zero]
          rw [hzt, add_zero]
        rw [hsplit, ← Finset.sum_sub_distrib]
        apply Submodule.sum_mem; intro q hq
        rw [Finset.mem_sdiff] at hq
        rw [eq_sum_injBasis (h T q), map_sum, ← Finset.sum_sub_distrib]
        apply Submodule.sum_mem; intro π hπ
        rw [map_smul, ← smul_sub]
        apply Submodule.smul_mem
        have hspec := (hh_spec T hTm.2).1 q |>.1 hq.2 π hπ
        have hqπ : q ∉ π.dom := (Finset.disjoint_left.mp hspec.2) (Finset.mem_insert_self q T)
        rw [← vExt_eq_mulAllJH Finset.univ π hqπ]
        have hneg : vExt Finset.univ π q - (injBasis π : PartialInjPoly F m n) =
            -(injBasis π - vExt Finset.univ π q) := by abel
        rw [hneg]
        exact (M_space F m n (s + 1)).neg_mem
          (Submodule.subset_span ⟨π, q, by omega, hqπ, rfl⟩)
      have hre : (Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum f =
          ((Finset.univ.filter fun T : Finset (Fin m) => T.card = k).sum f -
            (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum f') +
          (Finset.univ.filter fun T' : Finset (Fin m) => T'.card = k + 1).sum f' := by abel
      rw [hre]
      exact Submodule.add_mem _ hdiff_mem (M_space_mono F (Nat.le_succ s) ih_mem)

/-- Razborov's key intersection theorem (`M_r ∩ W_{r-1} = M_{r-1}`) for `1 ≤ r` and `2 * r ≤ n`. -/
theorem M_space_inf_W_space (F : Type) [Field F] {m n r : Nat} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n) :
    M_space F m n r ⊓ W_space F m n (r - 1) ≤ M_space F m n (r - 1) := by
  intro u hu
  rcases hu with ⟨huM, huW⟩
  have hdecomp : ∃ (u_low : PartialInjPoly F m n) (c : Fin m → PartialInjPoly F m n),
      u_low ∈ M_space F m n (r - 1) ∧
      (∀ q : Fin m, ∀ π ∈ (c q).support, π.size = r - 1 ∧ q ∉ π.dom) ∧
      u = u_low + (Finset.univ.sum fun q => c q - mulAllJH Finset.univ q (c q)) := by
    rw [M_space] at huM
    clear huW
    induction huM using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨π, q₀, hsz, hq₀, rfl⟩ := hx
        by_cases hle : π.size + 1 ≤ r - 1
        · refine ⟨injBasis π - vExt Finset.univ π q₀, fun _ => 0,
            Submodule.subset_span ⟨π, q₀, hle, hq₀, rfl⟩, fun _ _ h => by simp at h, by simp⟩
        · have hπsz : π.size = r - 1 := by omega
          refine ⟨0, fun q => if q = q₀ then injBasis π else 0, Submodule.zero_mem _, ?_, ?_⟩
          · intro q σ hσ
            dsimp only at hσ
            split_ifs at hσ with heq
            · subst heq
              have he := Finsupp.support_single_subset hσ
              simp only [Finset.mem_singleton] at he; subst he; exact ⟨hπsz, hq₀⟩
            · simp at hσ
          · rw [zero_add, Finset.sum_eq_single q₀]
            · simp [vExt_eq_mulAllJH Finset.univ π hq₀]
            · intro q _ hne; simp [hne]
            · intro hn; exact False.elim (hn (Finset.mem_univ q₀))
    | zero => exact ⟨0, fun _ => 0, Submodule.zero_mem _, fun _ _ h => by simp at h, by simp⟩
    | add x y _ _ ihx ihy =>
        obtain ⟨lx, cx, hlx, hcx, hx⟩ := ihx
        obtain ⟨ly, cy, hly, hcy, hy⟩ := ihy
        refine ⟨lx + ly, fun q => cx q + cy q, Submodule.add_mem _ hlx hly, ?_, ?_⟩
        · intro q π hπ
          rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_add hπ) with h1 | h2
          · exact hcx q π h1
          · exact hcy q π h2
        · have hsum : (Finset.univ.sum fun q =>
              (cx q + cy q) - mulAllJH Finset.univ q (cx q + cy q)) =
              (Finset.univ.sum fun q => cx q - mulAllJH Finset.univ q (cx q)) +
              (Finset.univ.sum fun q => cy q - mulAllJH Finset.univ q (cy q)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro q _
            rw [map_add]; abel
          rw [hx, hy, hsum]; abel
    | smul a x _ ihx =>
        obtain ⟨lx, cx, hlx, hcx, hx⟩ := ihx
        refine ⟨a • lx, fun q => a • cx q, Submodule.smul_mem _ a hlx, ?_, ?_⟩
        · intro q π hπ
          have hπx : π ∈ (cx q).support := Finsupp.mem_support_iff.mpr fun hz =>
            (Finsupp.mem_support_iff.mp hπ) (by rw [Finsupp.smul_apply, hz, smul_zero])
          exact hcx q π hπx
        · conv_lhs => rw [hx]
          simp_rw [map_smul, ← smul_sub, ← Finset.smul_sum, smul_add]
  obtain ⟨u_low, c, hu_low_M, hc_supp, hu_eq⟩ := hdecomp
  have hu_diff_W : u - u_low ∈ W_space F m n (r - 1) :=
    (W_space F m n (r - 1)).sub_mem huW (M_space_le_W_space F m n (r - 1) hu_low_M)
  have hmul_zero : Finset.univ.sum (fun q => mulAllJH Finset.univ q (c q)) = 0 := by
    ext σ
    rw [Finsupp.zero_apply]
    by_cases hσsz : σ.size = r
    · have hlow0 : (u - u_low) σ = 0 := by
        by_contra hnz
        have := hu_diff_W σ (Finsupp.mem_support_iff.mpr hnz)
        omega
      have hc0 : (Finset.univ.sum fun q => c q) σ = 0 := by
        by_contra hnz
        have hex : ∃ q : Fin m, σ ∈ (c q).support := by
          by_contra hnone; push Not at hnone; apply hnz
          simp only [Finset.sum_apply']
          apply Finset.sum_eq_zero; intro q _
          exact Finsupp.notMem_support_iff.mp (hnone q)
        obtain ⟨q, hq⟩ := hex
        have := (hc_supp q σ hq).1
        omega
      have hsub := congrArg (fun v : PartialInjPoly F m n => v σ)
        (show u - u_low = (Finset.univ.sum fun q => c q) -
          (Finset.univ.sum fun q => mulAllJH Finset.univ q (c q)) by
            rw [hu_eq, Finset.sum_sub_distrib]; abel)
      rw [hlow0, Finsupp.sub_apply, hc0, zero_sub, zero_eq_neg] at hsub
      exact hsub
    · simp only [Finset.sum_apply']
      apply Finset.sum_eq_zero; intro q _
      rw [eq_sum_injBasis (c q), map_sum, Finset.sum_apply']
      apply Finset.sum_eq_zero; intro π hπ
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← vExt_eq_mulAllJH Finset.univ π (hc_supp q π hπ).2]
      by_cases hnz : (vExt Finset.univ π q : PartialInjPoly F m n) σ = 0
      · rw [hnz, mul_zero]
      · exfalso; apply hσsz
        have hsub := vExt_support_subset Finset.univ π (hc_supp q π hπ).2 (Finset.subset_univ _) hnz
        rw [hsub.1, (hc_supp q π hπ).1]; omega
  let f : Finset (Fin m) → PartialInjPoly F m n := fun T =>
    if hT : T.card = 1 then c (Finset.card_eq_one.mp hT).choose else 0
  have hf_singleton : ∀ q : Fin m, f {q} = c q := by
    intro q
    have hcard1 : ({q} : Finset (Fin m)).card = 1 := Finset.card_singleton q
    simp only [f, hcard1, ↓reduceDIte]
    have hspec := (Finset.card_eq_one.mp hcard1).choose_spec
    exact congrArg c (Finset.singleton_injective hspec).symm
  have hf_supp : ∀ T : Finset (Fin m), T.card = 1 →
      ∀ π ∈ (f T).support, π.size = r - 1 ∧ Disjoint T π.dom := by
    intro T hT π hπ
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hT
    rw [hf_singleton q] at hπ
    have hs := hc_supp q π hπ
    exact ⟨hs.1, Finset.disjoint_singleton_left.mpr hs.2⟩
  have hf_sum_zero : (Finset.univ.filter fun T : Finset (Fin m) => T.card = 1).sum
      (fun T => mulAllSet T (f T)) = 0 := by
    have hbij : (Finset.univ.filter fun T : Finset (Fin m) => T.card = 1).sum
          (fun T => mulAllSet T (f T)) =
        (Finset.univ : Finset (Fin m)).sum (fun q => mulAllJH Finset.univ q (c q)) := by
      refine Finset.sum_bij (fun T hT => (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T₁ h₁ T₂ h₂ heq
        have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp h₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp h₂).2).choose_spec
        rw [h1, h2, heq]
      · intro q _
        refine ⟨{q}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton q⟩, ?_⟩
        have hq := (Finset.card_eq_one.mp (Finset.card_singleton q)).choose_spec
        exact Finset.mem_singleton.mp (hq ▸ Finset.mem_singleton_self _) |>.symm
      · intro T hT
        have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose_spec
        set q := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose
        conv_lhs => rw [hspec, hf_singleton q]
        rw [show ({q} : Finset (Fin m)) = insert q ∅ from rfl,
          mulAllSet_insert (Finset.notMem_empty q)]
        simp
    rw [hbij, hmul_zero]
  have hsum_mem := dual_kernel_mem_M F hr (r - 1) 1 (by omega) le_rfl f hf_supp hf_sum_zero
  have hsum_eq : (Finset.univ.filter fun T : Finset (Fin m) => T.card = 1).sum f =
      Finset.univ.sum c := by
    refine Finset.sum_bij (fun T hT => (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro T₁ h₁ T₂ h₂ heq
      have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp h₁).2).choose_spec
      have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp h₂).2).choose_spec
      rw [h1, h2, heq]
    · intro q _
      refine ⟨{q}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton q⟩, ?_⟩
      have hq := (Finset.card_eq_one.mp (Finset.card_singleton q)).choose_spec
      exact Finset.mem_singleton.mp (hq ▸ Finset.mem_singleton_self _) |>.symm
    · intro T hT
      have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose_spec
      conv_lhs => rw [hspec]
      exact hf_singleton _
  rw [hsum_eq] at hsum_mem
  have hu_re : u = u_low + (Finset.univ.sum c) := by
    rw [hu_eq, Finset.sum_sub_distrib, hmul_zero, sub_zero]
  rw [hu_re]
  exact Submodule.add_mem _ hu_low_M hsum_mem

/-- Soundness invariant: `injBasis (PartialInj.empty m n) ∉ M_space F m n d` when `2 * d ≤ n`. -/
theorem one_not_mem_M_space (F : Type) [Field F] {m n d : Nat} (hd : 2 * d ≤ n) :
    (injBasis (PartialInj.empty m n) : PartialInjPoly F m n) ∉ M_space F m n d := by
  induction d with
  | zero =>
      rw [M_space_zero, Submodule.mem_bot]
      intro h0
      have h1 := congrArg (fun v : PartialInjPoly F m n => v (PartialInj.empty m n)) h0
      simp [injBasis] at h1
  | succ d ih =>
      intro hmem
      have hW : (injBasis (PartialInj.empty m n) : PartialInjPoly F m n) ∈ W_space F m n d :=
        injBasis_mem_W_space F (by simp [PartialInj.size])
      exact ih (by omega) (M_space_inf_W_space F (Nat.succ_pos d) hd ⟨hmem, hW⟩)

private noncomputable def submoduleCompl {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (p : Submodule K V) : Submodule K V :=
  (Submodule.exists_isCompl p).choose

private theorem submoduleCompl_isCompl {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (p : Submodule K V) : IsCompl p (submoduleCompl p) :=
  (Submodule.exists_isCompl p).choose_spec

/-- Graded complement chain `compSpace F m n k ≤ W_space F m n k` satisfying
`M_space F m n k ⊕ compSpace F m n k = W_space F m n k` whenever `2 * k ≤ n`. -/
noncomputable def compSpace (F : Type) [Field F] (m n : Nat) :
    Nat → Submodule F (PartialInjPoly F m n)
  | 0 => W_space F m n 0
  | k + 1 =>
      if _ : 2 * (k + 1) ≤ n then
        let K := compSpace F m n k
        let W := W_space F m n (k + 1)
        let M := M_space F m n (k + 1)
        let sub : Submodule F W := (M ⊔ K).comap W.subtype
        K ⊔ Submodule.map W.subtype (submoduleCompl (K := F) (V := ↥W) sub)
      else compSpace F m n k

/-- Every graded complement subspace `compSpace F m n k` lies inside `W_space F m n k`. -/
theorem compSpace_le_W_space (F : Type) [Field F] (m n k : Nat) :
    compSpace F m n k ≤ W_space F m n k := by
  induction k with
  | zero => simp [compSpace]
  | succ k ih =>
      dsimp only [compSpace]
      split_ifs with h
      · refine sup_le (le_trans ih (W_space_mono F (Nat.le_succ k))) ?_
        rintro x ⟨y, _, rfl⟩
        exact y.property
      · exact le_trans ih (W_space_mono F (Nat.le_succ k))

private theorem compSpace_le_succ (F : Type) [Field F] (m n k : Nat) :
    compSpace F m n k ≤ compSpace F m n (k + 1) := by
  dsimp only [compSpace]
  split_ifs
  · exact le_sup_left
  · exact le_rfl

/-- The graded complement chain `compSpace` is monotone in `k`. -/
theorem compSpace_mono (F : Type) [Field F] {m n k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    compSpace F m n k₁ ≤ compSpace F m n k₂ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (compSpace_le_succ F m n _)

private theorem compSpace_split_in_W (F : Type) [Field F] (m n : Nat) :
    ∀ k : Nat, 2 * k ≤ n →
      M_space F m n k ⊔ compSpace F m n k = W_space F m n k ∧
      M_space F m n k ⊓ compSpace F m n k = ⊥
  | 0, _ => by simp [M_space_zero, compSpace]
  | k + 1, hk => by
      obtain ⟨ih_sup, ih_inf⟩ := compSpace_split_in_W F m n k (by omega)
      have hcomp_eq : compSpace F m n (k + 1) =
          compSpace F m n k ⊔
            Submodule.map (W_space F m n (k + 1)).subtype
              (submoduleCompl (K := F) (V := ↥(W_space F m n (k + 1)))
                ((M_space F m n (k + 1) ⊔ compSpace F m n k).comap
                  (W_space F m n (k + 1)).subtype)) := by
        dsimp only [compSpace]
        split_ifs
        rfl
      set K := compSpace F m n k
      set W := W_space F m n (k + 1)
      set M := M_space F m n (k + 1)
      set sub : Submodule F W := (M ⊔ K).comap W.subtype
      set comp := submoduleCompl (K := F) (V := ↥W) sub
      have hcompl : IsCompl sub comp := submoduleCompl_isCompl (K := F) (V := ↥W) sub
      rw [hcomp_eq]
      constructor
      · apply le_antisymm
        · refine sup_le (M_space_le_W_space F m n (k + 1)) ?_
          rw [← hcomp_eq]
          exact compSpace_le_W_space F m n (k + 1)
        · intro x hx
          have htop : (⟨x, hx⟩ : W) ∈ sub ⊔ comp := hcompl.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
          have hx_eq : x = a.val + b.val := congrArg Subtype.val hab.symm
          rw [hx_eq]
          have haMK : a.val ∈ M ⊔ K := ha
          have hbC : b.val ∈ comp.map W.subtype := ⟨b, hb, rfl⟩
          rw [← sup_assoc]
          exact Submodule.add_mem _ (Submodule.mem_sup_left haMK) (Submodule.mem_sup_right hbC)
      · rw [eq_bot_iff]
        intro x hx
        rcases hx with ⟨hxM, hxKC⟩
        rcases Submodule.mem_sup.mp hxKC with ⟨y, hyK, c, hc, hyc⟩
        have hcMK : c ∈ M ⊔ K := by
          have hsub_eq : c = x - y := by rw [← hyc]; abel
          rw [hsub_eq]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxM) (Submodule.mem_sup_right hyK)
        rcases hc with ⟨b, hbcomp, hbc⟩
        have hbsub : b ∈ sub := by
          change W.subtype b ∈ M ⊔ K
          rw [hbc]
          exact hcMK
        have hb0 : b = 0 := by
          rw [← Submodule.mem_bot (R := F) (M := W), ← hcompl.inf_eq_bot]
          exact ⟨hbsub, hbcomp⟩
        have hc0 : c = 0 := by rw [← hbc, hb0]; rfl
        have hxy : x = y := by rw [← hyc, hc0, add_zero]
        have hxW_k : x ∈ W_space F m n k := hxy ▸ compSpace_le_W_space F m n k hyK
        have hxM_k : x ∈ M_space F m n k :=
          M_space_inf_W_space F (Nat.succ_pos k) hk ⟨hxM, hxW_k⟩
        have hbot : x ∈ M_space F m n k ⊓ K := ⟨hxM_k, hxy ▸ hyK⟩
        rw [ih_inf] at hbot
        exact hbot

/-- When `2 * k ≤ n`, `M_space F m n k ⊔ compSpace F m n k = W_space F m n k`. -/
theorem M_space_sup_compSpace_eq_W_space (F : Type) [Field F] {m n k : Nat} (hk : 2 * k ≤ n) :
    M_space F m n k ⊔ compSpace F m n k = W_space F m n k :=
  (compSpace_split_in_W F m n k hk).1

/-- When `2 * k ≤ n`, `M_space F m n k ⊓ compSpace F m n k = ⊥`. -/
theorem M_space_inf_compSpace_eq_bot (F : Type) [Field F] {m n k : Nat} (hk : 2 * k ≤ n) :
    M_space F m n k ⊓ compSpace F m n k = ⊥ :=
  (compSpace_split_in_W F m n k hk).2

private theorem compSpace_compl_bad_isCompl (F : Type) [Field F] {m n d : Nat} (hd : 2 * d ≤ n) :
    IsCompl (compSpace F m n d)
      (M_space F m n d ⊔ submoduleCompl (W_space F m n d)) := by
  set K := compSpace F m n d
  set M := M_space F m n d
  set W := W_space F m n d
  set V := submoduleCompl W
  have hWV : IsCompl W V := submoduleCompl_isCompl W
  have hsup : M ⊔ K = W := M_space_sup_compSpace_eq_W_space F hd
  have hinf : M ⊓ K = ⊥ := M_space_inf_compSpace_eq_bot F hd
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxK, hxMV⟩
    rcases Submodule.mem_sup.mp hxMV with ⟨m', hm', v, hv, hmv⟩
    have hxW : x ∈ W := compSpace_le_W_space F m n d hxK
    have hmW : m' ∈ W := M_space_le_W_space F m n d hm'
    have hvW : v ∈ W := by
      have hv_eq : v = x - m' := by rw [← hmv]; abel
      rw [hv_eq]
      exact W.sub_mem hxW hmW
    have hv0 : v = 0 := by
      rw [← Submodule.mem_bot (R := F) (M := PartialInjPoly F m n), ← hWV.inf_eq_bot]
      exact ⟨hvW, hv⟩
    have hxm : x = m' := by rw [← hmv, hv0, add_zero]
    have hxMK : x ∈ M ⊓ K := ⟨hxm ▸ hm', hxK⟩
    rw [hinf] at hxMK
    exact hxMK
  · rw [codisjoint_iff]
    calc K ⊔ (M ⊔ V) = (K ⊔ M) ⊔ V := by rw [sup_assoc]
      _ = (M ⊔ K) ⊔ V := by rw [sup_comm K M]
      _ = W ⊔ V := by rw [hsup]
      _ = ⊤ := hWV.sup_eq_top

/-- Razborov pigeon-dance projection `PartialInjPoly F m n →ₗ[F] PartialInjPoly F m n` onto
`compSpace F m n d` along `M_space F m n d ⊔ V_d` whenever `2 * d ≤ n`. -/
noncomputable def pigeonDanceReducePoly (F : Type) [Field F] (m n d : Nat) :
    PartialInjPoly F m n →ₗ[F] PartialInjPoly F m n :=
  if h : 2 * d ≤ n then
    (compSpace F m n d).projection
      (M_space F m n d ⊔ submoduleCompl (W_space F m n d))
      (compSpace_compl_bad_isCompl F h)
  else 0

/-- Output of `pigeonDanceReducePoly F m n d u` always lies in `compSpace F m n d`. -/
theorem pigeonDanceReducePoly_mem_compSpace (F : Type) [Field F] {m n d : Nat}
    (u : PartialInjPoly F m n) :
    pigeonDanceReducePoly F m n d u ∈ compSpace F m n d := by
  unfold pigeonDanceReducePoly
  split_ifs with h
  · exact Submodule.projection_apply_mem (compSpace_compl_bad_isCompl F h) u
  · exact Submodule.zero_mem _

/-- Output of `pigeonDanceReducePoly F m n d u` always lies in `W_space F m n d`. -/
theorem pigeonDanceReducePoly_mem_W (F : Type) [Field F] {m n d : Nat}
    (u : PartialInjPoly F m n) :
    pigeonDanceReducePoly F m n d u ∈ W_space F m n d :=
  compSpace_le_W_space F m n d (pigeonDanceReducePoly_mem_compSpace F u)

/-- `pigeonDanceReducePoly` fixes elements of `compSpace F m n d`. -/
theorem pigeonDanceReducePoly_eq_self_of_mem_compSpace (F : Type) [Field F] {m n d : Nat}
    (hd : 2 * d ≤ n) {u : PartialInjPoly F m n} (hu : u ∈ compSpace F m n d) :
    pigeonDanceReducePoly F m n d u = u := by
  simp only [pigeonDanceReducePoly, hd, ↓reduceDIte]
  exact Submodule.projection_apply_of_mem_left (compSpace_compl_bad_isCompl F hd) hu

/-- `pigeonDanceReducePoly` annihilates `M_space F m n d`. -/
theorem pigeonDanceReducePoly_eq_zero_of_mem_M (F : Type) [Field F] {m n d : Nat}
    (hd : 2 * d ≤ n) {u : PartialInjPoly F m n} (hu : u ∈ M_space F m n d) :
    pigeonDanceReducePoly F m n d u = 0 := by
  simp only [pigeonDanceReducePoly, hd, ↓reduceDIte]
  exact Submodule.projection_apply_of_mem_right
    (compSpace_compl_bad_isCompl F hd) (Submodule.mem_sup_left hu)

/-- For `k ≤ d` (`2 * d ≤ n`), any `u ∈ W_space F m n k` satisfies `u - R'_d u ∈ M_space F m n k`. -/
theorem sub_pigeonDanceReducePoly_mem_M (F : Type) [Field F] {m n k d : Nat}
    (hkd : k ≤ d) (hd : 2 * d ≤ n) {u : PartialInjPoly F m n} (hu : u ∈ W_space F m n k) :
    u - pigeonDanceReducePoly F m n d u ∈ M_space F m n k := by
  have hk : 2 * k ≤ n := by omega
  rw [← M_space_sup_compSpace_eq_W_space F hk] at hu
  rcases Submodule.mem_sup.mp hu with ⟨m', hm', c, hc, hmc⟩
  have hmc_eq : u = m' + c := hmc.symm
  have hm'_M : m' ∈ M_space F m n d := M_space_mono F hkd hm'
  have hc_K : c ∈ compSpace F m n d := compSpace_mono F hkd hc
  have hR : pigeonDanceReducePoly F m n d u = c := by
    rw [hmc_eq, map_add, pigeonDanceReducePoly_eq_zero_of_mem_M F hd hm'_M,
      pigeonDanceReducePoly_eq_self_of_mem_compSpace F hd hc_K, zero_add]
  have hsub : u - pigeonDanceReducePoly F m n d u = m' := by
    rw [hR, hmc_eq]; abel
  rw [hsub]
  exact hm'

/-- Full Razborov pseudo-reduction operator `R_d : MvPolynomial (Fin (m * n)) F →ₗ[F] ...`
lifting `pigeonDanceReducePoly` back via `liftToMv`. -/
noncomputable def pigeonDanceReduce (F : Type) [Field F] (m n d : Nat) :
    MvPolynomial (Fin (m * n)) F →ₗ[F] MvPolynomial (Fin (m * n)) F :=
  liftToMv.comp ((pigeonDanceReducePoly F m n d).comp toPartialInjPoly)

/-- `toPartialInjPoly` reverses `liftToMv` inside `pigeonDanceReduce`. -/
theorem toPartialInjPoly_pigeonDanceReduce (F : Type) [Field F] (m n d : Nat)
    (p : MvPolynomial (Fin (m * n)) F) :
    toPartialInjPoly (pigeonDanceReduce F m n d p) =
      pigeonDanceReducePoly F m n d (toPartialInjPoly p) := by
  simp [pigeonDanceReduce]

/-- `pigeonDanceReduce F m n d 1 = 1` for every `d` with `2 * d ≤ n`. -/
theorem pigeonDanceReduce_one (F : Type) [Field F] {m n d : Nat} (hd : 2 * d ≤ n) :
    pigeonDanceReduce F m n d 1 = 1 := by
  rw [pigeonDanceReduce, LinearMap.comp_apply, LinearMap.comp_apply, toPartialInjPoly_one]
  have hmem0 : (injBasis (PartialInj.empty m n) : PartialInjPoly F m n) ∈ compSpace F m n 0 := by
    rw [compSpace]
    exact injBasis_mem_W_space F (π := PartialInj.empty m n) (by simp [PartialInj.size])
  have hmemd : (injBasis (PartialInj.empty m n) : PartialInjPoly F m n) ∈ compSpace F m n d :=
    compSpace_mono F (Nat.zero_le d) hmem0
  rw [pigeonDanceReducePoly_eq_self_of_mem_compSpace F hd hmemd, liftToMv_injBasis]
  have hinj0 : injExp (PartialInj.empty m n) = 0 := by
    ext v
    have hinv := phpVarIdx_varPigeon_varHole v
    rw [← hinv, injExp_apply]
    simp [PartialInj.empty]
  rw [hinj0]
  rfl

/-- Output of `pigeonDanceReduce F m n d p` always has `totalDegree ≤ d`. -/
theorem pigeonDanceReduce_totalDegree_le (F : Type) [Field F] (m n d : Nat)
    (p : MvPolynomial (Fin (m * n)) F) :
    (pigeonDanceReduce F m n d p).totalDegree ≤ d := by
  apply totalDegree_liftToMv_le
  exact (mem_W_space_iff F _).mp (pigeonDanceReducePoly_mem_W F (toPartialInjPoly p))

/-- Closure of `pigeonDanceReduce` under low-degree variable multiplication: when `g.totalDegree < d`
and `2 * d ≤ n`, `R_d (X v * g) = R_d (X v * R_d g)`. -/
theorem pigeonDanceReduce_mul_X (F : Type) [Field F] {m n d : Nat} (hd : 2 * d ≤ n)
    (v : Fin (m * n)) {g : MvPolynomial (Fin (m * n)) F} (hg : g.totalDegree < d) :
    pigeonDanceReduce F m n d (MvPolynomial.X v * g) =
      pigeonDanceReduce F m n d (MvPolynomial.X v * pigeonDanceReduce F m n d g) := by
  have hd1 : 1 ≤ d := by omega
  have huW : (toPartialInjPoly g : PartialInjPoly F m n) ∈ W_space F m n (d - 1) := by
    intro π hπ
    have := toPartialInjPoly_size_le_totalDegree g π hπ
    omega
  have hdiff_M : (toPartialInjPoly g - pigeonDanceReducePoly F m n d (toPartialInjPoly g)) ∈
      M_space F m n (d - 1) :=
    sub_pigeonDanceReducePoly_mem_M F (Nat.sub_le d 1) hd huW
  have hmul_M : mulVar (varPigeon v) (varHole v)
      (toPartialInjPoly g - pigeonDanceReducePoly F m n d (toPartialInjPoly g)) ∈
      M_space F m n d := by
    have h := mulVar_mem_M_space F (varPigeon v) (varHole v) hdiff_M
    rwa [Nat.sub_add_cancel hd1] at h
  have hR_zero := pigeonDanceReducePoly_eq_zero_of_mem_M F hd hmul_M
  rw [map_sub, map_sub, sub_eq_zero] at hR_zero
  simp only [pigeonDanceReduce, LinearMap.comp_apply, toPartialInjPoly_X_var_mul,
    toPartialInjPoly_liftToMv]
  exact congrArg liftToMv hR_zero

/-- `pigeonDanceReduce` annihilates every Boolean axiom `X v ^ 2 - X v`. -/
theorem pigeonDanceReduce_boolAxiom (F : Type) [Field F] (m n d : Nat) (v : Fin (m * n)) :
    pigeonDanceReduce F m n d ((boolAxiomCircuit F v).toMvPoly) = 0 := by
  simp [pigeonDanceReduce, toPartialInjPoly_boolAxiom]

/-- `pigeonDanceReduce` annihilates every hole-collision axiom `X (i₁, j) * X (i₂, j)` (`i₁ ≠ i₂`). -/
theorem pigeonDanceReduce_fphpCol (F : Type) [Field F] (m n d : Nat)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j : Fin n) :
    pigeonDanceReduce F m n d ((fphpColCircuit F m n i₁ i₂ j).toMvPoly) = 0 := by
  simp [pigeonDanceReduce, toPartialInjPoly_fphpCol hne]

/-- `pigeonDanceReduce` annihilates every functionality axiom `X (i, j₁) * X (i, j₂)` (`j₁ ≠ j₂`). -/
theorem pigeonDanceReduce_fphpFunc (F : Type) [Field F] (m n d : Nat)
    (i : Fin m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    pigeonDanceReduce F m n d ((fphpFuncCircuit F m n i j₁ j₂).toMvPoly) = 0 := by
  simp [pigeonDanceReduce, toPartialInjPoly_fphpFunc i hne]

/-- `pigeonDanceReduce` annihilates every pigeon totality axiom `1 - ∑_j X (i, j)` for
`1 ≤ d` and `2 * d ≤ n`. -/
theorem pigeonDanceReduce_fphpPigeon (F : Type) [Field F] {m n d : Nat}
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ n) (i : Fin m) :
    pigeonDanceReduce F m n d ((fphpPigeonCircuit F m n i).toMvPoly) = 0 := by
  have hmem : (toPartialInjPoly ((fphpPigeonCircuit F m n i).toMvPoly) : PartialInjPoly F m n) ∈
      M_space F m n d := by
    rw [toPartialInjPoly_fphpPigeon]
    have hi_empty : i ∉ (PartialInj.empty m n).dom := by simp [PartialInj.dom_empty]
    have hvext := vExt_eq_mulAllJH (R := F) Finset.univ (PartialInj.empty m n) hi_empty
    unfold mulAllJH at hvext
    simp only [LinearMap.coe_sum, Finset.sum_apply] at hvext
    rw [← hvext]
    exact Submodule.subset_span ⟨PartialInj.empty m n, i, by simp [PartialInj.size, hd1],
      hi_empty, rfl⟩
  simp only [pigeonDanceReduce, LinearMap.comp_apply]
  rw [pigeonDanceReducePoly_eq_zero_of_mem_M F hd hmem, map_zero]

/-- `pigeonDanceReduce` annihilates every `fphpAxioms F m n` axiom when `1 ≤ d` and `2 * d ≤ n`. -/
theorem pigeonDanceReduce_fphpAxiom_zero (F : Type) [Field F] {m n d : Nat}
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ n) {C : AlgCircuit F (m * n)} (hC : C ∈ fphpAxioms F m n) :
    pigeonDanceReduce F m n d C.toMvPoly = 0 := by
  rcases List.mem_append.mp hC with h1 | hfunc
  · rcases List.mem_append.mp h1 with hpig | hcol
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpig
      exact pigeonDanceReduce_fphpPigeon F hd1 hd i
    · unfold fphpColBlock at hcol
      obtain ⟨i₁, _, hcol1⟩ := List.mem_flatMap.mp hcol
      obtain ⟨i₂, h2m, hcol2⟩ := List.mem_flatMap.mp hcol1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol2
      have hlt : i₁.val < i₂.val := by simpa using (List.mem_filter.mp h2m).2
      exact pigeonDanceReduce_fphpCol F m n d (fun heq => by subst heq; omega) j
  · unfold fphpFuncBlock at hfunc
    obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hfunc
    obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
    obtain ⟨j₂, h2m, rfl⟩ := List.mem_map.mp hf2
    have hlt : j₁.val < j₂.val := by simpa using (List.mem_filter.mp h2m).2
    exact pigeonDanceReduce_fphpFunc F m n d i (fun heq => by subst heq; omega)

private theorem toPartialInjPoly_prod_one_sub {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) :
    ∀ js : List (Fin n), js.Nodup →
      (toPartialInjPoly
        ((js.map fun j => 1 - MvPolynomial.X (phpVarIdx m n i j)).prod :
          MvPolynomial (Fin (m * n)) R) : PartialInjPoly R m n) =
        injBasis (PartialInj.empty m n) -
          (js.map fun j => mulVar (R := R) i j (injBasis (PartialInj.empty m n))).sum
  | [], _ => by simp
  | j :: js, hnodup => by
      have hnd := List.nodup_cons.mp hnodup
      have ih := toPartialInjPoly_prod_one_sub (R := R) i js hnd.2
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [sub_mul, one_mul, map_sub, toPartialInjPoly_X_mul, ih, map_sub]
      have hkill : mulVar (R := R) i j ((js.map fun j' =>
          mulVar (R := R) i j' (injBasis (PartialInj.empty m n))).sum) = 0 := by
        rw [map_list_sum, List.map_map]
        apply List.sum_eq_zero
        intro u hu
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hu
        have hne : j ≠ j' := fun heq => hnd.1 (heq ▸ hj')
        exact mulVar_func_zero (R := R) i hne (injBasis (PartialInj.empty m n))
      rw [hkill, sub_zero]
      abel

/-- `pigeonDanceReduce` annihilates every CNF axiom in `fphpCNFAxioms F m n` when `1 ≤ d` and `2 * d ≤ n`. -/
theorem pigeonDanceReduce_fphpCNFAxiom_zero (F : Type) [Field F] {m n d : Nat}
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ n) {C : AlgCircuit F (m * n)} (hC : C ∈ fphpCNFAxioms F m n) :
    pigeonDanceReduce F m n d C.toMvPoly = 0 := by
  unfold fphpCNFAxioms fphpCNFM phpCNFM cnfToPolySystem at hC
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hC
  rcases List.mem_append.mp hcl with hphp | hfunc
  · rcases List.mem_append.mp hphp with htot | hcol
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      have hto : (toPartialInjPoly
          ((clauseToCircuit F ((List.finRange n).map fun j =>
            (⟨phpVarIdx m n i j, true⟩ : Lit (m * n)))).toMvPoly) :
          PartialInjPoly F m n) =
          toPartialInjPoly ((fphpPigeonCircuit F m n i).toMvPoly) := by
        have hmv : (clauseToCircuit F ((List.finRange n).map fun j =>
            (⟨phpVarIdx m n i j, true⟩ : Lit (m * n)))).toMvPoly =
            ((List.finRange n).map fun j => 1 - MvPolynomial.X (phpVarIdx m n i j)).prod := by
          conv_lhs => unfold AlgCircuit.toMvPoly
          rw [evalHom_clauseToCircuit]
          simp [List.map_map, Function.comp_def]
        rw [hmv, toPartialInjPoly_prod_one_sub i (List.finRange n) (List.nodup_finRange n),
          toPartialInjPoly_fphpPigeon]
        have hsum_eq : ((List.finRange n).map fun j =>
            mulVar (R := F) i j (injBasis (PartialInj.empty m n))).sum =
            ∑ j : Fin n, mulVar (R := F) i j (injBasis (PartialInj.empty m n)) := by
          let s : Finset (Fin n) := ⟨↑(List.finRange n), List.nodup_finRange n⟩
          have hs : s = Finset.univ := by
            ext x
            change x ∈ (↑(List.finRange n) : Multiset (Fin n)) ↔ x ∈ Finset.univ
            simp
          rw [← hs, Finset.sum_eq_multiset_sum]
          rfl
        rw [hsum_eq]
      simp only [pigeonDanceReduce, LinearMap.comp_apply] at hto ⊢
      rw [hto]
      exact pigeonDanceReduce_fphpPigeon F hd1 hd i
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hcol
      obtain ⟨i₂, h2m, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      have hlt : i₁.val < i₂.val := by simpa using (List.mem_filter.mp h2m).2
      have hmv : (clauseToCircuit F [(⟨phpVarIdx m n i₁ j, false⟩ : Lit (m * n)),
          ⟨phpVarIdx m n i₂ j, false⟩]).toMvPoly =
          (fphpColCircuit F m n i₁ i₂ j).toMvPoly := by
        conv_lhs => unfold AlgCircuit.toMvPoly
        rw [evalHom_clauseToCircuit, toMvPoly_fphpColCircuit]
        simp
      rw [hmv]
      exact pigeonDanceReduce_fphpCol F m n d (fun heq => by subst heq; omega) j
  · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hfunc
    obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j₂, h2m, rfl⟩ := List.mem_map.mp h2
    have hlt : j₁.val < j₂.val := by simpa using (List.mem_filter.mp h2m).2
    have hmv : (clauseToCircuit F [(⟨phpVarIdx m n i j₁, false⟩ : Lit (m * n)),
        ⟨phpVarIdx m n i j₂, false⟩]).toMvPoly =
        (fphpFuncCircuit F m n i j₁ j₂).toMvPoly := by
      conv_lhs => unfold AlgCircuit.toMvPoly
      rw [evalHom_clauseToCircuit, toMvPoly_fphpFuncCircuit]
      simp
    rw [hmv]
    exact pigeonDanceReduce_fphpFunc F m n d i (fun heq => by subst heq; omega)

/-! ## Section 2: Arbitrary-Field `PC`, `PCR`, and `NS` Degree Lower Bounds (`deg > n / 2`) -/

private theorem totalDegree_one_sub_X_pos {F : Type} [Field F] {N : Nat} (v : Fin N) :
    1 ≤ (1 - MvPolynomial.X v : MvPolynomial (Fin N) F).totalDegree := by
  have hmem : Finsupp.single v 1 ∈ (1 - MvPolynomial.X v : MvPolynomial (Fin N) F).support := by
    have hcoeff : (1 - MvPolynomial.X v : MvPolynomial (Fin N) F).coeff (Finsupp.single v 1) =
        (-1 : F) := by
      have hneg : -(MvPolynomial.X v : MvPolynomial (Fin N) F) =
          MvPolynomial.monomial (Finsupp.single v 1) (-1) := by
        simp [MvPolynomial.X]
      rw [sub_eq_add_neg, hneg, DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) _,
        Finsupp.add_apply]
      have h0 : (0 : Fin N →₀ Nat) ≠ Finsupp.single v 1 :=
        (Finsupp.single_ne_zero.mpr (by decide)).symm
      change (1 : MvPolynomial (Fin N) F).coeff (Finsupp.single v 1) +
          (MvPolynomial.monomial (Finsupp.single v 1) (-1 : F)).coeff (Finsupp.single v 1) = -1
      rw [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
      simp [h0]
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact neg_ne_zero.mpr one_ne_zero
  have hle := MvPolynomial.le_totalDegree hmem
  simpa using hle

private theorem pc_reduce_valid_invariant (F : Type) [Field F] {m n d : Nat}
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ n) (axioms : List (AlgCircuit F (m * n)))
    (hax : ∀ C ∈ axioms, pigeonDanceReduce F m n d C.toMvPoly = 0) :
    ∀ (prev : List (SparsePoly F (m * n))) (ls : List (PCLine F (m * n))),
      (∀ p ∈ prev, (sparsePolyToMvPoly p).totalDegree ≤ d ∧
        pigeonDanceReduce F m n d (sparsePolyToMvPoly p) = 0) →
      (∀ l ∈ ls, (sparsePolyToMvPoly l.poly).totalDegree ≤ d) →
      PCValid axioms prev ls →
      ∀ l ∈ ls, pigeonDanceReduce F m n d (sparsePolyToMvPoly l.poly) = 0
  | _, [], _, _, _, l, hl => nomatch hl
  | prev, l :: ls, hprev, hls, hval, l₀, hl₀ => by
      have hl_deg : (sparsePolyToMvPoly l.poly).totalDegree ≤ d := hls l List.mem_cons_self
      have hl_zero : pigeonDanceReduce F m n d (sparsePolyToMvPoly l.poly) = 0 := by
        rcases hval with ⟨hvl, _⟩
        cases hrule : l.rule with
        | zeroStep =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            rw [hvl, map_zero]
        | axiomStep idx =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hidx, hpoly⟩ := hvl
            rw [hpoly]
            exact hax _ (List.getElem_mem hidx)
        | boolStep v =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            rw [hvl]
            exact pigeonDanceReduce_boolAxiom F m n d v
        | linCombStep a b i j =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hi, hj, hpoly⟩ := hvl
            rw [hpoly, map_add, MvPolynomial.C_mul', MvPolynomial.C_mul', map_smul, map_smul,
              (hprev _ (List.getElem_mem hi)).2, (hprev _ (List.getElem_mem hj)).2,
              smul_zero, smul_zero, add_zero]
        | mulVarStep v i =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hi, hpoly⟩ := hvl
            have hqi := hprev _ (List.getElem_mem hi)
            by_cases hq0 : sparsePolyToMvPoly prev[i] = 0
            · rw [hpoly, hq0, mul_zero, map_zero]
            · have hlt : (sparsePolyToMvPoly prev[i]).totalDegree < d := by
                have hxd := totalDegree_X_mul_of_ne_zero v hq0
                rw [← hpoly] at hxd
                omega
              rw [hpoly, pigeonDanceReduce_mul_X F hd v hlt, hqi.2, mul_zero, map_zero]
      rcases List.mem_cons.mp hl₀ with rfl | hm
      · exact hl_zero
      · refine pc_reduce_valid_invariant F hd1 hd axioms hax (prev ++ [l.poly]) ls
          (fun p hp => ?_) (fun u hu => hls u (List.mem_cons_of_mem l hu)) hval.2 l₀ hm
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hprev p hp1
        · simp only [List.mem_singleton] at hp2
          subst hp2
          exact ⟨hl_deg, hl_zero⟩

private theorem pc_deg_zero_invariant (F : Type) [Field F] {N : Nat}
    (axioms : List (AlgCircuit F N))
    (hx0 : ∀ C ∈ axioms, C.toMvPoly.totalDegree = 0 → C.eval (fun _ => 0) = 0) :
    ∀ (prev : List (SparsePoly F N)) (ls : List (PCLine F N)),
      (∀ p ∈ prev, SparsePoly.evalHom (RingHom.id F) p (fun _ => 0) = 0) →
      (∀ l ∈ ls, (sparsePolyToMvPoly l.poly).totalDegree = 0) →
      PCValid axioms prev ls →
      ∀ l ∈ ls, SparsePoly.evalHom (RingHom.id F) l.poly (fun _ => 0) = 0
  | _, [], _, _, _, l, hl => nomatch hl
  | prev, l :: ls, hprev, hls, hval, l₀, hl₀ => by
      have hl_deg : (sparsePolyToMvPoly l.poly).totalDegree = 0 := hls l List.mem_cons_self
      have hl_zero : SparsePoly.evalHom (RingHom.id F) l.poly (fun _ => 0) = 0 := by
        rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F) l.poly (fun _ => 0)]
        rcases hval with ⟨hvl, _⟩
        cases hrule : l.rule with
        | zeroStep =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            rw [hvl, map_zero]
        | axiomStep idx =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hidx, hpoly⟩ := hvl
            rw [hpoly, AlgCircuit.eval₂Hom_toMvPoly]
            exact hx0 _ (List.getElem_mem hidx) (hpoly ▸ hl_deg)
        | boolStep v =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            rw [hvl, toMvPoly_boolAxiomCircuit, map_sub, map_pow, MvPolynomial.eval₂Hom_X']
            simp
        | linCombStep a b i j =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hi, hj, hpoly⟩ := hvl
            rw [hpoly, map_add, map_mul, map_mul, MvPolynomial.eval₂Hom_C,
              MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly,
              eval₂Hom_sparsePolyToMvPoly, hprev _ (List.getElem_mem hi),
              hprev _ (List.getElem_mem hj), mul_zero, mul_zero, add_zero]
        | mulVarStep v i =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hi, hpoly⟩ := hvl
            rw [hpoly, map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly,
              hprev _ (List.getElem_mem hi), mul_zero]
      rcases List.mem_cons.mp hl₀ with rfl | hm
      · exact hl_zero
      · refine pc_deg_zero_invariant F axioms hx0 (prev ++ [l.poly]) ls
          (fun p hp => ?_) (fun u hu => hls u (List.mem_cons_of_mem l hu)) hval.2 l₀ hm
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hprev p hp1
        · simp only [List.mem_singleton] at hp2
          subst hp2
          exact hl_zero

private theorem pc_degree_lower_bound_driver (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (axioms : List (AlgCircuit F (m * n)))
    (hx0 : n = 1 → ∀ C ∈ axioms, C.toMvPoly.totalDegree = 0 → C.eval (fun _ => 0) = 0)
    (hkill : ∀ d : Nat, 1 ≤ d → 2 * d ≤ n → ∀ C ∈ axioms, pigeonDanceReduce F m n d C.toMvPoly = 0)
    (π : PCProof F axioms) :
    n / 2 < π.degree := by
  by_contra hle
  push Not at hle
  by_cases hn1 : n = 1
  · have hdeg0 : π.degree = 0 := by subst hn1; omega
    have hz := pc_deg_zero_invariant F axioms (hx0 hn1) [] π.lines (fun _ h => nomatch h)
      (fun l hl => by have := π.line_totalDegree_le hl; omega) π.valid
      (π.lines.getLast π.nonempty) (List.getLast_mem π.nonempty)
    rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), π.derives_one, map_one] at hz
    exact one_ne_zero hz
  · have hn2 : 2 ≤ n := by omega
    let d := n / 2
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hd : 2 * d ≤ n := by dsimp only [d]; omega
    have hz := pc_reduce_valid_invariant F hd1 hd axioms (hkill d hd1 hd) [] π.lines
      (fun _ h => nomatch h) (fun l hl => le_trans (π.line_totalDegree_le hl) hle)
      π.valid (π.lines.getLast π.nonempty) (List.getLast_mem π.nonempty)
    rw [π.derives_one, pigeonDanceReduce_one F hd] at hz
    exact one_ne_zero hz

/-- **Theorem 1A (Razborov 1998 — Arbitrary-Field `PC` Degree Lower Bound on `FPHP_n^m`):**
Over every `[Field F]`, any Polynomial Calculus refutation of `fphpAxioms F m n` (`1 ≤ n`)
has formal degree strictly greater than `n / 2` (`≥ ⌈n / 2⌉ + 1` for even `n`, `≥ (n + 1)/2`). -/
theorem pc_fphp_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : PCProof F (fphpAxioms F m n)) :
    n / 2 < π.degree := by
  refine pc_degree_lower_bound_driver F hn (fphpAxioms F m n) ?_ ?_ π
  · intro hn1 C hC hdeg0
    subst hn1
    rcases List.mem_append.mp hC with h1 | hfunc
    · rcases List.mem_append.mp h1 with hpig | hcol
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpig
        exfalso
        have hpos : 1 ≤ (fphpPigeonCircuit F m 1 i).toMvPoly.totalDegree := by
          rw [toMvPoly_fphpPigeonCircuit]
          have hfin : (∑ j : Fin 1, MvPolynomial.X (phpVarIdx m 1 i j) :
              MvPolynomial (Fin (m * 1)) F) =
              MvPolynomial.X (phpVarIdx m 1 i 0) := by
            simp
          rw [hfin]
          exact totalDegree_one_sub_X_pos (F := F) _
        omega
      · unfold fphpColBlock at hcol
        obtain ⟨i₁, _, hcol1⟩ := List.mem_flatMap.mp hcol
        obtain ⟨i₂, _, hcol2⟩ := List.mem_flatMap.mp hcol1
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol2
        dsimp only [AlgCircuit.eval]
        simp
    · unfold fphpFuncBlock at hfunc
      obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hfunc
      obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
      obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hf2
      dsimp only [AlgCircuit.eval]
      simp
  · exact fun d hd1 hd C hC => pigeonDanceReduce_fphpAxiom_zero F hd1 hd hC

/-- **Theorem 1B (Razborov 1998 — Arbitrary-Field `PCR` Degree Lower Bound on `FPHP_n^m`):**
Over every `[Field F]`, any Polynomial Calculus with Resolution refutation of `fphpAxioms F m n`
(`1 ≤ n`) has degree strictly greater than `n / 2`. -/
theorem pcr_fphp_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : PCRProof F (fphpAxioms F m n)) :
    n / 2 < π.degree :=
  lt_of_lt_of_le (pc_fphp_degree_lower_bound F hn (pcr_to_pc π)) (pcr_to_pc_same_degree π)

/-- **Theorem 1C (BIKPP 1996 / Razborov 1998 — Arbitrary-Field `NS` Degree Lower Bound on `FPHP_n^m`):**
Over every `[Field F]`, any Nullstellensatz refutation of `fphpAxioms F m n` (`1 ≤ n`) has degree
strictly greater than `n / 2`. -/
theorem ns_fphp_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : NSProof F (fphpAxioms F m n)) :
    n / 2 < π.degree :=
  lt_of_lt_of_le (pc_fphp_degree_lower_bound F hn (ns_to_pc π)) (ns_embeds_in_pc_degree π)

/-- **Theorem 1D (Arbitrary-Field `PC` Degree Lower Bound on CNF `FPHP_n^m`):**
Over every `[Field F]`, any Polynomial Calculus refutation of `fphpCNFAxioms F m n` (`1 ≤ n`)
has formal degree strictly greater than `n / 2`. -/
theorem pc_fphpCNF_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : PCProof F (fphpCNFAxioms F m n)) :
    n / 2 < π.degree := by
  refine pc_degree_lower_bound_driver F hn (fphpCNFAxioms F m n) ?_ ?_ π
  · intro hn1 C hC hdeg0
    subst hn1
    unfold fphpCNFAxioms fphpCNFM phpCNFM cnfToPolySystem at hC
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hC
    rcases List.mem_append.mp hcl with hphp | hfunc
    · rcases List.mem_append.mp hphp with htot | hcol
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
        exfalso
        have hpos : 1 ≤ (clauseToCircuit F ((List.finRange 1).map fun j =>
            (⟨phpVarIdx m 1 i j, true⟩ : Lit (m * 1)))).toMvPoly.totalDegree := by
          unfold AlgCircuit.toMvPoly
          rw [evalHom_clauseToCircuit]
          have hfr : List.finRange 1 = [0] := by decide
          simp only [hfr, List.map_cons, List.map_nil, ↓reduceIte,
            List.prod_cons, List.prod_nil, mul_one]
          exact totalDegree_one_sub_X_pos (F := F) _
        omega
      · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hcol
        obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
        dsimp only [AlgCircuit.eval]
        rw [evalHom_clauseToCircuit]
        simp
    · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hfunc
      obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp h2
      dsimp only [AlgCircuit.eval]
      rw [evalHom_clauseToCircuit]
      simp
  · exact fun d hd1 hd C hC => pigeonDanceReduce_fphpCNFAxiom_zero F hd1 hd hC

/-- **Theorem 1E (Arbitrary-Field `PCR` Degree Lower Bound on CNF `FPHP_n^m`):**
Over every `[Field F]`, any `PCR` refutation of `fphpCNFAxioms F m n` (`1 ≤ n`) has degree `> n / 2`. -/
theorem pcr_fphpCNF_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : PCRProof F (fphpCNFAxioms F m n)) :
    n / 2 < π.degree :=
  lt_of_lt_of_le (pc_fphpCNF_degree_lower_bound F hn (pcr_to_pc π)) (pcr_to_pc_same_degree π)

/-- **Theorem 1F (Arbitrary-Field `NS` Degree Lower Bound on CNF `FPHP_n^m`):**
Over every `[Field F]`, any `NS` refutation of `fphpCNFAxioms F m n` (`1 ≤ n`) has degree `> n / 2`. -/
theorem ns_fphpCNF_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : NSProof F (fphpCNFAxioms F m n)) :
    n / 2 < π.degree :=
  lt_of_lt_of_le (pc_fphpCNF_degree_lower_bound F hn (ns_to_pc π)) (ns_embeds_in_pc_degree π)

/-- **Theorem 1G (Arbitrary-Field `PC` Degree Lower Bound on Relational `PHP_n^m`):**
Over every `[Field F]`, any `PC` refutation of relational `phpCNFM m n` (`1 ≤ n`) has degree `> n / 2`
(and in fact `n ≤ π.degree` via totality expansion). -/
theorem pc_php_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : PCProof F (cnfToPolySystem F (phpCNFM m n))) :
    n / 2 < π.degree :=
  pc_fphpCNF_degree_lower_bound F hn (pc_php_to_fphp_cnf π)

/-- **Theorem 1H (Arbitrary-Field `NS` Degree Lower Bound on Relational `PHP_n^m`):**
Over every `[Field F]`, any `NS` refutation of relational `phpCNFM m n` (`1 ≤ n`) has degree `> n / 2`. -/
theorem ns_php_degree_lower_bound (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : NSProof F (cnfToPolySystem F (phpCNFM m n))) :
    n / 2 < π.degree :=
  lt_of_lt_of_le (pc_php_degree_lower_bound F hn (ns_to_pc π)) (ns_embeds_in_pc_degree π)

/-! ## Section 3: Exponential Monomial-Size Lower Bounds (`2^{Ω(n)}`) Over Every Field `F` -/

/-- Compatibility predicate between a partial matching `ρ` and a partial injection `τ`:
`ρ` and `τ` can extend to a common partial injection (no conflicting row or column assignments). -/
def CompatMatch {m n : Nat} (ρ τ : PartialInj m n) : Prop :=
  (∀ i ∈ ρ.dom, τ.toFun i = none ∨ τ.toFun i = ρ.toFun i) ∧
  (∀ j ∈ ρ.ran, ∀ i : Fin m, τ.toFun i = some j → ρ.toFun i = some j)

instance {m n : Nat} (ρ τ : PartialInj m n) : Decidable (CompatMatch ρ τ) := by
  unfold CompatMatch
  infer_instance

private theorem compatMatch_empty {m n : Nat} (ρ : PartialInj m n) :
    CompatMatch ρ (PartialInj.empty m n) :=
  ⟨fun _ _ => Or.inl rfl, fun _ _ _ h => by simp at h⟩

/-- Restricted partial injection obtained by applying a matching `ρ` to a compatible `τ`,
reindexed onto the unmatched pigeons `eP` and unmatched holes `eH`. -/
def restrictPI {m n m' n' : Nat} (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    (τ : PartialInj m n) (hc : CompatMatch ρ τ) : PartialInj m' n' where
  toFun i' :=
    let i := (eP.symm i').val
    if hs : (τ.toFun i).isSome then
      let j := (τ.toFun i).get hs
      some (eH ⟨j, fun hj => by
        have hτ : τ.toFun i = some j := (Option.some_get hs).symm
        have hρ := hc.2 j hj i hτ
        exact (eP.symm i').property ((PartialInj.mem_dom_iff_exists ρ i).mpr ⟨j, hρ⟩)⟩)
    else none
  inj := by
    intro i₁' i₂' j' h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ with hs1
    split_ifs at h₂ with hs2
    simp only [Option.some.injEq] at h₁ h₂
    have heq_j :
        (τ.toFun (eP.symm i₁').val).get hs1 = (τ.toFun (eP.symm i₂').val).get hs2 :=
      congrArg Subtype.val (eH.injective (h₁.trans h₂.symm))
    have ht1 : τ.toFun (eP.symm i₁').val = some ((τ.toFun (eP.symm i₁').val).get hs1) :=
      (Option.some_get hs1).symm
    have ht2 : τ.toFun (eP.symm i₂').val = some ((τ.toFun (eP.symm i₁').val).get hs1) := by
      rw [heq_j]
      exact (Option.some_get hs2).symm
    exact eP.symm.injective (Subtype.ext (τ.inj ht1 ht2))

/-- Size of `restrictPI ρ eP eH τ hc` equals `(τ.dom \ ρ.dom).card`. -/
theorem restrictPI_size {m n m' n' : Nat} (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    (τ : PartialInj m n) (hc : CompatMatch ρ τ) :
    (restrictPI ρ eP eH τ hc).size = (τ.dom \ ρ.dom).card := by
  unfold PartialInj.size
  refine Finset.card_bij (fun i' _ => (eP.symm i').val) ?_ ?_ ?_
  · intro i' hi'
    rw [PartialInj.mem_dom] at hi'
    rw [Finset.mem_sdiff, PartialInj.mem_dom]
    refine ⟨?_, (eP.symm i').property⟩
    dsimp only [restrictPI] at hi'
    split_ifs at hi' with hs
    · exact hs
    · simp at hi'
  · intro i₁' _ i₂' _ heq
    exact eP.symm.injective (Subtype.ext heq)
  · intro i hi
    rw [Finset.mem_sdiff, PartialInj.mem_dom] at hi
    refine ⟨eP ⟨i, hi.2⟩, ?_, by simp⟩
    rw [PartialInj.mem_dom]
    dsimp only [restrictPI]
    simp only [Equiv.symm_apply_apply, hi.1, ↓reduceDIte, Option.isSome_some]

/-- Linear restriction operator on `PartialInjPoly F m n` induced by a partial matching `ρ`
and index bijections `eP`, `eH` onto the remaining `(m', n')` subproblem. -/
noncomputable def restrictPoly (F : Type) [Field F] {m n m' n' : Nat} (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n') :
    PartialInjPoly F m n →ₗ[F] PartialInjPoly F m' n' where
  toFun u := u.sum fun τ c => if h : CompatMatch ρ τ then Finsupp.single (restrictPI ρ eP eH τ h) c else 0
  map_add' u v := by
    rw [Finsupp.sum_add_index']
    · intro _; split_ifs <;> simp
    · intro _ _ _; split_ifs <;> simp [Finsupp.single_add]
  map_smul' a u := by
    rw [Finsupp.sum_smul_index', RingHom.id_apply, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun τ _ => ?_
      split_ifs <;> simp [Finsupp.smul_single, smul_eq_mul]
    · intro _; split_ifs <;> simp

/-- Evaluation of `restrictPoly` on a basis vector `injBasis τ`. -/
@[simp] theorem restrictPoly_injBasis (F : Type) [Field F] {m n m' n' : Nat} (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n') (τ : PartialInj m n) :
    restrictPoly F ρ eP eH (injBasis τ) =
      if h : CompatMatch ρ τ then injBasis (restrictPI ρ eP eH τ h) else 0 := by
  simp [restrictPoly, injBasis]

/-- `restrictPoly` preserves the empty partial-injection basis vector (`1`). -/
theorem restrictPoly_empty (F : Type) [Field F] {m n m' n' : Nat} (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n') :
    restrictPoly F ρ eP eH (injBasis (PartialInj.empty m n)) =
      injBasis (PartialInj.empty m' n') := by
  have hc := compatMatch_empty ρ
  simp only [restrictPoly_injBasis, hc, ↓reduceDIte]
  congr 1

private theorem restrictPoly_support_size_lt (F : Type) [Field F] {m n m' n' d' : Nat}
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    (u : PartialInjPoly F m n)
    (hu : ∀ τ ∈ u.support, CompatMatch ρ τ → (τ.dom \ ρ.dom).card < d') :
    ∀ σ ∈ (restrictPoly F ρ eP eH u).support, σ.size < d' := by
  intro σ hσ
  by_contra hge
  apply Finsupp.mem_support_iff.mp hσ
  change (u.sum fun τ c =>
    if h : CompatMatch ρ τ then Finsupp.single (restrictPI ρ eP eH τ h) c else 0) σ = 0
  rw [Finsupp.sum, Finset.sum_apply']
  apply Finset.sum_eq_zero; intro τ hτ
  split_ifs with hc
  · have hlt := hu τ hτ hc
    rw [← restrictPI_size ρ eP eH τ hc] at hlt
    have hne : restrictPI ρ eP eH τ hc ≠ σ := fun heq => hge (heq ▸ hlt)
    simp [hne]
  · simp

private theorem compatMatch_insertOrEq_iff {m n : Nat} (ρ τ : PartialInj m n)
    (i : Fin m) (j : Fin n) (htc : τ.CompatPair i j) :
    CompatMatch ρ (τ.insertOrEq i j htc) ↔
      CompatMatch ρ τ ∧ (i ∈ ρ.dom → ρ.toFun i = some j) ∧ (j ∈ ρ.ran → ρ.toFun i = some j) := by
  constructor
  · intro ⟨h1, h2⟩
    have hp1 : i ∈ ρ.dom → ρ.toFun i = some j := by
      intro hi
      rcases h1 i hi with hn | hs
      · rw [PartialInj.insertOrEq_toFun_self] at hn; simp at hn
      · rw [PartialInj.insertOrEq_toFun_self] at hs; exact hs.symm
    have hp2 : j ∈ ρ.ran → ρ.toFun i = some j :=
      fun hj => h2 j hj i (PartialInj.insertOrEq_toFun_self τ i j htc)
    refine ⟨⟨fun i₁ hi₁ => ?_, fun j₁ hj₁ i₁ hi₁ => ?_⟩, hp1, hp2⟩
    · by_cases hii : i₁ = i
      · subst hii
        rw [hp1 hi₁]
        rcases htc.1 with hn | hs
        · exact Or.inl hn
        · exact Or.inr hs
      · simpa [PartialInj.insertOrEq_toFun_ne τ j htc hii] using h1 i₁ hi₁
    · by_cases hii : i₁ = i
      · subst hii
        rcases htc.1 with hn | hs
        · rw [hn] at hi₁; simp at hi₁
        · rw [hs] at hi₁
          have hj_eq : j₁ = j := (Option.some.inj hi₁).symm
          subst hj_eq
          exact hp2 hj₁
      · rw [← PartialInj.insertOrEq_toFun_ne τ j htc hii] at hi₁
        exact h2 j₁ hj₁ i₁ hi₁
  · rintro ⟨⟨h1, h2⟩, hp1, hp2⟩
    refine ⟨fun i₁ hi₁ => ?_, fun j₁ hj₁ i₁ hi₁ => ?_⟩
    · by_cases hii : i₁ = i
      · subst hii
        rw [PartialInj.insertOrEq_toFun_self]
        right; exact (hp1 hi₁).symm
      · rw [PartialInj.insertOrEq_toFun_ne τ j htc hii]; exact h1 i₁ hi₁
    · by_cases hii : i₁ = i
      · subst hii
        rw [PartialInj.insertOrEq_toFun_self] at hi₁
        have hj_eq : j₁ = j := (Option.some.inj hi₁).symm
        subst hj_eq
        exact hp2 hj₁
      · rw [PartialInj.insertOrEq_toFun_ne τ j htc hii] at hi₁
        exact h2 j₁ hj₁ i₁ hi₁

private theorem restrictPoly_mulVar_matched (F : Type) [Field F] {m n m' n' : Nat}
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    {i : Fin m} {j : Fin n} (hmatch : ρ.toFun i = some j)
    (u : PartialInjPoly F m n) :
    restrictPoly F ρ eP eH (mulVar i j u) = restrictPoly F ρ eP eH u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single τ c =>
      have hsc : Finsupp.single τ c = c • injBasis τ := by
        rw [injBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, map_smul, map_smul]
      congr 1
      rw [mulVar_injBasis]
      by_cases hc : τ.CompatPair i j
      · simp only [hc, ↓reduceDIte, restrictPoly_injBasis]
        have hiρ : i ∈ ρ.dom := (PartialInj.mem_dom_iff_exists ρ i).mpr ⟨j, hmatch⟩
        have hjρ : j ∈ ρ.ran := (PartialInj.mem_ran ρ j).mpr ⟨i, hmatch⟩
        have hiff := compatMatch_insertOrEq_iff ρ τ i j hc
        by_cases hmτ : CompatMatch ρ τ
        · have hm2 : CompatMatch ρ (τ.insertOrEq i j hc) :=
            hiff.mpr ⟨hmτ, fun _ => hmatch, fun _ => hmatch⟩
          simp only [hm2, hmτ, ↓reduceDIte]
          congr 1
          apply PartialInj.ext; funext i'
          have hne : (eP.symm i').val ≠ i := fun h => (eP.symm i').property (h ▸ hiρ)
          simp only [restrictPI, PartialInj.insertOrEq_toFun_ne τ j hc hne]
        · have hnm2 : ¬ CompatMatch ρ (τ.insertOrEq i j hc) :=
            fun h => hmτ (hiff.mp h).1
          simp only [hnm2, hmτ, ↓reduceDIte]
      · simp only [hc, ↓reduceDIte, map_zero, restrictPoly_injBasis]
        have hnm : ¬ CompatMatch ρ τ := by
          intro ⟨h1, h2⟩
          apply hc
          have hiρ : i ∈ ρ.dom := (PartialInj.mem_dom_iff_exists ρ i).mpr ⟨j, hmatch⟩
          refine ⟨?_, fun i' hi' => ?_⟩
          · rcases h1 i hiρ with hn | hs
            · exact Or.inl hn
            · exact Or.inr (hs.trans hmatch)
          · have hjρ : j ∈ ρ.ran := (PartialInj.mem_ran ρ j).mpr ⟨i, hmatch⟩
            exact ρ.inj (h2 j hjρ i' hi') hmatch
        simp only [hnm, ↓reduceDIte]

private theorem restrictPoly_mulVar_conflict (F : Type) [Field F] {m n m' n' : Nat}
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    {i : Fin m} {j : Fin n}
    (hconf : (i ∈ ρ.dom ∨ j ∈ ρ.ran) ∧ ρ.toFun i ≠ some j)
    (u : PartialInjPoly F m n) :
    restrictPoly F ρ eP eH (mulVar i j u) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  | single τ c =>
      have hsc : Finsupp.single τ c = c • injBasis τ := by
        rw [injBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, map_smul, mulVar_injBasis]
      split_ifs with hc
      · rw [restrictPoly_injBasis]
        have hnc : ¬ CompatMatch ρ (τ.insertOrEq i j hc) := by
          intro hm
          have hiff := (compatMatch_insertOrEq_iff ρ τ i j hc).mp hm
          rcases hconf.1 with hi | hj
          · exact hconf.2 (hiff.2.1 hi)
          · exact hconf.2 (hiff.2.2 hj)
        simp only [hnc, ↓reduceDIte, smul_zero]
      · simp

private theorem restrictPoly_mulVar_free (F : Type) [Field F] {m n m' n' : Nat}
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    {i : Fin m} {j : Fin n} (hi : i ∉ ρ.dom) (hj : j ∉ ρ.ran)
    (u : PartialInjPoly F m n) :
    restrictPoly F ρ eP eH (mulVar i j u) =
      mulVar (eP ⟨i, hi⟩) (eH ⟨j, hj⟩) (restrictPoly F ρ eP eH u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single τ c =>
      have hsc : Finsupp.single τ c = c • injBasis τ := by
        rw [injBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [mulVar_injBasis, restrictPoly_injBasis]
      by_cases hm : CompatMatch ρ τ
      · simp only [hm, ↓reduceDIte, mulVar_injBasis]
        have hcomp_iff : τ.CompatPair i j ↔
            (restrictPI ρ eP eH τ hm).CompatPair (eP ⟨i, hi⟩) (eH ⟨j, hj⟩) := by
          rw [PartialInj.compatPair_iff_not_conflict, PartialInj.compatPair_iff_not_conflict]
          constructor
          · intro ⟨ha, hb⟩
            refine ⟨fun j' hj' => ?_, fun i' hi' => ?_⟩
            · dsimp only [restrictPI] at hj'
              simp only [Equiv.symm_apply_apply] at hj'
              split_ifs at hj' with hs
              simp only [Option.some.injEq] at hj'
              rw [← hj']
              congr 1
              exact Subtype.ext (ha _ (Option.some_get hs).symm)
            · dsimp only [restrictPI] at hi'
              split_ifs at hi' with hs
              simp only [Option.some.injEq] at hi'
              have hj_eq : (τ.toFun (eP.symm i').val).get hs = j :=
                congrArg Subtype.val (eH.injective hi')
              have ht : τ.toFun (eP.symm i').val = some j := by
                rw [← hj_eq]
                exact (Option.some_get hs).symm
              have hi_eq := hb _ ht
              exact ((Equiv.eq_symm_apply eP).mp (Subtype.ext hi_eq.symm)).symm
          · intro ⟨ha, hb⟩
            refine ⟨fun j₀ hj₀ => ?_, fun i₀ hi₀ => ?_⟩
            · have hr : (restrictPI ρ eP eH τ hm).toFun (eP ⟨i, hi⟩) =
                  some (eH ⟨j₀, fun hj0 => by
                    have hρ := hm.2 j₀ hj0 i hj₀
                    exact hi ((PartialInj.mem_dom_iff_exists ρ i).mpr ⟨j₀, hρ⟩)⟩) := by
                dsimp only [restrictPI]
                simp [Equiv.symm_apply_apply, hj₀]
              have heq := ha _ hr
              exact congrArg Subtype.val (eH.injective heq)
            · by_cases hi0 : i₀ ∈ ρ.dom
              · exfalso
                rcases hm.1 i₀ hi0 with hn | hs
                · rw [hn] at hi₀; simp at hi₀
                · have hr_j : j ∈ ρ.ran := (PartialInj.mem_ran ρ j).mpr ⟨i₀, hs.symm.trans hi₀⟩
                  exact hj hr_j
              · have hr : (restrictPI ρ eP eH τ hm).toFun (eP ⟨i₀, hi0⟩) = some (eH ⟨j, hj⟩) := by
                  dsimp only [restrictPI]
                  simp [Equiv.symm_apply_apply, hi₀]
                have heq := hb _ hr
                exact congrArg Subtype.val (eP.injective heq)
        by_cases hc : τ.CompatPair i j
        · have hrc : (restrictPI ρ eP eH τ hm).CompatPair (eP ⟨i, hi⟩) (eH ⟨j, hj⟩) :=
            hcomp_iff.mp hc
          have hm2 : CompatMatch ρ (τ.insertOrEq i j hc) :=
            (compatMatch_insertOrEq_iff ρ τ i j hc).mpr
              ⟨hm, fun h => absurd h hi, fun h => absurd h hj⟩
          simp only [hc, hrc, hm2, ↓reduceDIte, restrictPoly_injBasis]
          congr 1
          apply PartialInj.ext; funext i'
          by_cases heq : i' = eP ⟨i, hi⟩
          · subst heq
            rw [PartialInj.insertOrEq_toFun_self]
            dsimp only [restrictPI]
            simp [Equiv.symm_apply_apply, PartialInj.insertOrEq_toFun_self]
          · rw [PartialInj.insertOrEq_toFun_ne _ _ hrc heq]
            have hne : (eP.symm i').val ≠ i := fun h => heq
              (((Equiv.eq_symm_apply eP).mp (Subtype.ext h.symm)).symm)
            simp only [restrictPI, PartialInj.insertOrEq_toFun_ne τ j hc hne]
        · have hnrc : ¬ (restrictPI ρ eP eH τ hm).CompatPair (eP ⟨i, hi⟩) (eH ⟨j, hj⟩) :=
            fun h => hc (hcomp_iff.mpr h)
          simp only [hc, hnrc, ↓reduceDIte, map_zero]
      · simp only [hm, ↓reduceDIte, map_zero]
        split_ifs with hc
        · rw [restrictPoly_injBasis]
          have hnm2 : ¬ CompatMatch ρ (τ.insertOrEq i j hc) := fun h =>
            hm ((compatMatch_insertOrEq_iff ρ τ i j hc).mp h).1
          simp only [hnm2, ↓reduceDIte]
        · simp

private theorem restrictPoly_sub_mulAllJH_mem_M (F : Type) [Field F] {m n m' n' d' : Nat}
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    (i : Fin m) (u : PartialInjPoly F m n)
    (hu : ∀ σ ∈ (restrictPoly F ρ eP eH u).support, σ.size < d') :
    restrictPoly F ρ eP eH (u - mulAllJH Finset.univ i u) ∈ M_space F m' n' d' := by
  rw [map_sub]
  unfold mulAllJH
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]
  by_cases hi : i ∈ ρ.dom
  · obtain ⟨j₀, hj₀⟩ := (PartialInj.mem_dom_iff_exists ρ i).mp hi
    have hsum : (Finset.univ : Finset (Fin n)).sum (fun j =>
        restrictPoly F ρ eP eH (mulVar i j u)) = restrictPoly F ρ eP eH u := by
      rw [Finset.sum_eq_single j₀]
      · exact restrictPoly_mulVar_matched F ρ eP eH hj₀ u
      · intro j _ hjne
        have hneq : ρ.toFun i ≠ some j := by rw [hj₀]; intro h; exact hjne (Option.some.inj h).symm
        exact restrictPoly_mulVar_conflict F ρ eP eH ⟨Or.inl hi, hneq⟩ u
      · intro hn; exact False.elim (hn (Finset.mem_univ j₀))
    rw [hsum, sub_self]
    exact Submodule.zero_mem _
  · have hsum : (Finset.univ : Finset (Fin n)).sum (fun j =>
        restrictPoly F ρ eP eH (mulVar i j u)) =
        mulAllJH Finset.univ (eP ⟨i, hi⟩) (restrictPoly F ρ eP eH u) := by
      have hsplit := (Finset.sum_sdiff (s₁ := ρ.ran) (s₂ := (Finset.univ : Finset (Fin n)))
        (f := fun j => restrictPoly F ρ eP eH (mulVar i j u))
        (Finset.subset_univ _)).symm
      have hz : ρ.ran.sum (fun j => restrictPoly F ρ eP eH (mulVar i j u)) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hneq : ρ.toFun i ≠ some j := by
          cases hs : ρ.toFun i with
          | none => simp
          | some j' => exfalso; exact hi ((PartialInj.mem_dom_iff_exists ρ i).mpr ⟨j', hs⟩)
        exact restrictPoly_mulVar_conflict F ρ eP eH ⟨Or.inr hj, hneq⟩ u
      rw [hsplit, hz, add_zero]
      unfold mulAllJH
      simp only [LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_bij (fun j hj => eH ⟨j, (Finset.mem_sdiff.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq; exact congrArg Subtype.val (eH.injective heq)
      · intro j' _
        refine ⟨(eH.symm j').val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (eH.symm j').property⟩, ?_⟩
        simp
      · intro j hj
        exact restrictPoly_mulVar_free F ρ eP eH hi (Finset.mem_sdiff.mp hj).2 u
    rw [hsum]
    set v := restrictPoly F ρ eP eH u
    rw [eq_sum_injBasis v, map_sum, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro σ hσ
    rw [map_smul, ← smul_sub]
    apply Submodule.smul_mem
    by_cases hsi : eP ⟨i, hi⟩ ∈ σ.dom
    · rw [mulAllJH_injBasis_of_mem_dom σ hsi, sub_self]
      exact Submodule.zero_mem _
    · rw [← vExt_eq_mulAllJH Finset.univ σ hsi]
      have hlt := hu σ hσ
      exact Submodule.subset_span ⟨σ, eP ⟨i, hi⟩, by omega, hsi, rfl⟩

private theorem restrictPoly_fphpPigeon_mem_M (F : Type) [Field F] {m n m' n' d' : Nat}
    (hd1 : 1 ≤ d')
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n')
    (i : Fin m) :
    restrictPoly F ρ eP eH (toPartialInjPoly ((fphpPigeonCircuit F m n i).toMvPoly)) ∈
      M_space F m' n' d' := by
  rw [toPartialInjPoly_fphpPigeon]
  have hu : ∀ σ ∈ (restrictPoly F ρ eP eH
      (injBasis (PartialInj.empty m n) : PartialInjPoly F m n)).support, σ.size < d' := by
    intro σ hσ
    rw [restrictPoly_empty] at hσ
    have heq : σ = PartialInj.empty m' n' := by
      by_contra hne
      have h0 := Finsupp.mem_support_iff.mp hσ
      simp [injBasis, hne] at h0
    rw [heq]
    simp only [PartialInj.size, PartialInj.dom_empty, Finset.card_empty]
    exact hd1
  have hres := restrictPoly_sub_mulAllJH_mem_M F ρ eP eH i (injBasis (PartialInj.empty m n)) hu
  unfold mulAllJH at hres
  simp only [LinearMap.coe_sum, Finset.sum_apply] at hres
  exact hres

private theorem restrict_valid_invariant (F : Type) [Field F] {m n m' n' d' : Nat}
    (hd1 : 1 ≤ d') (hd : 2 * d' ≤ n')
    (ρ : PartialInj m n)
    (eP : { i : Fin m // i ∉ ρ.dom } ≃ Fin m')
    (eH : { j : Fin n // j ∉ ρ.ran } ≃ Fin n') :
    ∀ (prev : List (SparsePoly F (m * n))) (ls : List (PCLine F (m * n))),
      (∀ p ∈ prev,
        (∀ σ ∈ (restrictPoly F ρ eP eH (toPartialInjPoly (sparsePolyToMvPoly p))).support, σ.size < d') ∧
        pigeonDanceReducePoly F m' n' d'
          (restrictPoly F ρ eP eH (toPartialInjPoly (sparsePolyToMvPoly p))) = 0) →
      (∀ l ∈ ls, ∀ σ ∈ (restrictPoly F ρ eP eH
        (toPartialInjPoly (sparsePolyToMvPoly l.poly))).support, σ.size < d') →
      PCValid (fphpAxioms F m n) prev ls →
      ∀ l ∈ ls, pigeonDanceReducePoly F m' n' d'
        (restrictPoly F ρ eP eH (toPartialInjPoly (sparsePolyToMvPoly l.poly))) = 0
  | _, [], _, _, _, l, hl => nomatch hl
  | prev, l :: ls, hprev, hls, hval, l₀, hl₀ => by
      have hl_lt := hls l List.mem_cons_self
      have hl_zero : pigeonDanceReducePoly F m' n' d'
          (restrictPoly F ρ eP eH (toPartialInjPoly (sparsePolyToMvPoly l.poly))) = 0 := by
        rcases hval with ⟨hvl, _⟩
        cases hrule : l.rule with
        | zeroStep =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            rw [hvl, map_zero, map_zero, map_zero]
        | axiomStep idx =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hidx, hpoly⟩ := hvl
            rw [hpoly]
            have hC := List.getElem_mem hidx
            rcases List.mem_append.mp hC with h1 | hfunc
            · rcases List.mem_append.mp h1 with hpig | hcol
              · obtain ⟨i, _, heq⟩ := List.mem_map.mp hpig
                rw [← heq]
                exact pigeonDanceReducePoly_eq_zero_of_mem_M F hd
                  (restrictPoly_fphpPigeon_mem_M F hd1 ρ eP eH i)
              · unfold fphpColBlock at hcol
                obtain ⟨i₁, _, hcol1⟩ := List.mem_flatMap.mp hcol
                obtain ⟨i₂, h2m, hcol2⟩ := List.mem_flatMap.mp hcol1
                obtain ⟨j, _, heq⟩ := List.mem_map.mp hcol2
                have hlt : i₁.val < i₂.val := by simpa using (List.mem_filter.mp h2m).2
                rw [← heq, toPartialInjPoly_fphpCol (fun h => by subst h; omega),
                  map_zero, map_zero]
            · unfold fphpFuncBlock at hfunc
              obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hfunc
              obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
              obtain ⟨j₂, h2m, heq⟩ := List.mem_map.mp hf2
              have hlt : j₁.val < j₂.val := by simpa using (List.mem_filter.mp h2m).2
              rw [← heq, toPartialInjPoly_fphpFunc i (fun h => by subst h; omega),
                map_zero, map_zero]
        | boolStep v =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            rw [hvl, toPartialInjPoly_boolAxiom, map_zero, map_zero]
        | linCombStep a b i j =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hi, hj, hpoly⟩ := hvl
            rw [hpoly, map_add, MvPolynomial.C_mul', MvPolynomial.C_mul', map_smul, map_smul,
              map_add, map_smul, map_smul, map_add, map_smul, map_smul,
              (hprev _ (List.getElem_mem hi)).2, (hprev _ (List.getElem_mem hj)).2,
              smul_zero, smul_zero, add_zero]
        | mulVarStep v i =>
            dsimp only [PCLine.Valid] at hvl; rw [hrule] at hvl; dsimp only at hvl
            obtain ⟨hi, hpoly⟩ := hvl
            have hqi := hprev _ (List.getElem_mem hi)
            let p_i := varPigeon v
            let h_i := varHole v
            rw [hpoly, toPartialInjPoly_X_var_mul]
            change pigeonDanceReducePoly F m' n' d'
              (restrictPoly F ρ eP eH (mulVar p_i h_i (toPartialInjPoly (sparsePolyToMvPoly prev[i])))) = 0
            by_cases hiρ : p_i ∈ ρ.dom
            · obtain ⟨j₀, hj₀⟩ := (PartialInj.mem_dom_iff_exists ρ p_i).mp hiρ
              by_cases hj_eq : h_i = j₀
              · subst hj_eq
                rw [restrictPoly_mulVar_matched F ρ eP eH hj₀, hqi.2]
              · have hneq : ρ.toFun p_i ≠ some h_i := by
                  rw [hj₀]; intro h; exact hj_eq (Option.some.inj h).symm
                rw [restrictPoly_mulVar_conflict F ρ eP eH ⟨Or.inl hiρ, hneq⟩, map_zero]
            · by_cases hhρ : h_i ∈ ρ.ran
              · have hneq : ρ.toFun p_i ≠ some h_i := by
                  cases hs : ρ.toFun p_i with
                  | none => simp
                  | some j' => exfalso; exact hiρ ((PartialInj.mem_dom_iff_exists ρ p_i).mpr ⟨j', hs⟩)
                rw [restrictPoly_mulVar_conflict F ρ eP eH ⟨Or.inr hhρ, hneq⟩, map_zero]
              · rw [restrictPoly_mulVar_free F ρ eP eH hiρ hhρ]
                have hW : restrictPoly F ρ eP eH (toPartialInjPoly (sparsePolyToMvPoly prev[i])) ∈
                    W_space F m' n' (d' - 1) := fun σ hσ => by
                  have hlt := hqi.1 σ hσ
                  omega
                have hdiff := sub_pigeonDanceReducePoly_mem_M F (Nat.sub_le d' 1) hd hW
                rw [hqi.2, sub_zero] at hdiff
                have hmulM := mulVar_mem_M_space F (eP ⟨p_i, hiρ⟩) (eH ⟨h_i, hhρ⟩) hdiff
                rw [Nat.sub_add_cancel hd1] at hmulM
                exact pigeonDanceReducePoly_eq_zero_of_mem_M F hd hmulM
      rcases List.mem_cons.mp hl₀ with rfl | hm
      · exact hl_zero
      · refine restrict_valid_invariant F hd1 hd ρ eP eH (prev ++ [l.poly]) ls
          (fun p hp => ?_) (fun u hu => hls u (List.mem_cons_of_mem l hu)) hval.2 l₀ hm
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hprev p hp1
        · simp only [List.mem_singleton] at hp2
          subst hp2
          exact ⟨hl_lt, hl_zero⟩

private noncomputable def matchingSet (m n k : Nat) : Finset (PartialInj m n) :=
  Finset.univ.filter fun ρ => ρ.size = k

private def BadMatch {m n : Nat} (d' : Nat) (τ ρ : PartialInj m n) : Prop :=
  CompatMatch ρ τ ∧ d' ≤ (τ.dom \ ρ.dom).card

private instance {m n : Nat} (d' : Nat) (τ ρ : PartialInj m n) : Decidable (BadMatch d' τ ρ) := by
  unfold BadMatch
  infer_instance

private noncomputable def badMatchingSet (m n k d' : Nat) (τ : PartialInj m n) :
    Finset (PartialInj m n) :=
  (matchingSet m n k).filter fun ρ => BadMatch d' τ ρ

private theorem matchingSet_card_ge (m n k : Nat) :
    m.choose k * n.descFactorial k ≤ (matchingSet m n k).card := by
  let DomCard := (Finset.univ : Finset (Fin m)).powersetCard k
  let f : (P : ↥DomCard) × (↥P.val ↪ Fin n) → PartialInj m n := fun ⟨P, g⟩ =>
    { toFun := fun i => if hi : i ∈ P.val then some (g ⟨i, hi⟩) else none
      inj := by
        intro i₁ i₂ j h₁ h₂
        split_ifs at h₁ with hi1
        simp only [Option.some.injEq] at h₁
        split_ifs at h₂ with hi2
        simp only [Option.some.injEq] at h₂
        exact congrArg Subtype.val (g.injective (h₁.trans h₂.symm)) }
  have hf_mem : ∀ w, f w ∈ matchingSet m n k := by
    rintro ⟨P, g⟩
    rw [matchingSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdom : (f ⟨P, g⟩).dom = P.val := by
      ext i
      rw [PartialInj.mem_dom]
      dsimp only [f]
      split_ifs <;> simp_all
    rw [PartialInj.size, hdom]
    exact (Finset.mem_powersetCard.mp P.property).2
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, g₁⟩ ⟨P₂, g₂⟩ heq
    have hdom1 : (f ⟨P₁, g₁⟩).dom = P₁.val := by
      ext i; rw [PartialInj.mem_dom]; dsimp only [f]; split_ifs <;> simp_all
    have hdom2 : (f ⟨P₂, g₂⟩).dom = P₂.val := by
      ext i; rw [PartialInj.mem_dom]; dsimp only [f]; split_ifs <;> simp_all
    have hP : P₁ = P₂ := Subtype.ext (by rw [← hdom1, ← hdom2, heq])
    subst hP
    congr 1
    ext ⟨i, hi⟩
    have ht := congrArg (fun ρ => ρ.toFun i) heq
    dsimp only [f] at ht
    simp only [hi, ↓reduceDIte, Option.some.injEq] at ht
    exact congrArg Fin.val ht
  let fSub : (P : ↥DomCard) × (↥P.val ↪ Fin n) → ↥(matchingSet m n k) :=
    fun w => ⟨f w, hf_mem w⟩
  have hsub_inj : Function.Injective fSub := fun w₁ w₂ h => hf_inj (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective fSub hsub_inj
  rw [Fintype.card_coe] at hle
  rw [Fintype.card_sigma] at hle
  have hsum : (∑ P : ↥DomCard, Fintype.card (↥P.val ↪ Fin n)) =
      m.choose k * n.descFactorial k := by
    have hconst : ∀ P : ↥DomCard, Fintype.card (↥P.val ↪ Fin n) = n.descFactorial k := by
      intro P
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
        (Finset.mem_powersetCard.mp P.property).2]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, DomCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rwa [hsum] at hle

private theorem card_not_mem_dom {m n : Nat} (ρ : PartialInj m n) :
    Fintype.card { i : Fin m // i ∉ ρ.dom } = m - ρ.size := by
  have hs : (Finset.univ.filter fun i : Fin m => i ∉ ρ.dom) = Finset.univ \ ρ.dom := by
    ext i; simp
  rw [Fintype.card_subtype, hs, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, ← PartialInj.size]

private theorem card_not_mem_ran {m n : Nat} (ρ : PartialInj m n) :
    Fintype.card { j : Fin n // j ∉ ρ.ran } = n - ρ.size := by
  have hs : (Finset.univ.filter fun j : Fin n => j ∉ ρ.ran) = Finset.univ \ ρ.ran := by
    ext j; simp
  rw [Fintype.card_subtype, hs, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, PartialInj.card_ran_eq_size]

private theorem badMatchingSet_card_le {m n k d' : Nat} (τ : PartialInj m n) (hr : d' ≤ τ.size) :
    (badMatchingSet m n k d' τ).card ≤
      ∑ a ∈ Finset.range (min k (τ.size - d') + 1),
        τ.size.choose a * (m - τ.size).choose (k - a) * (n - τ.size).descFactorial (k - a) := by
  let Bnd := min k (τ.size - d') + 1
  let Wit := (a : Fin Bnd) ×
    (A : ↥(τ.dom.powersetCard a.val)) ×
    (B : ↥(((Finset.univ : Finset (Fin m)) \ τ.dom).powersetCard (k - a.val))) ×
    (↥B.val ↪ { j : Fin n // j ∉ τ.ran })
  let toWit : ↥(badMatchingSet m n k d' τ) → Wit := fun ⟨ρ, hρ⟩ =>
    let hm := Finset.mem_filter.mp hρ
    let hsz : ρ.size = k := (Finset.mem_filter.mp hm.1).2
    let hbad : BadMatch d' τ ρ := hm.2
    let A : Finset (Fin m) := τ.dom ∩ ρ.dom
    let B : Finset (Fin m) := ρ.dom \ τ.dom
    have hA_sub : A ⊆ τ.dom := Finset.inter_subset_left
    have hA_le_k : A.card ≤ k := by
      rw [← hsz, PartialInj.size]
      exact Finset.card_le_card Finset.inter_subset_right
    have hsdiff_add : (τ.dom \ ρ.dom).card + A.card = τ.size := by
      rw [PartialInj.size]
      exact Finset.card_sdiff_add_card_inter τ.dom ρ.dom
    have ha_lt : A.card < Bnd := by
      have := hbad.2
      dsimp only [Bnd]
      omega
    have hB_sub : B ⊆ Finset.univ \ τ.dom :=
      fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
    have hB_card : B.card = k - A.card := by
      have h1 := Finset.card_sdiff_add_card_inter ρ.dom τ.dom
      rw [Finset.inter_comm] at h1
      change B.card + A.card = ρ.size at h1
      rw [hsz] at h1
      omega
    ⟨⟨A.card, ha_lt⟩,
     ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, rfl⟩⟩,
     ⟨B, Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩⟩,
     ⟨fun ⟨i, hiB⟩ =>
        have hiρ : i ∈ ρ.dom := (Finset.mem_sdiff.mp hiB).1
        have hiτ : i ∉ τ.dom := (Finset.mem_sdiff.mp hiB).2
        let j := (ρ.toFun i).get ((PartialInj.mem_dom ρ i).mp hiρ)
        ⟨j, fun hj_ran => by
          obtain ⟨i', hi'⟩ := (PartialInj.mem_ran τ j).mp hj_ran
          have hjρ_eq : ρ.toFun i = some j := (Option.some_get ((PartialInj.mem_dom ρ i).mp hiρ)).symm
          have hj_ran_ρ : j ∈ ρ.ran := (PartialInj.mem_ran ρ j).mpr ⟨i, hjρ_eq⟩
          have hi'ρ : ρ.toFun i' = some j := hbad.1.2 j hj_ran_ρ i' hi'
          have hii' : i' = i := ρ.inj hi'ρ hjρ_eq
          exact hiτ (hii' ▸ (PartialInj.mem_dom_iff_exists τ i').mpr ⟨j, hi'⟩)⟩,
      by
        intro ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ heq
        have h1 : ρ.toFun i₁ = some ((ρ.toFun i₁).get ((PartialInj.mem_dom ρ i₁).mp
          (Finset.mem_sdiff.mp hi1).1)) := (Option.some_get _).symm
        have h2 : ρ.toFun i₂ = some ((ρ.toFun i₂).get ((PartialInj.mem_dom ρ i₂).mp
          (Finset.mem_sdiff.mp hi2).1)) := (Option.some_get _).symm
        have hval : (ρ.toFun i₁).get ((PartialInj.mem_dom ρ i₁).mp (Finset.mem_sdiff.mp hi1).1) =
            (ρ.toFun i₂).get ((PartialInj.mem_dom ρ i₂).mp (Finset.mem_sdiff.mp hi2).1) :=
          congrArg Subtype.val heq
        rw [hval] at h1
        exact Subtype.ext (ρ.inj h1 h2)⟩⟩
  have htoWit_inj : Function.Injective toWit := by
    intro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, hρ₂⟩ heq
    apply Subtype.ext
    apply PartialInj.ext
    funext i
    have hm1 := Finset.mem_filter.mp hρ₁
    have hm2 := Finset.mem_filter.mp hρ₂
    have hA : (toWit ⟨ρ₁, hρ₁⟩).2.1.val = (toWit ⟨ρ₂, hρ₂⟩).2.1.val :=
      congrArg (fun w : Wit => w.2.1.val) heq
    have hB : (toWit ⟨ρ₁, hρ₁⟩).2.2.1.val = (toWit ⟨ρ₂, hρ₂⟩).2.2.1.val :=
      congrArg (fun w : Wit => w.2.2.1.val) heq
    dsimp only [toWit] at hA hB
    let extractB : Wit → Fin m → Option (Fin n) := fun w i =>
      if hi : i ∈ w.2.2.1.val then some (w.2.2.2 ⟨i, hi⟩).val else none
    have hB_opt := congrArg (fun w => extractB w i) heq
    by_cases hiA : i ∈ τ.dom ∩ ρ₁.dom
    · have hiA2 : i ∈ τ.dom ∩ ρ₂.dom := hA ▸ hiA
      have hi1 : i ∈ ρ₁.dom := (Finset.mem_inter.mp hiA).2
      have hi2 : i ∈ ρ₂.dom := (Finset.mem_inter.mp hiA2).2
      have hs1 := hm1.2.1.1 i hi1
      have hs2 := hm2.2.1.1 i hi2
      have hne1 : ρ₁.toFun i ≠ none := fun h => by
        rw [PartialInj.mem_dom, h] at hi1; simp at hi1
      have hne2 : ρ₂.toFun i ≠ none := fun h => by
        rw [PartialInj.mem_dom, h] at hi2; simp at hi2
      rcases hs1 with hn | e1
      · exact False.elim ((PartialInj.mem_dom_iff_exists τ i).mp (Finset.mem_inter.mp hiA).1
          |>.elim fun j hj => by rw [hj] at hn; simp at hn)
      · rcases hs2 with hn | e2
        · exact False.elim ((PartialInj.mem_dom_iff_exists τ i).mp (Finset.mem_inter.mp hiA).1
            |>.elim fun j hj => by rw [hj] at hn; simp at hn)
        · exact e1.symm.trans e2
    · by_cases hiB : i ∈ ρ₁.dom \ τ.dom
      · have hiB2 : i ∈ ρ₂.dom \ τ.dom := hB ▸ hiB
        dsimp only [extractB, toWit] at hB_opt
        simp only [hiB, hiB2, ↓reduceDIte] at hB_opt
        have h1 : some ((ρ₁.toFun i).get ((PartialInj.mem_dom ρ₁ i).mp
            (Finset.mem_sdiff.mp hiB).1)) = ρ₁.toFun i := Option.some_get _
        have h2 : some ((ρ₂.toFun i).get ((PartialInj.mem_dom ρ₂ i).mp
            (Finset.mem_sdiff.mp hiB2).1)) = ρ₂.toFun i := Option.some_get _
        rw [← h1, ← h2]
        exact hB_opt
      · have hn1 : i ∉ ρ₁.dom := fun h => by
          by_cases ht : i ∈ τ.dom
          · exact hiA (Finset.mem_inter.mpr ⟨ht, h⟩)
          · exact hiB (Finset.mem_sdiff.mpr ⟨h, ht⟩)
        have hn2 : i ∉ ρ₂.dom := fun h => by
          by_cases ht : i ∈ τ.dom
          · exact hiA (hA.symm ▸ Finset.mem_inter.mpr ⟨ht, h⟩)
          · exact hiB (hB.symm ▸ Finset.mem_sdiff.mpr ⟨h, ht⟩)
        rw [toFun_eq_none_of_not_mem ρ₁ hn1, toFun_eq_none_of_not_mem ρ₂ hn2]
  have hcard := Fintype.card_le_of_injective toWit htoWit_inj
  rw [Fintype.card_coe] at hcard
  refine le_trans hcard ?_
  dsimp only [Wit]
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun a =>
    Fintype.card ((A : ↥(τ.dom.powersetCard a)) ×
      (B : ↥(((Finset.univ : Finset (Fin m)) \ τ.dom).powersetCard (k - a))) ×
      (↥B.val ↪ { j : Fin n // j ∉ τ.ran })))]
  apply Finset.sum_le_sum
  intro a _
  rw [Fintype.card_sigma]
  have hinner : ∀ A : ↥(τ.dom.powersetCard a),
      Fintype.card ((B : ↥(((Finset.univ : Finset (Fin m)) \ τ.dom).powersetCard (k - a))) ×
        (↥B.val ↪ { j : Fin n // j ∉ τ.ran })) =
      (m - τ.size).choose (k - a) * (n - τ.size).descFactorial (k - a) := by
    intro A
    rw [Fintype.card_sigma]
    have hterm : ∀ B : ↥(((Finset.univ : Finset (Fin m)) \ τ.dom).powersetCard (k - a)),
        Fintype.card (↥B.val ↪ { j : Fin n // j ∉ τ.ran }) =
          (n - τ.size).descFactorial (k - a) := by
      intro B
      rw [Fintype.card_embedding_eq, Fintype.card_coe, (Finset.mem_powersetCard.mp B.property).2]
      rw [card_not_mem_ran]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    rfl
  rw [Finset.sum_congr rfl fun A _ => hinner A]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    Finset.card_powersetCard, PartialInj.size]
  rw [← Nat.mul_assoc]

private theorem descFactorial_mul_pow_le {n k d' : Nat} (hkd : k + d' ≤ n) :
    (n - d').descFactorial k * n ^ d' ≤ n.descFactorial k * (n - k) ^ d' := by
  have h1 : n.descFactorial d' * (n - d').descFactorial k =
      n.descFactorial k * (n - k).descFactorial d' := by
    calc n.descFactorial d' * (n - d').descFactorial k
        = (n - d').descFactorial ((d' + k) - d') * n.descFactorial d' := by
            rw [Nat.add_sub_cancel_left, Nat.mul_comm]
      _ = n.descFactorial (d' + k) :=
            Nat.descFactorial_mul_descFactorial (Nat.le_add_right d' k)
      _ = n.descFactorial (k + d') := by rw [Nat.add_comm]
      _ = (n - k).descFactorial ((k + d') - k) * n.descFactorial k :=
            (Nat.descFactorial_mul_descFactorial (Nat.le_add_right k d')).symm
      _ = n.descFactorial k * (n - k).descFactorial d' := by
            rw [Nat.add_sub_cancel_left, Nat.mul_comm]
  have hprod : (n - k).descFactorial d' * n ^ d' ≤ (n - k) ^ d' * n.descFactorial d' := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have hpow1 : n ^ d' = ∏ _j ∈ Finset.range d', n := by simp
    have hpow2 : (n - k) ^ d' = ∏ _j ∈ Finset.range d', (n - k) := by simp
    rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro j hj
    have hj_lt : j < d' := Finset.mem_range.mp hj
    have hk : k ≤ n := by omega
    have hk_le : j ≤ n - k := by omega
    have hj_le : j ≤ n := by omega
    zify [hk, hk_le, hj_le]
    nlinarith
  have hpos : 0 < n.descFactorial d' := Nat.descFactorial_pos.mpr (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc (n - d').descFactorial k * n ^ d' * n.descFactorial d'
      = (n.descFactorial d' * (n - d').descFactorial k) * n ^ d' := by ring
    _ = n.descFactorial k * ((n - k).descFactorial d' * n ^ d') := by rw [h1]; ring
    _ ≤ n.descFactorial k * ((n - k) ^ d' * n.descFactorial d') :=
          Nat.mul_le_mul_left _ hprod
    _ = n.descFactorial k * (n - k) ^ d' * n.descFactorial d' := by ring

private theorem two_pow_div_eight_mul_le (n : Nat) (hn : 8 ≤ n) :
    let k := n / 2
    let d' := (n - k) / 2
    2 ^ (n / 8) * (n - k) ^ d' ≤ n ^ d' := by
  intro k d'
  have hnk : 2 * (n - k) ≤ n + 1 := by dsimp only [k]; omega
  have hsq : 2 * (n - k) ^ 2 ≤ n ^ 2 := by nlinarith
  have hpair : 2 ^ (d' / 2) * ((n - k) ^ 2) ^ (d' / 2) ≤ (n ^ 2) ^ (d' / 2) := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hsq (d' / 2)
  have hrem : (n - k) ^ (d' % 2) ≤ n ^ (d' % 2) :=
    Nat.pow_le_pow_left (Nat.sub_le n k) _
  have hcomb : 2 ^ (d' / 2) * (n - k) ^ d' ≤ n ^ d' := by
    have hdecomp : 2 * (d' / 2) + d' % 2 = d' := Nat.div_add_mod d' 2
    calc 2 ^ (d' / 2) * (n - k) ^ d'
        = 2 ^ (d' / 2) * (n - k) ^ (2 * (d' / 2) + d' % 2) := by rw [hdecomp]
      _ = (2 ^ (d' / 2) * ((n - k) ^ 2) ^ (d' / 2)) * (n - k) ^ (d' % 2) := by
            rw [pow_add, pow_mul]; ring
      _ ≤ (n ^ 2) ^ (d' / 2) * n ^ (d' % 2) := Nat.mul_le_mul hpair hrem
      _ = n ^ d' := by rw [← pow_mul, ← pow_add, hdecomp]
  have hle_exp : n / 8 ≤ d' / 2 := by dsimp only [d', k]; omega
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hle_exp)) hcomb

private theorem badMatchingSet_card_mul_exp_le {n : Nat} (hn : 8 ≤ n)
    (τ : PartialInj (n + 1) n) :
    let k := n / 2
    let d' := (n - k) / 2
    (badMatchingSet (n + 1) n k d' τ).card * 2 ^ (n / 8) ≤ (matchingSet (n + 1) n k).card := by
  intro k d'
  have hτ_le : τ.size ≤ n := by
    rw [← PartialInj.card_ran_eq_size]
    exact le_trans (Finset.card_le_univ τ.ran) (by simp)
  by_cases hr : d' ≤ τ.size
  · have hle_sum := badMatchingSet_card_le (m := n + 1) (n := n) (k := k) (d' := d') τ hr
    have hterm_le : ∀ a ∈ Finset.range (min k (τ.size - d') + 1),
        (n - τ.size).descFactorial (k - a) ≤ (n - d').descFactorial k := by
      intro a ha
      have ha_le : a ≤ min k (τ.size - d') := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hak : a ≤ k := le_trans ha_le (min_le_left _ _)
      have har : a ≤ τ.size - d' := le_trans ha_le (min_le_right _ _)
      have haτ : a ≤ τ.size := le_trans har (Nat.sub_le _ _)
      have hmul : (n - (τ.size - a)).descFactorial a * (n - τ.size).descFactorial (k - a) =
          (n - (τ.size - a)).descFactorial k := by
        have h := Nat.descFactorial_mul_descFactorial (k := a) (m := k)
          (n := n - (τ.size - a)) hak
        have hsub : n - (τ.size - a) - a = n - τ.size := by omega
        rw [hsub] at h
        rw [Nat.mul_comm, h]
      have hpos : 0 < (n - (τ.size - a)).descFactorial a :=
        Nat.descFactorial_pos.mpr (by omega)
      have hstep1 : (n - τ.size).descFactorial (k - a) ≤ (n - (τ.size - a)).descFactorial k := by
        rw [← hmul]
        exact Nat.le_mul_of_pos_left _ hpos
      exact le_trans hstep1 (Nat.descFactorial_le k (by omega))
    have hvand : ∑ a ∈ Finset.range (min k (τ.size - d') + 1),
        τ.size.choose a * ((n + 1) - τ.size).choose (k - a) ≤ (n + 1).choose k := by
      have h1 : ∑ a ∈ Finset.range (min k (τ.size - d') + 1),
          τ.size.choose a * ((n + 1) - τ.size).choose (k - a) ≤
          ∑ a ∈ Finset.range (k + 1), τ.size.choose a * ((n + 1) - τ.size).choose (k - a) := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      have hadd_eq : τ.size + ((n + 1) - τ.size) = n + 1 := by omega
      have h2 := Nat.add_choose_eq τ.size ((n + 1) - τ.size) k
      rw [hadd_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one] at h2
      dsimp only at h2
      exact le_trans h1 (le_of_eq h2.symm)
    have hbad_le : (badMatchingSet (n + 1) n k d' τ).card ≤
        (n + 1).choose k * (n - d').descFactorial k := by
      refine le_trans hle_sum ?_
      calc ∑ a ∈ Finset.range (min k (τ.size - d') + 1),
            τ.size.choose a * ((n + 1) - τ.size).choose (k - a) *
              (n - τ.size).descFactorial (k - a)
          ≤ ∑ a ∈ Finset.range (min k (τ.size - d') + 1),
              (τ.size.choose a * ((n + 1) - τ.size).choose (k - a)) * (n - d').descFactorial k :=
              Finset.sum_le_sum (fun a ha => Nat.mul_le_mul_left _ (hterm_le a ha))
        _ = (∑ a ∈ Finset.range (min k (τ.size - d') + 1),
              τ.size.choose a * ((n + 1) - τ.size).choose (k - a)) * (n - d').descFactorial k := by
              rw [← Finset.sum_mul]
        _ ≤ (n + 1).choose k * (n - d').descFactorial k := Nat.mul_le_mul_right _ hvand
    have hkd : k + d' ≤ n := by dsimp only [d', k]; omega
    have hdesc := descFactorial_mul_pow_le hkd
    have hexp := two_pow_div_eight_mul_le n hn
    have hnd_pos : 0 < n ^ d' := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hnd_pos
    calc (badMatchingSet (n + 1) n k d' τ).card * 2 ^ (n / 8) * n ^ d'
        ≤ (n + 1).choose k * (n - d').descFactorial k * (2 ^ (n / 8) * n ^ d') := by
            have := Nat.mul_le_mul_right (2 ^ (n / 8) * n ^ d') hbad_le
            linarith
      _ = (n + 1).choose k * ((n - d').descFactorial k * n ^ d') * 2 ^ (n / 8) := by ring
      _ ≤ (n + 1).choose k * (n.descFactorial k * (n - k) ^ d') * 2 ^ (n / 8) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hdesc
      _ = (n + 1).choose k * n.descFactorial k * (2 ^ (n / 8) * (n - k) ^ d') := by ring
      _ ≤ (n + 1).choose k * n.descFactorial k * n ^ d' :=
            Nat.mul_le_mul_left _ hexp
      _ ≤ (matchingSet (n + 1) n k).card * n ^ d' :=
            Nat.mul_le_mul_right _ (matchingSet_card_ge (n + 1) n k)
  · have hemp : badMatchingSet (n + 1) n k d' τ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      have hbad := (Finset.mem_filter.mp hρ).2.2
      have hle : (τ.dom \ ρ.dom).card ≤ τ.size := by
        rw [PartialInj.size]
        exact Finset.card_le_card Finset.sdiff_subset
      omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

private theorem exists_good_matching_of_small_budget {n : Nat} (hn : 8 ≤ n)
    (ts : List (PartialInj (n + 1) n)) (hts : ts.length < 2 ^ (n / 8)) :
    let k := n / 2
    let d' := (n - k) / 2
    ∃ ρ ∈ matchingSet (n + 1) n k, ∀ τ ∈ ts, ¬ BadMatch d' τ ρ := by
  intro k d'
  let badAll : Finset (PartialInj (n + 1) n) := ts.toFinset.biUnion (badMatchingSet (n + 1) n k d')
  have hbad_le : badAll.card * 2 ^ (n / 8) ≤ ts.length * (matchingSet (n + 1) n k).card := by
    have hbi := Finset.card_biUnion_le (s := ts.toFinset) (t := badMatchingSet (n + 1) n k d')
    calc badAll.card * 2 ^ (n / 8)
        ≤ (∑ τ ∈ ts.toFinset, (badMatchingSet (n + 1) n k d' τ).card) * 2 ^ (n / 8) :=
            Nat.mul_le_mul_right _ hbi
      _ = ∑ τ ∈ ts.toFinset, (badMatchingSet (n + 1) n k d' τ).card * 2 ^ (n / 8) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ _τ ∈ ts.toFinset, (matchingSet (n + 1) n k).card :=
            Finset.sum_le_sum (fun τ _ => badMatchingSet_card_mul_exp_le hn τ)
      _ = ts.toFinset.card * (matchingSet (n + 1) n k).card := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ts.length * (matchingSet (n + 1) n k).card :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le ts)
  have htot_pos : 0 < (matchingSet (n + 1) n k).card := by
    have h1 : 0 < (n + 1).choose k := Nat.choose_pos (by dsimp only [k]; omega)
    have h2 : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by dsimp only [k]; omega)
    exact lt_of_lt_of_le (Nat.mul_pos h1 h2) (matchingSet_card_ge (n + 1) n k)
  have hlt_card : badAll.card < (matchingSet (n + 1) n k).card := by
    have hlt_prod : badAll.card * 2 ^ (n / 8) < (matchingSet (n + 1) n k).card * 2 ^ (n / 8) := by
      have h1 := Nat.mul_lt_mul_of_pos_right hts htot_pos
      rw [Nat.mul_comm (2 ^ (n / 8))] at h1
      exact lt_of_le_of_lt hbad_le h1
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  have hsdiff_pos : 0 < ((matchingSet (n + 1) n k) \ badAll).card := by
    have hsub : badAll ⊆ matchingSet (n + 1) n k := by
      intro ρ hρ
      rw [Finset.mem_biUnion] at hρ
      obtain ⟨τ, _, hτ⟩ := hρ
      exact (Finset.mem_filter.mp hτ).1
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨ρ, hρ⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff] at hρ
  refine ⟨ρ, hρ.1, fun τ hτ hb => hρ.2 ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨τ, List.mem_toFinset.mpr hτ, Finset.mem_filter.mpr ⟨hρ.1, hb⟩⟩

private theorem toPartialInjPoly_support_card_le {R : Type} [CommRing R] {m n : Nat}
    (g : MvPolynomial (Fin (m * n)) R) :
    (toPartialInjPoly g).support.card ≤ g.support.card := by
  let isSingle : PartialInjPoly R m n → Prop :=
    fun u => u = 0 ∨ ∃ (π : PartialInj m n) (d : R), u = d • injBasis π
  have his_mulVar : ∀ (i : Fin m) (j : Fin n) {u : PartialInjPoly R m n},
      isSingle u → isSingle (mulVar i j u) := by
    intro i j u hu
    rcases hu with rfl | ⟨π, d, rfl⟩
    · exact Or.inl (map_zero _)
    · rw [map_smul, mulVar_injBasis]
      split_ifs with hc
      · exact Or.inr ⟨π.insertOrEq i j hc, d, rfl⟩
      · exact Or.inl (smul_zero d)
  have hmono_single : ∀ (e : Fin (m * n) →₀ Nat) (c : R),
      isSingle (toPartialInjPoly (MvPolynomial.monomial e c)) := by
    intro e c
    induction e using Finsupp.induction with
    | zero =>
        have hm0 : (MvPolynomial.monomial (0 : Fin (m * n) →₀ Nat) c :
            MvPolynomial (Fin (m * n)) R) = c • (1 : MvPolynomial (Fin (m * n)) R) := by
          rw [← MvPolynomial.C_apply, MvPolynomial.smul_eq_C_mul, mul_one]
        rw [hm0, map_smul, toPartialInjPoly_one]
        exact Or.inr ⟨PartialInj.empty m n, c, rfl⟩
    | single_add a b f ha hb ih =>
        clear ha hb
        induction b with
        | zero => simpa using ih
        | succ k ihk =>
            have hstep : Finsupp.single a (k + 1) + f =
                Finsupp.single a 1 + (Finsupp.single a k + f) := by
              rw [Finsupp.single_add a k 1, add_comm (Finsupp.single a k) (Finsupp.single a 1),
                add_assoc]
            have hmul : (MvPolynomial.monomial (Finsupp.single a (k + 1) + f) c :
                MvPolynomial (Fin (m * n)) R) =
                MvPolynomial.X a * MvPolynomial.monomial (Finsupp.single a k + f) c := by
              rw [hstep, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
            rw [hmul, toPartialInjPoly_X_var_mul]
            exact his_mulVar _ _ ihk
  have hmono_card : ∀ (e : Fin (m * n) →₀ Nat) (c : R),
      (toPartialInjPoly (MvPolynomial.monomial e c) : PartialInjPoly R m n).support.card ≤ 1 := by
    intro e c
    rcases hmono_single e c with hz | ⟨π, d, heq⟩
    · rw [hz]; simp
    · rw [heq]
      have hsub : (d • injBasis π : PartialInjPoly R m n).support ⊆ {π} := by
        intro σ hσ
        rw [Finset.mem_singleton]
        by_contra hne
        have h0 := Finsupp.mem_support_iff.mp hσ
        simp [injBasis, hne] at h0
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsum_card : ∀ s : Finset (Fin (m * n) →₀ Nat),
      (s.sum fun e => (toPartialInjPoly (MvPolynomial.monomial e (g.coeff e)) :
        PartialInjPoly R m n)).support.card ≤
        s.sum fun e => (toPartialInjPoly (MvPolynomial.monomial e (g.coeff e)) :
          PartialInjPoly R m n).support.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s hes ih =>
        rw [Finset.sum_insert hes, Finset.sum_insert hes]
        refine le_trans (Finset.card_le_card Finsupp.support_add) ?_
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
  have hrewrite : (toPartialInjPoly g : PartialInjPoly R m n) =
      g.support.sum fun e => toPartialInjPoly (MvPolynomial.monomial e (g.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum g, map_sum]
  rw [hrewrite]
  refine le_trans (hsum_card g.support) ?_
  calc g.support.sum (fun e =>
        (toPartialInjPoly (MvPolynomial.monomial e (g.coeff e)) :
          PartialInjPoly R m n).support.card)
      ≤ g.support.sum (fun _ => 1) := Finset.sum_le_sum fun e _ => hmono_card e (g.coeff e)
    _ = g.support.card := by simp

/-- **Theorem 2A (Impagliazzo–Pudlák–Sgall 1999 — Arbitrary-Field `PC` Monomial-Size Lower Bound
on degree-`≤ 2` `FPHP_n^{n+1}`):**
Over every `[Field F]`, every Polynomial Calculus refutation of `fphpAxioms F (n + 1) n`
contains at least `2 ^ (n / 8)` monomials (and therefore has syntactic size `≥ 2 ^ (n / 8)`). -/
theorem pc_fphp_exponential_monomial_size_lower_bound (F : Type) [Field F] (n : Nat)
    (π : PCProof F (fphpAxioms F (n + 1) n)) :
    2 ^ (n / 8) ≤ π.monomialCount := by
  by_cases hn8 : 8 ≤ n
  · by_contra hlt
    push Not at hlt
    let ts : List (PartialInj (n + 1) n) :=
      π.lines.flatMap fun l => (toPartialInjPoly (sparsePolyToMvPoly l.poly) :
        PartialInjPoly F (n + 1) n).support.toList
    have hts_len : ts.length ≤ π.monomialCount := by
      dsimp only [ts, PCProof.monomialCount]
      clear hlt
      induction π.lines with
      | nil => simp
      | cons l ls ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
            Finset.length_toList]
          have hc := toPartialInjPoly_support_card_le (sparsePolyToMvPoly l.poly :
            MvPolynomial (Fin ((n + 1) * n)) F)
          omega
    obtain ⟨ρ, hρ_mem, hρ_good⟩ :=
      exists_good_matching_of_small_budget hn8 ts (lt_of_le_of_lt hts_len hlt)
    have hρ_sz : ρ.size = n / 2 := (Finset.mem_filter.mp hρ_mem).2
    let k := n / 2
    let n' := n - k
    let m' := (n + 1) - k
    let d' := n' / 2
    have hP_card : Fintype.card { i : Fin (n + 1) // i ∉ ρ.dom } = m' := by
      rw [card_not_mem_dom, hρ_sz]
    have hH_card : Fintype.card { j : Fin n // j ∉ ρ.ran } = n' := by
      rw [card_not_mem_ran, hρ_sz]
    let eP := Fintype.equivFinOfCardEq hP_card
    let eH := Fintype.equivFinOfCardEq hH_card
    have hd1 : 1 ≤ d' := by dsimp only [d', n', k]; omega
    have hd2 : 2 * d' ≤ n' := by dsimp only [d', n', k]; omega
    have hbad_all : ∀ l ∈ π.lines, ∀ σ ∈ (restrictPoly F ρ eP eH
        (toPartialInjPoly (sparsePolyToMvPoly l.poly))).support, σ.size < d' := by
      intro l hl
      apply restrictPoly_support_size_lt
      intro τ hτ hc
      by_contra hge
      push Not at hge
      have hτ_ts : τ ∈ ts := List.mem_flatMap.mpr ⟨l, hl, Finset.mem_toList.mpr hτ⟩
      exact hρ_good τ hτ_ts ⟨hc, hge⟩
    have hz := restrict_valid_invariant F hd1 hd2 ρ eP eH [] π.lines (fun _ h => nomatch h)
      hbad_all π.valid (π.lines.getLast π.nonempty) (List.getLast_mem π.nonempty)
    rw [π.derives_one, toPartialInjPoly_one, restrictPoly_empty] at hz
    have hmem0 : (injBasis (PartialInj.empty m' n') : PartialInjPoly F m' n') ∈
        compSpace F m' n' 0 := by
      rw [compSpace]
      exact injBasis_mem_W_space F (π := PartialInj.empty m' n') (by simp [PartialInj.size])
    have hmemd : (injBasis (PartialInj.empty m' n') : PartialInjPoly F m' n') ∈
        compSpace F m' n' d' :=
      compSpace_mono F (Nat.zero_le d') hmem0
    rw [pigeonDanceReducePoly_eq_self_of_mem_compSpace F hd2 hmemd] at hz
    have h1 := congrArg (fun u : PartialInjPoly F m' n' => u (PartialInj.empty m' n')) hz
    simp [injBasis] at h1
  · have h0 : n / 8 = 0 := by omega
    rw [h0, Nat.pow_zero]
    let lst := π.lines.getLast π.nonempty
    have hlast_ne : (sparsePolyToMvPoly lst.poly : MvPolynomial (Fin ((n + 1) * n)) F) ≠ 0 := by
      rw [π.derives_one]
      exact one_ne_zero
    have hpos : 1 ≤ (sparsePolyToMvPoly lst.poly :
        MvPolynomial (Fin ((n + 1) * n)) F).support.card :=
      Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hlast_ne)
    have hmem_sum : (sparsePolyToMvPoly lst.poly :
        MvPolynomial (Fin ((n + 1) * n)) F).support.card ≤ π.monomialCount := by
      have hl : lst ∈ π.lines := List.getLast_mem π.nonempty
      dsimp only [PCProof.monomialCount]
      have hgen : ∀ (xs : List (PCLine F ((n + 1) * n))), lst ∈ xs →
          (sparsePolyToMvPoly lst.poly : MvPolynomial (Fin ((n + 1) * n)) F).support.card ≤
            (xs.map fun l => (sparsePolyToMvPoly l.poly :
              MvPolynomial (Fin ((n + 1) * n)) F).support.card).sum := by
        intro xs hx
        induction xs with
        | nil => nomatch hx
        | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hx with rfl | hm
            · omega
            · have := ih hm; omega
      exact hgen π.lines hl
    omega

/-- **Theorem 2B (Arbitrary-Field `PC` Exponential Monomial-Size Lower Bound on `PHP_n`):**
Over every `[Field F]`, every `PC` refutation of `phpCNF n` has `monomialCount ≥ 2 ^ n` (and
every `PC` refutation of `phpCNFM (n + 1) n` has `monomialCount ≥ 2 ^ n`). -/
theorem pc_php_exponential_monomial_size_lower_bound (F : Type) [Field F] (n : Nat)
    (π : PCProof F (cnfToPolySystem F (phpCNF n))) :
    2 ^ n ≤ π.monomialCount :=
  pc_phpCNF_monomialCount_ge_exp (m := n + 1) (n := n) π

private theorem toPartialInjPoly_mul_var_right {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) (v : Fin (m * n)) :
    toPartialInjPoly (p * MvPolynomial.X v) =
      mulVar (varPigeon v) (varHole v) (toPartialInjPoly p) := by
  rw [mul_comm p (MvPolynomial.X v), toPartialInjPoly_X_var_mul]

private theorem toPartialInjPoly_mul_boolAxiom {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) (v : Fin (m * n)) :
    (toPartialInjPoly (p * (boolAxiomCircuit R v).toMvPoly) : PartialInjPoly R m n) = 0 := by
  rw [toMvPoly_boolAxiomCircuit, mul_sub, map_sub, pow_two, ← mul_assoc,
    toPartialInjPoly_mul_var_right, toPartialInjPoly_mul_var_right, mulVar_idemp, sub_self]

private theorem toPartialInjPoly_mul_X_idx {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) (i : Fin m) (j : Fin n) :
    toPartialInjPoly (p * MvPolynomial.X (phpVarIdx m n i j)) =
      mulVar i j (toPartialInjPoly p) := by
  rw [mul_comm p (MvPolynomial.X (phpVarIdx m n i j)), toPartialInjPoly_X_mul]

private theorem toPartialInjPoly_mul_fphpCol {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j : Fin n) :
    (toPartialInjPoly (p * (fphpColCircuit R m n i₁ i₂ j).toMvPoly) :
      PartialInjPoly R m n) = 0 := by
  rw [toMvPoly_fphpColCircuit, ← mul_assoc, toPartialInjPoly_mul_X_idx,
    toPartialInjPoly_mul_X_idx, mulVar_col_zero hne.symm]

private theorem toPartialInjPoly_mul_fphpFunc {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) (i : Fin m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    (toPartialInjPoly (p * (fphpFuncCircuit R m n i j₁ j₂).toMvPoly) :
      PartialInjPoly R m n) = 0 := by
  rw [toMvPoly_fphpFuncCircuit, ← mul_assoc, toPartialInjPoly_mul_X_idx,
    toPartialInjPoly_mul_X_idx, mulVar_func_zero i hne.symm]

private theorem toPartialInjPoly_mul_fphpPigeon {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) (i : Fin m) :
    (toPartialInjPoly (p * (fphpPigeonCircuit R m n i).toMvPoly) : PartialInjPoly R m n) =
      toPartialInjPoly p - mulAllJH Finset.univ i (toPartialInjPoly p) := by
  rw [toMvPoly_fphpPigeonCircuit, mul_sub, mul_one, map_sub, Finset.mul_sum, map_sum]
  congr 1
  unfold mulAllJH
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  exact toPartialInjPoly_mul_X_idx p i j

private theorem toPartialInjPoly_mul_prod_one_sub {R : Type} [CommRing R] {m n : Nat}
    (p : MvPolynomial (Fin (m * n)) R) (i : Fin m) :
    ∀ js : List (Fin n), js.Nodup →
      (toPartialInjPoly
        (p * (js.map fun j => 1 - MvPolynomial.X (phpVarIdx m n i j)).prod) :
          PartialInjPoly R m n) =
        toPartialInjPoly p - (js.map fun j => mulVar (R := R) i j (toPartialInjPoly p)).sum
  | [], _ => by simp
  | j :: js, hnodup => by
      have hnd := List.nodup_cons.mp hnodup
      have ih := toPartialInjPoly_mul_prod_one_sub p i js hnd.2
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hre : p * ((1 - MvPolynomial.X (phpVarIdx m n i j)) *
          (js.map fun j' => 1 - MvPolynomial.X (phpVarIdx m n i j')).prod) =
          p * (js.map fun j' => 1 - MvPolynomial.X (phpVarIdx m n i j')).prod -
          (p * (js.map fun j' => 1 - MvPolynomial.X (phpVarIdx m n i j')).prod) *
            MvPolynomial.X (phpVarIdx m n i j) := by ring
      rw [hre, map_sub, toPartialInjPoly_mul_X_idx, ih, map_sub]
      have hkill : mulVar (R := R) i j ((js.map fun j' =>
          mulVar (R := R) i j' (toPartialInjPoly p)).sum) = 0 := by
        rw [map_list_sum, List.map_map]
        apply List.sum_eq_zero
        intro u hu
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hu
        have hne : j ≠ j' := fun heq => hnd.1 (heq ▸ hj')
        exact mulVar_func_zero (R := R) i hne _
      rw [hkill, sub_zero]
      abel

private theorem list_sum_axPolys_eq_take {R : Type} [CommRing R] {m n : Nat}
    (axioms : List (AlgCircuit R (m * n))) (ps : List (SparsePoly R (m * n)))
    (hlen : ps.length = axioms.length) (hm_le : m ≤ axioms.length)
    (hhead : ∀ i : Fin m,
      (toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega)) *
        (axioms[i.val]'(by omega)).toMvPoly) : PartialInjPoly R m n) =
      toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega))) -
        mulAllJH Finset.univ i
          (toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega)))))
    (htail : ∀ C ∈ axioms.drop m, ∀ p : SparsePoly R (m * n),
      (toPartialInjPoly (sparsePolyToMvPoly p * C.toMvPoly) : PartialInjPoly R m n) = 0) :
    ((List.finRange axioms.length).map fun j =>
      (toPartialInjPoly (sparsePolyToMvPoly (ps[j.val]'(by rw [hlen]; exact j.isLt)) *
        (axioms[j.val]'j.isLt).toMvPoly) : PartialInjPoly R m n)).sum =
      ∑ i : Fin m,
        (toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega))) -
          mulAllJH Finset.univ i
            (toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega))))) := by
  let f : SparsePoly R (m * n) → AlgCircuit R (m * n) → PartialInjPoly R m n :=
    fun p c => toPartialInjPoly (sparsePolyToMvPoly p * c.toMvPoly)
  have hzip : ((List.finRange axioms.length).map fun j =>
      f (ps[j.val]'(by rw [hlen]; exact j.isLt)) (axioms[j.val]'j.isLt)) =
      List.zipWith f ps axioms := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k h1 h2
      simp [f]
  have hlen_t : (ps.take m).length = (axioms.take m).length := by
    simp [List.length_take, hlen]
  have hsplit : List.zipWith f ps axioms =
      List.zipWith f (ps.take m) (axioms.take m) ++
        List.zipWith f (ps.drop m) (axioms.drop m) := by
    conv_lhs => rw [← List.take_append_drop m ps, ← List.take_append_drop m axioms]
    exact List.zipWith_append hlen_t
  have hdrop0 : (List.zipWith f (ps.drop m) (axioms.drop m)).sum = 0 := by
    apply List.sum_eq_zero
    intro u hu
    have hmem_snd : ∃ p ∈ ps.drop m, ∃ c ∈ axioms.drop m, f p c = u := by
      clear hzip hsplit hlen_t hhead
      generalize ps.drop m = xs at hu
      generalize axioms.drop m = ys at hu
      induction xs generalizing ys with
      | nil => cases ys <;> simp at hu
      | cons x xs ih =>
          cases ys with
          | nil => simp at hu
          | cons y ys =>
              simp only [List.zipWith_cons_cons, List.mem_cons] at hu
              rcases hu with rfl | hm
              · exact ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩
              · obtain ⟨p, hp, c, hc, rfl⟩ := ih ys hm
                exact ⟨p, List.mem_cons_of_mem x hp, c, List.mem_cons_of_mem y hc, rfl⟩
    obtain ⟨p, _, c, hc, rfl⟩ := hmem_snd
    exact htail c hc p
  have hhead_list : List.zipWith f (ps.take m) (axioms.take m) =
      (List.finRange m).map fun i : Fin m =>
        (toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega))) -
          mulAllJH Finset.univ i
            (toPartialInjPoly (sparsePolyToMvPoly (ps[i.val]'(by rw [hlen]; omega))))) := by
    apply List.ext_getElem
    · simp [List.length_take, hlen, hm_le]
    · intro k h1 h2
      simp only [List.getElem_zipWith, List.getElem_take, List.getElem_map, List.getElem_finRange]
      have hk_m : k < m := by simpa using h2
      exact hhead ⟨k, hk_m⟩
  rw [hzip, hsplit, List.sum_append, hdrop0, add_zero, hhead_list]
  let s : Finset (Fin m) := ⟨↑(List.finRange m), List.nodup_finRange m⟩
  have hs : s = Finset.univ := by
    ext x
    change x ∈ (↑(List.finRange m) : Multiset (Fin m)) ↔ x ∈ Finset.univ
    simp
  rw [← hs, Finset.sum_eq_multiset_sum]
  rfl

private theorem ns_exponential_size_driver (F : Type) [Field F] (n : Nat)
    (axioms : List (AlgCircuit F ((n + 1) * n)))
    (hlen_ge : n + 1 ≤ axioms.length)
    (hhead : ∀ (i : Fin (n + 1)) (p : SparsePoly F ((n + 1) * n)),
      (toPartialInjPoly (sparsePolyToMvPoly p * (axioms[i.val]'(by omega)).toMvPoly) :
        PartialInjPoly F (n + 1) n) =
      toPartialInjPoly (sparsePolyToMvPoly p) -
        mulAllJH Finset.univ i (toPartialInjPoly (sparsePolyToMvPoly p)))
    (htail : ∀ C ∈ axioms.drop (n + 1), ∀ p : SparsePoly F ((n + 1) * n),
      (toPartialInjPoly (sparsePolyToMvPoly p * C.toMvPoly) : PartialInjPoly F (n + 1) n) = 0)
    (π : NSProof F axioms) :
    2 ^ (n / 8) ≤ π.size := by
  by_cases hn8 : 8 ≤ n
  · by_contra hlt
    push Not at hlt
    let p_fn : Fin (n + 1) → PartialInjPoly F (n + 1) n := fun i =>
      toPartialInjPoly (sparsePolyToMvPoly (π.axPolys[i.val]'(by rw [π.axLen]; omega)))
    let ts : List (PartialInj (n + 1) n) :=
      (List.finRange (n + 1)).flatMap fun i => (p_fn i).support.toList
    have hts_len : ts.length ≤ π.size := by
      have htake_le : ((List.finRange (n + 1)).map fun i => (p_fn i).support.card).sum ≤
          (π.axPolys.map SparsePoly.symbolSize).sum := by
        have hmap_le : ((List.finRange (n + 1)).map fun i => (p_fn i).support.card).sum ≤
            ((List.finRange (n + 1)).map fun i =>
              (π.axPolys[i.val]'(by rw [π.axLen]; omega)).symbolSize).sum := by
          apply List.sum_le_sum
          intro i _
          refine le_trans (toPartialInjPoly_support_card_le _) ?_
          exact le_trans (sparsePoly_support_card_le_length _)
            (sparsePoly_length_le_symbolSize _)
        have hsum_take : ∀ (xs : List (SparsePoly F ((n + 1) * n))) (m : Nat) (hm : m ≤ xs.length),
            ((List.finRange m).map fun i : Fin m =>
              (xs[i.val]'(lt_of_lt_of_le i.isLt hm)).symbolSize).sum ≤
            (xs.map SparsePoly.symbolSize).sum := by
          intro xs m hm
          have htake : List.map (fun i : Fin m =>
              (xs[i.val]'(lt_of_lt_of_le i.isLt hm)).symbolSize) (List.finRange m) =
              (xs.take m).map SparsePoly.symbolSize := by
            apply List.ext_getElem
            · simp [List.length_take, hm]
            · intro j h1 h2
              simp [List.getElem_take]
          rw [htake]
          have hsp := List.take_append_drop m xs
          conv_rhs => rw [← hsp, List.map_append, List.sum_append]
          omega
        exact le_trans hmap_le (hsum_take π.axPolys (n + 1) (by rw [π.axLen]; exact hlen_ge))
      have hts_eq : ts.length = ((List.finRange (n + 1)).map fun i => (p_fn i).support.card).sum := by
        dsimp only [ts]
        clear htake_le hlt
        induction (List.finRange (n + 1)) with
        | nil => simp
        | cons i is ih =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
              Finset.length_toList, ih]
      have hsz_ge : (π.axPolys.map SparsePoly.symbolSize).sum ≤ π.size := by
        unfold NSProof.size
        omega
      omega
    obtain ⟨ρ, hρ_mem, hρ_good⟩ :=
      exists_good_matching_of_small_budget hn8 ts (lt_of_le_of_lt hts_len hlt)
    have hρ_sz : ρ.size = n / 2 := (Finset.mem_filter.mp hρ_mem).2
    let k := n / 2
    let n' := n - k
    let m' := (n + 1) - k
    let d' := n' / 2
    have hP_card : Fintype.card { i : Fin (n + 1) // i ∉ ρ.dom } = m' := by
      rw [card_not_mem_dom, hρ_sz]
    have hH_card : Fintype.card { j : Fin n // j ∉ ρ.ran } = n' := by
      rw [card_not_mem_ran, hρ_sz]
    let eP := Fintype.equivFinOfCardEq hP_card
    let eH := Fintype.equivFinOfCardEq hH_card
    have hd1 : 1 ≤ d' := by dsimp only [d', n', k]; omega
    have hd2 : 2 * d' ≤ n' := by dsimp only [d', n', k]; omega
    have hred : (toPartialInjPoly (1 : MvPolynomial (Fin ((n + 1) * n)) F) :
        PartialInjPoly F (n + 1) n) =
        ∑ i : Fin (n + 1), (p_fn i - mulAllJH Finset.univ i (p_fn i)) := by
      have hsum := congrArg toPartialInjPoly (π.sum_eq_one MvPolynomial.C MvPolynomial.X)
      rw [map_add, map_list_sum, map_list_sum] at hsum
      have hbool0 : ((List.finRange ((n + 1) * n)).map fun v =>
          (toPartialInjPoly (sparsePolyToMvPoly (π.boolPolys v) *
            (boolAxiomCircuit F v).toMvPoly) : PartialInjPoly F (n + 1) n)).sum = 0 := by
        apply List.sum_eq_zero
        intro u hu
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        exact toPartialInjPoly_mul_boolAxiom _ v
      have hax1 : ((List.finRange axioms.length).map fun j =>
          (toPartialInjPoly (sparsePolyToMvPoly
            (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
            (axioms[j.val]'j.isLt).toMvPoly) : PartialInjPoly F (n + 1) n)).sum =
          ∑ i : Fin (n + 1), (p_fn i - mulAllJH Finset.univ i (p_fn i)) :=
        list_sum_axPolys_eq_take axioms π.axPolys π.axLen hlen_ge
          (fun i => hhead i (π.axPolys[i.val]'(by rw [π.axLen]; omega))) htail
      have hmap1 : (List.finRange axioms.length).map (fun j =>
          (toPartialInjPoly ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom
            MvPolynomial.C MvPolynomial.X *
            (axioms[j.val]'j.isLt).evalHom MvPolynomial.C MvPolynomial.X) :
            PartialInjPoly F (n + 1) n)) =
          (List.finRange axioms.length).map (fun j =>
            (toPartialInjPoly (sparsePolyToMvPoly
              (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
              (axioms[j.val]'j.isLt).toMvPoly) : PartialInjPoly F (n + 1) n)) := rfl
      have hmap2 : (List.finRange ((n + 1) * n)).map (fun v =>
          (toPartialInjPoly ((π.boolPolys v).evalHom MvPolynomial.C MvPolynomial.X *
            (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) : PartialInjPoly F (n + 1) n)) =
          (List.finRange ((n + 1) * n)).map (fun v =>
            (toPartialInjPoly (sparsePolyToMvPoly (π.boolPolys v) *
              (boolAxiomCircuit F v).toMvPoly) : PartialInjPoly F (n + 1) n)) := by
        apply List.map_congr_left
        intro v _
        rw [← toMvPoly_boolAxiomCircuit]
        rfl
      simp only [List.map_map, Function.comp_def] at hsum
      rw [hmap1, hmap2, hax1, hbool0, add_zero] at hsum
      exact hsum.symm
    have h1_mem : (injBasis (PartialInj.empty m' n') : PartialInjPoly F m' n') ∈
        M_space F m' n' d' := by
      have hsum := congrArg (restrictPoly F ρ eP eH) hred
      rw [toPartialInjPoly_one, restrictPoly_empty, map_sum] at hsum
      rw [hsum]
      apply Submodule.sum_mem
      intro i _
      apply restrictPoly_sub_mulAllJH_mem_M F ρ eP eH i
      apply restrictPoly_support_size_lt
      intro τ hτ hc
      by_contra hge
      push Not at hge
      have hτ_ts : τ ∈ ts := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, Finset.mem_toList.mpr hτ⟩
      exact hρ_good τ hτ_ts ⟨hc, hge⟩
    exact one_not_mem_M_space F hd2 h1_mem
  · have h0 : n / 8 = 0 := by omega
    rw [h0, Nat.pow_zero]
    unfold NSProof.size
    omega

/-- **Theorem 2C (BIKPP 1996 / IPS 1999 — Arbitrary-Field `NS` Size Lower Bound on `FPHP_n^{n+1}`):**
Over every `[Field F]`, every Nullstellensatz refutation of `fphpAxioms F (n + 1) n` has syntactic
monomial size at least `2 ^ (n / 8)`. -/
theorem ns_fphp_exponential_size_lower_bound (F : Type) [Field F] (n : Nat)
    (π : NSProof F (fphpAxioms F (n + 1) n)) :
    2 ^ (n / 8) ≤ π.size := by
  let axioms := fphpAxioms F (n + 1) n
  have hlen : n + 1 ≤ axioms.length := by
    simp [axioms, fphpAxioms, fphpPigeonBlock]
  refine ns_exponential_size_driver F n axioms hlen ?_ ?_ π
  · intro i p
    have hi := i.isLt
    have hget : axioms[i.val]'(by
        simp only [axioms, fphpAxioms, List.length_append, fphpPigeonBlock, List.length_map,
          List.length_finRange]
        omega) = fphpPigeonCircuit F (n + 1) n i := by
      have hlt1 : i.val < (fphpPigeonBlock F (n + 1) n ++ fphpColBlock F (n + 1) n).length := by
        simp only [List.length_append, fphpPigeonBlock, List.length_map, List.length_finRange]
        omega
      have hlt0 : i.val < (fphpPigeonBlock F (n + 1) n).length := by
        simp [fphpPigeonBlock]
        omega
      simp only [axioms, fphpAxioms]
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt0]
      simp [fphpPigeonBlock]
    rw [hget]
    exact toPartialInjPoly_mul_fphpPigeon _ i
  · intro C hC p
    have hdrop : axioms.drop (n + 1) =
        fphpColBlock F (n + 1) n ++ fphpFuncBlock F (n + 1) n := by
      dsimp only [axioms, fphpAxioms]
      rw [List.append_assoc, List.drop_left' (by simp [fphpPigeonBlock])]
    rw [hdrop] at hC
    rcases List.mem_append.mp hC with hcol | hfunc
    · unfold fphpColBlock at hcol
      obtain ⟨i₁, _, hcol1⟩ := List.mem_flatMap.mp hcol
      obtain ⟨i₂, h2m, hcol2⟩ := List.mem_flatMap.mp hcol1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcol2
      have hlt : i₁.val < i₂.val := by simpa using (List.mem_filter.mp h2m).2
      exact toPartialInjPoly_mul_fphpCol _ (fun heq => by subst heq; omega) j
    · unfold fphpFuncBlock at hfunc
      obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hfunc
      obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
      obtain ⟨j₂, h2m, rfl⟩ := List.mem_map.mp hf2
      have hlt : j₁.val < j₂.val := by simpa using (List.mem_filter.mp h2m).2
      exact toPartialInjPoly_mul_fphpFunc _ i (fun heq => by subst heq; omega)

/-- **Theorem 2D (BIKPP 1996 / IPS 1999 — Arbitrary-Field `NS` Size Lower Bound on `PHP_n`):**
Over every `[Field F]`, every Nullstellensatz refutation of `cnfToPolySystem F (phpCNF n)` has
syntactic monomial size at least `2 ^ (n / 8)`. -/
theorem ns_php_exponential_size_lower_bound (F : Type) [Field F] (n : Nat)
    (π : NSProof F (cnfToPolySystem F (phpCNF n))) :
    2 ^ (n / 8) ≤ π.size := by
  let axioms := cnfToPolySystem F (phpCNF n)
  have hlen : n + 1 ≤ axioms.length := by
    simp [axioms, cnfToPolySystem, phpCNF]
  refine ns_exponential_size_driver F n axioms hlen ?_ ?_ π
  · intro i p
    have hi := i.isLt
    have hget : axioms[i.val]'(by
        simp only [axioms, cnfToPolySystem, phpCNF, List.length_map, List.length_append,
          List.length_finRange]
        omega) =
        clauseToCircuit F ((List.finRange n).map fun j =>
          (⟨phpVarIdx (n + 1) n i j, true⟩ : Lit ((n + 1) * n))) := by
      have hlt0 : i.val < ((List.finRange (n + 1)).map (phpTotalityClause n)).length := by
        simp [hi]
      simp only [axioms, cnfToPolySystem, phpCNF, List.getElem_map]
      rw [List.getElem_append_left hlt0]
      simp only [List.getElem_map, List.getElem_finRange, phpTotalityClause]
      congr 1
    rw [hget]
    have hmv : (clauseToCircuit F ((List.finRange n).map fun j =>
        (⟨phpVarIdx (n + 1) n i j, true⟩ : Lit ((n + 1) * n)))).toMvPoly =
        ((List.finRange n).map fun j =>
          1 - MvPolynomial.X (phpVarIdx (n + 1) n i j)).prod := by
      conv_lhs => unfold AlgCircuit.toMvPoly
      rw [evalHom_clauseToCircuit]
      simp [List.map_map, Function.comp_def]
    rw [hmv, toPartialInjPoly_mul_prod_one_sub _ i (List.finRange n) (List.nodup_finRange n)]
    congr 1
    unfold mulAllJH
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    let s : Finset (Fin n) := ⟨↑(List.finRange n), List.nodup_finRange n⟩
    have hs : s = Finset.univ := by
      ext x
      change x ∈ (↑(List.finRange n) : Multiset (Fin n)) ↔ x ∈ Finset.univ
      simp
    rw [← hs, Finset.sum_eq_multiset_sum]
    rfl
  · intro C hC p
    have hdrop : axioms.drop (n + 1) =
        (((List.finRange (n + 1)).flatMap fun i₁ =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j =>
              [⟨phpVar n i₁ j, false⟩, ⟨phpVar n i₂ j, false⟩]).map
          (clauseToCircuit F)) := by
      have hlen1 : ((List.finRange (n + 1)).map (phpTotalityClause n)).length = n + 1 := by simp
      simp only [axioms, cnfToPolySystem, phpCNF, ← List.map_drop]
      rw [List.drop_left' hlen1]
      simp [phpInjectivityClause]
    rw [hdrop] at hC
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hC
    obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hcl
    obtain ⟨i₂, h2m, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    have hlt : i₁.val < i₂.val := by simpa using (List.mem_filter.mp h2m).2
    have hmv : (clauseToCircuit F [(⟨phpVar n i₁ j, false⟩ : Lit ((n + 1) * n)),
        ⟨phpVar n i₂ j, false⟩]).toMvPoly =
        (fphpColCircuit F (n + 1) n i₁ i₂ j).toMvPoly := by
      conv_lhs => unfold AlgCircuit.toMvPoly
      rw [evalHom_clauseToCircuit, toMvPoly_fphpColCircuit]
      simp [phpVarIdx_succ_eq_phpVar]
    rw [hmv]
    exact toPartialInjPoly_mul_fphpCol _ (fun heq => by subst heq; omega) j

/-! ## Section 4: Unconditional `NS_F, PC_F ⊊_p IPS_LIN_F` Separations & `CP` / `TC⁰`-Frege Bridge -/

private theorem exp_div_eight_dominates_poly (K C : Nat) :
    ∃ n : Nat, C * (n + 2) ^ K < 2 ^ (n / 8) := by
  obtain ⟨m, _, hm⟩ := exp_dominates_poly K (C * 8 ^ K)
  refine ⟨8 * m, ?_⟩
  have hdiv : (8 * m) / 8 = m := by omega
  rw [hdiv]
  calc C * (8 * m + 2) ^ K ≤ C * (8 ^ K * (m + 2) ^ K) := by
        rw [← Nat.mul_pow]; exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) K)
    _ = C * 8 ^ K * (m + 2) ^ K := by ring
    _ < 2 ^ m := hm

private theorem php_linIPS_poly_of_field (F : Type) [Field F] :
    ∃ C K : Nat, ∀ n : Nat, ∃ π : LinearIPSProof F (cnfToPolySystem F (phpCNF n)),
      π.size ≤ C * (n + 2) ^ K :=
  php_poly_of_p_simulates_tc0_frege (Nat.le_refl 1)
    (pSimulates_trans (ips_p_simulates_pkFrege F).2 (frege_p_simulates_tc0_frege 1))

private theorem not_pSimulates_of_php_poly_vs_exp_div8 {S T : CNFProofSystem}
    (hT : ∃ C K : Nat, ∀ n : Nat, ∃ π : T.Proof (phpCNF n), T.size π ≤ C * (n + 2) ^ K)
    (hS : ∀ n : Nat, ∀ π : S.Proof (phpCNF n), 2 ^ (n / 8) ≤ S.size π) :
    ¬ PSimulates S T := by
  intro ⟨c, k, hsim⟩
  obtain ⟨C, K, hpoly⟩ := hT
  obtain ⟨n, hn⟩ := exp_div_eight_dominates_poly ((K + 3) * k) (c * (C + 5) ^ k)
  obtain ⟨πT, hπT⟩ := hpoly n
  obtain ⟨πS, hπS⟩ := hsim πT
  have hb : 1 ≤ n + 2 := by omega
  have hT_bd := le_trans hπT (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hb (show K ≤ K + 3 by omega)))
  have hcnf_bd := le_trans (cnfSize_phpCNF_le n)
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hb (show 3 ≤ K + 3 by omega)))
  have hvar_bd := le_trans (show (n + 1) * n + 2 ≤ (n + 2) ^ 2 by nlinarith)
    (Nat.pow_le_pow_right hb (show 2 ≤ K + 3 by omega))
  have hZ : T.size πT + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ (C + 5) * (n + 2) ^ (K + 3) := by
    have hsum : C * (n + 2) ^ (K + 3) + 4 * (n + 2) ^ (K + 3) + (n + 2) ^ (K + 3) =
        (C + 5) * (n + 2) ^ (K + 3) := by ring
    linarith
  have hpow : c * (T.size πT + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k ≤
      c * (C + 5) ^ k * (n + 2) ^ ((K + 3) * k) := by
    have hmul := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
    rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hmul
  have hlb := hS n πS
  omega

/-- Over every `[Field F]`, Nullstellensatz (`NS_F`) cannot `p`-simulate `IPS_LIN_F`. -/
theorem ns_cannot_p_simulate_linearIPS (F : Type) [Field F] :
    ¬ PSimulates (nsCNFSystem F) (linearIPSCNFSystem F) :=
  not_pSimulates_of_php_poly_vs_exp_div8 (php_linIPS_poly_of_field F)
    (ns_php_exponential_size_lower_bound F)

private theorem pc_php_exp_div8_lb (F : Type) [Field F] (n : Nat)
    (π : (pcCNFSystem F).Proof (phpCNF n)) : 2 ^ (n / 8) ≤ (pcCNFSystem F).size π :=
  le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 8))
    (le_trans (pc_php_exponential_monomial_size_lower_bound F n π) π.monomialCount_le_size)

/-- Over every `[Field F]`, Polynomial Calculus (`PC_F`) cannot `p`-simulate `IPS_LIN_F`. -/
theorem pc_cannot_p_simulate_linearIPS (F : Type) [Field F] :
    ¬ PSimulates (pcCNFSystem F) (linearIPSCNFSystem F) :=
  not_pSimulates_of_php_poly_vs_exp_div8 (php_linIPS_poly_of_field F) (pc_php_exp_div8_lb F)

/-- Over every `[Field F]`, Polynomial Calculus (`PC_F`) cannot `p`-simulate `IPS_F`. -/
theorem pc_cannot_p_simulate_ips (F : Type) [Field F] :
    ¬ PSimulates (pcCNFSystem F) (ipsCNFSystem F) :=
  not_pSimulates_of_php_poly_vs_exp_div8
    (php_poly_of_p_simulates_tc0_frege (Nat.le_refl 1)
      (pSimulates_trans (ips_p_simulates_pkFrege F).1 (frege_p_simulates_tc0_frege 1)))
    (pc_php_exp_div8_lb F)

/-- Over `Rat`, `IPS_LIN` refutes `fphpAxioms Rat (n + 1) n` in size `≤ 6144 * (n + 2) ^ 10`. -/
theorem linearIPS_proves_fphp_poly_size_rat (n : Nat) :
    ∃ π : LinearIPSProof Rat (fphpAxioms Rat (n + 1) n), π.size ≤ 6144 * (n + 2) ^ 10 := by
  obtain ⟨π, hπ⟩ := linearIPS_proves_php_poly_size n
  refine ⟨linearIPS_phpCNF_to_fphpAxioms n π, le_trans (linearIPS_phpCNF_to_fphpAxioms_size_le n π) ?_⟩
  exact le_trans (Nat.mul_le_mul_left _ hπ) (le_of_eq (by ring))

/-- **Theorem 3 (Unconditional Strict Separations `NS_F, PC_F ⊊_p IPS_LIN_F` & Hierarchy):**
Across every `[Field F]`, proves `NS_F ⊊_p IPS_LIN_F`, `PC_F ⊊_p IPS_LIN_F`, `PC_F ⊊_p IPS_F`,
`IPS_LIN_F ≥_p PK, Frege`, `2^{Ω(n)}` `NS_F`/`PC_F` lower bounds on `FPHP_n^{n+1}` and `PHP_n`,
poly-size arbitrary-field `IPS_LIN_F` refutations, and explicit `Rat` (`512*(n+2)^6`, `6144*(n+2)^10`),
`IPS` (`49*(n+2)^3`), `CP` (`3*(n+1)^3`), and `TC⁰`-Frege (`1000000*(n+2)^11`) upper bounds. -/
theorem ips_lin_exponentially_beats_ns_and_pc_on_php :
    (∀ (F : Type) [Field F],
      (PSimulates (linearIPSCNFSystem F) (nsCNFSystem F) ∧ ¬ PSimulates (nsCNFSystem F) (linearIPSCNFSystem F)) ∧
      (PSimulates (linearIPSCNFSystem F) (pcCNFSystem F) ∧ ¬ PSimulates (pcCNFSystem F) (linearIPSCNFSystem F)) ∧
      (PSimulates (ipsCNFSystem F) (pcCNFSystem F) ∧ ¬ PSimulates (pcCNFSystem F) (ipsCNFSystem F)) ∧
      (PSimulates (linearIPSCNFSystem F) pkFregeSystem ∧ PSimulates (linearIPSCNFSystem F) fregeSymbolSystem) ∧
      ((∀ n : Nat, ∀ π : NSProof F (fphpAxioms F (n + 1) n), 2 ^ (n / 8) ≤ π.size) ∧
       (∀ n : Nat, ∀ π : PCProof F (fphpAxioms F (n + 1) n), 2 ^ (n / 8) ≤ π.monomialCount)) ∧
      ((∀ n : Nat, ∀ π : NSProof F (cnfToPolySystem F (phpCNF n)), 2 ^ (n / 8) ≤ π.size) ∧
       (∀ n : Nat, ∀ π : PCProof F (cnfToPolySystem F (phpCNF n)), 2 ^ n ≤ π.monomialCount)) ∧
      (∃ C K : Nat, ∀ n : Nat, ∃ π : LinearIPSProof F (cnfToPolySystem F (phpCNF n)), π.size ≤ C * (n + 2) ^ K)) ∧
    (∀ n : Nat,
      (∃ π : LinearIPSProof Rat (cnfToPolySystem Rat (phpCNF n)), π.size ≤ 512 * (n + 2) ^ 6) ∧
      (∃ π : LinearIPSProof Rat (fphpAxioms Rat (n + 1) n), π.size ≤ 6144 * (n + 2) ^ 10) ∧
      (∃ π : IPSProof Rat (cnfToPolySystem Rat (phpCNF n)), π.size ≤ 49 * (n + 2) ^ 3) ∧
      (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
      (∃ π : PKTRefutation (phpCNF n) 1, π.symbolSize ≤ 1000000 * (n + 2) ^ 11)) := by
  refine ⟨fun F _ => ?_, fun n => ?_⟩
  · exact ⟨⟨linearIPS_p_simulates_ns F, ns_cannot_p_simulate_linearIPS F⟩,
      ⟨linearIPS_p_simulates_pc F, pc_cannot_p_simulate_linearIPS F⟩,
      ⟨ips_p_simulates_pc F, pc_cannot_p_simulate_ips F⟩,
      ⟨(ips_p_simulates_pkFrege F).2, (ips_p_simulates_frege F).2⟩,
      ⟨ns_fphp_exponential_size_lower_bound F, pc_fphp_exponential_monomial_size_lower_bound F⟩,
      ⟨ns_php_exponential_size_lower_bound F, pc_php_exponential_monomial_size_lower_bound F⟩,
      php_linIPS_poly_of_field F⟩
  · exact ⟨linearIPS_proves_php_poly_size n, linearIPS_proves_fphp_poly_size_rat n,
      ips_proves_php_poly_size n, php_cuttingPlanes_poly_refutation n,
      tc0_frege_proves_php_poly_size n (Nat.le_refl 1)⟩

end PNP.RazborovPCPHPLowerBound
