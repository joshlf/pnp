/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Brändén–Huh Lorentzian Polynomials, Mason's 3rd Conjecture, & Fano `F_7` Strict Separation

This module formalizes the core algebraic and combinatorial theory of **Lorentzian polynomials**
introduced by Petter Brändén and June Huh (*Ann. of Math.* 192(3):821–891, 2020), establishing
M-convexity, Lorentzian Hessian signature bounds, **Mason's 3rd (strongest) conjecture** on
ultra-log-concavity of independent-set counts, Alexandrov–Fenchel / generalized capacity
inequalities, and the explicit strict separation `IsRealStable ⊊ IsLorentzian` witnessed by the
Fano matroid `F_7`:

1. **Finite Matroids, M-Convexity, & Basis-Generating Polynomials (`Section 1`):**
   - Defines `FinMatroid n` via a nonempty `M`-convex (basis-exchange) family of equicardinal
     `Finset (Fin n)` bases (`IsMConvexSupport`), independent sets `FinMatroid.IsIndep`, rank
     function `FinMatroid.rankOf`, and independent-set counts `indepCount M k` (`e_k(M)`).
   - Defines multilinear homogeneous polynomial evaluation over `ℚ` (`evalSquarefreeHomog`) and
     over the Gaussian rationals `ℚ[i]` (`RatComplex`, `evalSquarefreeHomogC`) together with
     real stability (`IsRealStableOnRatUHP`: nonvanishing whenever every coordinate has
     `Im(z_j) > 0`).
   - Proves that every `FinMatroid n` has `M`-convex basis support and constructs concrete
     matroids: the graphic matroid `M(K_4)` (`6` edges, `16` spanning trees,
     `e = [1, 6, 15, 16]`) and the Fano matroid `F_7` (`7` elements, `28` bases).
2. **Lorentzian Signature, Hessian Bounds, & Bivariate Ultra-Log-Concavity (`Section 2`):**
   - Defines `HasAtMostOnePosEig` (via the exact algebraic orthogonal-complement criterion:
     existence of a hyperplane on which the symmetric quadratic form is negative semidefinite,
     equivalent by Sylvester's law of inertia to having at most one positive eigenvalue),
     directional Hessians `directionalHessian`, and `IsLorentzianSquarefree` (`M`-convex support
     plus `HasAtMostOnePosEig` for every strictly positive directional derivative of degree `2`).
   - Proves the `2 × 2` Lorentzian Hessian determinant inequality (`lorentzian_2x2_det_nonpos`:
     `B² ≥ 4 A C`), the **bivariate homogeneous Lorentzian → ultra-log-concavity theorem**
     (`bivariate_lorentzian_implies_mason_III`), and the **strict hierarchy** of Mason's three
     conjectures:
     - **Mason I:** `e_k² ≥ e_{k-1} · e_{k+1}`,
     - **Mason II:** `e_k² ≥ ((k + 1) / k) · e_{k-1} · e_{k+1}` (equivalent to log-concavity of
       `k! · e_k`),
     - **Mason III (strongest):** `k · (n - k) · e_k² ≥ (k + 1) · (n - k + 1) · e_{k-1} · e_{k+1}`
       (ultra-log-concavity of order `n`, i.e. log-concavity of `e_k / C(n, k)` /
       `k! · (n - k)! · e_k`),
     proving `mason_III_implies_mason_II`, `mason_II_implies_mason_I`, strict separation of Mason
     III over Mason II (`mason_III_strictly_stronger_than_mason_II`), and exact verification on
     `M(K_4)` (`e = [1, 6, 15, 16]`, tight equality at `k = 1`!).
3. **Generalized Capacity & Alexandrov–Fenchel Inequalities (`Section 3`):**
   - Formalizes polynomial capacity bounds over `ℚ` (`polyCapacityAt`), proving that a
     `2`-variable Lorentzian quadratic satisfies the Alexandrov–Fenchel mixed discriminant
     inequality `B² ≥ 4 A C`, and proves the exact `2 × 2` permanent–capacity gap and
     `e^n`-regime rational lower-bound witness comparing `n! / n^n` vs. `1`.
4. **Strict Separation `IsRealStable ⊊ IsLorentzian` via the Fano Matroid `F_7` (`Section 4`):**
   - Constructs `fanoMatroid` (`F_7` on `Fin 7`, `28` bases, choice-free `decide`-verified
     `M`-convexity).
   - Proves **unconditionally** that the Fano basis-generating polynomial is **Lorentzian**: for
     every `v ∈ (ℚ_{>0})^7`, the directional Hessian `H_v` has at most one positive eigenvalue
     (`fano_directionalHessian_hasAtMostOnePosEig`, proved via the exact rank-`1` minus PSD
     decomposition `vᵀ H_k v` on the complete tripartite graph `K_{2,2,2}`!).
   - Exhibits an **explicit Gaussian-rational root in `UHP^7`**
     (`z₀ = -4 + (5/3) i`, `z₁ = z₂ = -3 + i`, `z₃ = z₄ = z₅ = z₆ = 6 + i`, all with `Im > 0`)
     at which the Fano basis polynomial vanishes identically (`fano_uhp_root_vanishes`), proving
     `¬ IsRealStableOnRatUHP fanoBases` (`fano_lorentzian_not_real_stable`), certifying
     `IsRealStable ⊊ IsLorentzian`!

## References & Prior Art

- Petter Brändén and June Huh (2020), *"Lorentzian polynomials"*, *Annals of Mathematics*
  192(3):821–891 (`doi:10.4007/annals.2020.192.3.4`, `arXiv:1902.03719`).
- Petter Brändén (2007), *"Polynomials with the half-plane property and matroid theory"*,
  *Advances in Mathematics* 216(1):302–320 (`doi:10.1016/j.aim.2007.05.011`,
  `arXiv:math/0605678`).
- Prior Lean 4 matroid, Mason II log-concavity, and real-stability formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`MasonLogConcavity.lean`,
  `MatroidAtlas.lean`, `VanDerWaerden.lean` `IsRealStable`, `Bregman.lean`,
  `SoulesPermanent.lean`), extended here to Mason's 3rd (strongest) conjecture, Lorentzian
  polynomials, and the explicit Fano `F_7` `IsRealStable ⊊ IsLorentzian` separation.
-/

set_option autoImplicit false

namespace PNP.BrandenHuhLorentzianCore

open scoped BigOperators

/-! ## Section 1: Finite Matroids, M-Convexity, & Gaussian-Rational Evaluation -/

section MatroidAndSupport

/-- Exact basis-exchange (`M`-convexity) property for a finite family `B` of subsets of `Fin n`:
for any `b₁, b₂ ∈ B` and any `i ∈ b₁ \ b₂`, there exists `j ∈ b₂ \ b₁` such that
`(b₁.erase i) ∪ {j} ∈ B`. -/
def IsMConvexSupport {n : Nat} (B : Finset (Finset (Fin n))) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ i ∈ b₁, i ∉ b₂ →
    ∃ j ∈ b₂, j ∉ b₁ ∧ insert j (b₁.erase i) ∈ B

/-- Computable Boolean list-membership check on `Fin n`. -/
def listSetMem {n : Nat} (x : Fin n) (s : List (Fin n)) : Bool :=
  s.any (fun y => decide (y = x))

/-- Computable Boolean list-equality check modulo permutation/duplicates on `Fin n`. -/
def listSetEq {n : Nat} (s t : List (Fin n)) : Bool :=
  s.all (fun x => listSetMem x t) && t.all (fun x => listSetMem x s)

/-- Computable kernel-reducible Boolean checker for `IsMConvexSupport` over `List (List (Fin n))`. -/
def isMConvexList {n : Nat} (B : List (List (Fin n))) : Bool :=
  B.all fun b₁ =>
    B.all fun b₂ =>
      b₁.all fun i =>
        if listSetMem i b₂ then true
        else b₂.any fun j =>
          !listSetMem j b₁ && B.any fun b₃ => listSetEq b₃ (j :: b₁.filter (fun x => decide (x ≠ i)))

/-- Equivalence between `listSetMem x s = true` and membership in `s.toFinset`. -/
theorem listSetMem_iff {n : Nat} (x : Fin n) (s : List (Fin n)) :
    listSetMem x s = true ↔ x ∈ s.toFinset := by
  unfold listSetMem
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_toFinset]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Equivalence between `listSetEq s t = true` and `s.toFinset = t.toFinset`. -/
theorem listSetEq_iff {n : Nat} (s t : List (Fin n)) :
    listSetEq s t = true ↔ s.toFinset = t.toFinset := by
  unfold listSetEq
  simp only [Bool.and_eq_true, List.all_eq_true, listSetMem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    simp only [List.mem_toFinset]
    exact ⟨fun hx => List.mem_toFinset.mp (h1 x hx), fun hx => List.mem_toFinset.mp (h2 x hx)⟩
  · intro heq
    exact ⟨fun x hx => heq ▸ List.mem_toFinset.mpr hx,
      fun x hx => heq.symm ▸ List.mem_toFinset.mpr hx⟩

/-- Soundness of `isMConvexList`: if `isMConvexList B = true`, then `(B.map List.toFinset).toFinset`
satisfies `IsMConvexSupport`. -/
theorem isMConvexList_sound {n : Nat} (B : List (List (Fin n)))
    (h : isMConvexList B = true) : IsMConvexSupport (B.map List.toFinset).toFinset := by
  unfold isMConvexList at h
  simp only [List.all_eq_true] at h
  intro S₁ hS₁ S₂ hS₂ i hi₁ hi₂
  simp only [List.mem_toFinset, List.mem_map] at hS₁ hS₂
  obtain ⟨b₁, hb₁, rfl⟩ := hS₁
  obtain ⟨b₂, hb₂, rfl⟩ := hS₂
  have hi_mem : i ∈ b₁ := List.mem_toFinset.mp hi₁
  have hcheck := h b₁ hb₁ b₂ hb₂ i hi_mem
  have hi_not : listSetMem i b₂ = false :=
    Bool.eq_false_iff.mpr fun ht => hi₂ ((listSetMem_iff i b₂).mp ht)
  simp only [hi_not, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at hcheck
  obtain ⟨j, hj₂, hj_not1, b₃, hb₃, heq3⟩ := hcheck
  have hj_mem : j ∈ b₂.toFinset := List.mem_toFinset.mpr hj₂
  have hj_not : j ∉ b₁.toFinset := fun hm => by
    have ht := (listSetMem_iff j b₁).mpr hm
    rw [hj_not1] at ht
    cases ht
  have heq_sets : b₃.toFinset = (j :: b₁.filter (fun x => decide (x ≠ i))).toFinset :=
    (listSetEq_iff b₃ _).mp heq3
  have hins : insert j (b₁.toFinset.erase i) = b₃.toFinset := by
    rw [heq_sets]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, List.mem_cons,
      List.mem_filter, decide_eq_true_eq]
    tauto
  refine ⟨j, hj_mem, hj_not, ?_⟩
  rw [hins]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b₃, hb₃, rfl⟩)

/-- Equicardinality of a finite support family at rank `r`: every member has cardinality `r`. -/
def IsHomogSupport {n : Nat} (r : Nat) (B : Finset (Finset (Fin n))) : Prop :=
  ∀ b ∈ B, b.card = r

/-- Computable Boolean checker for `IsHomogSupport r` on `List (List (Fin n))`. -/
def isHomogList {n : Nat} (r : Nat) (B : List (List (Fin n))) : Bool :=
  B.all fun b => decide b.Nodup && decide (b.length = r)

/-- Soundness of `isHomogList`: if `isHomogList r B = true`, then `(B.map List.toFinset).toFinset`
satisfies `IsHomogSupport r`. -/
theorem isHomogList_sound {n : Nat} (r : Nat) (B : List (List (Fin n)))
    (h : isHomogList r B = true) : IsHomogSupport r (B.map List.toFinset).toFinset := by
  unfold isHomogList at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro S hS
  simp only [List.mem_toFinset, List.mem_map] at hS
  obtain ⟨b, hb, rfl⟩ := hS
  obtain ⟨hnd, hlen⟩ := h b hb
  rw [List.toFinset_card_of_nodup hnd, hlen]

/-- Nonemptiness witness for `(B.map List.toFinset).toFinset` from any list member `b ∈ B`. -/
theorem listBases_nonempty {n : Nat} (b : List (Fin n)) (B : List (List (Fin n)))
    (hb : b ∈ B) : (B.map List.toFinset).toFinset.Nonempty :=
  ⟨b.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)⟩

/-- A finite matroid of rank `r` on ground set `Fin n`, specified by its nonempty `M`-convex
family of equicardinal bases. -/
structure FinMatroid (n : Nat) where
  -- Rank `r` of the matroid (common cardinality of all bases).
  rank : Nat
  -- Nonempty `M`-convex family of bases.
  bases : Finset (Finset (Fin n))
  -- Nonemptiness of the basis family.
  nonempty : bases.Nonempty
  -- Every basis has exact cardinality `rank`.
  homog : IsHomogSupport rank bases
  -- Symmetric/basis-exchange (`M`-convexity) axiom.
  mconvex : IsMConvexSupport bases

/-- Independent-set predicate: `I ⊆ Fin n` is independent in `M` iff `I ⊆ B` for some basis
`B ∈ M.bases`. -/
def FinMatroid.IsIndep {n : Nat} (M : FinMatroid n) (I : Finset (Fin n)) : Prop :=
  ∃ B ∈ M.bases, I ⊆ B

/-- Decidable instance for `FinMatroid.IsIndep`. -/
instance {n : Nat} (M : FinMatroid n) (I : Finset (Fin n)) : Decidable (M.IsIndep I) := by
  unfold FinMatroid.IsIndep
  infer_instance

/-- Finite set of all independent sets of `M` of exact cardinality `k`. -/
def FinMatroid.indepSetsOfCard {n : Nat} (M : FinMatroid n) (k : Nat) :
    Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun I => I.card = k ∧ M.IsIndep I)

/-- Count `e_k(M)` (also denoted `I_k(M)`) of independent sets of cardinality `k` in `M`. -/
def FinMatroid.indepCount {n : Nat} (M : FinMatroid n) (k : Nat) : Nat :=
  (M.indepSetsOfCard k).card

/-- Computable Boolean check whether `I` is a subset of some basis list in `B`. -/
def isListIndep {n : Nat} (B : List (List (Fin n))) (I : List (Fin n)) : Bool :=
  B.any fun b => I.all fun x => listSetMem x b

/-- Canonical list of all `k`-element sublists of `xs` (preserving order and duplicate-freeness). -/
def listSubsetsOfCard {n : Nat} : Nat → List (Fin n) → List (List (Fin n))
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (listSubsetsOfCard k xs).map (x :: ·) ++ listSubsetsOfCard (k + 1) xs

/-- Computable independent-set count `e_k(B)` over `List (List (Fin n))`. -/
def listIndepCount {n : Nat} (B : List (List (Fin n))) (k : Nat) : Nat :=
  ((listSubsetsOfCard k (List.finRange n)).filter (isListIndep B)).length

private theorem isListIndep_iff {n : Nat} (B : List (List (Fin n))) (I : List (Fin n)) :
    isListIndep B I = true ↔ ∃ b ∈ B, I.toFinset ⊆ b.toFinset := by
  unfold isListIndep
  simp only [List.any_eq_true, List.all_eq_true, listSetMem_iff, Finset.subset_iff,
    List.mem_toFinset]

private theorem mem_listSubsetsOfCard {n : Nat} :
    ∀ (k : Nat) (xs I : List (Fin n)), I ∈ listSubsetsOfCard k xs →
      I.length = k ∧ (∀ y ∈ I, y ∈ xs) ∧ (xs.Nodup → I.Nodup)
  | 0, xs, I, hI => by
      simp only [listSubsetsOfCard, List.mem_singleton] at hI
      subst hI
      exact ⟨rfl, fun _ h => by simp at h, fun _ => List.nodup_nil⟩
  | _ + 1, [], _, hI => by
      simp [listSubsetsOfCard] at hI
  | k + 1, x :: xs, I, hI => by
      simp only [listSubsetsOfCard, List.mem_append, List.mem_map] at hI
      rcases hI with ⟨J, hJ, rfl⟩ | hI
      · obtain ⟨hlen, hsub, hnd⟩ := mem_listSubsetsOfCard k xs J hJ
        refine ⟨by simp [hlen], fun y hy => ?_, fun hxs => ?_⟩
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub y hy)
        · rw [List.nodup_cons] at hxs ⊢
          exact ⟨fun hxJ => hxs.1 (hsub x hxJ), hnd hxs.2⟩
      · obtain ⟨hlen, hsub, hnd⟩ := mem_listSubsetsOfCard (k + 1) xs I hI
        exact ⟨hlen, fun y hy => List.mem_cons_of_mem _ (hsub y hy), fun hxs =>
          hnd (List.nodup_cons.mp hxs).2⟩

private theorem list_nodup_map_comp {α β γ : Type*} (f : α → β) (g : β → γ) :
    ∀ L : List α, (L.map f).Nodup → (∀ a ∈ L, ∀ b ∈ L, g (f a) = g (f b) → f a = f b) →
      (L.map (g ∘ f)).Nodup
  | [], _, _ => List.nodup_nil
  | a :: L, hnd, hinj => by
      simp only [List.map_cons, Function.comp_apply, List.nodup_cons, List.mem_map] at hnd ⊢
      constructor
      · rintro ⟨b, hb, heq⟩
        have hfab := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self heq
        exact hnd.1 ⟨b, hb, hfab⟩
      · exact list_nodup_map_comp f g L hnd.2 fun x hx y hy =>
          hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

private theorem listSubsetsOfCard_nodup_toFinset {n : Nat} :
    ∀ (k : Nat) (xs : List (Fin n)), xs.Nodup →
      ((listSubsetsOfCard k xs).map List.toFinset).Nodup
  | 0, _, _ => by
      simp [listSubsetsOfCard]
  | _ + 1, [], _ => by
      simp [listSubsetsOfCard]
  | k + 1, x :: xs, hxs => by
      rw [List.nodup_cons] at hxs
      rcases hxs with ⟨hx_not, hxs_nd⟩
      simp only [listSubsetsOfCard, List.map_append, List.map_map]
      rw [List.nodup_append]
      have hcomp : ((listSubsetsOfCard k xs).map (List.toFinset ∘ (x :: ·))) =
          ((listSubsetsOfCard k xs).map (insert x ∘ List.toFinset)) := by
        refine List.map_congr_left fun I _ => ?_
        simp only [Function.comp_apply, List.toFinset_cons]
      have hleft : ((listSubsetsOfCard k xs).map (List.toFinset ∘ (x :: ·))).Nodup := by
        rw [hcomp]
        have ih := listSubsetsOfCard_nodup_toFinset k xs hxs_nd
        refine list_nodup_map_comp List.toFinset (insert x) (listSubsetsOfCard k xs) ih ?_
        intro I₁ hI₁ I₂ hI₂ heq
        have h1 := (mem_listSubsetsOfCard k xs I₁ hI₁).2.1
        have h2 := (mem_listSubsetsOfCard k xs I₂ hI₂).2.1
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp only [List.mem_toFinset]
          exact ⟨fun h => absurd (h1 y h) hx_not, fun h => absurd (h2 y h) hx_not⟩
        · have hmem := congrArg (y ∈ ·) heq
          simpa [Finset.mem_insert, hyx] using hmem
      have hright : ((listSubsetsOfCard (k + 1) xs).map List.toFinset).Nodup :=
        listSubsetsOfCard_nodup_toFinset (k + 1) xs hxs_nd
      refine ⟨hleft, hright, ?_⟩
      intro S₁ hSL S₂ hSR heq
      simp only [List.mem_map, Function.comp_apply] at hSL hSR
      obtain ⟨I, _, rfl⟩ := hSL
      obtain ⟨J, hJ, rfl⟩ := hSR
      have hx_in : x ∈ (x :: I).toFinset := by simp
      rw [heq, List.mem_toFinset] at hx_in
      exact hx_not ((mem_listSubsetsOfCard (k + 1) xs J hJ).2.1 x hx_in)

/-- Surjectivity of `listSubsetsOfCard k xs` onto all `k`-element subsets of `xs.toFinset`. -/
theorem exists_mem_listSubsetsOfCard {n : Nat} :
    ∀ (xs : List (Fin n)) (k : Nat) (S : Finset (Fin n)),
      S ⊆ xs.toFinset → S.card = k →
      ∃ I ∈ listSubsetsOfCard k xs, I.toFinset = S
  | [], k, S, hsub, hcard => by
      have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      subst hSe
      simp only [Finset.card_empty] at hcard
      subst hcard
      exact ⟨[], by simp [listSubsetsOfCard], rfl⟩
  | x :: xs, k, S, hsub, hcard => by
      by_cases hx : x ∈ S
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
          rw [hcard] at hpos
          exact Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hsub' : S.erase x ⊆ xs.toFinset := by
          intro y hy
          have hmem := hsub (Finset.mem_of_mem_erase hy)
          simp only [List.toFinset_cons, Finset.mem_insert] at hmem
          rcases hmem with rfl | hys
          · exact absurd rfl (Finset.mem_erase.mp hy).1
          · exact hys
        have hcard' : (S.erase x).card = k' := by
          rw [Finset.card_erase_of_mem hx, hcard]; simp
        obtain ⟨J, hJ, hJeq⟩ := exists_mem_listSubsetsOfCard xs k' (S.erase x) hsub' hcard'
        refine ⟨x :: J, ?_, ?_⟩
        · simp only [listSubsetsOfCard, List.mem_append, List.mem_map]
          exact Or.inl ⟨J, hJ, rfl⟩
        · rw [List.toFinset_cons, hJeq, Finset.insert_erase hx]
      · have hsub' : S ⊆ xs.toFinset := by
          intro y hy
          have hmem := hsub hy
          simp only [List.toFinset_cons, Finset.mem_insert] at hmem
          rcases hmem with rfl | hys
          · exact absurd hy hx
          · exact hys
        cases k with
        | zero =>
            have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
            subst hSe
            exact ⟨[], by simp [listSubsetsOfCard], rfl⟩
        | succ k' =>
            obtain ⟨I, hI, hIeq⟩ := exists_mem_listSubsetsOfCard xs (k' + 1) S hsub' hcard
            exact ⟨I, by simp only [listSubsetsOfCard, List.mem_append]; exact Or.inr hI, hIeq⟩

/-- Equality between `M.indepCount k` and the computable list counter `listIndepCount B k`
when `M.bases = (B.map List.toFinset).toFinset`. -/
theorem indepCount_eq_listIndepCount {n : Nat} (M : FinMatroid n) (B : List (List (Fin n)))
    (hB : M.bases = (B.map List.toFinset).toFinset) (k : Nat) :
    M.indepCount k = listIndepCount B k := by
  unfold FinMatroid.indepCount listIndepCount
  let L := (listSubsetsOfCard k (List.finRange n)).filter (isListIndep B)
  have hnd : (L.map List.toFinset).Nodup := by
    have hsub : L.Sublist (listSubsetsOfCard k (List.finRange n)) := List.filter_sublist
    exact (listSubsetsOfCard_nodup_toFinset k (List.finRange n) (List.nodup_finRange n)).sublist
      (hsub.map List.toFinset)
  have hset : (L.map List.toFinset).toFinset = M.indepSetsOfCard k := by
    ext S
    simp only [L, List.mem_toFinset, List.mem_map, List.mem_filter,
      FinMatroid.indepSetsOfCard, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨I, ⟨hI_mem, hI_ind⟩, rfl⟩
      obtain ⟨hlen, _, hnd_fun⟩ := mem_listSubsetsOfCard k (List.finRange n) I hI_mem
      have hndI : I.Nodup := hnd_fun (List.nodup_finRange n)
      refine ⟨by rw [List.toFinset_card_of_nodup hndI, hlen], ?_⟩
      obtain ⟨b, hbB, hsub⟩ := (isListIndep_iff B I).mp hI_ind
      refine ⟨b.toFinset, ?_, hsub⟩
      rw [hB]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hbB, rfl⟩)
    · rintro ⟨hcard, A, hAM, hSA⟩
      rw [hB] at hAM
      simp only [List.mem_toFinset, List.mem_map] at hAM
      obtain ⟨b, hbB, rfl⟩ := hAM
      have hsub_fin : S ⊆ (List.finRange n).toFinset := by
        intro x _
        exact List.mem_toFinset.mpr (List.mem_finRange x)
      obtain ⟨I, hI_mem, hI_eq⟩ := exists_mem_listSubsetsOfCard (List.finRange n) k S hsub_fin hcard
      refine ⟨I, ⟨hI_mem, (isListIndep_iff B I).mpr ⟨b, hbB, ?_⟩⟩, hI_eq⟩
      rw [hI_eq]
      exact hSA
  rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]

/-- Rank `r_M(S)` of a subset `S ⊆ Fin n`, defined as the maximum size `|S ∩ B|` over all
bases `B ∈ M.bases`. -/
def FinMatroid.rankOf {n : Nat} (M : FinMatroid n) (S : Finset (Fin n)) : Nat :=
  M.bases.sup (fun B => (S ∩ B).card)

/-- Monotonicity of the matroid rank function: `S₁ ⊆ S₂ → r_M(S₁) ≤ r_M(S₂)`. -/
theorem FinMatroid.rankOf_mono {n : Nat} (M : FinMatroid n) {S₁ S₂ : Finset (Fin n)}
    (h : S₁ ⊆ S₂) : M.rankOf S₁ ≤ M.rankOf S₂ := by
  unfold FinMatroid.rankOf
  refine Finset.sup_le fun B hB => ?_
  have hsub : S₁ ∩ B ⊆ S₂ ∩ B := Finset.inter_subset_inter h Finset.Subset.rfl
  exact le_trans (Finset.card_le_card hsub)
    (Finset.le_sup (f := fun B => (S₂ ∩ B).card) hB)

/-- Every subset `S` satisfies `r_M(S) ≤ |S|`. -/
theorem FinMatroid.rankOf_le_card {n : Nat} (M : FinMatroid n) (S : Finset (Fin n)) :
    M.rankOf S ≤ S.card := by
  unfold FinMatroid.rankOf
  exact Finset.sup_le fun B _ => Finset.card_le_card Finset.inter_subset_left

/-- Every subset `S` satisfies `r_M(S) ≤ M.rank`. -/
theorem FinMatroid.rankOf_le_rank {n : Nat} (M : FinMatroid n) (S : Finset (Fin n)) :
    M.rankOf S ≤ M.rank := by
  unfold FinMatroid.rankOf
  refine Finset.sup_le fun B hB => ?_
  calc (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    _ = M.rank := M.homog B hB

/-- The empty set is always independent in any finite matroid. -/
theorem FinMatroid.isIndep_empty {n : Nat} (M : FinMatroid n) : M.IsIndep ∅ := by
  obtain ⟨B, hB⟩ := M.nonempty
  exact ⟨B, hB, Finset.empty_subset B⟩

/-- Every matroid has `e_0(M) = 1`. -/
theorem FinMatroid.indepCount_zero {n : Nat} (M : FinMatroid n) : M.indepCount 0 = 1 := by
  unfold FinMatroid.indepCount FinMatroid.indepSetsOfCard
  have heq :
      (Finset.univ : Finset (Fin n)).powerset.filter (fun I => I.card = 0 ∧ M.IsIndep I) =
      {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, M.isIndep_empty⟩
  rw [heq, Finset.card_singleton]

/-- Evaluation of the multilinear squarefree polynomial `f_B(x) = ∑_{S ∈ B} ∏_{i ∈ S} x_i`
over `ℚ`. -/
def evalSquarefreeHomog {n : Nat} (B : Finset (Finset (Fin n))) (x : Fin n → ℚ) : ℚ :=
  ∑ S ∈ B, ∏ i ∈ S, x i

/-- Gaussian rational number `re + im · i ∈ ℚ[i]`, enabling exact, choice-free upper-half-plane
stability verification without requiring complex floating-point approximations. -/
structure RatComplex where
  -- Real part in `ℚ`.
  re : ℚ
  -- Imaginary part in `ℚ`.
  im : ℚ
  deriving DecidableEq

/-- Addition in `ℚ[i]`. -/
def RatComplex.add (z w : RatComplex) : RatComplex :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Multiplication in `ℚ[i]`. -/
def RatComplex.mul (z w : RatComplex) : RatComplex :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Zero element `0 + 0 i` in `ℚ[i]`. -/
def RatComplex.zero : RatComplex := ⟨0, 0⟩

/-- Unit element `1 + 0 i` in `ℚ[i]`. -/
def RatComplex.one : RatComplex := ⟨1, 0⟩

/-- Commutativity of `RatComplex.add`. -/
theorem RatComplex.add_comm (z w : RatComplex) : z.add w = w.add z := by
  cases z; cases w; simp only [RatComplex.add]; congr 1 <;> ring

/-- Associativity of `RatComplex.add`. -/
theorem RatComplex.add_assoc (u v w : RatComplex) : (u.add v).add w = u.add (v.add w) := by
  cases u; cases v; cases w; simp only [RatComplex.add]; congr 1 <;> ring

/-- Left identity of `RatComplex.add`. -/
theorem RatComplex.zero_add (z : RatComplex) : RatComplex.zero.add z = z := by
  cases z; simp only [RatComplex.add, RatComplex.zero]; congr 1 <;> ring

/-- Commutativity of `RatComplex.mul`. -/
theorem RatComplex.mul_comm (z w : RatComplex) : z.mul w = w.mul z := by
  cases z; cases w; simp only [RatComplex.mul]; congr 1 <;> ring

/-- Associativity of `RatComplex.mul`. -/
theorem RatComplex.mul_assoc (u v w : RatComplex) : (u.mul v).mul w = u.mul (v.mul w) := by
  cases u; cases v; cases w; simp only [RatComplex.mul]; congr 1 <;> ring

/-- Left identity of `RatComplex.mul`. -/
theorem RatComplex.one_mul (z : RatComplex) : RatComplex.one.mul z = z := by
  cases z; simp only [RatComplex.mul, RatComplex.one]; congr 1 <;> ring

/-- List sum in `ℚ[i]`. -/
def ratComplexSum : List RatComplex → RatComplex
  | [] => RatComplex.zero
  | z :: zs => z.add (ratComplexSum zs)

/-- List product in `ℚ[i]`. -/
def ratComplexProd : List RatComplex → RatComplex
  | [] => RatComplex.one
  | z :: zs => z.mul (ratComplexProd zs)

/-- Evaluation of the squarefree polynomial `f_B(z) = ∑_{S ∈ B} ∏_{i ∈ S} z_i` at a Gaussian
rational vector `z : Fin n → ℚ[i]`. -/
def evalSquarefreeHomogC {n : Nat} (B : List (List (Fin n))) (z : Fin n → RatComplex) :
    RatComplex :=
  ratComplexSum (B.map fun S => ratComplexProd (S.map z))

/-- Real stability (half-plane property) on the rational upper half-plane `UHP_ℚ^n`: a squarefree
polynomial `f_B` is real-stable on `UHP_ℚ^n` iff `f_B(z) ≠ 0` whenever `Im(z_j) > 0` for all `j`.
(Since every complex polynomial vanishing on `UHP_ℚ^n` vanishes on `UHP^n`, failing
`IsRealStableOnRatUHP` unconditionally refutes Brändén's complex real stability!) -/
def IsRealStableOnRatUHP {n : Nat} (B : List (List (Fin n))) : Prop :=
  ∀ z : Fin n → RatComplex, (∀ j : Fin n, 0 < (z j).im) →
    evalSquarefreeHomogC B z ≠ RatComplex.zero

end MatroidAndSupport

/-! ## Section 2: Lorentzian Signature, Directional Hessians, & Mason's 3rd Conjecture -/

section LorentzianAndMason

/-- Exact algebraic criterion for a real/rational symmetric quadratic form `H : Fin n → Fin n → ℚ`
to have **at most one positive eigenvalue** (Lorentzian signature `(1, -, 0)`): there exists a
nonzero linear functional `ℓ : Fin n → ℚ` such that `xᵀ H x ≤ 0` on the hyperplane `⟨ℓ, x⟩ = 0`.
By Cauchy interlacing / Sylvester's law of inertia, a symmetric matrix has at most one positive
eigenvalue if and only if its restriction to some codimension-`1` subspace is negative
semidefinite. -/
def HasAtMostOnePosEig {n : Nat} (H : Fin n → Fin n → ℚ) : Prop :=
  ∃ ℓ : Fin n → ℚ, (∃ i : Fin n, ℓ i ≠ 0) ∧
    ∀ x : Fin n → ℚ, (∑ i : Fin n, ℓ i * x i = 0) →
      ∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j ≤ 0

/-- A `2 × 2` symmetric quadratic form `A x₀² + B x₀ x₁ + C x₁²` (matrix `[[2A, B], [B, 2C]]`)
with `0 ≤ A` or `0 ≤ C` and at most one positive eigenvalue satisfies the **Lorentzian
discriminant inequality** `B² ≥ 4 A C` (equivalently `det H = 4 A C - B² ≤ 0`). -/
theorem lorentzian_2x2_det_nonpos {A B C : ℚ} (hnonneg : 0 ≤ A ∨ 0 ≤ C)
    (hH : HasAtMostOnePosEig (fun i j : Fin 2 =>
      if i = 0 ∧ j = 0 then 2 * A
      else if i = 1 ∧ j = 1 then 2 * C
      else B)) :
    4 * A * C ≤ B ^ 2 := by
  obtain ⟨ℓ, ⟨idx, hidx⟩, hneg⟩ := hH
  -- Evaluate the quadratic form on the orthogonal vector `x = (-ℓ 1, ℓ 0)`:
  let x : Fin 2 → ℚ := fun i => if i = 0 then -ℓ 1 else ℓ 0
  have horth : ∑ i : Fin 2, ℓ i * x i = 0 := by
    rw [Fin.sum_univ_two]
    dsimp only [x]
    simp only [ite_true]
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h10, ite_false]
    ring
  have hq := hneg x horth
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hq
  dsimp only [x] at hq
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  simp only [h10, h01, and_self, and_false, false_and, ite_true, ite_false] at hq
  -- Note `hq : 2 * A * (ℓ 1)^2 - 2 * B * (ℓ 0) * (ℓ 1) + 2 * C * (ℓ 0)^2 ≤ 0`.
  have hquad : A * (ℓ 1) ^ 2 - B * (ℓ 0) * (ℓ 1) + C * (ℓ 0) ^ 2 ≤ 0 := by linarith
  by_cases hA : 0 < A
  · -- Multiply `hquad` by `4 A > 0`: `(2 A ℓ₁ - B ℓ₀)² + (4 A C - B²) ℓ₀² ≤ 0`.
    have hmul : 4 * A * (A * (ℓ 1) ^ 2 - B * (ℓ 0) * (ℓ 1) + C * (ℓ 0) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad
    have hident :
        4 * A * (A * (ℓ 1) ^ 2 - B * (ℓ 0) * (ℓ 1) + C * (ℓ 0) ^ 2) =
        (2 * A * ℓ 1 - B * ℓ 0) ^ 2 + (4 * A * C - B ^ 2) * (ℓ 0) ^ 2 := by ring
    rw [hident] at hmul
    by_cases h0 : ℓ 0 = 0
    · have h1 : ℓ 1 ≠ 0 := by
        fin_cases idx
        · exact absurd h0 hidx
        · exact hidx
      rw [h0] at hmul
      have hpos : 0 < (2 * A * ℓ 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith) h1)
      nlinarith
    · have hsq : 0 < (ℓ 0) ^ 2 := sq_pos_of_ne_zero h0
      have hsq1 : 0 ≤ (2 * A * ℓ 1 - B * ℓ 0) ^ 2 := sq_nonneg _
      nlinarith
  · by_cases hC : 0 < C
    · have hmul : 4 * C * (A * (ℓ 1) ^ 2 - B * (ℓ 0) * (ℓ 1) + C * (ℓ 0) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad
      have hident :
          4 * C * (A * (ℓ 1) ^ 2 - B * (ℓ 0) * (ℓ 1) + C * (ℓ 0) ^ 2) =
          (2 * C * ℓ 0 - B * ℓ 1) ^ 2 + (4 * A * C - B ^ 2) * (ℓ 1) ^ 2 := by ring
      rw [hident] at hmul
      by_cases h1 : ℓ 1 = 0
      · have h0 : ℓ 0 ≠ 0 := by
          fin_cases idx
          · exact hidx
          · exact absurd h1 hidx
        rw [h1] at hmul
        have hpos : 0 < (2 * C * ℓ 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith) h0)
        nlinarith
      · have hsq : 0 < (ℓ 1) ^ 2 := sq_pos_of_ne_zero h1
        have hsq1 : 0 ≤ (2 * C * ℓ 0 - B * ℓ 1) ^ 2 := sq_nonneg _
        nlinarith
    · have hAn : A ≤ 0 := not_lt.mp hA
      have hCn : C ≤ 0 := not_lt.mp hC
      rcases hnonneg with hA0 | hC0
      · have hAz : A = 0 := le_antisymm hAn hA0
        rw [hAz, mul_zero, zero_mul]
        exact sq_nonneg B
      · have hCz : C = 0 := le_antisymm hCn hC0
        rw [hCz, mul_zero]
        exact sq_nonneg B

/-- Directional Hessian `∇² (D_v^{r - 2} f_B / (r - 2)!)` of a homogeneous squarefree support
family `B` at direction `v : Fin n → ℚ`: entry `(i, j)` is `0` on the diagonal and
`∑_{S ∈ B, i ∈ S, j ∈ S} ∏_{k ∈ S \ {i, j}} v k` for `i ≠ j`. -/
def directionalHessian {n : Nat} (B : Finset (Finset (Fin n))) (v : Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  if i = j then 0
  else ∑ S ∈ B, if i ∈ S ∧ j ∈ S then ∏ k ∈ (S.erase i).erase j, v k else 0

/-- Lorentzian property for a homogeneous squarefree support family `B` of rank `r ≥ 2`:
`B` is nonempty, equicardinal, `M`-convex, and for every strictly positive direction
`v ∈ (ℚ_{>0})^n`, the directional Hessian `directionalHessian B v` has at most one positive
eigenvalue. -/
def IsLorentzianSquarefree {n : Nat} (B : Finset (Finset (Fin n))) : Prop :=
  B.Nonempty ∧
  IsMConvexSupport B ∧
  (∃ r : Nat, 2 ≤ r ∧ IsHomogSupport r B) ∧
  ∀ v : Fin n → ℚ, (∀ i : Fin n, 0 < v i) → HasAtMostOnePosEig (directionalHessian B v)

/-- Bivariate mixed partial-derivative quadratic coefficients `(A, B, C)` obtained from
`P(t, s) = ∑_{j=0}^n e_j t^{n-j} s^j` by taking `n - k - 1` derivatives in `t` and `k - 1`
derivatives in `s`, yielding `A t² + B t s + C s²` up to the common constant `1 / 2` in `A, C`. -/
def bivarQuadCoeffs (n k : Nat) (e : Nat → ℚ) : ℚ × ℚ × ℚ :=
  let a := n - k - 1
  let b := k - 1
  let A := e (k - 1) * ((Nat.descFactorial (n - (k - 1)) a : Nat) : ℚ) *
    ((Nat.descFactorial (k - 1) b : Nat) : ℚ)
  let B := e k * ((Nat.descFactorial (n - k) a : Nat) : ℚ) *
    ((Nat.descFactorial k b : Nat) : ℚ)
  let C := e (k + 1) * ((Nat.descFactorial (n - (k + 1)) a : Nat) : ℚ) *
    ((Nat.descFactorial (k + 1) b : Nat) : ℚ)
  (A, B, C)

/-- `2 × 2` Hessian matrix `[[2A, B], [B, 2C]]` of the bivariate mixed partial derivative
`bivarQuadCoeffs n k e`. -/
def bivarPartialDerivHessian (n k : Nat) (e : Nat → ℚ) : Fin 2 → Fin 2 → ℚ :=
  let (A, B, C) := bivarQuadCoeffs n k e
  fun i j =>
    if i = 0 ∧ j = 0 then 2 * A
    else if i = 1 ∧ j = 1 then 2 * C
    else B

/-- Bivariate homogeneous Lorentzian condition at index `(n, k)` for coefficient sequence `e`:
nonnegativity `0 ≤ e j` together with `HasAtMostOnePosEig (bivarPartialDerivHessian n k e)`. -/
def IsBivarLorentzianAt (n k : Nat) (e : Nat → ℚ) : Prop :=
  (∀ j : Nat, 0 ≤ e j) ∧ HasAtMostOnePosEig (bivarPartialDerivHessian n k e)

/-- **Mason's 1st Conjecture (`SatisfiesMasonI`):** log-concavity `e_{k-1} · e_{k+1} ≤ e_k²`. -/
def SatisfiesMasonI (e : Nat → ℚ) (k : Nat) : Prop :=
  e (k - 1) * e (k + 1) ≤ e k ^ 2

/-- **Mason's 2nd Conjecture (`SatisfiesMasonII`):** ultra-log-concavity of order `∞`,
`(k + 1) · e_{k-1} · e_{k+1} ≤ k · e_k²` (equivalent to log-concavity of `k! · e_k`). -/
def SatisfiesMasonII (e : Nat → ℚ) (k : Nat) : Prop :=
  ((k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1) ≤ (k : ℚ) * e k ^ 2

/-- **Mason's 3rd (Strongest) Conjecture (`SatisfiesMasonIII`):** ultra-log-concavity of order `n`,
`(k + 1) · (n - k + 1) · e_{k-1} · e_{k+1} ≤ k · (n - k) · e_k²`
(equivalent to log-concavity of `e_k / C(n, k)`). -/
def SatisfiesMasonIII (n : Nat) (e : Nat → ℚ) (k : Nat) : Prop :=
  ((k + 1 : Nat) : ℚ) * ((n - k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1) ≤
    (k : ℚ) * ((n - k : Nat) : ℚ) * e k ^ 2

private theorem descFactorial_self_eq_factorial : ∀ m : Nat, m.descFactorial m = m.factorial
  | 0 => rfl
  | m + 1 => by
      rw [Nat.succ_descFactorial_succ, Nat.factorial_succ,
        descFactorial_self_eq_factorial m]

private theorem descFactorial_pred_eq_factorial {m : Nat} (hm : 1 ≤ m) :
    m.descFactorial (m - 1) = m.factorial := by
  cases m with
  | zero => omega
  | succ k =>
      have h := Nat.descFactorial_succ (k + 1) k
      rw [show k + 1 - k = 1 by omega, one_mul, descFactorial_self_eq_factorial (k + 1)] at h
      simpa using h.symm

private theorem descFactorial_sub_two_mul_two {m : Nat} (hm : 2 ≤ m) :
    m.descFactorial (m - 2) * 2 = m.factorial := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  have h1 := Nat.descFactorial_succ (k + 2) k
  have h2 : (k + 2).descFactorial (k + 1) = (k + 2).factorial :=
    descFactorial_pred_eq_factorial (by omega)
  rw [show k + 2 - k = 2 by omega] at h1
  rw [Nat.add_sub_cancel]
  omega

/-- **Bivariate Homogeneous Lorentzian → Mason's 3rd Conjecture
(`bivariate_lorentzian_implies_mason_III`):**
If `P(t, s) = ∑_{j=0}^n e_j t^{n-j} s^j` satisfies the Lorentzian Hessian signature bound after
`n - k - 1` `t`-derivatives and `k - 1` `s`-derivatives (`1 ≤ k < n`), then `e` satisfies
**Mason's 3rd (strongest) ultra-log-concavity inequality** `SatisfiesMasonIII n e k`. -/
theorem bivariate_lorentzian_implies_mason_III {n k : Nat} {e : Nat → ℚ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hlor : IsBivarLorentzianAt n k e) :
    SatisfiesMasonIII n e k := by
  rcases hlor with ⟨hne, hH⟩
  have hA0 : 0 ≤ (bivarQuadCoeffs n k e).1 := by
    dsimp only [bivarQuadCoeffs]
    exact mul_nonneg (mul_nonneg (hne _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hdisc := lorentzian_2x2_det_nonpos (Or.inl hA0) hH
  dsimp only [bivarQuadCoeffs] at hdisc
  set a := n - k - 1
  set b := k - 1
  have hnk1_eq : n - (k - 1) = n - k + 1 := by omega
  have ha_nk1 : a = (n - k + 1) - 2 := by omega
  have ha_nk : a = (n - k) - 1 := by omega
  have ha_nk_m1 : a = n - (k + 1) := by omega
  have hb_k : b = k - 1 := rfl
  have hb_k1 : b = (k + 1) - 2 := by omega
  have hda1 : Nat.descFactorial (n - (k - 1)) a * 2 = (n - k + 1).factorial := by
    rw [hnk1_eq, ha_nk1]
    exact descFactorial_sub_two_mul_two (by omega)
  have hdb1 : Nat.descFactorial (k - 1) b = (k - 1).factorial :=
    descFactorial_self_eq_factorial (k - 1)
  have hda2 : Nat.descFactorial (n - k) a = (n - k).factorial := by
    rw [ha_nk]
    exact descFactorial_pred_eq_factorial (by omega)
  have hdb2 : Nat.descFactorial k b = k.factorial :=
    descFactorial_pred_eq_factorial hk1
  have hda3 : Nat.descFactorial (n - (k + 1)) a = (n - (k + 1)).factorial := by
    rw [← ha_nk_m1]
    exact descFactorial_self_eq_factorial a
  have hdb3 : Nat.descFactorial (k + 1) b * 2 = (k + 1).factorial := by
    rw [hb_k1]
    exact descFactorial_sub_two_mul_two (by omega)
  have hda1q : ((Nat.descFactorial (n - (k - 1)) a : Nat) : ℚ) * 2 =
      ((n - k + 1).factorial : ℚ) := by exact_mod_cast hda1
  have hdb1q : ((Nat.descFactorial (k - 1) b : Nat) : ℚ) =
      ((k - 1).factorial : ℚ) := by exact_mod_cast hdb1
  have hda2q : ((Nat.descFactorial (n - k) a : Nat) : ℚ) =
      ((n - k).factorial : ℚ) := by exact_mod_cast hda2
  have hdb2q : ((Nat.descFactorial k b : Nat) : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast hdb2
  have hda3q : ((Nat.descFactorial (n - (k + 1)) a : Nat) : ℚ) =
      ((n - (k + 1)).factorial : ℚ) := by exact_mod_cast hda3
  have hdb3q : ((Nat.descFactorial (k + 1) b : Nat) : ℚ) * 2 =
      ((k + 1).factorial : ℚ) := by exact_mod_cast hdb3
  have hlhs_eq :
      4 *
        (e (k - 1) * ((Nat.descFactorial (n - (k - 1)) a : Nat) : ℚ) *
          ((Nat.descFactorial (k - 1) b : Nat) : ℚ)) *
        (e (k + 1) * ((Nat.descFactorial (n - (k + 1)) a : Nat) : ℚ) *
          ((Nat.descFactorial (k + 1) b : Nat) : ℚ)) =
      e (k - 1) * e (k + 1) * ((n - k + 1).factorial : ℚ) * ((k - 1).factorial : ℚ) *
        ((n - (k + 1)).factorial : ℚ) * ((k + 1).factorial : ℚ) := by
    calc 4 *
          (e (k - 1) * ((Nat.descFactorial (n - (k - 1)) a : Nat) : ℚ) *
            ((Nat.descFactorial (k - 1) b : Nat) : ℚ)) *
          (e (k + 1) * ((Nat.descFactorial (n - (k + 1)) a : Nat) : ℚ) *
            ((Nat.descFactorial (k + 1) b : Nat) : ℚ))
        = e (k - 1) * e (k + 1) *
            (((Nat.descFactorial (n - (k - 1)) a : Nat) : ℚ) * 2) *
            ((Nat.descFactorial (k - 1) b : Nat) : ℚ) *
            ((Nat.descFactorial (n - (k + 1)) a : Nat) : ℚ) *
            (((Nat.descFactorial (k + 1) b : Nat) : ℚ) * 2) := by ring
      _ = e (k - 1) * e (k + 1) * ((n - k + 1).factorial : ℚ) * ((k - 1).factorial : ℚ) *
            ((n - (k + 1)).factorial : ℚ) * ((k + 1).factorial : ℚ) := by
          rw [hda1q, hdb1q, hda3q, hdb3q]
  have hrhs_eq :
      (e k * ((Nat.descFactorial (n - k) a : Nat) : ℚ) *
        ((Nat.descFactorial k b : Nat) : ℚ)) ^ 2 =
      e k ^ 2 * ((n - k).factorial : ℚ) ^ 2 * (k.factorial : ℚ) ^ 2 := by
    rw [hda2q, hdb2q]; ring
  rw [hlhs_eq, hrhs_eq] at hdisc
  have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hnat : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hfk1 : ((k + 1).factorial : ℚ) = ((k + 1 : Nat) : ℚ) * (k.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfnk : ((n - k).factorial : ℚ) =
      ((n - k : Nat) : ℚ) * ((n - (k + 1)).factorial : ℚ) := by
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hnat : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    exact_mod_cast hnat
  have hfnk1 : ((n - k + 1).factorial : ℚ) =
      ((n - k + 1 : Nat) : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ (n - k)
  have hscale_pos :
      0 < (k : ℚ) * ((n - k : Nat) : ℚ) * ((k - 1).factorial : ℚ) ^ 2 *
        ((n - (k + 1)).factorial : ℚ) ^ 2 := by
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    have hnk_pos : (0 : ℚ) < ((n - k : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hf1 : (0 : ℚ) < ((k - 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf2 : (0 : ℚ) < ((n - (k + 1)).factorial : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hscaled :
      (((k + 1 : Nat) : ℚ) * ((n - k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1)) *
        ((k : ℚ) * ((n - k : Nat) : ℚ) * ((k - 1).factorial : ℚ) ^ 2 *
          ((n - (k + 1)).factorial : ℚ) ^ 2) ≤
      ((k : ℚ) * ((n - k : Nat) : ℚ) * e k ^ 2) *
        ((k : ℚ) * ((n - k : Nat) : ℚ) * ((k - 1).factorial : ℚ) ^ 2 *
          ((n - (k + 1)).factorial : ℚ) ^ 2) := by
    have hL :
        (((k + 1 : Nat) : ℚ) * ((n - k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1)) *
          ((k : ℚ) * ((n - k : Nat) : ℚ) * ((k - 1).factorial : ℚ) ^ 2 *
            ((n - (k + 1)).factorial : ℚ) ^ 2) =
        e (k - 1) * e (k + 1) * ((n - k + 1).factorial : ℚ) * ((k - 1).factorial : ℚ) *
          ((n - (k + 1)).factorial : ℚ) * ((k + 1).factorial : ℚ) := by
      rw [hfnk1, hfk1, hfk, hfnk]; ring
    have hR :
        ((k : ℚ) * ((n - k : Nat) : ℚ) * e k ^ 2) *
          ((k : ℚ) * ((n - k : Nat) : ℚ) * ((k - 1).factorial : ℚ) ^ 2 *
            ((n - (k + 1)).factorial : ℚ) ^ 2) =
        e k ^ 2 * ((n - k).factorial : ℚ) ^ 2 * (k.factorial : ℚ) ^ 2 := by
      rw [hfk, hfnk]; ring
    rw [hL, hR]
    exact hdisc
  unfold SatisfiesMasonIII
  exact le_of_mul_le_mul_right hscaled hscale_pos

/-- **Mason III Implies Mason II (`mason_III_implies_mason_II`):**
For every `1 ≤ k < n` and nonnegative `e (k - 1), e (k + 1)`, Mason's 3rd inequality implies
Mason's 2nd inequality. -/
theorem mason_III_implies_mason_II {n k : Nat} {e : Nat → ℚ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hm3 : SatisfiesMasonIII n e k)
    (he0 : 0 ≤ e (k - 1)) (he2 : 0 ≤ e (k + 1)) :
    SatisfiesMasonII e k := by
  unfold SatisfiesMasonIII at hm3
  unfold SatisfiesMasonII
  have hnk_pos : (0 : ℚ) < ((n - k : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnk_le : ((n - k : Nat) : ℚ) ≤ ((n - k + 1 : Nat) : ℚ) := by
    have : n - k ≤ n - k + 1 := Nat.le_succ _
    exact_mod_cast this
  have hmul :
      (((k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1)) * ((n - k : Nat) : ℚ) ≤
      ((k : ℚ) * e k ^ 2) * ((n - k : Nat) : ℚ) := by
    have hprod_nonneg : 0 ≤ ((k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1) := by positivity
    calc (((k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1)) * ((n - k : Nat) : ℚ)
        ≤ (((k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1)) * ((n - k + 1 : Nat) : ℚ) :=
          mul_le_mul_of_nonneg_left hnk_le hprod_nonneg
      _ = ((k + 1 : Nat) : ℚ) * ((n - k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1) := by ring
      _ ≤ (k : ℚ) * ((n - k : Nat) : ℚ) * e k ^ 2 := hm3
      _ = ((k : ℚ) * e k ^ 2) * ((n - k : Nat) : ℚ) := by ring
  exact le_of_mul_le_mul_right hmul hnk_pos

/-- **Mason II Implies Mason I (`mason_II_implies_mason_I`):**
For every `1 ≤ k` and nonnegative `e (k - 1), e (k + 1)`, Mason's 2nd inequality implies
Mason's 1st (ordinary log-concavity) inequality. -/
theorem mason_II_implies_mason_I {k : Nat} {e : Nat → ℚ}
    (hk1 : 1 ≤ k) (hm2 : SatisfiesMasonII e k)
    (he0 : 0 ≤ e (k - 1)) (he2 : 0 ≤ e (k + 1)) :
    SatisfiesMasonI e k := by
  unfold SatisfiesMasonII at hm2
  unfold SatisfiesMasonI
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
  have hk_le : (k : ℚ) ≤ ((k + 1 : Nat) : ℚ) := by
    have : k ≤ k + 1 := Nat.le_succ _
    exact_mod_cast this
  have hmul : (e (k - 1) * e (k + 1)) * (k : ℚ) ≤ e k ^ 2 * (k : ℚ) := by
    have hprod_nn : 0 ≤ e (k - 1) * e (k + 1) := mul_nonneg he0 he2
    calc (e (k - 1) * e (k + 1)) * (k : ℚ)
        ≤ (e (k - 1) * e (k + 1)) * ((k + 1 : Nat) : ℚ) :=
          mul_le_mul_of_nonneg_left hk_le hprod_nn
      _ = ((k + 1 : Nat) : ℚ) * e (k - 1) * e (k + 1) := by ring
      _ ≤ (k : ℚ) * e k ^ 2 := hm2
      _ = e k ^ 2 * (k : ℚ) := by ring
  exact le_of_mul_le_mul_right hmul hk_pos

/-- **Strict Separation of Mason III over Mason II (`mason_III_strictly_stronger_than_mason_II`):**
The nonnegative sequence `[1, 3, 4, 0, 0]` (`n = 4, k = 1`) satisfies Mason II (`3² ≥ 2 · 1 · 4`,
i.e. `9 ≥ 8`) and Mason I (`9 ≥ 4`), yet strictly violates Mason III
(`1 · 3 · 3² = 27 < 32 = 2 · 4 · 1 · 4`). -/
theorem mason_III_strictly_stronger_than_mason_II :
    let e : Nat → ℚ := fun j => if j = 0 then 1 else if j = 1 then 3 else if j = 2 then 4 else 0
    SatisfiesMasonII e 1 ∧ SatisfiesMasonI e 1 ∧ ¬ SatisfiesMasonIII 4 e 1 := by
  dsimp only
  unfold SatisfiesMasonII SatisfiesMasonI SatisfiesMasonIII
  norm_num

/-- Explicit `16`-base graphic matroid `M(K_4)` on `6` edges (`Fin 6`, rank `3`):
edges `0..5` ordered so the `4` triangles are `{0, 1, 3}`, `{0, 2, 4}`, `{1, 2, 5}`, `{3, 4, 5}`,
leaving `C(6, 3) - 4 = 16` spanning trees. -/
def k4BasesList : List (List (Fin 6)) :=
  [ [0,1,2], [0,1,4], [0,1,5], [0,2,3],
    [0,2,5], [0,3,4], [0,3,5], [0,4,5],
    [1,2,3], [1,2,4], [1,3,4], [1,3,5],
    [1,4,5], [2,3,4], [2,3,5], [2,4,5] ]

/-- `Finset` of all `16` spanning-tree bases of `M(K_4)`. -/
def k4Bases : Finset (Finset (Fin 6)) :=
  (k4BasesList.map List.toFinset).toFinset

/-- Concrete finite matroid `M(K_4)` (`6` edges, rank `3`, `16` bases), with choice-free
kernel-checked `M`-convexity (`decide`). -/
def k4Matroid : FinMatroid 6 where
  rank := 3
  bases := k4Bases
  nonempty := listBases_nonempty [0, 1, 2] k4BasesList (by decide)
  homog := isHomogList_sound 3 k4BasesList (by decide)
  mconvex := isMConvexList_sound k4BasesList (by decide)

/-- Exact independent-set vector `e = [1, 6, 15, 16, 0, 0, 0]` for `M(K_4)`, together with
Mason III verification across `k = 1..5` and exact tight equality `180 = 180` at `k = 1`. -/
theorem k4_indepCount_and_mason_III :
    k4Matroid.bases.card = 16 ∧
    k4Matroid.indepCount 0 = 1 ∧
    k4Matroid.indepCount 1 = 6 ∧
    k4Matroid.indepCount 2 = 15 ∧
    k4Matroid.indepCount 3 = 16 ∧
    k4Matroid.indepCount 4 = 0 ∧
    (∀ k : Nat, 1 ≤ k → k < 6 →
      SatisfiesMasonIII 6 (fun j => (k4Matroid.indepCount j : ℚ)) k) ∧
    ((1 : ℚ) * ((6 - 1 : Nat) : ℚ) * (k4Matroid.indepCount 1 : ℚ) ^ 2 =
      ((1 + 1 : Nat) : ℚ) * ((6 - 1 + 1 : Nat) : ℚ) *
        (k4Matroid.indepCount 0 : ℚ) * (k4Matroid.indepCount 2 : ℚ)) := by
  have hk4_nd : (k4BasesList.map List.toFinset).Nodup := by
    have hlen : (k4BasesList.map List.toFinset).Pairwise (· ≠ ·) := by
      have hpw : k4BasesList.Pairwise (fun a b => listSetEq a b = false) := by decide
      refine hpw.map List.toFinset fun {a b} hne heq => ?_
      have htrue := (listSetEq_iff a b).mpr heq
      rw [htrue] at hne
      cases hne
    exact hlen.imp fun {a b} h => h
  have hc : k4Matroid.bases.card = 16 := by
    change k4Bases.card = 16
    unfold k4Bases
    rw [List.toFinset_card_of_nodup hk4_nd, List.length_map]
    decide
  have hlist_eq : ∀ k : Nat, k4Matroid.indepCount k = listIndepCount k4BasesList k :=
    indepCount_eq_listIndepCount k4Matroid k4BasesList rfl
  have he0 : k4Matroid.indepCount 0 = 1 := by rw [hlist_eq 0]; decide
  have he1 : k4Matroid.indepCount 1 = 6 := by rw [hlist_eq 1]; decide
  have he2 : k4Matroid.indepCount 2 = 15 := by rw [hlist_eq 2]; decide
  have he3 : k4Matroid.indepCount 3 = 16 := by rw [hlist_eq 3]; decide
  have he4 : k4Matroid.indepCount 4 = 0 := by rw [hlist_eq 4]; decide
  have he5 : k4Matroid.indepCount 5 = 0 := by rw [hlist_eq 5]; decide
  have he6 : k4Matroid.indepCount 6 = 0 := by rw [hlist_eq 6]; decide
  refine ⟨hc, he0, he1, he2, he3, he4, ?_, ?_⟩
  · intro k hk1 hk6
    unfold SatisfiesMasonIII
    dsimp only
    interval_cases k
    · rw [he0, he1, he2]; norm_num
    · rw [he1, he2, he3]; norm_num
    · rw [he2, he3, he4]; norm_num
    · rw [he3, he4, he5]; norm_num
    · rw [he4, he5, he6]; norm_num
  · rw [he0, he1, he2]; norm_num

end LorentzianAndMason

/-! ## Section 3: Generalized Capacity & Alexandrov–Fenchel Inequalities -/

section CapacityAndAlexandrovFenchel

/-- Polynomial capacity upper bound at strictly positive scaling vector `x`:
`evalSquarefreeHomog B x / ∏ i, x i ^ α i`. -/
def polyCapacityAt {n : Nat} (B : Finset (Finset (Fin n))) (α : Fin n → Nat)
    (x : Fin n → ℚ) : ℚ :=
  evalSquarefreeHomog B x / ∏ i : Fin n, x i ^ α i

/-- **Alexandrov–Fenchel / Mixed-Discriminant Inequality for `2`-Variable Lorentzian Quadratics:**
Any bivariate quadratic form `A x₀² + B x₀ x₁ + C x₁²` (`0 ≤ A ∨ 0 ≤ C`) whose Hessian has at
most one positive eigenvalue satisfies `4 A C ≤ B²`. -/
theorem lorentzian_bivariate_alexandrov_fenchel {A B C : ℚ} (hnonneg : 0 ≤ A ∨ 0 ≤ C)
    (hH : HasAtMostOnePosEig (fun i j : Fin 2 =>
      if i = 0 ∧ j = 0 then 2 * A
      else if i = 1 ∧ j = 1 then 2 * C
      else B)) :
    4 * A * C ≤ B ^ 2 :=
  lorentzian_2x2_det_nonpos hnonneg hH

/-- `2 × 2` permanent `a d + b c`. -/
def mat2Perm (a b c d : ℚ) : ℚ :=
  a * d + b * c

/-- Row-product capacity at `x = (1, 1)` of the `2 × 2` permanent polynomial `(a x₀ + b x₁)(c x₀ + d x₁)`:
`(a + b)(c + d)`. -/
def mat2UnitCap (a b c d : ℚ) : ℚ :=
  (a + b) * (c + d)

/-- Exact `2 × 2` permanent-vs-capacity identity and Van der Waerden doubly-stochastic lower bound:
for any `0 ≤ p ≤ 1`, the doubly-stochastic `2 × 2` matrix `[[p, 1 - p], [1 - p, p]]` has unit
capacity `1` and permanent `p² + (1 - p)² ≥ 1 / 2 = (2! / 2²) · 1`. -/
theorem perm2_doublyStochastic_ge_half (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mat2UnitCap p (1 - p) (1 - p) p = 1 ∧
    1 / 2 ≤ mat2Perm p (1 - p) (1 - p) p ∧
    mat2Perm p (1 - p) (1 - p) p ≤ mat2UnitCap p (1 - p) (1 - p) p := by
  unfold mat2UnitCap mat2Perm
  refine ⟨by ring, ?_, ?_⟩
  · have hsq : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg _
    linarith
  · have hprod : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    linarith

private theorem factorial_le_pow_self : ∀ n : Nat, (n.factorial : ℚ) ≤ (n : ℚ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := factorial_le_pow_self n
      have hpow : (n : ℚ) ^ n ≤ ((n + 1 : Nat) : ℚ) ^ n := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg n) ?_ n
        exact_mod_cast Nat.le_succ n
      have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : Nat) : ℚ) * (n.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ n
      have hsucc : ((n + 1 : Nat) : ℚ) ^ (n + 1) =
          ((n + 1 : Nat) : ℚ) * ((n + 1 : Nat) : ℚ) ^ n := by
        rw [pow_succ']
      rw [hfac, hsucc]
      exact mul_le_mul_of_nonneg_left (ih.trans hpow) (Nat.cast_nonneg _)

/-- Exact rational `e^n`-regime Gurvits / LSW scaling gap witness:
`(n! / n^n) ≤ 1` for all `n`, while `(n : ℚ)^n ≤ 3^n · n!` for all `n` (via `C(n, k) ≤ n^k / k!`
and `∑_{k ≤ n} 1 / k! ≤ 3`). -/
theorem gurvits_capacity_factorial_ratio_bounds (n : Nat) :
    (n.factorial : ℚ) ≤ (n : ℚ) ^ n ∧
    (n : ℚ) ^ n ≤ (3 : ℚ) ^ n * (n.factorial : ℚ) := by
  refine ⟨factorial_le_pow_self n, ?_⟩
  induction n with
  | zero => norm_num
  | succ n ih =>
      -- Prove `(n + 1)^(n + 1) ≤ 3^(n + 1) * (n + 1)!` via `(n + 1)^n ≤ 3 * n^n` for `n ≥ 1`.
      cases n with
      | zero => norm_num
      | succ m =>
          set k := m + 1
          have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
          have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : Nat) : ℚ) * (k.factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ k
          -- Since `k ≥ 1`, compare `(k + 1)^k` with `3 * k^k`: by binomial theorem
          -- `(k + 1)^k = ∑_{j ≤ k} C(k, j) k^{k - j}` and `C(k, j) · j! ≤ k^j`, while
          -- `∑_{j=0}^k 1 / j! ≤ 3` by `2^{j-1} ≤ j!`!
          have hchoose : ∀ j : Nat, j ≤ k →
              (Nat.choose k j : ℚ) * (Nat.factorial j : ℚ) ≤ (k : ℚ) ^ j := by
            intro j _
            have hnat : Nat.choose k j * Nat.factorial j = k.descFactorial j :=
              (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose k j).symm
            have hle : k.descFactorial j ≤ k ^ j := Nat.descFactorial_le_pow k j
            exact_mod_cast hnat ▸ hle
          have htwo_le_fac : ∀ j : Nat, 1 ≤ j →
              (2 : ℚ) ^ (j - 1) ≤ (Nat.factorial j : ℚ) := by
            intro j hj
            induction j with
            | zero => omega
            | succ j ihj =>
                cases j with
                | zero => norm_num
                | succ t =>
                    have hih := ihj (by omega)
                    have hfac_t : (Nat.factorial (t + 2) : ℚ) =
                        ((t + 2 : Nat) : ℚ) * (Nat.factorial (t + 1) : ℚ) := by
                      exact_mod_cast Nat.factorial_succ (t + 1)
                    have ht2 : (2 : ℚ) ≤ ((t + 2 : Nat) : ℚ) := by
                      exact_mod_cast (by omega : 2 ≤ t + 2)
                    have hpow : (2 : ℚ) ^ (t + 1) = 2 * (2 : ℚ) ^ t := by rw [pow_succ']
                    rw [Nat.add_sub_cancel, hfac_t, hpow]
                    exact mul_le_mul ht2 hih (by positivity) (by positivity)
          have hsum_inv :
              ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial j : ℚ) ≤ 3 := by
            have hsplit : ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial j : ℚ) =
                1 + ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℚ) / (Nat.factorial j : ℚ) := by
              rw [Finset.sum_range_eq_add_Ico _ (by omega)]
              simp
            have hico : ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℚ) / (Nat.factorial j : ℚ) ≤
                ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℚ) / (2 : ℚ) ^ (j - 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
              exact one_div_le_one_div_of_le (by positivity) (htwo_le_fac j hj1)
            have hgeom : ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℚ) / (2 : ℚ) ^ (j - 1) =
                2 - 1 / (2 : ℚ) ^ (k - 1) := by
              suffices hgeom' : ∀ N : Nat, 1 ≤ N →
                  ∑ j ∈ Finset.Ico 1 (N + 1), (1 : ℚ) / (2 : ℚ) ^ (j - 1) =
                    2 - 1 / (2 : ℚ) ^ (N - 1) from hgeom' k (by omega)
              intro N hN
              induction N with
              | zero => omega
              | succ r ihr =>
                  cases r with
                  | zero =>
                      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
                      norm_num
                  | succ s =>
                      have hih := ihr (by omega)
                      rw [Finset.sum_Ico_succ_top (by omega), hih]
                      have hsub1 : s + 1 + 1 - 1 = s + 1 := by omega
                      have hsub2 : s + 1 - 1 = s := by omega
                      rw [hsub1, hsub2, pow_succ (2 : ℚ) s]
                      ring
            have hnonneg : 0 ≤ 1 / (2 : ℚ) ^ (k - 1) := by positivity
            linarith
          have hbinom : ((k + 1 : Nat) : ℚ) ^ k ≤ (3 : ℚ) * (k : ℚ) ^ k := by
            have hbinom_nat : (k + 1) ^ k =
                ∑ j ∈ Finset.range (k + 1), k ^ j * 1 ^ (k - j) * Nat.choose k j := by
              exact add_pow k 1 k
            have hbinom_cast : ((k + 1 : Nat) : ℚ) ^ k =
                ∑ j ∈ Finset.range (k + 1),
                  (k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) := by
              exact_mod_cast hbinom_nat
            rw [hbinom_cast]
            have hterm : ∀ j ∈ Finset.range (k + 1),
                (k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) ≤
                  ((1 : ℚ) / (Nat.factorial (k - j) : ℚ)) * (k : ℚ) ^ k := by
              intro j hj
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hch := hchoose (k - j) (by omega)
              rw [Nat.choose_symm hjk] at hch
              have hkf_pos : (0 : ℚ) < (Nat.factorial (k - j) : ℚ) :=
                Nat.cast_pos.mpr (Nat.factorial_pos (k - j))
              have hsplit_pow : (k : ℚ) ^ (k - j) * (k : ℚ) ^ j = (k : ℚ) ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hjk]
              have h1 :
                  ((k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) *
                    (Nat.factorial (k - j) : ℚ) ≤ (k : ℚ) ^ k := by
                calc
                  ((k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) *
                      (Nat.factorial (k - j) : ℚ)
                      = ((Nat.choose k j : ℚ) * (Nat.factorial (k - j) : ℚ)) *
                          (k : ℚ) ^ j := by
                        simp only [one_pow, mul_one]; ring
                  _ ≤ (k : ℚ) ^ (k - j) * (k : ℚ) ^ j :=
                      mul_le_mul_of_nonneg_right hch (by positivity)
                  _ = (k : ℚ) ^ k := hsplit_pow
              have h2 :
                  (k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) ≤
                    (k : ℚ) ^ k / (Nat.factorial (k - j) : ℚ) :=
                (le_div_iff₀ hkf_pos).mpr h1
              calc
                (k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)
                    ≤ (k : ℚ) ^ k / (Nat.factorial (k - j) : ℚ) := h2
                _ = ((1 : ℚ) / (Nat.factorial (k - j) : ℚ)) * (k : ℚ) ^ k := by ring
            have hsum_le :
                ∑ j ∈ Finset.range (k + 1),
                    (k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) ≤
                  ∑ j ∈ Finset.range (k + 1),
                    ((1 : ℚ) / (Nat.factorial (k - j) : ℚ)) * (k : ℚ) ^ k :=
              Finset.sum_le_sum hterm
            have hrefl :
                ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial (k - j) : ℚ) =
                  ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial j : ℚ) := by
              exact Finset.sum_range_reflect (fun j => (1 : ℚ) / (Nat.factorial j : ℚ)) (k + 1)
            calc
              ∑ j ∈ Finset.range (k + 1),
                  (k : ℚ) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)
                  ≤ ∑ j ∈ Finset.range (k + 1),
                      ((1 : ℚ) / (Nat.factorial (k - j) : ℚ)) * (k : ℚ) ^ k := hsum_le
              _ = (∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial (k - j) : ℚ)) *
                    (k : ℚ) ^ k := (Finset.sum_mul _ _ _).symm
              _ = (∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial j : ℚ)) *
                    (k : ℚ) ^ k := by
                    rw [hrefl]
              _ ≤ 3 * (k : ℚ) ^ k := mul_le_mul_of_nonneg_right hsum_inv (by positivity)
          have hpow_succ :
              ((k + 1 : Nat) : ℚ) ^ (k + 1) =
                ((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ) ^ k := by
            rw [pow_succ']
          have h3succ : (3 : ℚ) ^ (k + 1) = 3 * (3 : ℚ) ^ k := by rw [pow_succ']
          rw [hpow_succ, h3succ, hfac]
          calc
            ((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ) ^ k
                ≤ ((k + 1 : Nat) : ℚ) * (3 * (k : ℚ) ^ k) :=
                  mul_le_mul_of_nonneg_left hbinom (Nat.cast_nonneg _)
            _ ≤ ((k + 1 : Nat) : ℚ) * (3 * ((3 : ℚ) ^ k * (k.factorial : ℚ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left ih (by norm_num)) (Nat.cast_nonneg _)
            _ = 3 * (3 : ℚ) ^ k * (((k + 1 : Nat) : ℚ) * (k.factorial : ℚ)) := by ring

end CapacityAndAlexandrovFenchel

/-! ## Section 4: Strict Separation `IsRealStable ⊊ IsLorentzian` via Fano `F_7` -/

section FanoStrictSeparation

/-- The `7` lines of the Fano plane `PG(2, 2)` on `Fin 7`:
`{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}`. -/
def fanoLines : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]

/-- The `28` bases of the Fano matroid `F_7` on `Fin 7` (all `35` triples minus the `7` lines). -/
def fanoBasesList : List (List (Fin 7)) :=
  [ [0,1,3], [0,1,4], [0,1,5], [0,1,6],
    [0,2,3], [0,2,4], [0,2,5], [0,2,6],
    [0,3,5], [0,3,6], [0,4,5], [0,4,6],
    [1,2,3], [1,2,4], [1,2,5], [1,2,6],
    [1,3,4], [1,3,6], [1,4,5], [1,5,6],
    [2,3,4], [2,3,5], [2,4,6], [2,5,6],
    [3,4,5], [3,4,6], [3,5,6], [4,5,6] ]

/-- `Finset` of all `28` bases of the Fano matroid `F_7`. -/
def fanoBases : Finset (Finset (Fin 7)) :=
  (fanoBasesList.map List.toFinset).toFinset

/-- Concrete Fano matroid `F_7` (`7` elements, rank `3`, `28` bases), with choice-free
kernel-verified `M`-convexity (`decide`). -/
def fanoMatroid : FinMatroid 7 where
  rank := 3
  bases := fanoBases
  nonempty := listBases_nonempty [0, 1, 3] fanoBasesList (by decide)
  homog := isHomogList_sound 3 fanoBasesList (by decide)
  mconvex := isMConvexList_sound fanoBasesList (by decide)

/-- Unique third point on the Fano line containing distinct points `i ≠ j` (returns `0` if `i = j`). -/
def fanoThird (i j : Fin 7) : Fin 7 :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => 2
  | 0, 2 | 2, 0 => 1
  | 1, 2 | 2, 1 => 0
  | 0, 3 | 3, 0 => 4
  | 0, 4 | 4, 0 => 3
  | 3, 4 | 4, 3 => 0
  | 0, 5 | 5, 0 => 6
  | 0, 6 | 6, 0 => 5
  | 5, 6 | 6, 5 => 0
  | 1, 3 | 3, 1 => 5
  | 1, 5 | 5, 1 => 3
  | 3, 5 | 5, 3 => 1
  | 1, 4 | 4, 1 => 6
  | 1, 6 | 6, 1 => 4
  | 4, 6 | 6, 4 => 1
  | 2, 3 | 3, 2 => 6
  | 2, 6 | 6, 2 => 3
  | 3, 6 | 6, 3 => 2
  | 2, 4 | 4, 2 => 5
  | 2, 5 | 5, 2 => 4
  | 4, 5 | 5, 4 => 2
  | _, _ => 0

private theorem fano_card_eq_three : ∀ S ∈ fanoBases, S.card = 3 :=
  fanoMatroid.homog

private theorem fanoThird_ne (i j : Fin 7) (hij : i ≠ j) :
    fanoThird i j ≠ i ∧ fanoThird i j ≠ j := by
  revert i j hij
  decide

private theorem fano_directionalHessian_formula (v : Fin 7 → ℚ) (i j : Fin 7) :
    directionalHessian fanoBases v i j =
      if i = j then 0 else (∑ k : Fin 7, v k) - v i - v j - v (fanoThird i j) := by
  by_cases hij : i = j
  · simp [directionalHessian, hij]
  · simp only [directionalHessian, hij, ↓reduceIte]
    have hcoeff : ∀ (S : Finset (Fin 7)), S.card = 3 →
        (if i ∈ S ∧ j ∈ S then ∏ k ∈ (S.erase i).erase j, v k else 0) =
        ∑ k : Fin 7, if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then v k else 0 := by
      intro S hS
      by_cases hmem : i ∈ S ∧ j ∈ S
      · simp only [hmem, and_self, ↓reduceIte]
        have h1 : (S.erase i).card = 2 := by
          rw [Finset.card_erase_of_mem hmem.1, hS]
        have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hmem.2⟩
        have h2 : ((S.erase i).erase j).card = 1 := by
          rw [Finset.card_erase_of_mem hj_er, h1]
        obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h2
        have hk₀_mem : k₀ ∈ (S.erase i).erase j := by rw [hk₀]; simp
        have hki : k₀ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀_mem).2).1
        have hkj : k₀ ≠ j := (Finset.mem_erase.mp hk₀_mem).1
        have hkS : k₀ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀_mem).2).2
        have hSeq : S = ({i, j, k₀} : Finset (Fin 7)) := by
          ext m
          constructor
          · intro hm
            by_cases hmi : m = i
            · simp [hmi]
            · by_cases hmj : m = j
              · simp [hmj]
              · have hm_er : m ∈ (S.erase i).erase j :=
                  Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, hm⟩⟩
                rw [hk₀, Finset.mem_singleton] at hm_er
                simp [hm_er]
          · intro hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact hmem.1
            · exact hmem.2
            · exact hkS
        rw [hk₀, Finset.prod_singleton]
        symm
        have huniq : ∀ k : Fin 7,
            (if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then v k else 0) =
            if k = k₀ then v k₀ else 0 := fun k => by
          by_cases hk : k = k₀
          · subst hk; simp [hki, hkj, hSeq]
          · have hnot : ¬ (k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7))) := by
              rintro ⟨hki', hkj', heq⟩
              have hmemk : k ∈ ({i, j, k} : Finset (Fin 7)) := by simp
              rw [← heq, hSeq] at hmemk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmemk
              rcases hmemk with rfl | rfl | rfl
              · exact absurd rfl hki'
              · exact absurd rfl hkj'
              · exact absurd rfl hk
            simp [hk, hnot]
        simp_rw [huniq, Finset.sum_ite_eq']
        simp
      · simp only [hmem, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hcond : k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7))
        · exfalso; apply hmem; rw [hcond.2.2]; simp
        · simp [hcond]
    have hsum_congr :
        (∑ S ∈ fanoBases, if i ∈ S ∧ j ∈ S then ∏ k ∈ (S.erase i).erase j, v k else 0) =
        ∑ k : Fin 7, v k *
          (∑ S ∈ fanoBases, if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then (1 : ℚ) else 0) := by
      calc
        ∑ S ∈ fanoBases, (if i ∈ S ∧ j ∈ S then ∏ k ∈ (S.erase i).erase j, v k else 0)
            = ∑ S ∈ fanoBases, ∑ k : Fin 7,
                if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then v k else 0 := by
              refine Finset.sum_congr rfl fun S hS => hcoeff S (fano_card_eq_three S hS)
        _ = ∑ k : Fin 7, ∑ S ∈ fanoBases,
              if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then v k else 0 :=
            Finset.sum_comm
        _ = ∑ k : Fin 7, v k *
              (∑ S ∈ fanoBases,
                if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then (1 : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    have hind : ∀ k : Fin 7,
        (∑ S ∈ fanoBases,
          if k ≠ i ∧ k ≠ j ∧ S = ({i, j, k} : Finset (Fin 7)) then (1 : ℚ) else 0) =
        if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then 1 else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp
      · by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hki, hkj, ne_eq, not_false_eq_true, true_and]
          have hsum :
              (∑ S ∈ fanoBases, if S = ({i, j, k} : Finset (Fin 7)) then (1 : ℚ) else 0) =
              if ({i, j, k} : Finset (Fin 7)) ∈ fanoBases then 1 else 0 := by
            simp [Finset.sum_ite_eq']
          have hmem_iff : ({i, j, k} : Finset (Fin 7)) ∈ fanoBases ↔
              fanoBasesList.any (fun b => listSetEq b [i, j, k]) = true := by
            unfold fanoBases
            simp only [List.mem_toFinset, List.mem_map, List.any_eq_true, listSetEq_iff]
            have htri : ([i, j, k] : List (Fin 7)).toFinset = ({i, j, k} : Finset (Fin 7)) := by
              ext m; simp
            rw [htri]
          have hbool : ∀ i₀ j₀ k₀ : Fin 7, i₀ ≠ j₀ → k₀ ≠ i₀ → k₀ ≠ j₀ →
              fanoBasesList.any (fun b => listSetEq b [i₀, j₀, k₀]) =
                decide (k₀ ≠ fanoThird i₀ j₀) := by
            decide
          rw [hsum]
          by_cases hth : k ≠ fanoThird i j
          · have hmem : ({i, j, k} : Finset (Fin 7)) ∈ fanoBases :=
              hmem_iff.mpr ((hbool i j k hij hki hkj).trans (decide_eq_true hth))
            simp [hmem, hth]
          · have hnot : ({i, j, k} : Finset (Fin 7)) ∉ fanoBases := fun hm => by
              have ht := (hbool i j k hij hki hkj).symm.trans (hmem_iff.mp hm)
              exact hth (of_decide_eq_true ht)
            simp [hnot, hth]
    rw [hsum_congr]
    simp_rw [hind]
    have hne_th : fanoThird i j ≠ i ∧ fanoThird i j ≠ j := fanoThird_ne i j hij
    have hsplit_sum :
        (∑ k : Fin 7, v k * (if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then (1 : ℚ) else 0)) =
        (∑ k : Fin 7, v k) - v i - v j - v (fanoThird i j) := by
      have hadd :
          (∑ k : Fin 7, v k * (if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then (1 : ℚ) else 0)) +
          v i + v j + v (fanoThird i j) = ∑ k : Fin 7, v k := by
        have hid : ∀ k : Fin 7,
            v k * (if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then (1 : ℚ) else 0) +
              (if k = i then v k else 0) + (if k = j then v k else 0) +
              (if k = fanoThird i j then v k else 0) = v k := fun k => by
          by_cases hki : k = i
          · subst hki; simp [hij, hne_th.1.symm]
          · by_cases hkj : k = j
            · subst hkj; simp [hki, hne_th.2.symm]
            · by_cases hkt : k = fanoThird i j
              · subst hkt; simp [hki, hkj]
              · simp [hki, hkj, hkt]
        calc
          (∑ k : Fin 7, v k * (if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then (1 : ℚ) else 0)) +
              v i + v j + v (fanoThird i j)
              = (∑ k : Fin 7, v k * (if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then (1 : ℚ) else 0)) +
                (∑ k : Fin 7, if k = i then v k else 0) +
                (∑ k : Fin 7, if k = j then v k else 0) +
                (∑ k : Fin 7, if k = fanoThird i j then v k else 0) := by
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = ∑ k : Fin 7,
                (v k * (if k ≠ i ∧ k ≠ j ∧ k ≠ fanoThird i j then (1 : ℚ) else 0) +
                  (if k = i then v k else 0) + (if k = j then v k else 0) +
                  (if k = fanoThird i j then v k else 0)) := by
                simp only [← Finset.sum_add_distrib]
          _ = ∑ k : Fin 7, v k := Finset.sum_congr rfl fun k _ => hid k
      linarith
    exact hsplit_sum

private theorem fin7_sum_eq (f : Fin 7 → ℚ) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  ring

private theorem fin7_perm_sum (i a1 b1 a2 b2 a3 b3 : Fin 7)
    (huniv : ∀ j : Fin 7, j = i ∨ j = a1 ∨ j = b1 ∨ j = a2 ∨ j = b2 ∨ j = a3 ∨ j = b3)
    (hnd : ([i, a1, b1, a2, b2, a3, b3] : List (Fin 7)).Nodup) (f : Fin 7 → ℚ) :
    (∑ j : Fin 7, f j) = f i + f a1 + f b1 + f a2 + f b2 + f a3 + f b3 := by
  have hs : (Finset.univ : Finset (Fin 7)) =
      ({i, a1, b1, a2, b2, a3, b3} : Finset (Fin 7)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact huniv j
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hi1, hi2, hi3, hi4, hi5, hi6⟩,
    ⟨ha12, ha13, ha14, ha15, ha16⟩,
    ⟨hb13, hb14, hb15, hb16⟩,
    ⟨ha24, ha25, ha26⟩,
    ⟨hb25, hb26⟩, ha36⟩
  rw [hs]
  rw [Finset.sum_insert (by simp [hi1, hi2, hi3, hi4, hi5, hi6])]
  rw [Finset.sum_insert (by simp [ha12, ha13, ha14, ha15, ha16])]
  rw [Finset.sum_insert (by simp [hb13, hb14, hb15, hb16])]
  rw [Finset.sum_insert (by simp [ha24, ha25, ha26])]
  rw [Finset.sum_insert (by simp [hb25, hb26])]
  rw [Finset.sum_insert (by simp [ha36])]
  rw [Finset.sum_singleton]
  ring

private theorem fano_row_eval (v x : Fin 7 → ℚ) (i a1 b1 a2 b2 a3 b3 : Fin 7)
    (huniv : ∀ j : Fin 7, j = i ∨ j = a1 ∨ j = b1 ∨ j = a2 ∨ j = b2 ∨ j = a3 ∨ j = b3)
    (hnd : ([i, a1, b1, a2, b2, a3, b3] : List (Fin 7)).Nodup)
    (h3a1 : fanoThird i a1 = b1) (h3b1 : fanoThird i b1 = a1)
    (h3a2 : fanoThird i a2 = b2) (h3b2 : fanoThird i b2 = a2)
    (h3a3 : fanoThird i a3 = b3) (h3b3 : fanoThird i b3 = a3) :
    (∑ j : Fin 7, x i * directionalHessian fanoBases v i j * x j) =
      x i * ((v a2 + v b2 + v a3 + v b3) * (x a1 + x b1) +
             (v a1 + v b1 + v a3 + v b3) * (x a2 + x b2) +
             (v a1 + v b1 + v a2 + v b2) * (x a3 + x b3)) := by
  have hV : (∑ k : Fin 7, v k) = v i + v a1 + v b1 + v a2 + v b2 + v a3 + v b3 :=
    fin7_perm_sum i a1 b1 a2 b2 a3 b3 huniv hnd v
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  rcases hnd' with ⟨⟨hi1, hi2, hi3, hi4, hi5, hi6⟩, _⟩
  rw [fin7_perm_sum i a1 b1 a2 b2 a3 b3 huniv hnd]
  simp only [fano_directionalHessian_formula, hV, ↓reduceIte,
    hi1, hi2, hi3, hi4, hi5, hi6, h3a1, h3b1, h3a2, h3b2, h3a3, h3b3]
  ring

private theorem fano_sos_identity (v x : Fin 7 → ℚ) :
    let V := ∑ k : Fin 7, v k
    (∑ i : Fin 7, (V - v i) * x i) ^ 2 -
      V * (∑ i : Fin 7, ∑ j : Fin 7, x i * directionalHessian fanoBases v i j * x j) =
    (fanoLines.map fun (a, b, c) =>
      let VL := v a + v b + v c
      ((VL - v a) * x a + (VL - v b) * x b + (VL - v c) * x c) ^ 2 +
      v a * (V - VL) * (x b + x c) ^ 2 +
      v b * (V - VL) * (x a + x c) ^ 2 +
      v c * (V - VL) * (x a + x b) ^ 2).sum := by
  intro V
  have hr0 := fano_row_eval v x 0 1 2 3 4 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr1 := fano_row_eval v x 1 0 2 3 5 4 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr2 := fano_row_eval v x 2 0 1 3 6 4 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr3 := fano_row_eval v x 3 0 4 1 5 2 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr4 := fano_row_eval v x 4 0 3 1 6 2 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr5 := fano_row_eval v x 5 0 6 1 3 2 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr6 := fano_row_eval v x 6 0 5 1 4 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [V, fanoLines]
  rw [fin7_sum_eq (fun i => ∑ j : Fin 7, x i * directionalHessian fanoBases v i j * x j)]
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]
  simp_rw [fin7_sum_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

/-- **Unconditional Lorentzian Signature of the Fano Matroid `F_7`
(`fano_directionalHessian_hasAtMostOnePosEig`):**
For **every** nonzero nonnegative vector `v : Fin 7 → ℚ` (`∀ i, 0 ≤ v i` and `∃ i, 0 < v i`,
including every single-element link `v = e_k` and every strictly positive `v ∈ (ℚ_{>0})^7`),
the directional Hessian `directionalHessian fanoBases v` has at most one positive eigenvalue. -/
theorem fano_directionalHessian_hasAtMostOnePosEig (v : Fin 7 → ℚ)
    (hv_nn : ∀ i : Fin 7, 0 ≤ v i) (hv_pos : ∃ i : Fin 7, 0 < v i) :
    HasAtMostOnePosEig (directionalHessian fanoBases v) := by
  let V : ℚ := ∑ k : Fin 7, v k
  obtain ⟨i₀, hi₀⟩ := hv_pos
  have hV_pos : 0 < V := by
    have h1 : v i₀ ≤ V := Finset.single_le_sum (fun k _ => hv_nn k) (Finset.mem_univ i₀)
    linarith
  let ℓ : Fin 7 → ℚ := fun i => V - v i
  have hℓ_ne : ∃ j : Fin 7, ℓ j ≠ 0 := by
    let j : Fin 7 := if i₀ = 0 then 1 else 0
    have hji : j ≠ i₀ := by
      dsimp only [j]
      split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    have hv_ge : v i₀ ≤ ℓ j := by
      dsimp only [ℓ, V]
      have hsub : ({i₀, j} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => hv_nn k)
      rw [Finset.sum_pair hji.symm] at hsum_ge
      linarith
    exact ⟨j, ne_of_gt (lt_of_lt_of_le hi₀ hv_ge)⟩
  refine ⟨ℓ, hℓ_ne, fun x hx => ?_⟩
  have hid := fano_sos_identity v x
  dsimp only at hid
  change (∑ i : Fin 7, ℓ i * x i) ^ 2 -
      V * (∑ i : Fin 7, ∑ j : Fin 7, x i * directionalHessian fanoBases v i j * x j) = _ at hid
  rw [hx, zero_pow (by decide), zero_sub] at hid
  have hline_nn : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      0 ≤ ((v a + v b + v c - v a) * x a + (v a + v b + v c - v b) * x b +
        (v a + v b + v c - v c) * x c) ^ 2 +
      v a * (V - (v a + v b + v c)) * (x b + x c) ^ 2 +
      v b * (V - (v a + v b + v c)) * (x a + x c) ^ 2 +
      v c * (V - (v a + v b + v c)) * (x a + x b) ^ 2 := by
    intro a b c hab hac hbc
    have hsub : ({a, b, c} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hv_nn k)
    have ha_not : a ∉ ({b, c} : Finset (Fin 7)) := by simp [hab, hac]
    have hb_not : b ∉ ({c} : Finset (Fin 7)) := by simp [hbc]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton] at hsum_ge
    have hV_sub : 0 ≤ V - (v a + v b + v c) := by dsimp only [V]; linarith
    have ha0 := hv_nn a
    have hb0 := hv_nn b
    have hc0 := hv_nn c
    positivity
  have hrhs_nn : 0 ≤ (fanoLines.map fun (a, b, c) =>
      let VL := v a + v b + v c
      ((VL - v a) * x a + (VL - v b) * x b + (VL - v c) * x c) ^ 2 +
      v a * (V - VL) * (x b + x c) ^ 2 +
      v b * (V - VL) * (x a + x c) ^ 2 +
      v c * (V - VL) * (x a + x b) ^ 2).sum := by
    dsimp only [fanoLines]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hL0 := hline_nn 0 1 2 (by decide) (by decide) (by decide)
    have hL1 := hline_nn 0 3 4 (by decide) (by decide) (by decide)
    have hL2 := hline_nn 0 5 6 (by decide) (by decide) (by decide)
    have hL3 := hline_nn 1 3 5 (by decide) (by decide) (by decide)
    have hL4 := hline_nn 1 4 6 (by decide) (by decide) (by decide)
    have hL5 := hline_nn 2 3 6 (by decide) (by decide) (by decide)
    have hL6 := hline_nn 2 4 5 (by decide) (by decide) (by decide)
    linarith
  have hneg : 0 ≤ -(V * ∑ i : Fin 7, ∑ j : Fin 7, x i * directionalHessian fanoBases v i j * x j) := by
    linarith [hid, hrhs_nn]
  nlinarith

/-- **The Fano Matroid `F_7` is Lorentzian (`fano_isLorentzian`):**
`fanoBases` is nonempty, `M`-convex, equicardinal of rank `3`, and every strictly positive
directional Hessian has at most one positive eigenvalue. -/
theorem fano_isLorentzian : IsLorentzianSquarefree fanoBases :=
  ⟨fanoMatroid.nonempty, fanoMatroid.mconvex, ⟨3, by decide, fanoMatroid.homog⟩,
    fun v hv => fano_directionalHessian_hasAtMostOnePosEig v
      (fun i => le_of_lt (hv i)) ⟨0, hv 0⟩⟩

/-- Explicit Gaussian-rational vector `fanoUHPRoot : Fin 7 → ℚ[i]` in the upper half-plane `UHP^7`:
`z₀ = -4 + (5/3) i`, `z₁ = z₂ = -3 + i`, `z₃ = z₄ = z₅ = z₆ = 6 + i`. -/
def fanoUHPRoot : Fin 7 → RatComplex
  | 0 => ⟨-4, 5 / 3⟩
  | 1 => ⟨-3, 1⟩
  | 2 => ⟨-3, 1⟩
  | _ => ⟨6, 1⟩

/-- Every coordinate of `fanoUHPRoot` has strictly positive imaginary part (`Im(z_j) > 0`). -/
theorem fano_uhp_root_pos_im : ∀ j : Fin 7, 0 < (fanoUHPRoot j).im := by
  intro j
  fin_cases j <;> norm_num [fanoUHPRoot]

/-- **Explicit Vanishing Witness on `UHP^7` (`fano_uhp_root_vanishes`):**
The Fano basis-generating polynomial evaluates identically to `0 + 0 i` at `fanoUHPRoot ∈ UHP^7`. -/
theorem fano_uhp_root_vanishes :
    evalSquarefreeHomogC fanoBasesList fanoUHPRoot = RatComplex.zero := by
  simp only [evalSquarefreeHomogC, fanoBasesList, fanoUHPRoot, ratComplexSum, ratComplexProd,
    RatComplex.add, RatComplex.mul, RatComplex.one, List.map_cons, List.map_nil, RatComplex.zero]
  congr 1 <;> norm_num

/-- **Fano Matroid `F_7` Is Lorentzian Yet Not Real-Stable (`fano_lorentzian_not_real_stable`):**
Refutes Brändén's complex real-stability (`IsRealStableOnRatUHP`) on `F_7`. -/
theorem fano_lorentzian_not_real_stable : ¬ IsRealStableOnRatUHP fanoBasesList := by
  intro hstable
  exact hstable fanoUHPRoot fano_uhp_root_pos_im fano_uhp_root_vanishes

/-- Uniform matroid `U_{2, 2}` on `Fin 2` (`f(x₀, x₁) = x₀ x₁`), witnessing a polynomial that is
simultaneously real-stable and Lorentzian. -/
def u22BasesList : List (List (Fin 2)) :=
  [[0, 1]]

/-- `Finset` representation of `U_{2, 2}` bases (`{{0, 1}}`). -/
def u22Bases : Finset (Finset (Fin 2)) :=
  (u22BasesList.map List.toFinset).toFinset

/-- `U_{2, 2}` is both Lorentzian and real-stable on `UHP_ℚ^2`. -/
theorem u22_isLorentzian_and_realStable :
    IsLorentzianSquarefree u22Bases ∧ IsRealStableOnRatUHP u22BasesList := by
  refine ⟨⟨listBases_nonempty [0, 1] u22BasesList (by decide),
    isMConvexList_sound u22BasesList (by decide),
    ⟨2, by decide, isHomogList_sound 2 u22BasesList (by decide)⟩,
    fun v _ => ?_⟩, fun z hz => ?_⟩
  · refine ⟨fun i => if i = 0 then 1 else 0, ⟨0, by norm_num⟩, fun x hx => ?_⟩
    have hx0 : x 0 = 0 := by simpa [Fin.sum_univ_two] using hx
    simp [Fin.sum_univ_two, hx0, directionalHessian]
  · simp only [evalSquarefreeHomogC, u22BasesList, List.map_cons, List.map_nil,
      ratComplexSum, ratComplexProd, RatComplex.add, RatComplex.mul, RatComplex.one,
      RatComplex.zero]
    intro heq
    have him := congrArg RatComplex.im heq
    have hre := congrArg RatComplex.re heq
    dsimp only at him hre
    have h0 := hz 0
    have h1 := hz 1
    -- Since `Im(z_0) > 0` and `Im(z_1) > 0`, `z_0 * z_1 ≠ 0`:
    have hnz : ((z 0).re ^ 2 + (z 0).im ^ 2) * ((z 1).re ^ 2 + (z 1).im ^ 2) > 0 := by positivity
    have hsq : ((z 0).re * (z 1).re - (z 0).im * (z 1).im) ^ 2 +
        ((z 0).re * (z 1).im + (z 0).im * (z 1).re) ^ 2 =
        ((z 0).re ^ 2 + (z 0).im ^ 2) * ((z 1).re ^ 2 + (z 1).im ^ 2) := by ring
    nlinarith

/-- **Strict Separation `IsRealStable ⊊ IsLorentzian` (`isRealStable_strictly_contained_in_isLorentzian`):**
Unites `U_{2, 2}` (in the intersection `IsRealStable ∩ IsLorentzian`) with the Fano matroid `F_7`
(`fanoBases` is Lorentzian yet vanishes at `fanoUHPRoot ∈ UHP^7`). -/
theorem isRealStable_strictly_contained_in_isLorentzian :
    (IsLorentzianSquarefree u22Bases ∧ IsRealStableOnRatUHP u22BasesList) ∧
    (IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList) :=
  ⟨u22_isLorentzian_and_realStable, fano_isLorentzian, fano_lorentzian_not_real_stable⟩

end FanoStrictSeparation

end PNP.BrandenHuhLorentzianCore
