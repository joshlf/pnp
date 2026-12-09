/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResPCRingSystemCore
import PNP.DAGResolutionWidthSize

/-!
# Extension-Variable Resolution Simulation and Width Pullback for `Res_R(PC_d)`

Formalizes Khaniki's Section 3 extension simulation (`Lemma 3.3(1)` and `Lemma 3.3(2)`) uniting
DAG-like (`Res_R(PC_d)`) and tree-like (`Res*_R(PC_d)`) derivations over any finite nontrivial
commutative ring `R` and `1 ≤ d` (Khaniki, *ACM TOCL* 2022, `doi:10.1145/3506702`,
*ECCC TR20-034*):

1. **Deduplicated Extension-Variable Pool & `Ex(π)` (`Section 1`):**
   - Collects only non-Boolean, non-constant polynomials introduced by `lincomb` and `mulVar`
     steps (`dagExtPolys`, `treeExtPolys`), keeping the total extension variable pool at
     `≤ 3 * π.size` and total variable count at `≤ n + 3 * π.size + 1` (`[KHANIKI22-E5]`).
   - Maps `0 ↦ +t`, `C c (c ≠ 0) ↦ ¬t`, `X i - 1 ↦ +x_i`, `X i ↦ ¬x_i`, and each non-literal
     extension polynomial `p` to `+q_p` (`qLit`).
   - Builds `extCNF_dag` / `extCNF_tree` unconditionally containing `[t]` and used `[¬x_i, x_i]`
     Boolean axioms (`[KHANIKI22-E2]`), of width `≤ max (cnfWidth cnf) 3`.

2. **Subclause Resolution Simulation (`Lemma 3.3(1)`, `Section 2`):**
   - Replaces Khaniki's broken exact-clause `π_u` translation by the subclause invariant
     `D_k ⊆ C_k.map qLit` (`[KHANIKI22-E1]`), handling both complementary cancellations
     (`Q(f) = ¬Q(g)`) and `Q(af+bg) = ¬Q(f)` collapse, plus Case C (`Q(f) = Q(g)`) where `D_2`
     is dropped cleanly (`[P2-KHANIKI22-CATCH-2]`).
   - Proves `S_Res(Ex(π) ∪ F) ≤ 3 * π.size` (`simResPC_dag_to_dagRes`) and
     `S_{Res*}(Ex(t) ∪ F) ≤ 3 * t.size` (`simResPC_tree_to_treeRes`).

3. **All-Literal Width Pullback (`Lemma 3.3(2)`, `Section 3`):**
   - Defines `qPrimeLit` / `qPrimeClause` (`[x_i ↦ X i - 1]`, `[¬x_i ↦ X i]`, `[+t ↦ 0]`,
     `[¬t ↦ []]`, `[+q_p ↦ p]`, `[¬q_p ↦ ⋁_{a ≠ 0} (p - C a)]`) and constructs width-`≤ |R|(w + 1)`
     `TreeResPCProof` and `DAGResPCProof` refutations (`[KHANIKI22-E3,E4]`) for every `TreeRes`
     or `DAGRes` refutation of `Ex(π) ∪ F`.
-/

set_option autoImplicit false

namespace PNP.ResPCExtensionSimulation

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution (Lit Clause CNF TreeResTree TreeResProof nodup_length_le_of_subset)
open PNP.DAGResolutionWidthSize
  (DAGResStep DAGResProof dagStepsValid dagStepsWidth clauseWidth clauseWidth_le_cnfWidth
   cnfWidth cnfWidth_le_of_all treeResWidth dedupLits mem_dedupLits nodup_dedupLits
   clauseWidth_le_dagStepsWidth dagStepsWidth_le_of_all)
open PNP.AlgebraicProofCore (polyDeg polyDeg_neg polyDeg_X_le)
open PNP.ResPCRingSystemCore

/-! ## Section 1: Polynomial Discrimination, Extension Pool `extPolys`, `qLit`, & `Ex(π)` -/

section ExtPoolAndQLit

/-- Deduplicate a list preserving membership while never increasing length. -/
def dedupPolyList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupPolyList xs else x :: dedupPolyList xs

/-- Membership in `dedupPolyList xs` is identical to membership in `xs`. -/
@[simp] theorem mem_dedupPolyList {α : Type} [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedupPolyList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupPolyList]
  | cons a as ih =>
      dsimp only [dedupPolyList]
      split_ifs with ha
      · rw [ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => h1 ▸ ha) id⟩
      · simp only [List.mem_cons, ih]

/-- `dedupPolyList xs` is duplicate-free (`Nodup`). -/
theorem nodup_dedupPolyList {α : Type} [DecidableEq α] (xs : List α) :
    (dedupPolyList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      dsimp only [dedupPolyList]
      split_ifs with ha
      · exact ih
      · exact List.nodup_cons.mpr ⟨fun h => ha (mem_dedupPolyList.mp h), ih⟩

/-- Length of `dedupPolyList xs` is at most `xs.length`. -/
theorem length_dedupPolyList_le {α : Type} [DecidableEq α] (xs : List α) :
    (dedupPolyList xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons _ as ih =>
      dsimp only [dedupPolyList]
      split_ifs
      · exact Nat.le_trans ih (Nat.le_succ _)
      · simp only [List.length_cons]; omega

/-- Over any `[Nontrivial R]`, `MvPolynomial.X v ≠ 0`. -/
theorem X_ne_zero {R : Type} [CommRing R] [Nontrivial R] {n : Nat} (v : Fin n) :
    (MvPolynomial.X v : MvPolynomial (Fin n) R) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) h
  simp at hev

/-- Over any `[Nontrivial R]`, `MvPolynomial.X v - 1 ≠ 0`. -/
theorem X_sub_one_ne_zero {R : Type} [CommRing R] [Nontrivial R] {n : Nat} (v : Fin n) :
    (MvPolynomial.X v - 1 : MvPolynomial (Fin n) R) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) h
  simp only [map_sub, MvPolynomial.eval_X, map_one, zero_sub, map_zero, neg_eq_zero] at hev
  exact one_ne_zero hev

/-- Over any `[Nontrivial R]`, `MvPolynomial.X v ≠ MvPolynomial.C c`. -/
theorem X_ne_C {R : Type} [CommRing R] [Nontrivial R] {n : Nat} (v : Fin n) (c : R) :
    (MvPolynomial.X v : MvPolynomial (Fin n) R) ≠ MvPolynomial.C c := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) h
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
  exact one_ne_zero (h1.trans h0.symm)

/-- Over any `[Nontrivial R]`, `MvPolynomial.X v - 1 ≠ MvPolynomial.C c`. -/
theorem X_sub_one_ne_C {R : Type} [CommRing R] [Nontrivial R] {n : Nat} (v : Fin n) (c : R) :
    (MvPolynomial.X v - 1 : MvPolynomial (Fin n) R) ≠ MvPolynomial.C c := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) h
  simp only [map_sub, MvPolynomial.eval_X, map_one, MvPolynomial.eval_C, zero_sub, sub_self]
    at h0 h1
  exact one_ne_zero (neg_eq_zero.mp (h0.trans h1.symm))

/-- Over any `[Nontrivial R]`, `MvPolynomial.X i - 1 ≠ MvPolynomial.X j`. -/
theorem X_sub_one_ne_X {R : Type} [CommRing R] [Nontrivial R] {n : Nat} (i j : Fin n) :
    (MvPolynomial.X i - 1 : MvPolynomial (Fin n) R) ≠ MvPolynomial.X j := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) h
  simp only [map_sub, MvPolynomial.eval_X, map_one, sub_self] at h1
  exact one_ne_zero h1.symm

/-- Over any `[Nontrivial R]`, `MvPolynomial.X i = MvPolynomial.X j ↔ i = j`. -/
theorem X_eq_X_iff {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {i j : Fin n} :
    (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.X j ↔ i = j := by
  constructor
  · intro h
    have hev := congrArg (MvPolynomial.eval (fun k : Fin n => if k = i then (1 : R) else 0)) h
    simp only [MvPolynomial.eval_X, ↓reduceIte] at hev
    by_cases hji : j = i
    · exact hji.symm
    · simp only [hji, ↓reduceIte] at hev
      exact absurd hev one_ne_zero
  · intro h; subst h; rfl

/-- Over any `[Nontrivial R]`, `MvPolynomial.X i - 1 = MvPolynomial.X j - 1 ↔ i = j`. -/
theorem X_sub_one_eq_iff {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {i j : Fin n} :
    (MvPolynomial.X i - 1 : MvPolynomial (Fin n) R) = MvPolynomial.X j - 1 ↔ i = j := by
  constructor
  · intro h
    have hX : (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.X j := by
      simpa only [sub_left_inj] using h
    exact X_eq_X_iff.mp hX
  · intro h; subst h; rfl

/-- Over any `[Nontrivial R]`, `resPCLitPoly R l₁ = resPCLitPoly R l₂ ↔ l₁ = l₂`. -/
theorem resPCLitPoly_inj {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {l₁ l₂ : Lit n} :
    resPCLitPoly R l₁ = resPCLitPoly R l₂ ↔ l₁ = l₂ := by
  constructor
  · intro h
    rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
    cases s₁ <;> cases s₂ <;> simp only [resPCLitPoly, ↓reduceIte, Bool.false_eq_true] at h
    · exact congrArg (fun v => Lit.mk v false) (X_eq_X_iff.mp h)
    · exact absurd h.symm (X_sub_one_ne_X v₂ v₁)
    · exact absurd h (X_sub_one_ne_X v₁ v₂)
    · exact congrArg (fun v => Lit.mk v true) (X_sub_one_eq_iff.mp h)
  · intro h; subst h; rfl

/-- Keep only non-Boolean, non-constant polynomials (with `¬ isBoolOrConstLit R p`). -/
noncomputable def filterNonBool {R : Type} [CommRing R] {n : Nat} :
    List (MvPolynomial (Fin n) R) → List (MvPolynomial (Fin n) R) :=
  List.filter (fun p => !decide (isBoolOrConstLit R p))

/-- Membership in `filterNonBool ps`. -/
@[simp] theorem mem_filterNonBool {R : Type} [CommRing R] {n : Nat}
    {ps : List (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n) R} :
    p ∈ filterNonBool ps ↔ p ∈ ps ∧ ¬ isBoolOrConstLit R p := by
  simp [filterNonBool]

/-- Length of `filterNonBool ps` is at most `ps.length`. -/
theorem length_filterNonBool_le {R : Type} [CommRing R] {n : Nat}
    (ps : List (MvPolynomial (Fin n) R)) : (filterNonBool ps).length ≤ ps.length :=
  List.length_filter_le _ _

/-- Raw non-Boolean extension polynomials touched by a single `DAGResPCStep` (at most `3`). -/
noncomputable def stepRawExtPolys {R : Type} [CommRing R] {n : Nat} :
    DAGResPCStep R n → List (MvPolynomial (Fin n) R)
  | .lincomb a b _ _ f g => [f, g, a • f + b • g]
  | .mulVar v _ f => [f, MvPolynomial.X v * f]
  | _ => []

/-- Length of `stepRawExtPolys s` is at most `3`. -/
theorem length_stepRawExtPolys_le {R : Type} [CommRing R] {n : Nat} (s : DAGResPCStep R n) :
    (stepRawExtPolys s).length ≤ 3 := by
  cases s <;> simp [stepRawExtPolys]

/-- Every polynomial in `stepRawExtPolys s` has degree `≤ d` when `s` is valid after prefix `acc`. -/
theorem stepRawExtPolys_deg_le {R : Type} [CommRing R] {n d : Nat}
    {axioms acc : List (ResPCClause R n)} (hacc : ∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d)
    {s : DAGResPCStep R n} (hv : s.isValid axioms d acc = true) :
    ∀ p ∈ stepRawExtPolys s, polyDeg p ≤ d := by
  intro p hp
  cases s with
  | axiomClause _ | boolAx _ | zeroAx | weaken _ _ | simplify _ _ | contractBool _ _ =>
      cases hp
  | lincomb a b i₁ i₂ f g =>
      simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hf⟩, hg⟩, hdeg⟩ := hv
      simp only [stepRawExtPolys, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hm1 : acc.getD i₁ [] ∈ acc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
        exact List.getElem_mem hi₁
      have hm2 : acc.getD i₂ [] ∈ acc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
        exact List.getElem_mem hi₂
      rcases hp with rfl | rfl | rfl
      · exact hacc _ hm1 p hf
      · exact hacc _ hm2 p hg
      · exact hdeg
  | mulVar v idx f =>
      simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hidx, hf⟩, hdeg⟩ := hv
      simp only [stepRawExtPolys, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hm : acc.getD idx [] ∈ acc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact List.getElem_mem hidx
      rcases hp with rfl | rfl
      · exact hacc _ hm p hf
      · exact hdeg

/-- Deduplicated extension polynomial pool extracted from a `DAGResPC` step sequence. -/
noncomputable def dagExtPolys {R : Type} [CommRing R] {n : Nat}
    (steps : List (DAGResPCStep R n)) : List (MvPolynomial (Fin n) R) :=
  dedupPolyList (filterNonBool (steps.flatMap stepRawExtPolys))

/-- Length of `dagExtPolys steps` is at most `3 * steps.length` (`[KHANIKI22-E5]`). -/
theorem length_dagExtPolys_le {R : Type} [CommRing R] {n : Nat}
    (steps : List (DAGResPCStep R n)) :
    (dagExtPolys steps).length ≤ 3 * steps.length := by
  refine le_trans (length_dedupPolyList_le _) (le_trans (length_filterNonBool_le _) ?_)
  induction steps with
  | nil => simp
  | cons s ss ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hs := length_stepRawExtPolys_le s
      omega

/-- Every polynomial in `dagExtPolys steps` satisfies `¬ isBoolOrConstLit R p`. -/
theorem dagExtPolys_nonBool {R : Type} [CommRing R] {n : Nat}
    (steps : List (DAGResPCStep R n)) {p : MvPolynomial (Fin n) R}
    (hp : p ∈ dagExtPolys steps) : ¬ isBoolOrConstLit R p :=
  (mem_filterNonBool.mp (mem_dedupPolyList.mp hp)).2

/-- `dagExtPolys steps` is duplicate-free. -/
theorem nodup_dagExtPolys {R : Type} [CommRing R] {n : Nat}
    (steps : List (DAGResPCStep R n)) : (dagExtPolys steps).Nodup :=
  nodup_dedupPolyList _

-- Raw polynomial degree bound across `stepRawExtPolys` in a valid `DAGResPCStep` list.
private theorem dagRawExtPolys_deg_le {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} :
    ∀ (steps : List (DAGResPCStep R n)) (acc : List (ResPCClause R n)),
      (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d) →
      dagResPCStepsValid axioms d acc steps = true →
      ∀ p ∈ steps.flatMap stepRawExtPolys, polyDeg p ≤ d := by
  intro steps acc hacc hv p hp_mem
  induction steps generalizing acc with
  | nil => simp at hp_mem
  | cons s ss ih =>
      simp only [dagResPCStepsValid, Bool.and_eq_true] at hv
      rw [List.flatMap_cons, List.mem_append] at hp_mem
      rcases hp_mem with hs_mem | hss_mem
      · exact stepRawExtPolys_deg_le hacc hv.1 p hs_mem
      · refine ih (acc ++ [dagResPCStepClause acc s]) ?_ hv.2 hss_mem
        have hdeg_s := dagResPCLines_deg_le (axioms := axioms) [s] acc hacc
          (by simp [dagResPCStepsValid, hv.1])
        simpa [dagResPCLinesAux] using hdeg_s

/-- Every polynomial in `dagExtPolys steps` has degree `≤ d` for a valid `DAGResPCProof`. -/
theorem dagExtPolys_deg_le {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)}
    (steps : List (DAGResPCStep R n)) (acc : List (ResPCClause R n))
    (hacc : ∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d)
    (hv : dagResPCStepsValid axioms d acc steps = true) :
    ∀ p ∈ dagExtPolys steps, polyDeg p ≤ d := fun _ hp =>
  dagRawExtPolys_deg_le steps acc hacc hv _ (mem_filterNonBool.mp (mem_dedupPolyList.mp hp)).1

/-- Deduplicated extension polynomial pool extracted from a `TreeResPCTree`. -/
noncomputable def treeRawExtPolys {R : Type} [CommRing R] {n : Nat} :
    TreeResPCTree R n → List (MvPolynomial (Fin n) R)
  | .axiomLeaf _ => []
  | .boolAxLeaf _ => []
  | .zeroAxLeaf => []
  | .weaken _ sub => treeRawExtPolys sub
  | .lincomb a b f g l r => treeRawExtPolys l ++ treeRawExtPolys r ++ [f, g, a • f + b • g]
  | .mulVar v f sub => treeRawExtPolys sub ++ [f, MvPolynomial.X v * f]
  | .simplify _ sub => treeRawExtPolys sub
  | .contractBool _ sub => treeRawExtPolys sub

/-- Length of `treeRawExtPolys t` is at most `3 * t.size`. -/
theorem length_treeRawExtPolys_le {R : Type} [CommRing R] {n : Nat}
    (t : TreeResPCTree R n) : (treeRawExtPolys t).length ≤ 3 * t.size := by
  induction t with
  | axiomLeaf _ | boolAxLeaf _ | zeroAxLeaf => simp [treeRawExtPolys, TreeResPCTree.size]
  | weaken _ _ ih | simplify _ _ ih | contractBool _ _ ih =>
      simp only [treeRawExtPolys, TreeResPCTree.size]; omega
  | lincomb _ _ _ _ _ _ ihL ihR =>
      simp only [treeRawExtPolys, List.length_append, List.length_cons, List.length_nil,
        TreeResPCTree.size]
      omega
  | mulVar _ _ _ ih =>
      simp only [treeRawExtPolys, List.length_append, List.length_cons, List.length_nil,
        TreeResPCTree.size]
      omega

/-- Deduplicated extension polynomial pool extracted from a `TreeResPCTree`. -/
noncomputable def treeExtPolys {R : Type} [CommRing R] {n : Nat}
    (t : TreeResPCTree R n) : List (MvPolynomial (Fin n) R) :=
  dedupPolyList (filterNonBool (treeRawExtPolys t))

/-- Length of `treeExtPolys t` is at most `3 * t.size` (`[KHANIKI22-E5]`). -/
theorem length_treeExtPolys_le {R : Type} [CommRing R] {n : Nat} (t : TreeResPCTree R n) :
    (treeExtPolys t).length ≤ 3 * t.size :=
  le_trans (length_dedupPolyList_le _)
    (le_trans (length_filterNonBool_le _) (length_treeRawExtPolys_le t))

/-- Every polynomial in `treeExtPolys t` satisfies `¬ isBoolOrConstLit R p`. -/
theorem treeExtPolys_nonBool {R : Type} [CommRing R] {n : Nat} (t : TreeResPCTree R n)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ treeExtPolys t) : ¬ isBoolOrConstLit R p :=
  (mem_filterNonBool.mp (mem_dedupPolyList.mp hp)).2

/-- `treeExtPolys t` is duplicate-free. -/
theorem nodup_treeExtPolys {R : Type} [CommRing R] {n : Nat} (t : TreeResPCTree R n) :
    (treeExtPolys t).Nodup :=
  nodup_dedupPolyList _

-- Raw polynomial degree bound across `treeRawExtPolys`.
private theorem treeRawExtPolys_deg_le {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} :
    ∀ (t : TreeResPCTree R n), t.isValid axioms d = true →
      ∀ p ∈ treeRawExtPolys t, polyDeg p ≤ d := by
  intro t ht p hp_raw
  induction t with
  | axiomLeaf _ | boolAxLeaf _ | zeroAxLeaf => cases hp_raw
  | weaken _ sub ih =>
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at ht
      exact ih ht.1 hp_raw
  | simplify _ sub ih | contractBool _ sub ih =>
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at ht
      exact ih ht.1.1 hp_raw
  | lincomb a b f g l r ihL ihR =>
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨⟨hlv, hrv⟩, hf⟩, hg⟩, hdeg⟩ := ht
      dsimp only [treeRawExtPolys] at hp_raw
      rw [List.mem_append, List.mem_append] at hp_raw
      rcases hp_raw with (hl_m | hr_m) | hloc
      · exact ihL hlv hl_m
      · exact ihR hrv hr_m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl | rfl
        · exact TreeResPCTree.rootClause_deg_le l hlv p hf
        · exact TreeResPCTree.rootClause_deg_le r hrv p hg
        · exact hdeg
  | mulVar v f sub ih =>
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨hsv, hf⟩, hdeg⟩ := ht
      dsimp only [treeRawExtPolys] at hp_raw
      rw [List.mem_append] at hp_raw
      rcases hp_raw with hs_m | hloc
      · exact ih hsv hs_m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl
        · exact TreeResPCTree.rootClause_deg_le sub hsv p hf
        · exact hdeg

/-- Every polynomial in `treeExtPolys t` has degree `≤ d` for a valid `TreeResPCTree`. -/
theorem treeExtPolys_deg_le {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} (t : TreeResPCTree R n)
    (ht : t.isValid axioms d = true) :
    ∀ p ∈ treeExtPolys t, polyDeg p ≤ d := fun _ hp =>
  treeRawExtPolys_deg_le t ht _ (mem_filterNonBool.mp (mem_dedupPolyList.mp hp)).1

/-- Total number of variables `n + 1 + extPolys.length` in `Ex(π) ∪ F` (`[KHANIKI22-E5]`). -/
def extVarCount {R : Type} [CommRing R] (n : Nat)
    (extPolys : List (MvPolynomial (Fin n) R)) : Nat :=
  n + 1 + extPolys.length

/-- Embed original Boolean variable `i : Fin n` into `Fin (extVarCount n extPolys)`. -/
def origVar {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (i : Fin n) :
    Fin (extVarCount n extPolys) :=
  ⟨i.val, by dsimp only [extVarCount]; omega⟩

/-- Auxiliary truth variable `t` (`idx = n`) inside `Fin (extVarCount n extPolys)`. -/
def tVar {R : Type} [CommRing R] (n : Nat)
    (extPolys : List (MvPolynomial (Fin n) R)) : Fin (extVarCount n extPolys) :=
  ⟨n, by dsimp only [extVarCount]; omega⟩

/-- Extension variable `q_j` (`idx = n + 1 + j`) inside `Fin (extVarCount n extPolys)`. -/
def extVar {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (j : Fin extPolys.length) :
    Fin (extVarCount n extPolys) :=
  ⟨n + 1 + j.val, by dsimp only [extVarCount]; omega⟩

/-- Embed original Boolean literal `l : Lit n` into `Lit (extVarCount n extPolys)`. -/
def origLit {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (l : Lit n) :
    Lit (extVarCount n extPolys) :=
  ⟨origVar extPolys l.var, l.sign⟩

/-- Negate a propositional literal (`Lit.sign ↦ !Lit.sign`). -/
def flipLit {N : Nat} (l : Lit N) : Lit N :=
  ⟨l.var, !l.sign⟩

/-- Double negation of a literal is the identity. -/
@[simp] theorem flipLit_flipLit {N : Nat} (l : Lit N) : flipLit (flipLit l) = l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

/-- `flipLit l ≠ l` unconditionally. -/
theorem flipLit_ne {N : Nat} (l : Lit N) : flipLit l ≠ l := by
  rcases l with ⟨v, (_ | _)⟩ <;> intro h <;> cases h

/-- If two literals share the same variable (`l₁.var = l₂.var`), either `l₁ = l₂` or
`l₁ = flipLit l₂`. -/
theorem lit_eq_or_eq_flip_of_var_eq {N : Nat} {l₁ l₂ : Lit N} (hv : l₁.var = l₂.var) :
    l₁ = l₂ ∨ l₁ = flipLit l₂ := by
  rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
  dsimp only at hv; subst hv
  cases s₁ <;> cases s₂ <;> simp [flipLit]

/-- `origLit` is injective. -/
theorem origLit_inj {R : Type} [CommRing R] {n : Nat}
    {extPolys : List (MvPolynomial (Fin n) R)} {l₁ l₂ : Lit n} :
    origLit extPolys l₁ = origLit extPolys l₂ ↔ l₁ = l₂ := by
  constructor
  · intro h
    rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
    injection h with hv hs; injection hv with hv'
    have hve : v₁ = v₂ := Fin.ext hv'
    subst hve; subst hs; rfl
  · intro h; subst h; rfl

/-- Find the index of `p` in `extPolys` (`some j` when `p ∈ extPolys`). -/
noncomputable def extPolyIdx? {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (p : MvPolynomial (Fin n) R) :
    Option (Fin extPolys.length) :=
  let k := extPolys.findIdx (· == p)
  if hk : k < extPolys.length then some ⟨k, hk⟩ else none

-- Helper extracting element found by `findIdx (· == p)`.
private theorem findIdx_beq_getElem {α : Type} [DecidableEq α] (p : α) :
    ∀ (xs : List α) (h : xs.findIdx (· == p) < xs.length),
      xs[xs.findIdx (· == p)]'h = p
  | [], h => absurd h (by simp)
  | x :: xs, h => by
      by_cases hxp : x = p
      · subst hxp; simp [List.findIdx_cons]
      · have hb : (x == p) = false := beq_false_of_ne hxp
        have hlt : xs.findIdx (· == p) < xs.length := by
          rw [List.findIdx_cons] at h
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
          omega
        simp only [List.findIdx_cons, hb, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
        exact findIdx_beq_getElem p xs hlt

/-- When `p ∈ extPolys`, `extPolyIdx? extPolys p = some j` with `extPolys[j.val] = p`. -/
theorem extPolyIdx?_of_mem {R : Type} [CommRing R] {n : Nat}
    {extPolys : List (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n) R}
    (hp : p ∈ extPolys) :
    ∃ j : Fin extPolys.length, extPolyIdx? extPolys p = some j ∧ extPolys[j.val] = p := by
  have hk : extPolys.findIdx (· == p) < extPolys.length :=
    List.findIdx_lt_length_of_exists ⟨p, hp, beq_self_eq_true p⟩
  refine ⟨⟨extPolys.findIdx (· == p), hk⟩, ?_, findIdx_beq_getElem p extPolys hk⟩
  dsimp only [extPolyIdx?]; simp [hk]

/-- When `extPolyIdx? extPolys p = some j`, `extPolys[j.val] = p`. -/
theorem extPolyIdx?_getElem {R : Type} [CommRing R] {n : Nat}
    {extPolys : List (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n) R}
    {j : Fin extPolys.length} (hj : extPolyIdx? extPolys p = some j) :
    extPolys[j.val] = p := by
  dsimp only [extPolyIdx?] at hj
  split_ifs at hj with hk
  · cases hj
    exact findIdx_beq_getElem p extPolys hk

/-- Khaniki's literal encoding `Q` sending polynomial `p` to a single literal over
`Fin (extVarCount n extPolys)`: `0 ↦ +t`, nonzero constants `↦ ¬t`, `X i - 1 ↦ +x_i`,
`X i ↦ ¬x_i`, and extension polynomials `p ∈ extPolys` to `+q_p`. -/
noncomputable def qLit (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (p : MvPolynomial (Fin n) R) :
    Lit (extVarCount n extPolys) :=
  if p = 0 then ⟨tVar n extPolys, true⟩
  else if ∃ c : R, p = MvPolynomial.C c then ⟨tVar n extPolys, false⟩
  else if h1 : ∃ i : Fin n, p = MvPolynomial.X i - 1 then
    ⟨origVar extPolys h1.choose, true⟩
  else if h0 : ∃ i : Fin n, p = MvPolynomial.X i then
    ⟨origVar extPolys h0.choose, false⟩
  else
    match extPolyIdx? extPolys p with
    | some j => ⟨extVar extPolys j, true⟩
    | none => ⟨tVar n extPolys, false⟩

/-- Reduction rule `qLit` on `0`. -/
@[simp] theorem qLit_zero (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) :
    qLit R extPolys (0 : MvPolynomial (Fin n) R) = ⟨tVar n extPolys, true⟩ := by
  simp [qLit]

/-- Reduction rule `qLit` on nonzero constant `C c`. -/
theorem qLit_C_ne (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) {c : R} (hc : c ≠ 0) :
    qLit R extPolys (MvPolynomial.C c) = ⟨tVar n extPolys, false⟩ := by
  have hcz : (MvPolynomial.C c : MvPolynomial (Fin n) R) ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) h
    simp only [MvPolynomial.eval_C, map_zero] at he
    exact hc he
  simp [qLit, hcz]

/-- Reduction rule `qLit` on `X i - 1` under `[Nontrivial R]`. -/
@[simp] theorem qLit_X_sub_one (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (i : Fin n) :
    qLit R extPolys (MvPolynomial.X i - 1) = ⟨origVar extPolys i, true⟩ := by
  have h0 := X_sub_one_ne_zero (R := R) i
  have hC : ¬ ∃ c : R, (MvPolynomial.X i - 1 : MvPolynomial (Fin n) R) = MvPolynomial.C c := by
    rintro ⟨c, hc⟩; exact X_sub_one_ne_C i c hc
  have h1 : ∃ j : Fin n, (MvPolynomial.X i - 1 : MvPolynomial (Fin n) R) = MvPolynomial.X j - 1 :=
    ⟨i, rfl⟩
  have hch : h1.choose = i := (X_sub_one_eq_iff.mp h1.choose_spec).symm
  dsimp only [qLit]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hC)]
  simp only [h1, ↓reduceDIte, hch]

/-- Reduction rule `qLit` on `X i` under `[Nontrivial R]`. -/
@[simp] theorem qLit_X (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (i : Fin n) :
    qLit R extPolys (MvPolynomial.X i) = ⟨origVar extPolys i, false⟩ := by
  have h0 := X_ne_zero (R := R) i
  have hC : ¬ ∃ c : R, (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.C c := by
    rintro ⟨c, hc⟩; exact X_ne_C i c hc
  have h1 : ¬ ∃ j : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.X j - 1 := by
    rintro ⟨j, hj⟩; exact X_sub_one_ne_X j i hj.symm
  have h2 : ∃ j : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.X j := ⟨i, rfl⟩
  have hch : h2.choose = i := (X_eq_X_iff.mp h2.choose_spec).symm
  dsimp only [qLit]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hC)]
  simp only [h1, h2, ↓reduceDIte, hch]

/-- `qLit` agrees identically with `origLit` on every `resPCLitPoly R l` (`[Nontrivial R]`). -/
@[simp] theorem qLit_resPCLitPoly (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (l : Lit n) :
    qLit R extPolys (resPCLitPoly R l) = origLit extPolys l := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [resPCLitPoly, origLit]

/-- On any non-Boolean, non-constant polynomial `p ∈ extPolys`, `qLit` returns `+extVar j`. -/
theorem qLit_ext (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) {p : MvPolynomial (Fin n) R}
    (hnb : ¬ isBoolOrConstLit R p) (hp : p ∈ extPolys) :
    ∃ j : Fin extPolys.length,
      extPolyIdx? extPolys p = some j ∧
      extPolys[j.val] = p ∧
      qLit R extPolys p = ⟨extVar extPolys j, true⟩ := by
  have h0 : p ≠ 0 := fun h => hnb (Or.inl h)
  have hC : ¬ ∃ c : R, p = MvPolynomial.C c := fun h => hnb (Or.inr (Or.inl h))
  have h1 : ¬ ∃ i : Fin n, p = MvPolynomial.X i - 1 := fun ⟨i, hi⟩ =>
    hnb (Or.inr (Or.inr ⟨i, Or.inr hi⟩))
  have h2 : ¬ ∃ i : Fin n, p = MvPolynomial.X i := fun ⟨i, hi⟩ =>
    hnb (Or.inr (Or.inr ⟨i, Or.inl hi⟩))
  obtain ⟨j, hj, hget⟩ := extPolyIdx?_of_mem hp
  refine ⟨j, hj, hget, ?_⟩
  dsimp only [qLit]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hC)]
  simp only [h1, h2, ↓reduceDIte, hj]

/-- Lift CNF `cnf : CNF n` into extension variable space `Fin (extVarCount n extPolys)`. -/
def liftOrigCNF {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (cnf : CNF n) :
    CNF (extVarCount n extPolys) :=
  cnf.map (List.map (origLit extPolys))

/-- Lifting `cnf` preserves `cnfWidth`. -/
theorem cnfWidth_liftOrigCNF_le {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (cnf : CNF n) :
    cnfWidth (liftOrigCNF extPolys cnf) ≤ cnfWidth cnf := by
  refine cnfWidth_le_of_all fun c' hc' => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  refine le_trans ?_ (clauseWidth_le_cnfWidth hc)
  have hnd : (dedupLits (c.map (origLit extPolys))).Nodup := nodup_dedupLits _
  have hsub : ∀ l' ∈ dedupLits (c.map (origLit extPolys)),
      l' ∈ (dedupLits c).map (origLit extPolys) := by
    intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hl')
    exact List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
  have hlen := nodup_length_le_of_subset _ _ hnd hsub
  simpa only [clauseWidth, List.length_map] using hlen

/-- Unconditional unit clause `[t]` in `Ex(π)` (`[KHANIKI22-E2]`). -/
def extUnitT (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) : Clause (extVarCount n extPolys) :=
  [⟨tVar n extPolys, true⟩]

/-- Stepwise extension clauses emitted for one `DAGResPCStep`. -/
noncomputable def stepExtClauses (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) :
    DAGResPCStep R n → List (Clause (extVarCount n extPolys))
  | .boolAx i => [[⟨origVar extPolys i, true⟩, ⟨origVar extPolys i, false⟩]]
  | .lincomb a b _ _ f g =>
      [[flipLit (qLit R extPolys f), flipLit (qLit R extPolys g),
        qLit R extPolys (a • f + b • g)]]
  | .mulVar v _ f =>
      [[flipLit (qLit R extPolys f), qLit R extPolys (MvPolynomial.X v * f)]]
  | _ => []

/-- Extension formula `Ex(π)` for a `DAGResPC` derivation, unconditionally containing `[t]`
(`[KHANIKI22-E2]`). -/
noncomputable def extCNF_dag (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (steps : List (DAGResPCStep R n)) :
    CNF (extVarCount n extPolys) :=
  extUnitT R extPolys :: steps.flatMap (stepExtClauses R extPolys)

/-- Extension formula `Ex(t)` for a `TreeResPCTree` derivation, unconditionally containing `[t]`
(`[KHANIKI22-E2]`). -/
noncomputable def extCNF_tree (R : Type) [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) :
    TreeResPCTree R n → CNF (extVarCount n extPolys)
  | .axiomLeaf _ => [extUnitT R extPolys]
  | .zeroAxLeaf => [extUnitT R extPolys]
  | .boolAxLeaf i =>
      [extUnitT R extPolys, [⟨origVar extPolys i, true⟩, ⟨origVar extPolys i, false⟩]]
  | .weaken _ sub => extCNF_tree R extPolys sub
  | .simplify _ sub => extCNF_tree R extPolys sub
  | .contractBool _ sub => extCNF_tree R extPolys sub
  | .mulVar v f sub =>
      [extUnitT R extPolys, [flipLit (qLit R extPolys f),
        qLit R extPolys (MvPolynomial.X v * f)]] ++ extCNF_tree R extPolys sub
  | .lincomb a b f g l r =>
      [extUnitT R extPolys, [flipLit (qLit R extPolys f), flipLit (qLit R extPolys g),
        qLit R extPolys (a • f + b • g)]] ++
        extCNF_tree R extPolys l ++ extCNF_tree R extPolys r

/-- `[t]` belongs to `extCNF_dag R extPolys steps`. -/
theorem extUnitT_mem_extCNF_dag {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (steps : List (DAGResPCStep R n)) :
    extUnitT R extPolys ∈ extCNF_dag R extPolys steps :=
  List.mem_cons_self

/-- `[t]` belongs to `extCNF_tree R extPolys t`. -/
theorem extUnitT_mem_extCNF_tree {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (t : TreeResPCTree R n) :
    extUnitT R extPolys ∈ extCNF_tree R extPolys t := by
  induction t <;> simp [extCNF_tree] <;> assumption

/-- Every clause in `extCNF_dag R extPolys steps` has length `≤ 3` and `clauseWidth ≤ 3`. -/
theorem extCNF_dag_width_le_3 {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (steps : List (DAGResPCStep R n)) :
    ∀ c ∈ extCNF_dag R extPolys steps, c.length ≤ 3 ∧ clauseWidth c ≤ 3 := by
  intro c hc
  have hcw : c.length ≤ 3 → c.length ≤ 3 ∧ clauseWidth c ≤ 3 := fun hl =>
    ⟨hl, le_trans (DAGResolutionWidthSize.length_dedupLits_le c) hl⟩
  rcases List.mem_cons.mp hc with rfl | hrest
  · exact hcw (by simp [extUnitT])
  · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hrest
    cases s <;> simp only [stepExtClauses, List.mem_singleton, List.not_mem_nil] at hs
    · subst hs; exact hcw (by simp)
    · subst hs; exact hcw (by simp)
    · subst hs; exact hcw (by simp)

/-- Every clause in `extCNF_tree R extPolys t` has length `≤ 3` and `clauseWidth ≤ 3`. -/
theorem extCNF_tree_width_le_3 {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (t : TreeResPCTree R n) :
    ∀ c ∈ extCNF_tree R extPolys t, c.length ≤ 3 ∧ clauseWidth c ≤ 3 := by
  intro c hc
  have hcw : c.length ≤ 3 → c.length ≤ 3 ∧ clauseWidth c ≤ 3 := fun hl =>
    ⟨hl, le_trans (DAGResolutionWidthSize.length_dedupLits_le c) hl⟩
  induction t with
  | axiomLeaf _ | zeroAxLeaf =>
      simp only [extCNF_tree, List.mem_singleton] at hc
      subst hc; exact hcw (by simp [extUnitT])
  | boolAxLeaf _ =>
      simp only [extCNF_tree, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hcw (by simp [extUnitT])
      · exact hcw (by simp)
  | weaken _ _ ih | simplify _ _ ih | contractBool _ _ ih =>
      exact ih hc
  | mulVar _ _ _ ih =>
      dsimp only [extCNF_tree] at hc
      rw [List.mem_append] at hc
      rcases hc with hloc | hsub
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl
        · exact hcw (by simp [extUnitT])
        · exact hcw (by simp)
      · exact ih hsub
  | lincomb _ _ _ _ _ _ ihL ihR =>
      dsimp only [extCNF_tree] at hc
      rw [List.mem_append, List.mem_append] at hc
      rcases hc with (hloc | hL) | hR
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl
        · exact hcw (by simp [extUnitT])
        · exact hcw (by simp)
      · exact ihL hL
      · exact ihR hR

/-- `cnfWidth` of `extCNF_dag ++ liftOrigCNF extPolys cnf` is at most `max (cnfWidth cnf) 3`. -/
theorem cnfWidth_extCNF_dag_union_le {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (steps : List (DAGResPCStep R n))
    (cnf : CNF n) :
    cnfWidth (extCNF_dag R extPolys steps ++ liftOrigCNF extPolys cnf) ≤
      max (cnfWidth cnf) 3 := by
  refine cnfWidth_le_of_all fun c hc => ?_
  rcases List.mem_append.mp hc with he | ho
  · exact le_trans (extCNF_dag_width_le_3 extPolys steps c he).2 (le_max_right _ _)
  · exact le_trans (clauseWidth_le_cnfWidth ho)
      (le_trans (cnfWidth_liftOrigCNF_le extPolys cnf) (le_max_left _ _))

/-- `cnfWidth` of `extCNF_tree ++ liftOrigCNF extPolys cnf` is at most `max (cnfWidth cnf) 3`. -/
theorem cnfWidth_extCNF_tree_union_le {R : Type} [CommRing R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (t : TreeResPCTree R n) (cnf : CNF n) :
    cnfWidth (extCNF_tree R extPolys t ++ liftOrigCNF extPolys cnf) ≤
      max (cnfWidth cnf) 3 := by
  refine cnfWidth_le_of_all fun c hc => ?_
  rcases List.mem_append.mp hc with he | ho
  · exact le_trans (extCNF_tree_width_le_3 extPolys t c he).2 (le_max_right _ _)
  · exact le_trans (clauseWidth_le_cnfWidth ho)
      (le_trans (cnfWidth_liftOrigCNF_le extPolys cnf) (le_max_left _ _))

end ExtPoolAndQLit

/-! ## Section 2: `Lemma 3.3(1)` Subclause Simulation in Both `TreeRes` and `DAGRes` -/

section ForwardSimulation

-- Resolution step helper ordering operands by literal polarity in `TreeResTree`.
private def resolveLitTree {N : Nat} (l : Lit N) (res : Clause N)
    (tHasL tHasFlip : TreeResTree N) : TreeResTree N :=
  if l.sign then TreeResTree.resolve l.var res tHasL tHasFlip
  else TreeResTree.resolve l.var res tHasFlip tHasL

private theorem resolveLitTree_size {N : Nat} (l : Lit N) (res : Clause N)
    (tHasL tHasFlip : TreeResTree N) :
    (resolveLitTree l res tHasL tHasFlip).size = 1 + tHasL.size + tHasFlip.size := by
  dsimp only [resolveLitTree]
  split_ifs
  · simp [TreeResTree.size]
  · simp [TreeResTree.size]; omega

private theorem resolveLitTree_rootClause {N : Nat} (l : Lit N) (res : Clause N)
    (tHasL tHasFlip : TreeResTree N) :
    (resolveLitTree l res tHasL tHasFlip).rootClause = res := by
  dsimp only [resolveLitTree]
  split_ifs <;> rfl

private theorem resolveLitTree_valid {N : Nat} {cnf : CNF N} (l : Lit N) (res : Clause N)
    (tHasL tHasFlip : TreeResTree N)
    (hLv : tHasL.isValid cnf = true) (hRv : tHasFlip.isValid cnf = true)
    (hLmem : l ∈ tHasL.rootClause) (hRmem : flipLit l ∈ tHasFlip.rootClause)
    (hLsub : ∀ u ∈ tHasL.rootClause, u = l ∨ u ∈ res)
    (hRsub : ∀ u ∈ tHasFlip.rootClause, u = flipLit l ∨ u ∈ res) :
    (resolveLitTree l res tHasL tHasFlip).isValid cnf = true := by
  rcases l with ⟨v, (_ | _)⟩
  · dsimp only [resolveLitTree, flipLit] at hRmem hRsub ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, TreeResTree.isValid, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨hRv, hLv⟩, hRmem⟩, hLmem⟩, hRsub⟩, hLsub⟩
  · dsimp only [resolveLitTree, flipLit] at hRmem hRsub ⊢
    simp only [↓reduceIte, TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨hLv, hRv⟩, hLmem⟩, hRmem⟩, hLsub⟩, hRsub⟩

-- Resolution step helper ordering operands by literal polarity in `DAGResStep`.
private def resolveLitDAG {N : Nat} (l : Lit N) (iHasL iHasFlip : Nat) (res : Clause N) :
    DAGResStep N :=
  if l.sign then .resolve l.var iHasL iHasFlip res else .resolve l.var iHasFlip iHasL res

private theorem resolveLitDAG_clause {N : Nat} (l : Lit N) (iHasL iHasFlip : Nat)
    (res : Clause N) : (resolveLitDAG l iHasL iHasFlip res).clause = res := by
  dsimp only [resolveLitDAG]; split_ifs <;> rfl

private theorem resolveLitDAG_valid {N : Nat} {cnf : CNF N} {prev : List (Clause N)}
    (l : Lit N) {iHasL iHasFlip : Nat} (hLi : iHasL < prev.length)
    (hRi : iHasFlip < prev.length) (res : Clause N)
    (hLmem : l ∈ prev[iHasL]) (hRmem : flipLit l ∈ prev[iHasFlip])
    (hLsub : ∀ u ∈ prev[iHasL], u = l ∨ u ∈ res)
    (hRsub : ∀ u ∈ prev[iHasFlip], u = flipLit l ∨ u ∈ res) :
    (resolveLitDAG l iHasL iHasFlip res).isValid cnf prev = true := by
  rcases l with ⟨v, (_ | _)⟩
  · dsimp only [resolveLitDAG, flipLit] at hRmem hRsub ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid,
      List.getElem?_eq_getElem hRi, List.getElem?_eq_getElem hLi, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hRmem, hLmem⟩, hRsub⟩, hLsub⟩
  · dsimp only [resolveLitDAG, flipLit] at hRmem hRsub ⊢
    simp only [↓reduceIte, DAGResStep.isValid,
      List.getElem?_eq_getElem hLi, List.getElem?_eq_getElem hRi, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hLmem, hRmem⟩, hLsub⟩, hRsub⟩

-- Resolve `tHasL` against a unit/extension axiom `E ∈ extCNF` containing `flipLit l1`.
private theorem treeEmitResolveWithAxiom {N : Nat} {extCNF : CNF N}
    (tHasL : TreeResTree N) (htv : tHasL.isValid extCNF = true)
    (E : Clause N) (hEmem : E ∈ extCNF) (l1 : Lit N) (hl1 : l1 ∈ tHasL.rootClause)
    (hf1 : flipLit l1 ∈ E) (resC : Clause N)
    (hsubL : ∀ u ∈ tHasL.rootClause, u = l1 ∨ u ∈ resC)
    (hsubE : ∀ u ∈ E, u = flipLit l1 ∨ u ∈ resC) :
    ∃ res : TreeResTree N,
      res.isValid extCNF = true ∧ res.size = 2 + tHasL.size ∧ res.rootClause = resC :=
  ⟨resolveLitTree l1 resC tHasL (.leaf E),
    resolveLitTree_valid l1 resC tHasL (.leaf E) htv (decide_eq_true hEmem) hl1 hf1 hsubL hsubE,
    by rw [resolveLitTree_size]; dsimp only [TreeResTree.size]; omega,
    resolveLitTree_rootClause l1 resC tHasL (.leaf E)⟩

/-- **Khaniki `Lemma 3.3(1)` (Tree-Like Subclause Simulation, `[KHANIKI22-E1,E2]` +
`[P2-KHANIKI22-CATCH-2]`):**
for every `1 ≤ d`, finite ring `R`, CNF `F`, and valid `Res*_R(PC_d)` derivation `t` deriving
clause `C`, there is a `TreeResTree` over `Ex(t) ∪ F` deriving a subclause `D ⊆ C.map qLit` of
tree size `≤ 3 * t.size` (with Case C `Q(f) = Q(g)` cleanly dropping `D_2`). -/
theorem simResPC_tree_aux {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    {cnf : CNF n} (extPolys : List (MvPolynomial (Fin n) R)) (extCNF : CNF (extVarCount n extPolys))
    (hU : extUnitT R extPolys ∈ extCNF)
    (hF : ∀ c ∈ cnf, (c.map (origLit extPolys)) ∈ extCNF) :
    ∀ (t : TreeResPCTree R n), t.isValid (cnfToResPC R cnf) d = true →
      (∀ c ∈ extCNF_tree R extPolys t, c ∈ extCNF) →
      ∃ res : TreeResTree (extVarCount n extPolys),
        res.isValid extCNF = true ∧
        res.size ≤ 3 * t.size ∧
        ∀ u ∈ res.rootClause, u ∈ t.rootClause.map (qLit R extPolys)
  | .axiomLeaf c_pc, hv, _ => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv.1
      refine ⟨.leaf (c.map (origLit extPolys)), decide_eq_true (hF c hc),
        by simp [TreeResTree.size, TreeResPCTree.size], fun u hu => ?_⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
      exact List.mem_map.mpr ⟨resPCLitPoly R l, List.mem_map.mpr ⟨l, hl, rfl⟩,
        qLit_resPCLitPoly R extPolys l⟩
  | .boolAxLeaf i, _, hext => by
      let cl : Clause (extVarCount n extPolys) :=
        [⟨origVar extPolys i, true⟩, ⟨origVar extPolys i, false⟩]
      have hmem : cl ∈ extCNF :=
        hext cl (by simp [extCNF_tree, cl])
      refine ⟨.leaf cl, decide_eq_true hmem, by simp [TreeResTree.size, TreeResPCTree.size],
        fun u hu => ?_⟩
      simp only [TreeResPCTree.rootClause, List.map_cons, List.map_nil, qLit_X, qLit_X_sub_one,
        List.mem_cons, List.not_mem_nil, or_false]
      rcases List.mem_cons.mp hu with rfl | h2
      · simp
      · rw [List.mem_singleton.mp h2]; simp
  | .zeroAxLeaf, _, _ => by
      refine ⟨.leaf (extUnitT R extPolys), decide_eq_true hU,
        by simp [TreeResTree.size, TreeResPCTree.size], fun u hu => ?_⟩
      rw [TreeResPCTree.rootClause, List.map_singleton, qLit_zero]
      simpa [extUnitT, TreeResTree.rootClause] using hu
  | .weaken extra sub, hv, hext => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨res, hrv, hrs, hrsub⟩ := simResPC_tree_aux extPolys extCNF hU hF sub hv.1 hext
      refine ⟨res, hrv, le_trans hrs (by simp [TreeResPCTree.size]), fun u hu => ?_⟩
      dsimp only [TreeResPCTree.rootClause]
      rw [List.map_append]
      exact List.mem_append_left _ (hrsub u hu)
  | .simplify k sub, hv, hext => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hsv, hk0⟩, hkmem⟩ := hv
      obtain ⟨res, hrv, hrs, hrsub⟩ := simResPC_tree_aux extPolys extCNF hU hF sub hsv hext
      let lt : Lit (extVarCount n extPolys) := ⟨tVar n extPolys, false⟩
      by_cases hlt : lt ∈ res.rootClause
      · let resC := res.rootClause.filter (fun u => decide (u ≠ lt))
        obtain ⟨resT, hrv', hrs', hroot'⟩ := treeEmitResolveWithAxiom res hrv
          (extUnitT R extPolys) hU lt hlt List.mem_cons_self resC
          (fun u hu => if hue : u = lt then Or.inl hue else Or.inr (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩))
          (fun u hu => Or.inl (by rw [List.mem_singleton.mp hu]; rfl))
        refine ⟨resT, hrv', by dsimp only [TreeResPCTree.size]; omega, fun u hu => ?_⟩
        rw [hroot'] at hu
        obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
        obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hrsub u hu1)
        by_cases hpk : p = MvPolynomial.C k
        · subst hpk; exfalso; exact (of_decide_eq_true hu2) (qLit_C_ne R extPolys hk0)
        · exact List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpk).mpr hp_sub, rfl⟩
      · refine ⟨res, hrv, le_trans hrs (by simp [TreeResPCTree.size]), fun u hu => ?_⟩
        obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hrsub u hu)
        by_cases hpk : p = MvPolynomial.C k
        · subst hpk; exfalso; rw [qLit_C_ne R extPolys hk0] at hu; exact hlt hu
        · exact List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpk).mpr hp_sub, rfl⟩
  | .contractBool l sub, hv, hext => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hsv, _⟩, hcnt⟩ := hv
      obtain ⟨res, hrv, hrs, hrsub⟩ := simResPC_tree_aux extPolys extCNF hU hF sub hsv hext
      refine ⟨res, hrv, le_trans hrs (by simp [TreeResPCTree.size]), fun u hu => ?_⟩
      obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hrsub u hu)
      by_cases hpl : p = l
      · subst hpl
        have hmem_e : p ∈ sub.rootClause.erase p := by
          rw [← List.count_pos_iff, List.count_erase, beq_self_eq_true]
          simp only [↓reduceIte]; omega
        exact List.mem_map.mpr ⟨p, hmem_e, rfl⟩
      · exact List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpl).mpr hp_sub, rfl⟩
  | .mulVar v f sub, hv, hext => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hsv, hf⟩, _⟩ := hv
      have hsext : ∀ c ∈ extCNF_tree R extPolys sub, c ∈ extCNF := fun c hc =>
        hext c (by dsimp only [extCNF_tree]; exact List.mem_append_right _ hc)
      obtain ⟨res, hrv, hrs, hrsub⟩ := simResPC_tree_aux extPolys extCNF hU hF sub hsv hsext
      let l1 := qLit R extPolys f
      let l2 := qLit R extPolys (MvPolynomial.X v * f)
      let E : Clause (extVarCount n extPolys) := [flipLit l1, l2]
      have hEmem : E ∈ extCNF := hext E (by simp [extCNF_tree, E, l1, l2])
      by_cases hl1 : l1 ∈ res.rootClause
      · let resC := res.rootClause.filter (fun u => decide (u ≠ l1)) ++
          (if l2 = flipLit l1 then [] else [l2])
        obtain ⟨resT, hrv', hrs', hroot'⟩ := treeEmitResolveWithAxiom res hrv
          E hEmem l1 hl1 List.mem_cons_self resC
          (fun u hu => if hue : u = l1 then Or.inl hue else
            Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
          (fun u hu => by
            simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact Or.inl rfl
            · exact if hl2 : l2 = flipLit l1 then Or.inl hl2 else
                Or.inr (List.mem_append_right _ (by simp [hl2])))
        refine ⟨resT, hrv', by dsimp only [TreeResPCTree.size]; omega, fun u hu => ?_⟩
        rw [hroot'] at hu
        rcases List.mem_append.mp hu with hleft | hright
        · obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hleft
          obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hrsub u hu1)
          by_cases hpf : p = f
          · subst hpf; exact absurd rfl (of_decide_eq_true hu2)
          · exact List.mem_map.mpr ⟨p, List.mem_append_left _ ((List.mem_erase_of_ne hpf).mpr hp_sub),
              rfl⟩
        · split_ifs at hright with hl2
          · cases hright
          · rw [List.mem_singleton.mp hright]
            exact List.mem_map.mpr ⟨MvPolynomial.X v * f,
              List.mem_append_right _ List.mem_cons_self, rfl⟩
      · refine ⟨res, hrv, le_trans hrs (by simp [TreeResPCTree.size]), fun u hu => ?_⟩
        obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hrsub u hu)
        by_cases hpf : p = f
        · subst hpf; exact absurd hu hl1
        · exact List.mem_map.mpr ⟨p, List.mem_append_left _ ((List.mem_erase_of_ne hpf).mpr hp_sub),
            rfl⟩
  | .lincomb a b f g l r, hv, hext => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hlv, hrv⟩, hf⟩, hg⟩, _⟩ := hv
      have hLext : ∀ c ∈ extCNF_tree R extPolys l, c ∈ extCNF := fun c hc =>
        hext c (by dsimp only [extCNF_tree]; exact List.mem_append_left _ (List.mem_append_right _ hc))
      have hRext : ∀ c ∈ extCNF_tree R extPolys r, c ∈ extCNF := fun c hc =>
        hext c (by dsimp only [extCNF_tree]; exact List.mem_append_right _ hc)
      obtain ⟨resL, hLv, hLs, hLsub⟩ := simResPC_tree_aux extPolys extCNF hU hF l hlv hLext
      obtain ⟨resR, hRv, hRs, hRsub⟩ := simResPC_tree_aux extPolys extCNF hU hF r hrv hRext
      let l1 := qLit R extPolys f
      let l2 := qLit R extPolys g
      let l3 := qLit R extPolys (a • f + b • g)
      have hL_side : ∀ u ∈ resL.rootClause, u ≠ l1 →
          u ∈ (TreeResPCTree.lincomb a b f g l r).rootClause.map (qLit R extPolys) := by
        intro u hu hune
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hLsub u hu)
        have hpf : p ≠ f := fun h => hune (h ▸ rfl)
        exact List.mem_map.mpr ⟨p, List.mem_append_left _ (mem_dedupMerge_iff.mpr
          (Or.inl ((List.mem_erase_of_ne hpf).mpr hp))), rfl⟩
      have hR_side : ∀ u ∈ resR.rootClause, u ≠ l2 →
          u ∈ (TreeResPCTree.lincomb a b f g l r).rootClause.map (qLit R extPolys) := by
        intro u hu hune
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hRsub u hu)
        have hpg : p ≠ g := fun h => hune (h ▸ rfl)
        exact List.mem_map.mpr ⟨p, List.mem_append_left _ (mem_dedupMerge_iff.mpr
          (Or.inr ((List.mem_erase_of_ne hpg).mpr hp))), rfl⟩
      have hl3_mem : l3 ∈ (TreeResPCTree.lincomb a b f g l r).rootClause.map (qLit R extPolys) :=
        List.mem_map.mpr ⟨a • f + b • g, List.mem_append_right _ List.mem_cons_self, rfl⟩
      by_cases hl1 : l1 ∈ resL.rootClause
      · by_cases hl2 : l2 ∈ resR.rootClause
        · let E : Clause (extVarCount n extPolys) := [flipLit l1, flipLit l2, l3]
          have hEmem : E ∈ extCNF := hext E (by simp [extCNF_tree, E, l1, l2, l3])
          by_cases hcomp : l1 = flipLit l2
          · -- Complementary case (`Q(f) = ¬Q(g)`): direct resolve on `l1` without `E`
            let resC := resL.rootClause.filter (fun u => decide (u ≠ l1)) ++
              resR.rootClause.filter (fun u => decide (u ≠ l2))
            let resT := resolveLitTree l1 resC resL resR
            refine ⟨resT, ?_, ?_, ?_⟩
            · have hfl1 : flipLit l1 = l2 := by rw [hcomp, flipLit_flipLit]
              refine resolveLitTree_valid l1 resC resL resR hLv hRv hl1 (hfl1 ▸ hl2)
                (fun u hu => by
                  by_cases hue : u = l1
                  · exact Or.inl hue
                  · exact Or.inr (List.mem_append_left _
                      (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                (fun u hu => by
                  rw [hfl1]
                  by_cases hue : u = l2
                  · exact Or.inl hue
                  · exact Or.inr (List.mem_append_right _
                      (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
            · rw [resolveLitTree_size]; dsimp only [TreeResPCTree.size]; omega
            · intro u hu
              rw [resolveLitTree_rootClause] at hu
              rcases List.mem_append.mp hu with h1 | h2
              · obtain ⟨hm, hf1⟩ := List.mem_filter.mp h1
                exact hL_side u hm (of_decide_eq_true hf1)
              · obtain ⟨hm, hf2⟩ := List.mem_filter.mp h2
                exact hR_side u hm (of_decide_eq_true hf2)
          · by_cases heql : l1 = l2
            · -- Case C (`Q(f) = Q(g)`): drop `resR` cleanly (`[P2-KHANIKI22-CATCH-2]`)!
              let resC := resL.rootClause.filter (fun u => decide (u ≠ l1)) ++
                (if l3 = flipLit l1 then [] else [l3])
              obtain ⟨resT, hLv', hLs', hroot'⟩ := treeEmitResolveWithAxiom resL hLv
                E hEmem l1 hl1 List.mem_cons_self resC
                (fun u hu => if hue : u = l1 then Or.inl hue else
                  Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                (fun u hu => by
                  simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inl (by rw [← heql])
                  · exact if hl3f : l3 = flipLit l1 then Or.inl hl3f else
                      Or.inr (List.mem_append_right _ (by simp [hl3f])))
              refine ⟨resT, hLv', by dsimp only [TreeResPCTree.size]; omega, fun u hu => ?_⟩
              rw [hroot'] at hu
              rcases List.mem_append.mp hu with h1 | h2
              · obtain ⟨hm, hf1⟩ := List.mem_filter.mp h1
                exact hL_side u hm (of_decide_eq_true hf1)
              · split_ifs at h2 with hl3f
                · cases h2
                · exact (List.mem_singleton.mp h2) ▸ hl3_mem
            · -- General case: resolve `(resL, E)` on `l1`, then with `resR` on `l2`
              let midC := resL.rootClause.filter (fun u => decide (u ≠ l1)) ++
                [flipLit l2] ++ (if l3 = flipLit l1 then [] else [l3])
              let finC := resL.rootClause.filter (fun u => decide (u ≠ l1)) ++
                (if l3 = flipLit l1 ∨ l3 = flipLit l2 then [] else [l3]) ++
                resR.rootClause.filter (fun u => decide (u ≠ l2))
              obtain ⟨midT, hmid_v, hmid_s, hmid_root⟩ := treeEmitResolveWithAxiom resL hLv
                E hEmem l1 hl1 List.mem_cons_self midC
                (fun u hu => if hue : u = l1 then Or.inl hue else
                  Or.inr (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩))))
                (fun u hu => by
                  simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                  · exact if hl3f : l3 = flipLit l1 then Or.inl hl3f else
                      Or.inr (List.mem_append_right _ (by simp [hl3f])))
              have hmid_mem : flipLit l2 ∈ midT.rootClause := by
                rw [hmid_root]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
              let finT := resolveLitTree (flipLit l2) finC midT resR
              refine ⟨finT, ?_, ?_, fun u hu => ?_⟩
              · refine resolveLitTree_valid (flipLit l2) finC midT resR hmid_v hRv hmid_mem
                  (by rw [flipLit_flipLit]; exact hl2)
                  (fun u hu => by
                    rw [hmid_root] at hu
                    rcases List.mem_append.mp hu with h12 | h3
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
                      · rw [List.mem_singleton.mp h2]; exact Or.inl rfl
                    · split_ifs at h3 with hl3f1
                      · cases h3
                      · rw [List.mem_singleton.mp h3]
                        by_cases hl3f2 : l3 = flipLit l2
                        · exact Or.inl hl3f2
                        · refine Or.inr (List.mem_append_left _ (List.mem_append_right _ ?_))
                          have hno : ¬ (l3 = flipLit l1 ∨ l3 = flipLit l2) := by tauto
                          simp [hno])
                  (fun u hu => by
                    rw [flipLit_flipLit]
                    exact if hue : u = l2 then Or.inl hue else
                      Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
              · dsimp only [finT]; rw [resolveLitTree_size]; dsimp only [TreeResPCTree.size]; omega
              · rw [resolveLitTree_rootClause] at hu
                rcases List.mem_append.mp hu with h13 | hR
                · rcases List.mem_append.mp h13 with h1 | h3
                  · obtain ⟨hm, hf1⟩ := List.mem_filter.mp h1
                    exact hL_side u hm (of_decide_eq_true hf1)
                  · split_ifs at h3
                    · cases h3
                    · rw [List.mem_singleton.mp h3]; exact hl3_mem
                · obtain ⟨hm, hf2⟩ := List.mem_filter.mp hR
                  exact hR_side u hm (of_decide_eq_true hf2)
        · refine ⟨resR, hRv, le_trans hRs (by simp [TreeResPCTree.size]), fun u hu => ?_⟩
          exact hR_side u hu (fun he => hl2 (he ▸ hu))
      · refine ⟨resL, hLv, le_trans hLs (by simp [TreeResPCTree.size]; omega), fun u hu => ?_⟩
        exact hL_side u hu (fun he => hl1 (he ▸ hu))

/-- Bundled `TreeResPCProof → TreeResProof` simulation (`[KHANIKI22-E1,E2,E5]` +
`[P2-KHANIKI22-CATCH-2]`): preserves size `≤ 3 * t.size` with variable count
`≤ n + 3 * t.size + 1` and extension width `≤ max (cnfWidth cnf) 3`. -/
theorem simResPC_tree_to_treeRes {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    {cnf : CNF n} (t : TreeResPCProof R d (cnfToResPC R cnf)) :
    let extPolys := treeExtPolys t.tree
    let extCNF := extCNF_tree R extPolys t.tree ++ liftOrigCNF extPolys cnf
    extVarCount n extPolys ≤ n + 3 * t.size + 1 ∧
    cnfWidth extCNF ≤ max (cnfWidth cnf) 3 ∧
    ∃ t' : TreeResProof extCNF, t'.tree.size ≤ 3 * t.size := by
  intro extPolys extCNF
  have hU : extUnitT R extPolys ∈ extCNF :=
    List.mem_append_left _ (extUnitT_mem_extCNF_tree extPolys t.tree)
  have hF : ∀ c ∈ cnf, (c.map (origLit extPolys)) ∈ extCNF := fun c hc =>
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hext : ∀ c ∈ extCNF_tree R extPolys t.tree, c ∈ extCNF := fun c hc =>
    List.mem_append_left _ hc
  obtain ⟨res, hrv, hrs, hrsub⟩ := simResPC_tree_aux extPolys extCNF hU hF t.tree t.valid hext
  have hnil : res.rootClause = [] := by
    cases hrt : res.rootClause with
    | nil => rfl
    | cons u us =>
        have hm := hrsub u (hrt ▸ List.mem_cons_self)
        rw [t.root_nil, List.map_nil] at hm
        cases hm
  refine ⟨?_, cnfWidth_extCNF_tree_union_le extPolys t.tree cnf, ⟨⟨res, hrv, hnil⟩, hrs⟩⟩
  dsimp only [extPolys, extVarCount, TreeResPCProof.size]
  have hl := length_treeExtPolys_le t.tree
  omega

/-- Derived Resolution clauses accumulated across a `DAGResStep` sequence starting from `acc`. -/
def resDagLinesAux {N : Nat} (acc : List (Clause N)) : List (DAGResStep N) → List (Clause N)
  | [] => acc
  | s :: ss => resDagLinesAux (acc ++ [s.clause]) ss

/-- Length of `resDagLinesAux acc ss` equals `acc.length + ss.length`. -/
theorem resDagLinesAux_length {N : Nat} (acc : List (Clause N)) (ss : List (DAGResStep N)) :
    (resDagLinesAux acc ss).length = acc.length + ss.length := by
  induction ss generalizing acc with
  | nil => simp [resDagLinesAux]
  | cons s ss ih =>
      dsimp only [resDagLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Appending two `DAGResStep` sequences executes `resDagLinesAux` sequentially. -/
theorem resDagLinesAux_append {N : Nat} (acc : List (Clause N)) (s₁ s₂ : List (DAGResStep N)) :
    resDagLinesAux acc (s₁ ++ s₂) = resDagLinesAux (resDagLinesAux acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Appending two `DAGResStep` sequences checks `dagStepsValid` sequentially. -/
theorem resDagStepsValid_append {N : Nat} (cnf : CNF N) (acc : List (Clause N))
    (s₁ s₂ : List (DAGResStep N)) :
    dagStepsValid cnf acc (s₁ ++ s₂) =
      (dagStepsValid cnf acc s₁ && dagStepsValid cnf (resDagLinesAux acc s₁) s₂) := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [List.cons_append, dagStepsValid, resDagLinesAux]
      rw [ih, Bool.and_assoc]

-- Prefix element of `resDagLinesAux acc ss` stays invariant under extensions (`getD` form).
private theorem resDagLinesAux_getD_lt {N : Nat} (acc : List (Clause N))
    (ss : List (DAGResStep N)) {k : Nat} (hk : k < acc.length) :
    (resDagLinesAux acc ss).getD k [] = acc[k]'hk := by
  induction ss generalizing acc with
  | nil => simp [resDagLinesAux, List.getD_eq_getElem?_getD, hk]
  | cons s ss ih =>
      dsimp only [resDagLinesAux]
      rw [ih (acc ++ [s.clause]) (by rw [List.length_append]; omega), List.getElem_append_left hk]

-- Right-append single element indexing via `getD`.
private theorem getD_append_singleton {α : Type} (xs : List α) (x dflt : α) :
    (xs ++ [x]).getD xs.length dflt = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

-- Right-append 2-element indexing helper.
private theorem getD_append_pair_second {α : Type} (xs : List α) (a b dflt : α) :
    ((xs ++ [a]) ++ [b]).getD (xs.length + 1) dflt = b := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  have hz : xs.length + 1 - xs.length = 1 := by omega
  rw [hz]; rfl

-- Right-append 3-element indexing helper.
private theorem getD_append_triple_third {α : Type} (xs : List α) (a b c dflt : α) :
    (((xs ++ [a]) ++ [b]) ++ [c]).getD (xs.length + 2) dflt = c := by
  rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  have htwo : xs.length + 2 - xs.length = 2 := by omega
  rw [htwo]; rfl

-- Last clause of nonempty `resDagLinesAux acc ss` equals `(ss.getLast hne).clause`.
private theorem resDagLinesAux_last_eq_getLast {N : Nat} :
    ∀ (ss : List (DAGResStep N)) (acc : List (Clause N)) (hne : ss ≠ []),
      (resDagLinesAux acc ss).getD (acc.length + ss.length - 1) [] = (ss.getLast hne).clause
  | [a], acc, _ => by
      simp only [resDagLinesAux, List.length_singleton, Nat.add_sub_cancel,
        List.getLast_singleton, getD_append_singleton]
  | a :: b :: tl', acc, hne => by
      have hne' : b :: tl' ≠ [] := List.cons_ne_nil _ _
      have hrec := resDagLinesAux_last_eq_getLast (b :: tl') (acc ++ [a.clause]) hne'
      have hidx : (acc ++ [a.clause]).length + (b :: tl').length - 1 =
          acc.length + (a :: b :: tl').length - 1 := by
        simp; omega
      dsimp only [resDagLinesAux] at hrec ⊢
      rw [← hidx, hrec, List.getLast_cons hne']

-- Resolve `accRes[j0]` against a unit/extension axiom `E ∈ extCNF` containing `flipLit l1`.
private theorem dagEmitResolveWithAxiom {N : Nat} {extCNF : CNF N} {accRes : List (Clause N)}
    {j0 : Nat} (hj0 : j0 < accRes.length) (E : Clause N) (hEmem : E ∈ extCNF)
    (l1 : Lit N) (hl1 : l1 ∈ accRes[j0]'hj0) (hf1 : flipLit l1 ∈ E) (resC : Clause N)
    (hsub1 : ∀ u ∈ accRes[j0]'hj0, u = l1 ∨ u ∈ resC) (hsubE : ∀ u ∈ E, u = flipLit l1 ∨ u ∈ resC) :
    ∃ (emit : List (DAGResStep N)) (newIdx : Nat),
      dagStepsValid extCNF accRes emit = true ∧ emit.length ≤ 3 ∧
      newIdx < accRes.length + emit.length ∧
      (resDagLinesAux accRes emit).getD newIdx [] = resC := by
  let stE := DAGResStep.axiomClause E
  let stR := resolveLitDAG l1 j0 accRes.length resC
  let acc1 := accRes ++ [E]
  have hj0_1 : j0 < acc1.length := by dsimp only [acc1]; rw [List.length_append]; omega
  have hlast_1 : accRes.length < acc1.length := by simp [acc1]
  have hget_j0 : acc1[j0]'hj0_1 = accRes[j0]'hj0 := List.getElem_append_left hj0
  have hget_last : acc1[accRes.length]'hlast_1 = E := by dsimp only [acc1]; simp
  have hvR : stR.isValid extCNF acc1 = true :=
    resolveLitDAG_valid l1 hj0_1 hlast_1 resC (hget_j0 ▸ hl1) (hget_last ▸ hf1)
      (fun u hu => hsub1 u (hget_j0 ▸ hu)) (fun u hu => hsubE u (hget_last ▸ hu))
  refine ⟨[stE, stR], accRes.length + 1, ?_, by simp, by simp, ?_⟩
  · simp only [dagStepsValid, Bool.and_eq_true, Bool.and_true, DAGResStep.clause, stE]
    exact ⟨decide_eq_true hEmem, hvR⟩
  · dsimp only [resDagLinesAux, stE, stR]
    rw [show (DAGResStep.axiomClause E).clause = E from rfl, resolveLitDAG_clause,
      getD_append_pair_second]

/-- Prefix-extension simulation step for `DAGResPCProof → DAGResProof` (`[KHANIKI22-E1]` +
`[P2-KHANIKI22-CATCH-2]`): simulates any valid step sequence `steps` from `accPC` into
`resSteps` from `accRes` with `resSteps.length ≤ 3 * steps.length`, tracking an index map
`idxMap` whose target clauses satisfy `accRes'[idxMap[k]] ⊆ accPC'[k].map qLit`. -/
theorem simResPC_dag_aux {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    {cnf : CNF n} (extPolys : List (MvPolynomial (Fin n) R)) (extCNF : CNF (extVarCount n extPolys))
    (hU : extUnitT R extPolys ∈ extCNF)
    (hF : ∀ c ∈ cnf, (c.map (origLit extPolys)) ∈ extCNF) :
    ∀ (steps : List (DAGResPCStep R n)) (accPC : List (ResPCClause R n))
      (accRes : List (Clause (extVarCount n extPolys))) (idxMap : List Nat),
      dagResPCStepsValid (cnfToResPC R cnf) d accPC steps = true →
      (∀ c ∈ steps.flatMap (stepExtClauses R extPolys), c ∈ extCNF) →
      ∀ (hlen : idxMap.length = accPC.length),
      (∀ k : Nat, (hk : k < accPC.length) →
        ∃ hkRes : idxMap[k]'(hlen ▸ hk) < accRes.length,
          ∀ u ∈ accRes[idxMap[k]'(hlen ▸ hk)]'hkRes, u ∈ (accPC[k]'hk).map (qLit R extPolys)) →
      ∃ (resSteps : List (DAGResStep (extVarCount n extPolys))) (idxMap' : List Nat),
        dagStepsValid extCNF accRes resSteps = true ∧
        resSteps.length ≤ 3 * steps.length ∧
        let accPC' := dagResPCLinesAux accPC steps
        let accRes' := resDagLinesAux accRes resSteps
        ∃ hlen' : idxMap'.length = accPC'.length,
          ∀ k : Nat, (hk : k < accPC'.length) →
            ∃ hkRes : idxMap'[k]'(hlen' ▸ hk) < accRes'.length,
              ∀ u ∈ accRes'[idxMap'[k]'(hlen' ▸ hk)]'hkRes,
                u ∈ (accPC'[k]'hk).map (qLit R extPolys)
  | [], _, _, idxMap, _, _, hlen, hmap =>
      ⟨[], idxMap, rfl, Nat.zero_le _, hlen, hmap⟩
  | s :: ss, accPC, accRes, idxMap, hv, hext, hlen, hmap => by
      simp only [dagResPCStepsValid, Bool.and_eq_true] at hv
      have hsExt : ∀ c ∈ stepExtClauses R extPolys s, c ∈ extCNF := fun c hc =>
        hext c (by rw [List.flatMap_cons]; exact List.mem_append_left _ hc)
      have hssExt : ∀ c ∈ ss.flatMap (stepExtClauses R extPolys), c ∈ extCNF := fun c hc =>
        hext c (by rw [List.flatMap_cons]; exact List.mem_append_right _ hc)
      -- Construct `emit : List (DAGResStep _)` of length ≤ 3 and target index `newIdx`
      have hstep_sim : ∃ (emit : List (DAGResStep (extVarCount n extPolys))) (newIdx : Nat),
          dagStepsValid extCNF accRes emit = true ∧
          emit.length ≤ 3 ∧
          newIdx < accRes.length + emit.length ∧
          ∀ u ∈ (resDagLinesAux accRes emit).getD newIdx [],
            u ∈ (dagResPCStepClause accPC s).map (qLit R extPolys) := by
        have hstep := hv.1
        cases s with
        | axiomClause c_pc =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hstep.1
            let st := DAGResStep.axiomClause (c.map (origLit extPolys))
            refine ⟨[st], accRes.length, ?_, by simp, by simp, fun u hu => ?_⟩
            · simp [dagStepsValid, DAGResStep.isValid, st, hF c hc]
            · simp only [resDagLinesAux, st, DAGResStep.clause, getD_append_singleton] at hu
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
              exact List.mem_map.mpr ⟨resPCLitPoly R l, List.mem_map.mpr ⟨l, hl, rfl⟩,
                qLit_resPCLitPoly R extPolys l⟩
        | boolAx i =>
            let cl : Clause (extVarCount n extPolys) :=
              [⟨origVar extPolys i, true⟩, ⟨origVar extPolys i, false⟩]
            have hcl : cl ∈ extCNF := hsExt cl (by simp [stepExtClauses, cl])
            refine ⟨[.axiomClause cl], accRes.length,
              by simp [dagStepsValid, DAGResStep.isValid, hcl], by simp, by simp,
              fun u hu => ?_⟩
            simp only [resDagLinesAux, DAGResStep.clause, getD_append_singleton,
              cl, List.mem_cons, List.not_mem_nil, or_false] at hu
            simp only [dagResPCStepClause, List.map_cons, List.map_nil, qLit_X, qLit_X_sub_one,
              List.mem_cons, List.not_mem_nil, or_false]
            rcases hu with rfl | rfl <;> simp
        | zeroAx =>
            refine ⟨[.axiomClause (extUnitT R extPolys)], accRes.length,
              by simp [dagStepsValid, DAGResStep.isValid, hU], by simp, by simp,
              fun u hu => ?_⟩
            simp only [resDagLinesAux, DAGResStep.clause, getD_append_singleton, extUnitT] at hu
            simpa [dagResPCStepClause] using hu
        | weaken idx extra =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨hltRes, hsub⟩ := hmap idx hstep.1
            refine ⟨[], idxMap[idx]'(hlen ▸ hstep.1), rfl, by simp, by omega, fun u hu => ?_⟩
            dsimp only [resDagLinesAux] at hu
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltRes, Option.getD_some] at hu
            dsimp only [dagResPCStepClause]; rw [List.map_append]
            refine List.mem_append_left _ ?_
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep.1, Option.getD_some]
            exact hsub u hu
        | contractBool idx l =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨hidx, _⟩, hcnt⟩ := hstep
            obtain ⟨hltRes, hsub⟩ := hmap idx hidx
            refine ⟨[], idxMap[idx]'(hlen ▸ hidx), rfl, by simp, by omega, fun u hu => ?_⟩
            dsimp only [resDagLinesAux] at hu
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltRes, Option.getD_some] at hu
            obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hsub u hu)
            have hgetPC : accPC.getD idx [] = accPC[idx]'hidx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            by_cases hpl : p = l
            · subst hpl
              have hmem_e : p ∈ (accPC.getD idx []).erase p := by
                rw [← List.count_pos_iff, List.count_erase, beq_self_eq_true]
                simp only [↓reduceIte]
                omega
              exact List.mem_map.mpr ⟨p, hmem_e, rfl⟩
            · exact List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpl).mpr (hgetPC.symm ▸ hp_sub), rfl⟩
        | simplify idx c =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨hidx, hc0⟩, hmem⟩ := hstep
            obtain ⟨hltRes, hsub⟩ := hmap idx hidx
            let j0 := idxMap[idx]'(hlen ▸ hidx)
            let D0 := accRes[j0]'hltRes
            let lt : Lit (extVarCount n extPolys) := ⟨tVar n extPolys, false⟩
            have hgetPC : accPC.getD idx [] = accPC[idx]'hidx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            by_cases hlt : lt ∈ D0
            · let resC := D0.filter (fun u => decide (u ≠ lt))
              obtain ⟨emit, newIdx, hev, helen, helt, heeq⟩ := dagEmitResolveWithAxiom hltRes
                (extUnitT R extPolys) hU lt hlt List.mem_cons_self resC
                (fun u hu => if hue : u = lt then Or.inl hue else
                  Or.inr (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩))
                (fun u hu => Or.inl (by rw [List.mem_singleton.mp hu]; rfl))
              refine ⟨emit, newIdx, hev, helen, helt, fun u hu => ?_⟩
              rw [heeq] at hu
              obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
              obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hsub u hu1)
              rw [← hgetPC] at hp_sub
              by_cases hpc : p = MvPolynomial.C c
              · subst hpc; exfalso; exact (of_decide_eq_true hu2) (qLit_C_ne R extPolys hc0)
              · exact List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpc).mpr hp_sub, rfl⟩
            · refine ⟨[], j0, rfl, by simp, by simp [j0]; omega, fun u hu => ?_⟩
              dsimp only [resDagLinesAux] at hu
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltRes, Option.getD_some] at hu
              obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hsub u hu)
              rw [← hgetPC] at hp_sub
              by_cases hpc : p = MvPolynomial.C c
              · subst hpc; exfalso; rw [qLit_C_ne R extPolys hc0] at hu; exact hlt hu
              · exact List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpc).mpr hp_sub, rfl⟩
        | mulVar v idx f =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨hidx, hf⟩, _⟩ := hstep
            obtain ⟨hltRes, hsub⟩ := hmap idx hidx
            let j0 := idxMap[idx]'(hlen ▸ hidx)
            let D0 := accRes[j0]'hltRes
            let l1 := qLit R extPolys f
            let l2 := qLit R extPolys (MvPolynomial.X v * f)
            let E : Clause (extVarCount n extPolys) := [flipLit l1, l2]
            have hEmem : E ∈ extCNF := hsExt E (by simp [stepExtClauses, E, l1, l2])
            have hgetPC : accPC.getD idx [] = accPC[idx]'hidx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            by_cases hl1 : l1 ∈ D0
            · let resC := D0.filter (fun u => decide (u ≠ l1)) ++
                (if l2 = flipLit l1 then [] else [l2])
              obtain ⟨emit, newIdx, hev, helen, helt, heeq⟩ := dagEmitResolveWithAxiom hltRes
                E hEmem l1 hl1 List.mem_cons_self resC
                (fun u hu => if hue : u = l1 then Or.inl hue else
                  Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                (fun u hu => by
                  simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inl rfl
                  · exact if hl2f : l2 = flipLit l1 then Or.inl hl2f else
                      Or.inr (List.mem_append_right _ (by simp [hl2f])))
              refine ⟨emit, newIdx, hev, helen, helt, fun u hu => ?_⟩
              rw [heeq] at hu
              dsimp only [dagResPCStepClause]
              rcases List.mem_append.mp hu with hleft | hright
              · obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hleft
                obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hsub u hu1)
                rw [← hgetPC] at hp_sub
                have hpf : p ≠ f := fun h => (of_decide_eq_true hu2) (h ▸ rfl)
                exact List.mem_map.mpr ⟨p,
                  List.mem_append_left _ ((List.mem_erase_of_ne hpf).mpr hp_sub), rfl⟩
              · split_ifs at hright
                · cases hright
                · rw [List.mem_singleton.mp hright]
                  exact List.mem_map.mpr ⟨MvPolynomial.X v * f,
                    List.mem_append_right _ List.mem_cons_self, rfl⟩
            · refine ⟨[], j0, rfl, by simp, by simp [j0]; omega, fun u hu => ?_⟩
              dsimp only [resDagLinesAux] at hu
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltRes, Option.getD_some] at hu
              obtain ⟨p, hp_sub, rfl⟩ := List.mem_map.mp (hsub u hu)
              rw [← hgetPC] at hp_sub
              have hpf : p ≠ f := fun h => hl1 (by subst h; exact hu)
              exact List.mem_map.mpr ⟨p,
                List.mem_append_left _ ((List.mem_erase_of_ne hpf).mpr hp_sub), rfl⟩
        | lincomb a b i₁ i₂ f g =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hf⟩, hg⟩, _⟩ := hstep
            obtain ⟨h1Res, h1sub⟩ := hmap i₁ hi₁
            obtain ⟨h2Res, h2sub⟩ := hmap i₂ hi₂
            let j₁ := idxMap[i₁]'(hlen ▸ hi₁)
            let j₂ := idxMap[i₂]'(hlen ▸ hi₂)
            let D₁ := accRes[j₁]'h1Res
            let D₂ := accRes[j₂]'h2Res
            let l1 := qLit R extPolys f
            let l2 := qLit R extPolys g
            let l3 := qLit R extPolys (a • f + b • g)
            have hget1 : accPC.getD i₁ [] = accPC[i₁]'hi₁ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
            have hget2 : accPC.getD i₂ [] = accPC[i₂]'hi₂ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
            have h1side : ∀ u ∈ D₁, u ≠ l1 →
                u ∈ (dagResPCStepClause accPC (.lincomb a b i₁ i₂ f g)).map (qLit R extPolys) := by
              intro u hu hune
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h1sub u hu)
              rw [← hget1] at hp
              have hpf : p ≠ f := fun h => hune (h ▸ rfl)
              exact List.mem_map.mpr ⟨p, List.mem_append_left _ (mem_dedupMerge_iff.mpr
                (Or.inl ((List.mem_erase_of_ne hpf).mpr hp))), rfl⟩
            have h2side : ∀ u ∈ D₂, u ≠ l2 →
                u ∈ (dagResPCStepClause accPC (.lincomb a b i₁ i₂ f g)).map (qLit R extPolys) := by
              intro u hu hune
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h2sub u hu)
              rw [← hget2] at hp
              have hpg : p ≠ g := fun h => hune (h ▸ rfl)
              exact List.mem_map.mpr ⟨p, List.mem_append_left _ (mem_dedupMerge_iff.mpr
                (Or.inr ((List.mem_erase_of_ne hpg).mpr hp))), rfl⟩
            have hl3_mem : l3 ∈
                (dagResPCStepClause accPC (.lincomb a b i₁ i₂ f g)).map (qLit R extPolys) :=
              List.mem_map.mpr ⟨a • f + b • g, List.mem_append_right _ List.mem_cons_self, rfl⟩
            by_cases hl1 : l1 ∈ D₁
            · by_cases hl2 : l2 ∈ D₂
              · let E : Clause (extVarCount n extPolys) := [flipLit l1, flipLit l2, l3]
                have hEmem : E ∈ extCNF := hsExt E (by simp [stepExtClauses, E, l1, l2, l3])
                by_cases hcomp : l1 = flipLit l2
                · let resC := D₁.filter (fun u => decide (u ≠ l1)) ++
                    D₂.filter (fun u => decide (u ≠ l2))
                  let stR := resolveLitDAG l1 j₁ j₂ resC
                  have hstR_cl : stR.clause = resC := resolveLitDAG_clause _ _ _ _
                  have hvR : stR.isValid extCNF accRes = true := by
                    have hfl1 : flipLit l1 = l2 := by rw [hcomp, flipLit_flipLit]
                    refine resolveLitDAG_valid l1 h1Res h2Res resC hl1 (hfl1 ▸ hl2)
                      (fun u hu => by
                        by_cases hue : u = l1
                        · exact Or.inl hue
                        · exact Or.inr (List.mem_append_left _
                            (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                      (fun u hu => by
                        rw [hfl1]
                        by_cases hue : u = l2
                        · exact Or.inl hue
                        · exact Or.inr (List.mem_append_right _
                            (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                  refine ⟨[stR], accRes.length, by simp [dagStepsValid, hvR], by simp,
                    by simp, fun u hu => ?_⟩
                  simp only [resDagLinesAux, hstR_cl, getD_append_singleton] at hu
                  rcases List.mem_append.mp hu with h1 | h2
                  · obtain ⟨hm, hf1⟩ := List.mem_filter.mp h1
                    exact h1side u hm (of_decide_eq_true hf1)
                  · obtain ⟨hm, hf2⟩ := List.mem_filter.mp h2
                    exact h2side u hm (of_decide_eq_true hf2)
                · by_cases heql : l1 = l2
                  · -- Case C (`Q(f) = Q(g)`): drop `D₂` cleanly (`[P2-KHANIKI22-CATCH-2]`)!
                    let resC := D₁.filter (fun u => decide (u ≠ l1)) ++
                      (if l3 = flipLit l1 then [] else [l3])
                    obtain ⟨emit, newIdx, hev, helen, helt, heeq⟩ := dagEmitResolveWithAxiom h1Res
                      E hEmem l1 hl1 List.mem_cons_self resC
                      (fun u hu => if hue : u = l1 then Or.inl hue else
                        Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                      (fun u hu => by
                        simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inl (by rw [← heql])
                        · exact if hl3f : l3 = flipLit l1 then Or.inl hl3f else
                            Or.inr (List.mem_append_right _ (by simp [hl3f])))
                    refine ⟨emit, newIdx, hev, helen, helt, fun u hu => ?_⟩
                    rw [heeq] at hu
                    rcases List.mem_append.mp hu with h1 | h2
                    · obtain ⟨hm, hf1⟩ := List.mem_filter.mp h1
                      exact h1side u hm (of_decide_eq_true hf1)
                    · split_ifs at h2
                      · cases h2
                      · exact (List.mem_singleton.mp h2) ▸ hl3_mem
                  · -- General case: `l1.var ≠ l2.var`, resolve `(D₁, E)` on `l1`, then `D₂` on `l2`
                    let midC := D₁.filter (fun u => decide (u ≠ l1)) ++
                      [flipLit l2] ++ (if l3 = flipLit l1 then [] else [l3])
                    let finC := D₁.filter (fun u => decide (u ≠ l1)) ++
                      (if l3 = flipLit l1 ∨ l3 = flipLit l2 then [] else [l3]) ++
                      D₂.filter (fun u => decide (u ≠ l2))
                    let stE := DAGResStep.axiomClause E
                    let st1 := resolveLitDAG l1 j₁ accRes.length midC
                    let st2 := resolveLitDAG (flipLit l2) (accRes.length + 1) j₂ finC
                    let acc1 := accRes ++ [E]
                    let acc2 := acc1 ++ [midC]
                    have hj1_1 : j₁ < acc1.length := by dsimp only [acc1]; rw [List.length_append]; omega
                    have hlast_1 : accRes.length < acc1.length := by simp [acc1]
                    have hget1_j1 : acc1[j₁]'hj1_1 = D₁ := List.getElem_append_left h1Res
                    have hget1_last : acc1[accRes.length]'hlast_1 = E := by dsimp only [acc1]; simp
                    have hv1 : st1.isValid extCNF acc1 = true :=
                      resolveLitDAG_valid l1 hj1_1 hlast_1 midC (hget1_j1 ▸ hl1)
                        (hget1_last ▸ List.mem_cons_self)
                        (fun u hu => if hue : u = l1 then Or.inl hue else
                          Or.inr (List.mem_append_left _ (List.mem_append_left _
                            (List.mem_filter.mpr ⟨hget1_j1 ▸ hu, decide_eq_true hue⟩))))
                        (fun u hu => by
                          rw [hget1_last] at hu
                          simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with rfl | rfl | rfl
                          · exact Or.inl rfl
                          · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                          · exact if hl3f : l3 = flipLit l1 then Or.inl hl3f else
                              Or.inr (List.mem_append_right _ (by simp [hl3f])))
                    have hv2 : st2.isValid extCNF acc2 = true := by
                      have hj2_1 : j₂ < acc1.length := by dsimp only [acc1]; rw [List.length_append]; omega
                      have hj2_2 : j₂ < acc2.length := by
                        dsimp only [acc2, acc1]
                        rw [List.length_append, List.length_append]
                        omega
                      have hm_2 : accRes.length + 1 < acc2.length := by dsimp only [acc2, acc1]; simp
                      have hget2_j2 : acc2[j₂]'hj2_2 = D₂ := by
                        rw [List.getElem_append_left hj2_1]; exact List.getElem_append_left h2Res
                      have hget2_mid : acc2[accRes.length + 1]'hm_2 = midC := by
                        have hbase : acc2[acc1.length]'(by dsimp only [acc2]; simp) = midC := by dsimp only [acc2]; simp
                        simpa only [show acc1.length = accRes.length + 1 by simp [acc1]] using hbase
                      refine resolveLitDAG_valid (flipLit l2) hm_2 hj2_2 finC
                        (by rw [hget2_mid]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                        (by rw [flipLit_flipLit, hget2_j2]; exact hl2)
                        (fun u hu => by
                          rw [hget2_mid] at hu
                          rcases List.mem_append.mp hu with h12 | h3
                          · rcases List.mem_append.mp h12 with h1 | h2
                            · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
                            · rw [List.mem_singleton.mp h2]; exact Or.inl rfl
                          · split_ifs at h3
                            · cases h3
                            · rw [List.mem_singleton.mp h3]
                              exact if hl3f2 : l3 = flipLit l2 then Or.inl hl3f2 else by
                                have hno : ¬ (l3 = flipLit l1 ∨ l3 = flipLit l2) := by tauto
                                refine Or.inr (List.mem_append_left _ (List.mem_append_right _ ?_))
                                simp [hno])
                        (fun u hu => by
                          rw [hget2_j2] at hu; rw [flipLit_flipLit]
                          exact if hue : u = l2 then Or.inl hue else
                            Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩)))
                    have hst1_cl : st1.clause = midC := resolveLitDAG_clause _ _ _ _
                    have hst2_cl : st2.clause = finC := resolveLitDAG_clause _ _ _ _
                    refine ⟨[stE, st1, st2], accRes.length + 2, ?_, by simp, by simp, fun u hu => ?_⟩
                    · simp only [dagStepsValid, Bool.and_eq_true, Bool.and_true,
                        show stE.clause = E from rfl, hst1_cl]
                      exact ⟨decide_eq_true hEmem, hv1, hv2⟩
                    · simp only [resDagLinesAux, show stE.clause = E from rfl, hst1_cl, hst2_cl,
                        getD_append_triple_third] at hu
                      rcases List.mem_append.mp hu with h13 | hR
                      · rcases List.mem_append.mp h13 with h1 | h3
                        · obtain ⟨hm, hf1⟩ := List.mem_filter.mp h1
                          exact h1side u hm (of_decide_eq_true hf1)
                        · split_ifs at h3
                          · cases h3
                          · rw [List.mem_singleton.mp h3]; exact hl3_mem
                      · obtain ⟨hm, hf2⟩ := List.mem_filter.mp hR
                        exact h2side u hm (of_decide_eq_true hf2)
              · refine ⟨[], j₂, rfl, by simp, by simp [j₂]; omega, fun u hu => ?_⟩
                dsimp only [resDagLinesAux] at hu
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2Res, Option.getD_some] at hu
                exact h2side u hu (fun he => hl2 (he ▸ hu))
            · refine ⟨[], j₁, rfl, by simp, by simp [j₁]; omega, fun u hu => ?_⟩
              dsimp only [resDagLinesAux] at hu
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1Res, Option.getD_some] at hu
              exact h1side u hu (fun he => hl1 (he ▸ hu))
      obtain ⟨emit, newIdx, he_val, he_len, he_lt, he_sub⟩ := hstep_sim
      let accPC1 := accPC ++ [dagResPCStepClause accPC s]
      let accRes1 := resDagLinesAux accRes emit
      have hlen_res1 : accRes1.length = accRes.length + emit.length :=
        resDagLinesAux_length accRes emit
      let idxMap1 := idxMap ++ [newIdx]
      have hlen1 : idxMap1.length = accPC1.length := by
        simp only [idxMap1, accPC1, List.length_append, List.length_singleton, hlen]
      have hmap1 : ∀ k : Nat, (hk : k < accPC1.length) →
          ∃ hkRes : idxMap1[k]'(hlen1 ▸ hk) < accRes1.length,
            ∀ u ∈ accRes1[idxMap1[k]'(hlen1 ▸ hk)]'hkRes,
              u ∈ (accPC1[k]'hk).map (qLit R extPolys) := by
        intro k hk
        by_cases hlt : k < accPC.length
        · obtain ⟨hk0, hsub0⟩ := hmap k hlt
          have hik : idxMap1[k]'(hlen1 ▸ hk) = idxMap[k]'(hlen ▸ hlt) :=
            List.getElem_append_left (hlen ▸ hlt)
          have hlt1 : idxMap1[k]'(hlen1 ▸ hk) < accRes1.length := by rw [hik, hlen_res1]; omega
          refine ⟨hlt1, fun u hu => ?_⟩
          have hge_eq : accRes1[idxMap1[k]'(hlen1 ▸ hk)]'hlt1 = accRes[idxMap[k]'(hlen ▸ hlt)]'hk0 := by
            have hgd := resDagLinesAux_getD_lt accRes emit hk0
            have hu1 : accRes1.getD (idxMap[k]'(hlen ▸ hlt)) [] =
                accRes1[idxMap[k]'(hlen ▸ hlt)]'(by rw [hlen_res1]; omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_res1]; omega), Option.getD_some]
            have hu2 : accRes1[idxMap1[k]'(hlen1 ▸ hk)]'hlt1 =
                accRes1[idxMap[k]'(hlen ▸ hlt)]'(by rw [hlen_res1]; omega) := by simp only [hik]
            rw [hu2, ← hu1]; exact hgd
          rw [hge_eq] at hu; rw [List.getElem_append_left hlt]; exact hsub0 u hu
        · have hkeq : k = accPC.length := by simp only [accPC1, List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hik : idxMap1[accPC.length]'(hlen1 ▸ hk) = newIdx := by
            have hb :
                idxMap1[idxMap.length]'(by
                  dsimp only [idxMap1]
                  rw [List.length_append, List.length_singleton]
                  omega) = newIdx := by
              dsimp only [idxMap1]; simp
            simpa only [hlen] using hb
          have hlt1 : idxMap1[accPC.length]'(hlen1 ▸ hk) < accRes1.length := by rw [hik, hlen_res1]; exact he_lt
          refine ⟨hlt1, fun u hu => ?_⟩
          rw [show accPC1[accPC.length]'hk = dagResPCStepClause accPC s by simp [accPC1]]
          apply he_sub u
          have hu' : u ∈ accRes1[newIdx]'(by rw [hlen_res1]; exact he_lt) := by simpa only [hik] using hu
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_res1]; exact he_lt), Option.getD_some]
          exact hu'
      obtain ⟨resTail, idxMap', htail_val, htail_len, hlen', hmap'⟩ :=
        simResPC_dag_aux extPolys extCNF hU hF ss accPC1 accRes1 idxMap1 hv.2 hssExt hlen1 hmap1
      refine ⟨emit ++ resTail, idxMap', ?_, ?_, ?_, ?_⟩
      · rw [resDagStepsValid_append, he_val]; exact htail_val
      · rw [List.length_append, List.length_cons]; omega
      · simpa only [dagResPCLinesAux, accPC1] using hlen'
      · simpa only [resDagLinesAux_append, dagResPCLinesAux, accRes1, accPC1] using hmap'

/-- Bundled `DAGResPCProof → DAGResProof` simulation (`[KHANIKI22-E1,E2,E5]` +
`[P2-KHANIKI22-CATCH-2]`): preserves size `≤ 3 * π.size` with variable count
`≤ n + 3 * π.size + 1` and extension width `≤ max (cnfWidth cnf) 3`. -/
theorem simResPC_dag_to_dagRes {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    {cnf : CNF n} (π : DAGResPCProof R d (cnfToResPC R cnf)) :
    let extPolys := dagExtPolys π.steps
    let extCNF := extCNF_dag R extPolys π.steps ++ liftOrigCNF extPolys cnf
    extVarCount n extPolys ≤ n + 3 * π.size + 1 ∧
    cnfWidth extCNF ≤ max (cnfWidth cnf) 3 ∧
    ∃ π' : DAGResProof extCNF, π'.size ≤ 3 * π.size := by
  intro extPolys extCNF
  have hU : extUnitT R extPolys ∈ extCNF :=
    List.mem_append_left _ (extUnitT_mem_extCNF_dag extPolys π.steps)
  have hF : ∀ c ∈ cnf, (c.map (origLit extPolys)) ∈ extCNF := fun c hc =>
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hext : ∀ c ∈ π.steps.flatMap (stepExtClauses R extPolys), c ∈ extCNF := fun c hc =>
    List.mem_append_left _ (List.mem_cons_of_mem _ hc)
  obtain ⟨resSteps, idxMap', hval, hlen_bd, hmapLen, hmapSpec⟩ :=
    simResPC_dag_aux extPolys extCNF hU hF π.steps [] [] [] π.valid hext rfl
      (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  let linesPC := dagResPCLines π.steps
  have hposPC : 0 < linesPC.length := by
    dsimp only [linesPC, dagResPCLines]
    rw [dagResPCLinesAux_length, List.length_nil, zero_add]
    exact π.one_le_size
  have hlast_eq : linesPC[linesPC.length - 1]'(Nat.sub_lt hposPC Nat.zero_lt_one) = [] := by
    have hg := π.last_nil
    rw [List.getLast?_eq_getElem?] at hg
    change linesPC[linesPC.length - 1]? = some [] at hg
    rw [List.getElem?_eq_getElem (Nat.sub_lt hposPC Nat.zero_lt_one)] at hg
    exact Option.some.inj hg
  obtain ⟨hkRes, hsubLast⟩ := hmapSpec (linesPC.length - 1) (Nat.sub_lt hposPC Nat.zero_lt_one)
  let kLast := idxMap'[linesPC.length - 1]'(by rw [hmapLen]; exact Nat.sub_lt hposPC Nat.zero_lt_one)
  let resLines := resDagLinesAux ([] : List (Clause (extVarCount n extPolys))) resSteps
  have hkLast_nil : resLines[kLast]'hkRes = [] := by
    cases hce : resLines[kLast]'hkRes with
    | nil => rfl
    | cons u us =>
        have hm := hsubLast u (hce ▸ List.mem_cons_self)
        change u ∈ (linesPC[linesPC.length - 1]'(Nat.sub_lt hposPC Nat.zero_lt_one)).map
          (qLit R extPolys) at hm
        rw [hlast_eq, List.map_nil] at hm
        cases hm
  have hsteps_ne : resSteps ≠ [] := by
    intro hemp
    simp only [hemp, resDagLinesAux, List.length_nil] at hkRes
    omega
  have hkLast_lt_res : kLast < resSteps.length := by
    simpa only [resDagLinesAux_length, List.length_nil, zero_add] using hkRes
  let finSteps := resSteps.take (kLast + 1)
  have htake_len : finSteps.length = kLast + 1 := by rw [List.length_take]; omega
  have hfin_val : dagStepsValid extCNF [] finSteps = true := by
    have hsp : resSteps = finSteps ++ resSteps.drop (kLast + 1) := (List.take_append_drop _ _).symm
    rw [hsp, resDagStepsValid_append, Bool.and_eq_true] at hval; exact hval.1
  have hfin_ne : finSteps ≠ [] := by intro hemp; rw [hemp, List.length_nil] at htake_len; omega
  have hfin_nil : (finSteps.getLast hfin_ne).clause = [] := by
    let finLines := resDagLinesAux ([] : List (Clause (extVarCount n extPolys))) finSteps
    have hget_fin : finLines.getD kLast [] = (finSteps.getLast hfin_ne).clause := by
      simpa only [finLines, List.length_nil, zero_add, htake_len, Nat.add_sub_cancel] using
        resDagLinesAux_last_eq_getLast finSteps [] hfin_ne
    have hdrop : resLines = resDagLinesAux finLines (resSteps.drop (kLast + 1)) := by
      have hsp : resSteps = finSteps ++ resSteps.drop (kLast + 1) := (List.take_append_drop _ _).symm
      dsimp only [resLines, finLines]; conv_lhs => rw [hsp, resDagLinesAux_append]
    have hk_fin : kLast < finLines.length := by
      dsimp only [finLines]; rw [resDagLinesAux_length, List.length_nil, zero_add, htake_len]; omega
    have hpres := resDagLinesAux_getD_lt finLines (resSteps.drop (kLast + 1)) hk_fin
    rw [← hdrop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkRes, Option.getD_some, hkLast_nil] at hpres
    rw [← hget_fin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_fin, Option.getD_some, ← hpres]
  have hfin_len : finSteps.length ≤ 3 * π.size := by rw [htake_len]; dsimp only [DAGResPCProof.size]; omega
  refine ⟨?_, cnfWidth_extCNF_dag_union_le extPolys π.steps cnf,
    ⟨⟨finSteps, hfin_val, hfin_ne, hfin_nil⟩, hfin_len⟩⟩
  dsimp only [extPolys, extVarCount, DAGResPCProof.size]; have hl := length_dagExtPolys_le π.steps; omega

end ForwardSimulation

/-! ## Section 3: `Lemma 3.3(2)` All-Literal Inductively Bounded Pullback (`TreeRes` & `DAGRes`) -/

section WidthPullback

/-- List of all nonzero elements of a finite commutative ring `R`, canonicalized from `ringEnum R`. -/
noncomputable def ringEnumNeZero (R : Type) [CommRing R] [Finite R] : List R :=
  (ringEnum R).erase 0

/-- Zero does not belong to `ringEnumNeZero R`. -/
theorem zero_notMem_ringEnumNeZero (R : Type) [CommRing R] [Finite R] : (0 : R) ∉ ringEnumNeZero R := by
  dsimp only [ringEnumNeZero]; intro h
  have hcnt := (List.nodup_iff_count_le_one.mp (ringEnum_nodup R)) 0
  have hp : 0 < ((ringEnum R).erase 0).count 0 := List.count_pos_iff.mpr h
  rw [List.count_erase, beq_self_eq_true] at hp; simp only [↓reduceIte] at hp; omega

/-- Every element of `ringEnumNeZero R` is nonzero, and every nonzero `a : R` belongs to it. -/
theorem mem_ringEnumNeZero_iff (R : Type) [CommRing R] [Finite R] (a : R) :
    a ∈ ringEnumNeZero R ↔ a ≠ 0 := by
  dsimp only [ringEnumNeZero]
  exact ⟨fun ha h0 => zero_notMem_ringEnumNeZero R (h0 ▸ ha),
    fun ha => (List.mem_erase_of_ne ha).mpr (mem_ringEnum R a)⟩

/-- Duplicate-free property of `ringEnumNeZero R`. -/
theorem ringEnumNeZero_nodup (R : Type) [CommRing R] [Finite R] : (ringEnumNeZero R).Nodup :=
  (ringEnum_nodup R).erase 0

/-- Exact length `Nat.card R - 1` of `ringEnumNeZero R`. -/
theorem ringEnumNeZero_length (R : Type) [CommRing R] [Finite R] :
    (ringEnumNeZero R).length = Nat.card R - 1 := by
  dsimp only [ringEnumNeZero]; rw [List.length_erase_of_mem (mem_ringEnum R 0), ringEnum_length]

/-- Negative extension literal disjunction `⋁_{a ≠ 0} (p - C a)` over `R \ {0}`. -/
noncomputable def ringDisjNeZero (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : ResPCClause R n :=
  (ringEnumNeZero R).map (fun a => p - MvPolynomial.C a)

/-- Length of `ringDisjNeZero R p` equals `Nat.card R - 1`. -/
theorem ringDisjNeZero_length (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (ringDisjNeZero R p).length = Nat.card R - 1 := by
  dsimp only [ringDisjNeZero]; rw [List.length_map, ringEnumNeZero_length]

/-- Membership characterization for `ringDisjNeZero R p`. -/
theorem mem_ringDisjNeZero_iff (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p f : MvPolynomial (Fin n) R) : f ∈ ringDisjNeZero R p ↔ ∃ a : R, a ≠ 0 ∧ f = p - MvPolynomial.C a := by
  dsimp only [ringDisjNeZero]; rw [List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, (mem_ringEnumNeZero_iff R a).mp ha, he.symm⟩,
    fun ⟨a, ha, he⟩ => ⟨a, (mem_ringEnumNeZero_iff R a).mpr ha, he.symm⟩⟩

/-- `ringDisjNeZero R p` is duplicate-free. -/
theorem ringDisjNeZero_nodup (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (ringDisjNeZero R p).Nodup := by
  refine (ringEnumNeZero_nodup R).map fun a b hab => MvPolynomial.C_injective (Fin n) R ?_
  simpa [sub_sub_cancel] using congrArg (p - ·) hab

-- Local bound on degree under subtracting a constant polynomial.
private theorem polyDeg_sub_C_le_local {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (a : R) : polyDeg (p - MvPolynomial.C a) ≤ polyDeg p := by
  rw [sub_eq_add_neg]; refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  have hn := polyDeg_neg (MvPolynomial.C a : MvPolynomial (Fin n) R)
  have hC : polyDeg (MvPolynomial.C a : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]
  dsimp only [polyDeg] at hn hC ⊢; omega

/-- Every polynomial in `ringDisjNeZero R p` has degree at most `polyDeg p`. -/
theorem polyDeg_mem_ringDisjNeZero_le (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p f : MvPolynomial (Fin n) R) (hf : f ∈ ringDisjNeZero R p) : polyDeg f ≤ polyDeg p := by
  obtain ⟨a, _, rfl⟩ := (mem_ringDisjNeZero_iff R p f).mp hf; exact polyDeg_sub_C_le_local p a

/-- Adding `p :: ringDisjNeZero R p` yields a permutation of `ringDisjClause R p`. -/
theorem cons_ringDisjNeZero_perm (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : List.Perm (p :: ringDisjNeZero R p) (ringDisjClause R p) := by
  dsimp only [ringDisjNeZero, ringEnumNeZero, ringDisjClause]
  have hm := (List.perm_cons_erase (mem_ringEnum R (0 : R))).symm.map (fun a => p - MvPolynomial.C a)
  simpa only [List.map_cons, map_zero, sub_zero] using hm

/-- Khaniki's pullback map `Q'` sending a single extended literal `u : Lit (extVarCount n extPolys)`
to a list of polynomial equations (`[X i - 1]` / `[X i]` / `[0]` / `[]` / `[p]` /
`⋁_{a ≠ 0} (p - C a)`) (`[KHANIKI22-E3]`). -/
noncomputable def qPrimeLit (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (u : Lit (extVarCount n extPolys)) : ResPCClause R n :=
  if h1 : u.var.val < n then [resPCLitPoly R ⟨⟨u.var.val, h1⟩, u.sign⟩]
  else if u.var.val = n then if u.sign then [0] else []
  else if hj : u.var.val - (n + 1) < extPolys.length then
    let p := extPolys[u.var.val - (n + 1)]'hj
    if u.sign then [p] else ringDisjNeZero R p
  else []

/-- `qPrimeLit` on an embedded original literal `origLit extPolys l`. -/
@[simp] theorem qPrimeLit_orig (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (l : Lit n) :
    qPrimeLit R extPolys (origLit extPolys l) = [resPCLitPoly R l] := by
  dsimp only [qPrimeLit, origLit, origVar]; simp [l.var.isLt]

/-- `qPrimeLit` on positive truth literal `+t`. -/
@[simp] theorem qPrimeLit_tVar_true (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) : qPrimeLit R extPolys ⟨tVar n extPolys, true⟩ = [0] := by
  simp [qPrimeLit, tVar]

/-- `qPrimeLit` on negative truth literal `¬t`. -/
@[simp] theorem qPrimeLit_tVar_false (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) : qPrimeLit R extPolys ⟨tVar n extPolys, false⟩ = [] := by
  simp [qPrimeLit, tVar]

/-- `qPrimeLit` on positive extension literal `+q_j`. -/
@[simp] theorem qPrimeLit_extVar_true (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (j : Fin extPolys.length) :
    qPrimeLit R extPolys ⟨extVar extPolys j, true⟩ = [extPolys[j.val]] := by
  dsimp only [qPrimeLit, extVar]
  have h1 : ¬ n + 1 + j.val < n := by omega
  have h2 : n + 1 + j.val ≠ n := by omega
  have h3 : n + 1 + j.val - (n + 1) < extPolys.length := by have := j.isLt; omega
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  simp [show n + 1 + j.val - (n + 1) = j.val by omega]

/-- `qPrimeLit` on negative extension literal `¬q_j`. -/
@[simp] theorem qPrimeLit_extVar_false (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (j : Fin extPolys.length) :
    qPrimeLit R extPolys ⟨extVar extPolys j, false⟩ = ringDisjNeZero R extPolys[j.val] := by
  dsimp only [qPrimeLit, extVar]
  have h1 : ¬ n + 1 + j.val < n := by omega
  have h2 : n + 1 + j.val ≠ n := by omega
  have h3 : n + 1 + j.val - (n + 1) < extPolys.length := by have := j.isLt; omega
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  simp [show n + 1 + j.val - (n + 1) = j.val by omega]

/-- Under `[Nontrivial R]`, `2 ≤ Nat.card R`. -/
theorem two_le_nat_card (R : Type) [Finite R] [Nontrivial R] : 2 ≤ Nat.card R := by
  have _instF : Fintype R := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

/-- Length of `qPrimeLit R extPolys u` is always at most `Nat.card R - 1` under `[Nontrivial R]`. -/
theorem qPrimeLit_length_le (R : Type) [CommRing R] [Finite R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (u : Lit (extVarCount n extPolys)) :
    (qPrimeLit R extPolys u).length ≤ Nat.card R - 1 := by
  have h2 : 2 ≤ Nat.card R := two_le_nat_card R
  dsimp only [qPrimeLit]; split_ifs <;> simp [ringDisjNeZero_length] <;> omega

/-- `qPrimeLit R extPolys u` is always duplicate-free (`Nodup`). -/
theorem qPrimeLit_nodup (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (u : Lit (extVarCount n extPolys)) :
    (qPrimeLit R extPolys u).Nodup := by
  dsimp only [qPrimeLit]
  split_ifs
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_nil
  · exact List.nodup_singleton _
  · exact ringDisjNeZero_nodup R _
  · exact List.nodup_nil

/-- Every polynomial in `qPrimeLit R extPolys u` has degree `≤ d` when `1 ≤ d` and `extPolys`
elements have degree `≤ d` (`[KHANIKI22-E4]`). -/
theorem polyDeg_mem_qPrimeLit_le (R : Type) [CommRing R] [Finite R] {n d : Nat}
    (hd : 1 ≤ d) (extPolys : List (MvPolynomial (Fin n) R))
    (hdeg : ∀ p ∈ extPolys, polyDeg p ≤ d) (u : Lit (extVarCount n extPolys))
    {f : MvPolynomial (Fin n) R} (hf : f ∈ qPrimeLit R extPolys u) : polyDeg f ≤ d := by
  dsimp only [qPrimeLit] at hf
  split_ifs at hf with h1 h2 hs h3 hs3
  · rw [List.mem_singleton.mp hf]; exact le_trans (polyDeg_resPCLitPoly_le R _) hd
  · rw [List.mem_singleton.mp hf]; simp [polyDeg]
  · cases hf
  · rw [List.mem_singleton.mp hf]; exact hdeg _ (List.getElem_mem h3)
  · exact le_trans (polyDeg_mem_ringDisjNeZero_le R _ f hf) (hdeg _ (List.getElem_mem h3))
  · cases hf

/-- Nonzero constant `MvPolynomial.C c` (`c ≠ 0`) never appears in `qPrimeLit R extPolys u`
when `extPolys` excludes Boolean/constant literals. -/
theorem not_C_mem_qPrimeLit (R : Type) [CommRing R] [Finite R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (u : Lit (extVarCount n extPolys)) {c : R} (hc : c ≠ 0) :
    MvPolynomial.C c ∉ qPrimeLit R extPolys u := by
  intro hm; dsimp only [qPrimeLit] at hm
  split_ifs at hm with h1 h2 hs h3 hs3
  · rw [List.mem_singleton] at hm
    rcases hs_eq : u.sign with _ | _ <;> simp only [resPCLitPoly, hs_eq, Bool.false_eq_true, ↓reduceIte] at hm
    · exact X_ne_C _ c hm.symm
    · exact X_sub_one_ne_C _ c hm.symm
  · rw [List.mem_singleton] at hm
    have he := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) hm
    simp only [MvPolynomial.eval_C, map_zero] at he; exact hc he
  · cases hm
  · rw [List.mem_singleton] at hm; exact hnb _ (List.getElem_mem h3) (Or.inr (Or.inl ⟨c, hm.symm⟩))
  · obtain ⟨a, _, ha_eq⟩ := (mem_ringDisjNeZero_iff R _ _).mp hm
    have hpC : extPolys[u.var.val - (n + 1)]'h3 = MvPolynomial.C (c + a) := by
      calc extPolys[u.var.val - (n + 1)]'h3
          = (extPolys[u.var.val - (n + 1)]'h3 - MvPolynomial.C a) + MvPolynomial.C a := (sub_add_cancel _ _).symm
        _ = MvPolynomial.C c + MvPolynomial.C a := by rw [← ha_eq]
        _ = MvPolynomial.C (c + a) := (map_add _ _ _).symm
    exact hnb _ (List.getElem_mem h3) (Or.inr (Or.inl ⟨c + a, hpC⟩))
  · cases hm

/-- Khaniki's clause pullback `Q'(C) := (dedupLits C).flatMap qPrimeLit`. -/
noncomputable def qPrimeClause (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys)) : ResPCClause R n :=
  (dedupLits C).flatMap (qPrimeLit R extPolys)

/-- `qPrimeClause R extPolys [] = []`. -/
@[simp] theorem qPrimeClause_nil (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) : qPrimeClause R extPolys [] = [] := rfl

/-- Membership characterization for `qPrimeClause R extPolys C`. -/
theorem mem_qPrimeClause_iff (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys))
    (f : MvPolynomial (Fin n) R) : f ∈ qPrimeClause R extPolys C ↔ ∃ u ∈ C, f ∈ qPrimeLit R extPolys u := by
  dsimp only [qPrimeClause]; rw [List.mem_flatMap]
  exact ⟨fun ⟨u, hu, hf⟩ => ⟨u, mem_dedupLits.mp hu, hf⟩,
    fun ⟨u, hu, hf⟩ => ⟨u, mem_dedupLits.mpr hu, hf⟩⟩

/-- Every polynomial in `qPrimeClause R extPolys C` has degree at most `d`. -/
theorem polyDeg_mem_qPrimeClause_le (R : Type) [CommRing R] [Finite R] {n d : Nat}
    (hd : 1 ≤ d) (extPolys : List (MvPolynomial (Fin n) R))
    (hdeg : ∀ p ∈ extPolys, polyDeg p ≤ d) (C : Clause (extVarCount n extPolys))
    {f : MvPolynomial (Fin n) R} (hf : f ∈ qPrimeClause R extPolys C) :
    polyDeg f ≤ d := by
  obtain ⟨u, _, hu⟩ := (mem_qPrimeClause_iff R extPolys C f).mp hf
  exact polyDeg_mem_qPrimeLit_le R hd extPolys hdeg u hu

/-- Nonzero constant `MvPolynomial.C c` (`c ≠ 0`) never appears in `qPrimeClause R extPolys C`. -/
theorem not_C_mem_qPrimeClause (R : Type) [CommRing R] [Finite R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p) (C : Clause (extVarCount n extPolys))
    {c : R} (hc : c ≠ 0) :
    MvPolynomial.C c ∉ qPrimeClause R extPolys C := by
  intro hm
  obtain ⟨u, _, hu⟩ := (mem_qPrimeClause_iff R extPolys C _).mp hm
  exact not_C_mem_qPrimeLit R extPolys hnb u hc hu

/-- Multiplicity cap `extCap`: `0` outside `qPrimeClause C`, `2` for positive extension
variables `+q_j ∈ C`, and `1` otherwise. -/
noncomputable def extCap (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys))
    (x : MvPolynomial (Fin n) R) : Nat :=
  if x ∈ qPrimeClause R extPolys C then
    if ∃ j : Fin extPolys.length, ⟨extVar extPolys j, true⟩ ∈ C ∧ extPolys[j.val] = x
    then 2 else 1
  else 0

/-- `extCap` is monotone under clause inclusion `C₁ ⊆ C₂`. -/
theorem extCap_mono_subset (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) {C₁ C₂ : Clause (extVarCount n extPolys)}
    (hsub : ∀ u ∈ C₁, u ∈ C₂) (x : MvPolynomial (Fin n) R) :
    extCap R extPolys C₁ x ≤ extCap R extPolys C₂ x := by
  dsimp only [extCap]
  by_cases hm1 : x ∈ qPrimeClause R extPolys C₁
  · have hm2 : x ∈ qPrimeClause R extPolys C₂ := by
      obtain ⟨u, hu1, hu2⟩ := (mem_qPrimeClause_iff R extPolys C₁ x).mp hm1
      exact (mem_qPrimeClause_iff R extPolys C₂ x).mpr ⟨u, hsub u hu1, hu2⟩
    simp only [hm1, hm2, ↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨j, hj1, hj2⟩ := h1; exact h2 ⟨j, hsub _ hj1, hj2⟩
    · omega
    · exact le_rfl
  · simp only [hm1, ↓reduceIte]
    exact Nat.zero_le _

-- Helper expanding each literal for multiplicity counting (at most `Nat.card R` entries per literal).
private noncomputable def qPrimeLitDoubleExt (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (u : Lit (extVarCount n extPolys)) :
    ResPCClause R n :=
  if h : u.var.val > n ∧ u.sign = true ∧ u.var.val - (n + 1) < extPolys.length then
    let p := extPolys[u.var.val - (n + 1)]'h.2.2
    [p, p]
  else qPrimeLit R extPolys u

private theorem qPrimeLitDoubleExt_length_le (R : Type) [CommRing R] [Finite R] [Nontrivial R]
    {n : Nat} (extPolys : List (MvPolynomial (Fin n) R)) (u : Lit (extVarCount n extPolys)) :
    (qPrimeLitDoubleExt R extPolys u).length ≤ Nat.card R := by
  have h2 : 2 ≤ Nat.card R := two_le_nat_card R
  dsimp only [qPrimeLitDoubleExt]
  split_ifs
  · simp; omega
  · exact le_trans (qPrimeLit_length_le R extPolys u) (by omega)

-- Multiplicity upper bound witness `U` for `extCap R extPolys C`.
private theorem extCap_doubleExt_witness (R : Type) [CommRing R] [Finite R] [Nontrivial R]
    {n : Nat} (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys)) :
    ∃ U : ResPCClause R n,
      U.length ≤ Nat.card R * clauseWidth C ∧ ∀ x, extCap R extPolys C x ≤ U.count x := by
  let U := (dedupLits C).flatMap (qPrimeLitDoubleExt R extPolys)
  refine ⟨U, ?_, fun x => ?_⟩
  · dsimp only [U, clauseWidth]; rw [List.length_flatMap, Nat.mul_comm]
    calc ((dedupLits C).map fun u => (qPrimeLitDoubleExt R extPolys u).length).sum
        ≤ ((dedupLits C).map fun _ => Nat.card R).sum := by
          induction (dedupLits C) with
          | nil => simp
          | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (qPrimeLitDoubleExt_length_le R extPolys a) ih
      _ = (dedupLits C).length * Nat.card R := by simp
  · dsimp only [extCap]
    split_ifs with hm hm_ext
    · obtain ⟨j, hj1, hj2⟩ := hm_ext
      let u : Lit (extVarCount n extPolys) := ⟨extVar extPolys j, true⟩
      have hgt : u.var.val > n ∧ u.sign = true ∧ u.var.val - (n + 1) < extPolys.length :=
        ⟨by dsimp only [u, extVar]; omega, rfl, by dsimp only [u, extVar]; have := j.isLt; omega⟩
      have hsub : qPrimeLitDoubleExt R extPolys u = [x, x] := by
        dsimp only [qPrimeLitDoubleExt]; simp only [hgt]
        have heq : u.var.val - (n + 1) = j.val := by dsimp only [u, extVar]; omega
        simp [heq, hj2]
      have hcnt2 : (qPrimeLitDoubleExt R extPolys u).count x = 2 := by rw [hsub]; simp
      have hflat : ∀ ls : List (Lit (extVarCount n extPolys)), u ∈ ls →
          (qPrimeLitDoubleExt R extPolys u).count x ≤ (ls.flatMap (qPrimeLitDoubleExt R extPolys)).count x := by
        intro ls huls; induction ls with
        | nil => cases huls
        | cons a as ih =>
            rw [List.flatMap_cons, List.count_append]
            exact (List.mem_cons.mp huls).elim (fun e => e ▸ Nat.le_add_right _ _)
              (fun htail => le_trans (ih htail) (Nat.le_add_left _ _))
      exact hcnt2 ▸ hflat (dedupLits C) (mem_dedupLits.mpr hj1)
    · obtain ⟨u, hu1, hu2⟩ := (mem_qPrimeClause_iff R extPolys C x).mp hm
      have hx_sub : x ∈ qPrimeLitDoubleExt R extPolys u := by
        dsimp only [qPrimeLitDoubleExt]
        split_ifs with hgt
        · have hj_lt : u.var.val - (n + 1) < extPolys.length := hgt.2.2
          have hq := qPrimeLit_extVar_true R extPolys ⟨u.var.val - (n + 1), hj_lt⟩
          have hu_eq : (⟨extVar extPolys ⟨u.var.val - (n + 1), hj_lt⟩, true⟩ :
              Lit (extVarCount n extPolys)) = u := by
            rcases u with ⟨⟨uv, huv⟩, us⟩; dsimp only at hgt
            simp only [extVar, Lit.mk.injEq, Fin.mk.injEq]; exact ⟨by omega, hgt.2.1.symm⟩
          rw [hu_eq] at hq; rw [hq, List.mem_singleton] at hu2; rw [hu2]; exact List.mem_cons_self
        · exact hu2
      exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨u, mem_dedupLits.mpr hu1, hx_sub⟩)
    · exact Nat.zero_le _

-- Multiplicity bound allowing additional tracked items `extra`.
private theorem length_le_of_count_le_extCap_plus (R : Type) [CommRing R] [Finite R] [Nontrivial R]
    {n : Nat} (extPolys : List (MvPolynomial (Fin n) R))
    (C : Clause (extVarCount n extPolys)) (xs extra : ResPCClause R n)
    (hcnt : ∀ x, xs.count x ≤ extCap R extPolys C x + extra.count x) :
    xs.length ≤ Nat.card R * clauseWidth C + extra.length := by
  obtain ⟨U, hU_len, hU_cnt⟩ := extCap_doubleExt_witness R extPolys C
  refine le_trans (ResPCRingSystemCore.length_le_of_count_le xs (U ++ extra) fun x => ?_) ?_
  · rw [List.count_append]; exact le_trans (hcnt x) (Nat.add_le_add_right (hU_cnt x) _)
  · rw [List.length_append]; exact Nat.add_le_add_right hU_len _

/-- Any list `xs` bounded elementwise by `extCap R extPolys C` has length at most
`Nat.card R * clauseWidth C`. -/
theorem length_le_of_count_le_extCap (R : Type) [CommRing R] [Finite R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys))
    (xs : ResPCClause R n) (hcnt : ∀ x, xs.count x ≤ extCap R extPolys C x) :
    xs.length ≤ Nat.card R * clauseWidth C := by
  simpa using length_le_of_count_le_extCap_plus R extPolys C xs [] (fun x => by simpa using hcnt x)

/-- Predicate characterizing every clause in `Ex(π) ∪ F` (original CNF clauses, `[t]`,
`[x_i, ¬x_i]`, `lincomb`, and `mulVar` clauses with degree bounds). -/
def isExtOrOrigClause (R : Type) [CommRing R] {n : Nat} (d : Nat)
    (extPolys : List (MvPolynomial (Fin n) R)) (cnf : CNF n)
    (c : Clause (extVarCount n extPolys)) : Prop :=
  c ∈ liftOrigCNF extPolys cnf ∨
  c = extUnitT R extPolys ∨
  (∃ i : Fin n, c = [⟨origVar extPolys i, true⟩, ⟨origVar extPolys i, false⟩]) ∨
  (∃ (a b : R) (f g : MvPolynomial (Fin n) R),
    polyDeg f ≤ d ∧ polyDeg g ≤ d ∧ polyDeg (a • f + b • g) ≤ d ∧
    (∀ p, (p = f ∨ p = g ∨ p = a • f + b • g) → ¬ isBoolOrConstLit R p → p ∈ extPolys) ∧
    c = [flipLit (qLit R extPolys f), flipLit (qLit R extPolys g),
      qLit R extPolys (a • f + b • g)]) ∨
  (∃ (v : Fin n) (f : MvPolynomial (Fin n) R),
    polyDeg f ≤ d ∧ polyDeg (MvPolynomial.X v * f) ≤ d ∧
    (∀ p, (p = f ∨ p = MvPolynomial.X v * f) → ¬ isBoolOrConstLit R p → p ∈ extPolys) ∧
    c = [flipLit (qLit R extPolys f), qLit R extPolys (MvPolynomial.X v * f)])

-- Helper: every clause of `extCNF_tree` satisfies `isExtOrOrigClause`.
private theorem mem_extCNF_tree_isExtOrOrig {R : Type} [CommRing R] {n d : Nat}
    {cnf : CNF n} (extPolys : List (MvPolynomial (Fin n) R)) :
    ∀ (t : TreeResPCTree R n), t.isValid (cnfToResPC R cnf) d = true →
      (∀ p ∈ treeRawExtPolys t, ¬ isBoolOrConstLit R p → p ∈ extPolys) →
      ∀ c ∈ extCNF_tree R extPolys t, isExtOrOrigClause R d extPolys cnf c
  | .axiomLeaf _, _, _, c, hc | .zeroAxLeaf, _, _, c, hc =>
      Or.inr (Or.inl (by simpa [extCNF_tree] using hc))
  | .boolAxLeaf i, _, _, c, hc => by
      simp only [extCNF_tree, List.mem_cons, List.not_mem_nil, or_false] at hc
      exact hc.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl ⟨i, h⟩)))
  | .weaken _ sub, hv, hsub, c, hc => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      exact mem_extCNF_tree_isExtOrOrig extPolys sub hv.1 hsub c hc
  | .simplify _ sub, hv, hsub, c, hc | .contractBool _ sub, hv, hsub, c, hc => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      exact mem_extCNF_tree_isExtOrOrig extPolys sub hv.1.1 hsub c hc
  | .mulVar v f sub, hv, hsub, c, hc => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hsv, hf⟩, hdeg⟩ := hv
      dsimp only [extCNF_tree] at hc; rw [List.mem_append] at hc
      rcases hc with hloc | hsub_c
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        exact hloc.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inr (Or.inr
          ⟨v, f, TreeResPCTree.rootClause_deg_le sub hsv f hf, hdeg, fun p hp hnb =>
            hsub p (by dsimp only [treeRawExtPolys]; rcases hp with rfl | rfl <;> simp) hnb, h⟩)))
      · exact mem_extCNF_tree_isExtOrOrig extPolys sub hsv (fun p hp =>
          hsub p (by dsimp only [treeRawExtPolys]; exact List.mem_append_left _ hp)) c hsub_c
  | .lincomb a b f g l r, hv, hsub, c, hc => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hlv, hrv⟩, hf⟩, hg⟩, hdeg⟩ := hv
      dsimp only [extCNF_tree] at hc; rw [List.mem_append, List.mem_append] at hc
      rcases hc with (hloc | hL) | hR
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        exact hloc.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, b, f, g, TreeResPCTree.rootClause_deg_le l hlv f hf,
            TreeResPCTree.rootClause_deg_le r hrv g hg, hdeg, fun p hp hnb =>
            hsub p (by dsimp only [treeRawExtPolys]; rcases hp with rfl | rfl | rfl <;> simp) hnb, h⟩)))
      · exact mem_extCNF_tree_isExtOrOrig extPolys l hlv (fun p hp =>
          hsub p (by dsimp only [treeRawExtPolys]; simp [hp])) c hL
      · exact mem_extCNF_tree_isExtOrOrig extPolys r hrv (fun p hp =>
          hsub p (by dsimp only [treeRawExtPolys]; simp [hp])) c hR

/-- Every clause in `extCNF_tree R (treeExtPolys t.tree) t.tree ++ liftOrigCNF ... cnf` satisfies
`isExtOrOrigClause`. -/
theorem extCNF_tree_union_isExtOrOrig {R : Type} [CommRing R] {n d : Nat} {cnf : CNF n}
    (t : TreeResPCProof R d (cnfToResPC R cnf)) :
    let extPolys := treeExtPolys t.tree
    ∀ c ∈ extCNF_tree R extPolys t.tree ++ liftOrigCNF extPolys cnf,
      isExtOrOrigClause R d extPolys cnf c := by
  intro extPolys c hc
  exact (List.mem_append.mp hc).elim
    (fun he => mem_extCNF_tree_isExtOrOrig extPolys t.tree t.valid
      (fun p hp hnb => mem_dedupPolyList.mpr (mem_filterNonBool.mpr ⟨hp, hnb⟩)) c he) Or.inl

-- Helper: every clause of `extCNF_dag` satisfies `isExtOrOrigClause`.
private theorem mem_steps_extClauses_isExtOrOrig {R : Type} [CommRing R] {n d : Nat}
    {cnf : CNF n} (extPolys : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (DAGResPCStep R n)) (acc : List (ResPCClause R n)),
      (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d) →
      dagResPCStepsValid (cnfToResPC R cnf) d acc steps = true →
      (∀ p ∈ steps.flatMap stepRawExtPolys, ¬ isBoolOrConstLit R p → p ∈ extPolys) →
      ∀ c ∈ steps.flatMap (stepExtClauses R extPolys), isExtOrOrigClause R d extPolys cnf c
  | [], _, _, _, _, _, hc => by cases hc
  | s :: ss, acc, hacc, hv, hsub, c, hc => by
      simp only [dagResPCStepsValid, Bool.and_eq_true] at hv
      rw [List.flatMap_cons, List.mem_append] at hc
      rcases hc with hsc | hssc
      · cases s with
        | boolAx i => simp only [stepExtClauses, List.mem_singleton] at hsc; exact Or.inr (Or.inr (Or.inl ⟨i, hsc⟩))
        | lincomb a b i₁ i₂ f g =>
            simp only [stepExtClauses, List.mem_singleton] at hsc
            have hst := hv.1; simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hst
            obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hf⟩, hg⟩, hdeg⟩ := hst
            have hm1 : acc.getD i₁ [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
              exact List.getElem_mem hi₁
            have hm2 : acc.getD i₂ [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
              exact List.getElem_mem hi₂
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, f, g, hacc _ hm1 f hf, hacc _ hm2 g hg, hdeg,
              fun p hp hnb => hsub p (by
                rw [List.flatMap_cons, List.mem_append]
                exact Or.inl (by rcases hp with rfl | rfl | rfl <;> simp [stepRawExtPolys])) hnb, hsc⟩)))
        | mulVar v idx f =>
            simp only [stepExtClauses, List.mem_singleton] at hsc
            have hst := hv.1; simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hst
            obtain ⟨⟨hidx, hf⟩, hdeg⟩ := hst
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact List.getElem_mem hidx
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, f, hacc _ hm f hf, hdeg,
              fun p hp hnb => hsub p (by
                rw [List.flatMap_cons, List.mem_append]
                exact Or.inl (by rcases hp with rfl | rfl <;> simp [stepRawExtPolys])) hnb, hsc⟩)))
        | axiomClause _ | zeroAx | weaken _ _ | simplify _ _ | contractBool _ _ => cases hsc
      · refine mem_steps_extClauses_isExtOrOrig extPolys ss (acc ++ [dagResPCStepClause acc s]) ?_ hv.2
          (fun p hp => hsub p (by rw [List.flatMap_cons]; exact List.mem_append_right _ hp)) c hssc
        simpa [dagResPCLinesAux] using
          dagResPCLines_deg_le (axioms := cnfToResPC R cnf) [s] acc hacc (by simp [dagResPCStepsValid, hv.1])

/-- Every clause in `extCNF_dag R (dagExtPolys π.steps) π.steps ++ liftOrigCNF ... cnf` satisfies
`isExtOrOrigClause`. -/
theorem extCNF_dag_union_isExtOrOrig {R : Type} [CommRing R] {n d : Nat} {cnf : CNF n}
    (π : DAGResPCProof R d (cnfToResPC R cnf)) :
    let extPolys := dagExtPolys π.steps
    ∀ c ∈ extCNF_dag R extPolys π.steps ++ liftOrigCNF extPolys cnf,
      isExtOrOrigClause R d extPolys cnf c := by
  intro extPolys c hc
  rcases List.mem_append.mp hc with he | ho
  · rcases List.mem_cons.mp he with rfl | hrest
    · exact Or.inr (Or.inl rfl)
    · exact mem_steps_extClauses_isExtOrOrig extPolys π.steps [] (fun _ h => False.elim (by cases h))
        π.valid (fun p hp hnb => mem_dedupPolyList.mpr (mem_filterNonBool.mpr ⟨hp, hnb⟩)) c hrest
  · exact Or.inl ho

-- Contract duplicate Boolean/constant literals down to a `Nodup` clause.
private noncomputable def dedupBoolClauseTree {R : Type} [CommRing R] {n : Nat} :
    Nat → TreeResPCTree R n → TreeResPCTree R n
  | 0, t => t
  | fuel + 1, t =>
      match t.rootClause.find? (fun p => decide (isBoolOrConstLit R p ∧ 2 ≤ t.rootClause.count p)) with
      | none => t
      | some p => dedupBoolClauseTree fuel (.contractBool p t)

private theorem dedupBoolClauseTree_spec {R : Type} [CommRing R] {n d : Nat}
    (axioms : List (ResPCClause R n)) (wBound : Nat) :
    ∀ (fuel : Nat) (t : TreeResPCTree R n),
      t.rootClause.length ≤ fuel → t.isValid axioms d = true → t.width ≤ wBound →
      (∀ p ∈ t.rootClause, isBoolOrConstLit R p) →
      (dedupBoolClauseTree fuel t).isValid axioms d = true ∧
      (dedupBoolClauseTree fuel t).width ≤ wBound ∧
      (dedupBoolClauseTree fuel t).rootClause.Nodup ∧
      ∀ p, p ∈ (dedupBoolClauseTree fuel t).rootClause → p ∈ t.rootClause
  | 0, t, hlen, hv, hw, _ => by
      have hnil : t.rootClause = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact ⟨hv, hw, by dsimp only [dedupBoolClauseTree]; rw [hnil]; exact List.nodup_nil, fun _ hp => hp⟩
  | fuel + 1, t, hlen, hv, hw, hbool => by
      dsimp only [dedupBoolClauseTree]
      cases hfind : t.rootClause.find?
          (fun p => decide (isBoolOrConstLit R p ∧ 2 ≤ t.rootClause.count p)) with
      | none =>
          have hnd : t.rootClause.Nodup := by
            rw [List.nodup_iff_count_le_one]; intro p
            by_cases hp : p ∈ t.rootClause
            · have hf := List.find?_eq_none.mp hfind p hp
              simp only [decide_eq_true_eq, not_and, not_le] at hf
              have := hf (hbool p hp); omega
            · rw [List.count_eq_zero.mpr hp]; exact Nat.zero_le 1
          exact ⟨hv, hw, hnd, fun _ hp => hp⟩
      | some p =>
          have hp_spec := List.find?_some hfind
          have hp_mem := List.mem_of_find?_eq_some hfind
          simp only [decide_eq_true_eq] at hp_spec
          have hv1 : (TreeResPCTree.contractBool p t).isValid axioms d = true := by
            simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hv, hp_spec.1⟩, hp_spec.2⟩
          have hlen_er : (t.rootClause.erase p).length ≤ fuel := by
            rw [List.length_erase_of_mem hp_mem]; have := List.length_pos_of_mem hp_mem; omega
          have hw1 : (TreeResPCTree.contractBool p t).width ≤ wBound := by
            dsimp only [TreeResPCTree.width, TreeResPCTree.rootClause]
            exact max_le (le_trans List.length_erase_le (le_trans t.rootClause_length_le_width hw)) hw
          obtain ⟨ihv, ihw, ihnd, ihsub⟩ := dedupBoolClauseTree_spec axioms wBound fuel (.contractBool p t)
            hlen_er hv1 hw1 fun q hq => hbool q (List.mem_of_mem_erase hq)
          exact ⟨ihv, ihw, ihnd, fun q hq => List.mem_of_mem_erase (ihsub q hq)⟩

-- Derive `[p] ∪ Q'(flipLit (qLit p))` as a `Nodup` `TreeResPCTree` of width `≤ Nat.card R + 1`.
private theorem deriveNegLitAndPolyTree_exists (R : Type) [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (p : MvPolynomial (Fin n) R) (hp_deg : polyDeg p ≤ d)
    (hp_ext : ¬ isBoolOrConstLit R p → p ∈ extPolys) :
    ∃ tP : TreeResPCTree R n,
      tP.isValid (cnfToResPC R cnf) d = true ∧ tP.width ≤ Nat.card R + 1 ∧
      tP.rootClause.Nodup ∧ p ∈ tP.rootClause ∧
      (∀ q ∈ tP.rootClause.erase p, q ∈ qPrimeLit R extPolys (flipLit (qLit R extPolys p))) ∧
      (tP.rootClause.erase p).length ≤ Nat.card R - 1 := by
  have h2 : 2 ≤ Nat.card R := two_le_nat_card R
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨.zeroAxLeaf, rfl, by dsimp [TreeResPCTree.width]; omega, List.nodup_singleton _,
      List.mem_singleton.mpr rfl, fun _ h => by simp [TreeResPCTree.rootClause] at h,
      by simp [TreeResPCTree.rootClause]⟩
  · by_cases hC : ∃ c : R, p = MvPolynomial.C c
    · obtain ⟨c, rfl⟩ := hC
      have hc0 : c ≠ 0 := fun h0 => hp0 (by rw [h0, map_zero])
      have h0ne : (0 : MvPolynomial (Fin n) R) ≠ MvPolynomial.C c := fun h => hp0 h.symm
      have her : (([0] : ResPCClause R n) ++ [MvPolynomial.C c]).erase (MvPolynomial.C c) = [0] := by
        rw [List.cons_append, List.nil_append, List.erase_cons]; simp [h0ne]
      refine ⟨.weaken [(MvPolynomial.C c : MvPolynomial (Fin n) R)] .zeroAxLeaf,
        by simp [TreeResPCTree.isValid, polyDeg],
        by dsimp [TreeResPCTree.width, TreeResPCTree.rootClause]; simp; omega,
        by dsimp [TreeResPCTree.rootClause]; simp [Ne.symm hp0],
        by dsimp [TreeResPCTree.rootClause]; simp, fun q hq => ?_, ?_⟩
      · rw [qLit_C_ne R extPolys hc0]; dsimp only [flipLit]; rw [Bool.not_false, qPrimeLit_tVar_true]
        dsimp only [TreeResPCTree.rootClause] at hq; rw [her] at hq; exact hq
      · dsimp only [TreeResPCTree.rootClause]; rw [her]; simp; omega
    · by_cases h1 : ∃ i : Fin n, p = MvPolynomial.X i - 1
      · obtain ⟨i, rfl⟩ := h1
        have hneX : (MvPolynomial.X i : MvPolynomial (Fin n) R) ≠ MvPolynomial.X i - 1 :=
          (X_sub_one_ne_X i i).symm
        have her : ([MvPolynomial.X i, MvPolynomial.X i - 1] : ResPCClause R n).erase
            (MvPolynomial.X i - 1) = [MvPolynomial.X i] := by
          rw [List.erase_cons]; simp [hneX]
        refine ⟨.boolAxLeaf i, by simp [TreeResPCTree.isValid, hd],
          by dsimp [TreeResPCTree.width]; omega,
          by dsimp [TreeResPCTree.rootClause]; simp [hneX],
          by dsimp [TreeResPCTree.rootClause]; simp, fun q hq => ?_, ?_⟩
        · rw [qLit_X_sub_one]
          change q ∈ qPrimeLit R extPolys (origLit extPolys ⟨i, false⟩)
          rw [qPrimeLit_orig, resPCLitPoly]
          dsimp only [TreeResPCTree.rootClause] at hq; rw [her] at hq; simpa using hq
        · dsimp only [TreeResPCTree.rootClause]; rw [her]; simp; omega
      · by_cases h0 : ∃ i : Fin n, p = MvPolynomial.X i
        · obtain ⟨i, rfl⟩ := h0
          refine ⟨.boolAxLeaf i, by simp [TreeResPCTree.isValid, hd],
            by dsimp [TreeResPCTree.width]; omega,
            by dsimp [TreeResPCTree.rootClause]; simp [(X_sub_one_ne_X i i).symm],
            by dsimp [TreeResPCTree.rootClause]; simp, fun q hq => ?_, ?_⟩
          · rw [qLit_X]
            change q ∈ qPrimeLit R extPolys (origLit extPolys ⟨i, true⟩)
            rw [qPrimeLit_orig, resPCLitPoly]
            dsimp only [TreeResPCTree.rootClause] at hq
            rw [List.erase_cons_head] at hq
            simpa using hq
          · dsimp only [TreeResPCTree.rootClause]; rw [List.erase_cons_head]; simp; omega
        · obtain ⟨hv, hperm, hw⟩ := polyRingDisjTree_spec (R := R) hd (cnfToResPC R cnf) p hp_deg
          have her_perm : List.Perm ((polyRingDisjTree p).rootClause.erase p)
              (ringDisjNeZero R p) := by
            have h2p := (cons_ringDisjNeZero_perm R p).symm.erase p
            rw [List.erase_cons_head] at h2p
            exact (hperm.erase p).trans h2p
          refine ⟨polyRingDisjTree p, hv, hw, (hperm.nodup_iff).mpr (ringDisjClause_nodup R p),
            hperm.mem_iff.mpr ((mem_ringDisjClause_iff R p p).mpr ⟨0, by simp⟩), fun q hq => ?_,
            by rw [her_perm.length_eq, ringDisjNeZero_length]⟩
          have hnb : ¬ isBoolOrConstLit R p := by
            rintro (rfl | ⟨c, rfl⟩ | ⟨i, rfl | rfl⟩) <;>
              [exact hp0 rfl; exact hC ⟨c, rfl⟩; exact h0 ⟨i, rfl⟩; exact h1 ⟨i, rfl⟩]
          obtain ⟨j, _, hget, hql⟩ := qLit_ext R extPolys hnb (hp_ext hnb)
          rw [hql]; dsimp only [flipLit]; rw [Bool.not_true, qPrimeLit_extVar_false, hget]
          exact her_perm.mem_iff.mp hq

/-- Maximum raw clause length across a CNF formula (`0` for empty CNF). -/
def cnfMaxLen {n : Nat} (cnf : CNF n) : Nat :=
  cnf.foldl (fun m c => max m c.length) 0

-- Every clause in `cnf` has raw length at most `cnfMaxLen cnf`.
private theorem length_le_cnfMaxLen {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    c.length ≤ cnfMaxLen cnf := by
  suffices h : ∀ (cs : CNF n) (init : Nat),
      (∀ x ∈ cs, x.length ≤ cs.foldl (fun m d => max m d.length) init) ∧
      init ≤ cs.foldl (fun m d => max m d.length) init from (h cnf 0).1 c hc
  intro cs; induction cs with
  | nil => intro init; exact ⟨fun _ hx => False.elim (by cases hx), le_rfl⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init d.length)
      refine ⟨fun x hx => ?_, le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hm

-- Filtering a list where filtered elements have count `≤ 1` yields a `Nodup` list.
private theorem filter_count_le {α : Type} [DecidableEq α] (p : α → Bool) (x : α) :
    ∀ xs : List α, (xs.filter p).count x ≤ xs.count x
  | [] => le_rfl
  | y :: ys => by
      rw [List.filter_cons]; split_ifs
      · simp only [List.count_cons]; have := filter_count_le p x ys; omega
      · simp only [List.count_cons]; have := filter_count_le p x ys; omega

private theorem nodup_filter_of_count_le_one {α : Type} [DecidableEq α]
    {xs : List α} (p : α → Bool) (hle : ∀ x, p x = true → xs.count x ≤ 1) :
    (xs.filter p).Nodup := by
  rw [List.nodup_iff_count_le_one]; intro x
  by_cases hp : p x = true
  · exact le_trans (filter_count_le p x xs) (hle x hp)
  · rw [List.count_eq_zero.mpr (fun hm => hp (List.mem_filter.mp hm).2)]; exact Nat.zero_le 1

-- Erasing the trailing appended element `z` when `z ∉ xs`.
private theorem erase_append_singleton_of_notMem {α : Type} [DecidableEq α]
    {z : α} : ∀ {xs : List α}, z ∉ xs → (xs ++ [z]).erase z = xs
  | [], _ => by simp
  | x :: xs, hx => by
      have hxz : x ≠ z := fun h => hx (h ▸ List.mem_cons_self)
      have hnin : z ∉ xs := fun h => hx (List.mem_cons_of_mem x h)
      rw [List.cons_append, List.erase_cons]
      simp only [beq_false_of_ne hxz]
      exact congrArg (x :: ·) (erase_append_singleton_of_notMem hnin)

-- Lower bound `1 ≤ extCap C x` for every `x ∈ qPrimeClause C`.
private theorem one_le_extCap_of_mem {R : Type} [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys))
    {x : MvPolynomial (Fin n) R} (hx : x ∈ qPrimeClause R extPolys C) :
    1 ≤ extCap R extPolys C x := by
  dsimp only [extCap]; simp only [hx, ↓reduceIte]; split_ifs <;> omega

-- Bound counts of a `Nodup` subset of `qPrimeClause C` by `extCap C`.
private theorem nodup_count_le_extCap {R : Type} [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys))
    {xs : ResPCClause R n} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ qPrimeClause R extPolys C) :
    ∀ x, xs.count x ≤ extCap R extPolys C x := by
  intro x
  by_cases hx : x ∈ xs
  · exact le_trans (List.nodup_iff_count_le_one.mp hnd x) (one_le_extCap_of_mem extPolys C (hsub x hx))
  · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le _

-- Finalize `base ++ [h]` into a valid `TreeResPCTree` bounded by `extCap c` and width `≤ 2 * |R|`.
private theorem finalizeExtClauseTree_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (c : Clause (extVarCount n extPolys)) (base : ResPCClause R n)
    (h : MvPolynomial (Fin n) R) (tComb : TreeResPCTree R n)
    (ht_val : tComb.isValid (cnfToResPC R cnf) d = true)
    (ht_root : tComb.rootClause = base ++ [h])
    (ht_w : tComb.width ≤ 2 * Nat.card R)
    (hbase_nd : base.Nodup) (hbase_len : base.length ≤ 2 * Nat.card R - 2)
    (hbase_sub : ∀ x ∈ base, x ∈ qPrimeClause R extPolys c)
    (hqh_mem : qLit R extPolys h ∈ c)
    (hh_ext : ¬ isBoolOrConstLit R h → h ∈ extPolys) :
    ∃ t : TreeResPCTree R n,
      t.isValid (cnfToResPC R cnf) d = true ∧
      t.width ≤ 2 * Nat.card R ∧
      ∀ x, t.rootClause.count x ≤ extCap R extPolys c x := by
  have h2 : 2 ≤ Nat.card R := two_le_nat_card R
  by_cases hC : ∃ c₀ : R, c₀ ≠ 0 ∧ h = MvPolynomial.C c₀
  · obtain ⟨c₀, hc0, rfl⟩ := hC
    have hc_nin : MvPolynomial.C c₀ ∉ base := fun hm =>
      not_C_mem_qPrimeClause R extPolys hnb c hc0 (hbase_sub _ hm)
    refine ⟨.simplify c₀ tComb, ?_, ?_, ?_⟩
    · simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨ht_val, hc0⟩, ht_root ▸ List.mem_append_right _ List.mem_cons_self⟩
    · dsimp only [TreeResPCTree.width, TreeResPCTree.rootClause]
      rw [ht_root, erase_append_singleton_of_notMem hc_nin]
      exact max_le (by omega) ht_w
    · intro x
      dsimp only [TreeResPCTree.rootClause]
      rw [ht_root, erase_append_singleton_of_notMem hc_nin]
      exact nodup_count_le_extCap extPolys c hbase_nd hbase_sub x
  · by_cases hb : isBoolOrConstLit R h
    · have hq_mem : h ∈ qPrimeLit R extPolys (qLit R extPolys h) := by
        rcases hb with rfl | ⟨c₀, rfl⟩ | ⟨i, rfl | rfl⟩
        · simp [qLit_zero]
        · by_cases hc0 : c₀ = 0
          · subst hc0; simp [qLit_zero]
          · exfalso; exact hC ⟨c₀, hc0, rfl⟩
        · rw [qLit_X]
          change _ ∈ qPrimeLit R extPolys (origLit extPolys ⟨i, false⟩)
          simp [resPCLitPoly]
        · rw [qLit_X_sub_one]
          change _ ∈ qPrimeLit R extPolys (origLit extPolys ⟨i, true⟩)
          simp [resPCLitPoly]
      have h_in_qc : h ∈ qPrimeClause R extPolys c :=
        (mem_qPrimeClause_iff R extPolys c h).mpr ⟨qLit R extPolys h, hqh_mem, hq_mem⟩
      have hcap_h : 1 ≤ extCap R extPolys c h := one_le_extCap_of_mem extPolys c h_in_qc
      by_cases hcnt2 : 2 ≤ tComb.rootClause.count h
      · refine ⟨.contractBool h tComb, ?_, ?_, ?_⟩
        · simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ht_val, hb⟩, hcnt2⟩
        · dsimp only [TreeResPCTree.width, TreeResPCTree.rootClause]
          exact max_le (le_trans List.length_erase_le (le_trans tComb.rootClause_length_le_width ht_w)) ht_w
        · intro x
          dsimp only [TreeResPCTree.rootClause]
          rw [ht_root]
          by_cases hxh : x = h
          · subst hxh
            rw [List.count_erase_self, List.count_append]
            have hb1 : base.count x ≤ 1 := List.nodup_iff_count_le_one.mp hbase_nd x
            simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]
            omega
          · rw [List.count_erase_of_ne hxh, List.count_append,
              List.count_eq_zero.mpr (by simp [hxh] : x ∉ [h]), Nat.add_zero]
            exact nodup_count_le_extCap extPolys c hbase_nd hbase_sub x
      · refine ⟨tComb, ht_val, ht_w, fun x => ?_⟩
        rcases eq_or_ne x h with rfl | hxh
        · exact le_trans (by omega : tComb.rootClause.count x ≤ 1) hcap_h
        · rw [ht_root, List.count_append,
            List.count_eq_zero.mpr (by simp [hxh] : x ∉ [h]), Nat.add_zero]
          exact nodup_count_le_extCap extPolys c hbase_nd hbase_sub x
    · obtain ⟨j, _, hget, hql⟩ := qLit_ext R extPolys hb (hh_ext hb)
      have hj_mem : ⟨extVar extPolys j, true⟩ ∈ c := hql ▸ hqh_mem
      have h_in_qc : h ∈ qPrimeClause R extPolys c :=
        (mem_qPrimeClause_iff R extPolys c h).mpr
          ⟨⟨extVar extPolys j, true⟩, hj_mem, by rw [qPrimeLit_extVar_true, hget]; simp⟩
      have hcap_h : extCap R extPolys c h = 2 := by
        dsimp only [extCap]; simp only [h_in_qc, ↓reduceIte]
        have hex : ∃ j' : Fin extPolys.length,
            ⟨extVar extPolys j', true⟩ ∈ c ∧ extPolys[j'.val] = h := ⟨j, hj_mem, hget⟩
        simp [hex]
      refine ⟨tComb, ht_val, ht_w, fun x => ?_⟩
      rw [ht_root, List.count_append]
      by_cases hxh : x = h
      · subst hxh
        have hb1 : base.count x ≤ 1 := List.nodup_iff_count_le_one.mp hbase_nd x
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte, hcap_h]; omega
      · rw [List.count_eq_zero.mpr (by simp [hxh] : x ∉ [h]), Nat.add_zero]
        exact nodup_count_le_extCap extPolys c hbase_nd hbase_sub x

-- Construct a bounded-width `TreeResPCTree` for any clause `c` satisfying `isExtOrOrigClause`.
private theorem deriveExtOrOrigTree_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (c : Clause (extVarCount n extPolys))
    (hc : isExtOrOrigClause R d extPolys cnf c) :
    ∃ tE : TreeResPCTree R n,
      tE.isValid (cnfToResPC R cnf) d = true ∧
      tE.width ≤ max (Nat.card R * (clauseWidth c + 1)) (cnfMaxLen cnf) ∧
      ((∀ c₀ ∈ cnf, c₀.Nodup) → tE.width ≤ Nat.card R * (clauseWidth c + 1)) ∧
      ∀ x, tE.rootClause.count x ≤ extCap R extPolys c x := by
  have h2 : 2 ≤ Nat.card R := two_le_nat_card R
  rcases hc with ho | rfl | ⟨i, rfl⟩ | ⟨a, b, f, g, hfd, hgd, hhd, hex_p, rfl⟩ |
    ⟨v, f, hfd, hhd, hex_p, rfl⟩
  · obtain ⟨c₀, hc0, rfl⟩ := List.mem_map.mp ho
    let t0 : TreeResPCTree R n := .axiomLeaf (c₀.map (resPCLitPoly R))
    have ht0_val : t0.isValid (cnfToResPC R cnf) d = true := by
      simp only [t0, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨List.mem_map.mpr ⟨c₀, hc0, rfl⟩, fun p hp => ?_⟩
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
      exact le_trans (polyDeg_resPCLitPoly_le R l) hd
    have ht0_bool : ∀ p ∈ t0.rootClause, isBoolOrConstLit R p := by
      intro p hp
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
      rcases l with ⟨v, (_ | _)⟩
      · exact isBoolOrConstLit_X R v
      · exact isBoolOrConstLit_X_sub_one R v
    have ht0_w : t0.width ≤ max (Nat.card R * (clauseWidth (c₀.map (origLit extPolys)) + 1))
        (cnfMaxLen cnf) := by
      dsimp only [t0, TreeResPCTree.width]; rw [List.length_map]
      exact le_trans (length_le_cnfMaxLen hc0) (le_max_right _ _)
    have ht0_nd_w : (∀ c' ∈ cnf, c'.Nodup) →
        t0.width ≤ Nat.card R * (clauseWidth (c₀.map (origLit extPolys)) + 1) := by
      intro hcnd
      have hmap_nd : (c₀.map (origLit extPolys)).Nodup :=
        (hcnd c₀ hc0).map (fun _ _ h => origLit_inj.mp h)
      have hlen_le : c₀.length ≤ clauseWidth (c₀.map (origLit extPolys)) := by
        dsimp only [clauseWidth]
        have := nodup_length_le_of_subset _ (dedupLits (c₀.map (origLit extPolys))) hmap_nd
          fun u hu => mem_dedupLits.mpr hu
        simpa only [List.length_map] using this
      dsimp only [t0, TreeResPCTree.width]; rw [List.length_map]
      exact le_trans hlen_le (le_trans (Nat.le_mul_of_pos_left _ (by omega))
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    let wB := if ∀ c' ∈ cnf, c'.Nodup then Nat.card R * (clauseWidth (c₀.map (origLit extPolys)) + 1)
      else max (Nat.card R * (clauseWidth (c₀.map (origLit extPolys)) + 1)) (cnfMaxLen cnf)
    have htwB : t0.width ≤ wB := by
      dsimp only [wB]; split_ifs with h <;> [exact ht0_nd_w h; exact ht0_w]
    obtain ⟨hv, hw, hnd, hsub⟩ := dedupBoolClauseTree_spec (cnfToResPC R cnf) wB c₀.length t0
      (by dsimp only [t0, TreeResPCTree.rootClause]; rw [List.length_map]) ht0_val htwB ht0_bool
    refine ⟨dedupBoolClauseTree c₀.length t0, hv, ?_, ?_, ?_⟩
    · dsimp only [wB] at hw; split_ifs at hw <;> [exact le_trans hw (le_max_left _ _); exact hw]
    · intro hcnd; dsimp only [wB] at hw; split_ifs at hw; exact hw
    · refine nodup_count_le_extCap extPolys (c₀.map (origLit extPolys)) hnd fun x hx => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hsub x hx)
      exact (mem_qPrimeClause_iff R extPolys _ _).mpr
        ⟨origLit extPolys l, List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [qPrimeLit_orig]⟩
  · have hcw : 1 ≤ clauseWidth (extUnitT R extPolys) := by
      dsimp only [extUnitT, clauseWidth]
      exact List.length_pos_iff_exists_mem.mpr ⟨_, mem_dedupLits.mpr List.mem_cons_self⟩
    have hw_bd : 1 ≤ Nat.card R * (clauseWidth (extUnitT R extPolys) + 1) := by
      calc 1 ≤ Nat.card R * 2 := by omega
        _ ≤ Nat.card R * _ := Nat.mul_le_mul_left _ (by omega)
    refine ⟨.zeroAxLeaf, rfl, le_trans hw_bd (le_max_left _ _), fun _ => hw_bd, fun x => ?_⟩
    dsimp only [TreeResPCTree.rootClause]
    by_cases hx : x = 0
    · subst hx
      have hmem : (0 : MvPolynomial (Fin n) R) ∈ qPrimeClause R extPolys (extUnitT R extPolys) :=
        (mem_qPrimeClause_iff R extPolys _ _).mpr ⟨⟨tVar n extPolys, true⟩, List.mem_cons_self,
          by simp [qPrimeLit_tVar_true]⟩
      simpa [List.count_singleton] using one_le_extCap_of_mem extPolys (extUnitT R extPolys) hmem
    · simp [List.count_singleton, beq_false_of_ne (Ne.symm hx)]
  · have hcw2 : 1 ≤ clauseWidth ([⟨origVar extPolys i, true⟩, ⟨origVar extPolys i, false⟩] :
        Clause (extVarCount n extPolys)) := by
      dsimp only [clauseWidth]
      exact List.length_pos_iff_exists_mem.mpr ⟨_, mem_dedupLits.mpr List.mem_cons_self⟩
    have hw_bd : 2 ≤ Nat.card R * (clauseWidth ([⟨origVar extPolys i, true⟩,
        ⟨origVar extPolys i, false⟩] : Clause (extVarCount n extPolys)) + 1) := by
      calc 2 ≤ Nat.card R * 2 := by omega
        _ ≤ Nat.card R * _ := Nat.mul_le_mul_left _ (by omega)
    refine ⟨.boolAxLeaf i, by simp [TreeResPCTree.isValid, hd],
      le_trans hw_bd (le_max_left _ _), fun _ => hw_bd, ?_⟩
    refine nodup_count_le_extCap extPolys _ (by
      dsimp only [TreeResPCTree.rootClause]; simp [(X_sub_one_ne_X i i).symm]) fun x hx => ?_
    dsimp only [TreeResPCTree.rootClause] at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact (mem_qPrimeClause_iff R extPolys _ _).mpr ⟨⟨origVar extPolys i, false⟩,
        by simp, by change _ ∈ qPrimeLit R extPolys (origLit extPolys ⟨i, false⟩); simp [resPCLitPoly]⟩
    · rw [List.mem_singleton.mp hx1]
      exact (mem_qPrimeClause_iff R extPolys _ _).mpr ⟨⟨origVar extPolys i, true⟩,
        by simp, by change _ ∈ qPrimeLit R extPolys (origLit extPolys ⟨i, true⟩); simp [resPCLitPoly]⟩
  · obtain ⟨tF, hFv, hFw, hFnd, hFmem, hFq, hFlen⟩ :=
      deriveNegLitAndPolyTree_exists R hd cnf extPolys f hfd (hex_p f (Or.inl rfl))
    obtain ⟨tG, hGv, hGw, hGnd, hGmem, hGq, hGlen⟩ :=
      deriveNegLitAndPolyTree_exists R hd cnf extPolys g hgd (hex_p g (Or.inr (Or.inl rfl)))
    let tComb : TreeResPCTree R n := .lincomb a b f g tF tG
    let base := dedupMerge (tF.rootClause.erase f) (tG.rootClause.erase g)
    have hcw1 : 1 ≤ clauseWidth [flipLit (qLit R extPolys f), flipLit (qLit R extPolys g),
        qLit R extPolys (a • f + b • g)] :=
      List.length_pos_iff_exists_mem.mpr ⟨_, mem_dedupLits.mpr List.mem_cons_self⟩
    have hbase_len : base.length ≤ 2 * Nat.card R - 2 := by
      have hm := length_dedupMerge_le (tF.rootClause.erase f) (tG.rootClause.erase g)
      dsimp only [base]; omega
    have ht_w : tComb.width ≤ 2 * Nat.card R := by
      dsimp only [tComb, TreeResPCTree.width, TreeResPCTree.rootClause]
      have hl : (base ++ [a • f + b • g]).length ≤ 2 * Nat.card R := by
        rw [List.length_append, List.length_singleton]; omega
      exact max_le hl (max_le (by omega) (by omega))
    obtain ⟨tE, htE_val, htE_w, htE_cnt⟩ := finalizeExtClauseTree_exists cnf extPolys hnb _
      base (a • f + b • g) tComb
      (by simp only [tComb, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨hFv, hGv⟩, hFmem⟩, hGmem⟩, hhd⟩)
      rfl ht_w (nodup_dedupMerge (hFnd.erase f) (hGnd.erase g)) hbase_len
      (fun x hx => by
        rcases mem_dedupMerge_iff.mp hx with h1 | h2'
        · exact (mem_qPrimeClause_iff R extPolys _ _).mpr ⟨_, List.mem_cons_self, hFq x h1⟩
        · exact (mem_qPrimeClause_iff R extPolys _ _).mpr
            ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hGq x h2'⟩)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (hex_p _ (Or.inr (Or.inr rfl)))
    have hw_bd : tE.width ≤ Nat.card R * (clauseWidth [flipLit (qLit R extPolys f),
        flipLit (qLit R extPolys g), qLit R extPolys (a • f + b • g)] + 1) :=
      le_trans htE_w (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    exact ⟨tE, htE_val, le_trans hw_bd (le_max_left _ _), fun _ => hw_bd, htE_cnt⟩
  · obtain ⟨tF, hFv, hFw, hFnd, hFmem, hFq, hFlen⟩ :=
      deriveNegLitAndPolyTree_exists R hd cnf extPolys f hfd (hex_p f (Or.inl rfl))
    let tComb : TreeResPCTree R n := .mulVar v f tF
    let base := tF.rootClause.erase f
    have hcw1 : 1 ≤ clauseWidth [flipLit (qLit R extPolys f), qLit R extPolys (MvPolynomial.X v * f)] :=
      List.length_pos_iff_exists_mem.mpr ⟨_, mem_dedupLits.mpr List.mem_cons_self⟩
    have ht_w : tComb.width ≤ 2 * Nat.card R := by
      dsimp only [tComb, TreeResPCTree.width, TreeResPCTree.rootClause]
      rw [List.length_append, List.length_singleton]; exact max_le (by omega) (by omega)
    obtain ⟨tE, htE_val, htE_w, htE_cnt⟩ := finalizeExtClauseTree_exists cnf extPolys hnb _
      base (MvPolynomial.X v * f) tComb
      (by simp only [tComb, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hFv, hFmem⟩, hhd⟩)
      rfl ht_w (hFnd.erase f) (by dsimp [base]; omega)
      (fun x hx => (mem_qPrimeClause_iff R extPolys _ _).mpr ⟨_, List.mem_cons_self, hFq x hx⟩)
      (List.mem_cons_of_mem _ List.mem_cons_self) (hex_p _ (Or.inr rfl))
    have hw_bd : tE.width ≤ Nat.card R * (clauseWidth [flipLit (qLit R extPolys f),
        qLit R extPolys (MvPolynomial.X v * f)] + 1) :=
      le_trans htE_w (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    exact ⟨tE, htE_val, le_trans hw_bd (le_max_left _ _), fun _ => hw_bd, htE_cnt⟩

-- Pivot characterization for resolving on `v ≠ tVar`: `qPrimeLit ⟨v, true⟩ = [P]`,
-- `∀ q ∈ qPrimeLit ⟨v, false⟩, P - q = C c` (`c ≠ 0`), and `P ≠ C c`.
private theorem pullbackPivotSpec {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) (extPolys : List (MvPolynomial (Fin n) R))
    (hdeg : ∀ p ∈ extPolys, polyDeg p ≤ d)
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (v : Fin (extVarCount n extPolys)) (hv_ne : v ≠ tVar n extPolys) :
    ∃ P : MvPolynomial (Fin n) R,
      polyDeg P ≤ d ∧
      qPrimeLit R extPolys ⟨v, true⟩ = [P] ∧
      (∀ q ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c : R, c ≠ 0 ∧ P - q = MvPolynomial.C c) ∧
      (∀ c : R, P ≠ MvPolynomial.C c) := by
  by_cases hv1 : v.val < n
  · let i : Fin n := ⟨v.val, hv1⟩
    have hvt : (⟨v, true⟩ : Lit (extVarCount n extPolys)) = origLit extPolys ⟨i, true⟩ := by
      rcases v with ⟨vv, hvv⟩; rfl
    have hvf : (⟨v, false⟩ : Lit (extVarCount n extPolys)) = origLit extPolys ⟨i, false⟩ := by
      rcases v with ⟨vv, hvv⟩; rfl
    refine ⟨MvPolynomial.X i - 1, le_trans (polyDeg_resPCLitPoly_le R ⟨i, true⟩) hd,
      by rw [hvt, qPrimeLit_orig]; rfl, ?_, fun c => X_sub_one_ne_C i c⟩
    intro q hq
    rw [hvf, qPrimeLit_orig, resPCLitPoly, List.mem_singleton] at hq
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    rw [hq]; dsimp only [resPCLitPoly]; simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_one]; ring
  · have hv_ne_n : v.val ≠ n := fun h => hv_ne (Fin.ext h)
    have hv_lt : v.val < n + 1 + extPolys.length := v.isLt
    let j : Fin extPolys.length := ⟨v.val - (n + 1), by omega⟩
    have hv_eq : extVar extPolys j = v := Fin.ext (by dsimp only [extVar, j]; omega)
    let P := extPolys[j.val]
    refine ⟨P, hdeg P (List.getElem_mem _),
      by rw [← hv_eq, qPrimeLit_extVar_true], ?_, fun c hc => hnb P (List.getElem_mem _)
        (Or.inr (Or.inl ⟨c, hc⟩))⟩
    intro q hq
    rw [← hv_eq, qPrimeLit_extVar_false, mem_ringDisjNeZero_iff] at hq
    obtain ⟨a, ha0, rfl⟩ := hq
    exact ⟨a, ha0, by ring⟩

-- Loop invariant for eliminating negative literals `qs` against copies of `P`.
private def ChainInv (R : Type) [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C : Clause (extVarCount n extPolys))
    (P : MvPolynomial (Fin n) R) (bP : Nat) (qs D : ResPCClause R n) : Prop :=
  (∀ x, x ≠ P → x ∉ qs → D.count x ≤ extCap R extPolys C x) ∧
  D.count P ≤ bP ∧
  (∀ x ∈ qs, D.count x ≤ 1) ∧
  (∀ x ∈ qs, x ∈ D)

-- Establish `ChainInv` initially on `D_R` and collect the `todo` negative-literal list.
private theorem chainInv_init_of_R {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C C_R : Clause (extVarCount n extPolys))
    (v : Fin (extVarCount n extPolys)) (P : MvPolynomial (Fin n) R) (D_R : ResPCClause R n)
    (hPq : ∀ q ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c : R, c ≠ 0 ∧ P - q = MvPolynomial.C c)
    (hrsub : ∀ lt ∈ C_R, lt = ⟨v, false⟩ ∨ lt ∈ C)
    (hDR_cnt : ∀ x, D_R.count x ≤ extCap R extPolys C_R x) :
    let todo := D_R.filter (fun q => decide (q ∉ qPrimeClause R extPolys C))
    todo.Nodup ∧
    todo.length ≤ Nat.card R - 1 ∧
    D_R.count P ≤ extCap R extPolys C P ∧
    (∀ q ∈ todo, q ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧ q ∉ qPrimeClause R extPolys C) ∧
    ∀ bP, extCap R extPolys C P ≤ bP → ChainInv R extPolys C P bP todo D_R := by
  intro todo
  have hCR_qc : ∀ x ∈ qPrimeClause R extPolys C, extCap R extPolys C_R x ≤ extCap R extPolys C x := by
    intro x hxin
    dsimp only [extCap]
    simp only [hxin, ↓reduceIte]
    by_cases hxR : x ∈ qPrimeClause R extPolys C_R
    · simp only [hxR, ↓reduceIte]
      split_ifs with hjR hjC
      · exact le_rfl
      · exfalso; obtain ⟨j, hj1, hj2⟩ := hjR
        rcases hrsub _ hj1 with hvf | hjC' <;> [cases hvf; exact hjC ⟨j, hjC', hj2⟩]
      · omega
      · exact le_rfl
    · simp only [hxR, ↓reduceIte]; exact Nat.zero_le _
  have hP_nin_qv : P ∉ qPrimeLit R extPolys ⟨v, false⟩ := by
    intro hm
    obtain ⟨c, hc0, hpq⟩ := hPq P hm
    have hc_z : (MvPolynomial.C c : MvPolynomial (Fin n) R) = 0 := by rw [← hpq, sub_self]
    exact hc0 (MvPolynomial.C_injective (Fin n) R (by simpa using hc_z))
  have hnout : ∀ x, x ∉ qPrimeClause R extPolys C →
      D_R.count x ≤ 1 ∧ (x ∈ D_R → x ∈ qPrimeLit R extPolys ⟨v, false⟩) := by
    intro x hnin
    by_cases hxR : x ∈ D_R
    · have hpos : 0 < extCap R extPolys C_R x :=
        lt_of_lt_of_le (List.count_pos_iff.mpr hxR) (hDR_cnt x)
      have hx_qcR : x ∈ qPrimeClause R extPolys C_R := by
        by_contra hc; dsimp only [extCap] at hpos; simp [hc] at hpos
      have hx_cap1 : extCap R extPolys C_R x = 1 := by
        dsimp only [extCap]; simp only [hx_qcR, ↓reduceIte]
        split_ifs with hex
        · exfalso; obtain ⟨j, hj1, hj2⟩ := hex
          rcases hrsub _ hj1 with hvf | hjC
          · cases hvf
          · exact hnin ((mem_qPrimeClause_iff R extPolys C x).mpr
              ⟨⟨extVar extPolys j, true⟩, hjC, by rw [qPrimeLit_extVar_true, hj2]; simp⟩)
        · rfl
      refine ⟨le_trans (hDR_cnt x) (le_of_eq hx_cap1), fun _ => ?_⟩
      obtain ⟨u, hu1, hu2⟩ := (mem_qPrimeClause_iff R extPolys C_R x).mp hx_qcR
      rcases hrsub u hu1 with rfl | huC
      · exact hu2
      · exfalso; exact hnin ((mem_qPrimeClause_iff R extPolys C x).mpr ⟨u, huC, hu2⟩)
    · exact ⟨by rw [List.count_eq_zero.mpr hxR]; exact Nat.zero_le 1, fun h => absurd h hxR⟩
  have htodo_nd : todo.Nodup :=
    nodup_filter_of_count_le_one _ fun x hx => (hnout x (of_decide_eq_true hx)).1
  have htodo_sub : ∀ q ∈ todo, q ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧
      q ∉ qPrimeClause R extPolys C := fun q hq => by
    obtain ⟨hmR, hndec⟩ := List.mem_filter.mp hq
    exact ⟨(hnout q (of_decide_eq_true hndec)).2 hmR, of_decide_eq_true hndec⟩
  have htodo_len : todo.length ≤ Nat.card R - 1 :=
    le_trans (nodup_length_le_of_subset todo (qPrimeLit R extPolys ⟨v, false⟩) htodo_nd
      fun q hq => (htodo_sub q hq).1) (qPrimeLit_length_le R extPolys ⟨v, false⟩)
  have hP_le : D_R.count P ≤ extCap R extPolys C P := by
    by_cases hP_qc : P ∈ qPrimeClause R extPolys C
    · exact le_trans (hDR_cnt P) (hCR_qc P hP_qc)
    · by_cases hP_DR : P ∈ D_R
      · exfalso; exact hP_nin_qv ((hnout P hP_qc).2 hP_DR)
      · rw [List.count_eq_zero.mpr hP_DR]; exact Nat.zero_le _
  refine ⟨htodo_nd, htodo_len, hP_le, htodo_sub, fun bP hbP => ⟨?_, le_trans hP_le hbP, ?_, ?_⟩⟩
  · intro x _ hxtodo
    by_cases hxin : x ∈ qPrimeClause R extPolys C
    · exact le_trans (hDR_cnt x) (hCR_qc x hxin)
    · by_cases hxDR : x ∈ D_R
      · exfalso; exact hxtodo (List.mem_filter.mpr ⟨hxDR, decide_eq_true hxin⟩)
      · rw [List.count_eq_zero.mpr hxDR]; exact Nat.zero_le _
  · exact fun x hx => (hnout x (htodo_sub x hx).2).1
  · exact fun x hx => (List.mem_filter.mp hx).1

-- Single-step invariant & width preservation shared by `treeElimNegChain` and `dagElimNegChain`.
private theorem elimStep_preserve {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (C : Clause (extVarCount n extPolys)) (v : Fin (extVarCount n extPolys))
    (P q : MvPolynomial (Fin n) R) (qs D_A D_cur : ResPCClause R n) (c : R)
    (hPq : ∀ q' ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c' : R, c' ≠ 0 ∧ P - q' = MvPolynomial.C c')
    (hP_notC : ∀ c' : R, P ≠ MvPolynomial.C c')
    (hDA_side : ∀ x, x ≠ P → D_A.count x ≤ extCap R extPolys C x)
    (hDA_gt : extCap R extPolys C P < D_A.count P) (hDA_le2 : D_A.count P ≤ 2)
    (hc : c ≠ 0) (hpq : P - q = MvPolynomial.C c)
    (hqs_sub : ∀ x ∈ (q :: qs), x ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧ x ∉ qPrimeClause R extPolys C)
    (hqs_nd : (q :: qs).Nodup) (hqs_len : (q :: qs).length ≤ Nat.card R - 1)
    (hCur : ChainInv R extPolys C P (max (D_A.count P - 1) (extCap R extPolys C P)) (q :: qs) D_cur) :
    let D_comb := dedupMerge (D_A.erase P) (D_cur.erase q) ++ [MvPolynomial.C c]
    let D_simp := D_comb.erase (MvPolynomial.C c)
    P ∈ D_A ∧ q ∈ D_cur ∧
    (1 : R) • P + (-1 : R) • q = MvPolynomial.C c ∧
    MvPolynomial.C c ∈ D_comb ∧
    D_comb.length ≤ Nat.card R * (clauseWidth C + 1) ∧
    D_simp = dedupMerge (D_A.erase P) (D_cur.erase q) ∧
    ChainInv R extPolys C P (max (D_A.count P - 1) (extCap R extPolys C P)) qs D_simp := by
  have h2 : 2 ≤ Nat.card R := two_le_nat_card R
  obtain ⟨hCur_side, hCur_P, hCur_qs1, hCur_qsmem⟩ := hCur
  have hP_in_DA : P ∈ D_A := List.count_pos_iff.mp (by omega)
  have hq_in_Dcur : q ∈ D_cur := hCur_qsmem q List.mem_cons_self
  have hlin : (1 : R) • P + (-1 : R) • q = MvPolynomial.C c := by
    rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, hpq]
  have hC_nin_DA : MvPolynomial.C c ∉ D_A := by
    intro hm
    by_cases hC_P : MvPolynomial.C c = P
    · exact hP_notC c hC_P.symm
    · have hc0 := le_trans (List.count_pos_iff.mpr hm) (hDA_side _ hC_P)
      have hc_nin := not_C_mem_qPrimeClause R extPolys hnb C hc
      dsimp only [extCap] at hc0; simp [hc_nin] at hc0
  have hC_nin_Dcur : MvPolynomial.C c ∉ D_cur := by
    intro hm
    have hc_nin := not_C_mem_qPrimeClause R extPolys hnb C hc
    by_cases hC_P : MvPolynomial.C c = P
    · exact hP_notC c hC_P.symm
    · by_cases hC_qs : MvPolynomial.C c ∈ q :: qs
      · exact not_C_mem_qPrimeLit R extPolys hnb ⟨v, false⟩ hc (hqs_sub _ hC_qs).1
      · have hle := le_trans (List.count_pos_iff.mpr hm) (hCur_side _ hC_P hC_qs)
        dsimp only [extCap] at hle; simp [hc_nin] at hle
  have hC_nin_m : MvPolynomial.C c ∉ dedupMerge (D_A.erase P) (D_cur.erase q) := by
    rw [mem_dedupMerge_iff]
    rintro (h1 | h2')
    · exact hC_nin_DA (List.mem_of_mem_erase h1)
    · exact hC_nin_Dcur (List.mem_of_mem_erase h2')
  have hsimp_eq : (dedupMerge (D_A.erase P) (D_cur.erase q) ++ [MvPolynomial.C c]).erase
      (MvPolynomial.C c) = dedupMerge (D_A.erase P) (D_cur.erase q) :=
    erase_append_singleton_of_notMem hC_nin_m
  have h_inv : ChainInv R extPolys C P (max (D_A.count P - 1) (extCap R extPolys C P)) qs
      (dedupMerge (D_A.erase P) (D_cur.erase q)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hxP hxqs
      rw [count_dedupMerge]
      refine max_le (by rw [List.count_erase_of_ne hxP]; exact hDA_side x hxP) ?_
      by_cases hxq : x = q
      · rw [hxq, List.count_erase_self]; have h1 := hCur_qs1 q List.mem_cons_self; omega
      · rw [List.count_erase_of_ne hxq]
        exact hCur_side x hxP (fun hm =>
          (List.mem_cons.mp hm).elim (fun e => hxq e) (fun t => hxqs t))
    · rw [count_dedupMerge]
      refine max_le (by rw [List.count_erase_self]; exact le_max_left _ _) ?_
      rw [List.count_erase]; split_ifs <;> omega
    · intro x hxqs
      have hxq : x ≠ q := fun e => (List.nodup_cons.mp hqs_nd).1 (e ▸ hxqs)
      rw [count_dedupMerge]
      refine max_le ?_ (by rw [List.count_erase_of_ne hxq]; exact hCur_qs1 x (List.mem_cons_of_mem _ hxqs))
      by_cases hxP : x = P
      · rw [hxP]
        obtain ⟨c', hc', hpq'⟩ := hPq P (hqs_sub P (hxP ▸ List.mem_cons_of_mem _ hxqs)).1
        have hcz : (MvPolynomial.C c' : MvPolynomial (Fin n) R) = 0 := by rw [← hpq', sub_self]
        exact absurd (MvPolynomial.C_injective (Fin n) R (by simpa using hcz)) hc'
      · rw [List.count_erase_of_ne hxP]
        have hle := hDA_side x hxP
        have hnin := (hqs_sub x (List.mem_cons_of_mem _ hxqs)).2
        dsimp only [extCap] at hle; simp [hnin] at hle; omega
    · intro x hxqs
      have hxq : x ≠ q := fun e => (List.nodup_cons.mp hqs_nd).1 (e ▸ hxqs)
      exact mem_dedupMerge_iff.mpr (Or.inr ((List.mem_erase_of_ne hxq).mpr
        (hCur_qsmem x (List.mem_cons_of_mem _ hxqs))))
  have hcomb_len : (dedupMerge (D_A.erase P) (D_cur.erase q) ++ [MvPolynomial.C c]).length ≤
      Nat.card R * (clauseWidth C + 1) := by
    have hcnt : ∀ x, (dedupMerge (D_A.erase P) (D_cur.erase q) ++ [MvPolynomial.C c]).count x ≤
        extCap R extPolys C x + ([P] ++ qs ++ [MvPolynomial.C c]).count x := by
      intro x; rw [List.count_append]
      by_cases hxC : x = MvPolynomial.C c
      · subst hxC; rw [List.count_eq_zero.mpr hC_nin_m, zero_add]
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte, List.count_append]; omega
      · rw [List.count_eq_zero.mpr (by simp [hxC] : x ∉ [MvPolynomial.C c]), Nat.add_zero]
        by_cases hxP : x = P
        · subst hxP; have hmp := h_inv.2.1
          have hx_in_P : 1 ≤ ([x] ++ qs ++ [MvPolynomial.C c]).count x := by simp [List.count_append]
          omega
        · by_cases hxqs : x ∈ qs
          · have h1 := h_inv.2.2.1 x hxqs; have hqsp : 0 < qs.count x := List.count_pos_iff.mpr hxqs
            have hx_in_qs : 1 ≤ ([P] ++ qs ++ [MvPolynomial.C c]).count x := by
              rw [List.count_append, List.count_append]; omega
            omega
          · exact le_trans (h_inv.1 x hxP hxqs) (Nat.le_add_right _ _)
    have hle := length_le_of_count_le_extCap_plus R extPolys C
      (dedupMerge (D_A.erase P) (D_cur.erase q) ++ [MvPolynomial.C c]) ([P] ++ qs ++ [MvPolynomial.C c]) hcnt
    have hextra : ([P] ++ qs ++ [MvPolynomial.C c]).length ≤ Nat.card R := by
      simp only [List.length_append, List.length_singleton]; rw [List.length_cons] at hqs_len; omega
    rw [Nat.mul_add, Nat.mul_one]; exact le_trans hle (Nat.add_le_add_left hextra _)
  refine ⟨hP_in_DA, hq_in_Dcur, hlin, List.mem_append_right _ List.mem_cons_self, hcomb_len, hsimp_eq, ?_⟩
  rw [hsimp_eq]; exact h_inv

-- `extCap` monotonicity when resolving on `v = tVar` (right premise has only `⟨tVar, false⟩` or `∈ C`).
private theorem tVar_right_extCap_le {R : Type} [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C C_R : Clause (extVarCount n extPolys))
    (v : Fin (extVarCount n extPolys)) (hv_t : v = tVar n extPolys)
    (hr_sub : ∀ u ∈ C_R, u = ⟨v, false⟩ ∨ u ∈ C) (x : MvPolynomial (Fin n) R) :
    extCap R extPolys C_R x ≤ extCap R extPolys C x := by
  dsimp only [extCap]
  by_cases hxin : x ∈ qPrimeClause R extPolys C_R
  · obtain ⟨u, hu1, hu2⟩ := (mem_qPrimeClause_iff R extPolys C_R x).mp hxin
    have huC : u ∈ C := (hr_sub u hu1).elim
      (fun h => by rw [h, hv_t, qPrimeLit_tVar_false] at hu2; cases hu2) id
    have hC_qc : x ∈ qPrimeClause R extPolys C :=
      (mem_qPrimeClause_iff R extPolys C x).mpr ⟨u, huC, hu2⟩
    simp only [hxin, hC_qc, ↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨j, hj1, hj2⟩ := h1
      rcases hr_sub _ hj1 with hvf | hjC <;> [cases hvf; exact h2 ⟨j, hjC, hj2⟩]
    · omega
    · exact le_rfl
  · simp only [hxin, ↓reduceIte]; exact Nat.zero_le _

-- `extCap` monotonicity on non-pivot polynomials when resolving on `v ≠ tVar`.
private theorem pivot_left_extCap_le {R : Type} [CommRing R] [Finite R] {n : Nat}
    (extPolys : List (MvPolynomial (Fin n) R)) (C C_L : Clause (extVarCount n extPolys))
    (v : Fin (extVarCount n extPolys)) (P : MvPolynomial (Fin n) R)
    (hqvt : qPrimeLit R extPolys ⟨v, true⟩ = [P])
    (hl_sub : ∀ u ∈ C_L, u = ⟨v, true⟩ ∨ u ∈ C)
    {x : MvPolynomial (Fin n) R} (hxP : x ≠ P) :
    extCap R extPolys C_L x ≤ extCap R extPolys C x := by
  dsimp only [extCap]
  by_cases hxL : x ∈ qPrimeClause R extPolys C_L
  · obtain ⟨u, hu1, hu2⟩ := (mem_qPrimeClause_iff R extPolys C_L x).mp hxL
    have huC : u ∈ C := (hl_sub u hu1).elim
      (fun h => by rw [h, hqvt, List.mem_singleton] at hu2; exact absurd hu2 hxP) id
    have hxC : x ∈ qPrimeClause R extPolys C :=
      (mem_qPrimeClause_iff R extPolys C x).mpr ⟨u, huC, hu2⟩
    simp only [hxL, hxC, ↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨j, hj1, hj2⟩ := h1
      rcases hl_sub _ hj1 with hvt' | hjC
      · rw [← (by simpa using congrArg Lit.var hvt' : extVar extPolys j = v), qPrimeLit_extVar_true] at hqvt
        exact hxP (hj2.symm.trans (List.singleton_inj.mp hqvt))
      · exact h2 ⟨j, hjC, hj2⟩
    · omega
    · exact le_rfl
  · simp only [hxL, ↓reduceIte]; exact Nat.zero_le _

-- Extract bounded index and value from `xs[i]? = some c`.
private theorem getElem?_some_lt {α : Type} (xs : List α) {i : Nat} {c : α}
    (h : xs[i]? = some c) : ∃ hi : i < xs.length, xs[i]'hi = c := by
  have hi : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  have heq := List.getElem?_eq_getElem hi
  rw [h] at heq
  exact ⟨hi, Option.some.inj heq.symm⟩

-- Tree-like inner negative-literal elimination chain resolving `tA` against `qs`.
private theorem treeElimNegChain_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d wBound : Nat} (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (C : Clause (extVarCount n extPolys)) (v : Fin (extVarCount n extPolys))
    (P : MvPolynomial (Fin n) R) (tA : TreeResPCTree R n)
    (htA_val : tA.isValid (cnfToResPC R cnf) d = true) (htA_w : tA.width ≤ wBound)
    (hwB : Nat.card R * (clauseWidth C + 1) ≤ wBound)
    (hPq : ∀ q' ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c' : R, c' ≠ 0 ∧ P - q' = MvPolynomial.C c')
    (hP_notC : ∀ c' : R, P ≠ MvPolynomial.C c')
    (hDA_side : ∀ x, x ≠ P → tA.rootClause.count x ≤ extCap R extPolys C x)
    (hDA_gt : extCap R extPolys C P < tA.rootClause.count P) (hDA_le2 : tA.rootClause.count P ≤ 2) :
    ∀ (qs : ResPCClause R n) (tCur : TreeResPCTree R n),
      tCur.isValid (cnfToResPC R cnf) d = true → tCur.width ≤ wBound →
      (∀ x ∈ qs, x ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧ x ∉ qPrimeClause R extPolys C) →
      qs.Nodup → qs.length ≤ Nat.card R - 1 →
      ChainInv R extPolys C P (max (tA.rootClause.count P - 1) (extCap R extPolys C P))
        qs tCur.rootClause →
      ∃ tOut : TreeResPCTree R n,
        tOut.isValid (cnfToResPC R cnf) d = true ∧ tOut.width ≤ wBound ∧
        ChainInv R extPolys C P (max (tA.rootClause.count P - 1) (extCap R extPolys C P))
          [] tOut.rootClause
  | [], tCur, hv, hw, _, _, _, hCur => ⟨tCur, hv, hw, hCur⟩
  | q :: qs, tCur, hv, hw, hsub, hnd, hlen, hCur => by
      obtain ⟨c, hc0, hpq⟩ := hPq q (hsub q List.mem_cons_self).1
      obtain ⟨hP_in, hq_in, hlin, _, hcomb_len, _, h_inv⟩ :=
        elimStep_preserve extPolys hnb C v P q qs tA.rootClause tCur.rootClause c
          hPq hP_notC hDA_side hDA_gt hDA_le2 hc0 hpq hsub hnd hlen hCur
      let tComb : TreeResPCTree R n := .lincomb 1 (-1) P q tA tCur
      let tSimp : TreeResPCTree R n := .simplify c tComb
      have htComb_v : tComb.isValid (cnfToResPC R cnf) d = true := by
        simp only [tComb, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨htA_val, hv⟩, hP_in⟩, hq_in⟩, by rw [hlin]; simp [polyDeg]⟩
      have htComb_w : tComb.width ≤ wBound := max_le (by
        dsimp only [tComb, TreeResPCTree.rootClause]; rw [hlin]; exact le_trans hcomb_len hwB)
        (max_le htA_w hw)
      have htSimp_v : tSimp.isValid (cnfToResPC R cnf) d = true := by
        simp only [tSimp, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨htComb_v, hc0⟩, by
          dsimp only [tComb, TreeResPCTree.rootClause]; rw [hlin]; exact List.mem_append_right _ List.mem_cons_self⟩
      have htSimp_w : tSimp.width ≤ wBound :=
        max_le (le_trans List.length_erase_le (le_trans tComb.rootClause_length_le_width htComb_w)) htComb_w
      have h_inv' : ChainInv R extPolys C P
          (max (tA.rootClause.count P - 1) (extCap R extPolys C P)) qs tSimp.rootClause := by
        dsimp only [tSimp, tComb, TreeResPCTree.rootClause]; rw [hlin]; exact h_inv
      exact treeElimNegChain_exists cnf extPolys hnb C v P tA htA_val htA_w hwB hPq hP_notC
        hDA_side hDA_gt hDA_le2 qs tSimp htSimp_v htSimp_w
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnd).2
        (by rw [List.length_cons] at hlen; omega) h_inv'

-- Bounded outer loop reducing `count P` down to `extCap C P`.
private theorem treeClearP_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d wBound : Nat} (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (C : Clause (extVarCount n extPolys)) (v : Fin (extVarCount n extPolys))
    (P : MvPolynomial (Fin n) R) (tR : TreeResPCTree R n) (todo : ResPCClause R n)
    (htR_val : tR.isValid (cnfToResPC R cnf) d = true) (htR_w : tR.width ≤ wBound)
    (hwB : Nat.card R * (clauseWidth C + 1) ≤ wBound)
    (hPq : ∀ q' ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c' : R, c' ≠ 0 ∧ P - q' = MvPolynomial.C c')
    (hP_notC : ∀ c' : R, P ≠ MvPolynomial.C c')
    (htodo_nd : todo.Nodup) (htodo_len : todo.length ≤ Nat.card R - 1)
    (htodo_sub : ∀ q ∈ todo, q ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧ q ∉ qPrimeClause R extPolys C)
    (htodo_init : ∀ bP, extCap R extPolys C P ≤ bP → ChainInv R extPolys C P bP todo tR.rootClause) :
    ∀ (fuel : Nat) (tA : TreeResPCTree R n),
      tA.rootClause.count P - extCap R extPolys C P ≤ fuel →
      tA.isValid (cnfToResPC R cnf) d = true → tA.width ≤ wBound →
      (∀ x, x ≠ P → tA.rootClause.count x ≤ extCap R extPolys C x) →
      tA.rootClause.count P ≤ 2 →
      ∃ tOut : TreeResPCTree R n,
        tOut.isValid (cnfToResPC R cnf) d = true ∧ tOut.width ≤ wBound ∧
        ∀ x, tOut.rootClause.count x ≤ extCap R extPolys C x
  | fuel, tA, hfuel, htA_val, htA_w, hDA_side, hDA_le2 => by
      by_cases hgt : extCap R extPolys C P < tA.rootClause.count P
      · cases fuel with
        | zero => omega
        | succ k =>
            cases htd : todo with
            | nil =>
                have hc0 := htodo_init (extCap R extPolys C P) le_rfl; rw [htd] at hc0
                refine ⟨tR, htR_val, htR_w, fun x => ?_⟩
                by_cases hxP : x = P
                · subst hxP; exact hc0.2.1
                · exact hc0.1 x hxP (by simp)
            | cons q qs =>
                have hc0 := htodo_init (max (tA.rootClause.count P - 1) (extCap R extPolys C P))
                  (le_max_right _ _)
                rw [htd] at hc0 htodo_nd htodo_len htodo_sub
                obtain ⟨tNext, hn_val, hn_w, hn_inv⟩ := treeElimNegChain_exists cnf extPolys hnb
                  C v P tA htA_val htA_w hwB hPq hP_notC hDA_side hgt hDA_le2 (q :: qs) tR htR_val
                  htR_w htodo_sub htodo_nd htodo_len hc0
                rw [← htd] at htodo_nd htodo_len htodo_sub
                exact treeClearP_exists cnf extPolys hnb C v P tR todo htR_val htR_w hwB hPq hP_notC
                  htodo_nd htodo_len htodo_sub htodo_init k tNext
                  (by have := hn_inv.2.1; omega) hn_val hn_w
                  (fun x hxP => hn_inv.1 x hxP (by simp)) (by have := hn_inv.2.1; omega)
      · exact ⟨tA, htA_val, htA_w, fun x => by
          by_cases hxP : x = P
          · subst hxP; omega
          · exact hDA_side x hxP⟩

-- Inductive tree pullback worker parameterized by leaf width bound `wBound`.
private theorem treePullbackAux_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d w wBound : Nat} (hd : 1 ≤ d) (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (extCNF : CNF (extVarCount n extPolys))
    (hdeg : ∀ p ∈ extPolys, polyDeg p ≤ d) (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (hext : ∀ c ∈ extCNF, isExtOrOrigClause R d extPolys cnf c)
    (hwB : Nat.card R * (w + 1) ≤ wBound)
    (hleaf : ∀ c ∈ extCNF, clauseWidth c ≤ w →
      ∃ tE : TreeResPCTree R n, tE.isValid (cnfToResPC R cnf) d = true ∧ tE.width ≤ wBound ∧
        ∀ x, tE.rootClause.count x ≤ extCap R extPolys c x) :
    ∀ t : TreeResTree (extVarCount n extPolys),
      t.isValid extCNF = true → treeResWidth t ≤ w →
      ∃ tPC : TreeResPCTree R n, tPC.isValid (cnfToResPC R cnf) d = true ∧ tPC.width ≤ wBound ∧
        ∀ x, tPC.rootClause.count x ≤ extCap R extPolys t.rootClause x
  | .leaf c, hv, hw => hleaf c (of_decide_eq_true hv) (by simpa [treeResWidth] using hw)
  | .resolve v C l r, hv, hw => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hl_sub⟩, hr_sub⟩ := hv
      dsimp only [treeResWidth] at hw
      have hcw_le : clauseWidth C ≤ w := le_trans (le_max_left _ _) hw
      obtain ⟨tL, htL_v, htL_w, htL_c⟩ := treePullbackAux_exists hd cnf extPolys extCNF hdeg hnb hext
        hwB hleaf l hlv (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw))
      obtain ⟨tR, htR_v, htR_w, htR_c⟩ := treePullbackAux_exists hd cnf extPolys extCNF hdeg hnb hext
        hwB hleaf r hrv (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw))
      dsimp only [TreeResTree.rootClause]
      by_cases hvL : ⟨v, true⟩ ∈ C
      · exact ⟨tL, htL_v, htL_w, fun x => le_trans (htL_c x)
          (extCap_mono_subset R extPolys (fun u hu => (hl_sub u hu).elim (· ▸ hvL) id) x)⟩
      · by_cases hvR : ⟨v, false⟩ ∈ C
        · exact ⟨tR, htR_v, htR_w, fun x => le_trans (htR_c x)
            (extCap_mono_subset R extPolys (fun u hu => (hr_sub u hu).elim (· ▸ hvR) id) x)⟩
        · by_cases hv_t : v = tVar n extPolys
          · exact ⟨tR, htR_v, htR_w, fun x =>
              le_trans (htR_c x) (tVar_right_extCap_le extPolys C r.rootClause v hv_t hr_sub x)⟩
          · obtain ⟨P, _, hqvt, hPq, hP_notC⟩ := pullbackPivotSpec hd extPolys hdeg hnb v hv_t
            have hL_side : ∀ x, x ≠ P → tL.rootClause.count x ≤ extCap R extPolys C x :=
              fun x hxP => le_trans (htL_c x)
                (pivot_left_extCap_le extPolys C l.rootClause v P hqvt hl_sub hxP)
            have hL_le2 : tL.rootClause.count P ≤ 2 :=
              le_trans (htL_c P) (by dsimp only [extCap]; split_ifs <;> omega)
            obtain ⟨htodo_nd, htodo_len, _, htodo_sub, htodo_init⟩ := chainInv_init_of_R extPolys C
              r.rootClause v P tR.rootClause hPq (fun u hu => hr_sub u hu) htR_c
            exact treeClearP_exists cnf extPolys hnb C v P tR
              (tR.rootClause.filter (fun q => decide (q ∉ qPrimeClause R extPolys C)))
              htR_v htR_w (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcw_le)) hwB)
              hPq hP_notC htodo_nd htodo_len htodo_sub htodo_init 2 tL (by omega) htL_v htL_w
              hL_side hL_le2

-- Shared wrapper turning a leaf-bound witness into a `TreeResPCProof` via `treePullbackAux_exists`.
private theorem treePullback_build {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d wBound : Nat} (hd : 1 ≤ d) {cnf : CNF n}
    (t₀ : TreeResPCProof R d (cnfToResPC R cnf))
    (t : TreeResProof (extCNF_tree R (treeExtPolys t₀.tree) t₀.tree ++
      liftOrigCNF (treeExtPolys t₀.tree) cnf))
    (hwB : Nat.card R * (treeResWidth t.tree + 1) ≤ wBound)
    (hleaf : ∀ c ∈ extCNF_tree R (treeExtPolys t₀.tree) t₀.tree ++
        liftOrigCNF (treeExtPolys t₀.tree) cnf, clauseWidth c ≤ treeResWidth t.tree →
      ∃ tE : TreeResPCTree R n, tE.isValid (cnfToResPC R cnf) d = true ∧ tE.width ≤ wBound ∧
        ∀ x, tE.rootClause.count x ≤ extCap R (treeExtPolys t₀.tree) c x) :
    ∃ tPC : TreeResPCProof R d (cnfToResPC R cnf), tPC.width ≤ wBound := by
  let extPolys := treeExtPolys t₀.tree
  obtain ⟨tPC, hv, hw, hcnt⟩ := treePullbackAux_exists hd cnf extPolys
    (extCNF_tree R extPolys t₀.tree ++ liftOrigCNF extPolys cnf)
    (treeExtPolys_deg_le t₀.tree t₀.valid) (fun _ hp => treeExtPolys_nonBool t₀.tree hp)
    (extCNF_tree_union_isExtOrOrig t₀) hwB hleaf t.tree t.valid le_rfl
  have hnil : tPC.rootClause = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro x hx
    have hc := le_trans (List.count_pos_iff.mpr hx) (hcnt x)
    rw [t.root_nil] at hc; dsimp only [extCap] at hc; simp at hc
  exact ⟨⟨tPC, hv, hnil⟩, hw⟩

/-- General `Lemma 3.3(2)` tree pullback with arbitrary CNF clauses: turns any `TreeResProof`
of `Ex(t₀) ∪ F` of width `w` into a `TreeResPCProof R d` refutation of `F` of width
`≤ max (Nat.card R * (w + 1)) (cnfMaxLen cnf)` (`[KHANIKI22-E3,E4]`). -/
theorem lemma3_3_tree_pullback_general {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (t₀ : TreeResPCProof R d (cnfToResPC R cnf))
    (t : TreeResProof (extCNF_tree R (treeExtPolys t₀.tree) t₀.tree ++
      liftOrigCNF (treeExtPolys t₀.tree) cnf)) :
    ∃ tPC : TreeResPCProof R d (cnfToResPC R cnf),
      tPC.width ≤ max (Nat.card R * (treeResWidth t.tree + 1)) (cnfMaxLen cnf) :=
  treePullback_build hd t₀ t (le_max_left _ _) fun c hc hcw => by
    obtain ⟨tE, hvE, hwE, _, hcE⟩ := deriveExtOrOrigTree_exists hd cnf (treeExtPolys t₀.tree)
      (fun _ hp => treeExtPolys_nonBool t₀.tree hp) c (extCNF_tree_union_isExtOrOrig t₀ c hc)
    exact ⟨tE, hvE, le_trans hwE (max_le_max (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcw)) le_rfl),
      hcE⟩

/-- Sharp `Lemma 3.3(2)` tree pullback (`[KHANIKI22-E3,E4]`) for duplicate-free CNFs (`Nodup`):
turns any `TreeResProof` of `Ex(t₀) ∪ F` of width `w` into a `TreeResPCProof R d` refutation
of `F` of width `≤ Nat.card R * (w + 1)`. -/
theorem lemma3_3_tree_pullback {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (hc_nd : ∀ c ∈ cnf, c.Nodup)
    (t₀ : TreeResPCProof R d (cnfToResPC R cnf))
    (t : TreeResProof (extCNF_tree R (treeExtPolys t₀.tree) t₀.tree ++
      liftOrigCNF (treeExtPolys t₀.tree) cnf)) :
    ∃ tPC : TreeResPCProof R d (cnfToResPC R cnf),
      tPC.width ≤ Nat.card R * (treeResWidth t.tree + 1) :=
  treePullback_build hd t₀ t le_rfl fun c hc hcw => by
    obtain ⟨tE, hvE, _, hwE_nd, hcE⟩ := deriveExtOrOrigTree_exists hd cnf (treeExtPolys t₀.tree)
      (fun _ hp => treeExtPolys_nonBool t₀.tree hp) c (extCNF_tree_union_isExtOrOrig t₀ c hc)
    exact ⟨tE, hvE, le_trans (hwE_nd hc_nd) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcw)), hcE⟩

-- DAG inner negative-literal elimination chain resolving `idxA` against `qs`.
private theorem dagElimNegChain_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d wBound : Nat} (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (C : Clause (extVarCount n extPolys)) (v : Fin (extVarCount n extPolys))
    (P : MvPolynomial (Fin n) R)
    (hPq : ∀ q' ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c' : R, c' ≠ 0 ∧ P - q' = MvPolynomial.C c')
    (hP_notC : ∀ c' : R, P ≠ MvPolynomial.C c')
    (hwB : Nat.card R * (clauseWidth C + 1) ≤ wBound) :
    ∀ (qs : ResPCClause R n) (acc : List (ResPCClause R n)) (idxA idxCur : Nat),
      idxA < acc.length → idxCur < acc.length → (∀ C' ∈ acc, C'.length ≤ wBound) →
      (∀ x, x ≠ P → (acc.getD idxA []).count x ≤ extCap R extPolys C x) →
      extCap R extPolys C P < (acc.getD idxA []).count P →
      (acc.getD idxA []).count P ≤ 2 →
      (∀ x ∈ qs, x ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧ x ∉ qPrimeClause R extPolys C) →
      qs.Nodup → qs.length ≤ Nat.card R - 1 →
      ChainInv R extPolys C P (max ((acc.getD idxA []).count P - 1) (extCap R extPolys C P))
        qs (acc.getD idxCur []) →
      ∃ (emit : List (DAGResPCStep R n)) (idxOut : Nat),
        dagResPCStepsValid (cnfToResPC R cnf) d acc emit = true ∧
        idxOut < (dagResPCLinesAux acc emit).length ∧
        (∀ C' ∈ dagResPCLinesAux acc emit, C'.length ≤ wBound) ∧
        ChainInv R extPolys C P (max ((acc.getD idxA []).count P - 1) (extCap R extPolys C P))
          [] ((dagResPCLinesAux acc emit).getD idxOut [])
  | [], acc, _, idxCur, _, hic, hacc_w, _, _, _, _, _, _, hCur =>
      ⟨[], idxCur, rfl, hic, hacc_w, hCur⟩
  | q :: qs, acc, idxA, idxCur, hia, hic, hacc_w, hDA_side, hDA_gt, hDA_le2,
      hsub, hnd, hlen, hCur => by
      obtain ⟨c, hc0, hpq⟩ := hPq q (hsub q List.mem_cons_self).1
      obtain ⟨hP_in, hq_in, hlin, hc_in, hcomb_len, _, h_inv⟩ :=
        elimStep_preserve extPolys hnb C v P q qs (acc.getD idxA []) (acc.getD idxCur []) c
          hPq hP_notC hDA_side hDA_gt hDA_le2 hc0 hpq hsub hnd hlen hCur
      let s1 : DAGResPCStep R n := .lincomb 1 (-1) idxA idxCur P q
      let s2 : DAGResPCStep R n := .simplify acc.length c
      let D_comb := dedupMerge ((acc.getD idxA []).erase P) ((acc.getD idxCur []).erase q) ++
        [MvPolynomial.C c]
      let D_simp := D_comb.erase (MvPolynomial.C c)
      let acc2 := (acc ++ [D_comb]) ++ [D_simp]
      have hs1_cl : dagResPCStepClause acc s1 = D_comb := by
        dsimp only [s1, dagResPCStepClause, D_comb]; rw [hlin]
      have hs2_cl : dagResPCStepClause (acc ++ [D_comb]) s2 = D_simp := by
        dsimp only [s2, dagResPCStepClause, D_simp]; rw [getD_append_singleton]
      have hs1_val : s1.isValid (cnfToResPC R cnf) d acc = true := by
        simp only [s1, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hia, hic⟩, hP_in⟩, hq_in⟩, by rw [hlin]; simp [polyDeg]⟩
      have hs2_val : s2.isValid (cnfToResPC R cnf) d (acc ++ [D_comb]) = true := by
        simp only [s2, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp, hc0⟩, by rw [getD_append_singleton]; exact hc_in⟩
      have hacc2_eq : dagResPCLinesAux acc [s1, s2] = acc2 := by
        dsimp only [dagResPCLinesAux]; rw [hs1_cl, hs2_cl]
      have hcomb_w : D_comb.length ≤ wBound := le_trans hcomb_len hwB
      have hacc2_w : ∀ C' ∈ acc2, C'.length ≤ wBound := fun C' hC' => by
        rcases List.mem_append.mp hC' with h1 | h2
        · rcases List.mem_append.mp h1 with h0 | hcb
          · exact hacc_w C' h0
          · exact (List.mem_singleton.mp hcb) ▸ hcomb_w
        · exact (List.mem_singleton.mp h2) ▸ le_trans List.length_erase_le hcomb_w
      have hia2 : idxA < acc2.length := by simp only [acc2, List.length_append]; omega
      have hgetA2 : acc2.getD idxA [] = acc.getD idxA [] := by
        rw [← hacc2_eq]; exact dagResPCLinesAux_getD_step_lt acc [s1, s2] hia
      have hlast2 : acc.length + 1 < acc2.length := by
        simp only [acc2, List.length_append, List.length_singleton]; omega
      have hgetLast2 : acc2.getD (acc.length + 1) [] = D_simp :=
        getD_append_pair_second acc D_comb D_simp []
      obtain ⟨emitTail, idxOut, htail_val, htail_lt, htail_w, htail_inv⟩ :=
        dagElimNegChain_exists cnf extPolys hnb C v P hPq hP_notC hwB qs acc2 idxA (acc.length + 1)
          hia2 hlast2 hacc2_w (hgetA2 ▸ hDA_side) (hgetA2 ▸ hDA_gt) (hgetA2 ▸ hDA_le2)
          (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnd).2
          (by rw [List.length_cons] at hlen; omega) (hgetLast2 ▸ hgetA2 ▸ h_inv)
      refine ⟨[s1, s2] ++ emitTail, idxOut, ?_, ?_, ?_, ?_⟩
      · rw [dagResPCStepsValid_append, hacc2_eq]
        exact (Bool.and_eq_true _ _).mpr ⟨by simp [dagResPCStepsValid, hs1_val, hs1_cl, hs2_val], htail_val⟩
      · rw [dagResPCLinesAux_append, hacc2_eq]; exact htail_lt
      · rw [dagResPCLinesAux_append, hacc2_eq]; exact htail_w
      · rw [dagResPCLinesAux_append, hacc2_eq]; rw [hgetA2] at htail_inv; exact htail_inv

-- DAG outer loop reducing `count P` down to `extCap C P`.
private theorem dagClearP_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d wBound : Nat} (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (C : Clause (extVarCount n extPolys)) (v : Fin (extVarCount n extPolys))
    (P : MvPolynomial (Fin n) R) (idxR : Nat) (D_R : ResPCClause R n) (todo : ResPCClause R n)
    (hwB : Nat.card R * (clauseWidth C + 1) ≤ wBound)
    (hPq : ∀ q' ∈ qPrimeLit R extPolys ⟨v, false⟩, ∃ c' : R, c' ≠ 0 ∧ P - q' = MvPolynomial.C c')
    (hP_notC : ∀ c' : R, P ≠ MvPolynomial.C c')
    (htodo_nd : todo.Nodup) (htodo_len : todo.length ≤ Nat.card R - 1)
    (htodo_sub : ∀ q ∈ todo, q ∈ qPrimeLit R extPolys ⟨v, false⟩ ∧ q ∉ qPrimeClause R extPolys C)
    (htodo_init : ∀ bP, extCap R extPolys C P ≤ bP → ChainInv R extPolys C P bP todo D_R) :
    ∀ (fuel : Nat) (acc : List (ResPCClause R n)) (idxA : Nat),
      idxA < acc.length → idxR < acc.length → acc.getD idxR [] = D_R →
      (∀ C' ∈ acc, C'.length ≤ wBound) →
      (acc.getD idxA []).count P - extCap R extPolys C P ≤ fuel →
      (∀ x, x ≠ P → (acc.getD idxA []).count x ≤ extCap R extPolys C x) →
      (acc.getD idxA []).count P ≤ 2 →
      ∃ (emit : List (DAGResPCStep R n)) (idxOut : Nat),
        dagResPCStepsValid (cnfToResPC R cnf) d acc emit = true ∧
        idxOut < (dagResPCLinesAux acc emit).length ∧
        (∀ C' ∈ dagResPCLinesAux acc emit, C'.length ≤ wBound) ∧
        ∀ x, ((dagResPCLinesAux acc emit).getD idxOut []).count x ≤ extCap R extPolys C x
  | fuel, acc, idxA, hia, hir, hgetR, hacc_w, hfuel, hDA_side, hDA_le2 => by
      by_cases hgt : extCap R extPolys C P < (acc.getD idxA []).count P
      · cases fuel with
        | zero => omega
        | succ k =>
            cases htd : todo with
            | nil =>
                have hc0 := htodo_init (extCap R extPolys C P) le_rfl; rw [htd] at hc0
                refine ⟨[], idxR, rfl, hir, hacc_w, fun x => ?_⟩
                rw [dagResPCLinesAux, hgetR]
                by_cases hxP : x = P
                · subst hxP; exact hc0.2.1
                · exact hc0.1 x hxP (by simp)
            | cons q qs =>
                have hc0 := htodo_init (max ((acc.getD idxA []).count P - 1)
                  (extCap R extPolys C P)) (le_max_right _ _)
                rw [htd] at hc0 htodo_nd htodo_len htodo_sub
                obtain ⟨emit1, idx1, he1_val, he1_lt, he1_w, he1_inv⟩ :=
                  dagElimNegChain_exists cnf extPolys hnb C v P hPq hP_notC hwB (q :: qs) acc idxA
                    idxR hia hir hacc_w hDA_side hgt hDA_le2 htodo_sub htodo_nd htodo_len
                    (hgetR.symm ▸ hc0)
                rw [← htd] at htodo_nd htodo_len htodo_sub
                have hir1 : idxR < (dagResPCLinesAux acc emit1).length := by
                  rw [dagResPCLinesAux_length]; omega
                have hgetR1 : (dagResPCLinesAux acc emit1).getD idxR [] = D_R := by
                  rw [dagResPCLinesAux_getD_step_lt acc emit1 hir, hgetR]
                have hP1 := he1_inv.2.1
                obtain ⟨emit2, idx2, he2_val, he2_lt, he2_w, he2_cnt⟩ :=
                  dagClearP_exists cnf extPolys hnb C v P idxR D_R todo hwB hPq hP_notC
                    htodo_nd htodo_len htodo_sub htodo_init k (dagResPCLinesAux acc emit1) idx1
                    he1_lt hir1 hgetR1 he1_w (by omega)
                    (fun x hxP => he1_inv.1 x hxP (by simp)) (by omega)
                refine ⟨emit1 ++ emit2, idx2, ?_, ?_, ?_, ?_⟩
                · rw [dagResPCStepsValid_append, he1_val]; exact he2_val
                · rw [dagResPCLinesAux_append]; exact he2_lt
                · rw [dagResPCLinesAux_append]; exact he2_w
                · rw [dagResPCLinesAux_append]; exact he2_cnt
      · exact ⟨[], idxA, rfl, hia, hacc_w, fun x => by
          rw [dagResPCLinesAux]
          by_cases hxP : x = P
          · subst hxP; omega
          · exact hDA_side x hxP⟩

-- Inductive DAG pullback worker parameterized by leaf width bound `wBound`.
private theorem dagPullbackAux_exists {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d w wBound : Nat} (hd : 1 ≤ d) (cnf : CNF n) (extPolys : List (MvPolynomial (Fin n) R))
    (extCNF : CNF (extVarCount n extPolys))
    (hdeg : ∀ p ∈ extPolys, polyDeg p ≤ d) (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (hext : ∀ c ∈ extCNF, isExtOrOrigClause R d extPolys cnf c)
    (hwB : Nat.card R * (w + 1) ≤ wBound)
    (hleaf : ∀ c ∈ extCNF, clauseWidth c ≤ w →
      ∃ tE : TreeResPCTree R n, tE.isValid (cnfToResPC R cnf) d = true ∧ tE.width ≤ wBound ∧
        ∀ x, tE.rootClause.count x ≤ extCap R extPolys c x) :
    ∀ (steps : List (DAGResStep (extVarCount n extPolys)))
      (accPC : List (ResPCClause R n)) (accRes : List (Clause (extVarCount n extPolys)))
      (idxMap : List Nat),
      dagStepsValid extCNF accRes steps = true →
      (∀ s ∈ steps, clauseWidth s.clause ≤ w) →
      (∀ C' ∈ accPC, C'.length ≤ wBound) →
      ∀ (hlen : idxMap.length = accRes.length),
      (∀ k : Nat, (hk : k < accRes.length) →
        idxMap[k]'(hlen ▸ hk) < accPC.length ∧
        ∀ x, (accPC.getD (idxMap[k]'(hlen ▸ hk)) []).count x ≤
          extCap R extPolys (accRes[k]'hk) x) →
      ∃ (emit : List (DAGResPCStep R n)) (idxMap' : List Nat),
        dagResPCStepsValid (cnfToResPC R cnf) d accPC emit = true ∧
        let accPC' := dagResPCLinesAux accPC emit
        let accRes' := resDagLinesAux accRes steps
        (∀ C' ∈ accPC', C'.length ≤ wBound) ∧
        ∃ hlen' : idxMap'.length = accRes'.length,
          ∀ k : Nat, (hk : k < accRes'.length) →
            idxMap'[k]'(hlen' ▸ hk) < accPC'.length ∧
            ∀ x, (accPC'.getD (idxMap'[k]'(hlen' ▸ hk)) []).count x ≤
              extCap R extPolys (accRes'[k]'hk) x
  | [], accPC, _, idxMap, _, _, hacc_w, hlen, hmap => ⟨[], idxMap, rfl, hacc_w, hlen, hmap⟩
  | s :: ss, accPC, accRes, idxMap, hv, hw_all, hacc_w, hlen, hmap => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hs_cw : clauseWidth s.clause ≤ w := hw_all s List.mem_cons_self
      have hstep : ∃ (emit1 : List (DAGResPCStep R n)) (newIdx : Nat),
          dagResPCStepsValid (cnfToResPC R cnf) d accPC emit1 = true ∧
          newIdx < (dagResPCLinesAux accPC emit1).length ∧
          (∀ C' ∈ dagResPCLinesAux accPC emit1, C'.length ≤ wBound) ∧
          ∀ x, ((dagResPCLinesAux accPC emit1).getD newIdx []).count x ≤ extCap R extPolys s.clause x := by
        cases s with
        | axiomClause c =>
            obtain ⟨tE, htE_v, htE_w, htE_c⟩ := hleaf c (of_decide_eq_true hv.1) hs_cw
            have htd := treeToDAGAux_spec tE accPC htE_v
            refine ⟨(treeToDAGAux accPC.length tE).1, (treeToDAGAux accPC.length tE).2,
              htd.2.2.1, ?_, ?_, ?_⟩
            · rw [dagResPCLinesAux_length, htd.1, htd.2.1]; have := tE.one_le_size; omega
            · exact fun C' hC' => (htd.2.2.2.2 C' hC').elim (hacc_w C') (fun hle => le_trans hle htE_w)
            · rw [htd.2.2.2.1]; exact htE_c
        | weaken idx c =>
            have hs_v := hv.1; dsimp only [DAGResStep.isValid] at hs_v
            cases hidx : accRes[idx]? with
            | none => rw [hidx] at hs_v; cases hs_v
            | some c0 =>
                rw [hidx] at hs_v
                obtain ⟨hi_lt, hc0_eq⟩ := getElem?_some_lt accRes hidx
                obtain ⟨hji, hsub_cnt⟩ := hmap idx hi_lt
                have hc0_sub : ∀ u ∈ c0, u ∈ c := fun u hu => by
                  rw [List.all_eq_true] at hs_v; exact of_decide_eq_true (hs_v u hu)
                exact ⟨[], idxMap[idx]'(hlen ▸ hi_lt), rfl, hji, hacc_w, fun x =>
                  le_trans (hsub_cnt x) (extCap_mono_subset R extPolys (hc0_eq ▸ hc0_sub) x)⟩
        | resolve v iL iR c =>
            have hs_v := hv.1; dsimp only [DAGResStep.isValid] at hs_v
            cases hiL : accRes[iL]? with
            | none => rw [hiL] at hs_v; cases hs_v
            | some cL =>
                cases hiR : accRes[iR]? with
                | none => rw [hiL, hiR] at hs_v; cases hs_v
                | some cR =>
                    rw [hiL, hiR] at hs_v
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_v
                    obtain ⟨⟨⟨_, _⟩, hl_sub⟩, hr_sub⟩ := hs_v
                    obtain ⟨hiL_lt, hcL_eq⟩ := getElem?_some_lt accRes hiL
                    obtain ⟨hiR_lt, hcR_eq⟩ := getElem?_some_lt accRes hiR
                    obtain ⟨hjL, hL_cnt⟩ := hmap iL hiL_lt
                    obtain ⟨hjR, hR_cnt⟩ := hmap iR hiR_lt
                    let idxL := idxMap[iL]'(hlen ▸ hiL_lt)
                    let idxR := idxMap[iR]'(hlen ▸ hiR_lt)
                    dsimp only [DAGResStep.clause]
                    by_cases hvL : ⟨v, true⟩ ∈ c
                    · exact ⟨[], idxL, rfl, hjL, hacc_w, fun x => le_trans (hL_cnt x)
                        (extCap_mono_subset R extPolys
                          (hcL_eq ▸ fun u hu => (hl_sub u hu).elim (· ▸ hvL) id) x)⟩
                    · by_cases hvR : ⟨v, false⟩ ∈ c
                      · exact ⟨[], idxR, rfl, hjR, hacc_w, fun x => le_trans (hR_cnt x)
                          (extCap_mono_subset R extPolys
                            (hcR_eq ▸ fun u hu => (hr_sub u hu).elim (· ▸ hvR) id) x)⟩
                      · by_cases hv_t : v = tVar n extPolys
                        · exact ⟨[], idxR, rfl, hjR, hacc_w, fun x =>
                            le_trans (hcR_eq ▸ hR_cnt x)
                              (tVar_right_extCap_le extPolys c cR v hv_t hr_sub x)⟩
                        · obtain ⟨P, _, hqvt, hPq, hP_notC⟩ :=
                            pullbackPivotSpec hd extPolys hdeg hnb v hv_t
                          have hL_side : ∀ x, x ≠ P →
                              (accPC.getD idxL []).count x ≤ extCap R extPolys c x := fun x hxP =>
                            le_trans (hcL_eq ▸ hL_cnt x)
                              (pivot_left_extCap_le extPolys c cL v P hqvt hl_sub hxP)
                          have hL_le2 : (accPC.getD idxL []).count P ≤ 2 :=
                            le_trans (hL_cnt P) (by dsimp only [extCap]; split_ifs <;> omega)
                          obtain ⟨htodo_nd, htodo_len, _, htodo_sub, htodo_init⟩ :=
                            chainInv_init_of_R extPolys c cR v P (accPC.getD idxR []) hPq
                              (fun u hu => hr_sub u hu) (hcR_eq ▸ hR_cnt)
                          exact dagClearP_exists cnf extPolys hnb c v P idxR (accPC.getD idxR [])
                            ((accPC.getD idxR []).filter fun q => decide (q ∉ qPrimeClause R extPolys c))
                            (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs_cw)) hwB)
                            hPq hP_notC htodo_nd htodo_len htodo_sub htodo_init 2 accPC idxL
                            hjL hjR rfl hacc_w (by omega) hL_side hL_le2
      obtain ⟨emit1, newIdx, he1_v, he1_lt, he1_w, he1_c⟩ := hstep
      let accPC1 := dagResPCLinesAux accPC emit1
      let accRes1 := accRes ++ [s.clause]
      let idxMap1 := idxMap ++ [newIdx]
      have hlen1 : idxMap1.length = accRes1.length := by
        simp only [idxMap1, accRes1, List.length_append, List.length_singleton, hlen]
      have hpc1_len : accPC1.length = accPC.length + emit1.length := dagResPCLinesAux_length accPC emit1
      have hmap1 : ∀ k : Nat, (hk : k < accRes1.length) →
          idxMap1[k]'(hlen1 ▸ hk) < accPC1.length ∧
          ∀ x, (accPC1.getD (idxMap1[k]'(hlen1 ▸ hk)) []).count x ≤
            extCap R extPolys (accRes1[k]'hk) x := by
        intro k hk
        by_cases hlt : k < accRes.length
        · have hik : idxMap1[k]'(hlen1 ▸ hk) = idxMap[k]'(hlen ▸ hlt) :=
            List.getElem_append_left (hlen ▸ hlt)
          have hpres := dagResPCLinesAux_getD_step_lt accPC emit1 (hmap k hlt).1
          have hr_eq : accRes1[k]'hk = accRes[k]'hlt := List.getElem_append_left hlt
          refine ⟨by rw [hik, hpc1_len]; have := (hmap k hlt).1; omega, fun x => ?_⟩
          rw [hik]; exact (hr_eq ▸ hpres ▸ (hmap k hlt).2 x)
        · have hkeq : k = accRes.length := by
            simp only [accRes1, List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hik : idxMap1[accRes.length]'(hlen1 ▸ hk) = newIdx := by
            have hb : idxMap1[idxMap.length]'(by simp [idxMap1]) = newIdx := by simp [idxMap1]
            simpa only [hlen] using hb
          have hr_eq : accRes1[accRes.length]'hk = s.clause := by simp [accRes1]
          exact ⟨by rw [hik]; exact he1_lt, fun x => by rw [hik, hr_eq]; exact he1_c x⟩
      obtain ⟨emitTail, idxMap', htail_v, htail_w, hlen', hmap'⟩ :=
        dagPullbackAux_exists hd cnf extPolys extCNF hdeg hnb hext hwB hleaf ss accPC1 accRes1
          idxMap1 hv.2 (fun s' hs' => hw_all s' (List.mem_cons_of_mem _ hs')) he1_w hlen1 hmap1
      refine ⟨emit1 ++ emitTail, idxMap', ?_, ?_, hlen', ?_⟩
      · rw [dagResPCStepsValid_append, he1_v]; exact htail_v
      · rw [dagResPCLinesAux_append]; exact htail_w
      · rw [dagResPCLinesAux_append]; exact hmap'

-- Final wrapper bundling `dagPullbackAux_exists` into a `DAGResPCProof`.
private theorem dagPullback_build {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d wBound : Nat} (hd : 1 ≤ d) {cnf : CNF n}
    (extPolys : List (MvPolynomial (Fin n) R)) (extCNF : CNF (extVarCount n extPolys))
    (hdeg : ∀ p ∈ extPolys, polyDeg p ≤ d) (hnb : ∀ p ∈ extPolys, ¬ isBoolOrConstLit R p)
    (hext : ∀ c ∈ extCNF, isExtOrOrigClause R d extPolys cnf c)
    (π : DAGResProof extCNF) (hwB : Nat.card R * (π.width + 1) ≤ wBound)
    (hleaf : ∀ c ∈ extCNF, clauseWidth c ≤ π.width →
      ∃ tE : TreeResPCTree R n, tE.isValid (cnfToResPC R cnf) d = true ∧ tE.width ≤ wBound ∧
        ∀ x, tE.rootClause.count x ≤ extCap R extPolys c x) :
    ∃ πPC : DAGResPCProof R d (cnfToResPC R cnf), πPC.width ≤ wBound := by
  obtain ⟨emit, idxMap', hv, hw_all, hlen', hmap'⟩ :=
    dagPullbackAux_exists hd cnf extPolys extCNF hdeg hnb hext hwB hleaf π.steps [] [] []
      π.valid (fun _ hs => clauseWidth_le_dagStepsWidth hs) (fun _ h => False.elim (by cases h))
      rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
  let accPC := dagResPCLinesAux ([] : List (ResPCClause R n)) emit
  let accRes := resDagLinesAux ([] : List (Clause (extVarCount n extPolys))) π.steps
  have hpos : 0 < accRes.length := by
    dsimp only [accRes]; rw [resDagLinesAux_length, List.length_nil, zero_add]; exact π.one_le_size
  have hkLast_lt : accRes.length - 1 < accRes.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_eq : accRes[accRes.length - 1]'hkLast_lt = [] := by
    have hgd := resDagLinesAux_last_eq_getLast π.steps [] π.nonempty
    rw [List.length_nil, zero_add, show π.steps.length = accRes.length by
      simp [accRes, resDagLinesAux_length], List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkLast_lt, Option.getD_some, π.last_nil] at hgd
    exact hgd
  obtain ⟨hkPC_lt, hcnt_last⟩ := hmap' (accRes.length - 1) hkLast_lt
  let kLast := idxMap'[accRes.length - 1]'(hlen' ▸ hkLast_lt)
  have hk_nil : accPC.getD kLast [] = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro x hx
    have hc := le_trans (List.count_pos_iff.mpr hx) (hcnt_last x)
    rw [hlast_eq] at hc; dsimp only [extCap] at hc; simp at hc
  let finSteps := emit ++ [.weaken kLast []]
  have hfin_v : dagResPCStepsValid (cnfToResPC R cnf) d [] finSteps = true := by
    rw [dagResPCStepsValid_append, hv]
    dsimp only [kLast]
    simp only [dagResPCStepsValid, DAGResPCStep.isValid, List.all_nil, Bool.true_and, Bool.and_true]
    exact decide_eq_true hkPC_lt
  have hfin_ne : finSteps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hfin_lines : dagResPCLines finSteps = accPC ++ [[]] := by
    dsimp only [dagResPCLines, finSteps]; rw [dagResPCLinesAux_append]
    simp only [dagResPCLinesAux, dagResPCStepClause, accPC, hk_nil, List.append_nil]
  refine ⟨⟨finSteps, hfin_v, hfin_ne, by rw [hfin_lines, List.getLast?_concat]⟩,
    resPCClausesWidth_le_of_all fun C' hC' => ?_⟩
  rcases List.mem_append.mp (hfin_lines ▸ hC') with ha | hnil
  · exact hw_all C' ha
  · rw [List.mem_singleton.mp hnil]; exact Nat.zero_le _

/-- General `Lemma 3.3(2)` DAG pullback with arbitrary CNF clauses: turns any `DAGResProof`
of `Ex(π₀) ∪ F` of width `w` into a `DAGResPCProof R d` refutation of `F` of width
`≤ max (Nat.card R * (w + 1)) (cnfMaxLen cnf)` (`[KHANIKI22-E3,E4]`). -/
theorem lemma3_3_dag_pullback_general {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (π₀ : DAGResPCProof R d (cnfToResPC R cnf))
    (π : DAGResProof (extCNF_dag R (dagExtPolys π₀.steps) π₀.steps ++
      liftOrigCNF (dagExtPolys π₀.steps) cnf)) :
    ∃ πPC : DAGResPCProof R d (cnfToResPC R cnf),
      πPC.width ≤ max (Nat.card R * (π.width + 1)) (cnfMaxLen cnf) := by
  let extPolys := dagExtPolys π₀.steps
  exact dagPullback_build hd extPolys (extCNF_dag R extPolys π₀.steps ++ liftOrigCNF extPolys cnf)
    (dagExtPolys_deg_le π₀.steps [] (fun _ h => False.elim (by cases h)) π₀.valid)
    (fun _ hp => dagExtPolys_nonBool π₀.steps hp) (extCNF_dag_union_isExtOrOrig π₀) π
    (le_max_left _ _) fun c hc hcw => by
      obtain ⟨tE, hvE, hwE, _, hcE⟩ := deriveExtOrOrigTree_exists hd cnf extPolys
        (fun _ hp => dagExtPolys_nonBool π₀.steps hp) c (extCNF_dag_union_isExtOrOrig π₀ c hc)
      exact ⟨tE, hvE, le_trans hwE (max_le_max (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcw)) le_rfl),
        hcE⟩

/-- Sharp `Lemma 3.3(2)` DAG pullback (`[KHANIKI22-E3,E4]`) for duplicate-free CNFs (`Nodup`):
turns any `DAGResProof` of `Ex(π₀) ∪ F` of width `w` into a `DAGResPCProof R d` refutation
of `F` of width `≤ Nat.card R * (w + 1)`. -/
theorem lemma3_3_dag_pullback {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (hc_nd : ∀ c ∈ cnf, c.Nodup)
    (π₀ : DAGResPCProof R d (cnfToResPC R cnf))
    (π : DAGResProof (extCNF_dag R (dagExtPolys π₀.steps) π₀.steps ++
      liftOrigCNF (dagExtPolys π₀.steps) cnf)) :
    ∃ πPC : DAGResPCProof R d (cnfToResPC R cnf),
      πPC.width ≤ Nat.card R * (π.width + 1) := by
  let extPolys := dagExtPolys π₀.steps
  exact dagPullback_build hd extPolys (extCNF_dag R extPolys π₀.steps ++ liftOrigCNF extPolys cnf)
    (dagExtPolys_deg_le π₀.steps [] (fun _ h => False.elim (by cases h)) π₀.valid)
    (fun _ hp => dagExtPolys_nonBool π₀.steps hp) (extCNF_dag_union_isExtOrOrig π₀) π le_rfl
    fun c hc hcw => by
      obtain ⟨tE, hvE, _, hwE_nd, hcE⟩ := deriveExtOrOrigTree_exists hd cnf extPolys
        (fun _ hp => dagExtPolys_nonBool π₀.steps hp) c (extCNF_dag_union_isExtOrOrig π₀ c hc)
      exact ⟨tE, hvE, le_trans (hwE_nd hc_nd) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcw)), hcE⟩

end WidthPullback

end PNP.ResPCExtensionSimulation
