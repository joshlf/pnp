/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Defs
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.DM02KnowledgeCompilationMapCore

/-!
# Xue–Choi–Darwiche (`2012`) Sentential Decision Diagrams: Vtrees, Canonicity & Polytime `APPLY`

This module formalizes **Sentential Decision Diagrams (SDDs)** respecting a variable tree
(**vtree**), establishing the canonicity, structural bridge, and polynomial-time synthesis results of
Yexiang Xue, Arthur Choi, and Adnan Darwiche (*AAAI* 2012):

1. **Vtrees & Essential Variable Covers:**
   - Full binary variable trees `Vtree n` (`leaf var` / `node left right`), validity (`Disjoint`
     left/right variable sets), subtree relation `Vtree.Subtree`, right-linear vtrees
     `rightLinearVtree π` corresponding to OBDD variable orderings `π`, and unique lowest vtree node
     `Vtree.lowestCover` covering any nonempty essential variable set `essVars f`.
2. **Concrete Topologically Ordered SDD DAGs & `(X, Y)`-Partitions:**
   - `SDDNode n` (`const b`, `lit var pos`, `decomp vtree elems`) and `SDD n` with standard size
     metric `SDD.size := G.nodeCount + G.decompSize` (nodes plus total `(prime, sub)` elements).
   - `(X, Y)`-partition axioms (`IsPartition`: consistent, mutually exclusive, exhaustive),
     vtree respect (`IsSDDRespecting`), normalization (`IsNormalizedSDD`), **compression**
     (`IsCompressedSDD`: pairwise semantically distinct subs), and **trimming** (`IsTrimmedSDD`:
     at least two elements and at least one non-constant sub at every decomposition node).
3. **Fundamental Partition Uniqueness & Cofactor Counting:**
   - Every `(X, Y)`-partition (compressed or uncompressed) of `f` has at least as many elements as
     distinct `X`-cofactors of `f` (`partition_size_ge_distinct_cofactors`).
   - Every compressed `(X, Y)`-partition has exact size equal to the number of distinct
     `X`-cofactors (`compressed_partition_size_eq_cofactors`) and is unique up to permutation
     (`compressed_partition_unique`).
4. **Xue–Choi–Darwiche (`2012`) Flagship Canonicity Theorems:**
   - `xcd12_compressed_trimmed_sdd_canonicity`: two compressed, trimmed SDDs respecting the same
     valid vtree `v` compute the same Boolean function iff they are canonically isomorphic
     (`CanonicalEquiv`).
   - `xcd12_compressed_normalized_sdd_canonicity`: exact canonicity for compressed, normalized
     SDDs respecting `v`.
5. **Linear Bridges to `Bryant86OBDDCore` and `DM02KnowledgeCompilationMapCore`:**
   - `robddToCompressedTrimmedSDD`: translates any reduced `OBDD n` (`IsReduced π G`) into a
     compressed, trimmed SDD respecting `rightLinearVtree π` of linear size `≤ 5 * G.size`.
   - `sddToDDNNF`: compiles any vtree-respecting SDD into an equivalent `IsDDNNF` of linear size
     `≤ G.size` (`edgeSize ≤ 4 * G.size`), yielding `d-DNNF ≤_s SDD ≤_s SDD_c ≤_s OBDD`.
6. **Linear Negation (`sddNot`), Uncompressed Conditioning & Quadratic Uncompressed `APPLY`:**
   - `sddNot` negates any SDD in linear size `2 * G.size`, preserving compression, trimming, and
     normalization.
   - `sddConditionUncompressed` conditions any vtree-respecting SDD in size `≤ G.size`.
   - `sddApplyUncompressed` computes `op (evalSDD G₁) (evalSDD G₂)` for all 16 binary Boolean
     operators `op` on normalized SDDs in explicit quadratic size `≤ 4 * (G₁.size + 1) * (G₂.size + 1)`
     (`xcd12_uncompressed_apply_poly_size`).

## References

- Yexiang Xue, Arthur Choi, and Adnan Darwiche, *"Basing Decisions on Sentences in Decision
  Diagrams"*, *Proceedings of the 26th AAAI Conference on Artificial Intelligence (AAAI '12)*,
  pp. 842–849 (2012), `doi:10.1609/aaai.v26i1.8221`.
- Adnan Darwiche and Pierre Marquis, *"A Knowledge Compilation Map"*, *Journal of Artificial
  Intelligence Research* 17:229–264 (2002), `doi:10.1613/jair.989`.
-/

namespace PNP.XCD12SDDCanonicityAndApplyCore

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.DM02KnowledgeCompilationMapCore

/-! ## Section 1: Vtrees, Right-Linear Vtrees & Essential Variable Covers -/

/-- A variable tree (**vtree**) over `n` Boolean variables: a full binary tree whose leaves are
labelled by variable indices `Fin n`. -/
inductive Vtree (n : Nat) where
  | leaf (var : Fin n)
  | node (left right : Vtree n)
  deriving DecidableEq, Repr

/-- The set of variables appearing in the leaves of a `Vtree`. -/
def Vtree.vars {n : Nat} : Vtree n → Finset (Fin n)
  | .leaf v => {v}
  | .node l r => l.vars ∪ r.vars

/-- Every `Vtree` covers at least one variable. -/
theorem Vtree.vars_nonempty {n : Nat} (v : Vtree n) : v.vars.Nonempty := by
  induction v with
  | leaf w => exact ⟨w, Finset.mem_singleton_self w⟩
  | node l _ ihl _ => rcases ihl with ⟨w, hw⟩; exact ⟨w, Finset.mem_union_left _ hw⟩

/-- A `Vtree` is valid iff every internal node partitions its variables into disjoint left and
right subtrees (equivalently, no variable appears at two distinct leaves). -/
def Vtree.IsValid {n : Nat} : Vtree n → Prop
  | .leaf _ => True
  | .node l r => l.IsValid ∧ r.IsValid ∧ Disjoint l.vars r.vars

/-- A `Vtree` covers all `n` variables `Fin n`. -/
def Vtree.CoversAll {n : Nat} (v : Vtree n) : Prop :=
  v.vars = Finset.univ

/-- A full valid vtree over `Fin n`: valid and covering every variable. -/
def Vtree.IsFull {n : Nat} (v : Vtree n) : Prop :=
  v.IsValid ∧ v.CoversAll

/-- Subtree relation: `u.Subtree v` holds iff `u` occurs as a subtree of `v`. -/
def Vtree.Subtree {n : Nat} (u : Vtree n) : Vtree n → Prop
  | .leaf w => u = .leaf w
  | .node l r => u = .node l r ∨ u.Subtree l ∨ u.Subtree r

/-- Reflexivity of `Vtree.Subtree`. -/
theorem Vtree.Subtree.refl {n : Nat} (v : Vtree n) : v.Subtree v := by cases v <;> simp [Vtree.Subtree]

/-- Transitivity of `Vtree.Subtree`. -/
theorem Vtree.Subtree.trans {n : Nat} {u w v : Vtree n}
    (h1 : u.Subtree w) (h2 : w.Subtree v) : u.Subtree v := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h2; subst h2; exact h1
  | node _ _ ihl ihr =>
    rcases h2 with rfl | hl | hr
    · exact h1
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- Every subtree of `v` has its variables contained in `v.vars`. -/
theorem Vtree.Subtree.vars_subset {n : Nat} {u v : Vtree n} (h : u.Subtree v) : u.vars ⊆ v.vars := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h; subst h; exact Finset.Subset.refl _
  | node _ _ ihl ihr =>
    rcases h with rfl | hl | hr
    · exact Finset.Subset.refl _
    · exact (ihl hl).trans Finset.subset_union_left
    · exact (ihr hr).trans Finset.subset_union_right

/-- Every subtree of a valid vtree is valid. -/
theorem Vtree.Subtree.isValid {n : Nat} {u v : Vtree n} (h : u.Subtree v) (hv : v.IsValid) : u.IsValid := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h; subst h; exact hv
  | node _ _ ihl ihr =>
    rcases h with rfl | hl | hr
    · exact hv
    · exact ihl hl hv.1
    · exact ihr hr hv.2.1

/-- A `Vtree` is right-linear iff every internal node has a single variable leaf on the left. -/
def Vtree.IsRightLinear {n : Nat} : Vtree n → Prop
  | .leaf _ => True
  | .node (.leaf _) r => r.IsRightLinear
  | .node (.node _ _) _ => False

/-- Suffix right-linear vtree for variable ordering `π` starting at rank `k < n`. -/
def rightLinearVtreeFrom {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) (hk : k < n) : Vtree n :=
  if h : k + 1 < n then .node (.leaf (π ⟨k, hk⟩)) (rightLinearVtreeFrom π (k + 1) h)
  else .leaf (π ⟨k, hk⟩)
termination_by n - k

/-- Full right-linear vtree for variable ordering `π` (for `n > 0`). -/
def rightLinearVtree {n : Nat} (π : Equiv.Perm (Fin n)) (hn : 0 < n) : Vtree n :=
  rightLinearVtreeFrom π 0 hn

/-- Exact variable set of `rightLinearVtreeFrom π k hk`: variables of `π`-rank `≥ k`. -/
theorem rightLinearVtreeFrom_vars {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) (hk : k < n) :
    (rightLinearVtreeFrom π k hk).vars = Finset.univ.filter (fun v => k ≤ (π.symm v).val) := by
  unfold rightLinearVtreeFrom; split_ifs with h
  · rw [Vtree.vars, Vtree.vars, rightLinearVtreeFrom_vars π (k + 1) h]
    ext v; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | hge)
      · simp
      · omega
    · intro hge; by_cases heq : (π.symm v).val = k
      · left; exact π.symm.injective (Fin.ext (by simp [heq]))
      · right; omega
  · rw [Vtree.vars]; ext v; simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro rfl; simp, fun hge => π.symm.injective (Fin.ext (by have := (π.symm v).isLt; simp; omega))⟩
termination_by n - k

/-- Every `rightLinearVtreeFrom π k hk` is valid. -/
theorem rightLinearVtreeFrom_isValid {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) (hk : k < n) :
    (rightLinearVtreeFrom π k hk).IsValid := by
  unfold rightLinearVtreeFrom; split_ifs with h
  · refine ⟨trivial, rightLinearVtreeFrom_isValid π (k + 1) h, ?_⟩
    rw [Vtree.vars, rightLinearVtreeFrom_vars π (k + 1) h, Finset.disjoint_singleton_left]; simp
  · trivial
termination_by n - k

/-- `rightLinearVtreeFrom π k hk` is a subtree of `rightLinearVtreeFrom π j hj` whenever `j ≤ k`. -/
theorem rightLinearVtreeFrom_subtree {n : Nat} (π : Equiv.Perm (Fin n))
    (j k : Nat) (hj : j < n) (hk : k < n) (hjk : j ≤ k) :
    (rightLinearVtreeFrom π k hk).Subtree (rightLinearVtreeFrom π j hj) := by
  by_cases heq : j = k
  · subst heq; exact Vtree.Subtree.refl _
  · have hlt : j + 1 < n := by omega
    conv_rhs => unfold rightLinearVtreeFrom
    simp only [hlt, ↓reduceDIte]
    exact Or.inr (Or.inr (rightLinearVtreeFrom_subtree π (j + 1) k hlt hk (by omega)))
termination_by k - j

/-- Every `rightLinearVtreeFrom π k hk` is right-linear. -/
theorem rightLinearVtreeFrom_isRightLinear {n : Nat} (π : Equiv.Perm (Fin n))
    (k : Nat) (hk : k < n) : (rightLinearVtreeFrom π k hk).IsRightLinear := by
  unfold rightLinearVtreeFrom; split_ifs with h
  · exact rightLinearVtreeFrom_isRightLinear π (k + 1) h
  · trivial
termination_by n - k

/-- Every `rightLinearVtree π hn` is full (`IsValid ∧ CoversAll`) and right-linear. -/
theorem rightLinearVtree_spec {n : Nat} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    (rightLinearVtree π hn).IsFull ∧ (rightLinearVtree π hn).IsRightLinear :=
  ⟨⟨rightLinearVtreeFrom_isValid π 0 hn, by
    unfold Vtree.CoversAll rightLinearVtree; rw [rightLinearVtreeFrom_vars π 0 hn]; ext v; simp⟩,
   rightLinearVtreeFrom_isRightLinear π 0 hn⟩

/-! ### Semantic Dependence, Essential Variables & Unique Lowest Vtree Cover -/

/-- A Boolean function `f` semantically depends only on variable set `S`. -/
def DependsOnlyOn {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ x y : Fin n → Bool, (∀ v ∈ S, x v = y v) → f x = f y

/-- Variable `v` is semantically essential for `f`. -/
def IsEssential {n : Nat} (f : (Fin n → Bool) → Bool) (v : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f (Function.update x v false) ≠ f (Function.update x v true)

/-- The finite set of semantically essential variables of `f`. -/
def essVars {n : Nat} (f : (Fin n → Bool) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    ∃ x : Fin n → Bool, f (Function.update x v false) ≠ f (Function.update x v true)

/-- Membership characterization of `essVars f`. -/
theorem mem_essVars {n : Nat} (f : (Fin n → Bool) → Bool) (v : Fin n) :
    v ∈ essVars f ↔ IsEssential f v := by
  simp [essVars, IsEssential]

/-- If `f` depends only on `S`, then `essVars f ⊆ S`. -/
theorem essVars_subset_of_dependsOnlyOn {n : Nat} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (h : DependsOnlyOn f S) : essVars f ⊆ S := by
  intro v hv
  by_contra hvNot
  rcases (mem_essVars f v).1 hv with ⟨x, hx⟩
  apply hx; apply h; intro w hw
  have hne : w ≠ v := fun heq => hvNot (heq ▸ hw)
  simp [Function.update_of_ne hne]

/-- Every Boolean function `f` depends only on its essential variable set `essVars f`. -/
theorem dependsOnlyOn_essVars {n : Nat} (f : (Fin n → Bool) → Bool) :
    DependsOnlyOn f (essVars f) := by
  intro x y hagree
  have haux : ∀ (ls : List (Fin n)) (z : Fin n → Bool),
      (∀ v, v ∉ ls → z v = y v) →
      (∀ v ∈ essVars f, z v = y v) →
      f z = f y := by
    intro ls; induction ls with
    | nil => intro z hz _; congr 1; funext v; exact hz v (by simp)
    | cons w rest ih =>
      intro z hz hess
      by_cases hw : w ∈ essVars f
      · exact ih z (fun v hv => by
          by_cases hvw : v = w
          · subst hvw; exact hess v hw
          · exact hz v (by simp [hvw, hv])) hess
      · have hnotEss : f (Function.update z w false) = f (Function.update z w true) := by
          by_contra hne; exact hw ((mem_essVars f w).2 ⟨z, hne⟩)
        have hstep : f z = f (Function.update z w (y w)) := by
          have hzEq : z = Function.update z w (z w) := by funext u; by_cases h : u = w <;> simp [h]
          conv_lhs => rw [hzEq]
          cases z w <;> cases y w <;> simp [hnotEss]
        rw [hstep]
        exact ih (Function.update z w (y w))
          (fun v hv => by
            by_cases hvw : v = w
            · subst hvw; simp
            · rw [Function.update_of_ne hvw]; exact hz v (by simp [hvw, hv]))
          (fun v hv => by
            have hne : v ≠ w := fun heq => hw (heq ▸ hv)
            rw [Function.update_of_ne hne]; exact hess v hv)
  exact haux (List.finRange n) x (fun v hv => absurd (List.mem_finRange v) hv) hagree

/-- `essVars f = ∅` iff `f` is constant. -/
theorem essVars_empty_iff_const {n : Nat} (f : (Fin n → Bool) → Bool) :
    essVars f = ∅ ↔ ∃ b : Bool, ∀ x, f x = b := by
  constructor
  · intro hempty
    refine ⟨f (fun _ => false), fun x => ?_⟩
    exact dependsOnlyOn_essVars f x (fun _ => false) (fun v hv => by simp [hempty] at hv)
  · rintro ⟨b, hb⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; rcases (mem_essVars f v).1 hv with ⟨x, hx⟩
    exact hx ((hb _).trans (hb _).symm)

/-- `essVars f = {v}` iff `f` is a positive or negative literal of `v`. -/
theorem essVars_singleton_iff_lit {n : Nat} (f : (Fin n → Bool) → Bool) (v : Fin n) :
    essVars f = {v} ↔ ∃ pos : Bool, ∀ x, f x = (if pos then x v else !x v) := by
  constructor
  · intro hsing
    have hvEss : IsEssential f v := (mem_essVars f v).1 (by simp [hsing])
    rcases hvEss with ⟨x0, hx0⟩
    have hdep : DependsOnlyOn f {v} := by rw [← hsing]; exact dependsOnlyOn_essVars f
    have hval : ∀ x : Fin n → Bool, f x = f (Function.update x0 v (x v)) := fun x =>
      hdep x (Function.update x0 v (x v)) (fun w hw => by
        rw [Finset.mem_singleton] at hw; subst hw; simp)
    cases hf : f (Function.update x0 v false) <;> cases ht : f (Function.update x0 v true)
    · rw [hf, ht] at hx0; exact absurd rfl hx0
    · refine ⟨true, fun x => ?_⟩; rw [hval x]; cases x v <;> simp [hf, ht]
    · refine ⟨false, fun x => ?_⟩; rw [hval x]; cases x v <;> simp [hf, ht]
    · rw [hf, ht] at hx0; exact absurd rfl hx0
  · rintro ⟨pos, hlit⟩
    ext w; rw [mem_essVars, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx⟩; by_contra hne
      apply hx; rw [hlit, hlit, Function.update_of_ne (Ne.symm hne),
        Function.update_of_ne (Ne.symm hne)]
    · rintro rfl; refine ⟨fun _ => false, ?_⟩
      rw [hlit, hlit]; cases pos <;> simp

/-- Unique lowest subtree of `v` covering a variable set `S` (assuming `v.IsValid` and
`S ⊆ v.vars` with `S.Nonempty`). -/
def Vtree.lowestCover {n : Nat} : Vtree n → Finset (Fin n) → Vtree n
  | .leaf w, _ => .leaf w
  | .node l r, S =>
    if S ⊆ l.vars then l.lowestCover S
    else if S ⊆ r.vars then r.lowestCover S
    else .node l r

/-- Fundamental characterization of `Vtree.lowestCover`: for any valid vtree `v` and nonempty
`S ⊆ v.vars`, `u = v.lowestCover S` is the unique subtree of `v` satisfying:
1. `u.Subtree v` and `S ⊆ u.vars`,
2. if `u = .node l r` then `¬(S ⊆ l.vars)` and `¬(S ⊆ r.vars)`,
3. for every subtree `w` of `v`, `S ⊆ w.vars ↔ u.Subtree w`. -/
theorem Vtree.lowestCover_spec {n : Nat} (v : Vtree n) (hv : v.IsValid)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSsub : S ⊆ v.vars) :
    let u := v.lowestCover S
    u.Subtree v ∧ S ⊆ u.vars ∧
    (∀ l r, u = .node l r → ¬(S ⊆ l.vars) ∧ ¬(S ⊆ r.vars)) ∧
    (∀ w, w.Subtree v → (S ⊆ w.vars ↔ u.Subtree w)) := by
  induction v with
  | leaf x =>
    refine ⟨Vtree.Subtree.refl _, hSsub, (fun _ _ h => by cases h), fun w hw => ?_⟩
    simp [Vtree.Subtree] at hw; subst hw; exact ⟨fun _ => Vtree.Subtree.refl _, fun _ => hSsub⟩
  | node l r ihl ihr =>
    rcases hv with ⟨hvl, hvr, hdisj⟩
    by_cases hSl : S ⊆ l.vars
    · have hnotR : ¬(S ⊆ r.vars) := fun hSr => by
        rcases hSne with ⟨x, hx⟩; exact Finset.disjoint_left.1 hdisj (hSl hx) (hSr hx)
      have hlSpec := ihl hvl hSl
      have huEq : (Vtree.node l r).lowestCover S = l.lowestCover S := by
        simp [Vtree.lowestCover, hSl]
      rw [huEq]
      refine ⟨Or.inr (Or.inl hlSpec.1), hlSpec.2.1, hlSpec.2.2.1, fun w hw => ?_⟩
      rcases hw with rfl | hwl | hwr
      · exact ⟨fun _ => Or.inr (Or.inl hlSpec.1), fun _ => hSsub⟩
      · exact hlSpec.2.2.2 w hwl
      · constructor
        · intro hSw; exact absurd (hSw.trans hwr.vars_subset) hnotR
        · intro huw
          have hsub : S ⊆ r.vars := hlSpec.2.1.trans (huw.vars_subset.trans hwr.vars_subset)
          exact absurd hsub hnotR
    · by_cases hSr : S ⊆ r.vars
      · have hrSpec := ihr hvr hSr
        have huEq : (Vtree.node l r).lowestCover S = r.lowestCover S := by
          simp [Vtree.lowestCover, hSl, hSr]
        rw [huEq]
        refine ⟨Or.inr (Or.inr hrSpec.1), hrSpec.2.1, hrSpec.2.2.1, fun w hw => ?_⟩
        rcases hw with rfl | hwl | hwr
        · exact ⟨fun _ => Or.inr (Or.inr hrSpec.1), fun _ => hSsub⟩
        · constructor
          · intro hSw; exact absurd (hSw.trans hwl.vars_subset) hSl
          · intro huw
            have hsub : S ⊆ l.vars := hrSpec.2.1.trans (huw.vars_subset.trans hwl.vars_subset)
            exact absurd hsub hSl
        · exact hrSpec.2.2.2 w hwr
      · have huEq : (Vtree.node l r).lowestCover S = .node l r := by
          simp [Vtree.lowestCover, hSl, hSr]
        rw [huEq]
        refine ⟨Vtree.Subtree.refl _, hSsub, fun l' r' h => by cases h; exact ⟨hSl, hSr⟩,
          fun w hw => ?_⟩
        rcases hw with rfl | hwl | hwr
        · exact ⟨fun _ => Vtree.Subtree.refl _, fun _ => hSsub⟩
        · constructor
          · intro hSw; exact absurd (hSw.trans hwl.vars_subset) hSl
          · intro hsub
            have hlr : (Vtree.node l r).vars ⊆ l.vars :=
              hsub.vars_subset.trans hwl.vars_subset
            rcases r.vars_nonempty with ⟨y, hy⟩
            exact absurd (hlr (Finset.mem_union_right _ hy)) (Finset.disjoint_right.1 hdisj hy)
        · constructor
          · intro hSw; exact absurd (hSw.trans hwr.vars_subset) hSr
          · intro hsub
            have hlr : (Vtree.node l r).vars ⊆ r.vars :=
              hsub.vars_subset.trans hwr.vars_subset
            rcases l.vars_nonempty with ⟨y, hy⟩
            exact absurd (hlr (Finset.mem_union_left _ hy)) (Finset.disjoint_left.1 hdisj hy)

/-- Uniqueness of any internal vtree node `u = .node l r` splitting a nonempty set `S` across
both `l.vars` and `r.vars`. -/
theorem Vtree.eq_lowestCover_of_split {n : Nat} {v l r : Vtree n} (hv : v.IsValid)
    (hsub : (Vtree.node l r).Subtree v) {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hScov : S ⊆ (Vtree.node l r).vars)
    (hL : (S ∩ l.vars).Nonempty) (hR : (S ∩ r.vars).Nonempty) :
    Vtree.node l r = v.lowestCover S := by
  have hSsub : S ⊆ v.vars := hScov.trans hsub.vars_subset
  have hspec := v.lowestCover_spec hv S hSne hSsub
  set u := v.lowestCover S
  have huSub : u.Subtree (.node l r) := (hspec.2.2.2 (.node l r) hsub).1 hScov
  have hvalidLR : (Vtree.node l r).IsValid := hsub.isValid hv
  rcases huSub with heq | hul | hur
  · exact heq.symm
  · rcases hR with ⟨y, hy⟩; rcases Finset.mem_inter.1 hy with ⟨hyS, hyR⟩
    have hyL : y ∈ l.vars := (hspec.2.1.trans hul.vars_subset) hyS
    exact absurd hyR (Finset.disjoint_left.1 hvalidLR.2.2 hyL)
  · rcases hL with ⟨x, hx⟩; rcases Finset.mem_inter.1 hx with ⟨hxS, hxL⟩
    have hxR : x ∈ r.vars := (hspec.2.1.trans hur.vars_subset) hxS
    exact absurd hxR (Finset.disjoint_left.1 hvalidLR.2.2 hxL)

/-! ## Section 2: Concrete Topologically Ordered SDD DAGs, Compression & Trimming -/

/-- A single vertex in a Sentential Decision Diagram over `n` Boolean variables: a Boolean
constant, a literal, or an `(X, Y)`-decomposition node tagged with its vtree node `vtree` and
list of `(prime, sub)` vertex index pairs `elems`. -/
inductive SDDNode (n : Nat) where
  | const (b : Bool)
  | lit (var : Fin n) (pos : Bool)
  | decomp (vtree : Vtree n) (elems : List (Nat × Nat))
  deriving DecidableEq, Repr

/-- Number of `(prime, sub)` decomposition elements in a single `SDDNode` (`0` for leaves). -/
def SDDNode.decompSize {n : Nat} : SDDNode n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .decomp _ elems => elems.length

/-- A concrete Sentential Decision Diagram over `n` variables: a topologically ordered node table
and a designated `root` vertex index. -/
structure SDD (n : Nat) where
  -- Topologically ordered table of SDD vertices.
  nodes : List (SDDNode n)
  -- Index of the root vertex in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Number of vertices in an `SDD`. -/
def SDD.nodeCount {n : Nat} (G : SDD n) : Nat :=
  G.nodes.length

/-- Total number of `(prime, sub)` elements across all decomposition nodes of `G`. -/
def SDD.decompSize {n : Nat} (G : SDD n) : Nat :=
  (G.nodes.map SDDNode.decompSize).sum

/-- Standard Darwiche / Xue–Choi–Darwiche / Bova SDD size: `nodeCount + decompSize`. -/
def SDD.size {n : Nat} (G : SDD n) : Nat :=
  G.nodeCount + G.decompSize

/-- Pairing of an `SDD n` with the `Vtree n` it respects. -/
structure SDDWithVtree (n : Nat) where
  -- Variable tree respected by the SDD.
  vtree : Vtree n
  -- Underlying SDD DAG.
  sdd : SDD n

/-- Evaluates vertex `i` in a topologically ordered `SDDNode` table on assignment `x`. -/
def evalSDDAt {n : Nat} (nodes : List (SDDNode n)) (x : Fin n → Bool) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.lit v pos) => if pos then x v else !x v
  | some (.decomp _ elems) =>
      elems.any fun e =>
        (if _hp : e.1 < i then evalSDDAt nodes x e.1 else false) &&
        (if _hs : e.2 < i then evalSDDAt nodes x e.2 else false)
termination_by i

/-- Root evaluation of a concrete `SDD n`. -/
def evalSDD {n : Nat} (G : SDD n) (x : Fin n → Bool) : Bool :=
  evalSDDAt G.nodes x G.root

/-- Unfolding `evalSDDAt` at a constant node. -/
theorem evalSDDAt_const {n : Nat} (nodes : List (SDDNode n)) (x : Fin n → Bool) {i : Nat}
    {b : Bool} (h : nodes[i]? = some (.const b)) : evalSDDAt nodes x i = b := by
  rw [evalSDDAt, h]

/-- Unfolding `evalSDDAt` at a literal node. -/
theorem evalSDDAt_lit {n : Nat} (nodes : List (SDDNode n)) (x : Fin n → Bool) {i : Nat}
    {v : Fin n} {pos : Bool} (h : nodes[i]? = some (.lit v pos)) :
    evalSDDAt nodes x i = (if pos then x v else !x v) := by
  rw [evalSDDAt, h]

/-- Unfolding `evalSDDAt` at a well-formed decomposition node. -/
theorem evalSDDAt_decomp {n : Nat} {nodes : List (SDDNode n)} {x : Fin n → Bool} {i : Nat}
    {u : Vtree n} {elems : List (Nat × Nat)} (h : nodes[i]? = some (.decomp u elems))
    (hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i) :
    evalSDDAt nodes x i = elems.any (fun e => evalSDDAt nodes x e.1 && evalSDDAt nodes x e.2) := by
  rw [evalSDDAt, h]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hval⟩
    obtain ⟨hp, hs⟩ := hlt e he
    simp only [hp, hs, ↓reduceDIte] at hval
    exact ⟨e, he, hval⟩
  · rintro ⟨e, he, hval⟩
    obtain ⟨hp, hs⟩ := hlt e he
    exact ⟨e, he, by simp [hp, hs, hval]⟩

/-- `evalSDDAt` is invariant under appending vertices after index `i`. -/
theorem evalSDDAt_append_prefix {n : Nat} (l₁ l₂ : List (SDDNode n)) (x : Fin n → Bool)
    (i : Nat) (hi : i < l₁.length) :
    evalSDDAt (l₁ ++ l₂) x i = evalSDDAt l₁ x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalSDDAt, evalSDDAt, List.getElem?_append_left hi]
    cases l₁[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ | lit _ _ => rfl
      | decomp _ elems =>
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
        constructor
        · rintro ⟨e, he, hval⟩
          refine ⟨e, he, ?_⟩
          by_cases hp : e.1 < i
          · by_cases hs : e.2 < i
            · simp only [hp, hs, ↓reduceDIte] at hval ⊢
              rw [← ih e.1 hp (Nat.lt_trans hp hi), ← ih e.2 hs (Nat.lt_trans hs hi)]; exact hval
            · simp [hp, hs] at hval
          · simp [hp] at hval
        · rintro ⟨e, he, hval⟩
          refine ⟨e, he, ?_⟩
          by_cases hp : e.1 < i
          · by_cases hs : e.2 < i
            · simp only [hp, hs, ↓reduceDIte] at hval ⊢
              rw [ih e.1 hp (Nat.lt_trans hp hi), ih e.2 hs (Nat.lt_trans hs hi)]; exact hval
            · simp [hp, hs] at hval
          · simp [hp] at hval

/-- Topological well-formedness of an `SDD`: the root is in bounds and every decomposition
element references strictly smaller vertex indices. -/
def SDD.WellFormed {n : Nat} (G : SDD n) : Prop :=
  G.root < G.nodes.length ∧
  ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
    G.nodes[i]? = some (.decomp u elems) → ∀ e ∈ elems, e.1 < i ∧ e.2 < i

/-- `(X, Y)`-partition axioms on a list of `(prime, sub)` pairs in an SDD node table:
1. **Consistency:** every prime is satisfiable (`∃ x, p(x) = true`),
2. **Mutual exclusivity:** distinct primes never simultaneously evaluate to `true`,
3. **Exhaustiveness:** every assignment satisfies at least one prime. -/
def IsPartition {n : Nat} (nodes : List (SDDNode n)) (elems : List (Nat × Nat)) : Prop :=
  (∀ e ∈ elems, ∃ x : Fin n → Bool, evalSDDAt nodes x e.1 = true) ∧
  (∀ a b : Fin elems.length, a.val < b.val →
    ∀ x : Fin n → Bool, ¬(evalSDDAt nodes x elems[a].1 = true ∧ evalSDDAt nodes x elems[b].1 = true)) ∧
  (∀ x : Fin n → Bool, ∃ e ∈ elems, evalSDDAt nodes x e.1 = true)

/-- Recursive vtree-respect predicate `RespectsSubtree nodes v i`: vertex `i` is in bounds and
computes an SDD respecting some subtree of `v` (with every decomposition node tagged by a subtree
`u = .node l r` of `v`, primes respecting `l`, subs respecting `r`, and `IsPartition` holding). -/
def RespectsSubtree {n : Nat} (nodes : List (SDDNode n)) (v : Vtree n) (i : Nat) : Prop :=
  match nodes[i]? with
  | none => False
  | some (.const _) => True
  | some (.lit w _) => w ∈ v.vars
  | some (.decomp u elems) =>
      u.Subtree v ∧
      ∃ l r, u = .node l r ∧
        (∀ e ∈ elems, ∃ (_hp : e.1 < i) (_hs : e.2 < i),
          RespectsSubtree nodes l e.1 ∧ RespectsSubtree nodes r e.2) ∧
        IsPartition nodes elems
termination_by i

/-- A concrete `SDD n` respects a valid vtree `v`. -/
def IsSDDRespecting {n : Nat} (v : Vtree n) (G : SDD n) : Prop :=
  v.IsValid ∧ G.WellFormed ∧ RespectsSubtree G.nodes v G.root

/-- Recursive normalization predicate `IsNormalizedAt nodes v i` (Xue–Choi–Darwiche '12):
every `lit w _` sits at `v = .leaf w` and every `decomp u elems` sits at `u = v = .node l r`
with primes normalized for `l` and subs normalized for `r`. -/
def IsNormalizedAt {n : Nat} (nodes : List (SDDNode n)) (v : Vtree n) (i : Nat) : Prop :=
  match nodes[i]? with
  | none => False
  | some (.const _) => True
  | some (.lit w _) => v = .leaf w
  | some (.decomp u elems) =>
      u = v ∧
      ∃ l r, u = .node l r ∧
        (∀ e ∈ elems, ∃ (_hp : e.1 < i) (_hs : e.2 < i),
          IsNormalizedAt nodes l e.1 ∧ IsNormalizedAt nodes r e.2) ∧
        IsPartition nodes elems
termination_by i

/-- A concrete `SDD n` is normalized for a valid vtree `v`. -/
def IsNormalizedSDD {n : Nat} (v : Vtree n) (G : SDD n) : Prop :=
  v.IsValid ∧ G.WellFormed ∧ IsNormalizedAt G.nodes v G.root

/-- **Compression** (Darwiche '11 / XCD '12): at every decomposition node in `G`, all subs are
pairwise semantically distinct. -/
def IsCompressedSDD {n : Nat} (G : SDD n) : Prop :=
  ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
    G.nodes[i]? = some (.decomp u elems) →
      ∀ a b : Fin elems.length, a.val < b.val →
        ∃ x : Fin n → Bool, evalSDDAt G.nodes x elems[a].2 ≠ evalSDDAt G.nodes x elems[b].2

/-- **Trimming** (Darwiche '11 / XCD '12): at every decomposition node in `G`, there are at least
two elements (ruling out `{(⊤, s)}`) and at least one sub is semantically non-constant (ruling out
`{(p, ⊤), (¬p, ⊥)}`). -/
def IsTrimmedSDD {n : Nat} (G : SDD n) : Prop :=
  ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
    G.nodes[i]? = some (.decomp u elems) →
      2 ≤ elems.length ∧
      ∃ e ∈ elems, ∃ x y : Fin n → Bool, evalSDDAt G.nodes x e.2 ≠ evalSDDAt G.nodes y e.2

/-- Monotonicity of `RespectsSubtree` along `Vtree.Subtree`. -/
theorem RespectsSubtree.mono {n : Nat} {nodes : List (SDDNode n)} {u v : Vtree n} {i : Nat}
    (h : RespectsSubtree nodes u i) (hsub : u.Subtree v) : RespectsSubtree nodes v i := by
  rw [RespectsSubtree] at h ⊢
  cases hnd : nodes[i]? with
  | none => simp [hnd] at h
  | some nd =>
    simp only [hnd] at h ⊢
    cases nd with
    | const _ => trivial
    | lit w _ => exact hsub.vars_subset h
    | decomp u' elems => exact ⟨h.1.trans hsub, h.2⟩

/-- Every normalized SDD vertex respects the same vtree node. -/
theorem IsNormalizedAt.respectsSubtree {n : Nat} {nodes : List (SDDNode n)} {v : Vtree n} {i : Nat}
    (h : IsNormalizedAt nodes v i) : RespectsSubtree nodes v i := by
  induction i using Nat.strong_induction_on generalizing v with
  | h i ih =>
    rw [IsNormalizedAt] at h; rw [RespectsSubtree]
    cases hnd : nodes[i]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h ⊢
      cases nd with
      | const _ => trivial
      | lit w _ => subst h; exact Finset.mem_singleton_self w
      | decomp u elems =>
        rcases h with ⟨rfl, l, r, rfl, helems, hpart⟩
        exact ⟨Vtree.Subtree.refl _, l, r, rfl, fun e he => by
          rcases helems e he with ⟨hp, hs, hpl, hsr⟩
          exact ⟨hp, hs, ih e.1 hp hpl, ih e.2 hs hsr⟩, hpart⟩

/-- Every normalized SDD respects its vtree. -/
theorem IsNormalizedSDD.isSDDRespecting {n : Nat} {v : Vtree n} {G : SDD n}
    (h : IsNormalizedSDD v G) : IsSDDRespecting v G :=
  ⟨h.1, h.2.1, h.2.2.respectsSubtree⟩

/-- `RespectsSubtree` is preserved under appending vertices to the end of `nodes`. -/
theorem RespectsSubtree.append_prefix {n : Nat} {l₁ l₂ : List (SDDNode n)} {v : Vtree n} {i : Nat}
    (hi : i < l₁.length) (h : RespectsSubtree l₁ v i) : RespectsSubtree (l₁ ++ l₂) v i := by
  induction i using Nat.strong_induction_on generalizing v with
  | h i ih =>
    rw [RespectsSubtree] at h ⊢
    rw [List.getElem?_append_left hi]
    cases hnd : l₁[i]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h ⊢
      cases nd with
      | const _ | lit _ _ => exact h
      | decomp u elems =>
        rcases h with ⟨hsub, l, r, rfl, helems, hcons, hexcl, hexh⟩
        refine ⟨hsub, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
        · rcases helems e he with ⟨hp, hs, hpl, hsr⟩
          exact ⟨hp, hs, ih e.1 hp (Nat.lt_trans hp hi) hpl, ih e.2 hs (Nat.lt_trans hs hi) hsr⟩
        · intro e he; rcases hcons e he with ⟨x, hx⟩
          rcases helems e he with ⟨hp, _, _, _⟩
          exact ⟨x, by rw [evalSDDAt_append_prefix l₁ l₂ x e.1 (Nat.lt_trans hp hi)]; exact hx⟩
        · intro a b hab x
          rcases helems elems[a] (List.getElem_mem a.isLt) with ⟨hpa, _, _, _⟩
          rcases helems elems[b] (List.getElem_mem b.isLt) with ⟨hpb, _, _, _⟩
          rw [evalSDDAt_append_prefix l₁ l₂ x elems[a].1 (Nat.lt_trans hpa hi),
            evalSDDAt_append_prefix l₁ l₂ x elems[b].1 (Nat.lt_trans hpb hi)]
          exact hexcl a b hab x
        · intro x; rcases hexh x with ⟨e, he, hx⟩
          rcases helems e he with ⟨hp, _, _, _⟩
          exact ⟨e, he, by rw [evalSDDAt_append_prefix l₁ l₂ x e.1 (Nat.lt_trans hp hi)]; exact hx⟩

/-- Every vertex satisfying `RespectsSubtree nodes v i` semantically depends only on `v.vars`. -/
theorem RespectsSubtree.dependsOnlyOn {n : Nat} {nodes : List (SDDNode n)} {v : Vtree n} {i : Nat}
    (h : RespectsSubtree nodes v i) : DependsOnlyOn (fun x => evalSDDAt nodes x i) v.vars := by
  induction i using Nat.strong_induction_on generalizing v with
  | h i ih =>
    rw [RespectsSubtree] at h
    cases hnd : nodes[i]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h
      cases nd with
      | const b => intro x y _; dsimp only; rw [evalSDDAt_const _ _ hnd, evalSDDAt_const _ _ hnd]
      | lit w pos =>
        intro x y hagree; dsimp only
        rw [evalSDDAt_lit _ _ hnd, evalSDDAt_lit _ _ hnd, hagree w h]
      | decomp u elems =>
        rcases h with ⟨hsub, l, r, rfl, helems, _⟩
        have hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i := fun e he => by
          rcases helems e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
        intro x y hagree; dsimp only
        rw [evalSDDAt_decomp hnd hlt, evalSDDAt_decomp hnd hlt]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
        constructor <;> rintro ⟨e, he, hpv, hsv⟩ <;> rcases helems e he with ⟨hp, hs, hpl, hsr⟩
        · have hlSub : l.vars ⊆ v.vars := Finset.subset_union_left.trans hsub.vars_subset
          have hrSub : r.vars ⊆ v.vars := Finset.subset_union_right.trans hsub.vars_subset
          exact ⟨e, he, (ih e.1 hp hpl x y (fun w hw => hagree w (hlSub hw))).symm.trans hpv,
            (ih e.2 hs hsr x y (fun w hw => hagree w (hrSub hw))).symm.trans hsv⟩
        · have hlSub : l.vars ⊆ v.vars := Finset.subset_union_left.trans hsub.vars_subset
          have hrSub : r.vars ⊆ v.vars := Finset.subset_union_right.trans hsub.vars_subset
          exact ⟨e, he, (ih e.1 hp hpl x y (fun w hw => hagree w (hlSub hw))).trans hpv,
            (ih e.2 hs hsr x y (fun w hw => hagree w (hrSub hw))).trans hsv⟩

/-! ## Section 3: Cofactors, Fundamental `(X, Y)`-Partition Uniqueness & Size Lower Bounds -/

/-- `X`-cofactor of `f` obtained by fixing all variables in `X` to match `a` and leaving variables
outside `X` free to take values from `y`. -/
def cofactorOn {n : Nat} (X : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (a : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun y => f (fun v => if v ∈ X then a v else y v)

/-- Stitching two assignments `a` on `X` and `y` outside `X`. -/
def spliceAssign {n : Nat} (X : Finset (Fin n)) (a y : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ X then a v else y v

/-- If `f` depends only on `X`, then `f (spliceAssign X a y) = f a`. -/
theorem dependsOnlyOn_splice_left {n : Nat} {X : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (hf : DependsOnlyOn f X) (a y : Fin n → Bool) : f (spliceAssign X a y) = f a :=
  hf _ _ fun v hv => by simp [spliceAssign, hv]

/-- If `f` depends only on `Y` disjoint from `X`, then `f (spliceAssign X a y) = f y`. -/
theorem dependsOnlyOn_splice_right {n : Nat} {X Y : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (hdisj : Disjoint X Y) (hf : DependsOnlyOn f Y) (a y : Fin n → Bool) :
    f (spliceAssign X a y) = f y :=
  hf _ _ fun v hv => by
    have hvNot : v ∉ X := Finset.disjoint_right.1 hdisj hv
    simp [spliceAssign, hvNot]

/-- **Fundamental Partition Evaluation Lemma:** in any `(X, Y)`-partition `elems` (compressed or
uncompressed) of `f` with `Disjoint X Y`, whenever prime `e.1` holds at `a`, the `X`-cofactor
`cofactorOn X f a` equals the sub `evalSDDAt nodes · e.2` identically! -/
theorem partition_cofactor_eq_sub {n : Nat} {nodes : List (SDDNode n)} {X Y : Finset (Fin n)}
    (hdisj : Disjoint X Y) {i : Nat} {u : Vtree n} {elems : List (Nat × Nat)}
    (hnd : nodes[i]? = some (.decomp u elems))
    (hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i)
    (hdepP : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.1) X)
    (hdepS : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.2) Y)
    (hpart : IsPartition nodes elems)
    {e : Nat × Nat} (he : e ∈ elems) {a : Fin n → Bool}
    (hpa : evalSDDAt nodes a e.1 = true) :
    cofactorOn X (fun x => evalSDDAt nodes x i) a = fun y => evalSDDAt nodes y e.2 := by
  funext y
  change evalSDDAt nodes (spliceAssign X a y) i = evalSDDAt nodes y e.2
  rw [evalSDDAt_decomp hnd hlt]
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨e', he', hp', hs'⟩
    rw [dependsOnlyOn_splice_left (hdepP e' he') a y] at hp'
    rw [dependsOnlyOn_splice_right hdisj (hdepS e' he') a y] at hs'
    rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
    rcases List.getElem_of_mem he' with ⟨idx', hidx', rfl⟩
    have heqIdx : idx = idx' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hpart.2.1 ⟨idx, hidx⟩ ⟨idx', hidx'⟩ hlt' a ⟨hpa, hp'⟩
      · exact hpart.2.1 ⟨idx', hidx'⟩ ⟨idx, hidx⟩ hgt' a ⟨hp', hpa⟩
    subst heqIdx; exact hs'
  · intro hsy
    refine ⟨e, he, ?_, ?_⟩
    · rw [dependsOnlyOn_splice_left (hdepP e he) a y]; exact hpa
    · rw [dependsOnlyOn_splice_right hdisj (hdepS e he) a y]; exact hsy

/-- **General Partition Lower Bound (Uncompressed & Compressed):** if a Boolean function `f`
represented by a decomposition node at `(X, Y)` admits `M` assignments with pairwise distinct
`X`-cofactors, then `M ≤ elems.length`! -/
theorem partition_size_ge_distinct_cofactors {n : Nat} {nodes : List (SDDNode n)}
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {i : Nat} {u : Vtree n} {elems : List (Nat × Nat)}
    (hnd : nodes[i]? = some (.decomp u elems))
    (hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i)
    (hdepP : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.1) X)
    (hdepS : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.2) Y)
    (hpart : IsPartition nodes elems)
    {α : Type} [Fintype α] (witness : α → (Fin n → Bool))
    (hdist : Function.Injective fun k => cofactorOn X (fun x => evalSDDAt nodes x i) (witness k)) :
    Fintype.card α ≤ elems.length := by
  have hpick : ∀ k : α, ∃ idx : Fin elems.length, evalSDDAt nodes (witness k) elems[idx].1 = true := fun k => by
    rcases hpart.2.2 (witness k) with ⟨e, he, hpe⟩; rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, hpe⟩
  choose g hg using hpick
  have hinj : Function.Injective g := fun k₁ k₂ heq => hdist (by
    have h1 := partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem (g k₁).isLt) (hg k₁)
    have h2 := partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem (g k₂).isLt) (hg k₂)
    dsimp only; rw [h1, h2, heq])
  simpa using Fintype.card_le_of_injective g hinj

/-- **Compressed Partition Characterization:** in a compressed `(X, Y)`-partition of `f`, prime `p`
holds at `a` iff the `X`-cofactor `cofactorOn X f a` equals its paired sub `s`. -/
theorem compressed_partition_prime_iff_cofactor {n : Nat} {nodes : List (SDDNode n)}
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {i : Nat} {u : Vtree n} {elems : List (Nat × Nat)}
    (hnd : nodes[i]? = some (.decomp u elems))
    (hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i)
    (hdepP : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.1) X)
    (hdepS : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.2) Y)
    (hpart : IsPartition nodes elems)
    (hcomp : ∀ a b : Fin elems.length, a.val < b.val →
      ∃ x, evalSDDAt nodes x elems[a].2 ≠ evalSDDAt nodes x elems[b].2)
    {e : Nat × Nat} (he : e ∈ elems) (a : Fin n → Bool) :
    evalSDDAt nodes a e.1 = true ↔
      cofactorOn X (fun x => evalSDDAt nodes x i) a = fun y => evalSDDAt nodes y e.2 := by
  refine ⟨partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart he, fun hcof => ?_⟩
  rcases hpart.2.2 a with ⟨e', he', hpa'⟩
  have hsubEq : (fun y => evalSDDAt nodes y e.2) = (fun y => evalSDDAt nodes y e'.2) :=
    hcof.symm.trans (partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart he' hpa')
  rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩; rcases List.getElem_of_mem he' with ⟨idx', hidx', rfl⟩
  have heqIdx : idx = idx' := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · rcases hcomp ⟨idx, hidx⟩ ⟨idx', hidx'⟩ hlt' with ⟨y, hy⟩; exact hy (congrFun hsubEq y)
    · rcases hcomp ⟨idx', hidx'⟩ ⟨idx, hidx⟩ hgt' with ⟨y, hy⟩; exact hy (congrFun hsubEq.symm y)
  subst heqIdx; exact hpa'

/-- **Exact Compressed Partition Size Formula:** the number of elements in a compressed
`(X, Y)`-partition of `f` equals the exact cardinality of the set of distinct `X`-cofactors of `f`. -/
theorem compressed_partition_size_eq_cofactors {n : Nat} {nodes : List (SDDNode n)}
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {i : Nat} {u : Vtree n} {elems : List (Nat × Nat)}
    (hnd : nodes[i]? = some (.decomp u elems))
    (hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i)
    (hdepP : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.1) X)
    (hdepS : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt nodes x e.2) Y)
    (hpart : IsPartition nodes elems)
    (hcomp : ∀ a b : Fin elems.length, a.val < b.val →
      ∃ x, evalSDDAt nodes x elems[a].2 ≠ evalSDDAt nodes x elems[b].2) :
    elems.length = (Finset.univ.image (cofactorOn X (fun x => evalSDDAt nodes x i))).card := by
  let subFn : Fin elems.length → ((Fin n → Bool) → Bool) := fun k y => evalSDDAt nodes y elems[k].2
  have hinj : Function.Injective subFn := fun a b heq => Fin.ext (by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · rcases hcomp a b hlt' with ⟨y, hy⟩; exact hy (congrFun heq y)
    · rcases hcomp b a hgt' with ⟨y, hy⟩; exact hy (congrFun heq.symm y))
  have himg : Finset.univ.image subFn = Finset.univ.image (cofactorOn X (fun x => evalSDDAt nodes x i)) := by
    ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨k, rfl⟩; rcases hpart.1 elems[k] (List.getElem_mem k.isLt) with ⟨a, ha⟩
      exact ⟨a, partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem k.isLt) ha⟩
    · rintro ⟨a, rfl⟩; rcases hpart.2.2 a with ⟨e, he, hpa⟩; rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, (partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem hidx) hpa).symm⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Fundamental Compressed `(X, Y)`-Partition Uniqueness Theorem (XCD '12):**
any two compressed `(X, Y)`-partitions of semantically equal functions have identical length and
admit a permutation matching every `(prime, sub)` pair semantically! -/
theorem compressed_partition_unique {n : Nat} {nodes₁ nodes₂ : List (SDDNode n)}
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {i₁ i₂ : Nat} {u₁ u₂ : Vtree n} {elems₁ elems₂ : List (Nat × Nat)}
    (hnd₁ : nodes₁[i₁]? = some (.decomp u₁ elems₁)) (hnd₂ : nodes₂[i₂]? = some (.decomp u₂ elems₂))
    (hlt₁ : ∀ e ∈ elems₁, e.1 < i₁ ∧ e.2 < i₁) (hlt₂ : ∀ e ∈ elems₂, e.1 < i₂ ∧ e.2 < i₂)
    (hdepP₁ : ∀ e ∈ elems₁, DependsOnlyOn (fun x => evalSDDAt nodes₁ x e.1) X)
    (hdepS₁ : ∀ e ∈ elems₁, DependsOnlyOn (fun x => evalSDDAt nodes₁ x e.2) Y)
    (hdepP₂ : ∀ e ∈ elems₂, DependsOnlyOn (fun x => evalSDDAt nodes₂ x e.1) X)
    (hdepS₂ : ∀ e ∈ elems₂, DependsOnlyOn (fun x => evalSDDAt nodes₂ x e.2) Y)
    (hpart₁ : IsPartition nodes₁ elems₁) (hpart₂ : IsPartition nodes₂ elems₂)
    (hcomp₁ : ∀ a b : Fin elems₁.length, a.val < b.val →
      ∃ x, evalSDDAt nodes₁ x elems₁[a].2 ≠ evalSDDAt nodes₁ x elems₁[b].2)
    (hcomp₂ : ∀ a b : Fin elems₂.length, a.val < b.val →
      ∃ x, evalSDDAt nodes₂ x elems₂[a].2 ≠ evalSDDAt nodes₂ x elems₂[b].2)
    (heval : ∀ x, evalSDDAt nodes₁ x i₁ = evalSDDAt nodes₂ x i₂) :
    ∃ (hlen : elems₁.length = elems₂.length) (σ : Equiv.Perm (Fin elems₁.length)),
      ∀ k : Fin elems₁.length,
        (∀ x, evalSDDAt nodes₁ x elems₁[k].1 = evalSDDAt nodes₂ x (elems₂[(σ k).val]'(hlen ▸ (σ k).isLt)).1) ∧
        (∀ x, evalSDDAt nodes₁ x elems₁[k].2 = evalSDDAt nodes₂ x (elems₂[(σ k).val]'(hlen ▸ (σ k).isLt)).2) := by
  have hfEq : (fun x => evalSDDAt nodes₁ x i₁) = (fun x => evalSDDAt nodes₂ x i₂) := funext heval
  have hlen : elems₁.length = elems₂.length := by
    rw [compressed_partition_size_eq_cofactors hdisj hnd₁ hlt₁ hdepP₁ hdepS₁ hpart₁ hcomp₁,
      compressed_partition_size_eq_cofactors hdisj hnd₂ hlt₂ hdepP₂ hdepS₂ hpart₂ hcomp₂, hfEq]
  have hmatch : ∀ k : Fin elems₁.length, ∃ j : Fin elems₁.length,
      (fun y => evalSDDAt nodes₁ y elems₁[k].2) =
        (fun y => evalSDDAt nodes₂ y (elems₂[j.val]'(hlen ▸ j.isLt)).2) := fun k => by
    rcases hpart₁.1 elems₁[k] (List.getElem_mem k.isLt) with ⟨a, ha⟩
    have hc1 := partition_cofactor_eq_sub hdisj hnd₁ hlt₁ hdepP₁ hdepS₁ hpart₁ (List.getElem_mem k.isLt) ha
    rcases hpart₂.2.2 a with ⟨e₂, he₂, ha₂⟩; rcases List.getElem_of_mem he₂ with ⟨idx, hidx, rfl⟩
    have hc2 := partition_cofactor_eq_sub hdisj hnd₂ hlt₂ hdepP₂ hdepS₂ hpart₂ (List.getElem_mem hidx) ha₂
    exact ⟨⟨idx, hlen ▸ hidx⟩, by
      change (fun y => evalSDDAt nodes₁ y elems₁[k.val].2) = fun y => evalSDDAt nodes₂ y elems₂[idx].2
      rw [← hc1, hfEq, hc2]⟩
  choose f hf using hmatch
  have hinj : Function.Injective f := fun k₁ k₂ heq => Fin.ext (by
    by_contra hne
    have hsubEq : (fun y => evalSDDAt nodes₁ y elems₁[k₁].2) =
        (fun y => evalSDDAt nodes₁ y elems₁[k₂].2) := by rw [hf k₁, hf k₂, heq]
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · rcases hcomp₁ k₁ k₂ hlt' with ⟨y, hy⟩; exact hy (congrFun hsubEq y)
    · rcases hcomp₁ k₂ k₁ hgt' with ⟨y, hy⟩; exact hy (congrFun hsubEq.symm y))
  let σ : Equiv.Perm (Fin elems₁.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  refine ⟨hlen, σ, fun k => ?_⟩
  have hsubK : (fun y => evalSDDAt nodes₁ y elems₁[k.val].2) =
      (fun y => evalSDDAt nodes₂ y (elems₂[(σ k).val]'(hlen ▸ (σ k).isLt)).2) := hf k
  refine ⟨fun a => Bool.eq_iff_iff.2 ?_, fun y => congrFun hsubK y⟩
  change evalSDDAt nodes₁ a elems₁[k.val].1 = true ↔
    evalSDDAt nodes₂ a (elems₂[(σ k).val]'(hlen ▸ (σ k).isLt)).1 = true
  rw [compressed_partition_prime_iff_cofactor hdisj hnd₁ hlt₁ hdepP₁ hdepS₁ hpart₁ hcomp₁ (List.getElem_mem k.isLt) a,
    compressed_partition_prime_iff_cofactor hdisj hnd₂ hlt₂ hdepP₂ hdepS₂ hpart₂ hcomp₂
      (List.getElem_mem (hlen ▸ (σ k).isLt)) a, hfEq, hsubK]

/-! ## Section 4: Xue–Choi–Darwiche (`2012`) Flagship Canonicity Theorems -/

/-- Canonical recursive structural isomorphism between vertices `i₁` in `G₁` and `i₂` in `G₂`:
matching leaf kinds (`const`/`lit`), identical vtree node `u` at every decomposition node, and
a permutation of `(prime, sub)` elements recursively matching every prime and sub. -/
def CanonicalEquiv {n : Nat} (G₁ G₂ : SDD n) (i₁ i₂ : Nat) : Prop :=
  match G₁.nodes[i₁]?, G₂.nodes[i₂]? with
  | some (.const b₁), some (.const b₂) => b₁ = b₂
  | some (.lit v₁ p₁), some (.lit v₂ p₂) => v₁ = v₂ ∧ p₁ = p₂
  | some (.decomp u₁ elems₁), some (.decomp u₂ elems₂) =>
      u₁ = u₂ ∧
      ∃ (hlen : elems₁.length = elems₂.length) (σ : Equiv.Perm (Fin elems₁.length)),
        ∀ k : Fin elems₁.length,
          let e₁ := elems₁[k]
          let e₂ := elems₂[(σ k).val]'(hlen ▸ (σ k).isLt)
          ∃ (_hp : e₁.1 < i₁) (_hs : e₁.2 < i₁),
            CanonicalEquiv G₁ G₂ e₁.1 e₂.1 ∧ CanonicalEquiv G₁ G₂ e₁.2 e₂.2
  | _, _ => False
termination_by i₁

/-- Soundness of `CanonicalEquiv`: canonically isomorphic vertices compute identical Boolean
functions. -/
theorem canonicalEquiv_eval {n : Nat} {G₁ G₂ : SDD n} (hwf₂ : G₂.WellFormed)
    {i₁ i₂ : Nat} (heq : CanonicalEquiv G₁ G₂ i₁ i₂) :
    ∀ x : Fin n → Bool, evalSDDAt G₁.nodes x i₁ = evalSDDAt G₂.nodes x i₂ := by
  induction i₁ using Nat.strong_induction_on generalizing i₂ with
  | h i₁ ih =>
    rw [CanonicalEquiv] at heq
    cases h1 : G₁.nodes[i₁]? with
    | none => simp [h1] at heq
    | some nd₁ =>
      cases h2 : G₂.nodes[i₂]? with
      | none => simp [h1, h2] at heq
      | some nd₂ =>
        simp only [h1, h2] at heq
        cases nd₁ <;> cases nd₂ <;> try exact False.elim heq
        · subst heq; intro x; rw [evalSDDAt_const _ _ h1, evalSDDAt_const _ _ h2]
        · rcases heq with ⟨rfl, rfl⟩; intro x; rw [evalSDDAt_lit _ _ h1, evalSDDAt_lit _ _ h2]
        · rename_i u₁ elems₁ u₂ elems₂
          rcases heq with ⟨rfl, hlen, σ, hrec⟩
          have hlt₁ : ∀ e ∈ elems₁, e.1 < i₁ ∧ e.2 < i₁ := fun e he => by
            rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
            rcases hrec ⟨k, hk⟩ with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
          have hlt₂ : ∀ e ∈ elems₂, e.1 < i₂ ∧ e.2 < i₂ := hwf₂.2 i₂ u₁ elems₂ h2
          intro x; rw [evalSDDAt_decomp h1 hlt₁, evalSDDAt_decomp h2 hlt₂]
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
          constructor
          · rintro ⟨e₁, he₁, hp₁, hs₁⟩
            rcases List.getElem_of_mem he₁ with ⟨k, hk, rfl⟩
            rcases hrec ⟨k, hk⟩ with ⟨hp, hs, heqp, heqs⟩
            refine ⟨elems₂[(σ ⟨k, hk⟩).val]'(hlen ▸ (σ ⟨k, hk⟩).isLt),
              List.getElem_mem _, ?_, ?_⟩
            · rw [← ih _ hp heqp x]; exact hp₁
            · rw [← ih _ hs heqs x]; exact hs₁
          · rintro ⟨e₂, he₂, hp₂, hs₂⟩
            rcases List.getElem_of_mem he₂ with ⟨j, hj, rfl⟩
            let k := σ.symm ⟨j, hlen.symm ▸ hj⟩
            rcases hrec k with ⟨hp, hs, heqp, heqs⟩
            have hσk : (σ k).val = j := by simp [k]
            have he2Eq : elems₂[(σ k).val]'(hlen ▸ (σ k).isLt) = elems₂[j]'hj := by
              congr 1
            refine ⟨elems₁[k], List.getElem_mem k.isLt, ?_, ?_⟩
            · rw [ih _ hp heqp x, he2Eq]; exact hp₂
            · rw [ih _ hs heqs x, he2Eq]; exact hs₂

/-- Key structural lemma for trimmed compressed SDDs: every decomposition vertex `decomp (.node l r) elems`
has essential variables on BOTH `l.vars` and `r.vars`, forcing `u = v.lowestCover (essVars f)` and
`2 ≤ (essVars f).card`. -/
theorem trimmed_compressed_decomp_spec {n : Nat} {v : Vtree n} (hv : v.IsValid)
    {G : SDD n} (hcomp : IsCompressedSDD G) (htrim : IsTrimmedSDD G)
    {i : Nat} {u : Vtree n} {elems : List (Nat × Nat)}
    (hnd : G.nodes[i]? = some (.decomp u elems))
    (hresp : RespectsSubtree G.nodes v i) :
    let f := fun x => evalSDDAt G.nodes x i
    (essVars f).Nonempty ∧ 2 ≤ (essVars f).card ∧ u = v.lowestCover (essVars f) := by
  have hresp' := hresp; rw [RespectsSubtree, hnd] at hresp'
  rcases hresp' with ⟨hsub, l, r, rfl, helems, hpart⟩
  have hdisj : Disjoint l.vars r.vars := (hsub.isValid hv).2.2
  have hlt : ∀ e ∈ elems, e.1 < i ∧ e.2 < i := fun e he => by
    rcases helems e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
  have hdepP : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt G.nodes x e.1) l.vars := fun e he => by
    rcases helems e he with ⟨_, _, hpl, _⟩; exact hpl.dependsOnlyOn
  have hdepS : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt G.nodes x e.2) r.vars := fun e he => by
    rcases helems e he with ⟨_, _, _, hsr⟩; exact hsr.dependsOnlyOn
  have hessSub : essVars (fun x => evalSDDAt G.nodes x i) ⊆ (Vtree.node l r).vars :=
    essVars_subset_of_dependsOnlyOn (RespectsSubtree.dependsOnlyOn (by
      rw [RespectsSubtree, hnd]; exact ⟨Vtree.Subtree.refl _, l, r, rfl, helems, hpart⟩))
  rcases htrim i (.node l r) elems hnd with ⟨hlen2, eNC, heNC, y₁, y₂, hyNC⟩
  have hR_nonempty : (essVars (fun x => evalSDDAt G.nodes x i) ∩ r.vars).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hessSubL : essVars (fun x => evalSDDAt G.nodes x i) ⊆ l.vars := fun w hw => by
      rcases Finset.mem_union.1 (hessSub hw) with hwL | hwR
      · exact hwL
      · exfalso; have : w ∈ essVars (fun x => evalSDDAt G.nodes x i) ∩ r.vars := Finset.mem_inter.2 ⟨hw, hwR⟩
        simp [hempty] at this
    rcases hpart.1 eNC heNC with ⟨a, ha⟩
    have hcof := partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart heNC ha
    have heq : evalSDDAt G.nodes (spliceAssign l.vars a y₁) i =
        evalSDDAt G.nodes (spliceAssign l.vars a y₂) i :=
      dependsOnlyOn_essVars (fun x => evalSDDAt G.nodes x i) _ _ fun w hw => by simp [spliceAssign, hessSubL hw]
    exact hyNC ((congrFun hcof y₁).symm.trans (heq.trans (congrFun hcof y₂)))
  have hL_nonempty : (essVars (fun x => evalSDDAt G.nodes x i) ∩ l.vars).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hessSubR : essVars (fun x => evalSDDAt G.nodes x i) ⊆ r.vars := fun w hw => by
      rcases Finset.mem_union.1 (hessSub hw) with hwL | hwR
      · exfalso; have : w ∈ essVars (fun x => evalSDDAt G.nodes x i) ∩ l.vars := Finset.mem_inter.2 ⟨hw, hwL⟩
        simp [hempty] at this
      · exact hwR
    have h0Lt : 0 < elems.length := by omega
    have h1Lt : 1 < elems.length := by omega
    rcases hpart.1 elems[0] (List.getElem_mem h0Lt) with ⟨a₀, ha₀⟩
    rcases hpart.1 elems[1] (List.getElem_mem h1Lt) with ⟨a₁, ha₁⟩
    rcases hcomp i (.node l r) elems hnd ⟨0, h0Lt⟩ ⟨1, h1Lt⟩ Nat.zero_lt_one with ⟨y, hy⟩
    have hc0 := congrFun (partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem h0Lt) ha₀) y
    have hc1 := congrFun (partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem h1Lt) ha₁) y
    have heq : evalSDDAt G.nodes (spliceAssign l.vars a₀ y) i =
        evalSDDAt G.nodes (spliceAssign l.vars a₁ y) i :=
      dependsOnlyOn_essVars (fun x => evalSDDAt G.nodes x i) _ _ fun w hw => by
        simp [spliceAssign, Finset.disjoint_right.1 hdisj (hessSubR hw)]
    exact hy (hc0.symm.trans (heq.trans hc1))
  rcases hL_nonempty with ⟨wL, hwL⟩; rcases Finset.mem_inter.1 hwL with ⟨hwL_ess, hwL_l⟩
  rcases hR_nonempty with ⟨wR, hwR⟩; rcases Finset.mem_inter.1 hwR with ⟨hwR_ess, hwR_r⟩
  have hneLR : wL ≠ wR := fun heq => Finset.disjoint_left.1 hdisj hwL_l (heq ▸ hwR_r)
  have hcard2 : 2 ≤ (essVars (fun x => evalSDDAt G.nodes x i)).card := by
    have hpair : ({wL, wR} : Finset (Fin n)) ⊆ essVars (fun x => evalSDDAt G.nodes x i) := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    simpa [Finset.card_pair hneLR] using Finset.card_le_card hpair
  exact ⟨⟨wL, hwL_ess⟩, hcard2, Vtree.eq_lowestCover_of_split hv hsub ⟨wL, hwL_ess⟩ hessSub
    ⟨wL, Finset.mem_inter.2 ⟨hwL_ess, hwL_l⟩⟩ ⟨wR, Finset.mem_inter.2 ⟨hwR_ess, hwR_r⟩⟩⟩

/-- **Flagship Theorem 1 (Xue–Choi–Darwiche '12, Compressed & Trimmed SDD Canonicity):**
two compressed, trimmed SDDs `G₁` and `G₂` respecting the same valid vtree `v` compute the same
Boolean function iff they are canonically isomorphic (`CanonicalEquiv G₁ G₂ G₁.root G₂.root`). -/
theorem xcd12_compressed_trimmed_sdd_canonicity {n : Nat} {v : Vtree n} {G₁ G₂ : SDD n}
    (h1 : IsSDDRespecting v G₁) (h2 : IsSDDRespecting v G₂)
    (hc1 : IsCompressedSDD G₁) (hc2 : IsCompressedSDD G₂)
    (ht1 : IsTrimmedSDD G₁) (ht2 : IsTrimmedSDD G₂) :
    (∀ x : Fin n → Bool, evalSDD G₁ x = evalSDD G₂ x) ↔
      CanonicalEquiv G₁ G₂ G₁.root G₂.root := by
  refine ⟨fun heval => ?_, fun hcan x => canonicalEquiv_eval h2.2.1 hcan x⟩
  have hrec : ∀ (i₁ : Nat) (w : Vtree n), w.IsValid → ∀ (i₂ : Nat),
      RespectsSubtree G₁.nodes w i₁ → RespectsSubtree G₂.nodes w i₂ →
      (∀ x, evalSDDAt G₁.nodes x i₁ = evalSDDAt G₂.nodes x i₂) → CanonicalEquiv G₁ G₂ i₁ i₂ := by
    intro i₁; induction i₁ using Nat.strong_induction_on with
    | h i₁ ih =>
      intro w hw i₂ hr1 hr2 hev
      have hfEq : (fun x => evalSDDAt G₁.nodes x i₁) = (fun x => evalSDDAt G₂.nodes x i₂) := funext hev
      have hr1' := hr1; have hr2' := hr2; rw [RespectsSubtree] at hr1' hr2'; rw [CanonicalEquiv]
      cases hnd1 : G₁.nodes[i₁]? with
      | none => simp [hnd1] at hr1'
      | some nd1 =>
        cases hnd2 : G₂.nodes[i₂]? with
        | none => simp [hnd2] at hr2'
        | some nd2 =>
          simp only [hnd1] at hr1'; simp only [hnd2] at hr2'; dsimp only
          cases nd1 with
          | const b1 =>
            have hess1 : essVars (fun x => evalSDDAt G₁.nodes x i₁) = ∅ :=
              (essVars_empty_iff_const _).2 ⟨b1, fun _ => evalSDDAt_const _ _ hnd1⟩
            cases nd2 with
            | const b2 =>
              have := hev (fun _ => false); rwa [evalSDDAt_const _ _ hnd1, evalSDDAt_const _ _ hnd2] at this
            | lit v2 pos2 =>
              have hess2 : essVars (fun x => evalSDDAt G₂.nodes x i₂) = {v2} :=
                (essVars_singleton_iff_lit _ v2).2 ⟨pos2, fun _ => evalSDDAt_lit _ _ hnd2⟩
              rw [hfEq, hess2] at hess1; exact absurd hess1 (Finset.singleton_ne_empty v2)
            | decomp _ _ =>
              have hcard := (trimmed_compressed_decomp_spec hw hc2 ht2 hnd2 hr2).2.1
              rw [← hfEq, hess1, Finset.card_empty] at hcard; omega
          | lit v1 pos1 =>
            have hess1 : essVars (fun x => evalSDDAt G₁.nodes x i₁) = {v1} :=
              (essVars_singleton_iff_lit _ v1).2 ⟨pos1, fun _ => evalSDDAt_lit _ _ hnd1⟩
            cases nd2 with
            | const b2 =>
              have hess2 : essVars (fun x => evalSDDAt G₂.nodes x i₂) = ∅ :=
                (essVars_empty_iff_const _).2 ⟨b2, fun _ => evalSDDAt_const _ _ hnd2⟩
              rw [hfEq, hess2] at hess1; exact absurd hess1.symm (Finset.singleton_ne_empty v1)
            | lit v2 pos2 =>
              have hess2 : essVars (fun x => evalSDDAt G₂.nodes x i₂) = {v2} :=
                (essVars_singleton_iff_lit _ v2).2 ⟨pos2, fun _ => evalSDDAt_lit _ _ hnd2⟩
              have hvEq : v1 = v2 := Finset.singleton_injective (hess1.symm.trans (hfEq ▸ hess2)); subst hvEq
              refine ⟨rfl, ?_⟩
              have := hev (fun _ => true); rw [evalSDDAt_lit _ _ hnd1, evalSDDAt_lit _ _ hnd2] at this
              cases pos1 <;> cases pos2 <;> simp at this ⊢
            | decomp _ _ =>
              have hcard := (trimmed_compressed_decomp_spec hw hc2 ht2 hnd2 hr2).2.1
              rw [← hfEq, hess1, Finset.card_singleton] at hcard; omega
          | decomp u1 elems1 =>
            have hsp1 := trimmed_compressed_decomp_spec hw hc1 ht1 hnd1 hr1
            cases nd2 with
            | const b2 =>
              have hess2 : essVars (fun x => evalSDDAt G₂.nodes x i₂) = ∅ :=
                (essVars_empty_iff_const _).2 ⟨b2, fun _ => evalSDDAt_const _ _ hnd2⟩
              have hcard := hsp1.2.1; rw [hfEq, hess2, Finset.card_empty] at hcard; omega
            | lit v2 pos2 =>
              have hess2 : essVars (fun x => evalSDDAt G₂.nodes x i₂) = {v2} :=
                (essVars_singleton_iff_lit _ v2).2 ⟨pos2, fun _ => evalSDDAt_lit _ _ hnd2⟩
              have hcard := hsp1.2.1; rw [hfEq, hess2, Finset.card_singleton] at hcard; omega
            | decomp u2 elems2 =>
              have hsp2 := trimmed_compressed_decomp_spec hw hc2 ht2 hnd2 hr2
              have huEq : u1 = u2 := hsp1.2.2.trans (by rw [hfEq]; exact hsp2.2.2.symm); subst huEq
              rcases hr1' with ⟨hsub1, l, r, rfl, helems1, hpart1⟩
              rcases hr2' with ⟨_, l', r', hlrEq, helems2, hpart2⟩; cases hlrEq
              have hvalidLR : (Vtree.node l r).IsValid := hsub1.isValid hw
              have huniq := compressed_partition_unique hvalidLR.2.2 hnd1 hnd2
                (fun e he => by rcases helems1 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩)
                (fun e he => by rcases helems2 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩)
                (fun e he => by rcases helems1 e he with ⟨_, _, hpl, _⟩; exact hpl.dependsOnlyOn)
                (fun e he => by rcases helems1 e he with ⟨_, _, _, hsr⟩; exact hsr.dependsOnlyOn)
                (fun e he => by rcases helems2 e he with ⟨_, _, hpl, _⟩; exact hpl.dependsOnlyOn)
                (fun e he => by rcases helems2 e he with ⟨_, _, _, hsr⟩; exact hsr.dependsOnlyOn)
                hpart1 hpart2 (hc1 i₁ _ elems1 hnd1) (hc2 i₂ _ elems2 hnd2) hev
              rcases huniq with ⟨hlen, σ, hmatch⟩
              refine ⟨rfl, hlen, σ, fun k => ?_⟩
              rcases helems1 elems1[k] (List.getElem_mem k.isLt) with ⟨hp1, hs1, hpl1, hsr1⟩
              rcases helems2 (elems2[(σ k).val]'(hlen ▸ (σ k).isLt)) (List.getElem_mem _) with ⟨_, _, hpl2, hsr2⟩
              exact ⟨hp1, hs1, ih _ hp1 l hvalidLR.1 _ hpl1 hpl2 (hmatch k).1,
                ih _ hs1 r hvalidLR.2.1 _ hsr1 hsr2 (hmatch k).2⟩
  exact hrec G₁.root v h1.1 G₂.root h1.2.2 h2.2.2 heval

/-- **Flagship Theorem 2 (Xue–Choi–Darwiche '12, Compressed & Normalized SDD Canonicity):**
two compressed, normalized SDDs `G₁` and `G₂` for the same valid vtree `v` (where constant
functions are represented by `.const b` rather than a singleton constant decomposition) compute
the same Boolean function iff they are canonically isomorphic! -/
theorem xcd12_compressed_normalized_sdd_canonicity {n : Nat} {v : Vtree n} {G₁ G₂ : SDD n}
    (h1 : IsNormalizedSDD v G₁) (h2 : IsNormalizedSDD v G₂)
    (hc1 : IsCompressedSDD G₁) (hc2 : IsCompressedSDD G₂)
    (hnoConst1 : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      G₁.nodes[i]? = some (SDDNode.decomp u elems) → 2 ≤ elems.length)
    (hnoConst2 : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      G₂.nodes[i]? = some (SDDNode.decomp u elems) → 2 ≤ elems.length) :
    (∀ x : Fin n → Bool, evalSDD G₁ x = evalSDD G₂ x) ↔ CanonicalEquiv G₁ G₂ G₁.root G₂.root := by
  refine ⟨fun heval => ?_, fun hcan x => canonicalEquiv_eval h2.2.1 hcan x⟩
  have hrec : ∀ (i₁ : Nat) (w : Vtree n), w.IsValid → ∀ (i₂ : Nat),
      IsNormalizedAt G₁.nodes w i₁ → IsNormalizedAt G₂.nodes w i₂ →
      (∀ x, evalSDDAt G₁.nodes x i₁ = evalSDDAt G₂.nodes x i₂) → CanonicalEquiv G₁ G₂ i₁ i₂ := by
    intro i₁; induction i₁ using Nat.strong_induction_on with
    | h i₁ ih =>
      intro w hw i₂ hn1 hn2 hev
      have hn1' := hn1; have hn2' := hn2; rw [IsNormalizedAt] at hn1' hn2'; rw [CanonicalEquiv]
      cases hnd1 : G₁.nodes[i₁]? with
      | none => simp [hnd1] at hn1'
      | some nd1 =>
        cases hnd2 : G₂.nodes[i₂]? with
        | none => simp [hnd2] at hn2'
        | some nd2 =>
          simp only [hnd1] at hn1'; simp only [hnd2] at hn2'; dsimp only
          have hnotConstDecomp : ∀ {G : SDD n} {i : Nat} {u : Vtree n} {elems : List (Nat × Nat)},
              IsCompressedSDD G →
              (∀ (j : Nat) (u' : Vtree n) (es : List (Nat × Nat)),
                G.nodes[j]? = some (SDDNode.decomp u' es) → 2 ≤ es.length) →
              G.nodes[i]? = some (SDDNode.decomp u elems) → IsNormalizedAt G.nodes w i →
              ¬∃ b : Bool, ∀ x, evalSDDAt G.nodes x i = b := by
            intro G i u elems hcg hnc hndG hnG ⟨b, hb⟩; rw [IsNormalizedAt, hndG] at hnG
            rcases hnG with ⟨rfl, l, r, rfl, helems, hpart⟩
            have hlen2 := hnc i (.node l r) elems hndG
            have hltG : ∀ e ∈ elems, e.1 < i ∧ e.2 < i := fun e he => by
              rcases helems e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
            have h0Lt : 0 < elems.length := by omega
            have h1Lt : 1 < elems.length := by omega
            rcases hpart.1 elems[0] (List.getElem_mem h0Lt) with ⟨a₀, ha₀⟩
            rcases hpart.1 elems[1] (List.getElem_mem h1Lt) with ⟨a₁, ha₁⟩
            rcases hcg i (.node l r) elems hndG ⟨0, h0Lt⟩ ⟨1, h1Lt⟩ Nat.zero_lt_one with ⟨y, hy⟩
            have hc0 := congrFun (partition_cofactor_eq_sub hw.2.2 hndG hltG
              (fun e he => by rcases helems e he with ⟨_, _, hpl, _⟩; exact hpl.respectsSubtree.dependsOnlyOn)
              (fun e he => by rcases helems e he with ⟨_, _, _, hsr⟩; exact hsr.respectsSubtree.dependsOnlyOn)
              hpart (List.getElem_mem h0Lt) ha₀) y
            have hc1 := congrFun (partition_cofactor_eq_sub hw.2.2 hndG hltG
              (fun e he => by rcases helems e he with ⟨_, _, hpl, _⟩; exact hpl.respectsSubtree.dependsOnlyOn)
              (fun e he => by rcases helems e he with ⟨_, _, _, hsr⟩; exact hsr.respectsSubtree.dependsOnlyOn)
              hpart (List.getElem_mem h1Lt) ha₁) y
            exact hy (hc0.symm.trans (((hb _).trans (hb _).symm).trans hc1))
          cases nd1 with
          | const b1 =>
            cases nd2 with
            | const b2 =>
              have := hev (fun _ => false); rwa [evalSDDAt_const _ _ hnd1, evalSDDAt_const _ _ hnd2] at this
            | lit v2 pos2 =>
              have hF := hev (fun _ => false); have hT := hev (fun _ => true)
              rw [evalSDDAt_const _ _ hnd1, evalSDDAt_lit _ _ hnd2] at hF hT
              cases pos2 <;> simp at hF hT <;> exact absurd (hF.symm.trans hT) (by decide)
            | decomp _ _ =>
              exact absurd ⟨b1, fun x => (hev x).symm.trans (evalSDDAt_const _ _ hnd1)⟩
                (hnotConstDecomp hc2 hnoConst2 hnd2 hn2)
          | lit v1 pos1 =>
            subst hn1'
            cases nd2 with
            | const b2 =>
              have hF := hev (fun _ => false); have hT := hev (fun _ => true)
              rw [evalSDDAt_lit _ _ hnd1, evalSDDAt_const _ _ hnd2] at hF hT
              cases pos1 <;> simp at hF hT <;> exact absurd (hF.symm.trans hT) (by decide)
            | lit v2 pos2 =>
              cases hn2'; refine ⟨rfl, ?_⟩
              have := hev (fun _ => true); rw [evalSDDAt_lit _ _ hnd1, evalSDDAt_lit _ _ hnd2] at this
              cases pos1 <;> cases pos2 <;> simp at this ⊢
            | decomp _ _ => rcases hn2' with ⟨rfl, _, _, hEq, _, _⟩; cases hEq
          | decomp u1 elems1 =>
            rcases hn1' with ⟨rfl, l, r, rfl, helems1, hpart1⟩
            cases nd2 with
            | const b2 =>
              exact absurd ⟨b2, fun x => (hev x).trans (evalSDDAt_const _ _ hnd2)⟩
                (hnotConstDecomp hc1 hnoConst1 hnd1 hn1)
            | lit _ _ => cases hn2'
            | decomp u2 elems2 =>
              rcases hn2' with ⟨rfl, l', r', hlrEq, helems2, hpart2⟩; cases hlrEq
              have huniq := compressed_partition_unique hw.2.2 hnd1 hnd2
                (fun e he => by rcases helems1 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩)
                (fun e he => by rcases helems2 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩)
                (fun e he => by rcases helems1 e he with ⟨_, _, hpl, _⟩; exact hpl.respectsSubtree.dependsOnlyOn)
                (fun e he => by rcases helems1 e he with ⟨_, _, _, hsr⟩; exact hsr.respectsSubtree.dependsOnlyOn)
                (fun e he => by rcases helems2 e he with ⟨_, _, hpl, _⟩; exact hpl.respectsSubtree.dependsOnlyOn)
                (fun e he => by rcases helems2 e he with ⟨_, _, _, hsr⟩; exact hsr.respectsSubtree.dependsOnlyOn)
                hpart1 hpart2 (hc1 i₁ _ elems1 hnd1) (hc2 i₂ _ elems2 hnd2) hev
              rcases huniq with ⟨hlen, σ, hmatch⟩
              refine ⟨rfl, hlen, σ, fun k => ?_⟩
              rcases helems1 elems1[k] (List.getElem_mem k.isLt) with ⟨hp1, hs1, hpl1, hsr1⟩
              rcases helems2 (elems2[(σ k).val]'(hlen ▸ (σ k).isLt)) (List.getElem_mem _) with ⟨_, _, hpl2, hsr2⟩
              exact ⟨hp1, hs1, ih _ hp1 l hw.1 _ hpl1 hpl2 (hmatch k).1,
                ih _ hs1 r hw.2.1 _ hsr1 hsr2 (hmatch k).2⟩
  exact hrec G₁.root v h1.1 G₂.root h1.2.2 h2.2.2 heval

/-! ## Section 5: Linear Bridges to `Bryant86OBDDCore` (`ROBDD → SDD_c`) & `DM02` (`SDD → d-DNNF`) -/

/-- Translates a single OBDD vertex `u` into a fixed 3-node SDD block at base index `3 * k`
(vertex `3 * k + 2` represents `u`), emitting trimmed literals whenever both children are sinks
and compressed 2-element decompositions otherwise. -/
def robddNodeSDDBlock {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (posOf : Nat → Nat)
    (base u : Nat) : List (SDDNode n) :=
  match G.nodes[u]? with
  | none => [.const false, .const false, .const false]
  | some (.sink b) => [.const b, .const b, .const b]
  | some (.branch v lo hi) =>
      match G.nodes[lo]?, G.nodes[hi]? with
      | some (.sink b0), some (.sink b1) =>
          [.const b0, .const b1, .lit v b1]
      | _, _ =>
          [.lit v false, .lit v true,
           .decomp (rightLinearVtreeFrom π (π.symm v).val (π.symm v).isLt)
             [(base, 3 * posOf lo + 2), (base + 1, 3 * posOf hi + 2)]]

/-- Concatenates 3-node SDD blocks along a topological ordering of OBDD vertices. -/
def robddToSDDNodesAux {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (posOf : Nat → Nat) :
    List Nat → Nat → List (SDDNode n)
  | [], _ => []
  | u :: rest, base =>
      robddNodeSDDBlock π G posOf base u ++ robddToSDDNodesAux π G posOf rest (base + 3)

/-- **Linear-Size `ROBDD` → Compressed Trimmed `SDD` Compiler:** compiles any reduced `OBDD n`
under `π` into a compressed, trimmed SDD respecting `rightLinearVtree π` of size `≤ 5 * G.size`. -/
def robddToCompressedTrimmedSDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : SDD n :=
  let topo := obddTopoOrder π G
  ⟨robddToSDDNodesAux π G topo.idxOf topo 0, 3 * topo.idxOf G.root + 2⟩

/-- Every `robddNodeSDDBlock` has exact length `3`. -/
@[simp] theorem robddNodeSDDBlock_length {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (posOf : Nat → Nat) (base u : Nat) :
    (robddNodeSDDBlock π G posOf base u).length = 3 := by
  unfold robddNodeSDDBlock
  cases G.nodes[u]? with
  | none => rfl
  | some nd =>
    cases nd with
    | sink _ => rfl
    | branch _ lo hi =>
      simp only []
      cases G.nodes[lo]? with
      | none => rfl
      | some nl => cases nl with
        | branch _ _ _ => rfl
        | sink _ => cases G.nodes[hi]? with
          | none => rfl
          | some nh => cases nh <;> rfl

/-- Exact length `3 * order.length` of `robddToSDDNodesAux`. -/
theorem robddToSDDNodesAux_length {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (posOf : Nat → Nat) (order : List Nat) (base : Nat) :
    (robddToSDDNodesAux π G posOf order base).length = 3 * order.length := by
  induction order generalizing base with
  | nil => simp [robddToSDDNodesAux]
  | cons u rest ih =>
    simp only [robddToSDDNodesAux, List.length_append, robddNodeSDDBlock_length, ih, List.length_cons]
    omega

/-- Block lookup lemma for `robddToSDDNodesAux`. -/
theorem robddToSDDNodesAux_getElem? {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (posOf : Nat → Nat) (order : List Nat) (base k r : Nat) (hk : k < order.length) (hr : r < 3) :
    (robddToSDDNodesAux π G posOf order base)[3 * k + r]? =
      (robddNodeSDDBlock π G posOf (base + 3 * k) (order[k]'hk))[r]? := by
  induction order generalizing base k with
  | nil => simp at hk
  | cons u rest ih =>
    cases k with
    | zero =>
      simp only [robddToSDDNodesAux, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simp [hr])]
    | succ k' =>
      simp only [robddToSDDNodesAux, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [robddNodeSDDBlock_length]; omega), robddNodeSDDBlock_length]
      have hsub : 3 * (k' + 1) + r - 3 = 3 * k' + r := by omega
      rw [hsub, ih (base + 3) k' (Nat.lt_of_succ_lt_succ hk)]
      congr 2; omega

/-- Helper: in a reduced OBDD, if `nodes[lo]? = some (.sink b0)` and `nodes[hi]? = some (.sink b1)`
are children of a branch node, then `b0 = !b1`. -/
private theorem reduced_branch_two_sinks_ne {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) {u : Nat} (hu : u < G.nodes.length) {v : Fin n} {lo hi : Nat}
    (hgu : G.nodes[u]? = some (.branch v lo hi)) {b0 b1 : Bool}
    (hlo : G.nodes[lo]? = some (.sink b0)) (hhi : G.nodes[hi]? = some (.sink b1)) :
    b0 = !b1 := by
  have hgu' : G.nodes[u] = .branch v lo hi := by
    rw [List.getElem?_eq_getElem hu, Option.some.injEq] at hgu; exact hgu
  have hwoN := hred.wellOrdered.nodes_wo u hu v lo hi hgu'
  have hneIdx : lo ≠ hi := hred.noRedundant u hu v lo hi hgu'
  have hlo' : G.nodes[lo]'hwoN.1 = .sink b0 := by
    rw [List.getElem?_eq_getElem hwoN.1, Option.some.injEq] at hlo; exact hlo
  have hhi' : G.nodes[hi]'hwoN.2.1 = .sink b1 := by
    rw [List.getElem?_eq_getElem hwoN.2.1, Option.some.injEq] at hhi; exact hhi
  have hneB : b0 ≠ b1 := fun heq => by
    subst heq
    exact hneIdx (hred.noDuplicate lo hi hwoN.1 hwoN.2.1 (hlo'.trans hhi'.symm))
  cases b0 <;> cases b1 <;> simp_all

/-- **Xue–Choi–Darwiche (`2012`) `ROBDD` → Compressed Trimmed `SDD` Theorem:**
every reduced OBDD `G` under `π` (`0 < n`) compiles to a compressed, trimmed SDD respecting
`rightLinearVtree π hn` of linear size `≤ 5 * G.size` computing `evalOBDD G`. -/
theorem robddToCompressedTrimmedSDD_spec {n : Nat} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (G : OBDD n) (hred : IsReduced π G) :
    let S := robddToCompressedTrimmedSDD π G
    IsSDDRespecting (rightLinearVtree π hn) S ∧
    IsCompressedSDD S ∧
    IsTrimmedSDD S ∧
    S.size ≤ 5 * G.size ∧
    ∀ x : Fin n → Bool, evalSDD S x = evalOBDD G x := by
  have hwo := hred.wellOrdered
  set topo := obddTopoOrder π G
  set posOf := topo.idxOf
  set sddNodes := robddToSDDNodesAux π G posOf topo 0
  have hndT : topo.Nodup := (obddTopoOrder_nodup_and_length π G).1
  have hlenT : topo.length = G.nodes.length := (obddTopoOrder_nodup_and_length π G).2
  have hlenS : sddNodes.length = 3 * G.nodes.length := by rw [robddToSDDNodesAux_length, hlenT]
  have hposLt : ∀ u, u < G.nodes.length → posOf u < G.nodes.length := fun u hu => by
    rw [← hlenT]; exact List.idxOf_lt_length_of_mem (mem_obddTopoOrder π G hu)
  have htopoGet : ∀ u (hu : u < G.nodes.length),
      topo[posOf u]'(by rw [hlenT]; exact hposLt u hu) = u :=
    fun u hu => List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_obddTopoOrder π G hu))
  have hposTopo : ∀ k (hk : k < topo.length), posOf (topo[k]'hk) = k := fun k hk => by
    have haux : ∀ {l : List Nat}, l.Nodup → ∀ m (hm : m < l.length), l.idxOf (l[m]'hm) = m := by
      intro l; induction l with
      | nil => intro _ m hm; simp at hm
      | cons a t ih =>
        intro hnd m hm; rcases List.nodup_cons.1 hnd with ⟨hnot, ht⟩
        cases m with
        | zero => simp
        | succ m' =>
          have hm' : m' < t.length := Nat.lt_of_succ_lt_succ hm
          have hne : t[m']'hm' ≠ a := fun heq => hnot (heq ▸ List.getElem_mem hm')
          simp [List.idxOf_cons_ne _ hne.symm, ih ht m' hm']
    exact haux hndT k hk
  have htopoMemLt : ∀ k (hk : k < topo.length), topo[k]'hk < G.nodes.length := fun k hk => by
    have hmem : topo[k]'hk ∈ topo := List.getElem_mem hk
    simp only [topo, obddTopoOrder, obddIndicesAtRank, List.mem_flatMap, List.mem_filter,
      List.mem_range] at hmem
    rcases hmem with ⟨_, _, hlt, _⟩; exact hlt
  have hwoGet : ∀ {u : Nat} {v : Fin n} {lo hi : Nat},
      G.nodes[u]? = some (BDDNode.branch v lo hi) →
      lo < G.nodes.length ∧ hi < G.nodes.length ∧
      (π.symm v).val < idxRank π G.nodes lo ∧ (π.symm v).val < idxRank π G.nodes hi := by
    intro u v lo hi hgu
    have hu : u < G.nodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgu; cases hgu
    rw [List.getElem?_eq_getElem hu, Option.some.injEq] at hgu
    exact hwo.nodes_wo u hu v lo hi hgu
  have hposChild : ∀ k (hk : k < topo.length) {v : Fin n} {lo hi : Nat},
      G.nodes[topo[k]'hk]? = some (.branch v lo hi) →
      posOf lo < k ∧ posOf hi < k := by
    intro k hk v lo hi hgu
    have huLt := htopoMemLt k hk; have hwn := hwoGet hgu
    have hrankU : idxRank π G.nodes (topo[k]'hk) = (π.symm v).val := by simp [idxRank, hgu, nodeRank]
    have h1 : posOf lo < posOf (topo[k]'hk) := idxOf_lt_of_rank_lt π G huLt hwn.1 (by omega)
    have h2 : posOf hi < posOf (topo[k]'hk) := idxOf_lt_of_rank_lt π G huLt hwn.2.1 (by omega)
    rw [hposTopo k hk] at h1 h2; exact ⟨h1, h2⟩
  -- Helper characterizing when a `decomp` appears at index `i` in `sddNodes`.
  have hdecompChar : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      sddNodes[i]? = some (.decomp u elems) →
      ∃ (k : Nat) (hk : k < topo.length) (v : Fin n) (lo hi : Nat),
        i = 3 * k + 2 ∧ G.nodes[topo[k]'hk]? = some (.branch v lo hi) ∧
        (¬∃ b0 b1, G.nodes[lo]? = some (.sink b0) ∧ G.nodes[hi]? = some (.sink b1)) ∧
        u = rightLinearVtreeFrom π (π.symm v).val (π.symm v).isLt ∧
        elems = [(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)] ∧
        sddNodes[3 * k]? = some (.lit v false) ∧ sddNodes[3 * k + 1]? = some (.lit v true) := by
    intro i u elems hnd
    have hiLt : i < sddNodes.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
    let k := i / 3; let r := i % 3
    have hk : k < topo.length := by omega
    have hr : r < 3 := Nat.mod_lt i (by omega)
    have hik : i = 3 * k + r := by omega
    rw [hik, robddToSDDNodesAux_getElem? π G posOf topo 0 k r hk hr] at hnd
    have huLt := htopoMemLt k hk
    cases hgu : G.nodes[topo[k]'hk]? with
    | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
    | some bnd =>
      cases bnd with
      | sink b =>
        simp only [robddNodeSDDBlock, hgu] at hnd
        match r, hr, hnd with | 0, _, h | 1, _, h | 2, _, h => simp at h
      | branch v lo hi =>
        by_cases h2s : ∃ b0 b1, G.nodes[lo]? = some (.sink b0) ∧ G.nodes[hi]? = some (.sink b1)
        · rcases h2s with ⟨b0, b1, hlo, hhi⟩; simp only [robddNodeSDDBlock, hgu, hlo, hhi] at hnd
          match r, hr, hnd with | 0, _, h | 1, _, h | 2, _, h => simp at h
        · have hblk : robddNodeSDDBlock π G posOf (3 * k) (topo[k]'hk) =
              [.lit v false, .lit v true, .decomp (rightLinearVtreeFrom π (π.symm v).val (π.symm v).isLt)
                [(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)]] := by
            simp only [robddNodeSDDBlock, hgu]
            cases hlo : G.nodes[lo]? with
            | none => rfl
            | some nl => cases nl with
              | branch _ _ _ => rfl
              | sink b0 => cases hhi : G.nodes[hi]? with
                | none => rfl
                | some nh => cases nh with
                  | branch _ _ _ => rfl
                  | sink b1 => exact absurd ⟨b0, b1, hlo, hhi⟩ h2s
          rw [Nat.zero_add, hblk] at hnd
          match r, hr, hnd with
          | 0, _, h | 1, _, h => simp at h
          | 2, _, h =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
              SDDNode.decomp.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨k, hk, v, lo, hi, hik, hgu, h2s, rfl, rfl, ?_, ?_⟩
            · change sddNodes[3 * k + 0]? = some (.lit v false)
              rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 0 hk (by omega), Nat.zero_add, hblk]; rfl
            · rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 1 hk (by omega), Nat.zero_add, hblk]; rfl
  -- Well-formedness of `S`.
  have hwf : (robddToCompressedTrimmedSDD π G).WellFormed := by
    refine ⟨by change 3 * posOf G.root + 2 < sddNodes.length; have := hposLt G.root hwo.root_lt; omega,
      fun i u elems hnd e he => ?_⟩
    rcases hdecompChar i u elems hnd with ⟨k, hk, _, lo, hi, rfl, hgu, _, _, rfl, _, _⟩
    obtain ⟨hposLo, hposHi⟩ := hposChild k hk hgu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> omega
  have hbranchDecomp : ∀ (k : Nat) (hk : k < topo.length) {v : Fin n} {lo hi : Nat},
      G.nodes[topo[k]'hk]? = some (.branch v lo hi) →
      (¬∃ b0 b1, G.nodes[lo]? = some (.sink b0) ∧ G.nodes[hi]? = some (.sink b1)) →
      sddNodes[3 * k + 2]? = some (.decomp (rightLinearVtreeFrom π (π.symm v).val (π.symm v).isLt)
          [(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)]) ∧
      sddNodes[3 * k]? = some (.lit v false) ∧ sddNodes[3 * k + 1]? = some (.lit v true) := by
    intro k hk v lo hi hgu h2s
    have h2 : sddNodes[3 * k + 2]? =
        some (.decomp (rightLinearVtreeFrom π (π.symm v).val (π.symm v).isLt)
          [(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)]) := by
      rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 2 hk (by omega)]
      simp only [robddNodeSDDBlock, hgu, Nat.zero_add]
      cases hlo : G.nodes[lo]? with
      | none => rfl
      | some nl => cases nl with
        | branch _ _ _ => rfl
        | sink b0 => cases hhi : G.nodes[hi]? with
          | none => rfl
          | some nh => cases nh with
            | branch _ _ _ => rfl
            | sink b1 => exact absurd ⟨b0, b1, hlo, hhi⟩ h2s
    rcases hdecompChar _ _ _ h2 with ⟨k', _, v', _, _, heq, hgu', _, _, _, h0, h1⟩
    have hkk : k' = k := by omega
    subst k'; rw [hgu, Option.some.injEq, BDDNode.branch.injEq] at hgu'
    rcases hgu' with ⟨rfl, _, _⟩; exact ⟨h2, h0, h1⟩
  -- Exact evaluation at every `3 * k + 2`.
  have hevalK : ∀ (x : Fin n → Bool) (k : Nat) (hk : k < topo.length),
      evalSDDAt sddNodes x (3 * k + 2) = evalNode G.nodes (topo[k]'hk) x := by
    intro x k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk; have huLt := htopoMemLt k hk
      cases hgu : G.nodes[topo[k]'hk]? with
      | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
      | some bnd =>
        cases bnd with
        | sink b =>
          have h2 : sddNodes[3 * k + 2]? = some (.const b) := by
            rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 2 hk (by omega)]
            simp [robddNodeSDDBlock, hgu]
          rw [evalSDDAt_const _ _ h2, evalNode_sink _ _ _ hgu x]
        | branch v lo hi =>
          have hwn := hwoGet hgu; obtain ⟨hposLo, hposHi⟩ := hposChild k hk hgu
          have hloE := ih (posOf lo) hposLo (Nat.lt_trans hposLo hk)
          have hhiE := ih (posOf hi) hposHi (Nat.lt_trans hposHi hk)
          rw [htopoGet lo hwn.1] at hloE; rw [htopoGet hi hwn.2.1] at hhiE
          by_cases h2s : ∃ b0 b1, G.nodes[lo]? = some (.sink b0) ∧ G.nodes[hi]? = some (.sink b1)
          · rcases h2s with ⟨b0, b1, hlo, hhi⟩
            have hbne := reduced_branch_two_sinks_ne hred huLt hgu hlo hhi
            have h2 : sddNodes[3 * k + 2]? = some (.lit v b1) := by
              rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 2 hk (by omega)]
              simp [robddNodeSDDBlock, hgu, hlo, hhi]
            rw [evalSDDAt_lit _ _ h2, evalNode_branch hwo.nodes_wo hgu x,
              evalNode_sink _ _ _ hlo x, evalNode_sink _ _ _ hhi x, hbne]
            cases x v <;> cases b1 <;> rfl
          · obtain ⟨h2, h0, h1⟩ := hbranchDecomp k hk hgu h2s
            rw [evalSDDAt_decomp h2 (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)]
            simp only [List.any_cons, List.any_nil, Bool.or_false,
              evalSDDAt_lit _ _ h0, evalSDDAt_lit _ _ h1, hloE, hhiE,
              evalNode_branch hwo.nodes_wo hgu x]
            cases x v <;> simp
  -- `RespectsSubtree` at every `3 * k + 2` for its suffix right-linear vtree.
  have hrespK : ∀ (k : Nat) (hk : k < topo.length) (r : Nat) (hr : r < n),
      r ≤ idxRank π G.nodes (topo[k]'hk) →
      RespectsSubtree sddNodes (rightLinearVtreeFrom π r hr) (3 * k + 2) := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk r hr hrle; have huLt := htopoMemLt k hk
      cases hgu : G.nodes[topo[k]'hk]? with
      | none => rw [List.getElem?_eq_getElem huLt] at hgu; cases hgu
      | some bnd =>
        cases bnd with
        | sink b =>
          have h2 : sddNodes[3 * k + 2]? = some (.const b) := by
            rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 2 hk (by omega)]
            simp [robddNodeSDDBlock, hgu]
          rw [RespectsSubtree, h2]; trivial
        | branch v lo hi =>
          have hwn := hwoGet hgu; obtain ⟨hposLo, hposHi⟩ := hposChild k hk hgu
          have hrankU : idxRank π G.nodes (topo[k]'hk) = (π.symm v).val := by simp [idxRank, hgu, nodeRank]
          by_cases h2s : ∃ b0 b1, G.nodes[lo]? = some (.sink b0) ∧ G.nodes[hi]? = some (.sink b1)
          · rcases h2s with ⟨b0, b1, hlo, hhi⟩
            have h2 : sddNodes[3 * k + 2]? = some (.lit v b1) := by
              rw [robddToSDDNodesAux_getElem? π G posOf topo 0 k 2 hk (by omega)]
              simp [robddNodeSDDBlock, hgu, hlo, hhi]
            rw [RespectsSubtree, h2, rightLinearVtreeFrom_vars]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · obtain ⟨h2, h0, h1⟩ := hbranchDecomp k hk hgu h2s
            have hsuccLt : (π.symm v).val + 1 < n := by
              by_contra hge
              have hsinkOf : ∀ c, c < G.nodes.length → (π.symm v).val < idxRank π G.nodes c →
                  ∃ b, G.nodes[c]? = some (.sink b) := fun c hc hrc => by
                cases hgc : G.nodes[c]? with
                | none => rw [List.getElem?_eq_getElem hc] at hgc; cases hgc
                | some nc => cases nc with
                  | sink b => exact ⟨b, rfl⟩
                  | branch vc _ _ =>
                    have h1' : idxRank π G.nodes c = (π.symm vc).val := by simp [idxRank, hgc, nodeRank]
                    have := (π.symm vc).isLt; omega
              rcases hsinkOf lo hwn.1 hwn.2.2.1 with ⟨b0, hlo⟩
              rcases hsinkOf hi hwn.2.1 hwn.2.2.2 with ⟨b1, hhi⟩
              exact h2s ⟨b0, b1, hlo, hhi⟩
            have hvtreeEq : rightLinearVtreeFrom π (π.symm v).val (π.symm v).isLt =
                .node (.leaf v) (rightLinearVtreeFrom π ((π.symm v).val + 1) hsuccLt) := by
              conv_lhs => unfold rightLinearVtreeFrom
              simp only [hsuccLt, ↓reduceDIte]; congr 2; exact π.apply_symm_apply v
            rw [RespectsSubtree, h2]
            refine ⟨rightLinearVtreeFrom_subtree π r (π.symm v).val hr (π.symm v).isLt (by omega),
              .leaf v, rightLinearVtreeFrom π ((π.symm v).val + 1) hsuccLt, hvtreeEq, ?_, ?_⟩
            · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact ⟨by omega, by omega, by rw [RespectsSubtree, h0]; exact Finset.mem_singleton_self v,
                  ih (posOf lo) hposLo (Nat.lt_trans hposLo hk) ((π.symm v).val + 1) hsuccLt
                    (by rw [htopoGet lo hwn.1]; omega)⟩
              · exact ⟨by omega, by omega, by rw [RespectsSubtree, h1]; exact Finset.mem_singleton_self v,
                  ih (posOf hi) hposHi (Nat.lt_trans hposHi hk) ((π.symm v).val + 1) hsuccLt
                    (by rw [htopoGet hi hwn.2.1]; omega)⟩
            · refine ⟨?_, ?_, ?_⟩
              · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · exact ⟨fun _ => false, by rw [evalSDDAt_lit _ _ h0]; rfl⟩
                · exact ⟨fun _ => true, by rw [evalSDDAt_lit _ _ h1]; rfl⟩
              · intro a b hab x
                have ha0 : a.val = 0 := by have : a.val < 2 := a.isLt; have : b.val < 2 := b.isLt; omega
                have hb1 : b.val = 1 := by have : a.val < 2 := a.isLt; have : b.val < 2 := b.isLt; omega
                have haE : ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[a].1 = 3 * k := by
                  change ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[a.val].1 = _; simp [ha0]
                have hbE : ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[b].1 = 3 * k + 1 := by
                  change ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[b.val].1 = _; simp [hb1]
                rw [haE, hbE, evalSDDAt_lit _ _ h0, evalSDDAt_lit _ _ h1]; cases x v <;> simp
              · intro x; cases hxv : x v
                · exact ⟨(3 * k, 3 * posOf lo + 2), List.mem_cons_self .., by rw [evalSDDAt_lit _ _ h0]; simp [hxv]⟩
                · exact ⟨(3 * k + 1, 3 * posOf hi + 2), List.mem_cons_of_mem _ (List.mem_cons_self ..),
                    by rw [evalSDDAt_lit _ _ h1]; simp [hxv]⟩
  -- Compression: distinct children in reduced OBDD have distinct evaluations.
  have hcomp : IsCompressedSDD (robddToCompressedTrimmedSDD π G) := by
    intro i u elems hnd a b hab
    rcases hdecompChar i u elems hnd with ⟨k, hk, v, lo, hi, rfl, hgu, _, _, rfl, _, _⟩
    have huLt := htopoMemLt k hk; have hwn := hwoGet hgu
    obtain ⟨hposLo, hposHi⟩ := hposChild k hk hgu
    have ha0 : a.val = 0 := by have : a.val < 2 := a.isLt; have : b.val < 2 := b.isLt; omega
    have hb1 : b.val = 1 := by have : a.val < 2 := a.isLt; have : b.val < 2 := b.isLt; omega
    have haE : ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[a].2 = 3 * posOf lo + 2 := by
      change ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[a.val].2 = _; simp [ha0]
    have hbE : ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[b].2 = 3 * posOf hi + 2 := by
      change ([(3 * k, 3 * posOf lo + 2), (3 * k + 1, 3 * posOf hi + 2)])[b.val].2 = _; simp [hb1]
    have hgu' : G.nodes[topo[k]'hk]'huLt = .branch v lo hi := by
      rw [List.getElem?_eq_getElem huLt, Option.some.injEq] at hgu; exact hgu
    have hneIdx : lo ≠ hi := hred.noRedundant (topo[k]'hk) huLt v lo hi hgu'
    have hneFn : evalNode G.nodes lo ≠ evalNode G.nodes hi := fun heq =>
      hneIdx ((robdd_shared_equiv_iff_root_eq hwo.nodes_wo hred.noRedundant hred.noDuplicate hwn.1 hwn.2.1).1 heq)
    have hex : ∃ x, evalNode G.nodes lo x ≠ evalNode G.nodes hi x := by
      by_contra hall; push Not at hall; exact hneFn (funext hall)
    rcases hex with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change evalSDDAt sddNodes x _ ≠ evalSDDAt sddNodes x _
    rw [haE, hbE, hevalK x (posOf lo) (Nat.lt_trans hposLo hk),
      hevalK x (posOf hi) (Nat.lt_trans hposHi hk), htopoGet lo hwn.1, htopoGet hi hwn.2.1]
    exact hx
  -- Trimming: every `decomp` has length 2 and at least one branch child (hence non-constant!).
  have htrim : IsTrimmedSDD (robddToCompressedTrimmedSDD π G) := by
    intro i u elems hnd
    rcases hdecompChar i u elems hnd with ⟨k, hk, v, lo, hi, rfl, hgu, hnot2s, _, rfl, _, _⟩
    have hwn := hwoGet hgu; obtain ⟨hposLo, hposHi⟩ := hposChild k hk hgu
    refine ⟨by simp, ?_⟩
    cases hlo : G.nodes[lo]? with
    | none => rw [List.getElem?_eq_getElem hwn.1] at hlo; cases hlo
    | some nl =>
      cases nl with
      | branch vl lol hil =>
        have hlo' : G.nodes[lo]'hwn.1 = .branch vl lol hil := by
          rw [List.getElem?_eq_getElem hwn.1, Option.some.injEq] at hlo; exact hlo
        rcases reduced_branch_dependsOn hwo.nodes_wo hred.noRedundant hred.noDuplicate hwn.1 hlo' with ⟨x, hx⟩
        refine ⟨(3 * k, 3 * posOf lo + 2), List.mem_cons_self ..,
          Function.update x vl false, Function.update x vl true, ?_⟩
        change evalSDDAt sddNodes _ (3 * posOf lo + 2) ≠ evalSDDAt sddNodes _ (3 * posOf lo + 2)
        rw [hevalK _ (posOf lo) (Nat.lt_trans hposLo hk), hevalK _ (posOf lo) (Nat.lt_trans hposLo hk),
          htopoGet lo hwn.1]; exact hx
      | sink b0 =>
        cases hhi : G.nodes[hi]? with
        | none => rw [List.getElem?_eq_getElem hwn.2.1] at hhi; cases hhi
        | some nh =>
          cases nh with
          | sink b1 => exact absurd ⟨b0, b1, hlo, hhi⟩ hnot2s
          | branch vh loh hih =>
            have hhi' : G.nodes[hi]'hwn.2.1 = .branch vh loh hih := by
              rw [List.getElem?_eq_getElem hwn.2.1, Option.some.injEq] at hhi; exact hhi
            rcases reduced_branch_dependsOn hwo.nodes_wo hred.noRedundant hred.noDuplicate hwn.2.1 hhi' with ⟨x, hx⟩
            refine ⟨(3 * k + 1, 3 * posOf hi + 2), List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Function.update x vh false, Function.update x vh true, ?_⟩
            change evalSDDAt sddNodes _ (3 * posOf hi + 2) ≠ evalSDDAt sddNodes _ (3 * posOf hi + 2)
            rw [hevalK _ (posOf hi) (Nat.lt_trans hposHi hk), hevalK _ (posOf hi) (Nat.lt_trans hposHi hk),
              htopoGet hi hwn.2.1]; exact hx
  -- Size bound `≤ 5 * G.size`.
  have hsize : (robddToCompressedTrimmedSDD π G).size ≤ 5 * G.size := by
    have hdecAux : ∀ (order : List Nat) (p : Nat → Nat) (base : Nat),
        ((robddToSDDNodesAux π G p order base).map SDDNode.decompSize).sum ≤ 2 * order.length := by
      intro order p; induction order with
      | nil => intro _; simp [robddToSDDNodesAux]
      | cons u rest ih =>
        intro base
        simp only [robddToSDDNodesAux, List.map_append, List.sum_append, List.length_cons]
        have hblk : ((robddNodeSDDBlock π G p base u).map SDDNode.decompSize).sum ≤ 2 := by
          unfold robddNodeSDDBlock
          cases G.nodes[u]? with
          | none => simp [SDDNode.decompSize]
          | some nd => cases nd with
            | sink _ => simp [SDDNode.decompSize]
            | branch _ lo hi =>
              simp only []
              cases G.nodes[lo]? with
              | none => simp [SDDNode.decompSize]
              | some nl => cases nl with
                | branch _ _ _ => simp [SDDNode.decompSize]
                | sink _ => cases G.nodes[hi]? with
                  | none => simp [SDDNode.decompSize]
                  | some nh => cases nh <;> simp [SDDNode.decompSize]
        have := ih (base + 3); omega
    change sddNodes.length + (sddNodes.map SDDNode.decompSize).sum ≤ 5 * G.nodes.length
    have h1 : (sddNodes.map SDDNode.decompSize).sum ≤ 2 * G.nodes.length := by
      have := hdecAux topo posOf 0; rw [hlenT] at this; exact this
    omega
  refine ⟨⟨(rightLinearVtree_spec π hn).1.1, hwf, ?_⟩, hcomp, htrim, hsize, fun x => ?_⟩
  · change RespectsSubtree sddNodes (rightLinearVtreeFrom π 0 hn) (3 * posOf G.root + 2)
    exact hrespK (posOf G.root) (by rw [hlenT]; exact hposLt G.root hwo.root_lt) 0 hn (Nat.zero_le _)
  · change evalSDDAt sddNodes x (3 * posOf G.root + 2) = evalNode G.nodes G.root x
    have hres := hevalK x (posOf G.root) (by rw [hlenT]; exact hposLt G.root hwo.root_lt)
    rwa [htopoGet G.root hwo.root_lt] at hres

/-! ### Linear-Size `SDD` → `d-DNNF` Compiler (Bridging `DM02KnowledgeCompilationMapCore`) -/

/-- Appends one `andNode [map p, map s]` per `(p, s)` element and returns their NNF indices. -/
def appendSDDElems {n : Nat} (acc : List (NNFNode n)) (mapIdx : List Nat) :
    List (Nat × Nat) → List (NNFNode n) × List Nat
  | [] => (acc, [])
  | (p, s) :: rest =>
      let idx := acc.length
      let acc1 := acc ++ [.andNode [mapIdx.getD p 0, mapIdx.getD s 0]]
      let (acc2, restIdxs) := appendSDDElems acc1 mapIdx rest
      (acc2, idx :: restIdxs)

/-- Reachable vertex indices downward from vertex `i` in a topologically ordered `SDDNode` table. -/
def sddReachableFrom {n : Nat} (nodes : List (SDDNode n)) (i : Nat) : List Nat :=
  match nodes[i]? with
  | some (.decomp _ elems) =>
      i :: elems.flatMap fun e =>
        (if _hp : e.1 < i then sddReachableFrom nodes e.1 else []) ++
        (if _hs : e.2 < i then sddReachableFrom nodes e.2 else [])
  | _ => [i]
termination_by i

/-- Every vertex is reachable from itself. -/
theorem mem_sddReachableFrom_self {n : Nat} (nodes : List (SDDNode n)) (i : Nat) :
    i ∈ sddReachableFrom nodes i := by
  rw [sddReachableFrom]; cases nodes[i]? with
  | none => simp
  | some nd => cases nd <;> simp

/-- Reachability is closed under strictly smaller children of `decomp` nodes. -/
theorem sddReachableFrom_child {n : Nat} (nodes : List (SDDNode n)) (i : Nat) :
    ∀ k ∈ sddReachableFrom nodes i, ∀ u elems, nodes[k]? = some (.decomp u elems) →
      ∀ e ∈ elems, e.1 < k → e.2 < k →
        e.1 ∈ sddReachableFrom nodes i ∧ e.2 ∈ sddReachableFrom nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k hk u elems hnk e he hp hs; rw [sddReachableFrom] at hk ⊢
    cases hni : nodes[i]? with
    | none => simp only [hni, List.mem_singleton] at hk; subst hk; rw [hni] at hnk; cases hnk
    | some nd =>
      simp only [hni] at hk ⊢
      cases nd with
      | const _ | lit _ _ => simp only [List.mem_singleton] at hk; subst hk; rw [hni] at hnk; cases hnk
      | decomp u' elems' =>
        rcases List.mem_cons.1 hk with rfl | hkChild
        · rw [hni, Option.some.injEq, SDDNode.decomp.injEq] at hnk; obtain ⟨rfl, rfl⟩ := hnk
          exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, he,
              List.mem_append_left _ (by simp [hp, mem_sddReachableFrom_self])⟩),
            List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, he,
              List.mem_append_right _ (by simp [hs, mem_sddReachableFrom_self])⟩)⟩
        · rcases List.mem_flatMap.1 hkChild with ⟨e', he', hkIn⟩
          rcases List.mem_append.1 hkIn with hkL | hkR
          · by_cases hp' : e'.1 < i
            · simp only [hp', ↓reduceDIte] at hkL
              obtain ⟨h1, h2⟩ := ih e'.1 hp' k hkL u elems hnk e he hp hs
              exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e', he', List.mem_append_left _ (by simp [hp', h1])⟩),
                List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e', he', List.mem_append_left _ (by simp [hp', h2])⟩)⟩
            · simp [hp'] at hkL
          · by_cases hs' : e'.2 < i
            · simp only [hs', ↓reduceDIte] at hkR
              obtain ⟨h1, h2⟩ := ih e'.2 hs' k hkR u elems hnk e he hp hs
              exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e', he', List.mem_append_right _ (by simp [hs', h1])⟩),
                List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e', he', List.mem_append_right _ (by simp [hs', h2])⟩)⟩
            · simp [hs'] at hkR

/-- Every vertex reachable from a `RespectsSubtree` root respects some subtree of `v`. -/
theorem respectsSubtree_of_mem_sddReachableFrom {n : Nat} (nodes : List (SDDNode n))
    (i : Nat) (v : Vtree n) (h : RespectsSubtree nodes v i) :
    ∀ k ∈ sddReachableFrom nodes i, ∃ w : Vtree n, w.Subtree v ∧ RespectsSubtree nodes w k := by
  induction i using Nat.strong_induction_on generalizing v with
  | h i ih =>
    intro k hk
    rw [sddReachableFrom] at hk
    have h' := h; rw [RespectsSubtree] at h'
    cases hni : nodes[i]? with
    | none => simp [hni] at h'
    | some nd =>
      simp only [hni] at hk h'
      cases nd with
      | const _ | lit _ _ =>
        simp only [List.mem_singleton] at hk; subst hk; exact ⟨v, Vtree.Subtree.refl v, h⟩
      | decomp u elems =>
        rcases h' with ⟨hsub, l, r, rfl, helems, _⟩
        rcases List.mem_cons.1 hk with rfl | hkChild
        · exact ⟨v, Vtree.Subtree.refl v, h⟩
        · rcases List.mem_flatMap.1 hkChild with ⟨e, he, hkIn⟩
          rcases helems e he with ⟨hp, hs, hpl, hsr⟩
          rw [List.mem_append] at hkIn
          rcases hkIn with hkL | hkR
          · simp only [hp, ↓reduceDIte] at hkL
            rcases ih e.1 hp l hpl k hkL with ⟨w, hwL, hwk⟩
            have hlSub : l.Subtree (.node l r) := Or.inr (Or.inl (Vtree.Subtree.refl l))
            exact ⟨w, hwL.trans (hlSub.trans hsub), hwk⟩
          · simp only [hs, ↓reduceDIte] at hkR
            rcases ih e.2 hs r hsr k hkR with ⟨w, hwR, hwk⟩
            have hrSub : r.Subtree (.node l r) := Or.inr (Or.inr (Vtree.Subtree.refl r))
            exact ⟨w, hwR.trans (hrSub.trans hsub), hwk⟩

/-- Bottom-up `SDD` → `d-DNNF` compilation loop over vertices `0, ..., k - 1`, replacing
unreachable vertices by `.const false` to guarantee `DDNNFTableInv` globally. -/
def sddToDDNNFLoop {n : Nat} (G : SDD n) (reach : List Nat) :
    Nat → List (NNFNode n) → List Nat → List (NNFNode n) × List Nat
  | 0, acc, mapIdx => (acc, mapIdx)
  | k + 1, acc, mapIdx =>
      let (acc0, map0) := sddToDDNNFLoop G reach k acc mapIdx
      if k ∈ reach then
        match G.nodes[k]? with
        | none => (acc0 ++ [.const false], map0 ++ [acc0.length])
        | some (.const b) => (acc0 ++ [.const b], map0 ++ [acc0.length])
        | some (.lit v pos) => (acc0 ++ [.lit v pos], map0 ++ [acc0.length])
        | some (.decomp _ elems) =>
            let (acc1, andIdxs) := appendSDDElems acc0 map0 elems
            (acc1 ++ [.orNode andIdxs], map0 ++ [acc1.length])
      else
        (acc0 ++ [.const false], map0 ++ [acc0.length])

/-- **Linear-Size `SDD` → `d-DNNF` Compiler:** translates any vtree-respecting `SDD n` into an
equivalent `IsDDNNF` of size `≤ G.size` and `edgeSize ≤ 4 * G.size`. -/
def sddToDDNNF {n : Nat} (G : SDD n) : NNF n :=
  let reach := sddReachableFrom G.nodes G.root
  let (nodes', mapIdx) := sddToDDNNFLoop G reach G.nodes.length [] []
  ⟨nodes', mapIdx.getD G.root 0⟩

/-- Packaged `d-DNNF` table invariant for append-only `sddToDDNNF` construction. -/
private structure DDNNFTableInv {n : Nat} (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  dec : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.andNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])
  det : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.orNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val →
      ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true)

/-- Appending a valid node preserves `DDNNFTableInv`. -/
private theorem DDNNFTableInv.push {n : Nat} {nodes : List (NNFNode n)} (h : DDNNFTableInv nodes)
    (nd : NNFNode n) (hchild : ∀ c ∈ nd.children, c < nodes.length)
    (hdecNew : ∀ ks, nd = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q]))
    (hdetNew : ∀ ks, nd = .orNode ks →
      ∀ p q : Fin ks.length, p.val < q.val →
        ∀ x, ¬(evalAt nodes x ks[p] = true ∧ evalAt nodes x ks[q] = true)) :
    DDNNFTableInv (nodes ++ [nd]) := by
  have hgetEnd : (nodes ++ [nd])[nodes.length]? = some nd := by simp
  have hlt_or_eq : ∀ {i} {m}, (nodes ++ [nd])[i]? = some m →
      (i < nodes.length ∧ nodes[i]? = some m) ∨ (i = nodes.length ∧ m = nd) := by
    intro i m hm; by_cases hi : i < nodes.length
    · left; rw [List.getElem?_append_left hi] at hm; exact ⟨hi, hm⟩
    · have hieq : i = nodes.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
      subst hieq; rw [hgetEnd, Option.some.injEq] at hm; exact Or.inr ⟨rfl, hm.symm⟩
  refine ⟨fun i m hm c hc => ?_, fun i ks hm p q hpq => ?_, fun i ks hm p q hpq x => ?_⟩
  · rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.wf i m hm' c hc
    · exact hchild c hc
  · rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact h.dec i ks hm' p q hpq
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact hdecNew ks hndEq.symm p q hpq
  · rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.orNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.orNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [evalAt_append_prefix nodes [nd] x ks[p] hpLt, evalAt_append_prefix nodes [nd] x ks[q] hqLt]
      exact h.det i ks hm' p q hpq x
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [evalAt_append_prefix nodes [nd] x ks[p] hpLt, evalAt_append_prefix nodes [nd] x ks[q] hqLt]
      exact hdetNew ks hndEq.symm p q hpq x

/-- Helper specification of `appendSDDElems`. -/
private theorem appendSDDElems_spec {n : Nat} (acc : List (NNFNode n)) (mapIdx : List Nat)
    (elems : List (Nat × Nat)) (hinv : DDNNFTableInv acc)
    (helemOk : ∀ e ∈ elems,
      let pm := mapIdx.getD e.1 0
      let sm := mapIdx.getD e.2 0
      pm < acc.length ∧ sm < acc.length ∧ Disjoint (varsAt acc pm) (varsAt acc sm)) :
    let res := appendSDDElems acc mapIdx elems
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length = acc.length + elems.length ∧
    (res.1.map NNFNode.arity).sum = (acc.map NNFNode.arity).sum + 2 * elems.length ∧
    res.2.length = elems.length ∧
    DDNNFTableInv res.1 ∧
    (∀ (p : Fin elems.length) (hp : p.val < res.2.length),
      let idx := res.2[p.val]'hp
      idx < res.1.length ∧
      (∀ x, evalAt res.1 x idx =
        (evalAt acc x (mapIdx.getD (elems[p.val]'p.isLt).1 0) &&
         evalAt acc x (mapIdx.getD (elems[p.val]'p.isLt).2 0))) ∧
      varsAt res.1 idx =
        varsAt acc (mapIdx.getD (elems[p.val]'p.isLt).1 0) ∪
        varsAt acc (mapIdx.getD (elems[p.val]'p.isLt).2 0)) := by
  induction elems generalizing acc with
  | nil =>
    refine ⟨⟨[], by simp [appendSDDElems]⟩, by simp [appendSDDElems], by simp [appendSDDElems],
      rfl, hinv, fun p => Fin.elim0 p⟩
  | cons e rest ih =>
    rcases e with ⟨p, s⟩; rcases helemOk (p, s) (List.mem_cons_self ..) with ⟨hpLt, hsLt, hdisj⟩
    let pm := mapIdx.getD p 0; let sm := mapIdx.getD s 0; let acc1 := acc ++ [.andNode [pm, sm]]
    have hinv1 : DDNNFTableInv acc1 := hinv.push (.andNode [pm, sm])
      (fun c hc => by simp [NNFNode.children] at hc; rcases hc with rfl | rfl <;> omega)
      (fun ks hk a b hab => by
        cases hk
        have ha0 : a.val = 0 := by have : a.val < 2 := a.isLt; have : b.val < 2 := b.isLt; omega
        have hb1 : b.val = 1 := by have : a.val < 2 := a.isLt; have : b.val < 2 := b.isLt; omega
        have haE : ([pm, sm])[a] = pm := by change ([pm, sm])[a.val]'a.isLt = pm; simp [ha0]
        have hbE : ([pm, sm])[b] = sm := by change ([pm, sm])[b.val]'b.isLt = sm; simp [hb1]
        rw [haE, hbE]; exact hdisj) (by intro _ h; cases h)
    have hrestOk : ∀ e' ∈ rest, mapIdx.getD e'.1 0 < acc1.length ∧ mapIdx.getD e'.2 0 < acc1.length ∧
        Disjoint (varsAt acc1 (mapIdx.getD e'.1 0)) (varsAt acc1 (mapIdx.getD e'.2 0)) := fun e' he' => by
      rcases helemOk e' (List.mem_cons_of_mem _ he') with ⟨h1, h2, hd⟩
      refine ⟨by simp only [acc1, List.length_append, List.length_singleton]; omega,
        by simp only [acc1, List.length_append, List.length_singleton]; omega, ?_⟩
      rw [varsAt_append_prefix acc _ _ h1, varsAt_append_prefix acc _ _ h2]; exact hd
    have hih := ih acc1 hinv1 hrestOk; rcases hres : appendSDDElems acc1 mapIdx rest with ⟨acc2, idxs2⟩
    rw [hres] at hih; rcases hih with ⟨⟨ext2, hext2⟩, hlen2, har2, h2len, hinv2, hmem2⟩
    dsimp only at hext2 hlen2 har2 h2len hinv2 hmem2
    have hstepA : appendSDDElems acc mapIdx ((p, s) :: rest) = (acc2, acc.length :: idxs2) := by
      simp only [appendSDDElems]; change (let (a2, r2) := appendSDDElems acc1 mapIdx rest; (a2, acc.length :: r2)) = _
      rw [hres]
    rw [hstepA]; dsimp only
    have hget1 : acc1[acc.length]? = some (.andNode [pm, sm]) := by simp [acc1]
    have hlt1 : ∀ c ∈ ([pm, sm] : List Nat), c < acc.length := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> omega
    refine ⟨⟨[NNFNode.andNode [pm, sm]] ++ ext2, by rw [hext2, List.append_assoc]⟩,
      by simp only [acc1, List.length_append, List.length_cons, List.length_nil] at hlen2 ⊢; omega,
      by simp only [acc1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          NNFNode.arity, List.length_cons, List.length_nil] at har2 ⊢; omega,
      by simp [h2len], hinv2, fun q hq => ?_⟩
    rcases q with ⟨idx, hidx⟩; cases idx with
    | zero =>
      change acc.length < acc2.length ∧ (∀ x, evalAt acc2 x acc.length = (evalAt acc x pm && evalAt acc x sm)) ∧
        varsAt acc2 acc.length = varsAt acc pm ∪ varsAt acc sm
      have hlen1 : acc.length < acc1.length := by simp [acc1]
      refine ⟨by rw [hext2, List.length_append]; omega, fun x => ?_, ?_⟩
      · rw [hext2, evalAt_append_prefix acc1 ext2 x acc.length hlen1, evalAt_andNode hget1 hlt1]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        change (evalAt (acc ++ _) x pm && evalAt (acc ++ _) x sm) = _
        rw [evalAt_append_prefix acc _ x pm hpLt, evalAt_append_prefix acc _ x sm hsLt]
      · rw [hext2, varsAt_append_prefix acc1 ext2 acc.length hlen1, varsAt_andNode hget1 hlt1]
        simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
        change varsAt (acc ++ _) pm ∪ varsAt (acc ++ _) sm = _
        rw [varsAt_append_prefix acc _ pm hpLt, varsAt_append_prefix acc _ sm hsLt]
    | succ k' =>
      have hkR : k' < rest.length := Nat.lt_of_succ_lt_succ hidx
      have hm := hmem2 ⟨k', hkR⟩ (Nat.lt_of_succ_lt_succ hq)
      rcases helemOk rest[k'] (List.mem_cons_of_mem _ (List.getElem_mem hkR)) with ⟨h1, h2, _⟩
      refine ⟨hm.1, fun x => ?_, ?_⟩
      · change evalAt acc2 x (idxs2[k']'(Nat.lt_of_succ_lt_succ hq)) = _; rw [hm.2.1 x]
        change (evalAt (acc ++ _) x _ && evalAt (acc ++ _) x _) = _
        rw [evalAt_append_prefix acc _ x _ h1, evalAt_append_prefix acc _ x _ h2]; rfl
      · change varsAt acc2 (idxs2[k']'(Nat.lt_of_succ_lt_succ hq)) = _; rw [hm.2.2]
        change varsAt (acc ++ _) _ ∪ varsAt (acc ++ _) _ = _
        rw [varsAt_append_prefix acc _ _ h1, varsAt_append_prefix acc _ _ h2]; rfl

/-- Inductive invariant for `sddToDDNNFLoop`. -/
private theorem sddToDDNNFLoop_spec {n : Nat} {v : Vtree n} {G : SDD n} (h : IsSDDRespecting v G)
    (k : Nat) (hk : k ≤ G.nodes.length) :
    let reach := sddReachableFrom G.nodes G.root
    let res := sddToDDNNFLoop G reach k [] []
    res.2.length = k ∧
    res.1.length ≤ k + ((G.nodes.take k).map SDDNode.decompSize).sum ∧
    (res.1.map NNFNode.arity).sum ≤ 3 * ((G.nodes.take k).map SDDNode.decompSize).sum ∧
    DDNNFTableInv res.1 ∧
    (∀ (i : Nat), i < k → ∀ (hi2 : i < res.2.length),
      let idx := res.2[i]'hi2
      idx < res.1.length ∧
      (i ∈ reach →
        (∀ x, evalAt res.1 x idx = evalSDDAt G.nodes x i) ∧
        (∀ w : Vtree n, RespectsSubtree G.nodes w i → varsAt res.1 idx ⊆ w.vars))) := by
  set reach := sddReachableFrom G.nodes G.root
  dsimp only
  induction k with
  | zero =>
    refine ⟨rfl, by simp [sddToDDNNFLoop], by simp [sddToDDNNFLoop],
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩,
      fun _ hi => by omega⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hmapLen, hlenB, harB, hinv0, hmapSpec⟩
    rcases hprev : sddToDDNNFLoop G reach k [] [] with ⟨acc0, map0⟩
    rw [hprev] at hmapLen hlenB harB hinv0 hmapSpec
    dsimp only at hmapLen hlenB harB hinv0 hmapSpec
    have hsumTake : ((G.nodes.take (k + 1)).map SDDNode.decompSize).sum =
        ((G.nodes.take k).map SDDNode.decompSize).sum + (G.nodes[k]'(by omega)).decompSize := by
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]; simp
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hstepOld : ∀ (ext : List (NNFNode n)) (newIdx i : Nat) (hi : i < k)
        (hi2 : i < (map0 ++ [newIdx]).length),
        let idx := (map0 ++ [newIdx])[i]'hi2
        idx < (acc0 ++ ext).length ∧
        (i ∈ reach →
          (∀ x, evalAt (acc0 ++ ext) x idx = evalSDDAt G.nodes x i) ∧
          (∀ w : Vtree n, RespectsSubtree G.nodes w i → varsAt (acc0 ++ ext) idx ⊆ w.vars)) := by
      intro ext newIdx i hi hi2
      have hik' : i < map0.length := by omega
      have hm := hmapSpec i hi hik'
      have hidxEq : (map0 ++ [newIdx])[i]'hi2 = map0[i]'hik' := List.getElem_append_left hik'
      dsimp only; rw [hidxEq]
      refine ⟨by rw [List.length_append]; have := hm.1; omega, fun hir => ?_⟩
      obtain ⟨hev, hvar⟩ := hm.2 hir
      exact ⟨fun x => by rw [evalAt_append_prefix acc0 ext x _ hm.1, hev x],
        fun w hw => by rw [varsAt_append_prefix acc0 ext _ hm.1]; exact hvar w hw⟩
    by_cases hkr : k ∈ reach
    · cases hnd : G.nodes[k]? with
      | none => rw [hgetk] at hnd; cases hnd
      | some nd =>
        have hndEq : G.nodes[k]'(by omega) = nd := by rw [hgetk, Option.some.injEq] at hnd; exact hnd
        cases nd with
        | const b =>
          have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
              (acc0 ++ [.const b], map0 ++ [acc0.length]) := by
            simp [sddToDDNNFLoop, hprev, hkr, hnd]
          rw [hstep]
          have hgetNew : (acc0 ++ [.const b])[acc0.length]? = some (.const b) := by simp
          refine ⟨by simp [hmapLen],
            by rw [hsumTake, hndEq]; simp only [SDDNode.decompSize, List.length_append, List.length_singleton]; omega,
            by rw [hsumTake, hndEq]; simp only [SDDNode.decompSize, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, NNFNode.arity]; omega,
            hinv0.push (.const b) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h),
            fun i hi hi2 => ?_⟩
          by_cases hik : i < k
          · exact hstepOld [.const b] acc0.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            exact ⟨by simp, fun _ => ⟨fun x => by rw [evalAt_const _ _ hgetNew, evalSDDAt_const _ _ hnd],
              fun _ _ => by rw [varsAt_const _ hgetNew]; exact Finset.empty_subset _⟩⟩
        | lit var pos =>
          have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
              (acc0 ++ [.lit var pos], map0 ++ [acc0.length]) := by
            simp [sddToDDNNFLoop, hprev, hkr, hnd]
          rw [hstep]
          have hgetNew : (acc0 ++ [.lit var pos])[acc0.length]? = some (.lit var pos) := by simp
          refine ⟨by simp [hmapLen],
            by rw [hsumTake, hndEq]; simp only [SDDNode.decompSize, List.length_append, List.length_singleton]; omega,
            by rw [hsumTake, hndEq]; simp only [SDDNode.decompSize, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, NNFNode.arity]; omega,
            hinv0.push (.lit var pos) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h),
            fun i hi hi2 => ?_⟩
          by_cases hik : i < k
          · exact hstepOld [.lit var pos] acc0.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            refine ⟨by simp, fun _ => ⟨fun x => by rw [evalAt_lit _ _ hgetNew, evalSDDAt_lit _ _ hnd],
              fun w hw => ?_⟩⟩
            rw [RespectsSubtree, hnd] at hw
            rw [varsAt_lit _ hgetNew, Finset.singleton_subset_iff]; exact hw
        | decomp u elems =>
          rcases respectsSubtree_of_mem_sddReachableFrom G.nodes G.root v h.2.2 k hkr with
            ⟨wk, hwkSub, hwkResp⟩
          have hwkR := hwkResp; rw [RespectsSubtree, hnd] at hwkR
          rcases hwkR with ⟨huSub, l, r, rfl, helems, hpart⟩
          have hvalidLR : (Vtree.node l r).IsValid := (huSub.trans hwkSub).isValid h.1
          have hgetD : ∀ c (hc : c < k), map0.getD c 0 = map0[c]'(by omega) := fun c hc => by
            have hcM : c < map0.length := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcM]
          have helemReach : ∀ e ∈ elems, e.1 ∈ reach ∧ e.2 ∈ reach := fun e he => by
            rcases helems e he with ⟨hp, hs, _, _⟩
            exact sddReachableFrom_child G.nodes G.root k hkr (.node l r) elems hnd e he hp hs
          have helemOk : ∀ e ∈ elems,
              map0.getD e.1 0 < acc0.length ∧ map0.getD e.2 0 < acc0.length ∧
              Disjoint (varsAt acc0 (map0.getD e.1 0)) (varsAt acc0 (map0.getD e.2 0)) := by
            intro e he
            rcases helems e he with ⟨hp, hs, hpl, hsr⟩
            obtain ⟨hrp, hrs⟩ := helemReach e he
            rw [hgetD e.1 hp, hgetD e.2 hs]
            have hmp := hmapSpec e.1 hp (by omega)
            have hms := hmapSpec e.2 hs (by omega)
            exact ⟨hmp.1, hms.1, hvalidLR.2.2.mono ((hmp.2 hrp).2 l hpl) ((hms.2 hrs).2 r hsr)⟩
          have happ := appendSDDElems_spec acc0 map0 elems hinv0 helemOk
          rcases hres1 : appendSDDElems acc0 map0 elems with ⟨acc1, andIdxs⟩
          rw [hres1] at happ
          rcases happ with ⟨⟨ext1, hext1⟩, hlen1, har1, handLen, hinv1, hmem1⟩
          dsimp only at hext1 hlen1 har1 handLen hinv1 hmem1
          have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
              (acc1 ++ [.orNode andIdxs], map0 ++ [acc1.length]) := by
            simp [sddToDDNNFLoop, hprev, hkr, hnd, hres1]
          rw [hstep]
          have handLt : ∀ c ∈ andIdxs, c < acc1.length := fun c hc => by
            rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
            exact (hmem1 ⟨idx, by omega⟩ hidx).1
          have hinv2 : DDNNFTableInv (acc1 ++ [.orNode andIdxs]) := by
            refine hinv1.push (.orNode andIdxs) handLt (by intro _ h; cases h) ?_
            intro ks hks a b hab x; cases hks
            have haE : a.val < elems.length := by omega
            have hbE : b.val < elems.length := by omega
            have hma := hmem1 ⟨a.val, haE⟩ a.isLt
            have hmb := hmem1 ⟨b.val, hbE⟩ b.isLt
            change ¬(evalAt acc1 x (andIdxs[a.val]'a.isLt) = true ∧
              evalAt acc1 x (andIdxs[b.val]'b.isLt) = true)
            rw [hma.2.1 x, hmb.2.1 x]
            rintro ⟨h1, h2⟩
            rcases Bool.and_eq_true_iff.1 h1 with ⟨hp1, _⟩
            rcases Bool.and_eq_true_iff.1 h2 with ⟨hp2, _⟩
            rcases helems elems[a.val] (List.getElem_mem haE) with ⟨hpa, _, _, _⟩
            rcases helems elems[b.val] (List.getElem_mem hbE) with ⟨hpb, _, _, _⟩
            obtain ⟨hrpa, _⟩ := helemReach elems[a.val] (List.getElem_mem haE)
            obtain ⟨hrpb, _⟩ := helemReach elems[b.val] (List.getElem_mem hbE)
            rw [hgetD _ hpa, ((hmapSpec _ hpa (by omega)).2 hrpa).1 x] at hp1
            rw [hgetD _ hpb, ((hmapSpec _ hpb (by omega)).2 hrpb).1 x] at hp2
            exact hpart.2.1 ⟨a.val, haE⟩ ⟨b.val, hbE⟩ hab x ⟨hp1, hp2⟩
          have hgetNew : (acc1 ++ [.orNode andIdxs])[acc1.length]? = some (.orNode andIdxs) := by simp
          refine ⟨by simp [hmapLen],
            by rw [hsumTake, hndEq]; simp only [SDDNode.decompSize, List.length_append, List.length_singleton]; omega,
            by rw [hsumTake, hndEq]; simp only [SDDNode.decompSize, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, NNFNode.arity, handLen]; omega,
            hinv2, fun i hi hi2 => ?_⟩
          by_cases hik : i < k
          · have h12 : acc1 ++ [.orNode andIdxs] = acc0 ++ (ext1 ++ [.orNode andIdxs]) := by
              rw [hext1, List.append_assoc]
            rw [h12]; exact hstepOld (ext1 ++ [.orNode andIdxs]) acc1.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc1.length])[k]'hi2 = acc1.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            refine ⟨by simp, fun _ => ⟨fun x => ?_, fun w hw => ?_⟩⟩
            · have hltK : ∀ e ∈ elems, e.1 < k ∧ e.2 < k := fun e he => by
                rcases helems e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
              rw [evalAt_orNode hgetNew handLt, evalSDDAt_decomp hnd hltK]
              apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
              constructor
              · rintro ⟨c, hc, hce⟩
                rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
                have hidxE : idx < elems.length := by omega
                have hm := hmem1 ⟨idx, hidxE⟩ hidx
                rw [evalAt_append_prefix acc1 _ x _ hm.1, hm.2.1 x] at hce
                rcases helems elems[idx] (List.getElem_mem hidxE) with ⟨hp, hs, _, _⟩
                obtain ⟨hrp, hrs⟩ := helemReach elems[idx] (List.getElem_mem hidxE)
                rw [hgetD _ hp, hgetD _ hs,
                  ((hmapSpec _ hp (by omega)).2 hrp).1 x,
                  ((hmapSpec _ hs (by omega)).2 hrs).1 x] at hce
                exact ⟨elems[idx], List.getElem_mem hidxE, hce⟩
              · rintro ⟨e, he, hee⟩
                rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
                have hidxA : idx < andIdxs.length := by omega
                have hm := hmem1 ⟨idx, hidx⟩ hidxA
                refine ⟨andIdxs[idx], List.getElem_mem hidxA, ?_⟩
                rw [evalAt_append_prefix acc1 _ x _ hm.1, hm.2.1 x]
                rcases helems elems[idx] (List.getElem_mem hidx) with ⟨hp, hs, _, _⟩
                obtain ⟨hrp, hrs⟩ := helemReach elems[idx] (List.getElem_mem hidx)
                rw [hgetD _ hp, hgetD _ hs,
                  ((hmapSpec _ hp (by omega)).2 hrp).1 x,
                  ((hmapSpec _ hs (by omega)).2 hrs).1 x]
                exact hee
            · rw [RespectsSubtree, hnd] at hw
              rcases hw with ⟨huSubW, l', r', hlrEq, _, _⟩; cases hlrEq
              rw [varsAt_orNode hgetNew handLt]; intro var hvar
              rcases (mem_unionFinsets andIdxs _ var).1 hvar with ⟨c, hc, hvc⟩
              rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
              have hidxE : idx < elems.length := by omega
              have hm := hmem1 ⟨idx, hidxE⟩ hidx
              rw [varsAt_append_prefix acc1 _ _ hm.1, hm.2.2, Finset.mem_union] at hvc
              rcases helems elems[idx] (List.getElem_mem hidxE) with ⟨hp, hs, hpl, hsr⟩
              obtain ⟨hrp, hrs⟩ := helemReach elems[idx] (List.getElem_mem hidxE)
              rw [hgetD _ hp, hgetD _ hs] at hvc
              rcases hvc with hvL | hvR
              · exact huSubW.vars_subset (Finset.mem_union_left _ (((hmapSpec _ hp (by omega)).2 hrp).2 l hpl hvL))
              · exact huSubW.vars_subset (Finset.mem_union_right _ (((hmapSpec _ hs (by omega)).2 hrs).2 r hsr hvR))
    · have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
          (acc0 ++ [.const false], map0 ++ [acc0.length]) := by
        simp [sddToDDNNFLoop, hprev, hkr]
      rw [hstep]
      refine ⟨by simp [hmapLen],
        by rw [hsumTake]; simp only [List.length_append, List.length_singleton]; omega,
        by rw [hsumTake]; simp only [List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, NNFNode.arity]; omega,
        hinv0.push (.const false) (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h),
        fun i hi hi2 => ?_⟩
      by_cases hik : i < k
      · exact hstepOld [.const false] acc0.length i hik hi2
      · have hieq : i = k := by omega
        subst i
        have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
          rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
        dsimp only; rw [hgetEnd]; exact ⟨by simp, fun hir => absurd hir hkr⟩

/-- **Linear-Size `SDD` → `d-DNNF` Embedding Theorem (Darwiche '11 / XCD '12):**
every vtree-respecting `SDD n` compiles into an equivalent `IsDDNNF` of size `≤ G.size` and
`edgeSize ≤ 4 * G.size`! -/
theorem sddToDDNNF_spec {n : Nat} {v : Vtree n} {G : SDD n} (h : IsSDDRespecting v G) :
    IsDDNNF (sddToDDNNF G) ∧
    (sddToDDNNF G).size ≤ G.size ∧
    (sddToDDNNF G).edgeSize ≤ 4 * G.size ∧
    ∀ x : Fin n → Bool, evalNNF (sddToDDNNF G) x = evalSDD G x := by
  have hsp := sddToDDNNFLoop_spec h G.nodes.length (Nat.le_refl _)
  dsimp only at hsp
  rcases hres : sddToDDNNFLoop G (sddReachableFrom G.nodes G.root) G.nodes.length [] [] with ⟨ns, mp⟩
  rw [hres] at hsp
  rcases hsp with ⟨hmapLen, hlenB, harB, hinv, hmapSpec⟩
  dsimp only at hmapLen hlenB harB hinv hmapSpec
  have htake : G.nodes.take G.nodes.length = G.nodes := List.take_length
  rw [htake] at hlenB harB
  have hrLt : G.root < mp.length := by have := h.2.1.1; omega
  have hgetD : mp.getD G.root 0 = mp[G.root]'hrLt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrLt]
  have hm := hmapSpec G.root h.2.1.1 hrLt
  have hreachSelf : G.root ∈ sddReachableFrom G.nodes G.root := mem_sddReachableFrom_self G.nodes G.root
  have hsddEq : sddToDDNNF G = ⟨ns, mp.getD G.root 0⟩ := by simp [sddToDDNNF, hres]
  rw [hsddEq]
  refine ⟨⟨⟨?_, hinv.wf⟩, hinv.dec, hinv.det⟩, ?_, ?_, fun x => ?_⟩
  · change mp.getD G.root 0 < ns.length; rw [hgetD]; exact hm.1
  · change ns.length ≤ G.nodes.length + (G.nodes.map SDDNode.decompSize).sum; exact hlenB
  · change ns.length + (ns.map NNFNode.arity).sum ≤ 4 * (G.nodes.length + (G.nodes.map SDDNode.decompSize).sum)
    omega
  · change evalAt ns x (mp.getD G.root 0) = evalSDDAt G.nodes x G.root
    rw [hgetD]; exact (hm.2 hreachSelf).1 x

/-! ### `SDD` & `SDD_c` Compilation Languages and Succinctness Chain `d-DNNF ≤_s SDD ≤_s SDD_c ≤_s OBDD` -/

/-- Representation wrapper for the `SDD` and `SDD_c` compilation languages across all `n : Nat`. -/
structure SDDRep (n : Nat) where
  -- Optional vtree (required for `n > 0`).
  vtree : Option (Vtree n)
  -- Underlying concrete SDD DAG.
  sdd : SDD n

/-- The Darwiche–XCD general (uncompressed) `SDD` compilation language. -/
def sddLang : CompilationLanguage where
  Rep := SDDRep
  valid := fun {n} r =>
    if n = 0 then ∃ b : Bool, r.sdd = ⟨[.const b], 0⟩
    else ∃ v : Vtree n, r.vtree = some v ∧ IsSDDRespecting v r.sdd
  eval := fun r x => evalSDD r.sdd x
  size := fun r => r.sdd.size

/-- The Xue–Choi–Darwiche canonical compressed & trimmed `SDD_c` compilation language. -/
def sddcLang : CompilationLanguage where
  Rep := SDDRep
  valid := fun {n} r =>
    if n = 0 then ∃ b : Bool, r.sdd = ⟨[.const b], 0⟩
    else ∃ v : Vtree n, r.vtree = some v ∧
      IsSDDRespecting v r.sdd ∧ IsCompressedSDD r.sdd ∧ IsTrimmedSDD r.sdd
  eval := fun r x => evalSDD r.sdd x
  size := fun r => r.sdd.size

/-- Trivial inclusion `SDD ≤_s SDD_c`: every compressed trimmed SDD is a valid SDD. -/
theorem sdd_le_sddc : AtLeastAsSuccinct sddLang sddcLang := by
  refine ⟨1, 1, fun n r hr => ?_⟩
  refine ⟨r, ?_, fun _ => rfl, by simp [sddLang, sddcLang]; omega⟩
  by_cases hn : n = 0
  · simp [sddLang, sddcLang, hn] at hr ⊢; exact hr
  · simp only [sddLang, sddcLang, hn, ↓reduceIte] at hr ⊢
    rcases hr with ⟨v, hv, hresp, _, _⟩; exact ⟨v, hv, hresp⟩

/-- **Xue–Choi–Darwiche (`2012`) Succinctness Inclusion `SDD_c ≤_s OBDD`:**
every well-ordered `OBDD` compiles (via `reduceOBDD` and `robddToCompressedTrimmedSDD`) into an
equivalent compressed, trimmed `SDD` of linear size `≤ 5 * G.size`. -/
theorem sddc_le_obdd : AtLeastAsSuccinct sddcLang obddLang := by
  refine ⟨5, 1, fun n G hwo => ?_⟩
  by_cases hn : n = 0
  · subst hn
    let b := evalOBDD G.bdd Fin.elim0
    refine ⟨⟨none, ⟨[.const b], 0⟩⟩, by simp [sddcLang], fun x => ?_, by
      simp [sddcLang, obddLang, SDD.size, SDD.nodeCount, SDD.decompSize, SDDNode.decompSize]; omega⟩
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hx
    exact evalSDDAt_const [SDDNode.const b] Fin.elim0 rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let R := reduceOBDD G.order G.bdd
    have hred : IsReduced G.order R := reduceOBDD_isReduced hwo
    have hszR : R.size ≤ G.bdd.size := reduceOBDD_size_le hwo
    have hevR : ∀ x, evalOBDD R x = evalOBDD G.bdd x := reduceOBDD_eval hwo
    have hsp := robddToCompressedTrimmedSDD_spec hpos G.order R hred
    refine ⟨⟨some (rightLinearVtree G.order hpos), robddToCompressedTrimmedSDD G.order R⟩,
      by simp only [sddcLang, hn, ↓reduceIte]; exact ⟨_, rfl, hsp.1, hsp.2.1, hsp.2.2.1⟩,
      fun x => (hsp.2.2.2.2 x).trans (hevR x), ?_⟩
    simp only [sddcLang, obddLang, Nat.pow_one]
    have := hsp.2.2.2.1; omega

/-- Corollary: `SDD ≤_s OBDD`. -/
theorem sdd_le_obdd : AtLeastAsSuccinct sddLang obddLang :=
  atLeastAsSuccinct_trans sdd_le_sddc sddc_le_obdd

/-- **Darwiche (`2011`) / XCD (`2012`) Succinctness Inclusion `d-DNNF ≤_s SDD`:**
every vtree-respecting `SDD` compiles into an equivalent `d-DNNF` of linear `edgeSize ≤ 4 * S.size`. -/
theorem ddnnf_le_sdd : AtLeastAsSuccinct ddnnfLang sddLang := by
  refine ⟨4, 1, fun n r hr => ?_⟩
  by_cases hn : n = 0
  · simp only [sddLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨b, hsdd⟩
    let G0 : NNF n := ⟨[.const b], 0⟩
    refine ⟨G0, ?_, fun x => by simp [ddnnfLang, sddLang, hsdd, evalNNF, evalSDD, G0,
        evalAt_const _ _ (show ([NNFNode.const b])[0]? = some (.const b) from rfl),
        evalSDDAt_const _ _ (show ([SDDNode.const b])[0]? = some (.const b) from rfl)], ?_⟩
    · refine ⟨⟨by simp [G0], fun i nd hnd c hc => by
        cases i with
        | zero => simp [G0] at hnd; subst hnd; simp [NNFNode.children] at hc
        | succ _ => simp [G0] at hnd⟩,
        fun i ks hnd => by cases i <;> simp [G0] at hnd,
        fun i ks hnd => by cases i <;> simp [G0] at hnd⟩
    · simp [ddnnfLang, sddLang, G0, NNF.edgeSize, NNFNode.arity]; omega
  · simp only [sddLang, hn, ↓reduceIte] at hr
    rcases hr with ⟨v, _, hresp⟩
    have hsp := sddToDDNNF_spec hresp
    refine ⟨sddToDDNNF r.sdd, hsp.1, hsp.2.2.2, ?_⟩
    simp only [ddnnfLang, sddLang, Nat.pow_one]
    have := hsp.2.2.1; omega

/-- Corollary: `d-DNNF ≤_s SDD_c`. -/
theorem ddnnf_le_sddc : AtLeastAsSuccinct ddnnfLang sddcLang :=
  atLeastAsSuccinct_trans ddnnf_le_sdd sdd_le_sddc

/-- Linear-time consistency query (`CO`) on any `SDD` via `sddToDDNNF`. -/
def sddConsistent {n : Nat} (G : SDD n) : Bool :=
  dnnfConsistent (sddToDDNNF G)

/-- Exact model counting (`CT`) on any `SDD` via `sddToDDNNF`. -/
def sddModelCount {n : Nat} (G : SDD n) : Nat :=
  ddnnfModelCount (sddToDDNNF G)

/-- Exactness of `sddConsistent` on any vtree-respecting `SDD`. -/
theorem sdd_consistent_iff_sat {n : Nat} {v : Vtree n} {G : SDD n} (h : IsSDDRespecting v G) :
    sddConsistent G = true ↔ ∃ x : Fin n → Bool, evalSDD G x = true := by
  have hsp := sddToDDNNF_spec h
  rw [sddConsistent, dnnf_consistent_iff_sat ⟨hsp.1.1, hsp.1.2.1⟩]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (hsp.2.2.2 x).symm.trans hx⟩,
    fun ⟨x, hx⟩ => ⟨x, (hsp.2.2.2 x).trans hx⟩⟩

/-- Exactness of `sddModelCount` on any vtree-respecting `SDD`. -/
theorem sdd_modelCount_eq_card {n : Nat} {v : Vtree n} {G : SDD n} (h : IsSDDRespecting v G) :
    sddModelCount G = (Finset.univ.filter fun x : Fin n → Bool => evalSDD G x = true).card := by
  have hsp := sddToDDNNF_spec h
  rw [sddModelCount, ddnnf_modelCount_eq_card hsp.1]
  congr 1; ext x; simp [hsp.2.2.2 x]

/-! ## Section 6: Linear Negation (`sddNot`), Conditioning & Quadratic Uncompressed `APPLY` -/

/-- Negates a single SDD node, keeping primes in `[0, offset)` and shifting subs to `[offset, 2*offset)`. -/
def negateSDDNode {n : Nat} (offset : Nat) : SDDNode n → SDDNode n
  | .const b => .const (!b)
  | .lit v pos => .lit v (!pos)
  | .decomp u elems => .decomp u (elems.map fun e => (e.1, offset + e.2))

/-- **Linear-Size SDD Negation (`¬C`):** keeps original vertices for primes and appends negated
copies for subs, preserving vtree respect, normalization, compression, and trimming in size `2 * G.size`. -/
def sddNot {n : Nat} (G : SDD n) : SDD n :=
  ⟨G.nodes ++ G.nodes.map (negateSDDNode G.nodes.length), G.nodes.length + G.root⟩

/-- `sddNot` doubles SDD size identically. -/
theorem sddNot_size {n : Nat} (G : SDD n) : (sddNot G).size = 2 * G.size := by
  have hmapD : ((G.nodes.map (negateSDDNode G.nodes.length)).map SDDNode.decompSize) =
      G.nodes.map SDDNode.decompSize := by
    rw [List.map_map]; apply List.map_congr_left; intro nd _
    cases nd <;> simp [negateSDDNode, SDDNode.decompSize]
  unfold sddNot SDD.size SDD.nodeCount SDD.decompSize
  simp only [List.length_append, List.length_map, List.map_append, List.sum_append, hmapD]; omega

/-- Helper: in any `(X, Y)`-partition, for each `x` there is a unique index `k0` whose prime holds,
and evaluating `elems.any (fun e => eval e.1 x && g e)` equals `g elems[k0]`. -/
private theorem partition_any_eq_of_prime {n : Nat} {nodes : List (SDDNode n)}
    {elems : List (Nat × Nat)} (hpart : IsPartition nodes elems) (x : Fin n → Bool)
    {k0 : Nat} (hk0 : k0 < elems.length) (hp0 : evalSDDAt nodes x elems[k0].1 = true)
    (g : Nat × Nat → Bool) :
    elems.any (fun e => evalSDDAt nodes x e.1 && g e) = g elems[k0] := by
  have huniq : ∀ k (hk : k < elems.length), evalSDDAt nodes x elems[k].1 = true → k = k0 := by
    intro k hk hpk; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hpart.2.1 ⟨k, hk⟩ ⟨k0, hk0⟩ hlt x ⟨hpk, hp0⟩
    · exact hpart.2.1 ⟨k0, hk0⟩ ⟨k, hk⟩ hgt x ⟨hp0, hpk⟩
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
  refine ⟨fun ⟨e, he, hpe, hge⟩ => by
    rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
    have hkk := huniq k hk hpe; subst hkk; exact hge,
    fun hge => ⟨elems[k0], List.getElem_mem hk0, hp0, hge⟩⟩

/-- Helper: negating every sub in an `(X, Y)`-partition negates the disjunction. -/
private theorem partition_any_neg {n : Nat} {nodes : List (SDDNode n)} {elems : List (Nat × Nat)}
    (hpart : IsPartition nodes elems) (x : Fin n → Bool) :
    elems.any (fun e => evalSDDAt nodes x e.1 && !evalSDDAt nodes x e.2) =
      !(elems.any (fun e => evalSDDAt nodes x e.1 && evalSDDAt nodes x e.2)) := by
  rcases hpart.2.2 x with ⟨e0, he0, hp0⟩
  rcases List.getElem_of_mem he0 with ⟨k0, hk0, rfl⟩
  rw [partition_any_eq_of_prime hpart x hk0 hp0 (fun e => !evalSDDAt nodes x e.2),
    partition_any_eq_of_prime hpart x hk0 hp0 (fun e => evalSDDAt nodes x e.2)]

/-- **Xue–Choi–Darwiche (`2012`) Linear Negation Theorem (`sddNot`):**
for any vtree-respecting `SDD`, `sddNot G` computes `!evalSDD G x` in exact size `2 * G.size`,
preserving `IsSDDRespecting v`. -/
theorem sddNot_spec {n : Nat} {v : Vtree n} {G : SDD n} (h : IsSDDRespecting v G) :
    IsSDDRespecting v (sddNot G) ∧
    (sddNot G).size = 2 * G.size ∧
    ∀ x : Fin n → Bool, evalSDD (sddNot G) x = !evalSDD G x := by
  let N := G.nodes.length
  let ns := G.nodes ++ G.nodes.map (negateSDDNode N)
  have hgetNeg : ∀ i (hi : i < N), ns[N + i]? = some (negateSDDNode N (G.nodes[i]'hi)) := fun i hi => by
    simp only [ns, List.getElem?_append_right (by omega : N ≤ N + i),
      show N + i - G.nodes.length = i by omega,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
  have hwf : (sddNot G).WellFormed := by
    refine ⟨by simp [sddNot]; have := h.2.1.1; omega, fun i u elems hnd e he => ?_⟩
    change ns[i]? = some (.decomp u elems) at hnd
    by_cases hi : i < N
    · rw [List.getElem?_append_left hi] at hnd; exact h.2.1.2 i u elems hnd e he
    · have hi2 : i < 2 * N := by
        by_contra hge; rw [List.getElem?_eq_none (by simp [ns]; omega)] at hnd; cases hnd
      have hieq : i = N + (i - N) := by omega
      rw [hieq, hgetNeg (i - N) (by omega), Option.some.injEq] at hnd
      cases hnd0 : G.nodes[i - N]'(by omega) with
      | const _ | lit _ _ => rw [hnd0] at hnd; simp [negateSDDNode] at hnd
      | decomp u0 elems0 =>
        rw [hnd0] at hnd; simp only [negateSDDNode, SDDNode.decomp.injEq] at hnd
        obtain ⟨rfl, rfl⟩ := hnd
        rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
        have hlt := h.2.1.2 (i - N) u0 elems0 (by rw [List.getElem?_eq_getElem (by omega), hnd0]) e0 he0
        omega
  have hevalNeg : ∀ (i : Nat), i < N → ∀ (w : Vtree n), RespectsSubtree G.nodes w i →
      ∀ x : Fin n → Bool, evalSDDAt ns x (N + i) = !evalSDDAt G.nodes x i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi w hr x
      have hr' := hr; rw [RespectsSubtree] at hr'
      cases hnd : G.nodes[i]? with
      | none => simp [hnd] at hr'
      | some nd =>
        simp only [hnd] at hr'
        have hgi : G.nodes[i]'hi = nd := by rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hnd; exact hnd
        have hneg := hgetNeg i hi; rw [hgi] at hneg
        cases nd with
        | const b => rw [evalSDDAt_const _ _ hneg, evalSDDAt_const _ _ hnd]
        | lit var pos => rw [evalSDDAt_lit _ _ hneg, evalSDDAt_lit _ _ hnd]; cases pos <;> cases x var <;> rfl
        | decomp u elems =>
          rcases hr' with ⟨_, l, r, rfl, helems, hpart⟩
          have hlt0 : ∀ e ∈ elems, e.1 < i ∧ e.2 < i := fun e he => by
            rcases helems e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
          have hlt1 : ∀ e ∈ elems.map (fun e => (e.1, N + e.2)), e.1 < N + i ∧ e.2 < N + i := by
            intro e he; rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
            obtain ⟨hp, hs⟩ := hlt0 e0 he0; omega
          rw [evalSDDAt_decomp hneg hlt1, evalSDDAt_decomp hnd hlt0, List.any_map, ← partition_any_neg hpart x]
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
          constructor <;> rintro ⟨e, he, hval⟩ <;> rcases helems e he with ⟨hp, hs, _, hsr⟩
          · rw [evalSDDAt_append_prefix G.nodes _ x e.1 (Nat.lt_trans hp hi),
              ih e.2 hs (Nat.lt_trans hs hi) r hsr x] at hval
            exact ⟨e, he, hval⟩
          · refine ⟨e, he, ?_⟩
            rw [evalSDDAt_append_prefix G.nodes _ x e.1 (Nat.lt_trans hp hi),
              ih e.2 hs (Nat.lt_trans hs hi) r hsr x]; exact hval
  have hrespNeg : ∀ (i : Nat), i < N → ∀ (w : Vtree n), RespectsSubtree G.nodes w i →
      RespectsSubtree ns w (N + i) := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi w hr
      have hr' := hr; rw [RespectsSubtree] at hr'
      cases hnd : G.nodes[i]? with
      | none => simp [hnd] at hr'
      | some nd =>
        simp only [hnd] at hr'
        have hgi : G.nodes[i]'hi = nd := by rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hnd; exact hnd
        have hneg := hgetNeg i hi; rw [hgi] at hneg
        rw [RespectsSubtree, hneg]
        cases nd with
        | const _ => trivial
        | lit _ _ => exact hr'
        | decomp u elems =>
          rcases hr' with ⟨hsub, l, r, rfl, helems, hpart⟩
          refine ⟨hsub, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
          · rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
            rcases helems e0 he0 with ⟨hp, hs, hpl, hsr⟩
            exact ⟨by omega, by omega, hpl.append_prefix (Nat.lt_trans hp hi),
              ih e0.2 hs (Nat.lt_trans hs hi) r hsr⟩
          · intro e he; rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
            rcases helems e0 he0 with ⟨hp, _, _, _⟩
            rcases hpart.1 e0 he0 with ⟨x, hx⟩
            exact ⟨x, by rw [evalSDDAt_append_prefix G.nodes _ x e0.1 (Nat.lt_trans hp hi)]; exact hx⟩
          · intro a b hab x
            have ha0 : a.val < elems.length := by simpa using a.isLt
            have hb0 : b.val < elems.length := by simpa using b.isLt
            rcases helems elems[a.val] (List.getElem_mem ha0) with ⟨hpa, _, _, _⟩
            rcases helems elems[b.val] (List.getElem_mem hb0) with ⟨hpb, _, _, _⟩
            change ¬(evalSDDAt ns x ((elems.map fun e => (e.1, N + e.2))[a.val]'a.isLt).1 = true ∧
              evalSDDAt ns x ((elems.map fun e => (e.1, N + e.2))[b.val]'b.isLt).1 = true)
            rw [List.getElem_map, List.getElem_map]; dsimp only
            rw [evalSDDAt_append_prefix G.nodes _ x _ (Nat.lt_trans hpa hi),
              evalSDDAt_append_prefix G.nodes _ x _ (Nat.lt_trans hpb hi)]
            exact hpart.2.1 ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab x
          · intro x; rcases hpart.2.2 x with ⟨e0, he0, hx⟩
            rcases helems e0 he0 with ⟨hp, _, _, _⟩
            exact ⟨(e0.1, N + e0.2), List.mem_map.2 ⟨e0, he0, rfl⟩,
              by rw [evalSDDAt_append_prefix G.nodes _ x e0.1 (Nat.lt_trans hp hi)]; exact hx⟩
  exact ⟨⟨h.1, hwf, hrespNeg G.root h.2.1.1 v h.2.2⟩, sddNot_size G,
    fun x => hevalNeg G.root h.2.1.1 v h.2.2 x⟩

/-- `sddNot` preserves both compression (`IsCompressedSDD`) and trimming (`IsTrimmedSDD`) whenever
every decomposition node in `G` satisfies `IsPartition`. -/
theorem sddNot_preserves_compressed_trimmed {n : Nat} {G : SDD n} (hwf : G.WellFormed)
    (hallPart : ∀ (i : Nat) (u : Vtree n) (elems : List (Nat × Nat)),
      G.nodes[i]? = some (SDDNode.decomp u elems) → IsPartition G.nodes elems) :
    (IsCompressedSDD G → IsCompressedSDD (sddNot G)) ∧
    (IsTrimmedSDD G → IsTrimmedSDD (sddNot G)) := by
  let N := G.nodes.length; let ns := G.nodes ++ G.nodes.map (negateSDDNode N)
  have hgetNeg : ∀ i (hi : i < N), ns[N + i]? = some (negateSDDNode N (G.nodes[i]'hi)) := fun i hi => by
    simp only [ns, List.getElem?_append_right (by omega : N ≤ N + i), show N + i - G.nodes.length = i by omega,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
  have hdecNeg : ∀ {i u elems}, ¬i < N → ns[i]? = some (.decomp u elems) →
      ∃ (j : Nat) (_ : j < N) (elems0 : List (Nat × Nat)),
        G.nodes[j]? = some (.decomp u elems0) ∧ elems = elems0.map (fun e => (e.1, N + e.2)) := by
    intro i u elems hge hnd
    have hi2 : i < 2 * N := by
      by_contra h; rw [List.getElem?_eq_none (by simp [ns]; omega)] at hnd; cases hnd
    have hieq : i = N + (i - N) := by omega
    rw [hieq, hgetNeg (i - N) (by omega), Option.some.injEq] at hnd
    cases hgi : G.nodes[i - N]'(by omega) with
    | const _ | lit _ _ => rw [hgi] at hnd; simp [negateSDDNode] at hnd
    | decomp u0 elems0 =>
      rw [hgi] at hnd; simp only [negateSDDNode, SDDNode.decomp.injEq] at hnd
      obtain ⟨rfl, rfl⟩ := hnd
      exact ⟨i - N, by omega, elems0, by rw [List.getElem?_eq_getElem (by omega), hgi], rfl⟩
  have hevalAll : ∀ (i : Nat), i < N → ∀ x : Fin n → Bool,
      evalSDDAt ns x (N + i) = !evalSDDAt G.nodes x i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi x; have hnd : G.nodes[i]? = some (G.nodes[i]'hi) := List.getElem?_eq_getElem hi
      have hneg := hgetNeg i hi
      cases hgi : G.nodes[i]'hi with
      | const b => rw [hgi] at hnd hneg; rw [evalSDDAt_const _ _ hneg, evalSDDAt_const _ _ hnd]
      | lit var pos =>
        rw [hgi] at hnd hneg; rw [evalSDDAt_lit _ _ hneg, evalSDDAt_lit _ _ hnd]
        cases pos <;> cases x var <;> rfl
      | decomp u elems =>
        rw [hgi] at hnd hneg; have hlt0 := hwf.2 i u elems hnd
        have hlt1 : ∀ e ∈ elems.map (fun e => (e.1, N + e.2)), e.1 < N + i ∧ e.2 < N + i := fun e he => by
          rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩; obtain ⟨hp, hs⟩ := hlt0 e0 he0; omega
        rw [evalSDDAt_decomp hneg hlt1, evalSDDAt_decomp hnd hlt0, List.any_map,
          ← partition_any_neg (hallPart i u elems hnd) x]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
        constructor <;> rintro ⟨e, he, hval⟩ <;> obtain ⟨hp, hs⟩ := hlt0 e he
        · rw [evalSDDAt_append_prefix G.nodes _ x e.1 (Nat.lt_trans hp hi),
            ih e.2 hs (Nat.lt_trans hs hi) x] at hval; exact ⟨e, he, hval⟩
        · exact ⟨e, he, by rw [evalSDDAt_append_prefix G.nodes _ x e.1 (Nat.lt_trans hp hi),
            ih e.2 hs (Nat.lt_trans hs hi) x]; exact hval⟩
  constructor
  · intro hcomp i u elems hnd a b hab; change ns[i]? = some (.decomp u elems) at hnd
    by_cases hi : i < N
    · rw [List.getElem?_append_left hi] at hnd; rcases hcomp i u elems hnd a b hab with ⟨x, hx⟩
      have hpa := (hwf.2 i u elems hnd elems[a] (List.getElem_mem a.isLt)).2
      have hpb := (hwf.2 i u elems hnd elems[b] (List.getElem_mem b.isLt)).2
      exact ⟨x, by change evalSDDAt ns x _ ≠ evalSDDAt ns x _; rw [evalSDDAt_append_prefix G.nodes _ x _
        (Nat.lt_trans hpa hi), evalSDDAt_append_prefix G.nodes _ x _ (Nat.lt_trans hpb hi)]; exact hx⟩
    · rcases hdecNeg hi hnd with ⟨j, hj, elems0, hnd0, rfl⟩
      have ha0 : a.val < elems0.length := by simpa using a.isLt
      have hb0 : b.val < elems0.length := by simpa using b.isLt
      rcases hcomp j u elems0 hnd0 ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab with ⟨x, hx⟩
      have hsa := (hwf.2 j u elems0 hnd0 elems0[a.val] (List.getElem_mem ha0)).2
      have hsb := (hwf.2 j u elems0 hnd0 elems0[b.val] (List.getElem_mem hb0)).2
      refine ⟨x, ?_⟩
      change evalSDDAt ns x ((elems0.map fun e => (e.1, N + e.2))[a.val]'a.isLt).2 ≠
        evalSDDAt ns x ((elems0.map fun e => (e.1, N + e.2))[b.val]'b.isLt).2
      rw [List.getElem_map, List.getElem_map]; dsimp only
      rw [hevalAll _ (by omega) x, hevalAll _ (by omega) x]; exact fun heq => hx (Bool.not_inj heq)
  · intro htrim i u elems hnd; change ns[i]? = some (.decomp u elems) at hnd
    by_cases hi : i < N
    · rw [List.getElem?_append_left hi] at hnd
      rcases htrim i u elems hnd with ⟨hlen2, e, he, x, y, hxy⟩
      have hse := (hwf.2 i u elems hnd e he).2
      exact ⟨hlen2, e, he, x, y, by change evalSDDAt ns x e.2 ≠ evalSDDAt ns y e.2; rw [
        evalSDDAt_append_prefix G.nodes _ x e.2 (Nat.lt_trans hse hi),
        evalSDDAt_append_prefix G.nodes _ y e.2 (Nat.lt_trans hse hi)]; exact hxy⟩
    · rcases hdecNeg hi hnd with ⟨j, hj, elems0, hnd0, rfl⟩
      rcases htrim j u elems0 hnd0 with ⟨hlen2, e, he, x, y, hxy⟩
      have hse := (hwf.2 j u elems0 hnd0 e he).2
      refine ⟨by simpa using hlen2, (e.1, N + e.2), List.mem_map.2 ⟨e, he, rfl⟩, x, y, ?_⟩
      change evalSDDAt ns x (N + e.2) ≠ evalSDDAt ns y (N + e.2)
      rw [hevalAll _ (by omega) x, hevalAll _ (by omega) y]; exact fun heq => hxy (Bool.not_inj heq)

/-! ### Uncompressed Linear-Size Conditioning (`sddConditionUncompressed`) -/

/-- Single-node conditioning for an SDD node: replaces literals of `v` with constants and drops
primes that become unsatisfiable under `v ↦ val`. -/
def conditionSDDNode {n : Nat} (nodes : List (SDDNode n)) (v : Fin n) (val : Bool) :
    SDDNode n → SDDNode n
  | .const b => .const b
  | .lit w pos => if w = v then .const (if pos then val else !val) else .lit w pos
  | .decomp u elems =>
      .decomp u (elems.filter fun e =>
        decide (∃ x : Fin n → Bool, evalSDDAt nodes (Function.update x v val) e.1 = true))

/-- **Uncompressed SDD Conditioning (`CD`):** conditions variable `v` to `val` in size `≤ G.size`,
preserving vtree respect (while possibly breaking compression). -/
def sddConditionUncompressed {n : Nat} (G : SDD n) (v : Fin n) (val : Bool) : SDD n :=
  ⟨G.nodes.map (conditionSDDNode G.nodes v val), G.root⟩

/-- `sddConditionUncompressed` never increases SDD size. -/
theorem sddConditionUncompressed_size_le {n : Nat} (G : SDD n) (v : Fin n) (val : Bool) :
    (sddConditionUncompressed G v val).size ≤ G.size := by
  have hsum : ∀ ls : List (SDDNode n),
      ((ls.map (conditionSDDNode G.nodes v val)).map SDDNode.decompSize).sum ≤
        (ls.map SDDNode.decompSize).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons nd rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : (conditionSDDNode G.nodes v val nd).decompSize ≤ nd.decompSize := by
        cases nd with
        | const _ => simp [conditionSDDNode, SDDNode.decompSize]
        | lit w _ => by_cases hw : w = v <;> simp [conditionSDDNode, hw, SDDNode.decompSize]
        | decomp _ elems => simp [conditionSDDNode, SDDNode.decompSize, List.length_filter_le]
      omega
  unfold sddConditionUncompressed SDD.size SDD.nodeCount SDD.decompSize
  simp only [List.length_map]
  have := hsum G.nodes; omega

/-- Exact evaluation and vtree-respect theorem for `sddConditionUncompressed`. -/
theorem sddConditionUncompressed_spec {n : Nat} {vt : Vtree n} {G : SDD n}
    (h : IsSDDRespecting vt G) (v : Fin n) (val : Bool) :
    IsSDDRespecting vt (sddConditionUncompressed G v val) ∧
    (sddConditionUncompressed G v val).size ≤ G.size ∧
    ∀ x : Fin n → Bool, evalSDD (sddConditionUncompressed G v val) x =
      evalSDD G (Function.update x v val) := by
  let ns := G.nodes.map (conditionSDDNode G.nodes v val)
  have hevalAt : ∀ (i : Nat) (x : Fin n → Bool),
      evalSDDAt ns x i = evalSDDAt G.nodes (Function.update x v val) i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro x; rw [evalSDDAt, evalSDDAt, List.getElem?_map]
      cases hnd : G.nodes[i]? with
      | none => rfl
      | some nd =>
        simp only [Option.map_some]
        cases nd with
        | const _ => rfl
        | lit w pos =>
          by_cases hw : w = v
          · subst hw; simp [conditionSDDNode]
          · simp [conditionSDDNode, hw]
        | decomp u elems =>
          simp only [conditionSDDNode]; apply Bool.eq_iff_iff.2
          simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨e, ⟨he, _⟩, hval⟩; refine ⟨e, he, ?_⟩
            by_cases hp : e.1 < i
            · by_cases hs : e.2 < i
              · simp only [hp, hs, ↓reduceDIte] at hval ⊢; rw [← ih e.1 hp x, ← ih e.2 hs x]; exact hval
              · simp [hp, hs] at hval
            · simp [hp] at hval
          · rintro ⟨e, he, hval⟩
            by_cases hp : e.1 < i
            · by_cases hs : e.2 < i
              · simp only [hp, hs, ↓reduceDIte, Bool.and_eq_true] at hval
                refine ⟨e, ⟨he, ⟨x, hval.1⟩⟩, ?_⟩; simp only [hp, hs, ↓reduceDIte, Bool.and_eq_true]
                exact ⟨(ih e.1 hp x).trans hval.1, (ih e.2 hs x).trans hval.2⟩
              · simp [hp, hs] at hval
            · simp [hp] at hval
  have hwf : (sddConditionUncompressed G v val).WellFormed := by
    refine ⟨by simpa [sddConditionUncompressed] using h.2.1.1, fun i u elems hnd e he => ?_⟩
    change ns[i]? = some (.decomp u elems) at hnd; simp only [ns, List.getElem?_map] at hnd
    cases horig : G.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      simp only [horig, Option.map_some, Option.some.injEq] at hnd
      cases orig with
      | const _ => simp [conditionSDDNode] at hnd
      | lit w _ => by_cases hw : w = v <;> simp [conditionSDDNode, hw] at hnd
      | decomp u0 elems0 =>
        simp only [conditionSDDNode, SDDNode.decomp.injEq] at hnd; obtain ⟨rfl, rfl⟩ := hnd
        exact h.2.1.2 i u0 elems0 horig e (List.mem_filter.1 he).1
  have hresp : ∀ (i : Nat) (w : Vtree n), RespectsSubtree G.nodes w i → RespectsSubtree ns w i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro w hr; have hr' := hr; rw [RespectsSubtree] at hr'
      rw [RespectsSubtree, show ns[i]? = (G.nodes[i]?).map (conditionSDDNode G.nodes v val) by simp [ns]]
      cases hnd : G.nodes[i]? with
      | none => simp [hnd] at hr'
      | some nd =>
        simp only [hnd] at hr'; simp only [Option.map_some]
        cases nd with
        | const _ => trivial
        | lit u _ => by_cases hu : u = v <;> simp [conditionSDDNode, hu, hr']
        | decomp u elems =>
          rcases hr' with ⟨hsub, l, r, rfl, helems, hpart⟩; simp only [conditionSDDNode]
          let filt := elems.filter fun e =>
            decide (∃ x : Fin n → Bool, evalSDDAt G.nodes (Function.update x v val) e.1 = true)
          refine ⟨hsub, l, r, rfl, fun e he => ?_, fun e he => ?_, fun a b hab x => ?_, fun x => ?_⟩
          · rcases helems e (List.mem_filter.1 he).1 with ⟨hp, hs, hpl, hsr⟩
            exact ⟨hp, hs, ih e.1 hp l hpl, ih e.2 hs r hsr⟩
          · rcases (List.mem_filter.1 he).2 |> of_decide_eq_true with ⟨x, hx⟩; exact ⟨x, (hevalAt e.1 x).trans hx⟩
          · have hpw : filt.Pairwise fun e₁ e₂ =>
                ∀ y, ¬(evalSDDAt G.nodes y e₁.1 = true ∧ evalSDDAt G.nodes y e₂.1 = true) :=
              List.Pairwise.filter _ (List.pairwise_iff_getElem.2 fun p q hp hq hpq y =>
                hpart.2.1 ⟨p, hp⟩ ⟨q, hq⟩ hpq y)
            rw [hevalAt _ x, hevalAt _ x]
            exact (List.pairwise_iff_getElem.1 hpw) a.val b.val a.isLt b.isLt hab (Function.update x v val)
          · rcases hpart.2.2 (Function.update x v val) with ⟨e, he, hpe⟩
            exact ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ⟨x, hpe⟩⟩, (hevalAt e.1 x).trans hpe⟩
  exact ⟨⟨h.1, hwf, hresp G.root vt h.2.2⟩, sddConditionUncompressed_size_le G v val, fun x => hevalAt G.root x⟩

/-! ### Quadratic-Size Uncompressed `APPLY` on Normalized SDDs (`XCD '12`) -/

/-- Shifts all vertex references inside an `SDDNode` by `off`. -/
def shiftSDDNode {n : Nat} (off : Nat) : SDDNode n → SDDNode n
  | .const b => .const b
  | .lit v pos => .lit v pos
  | .decomp u elems => .decomp u (elems.map fun e => (off + e.1, off + e.2))

/-- Product-table index `base + 2 * (u₁ * N₂ + u₂) + (if isOp then 1 else 0)` for `sddApplyUncompressed`. -/
def applyPairIdx (N₁ N₂ u₁ u₂ : Nat) (isOp : Bool) : Nat :=
  N₁ + N₂ + 2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0

/-- Computes one node in the bottom-up `APPLY` product table for `(u₁, u₂, isOp)` where `isOp = false`
computes conjunction `(· && ·)` (for primes) and `isOp = true` computes `op` (for subs/root). -/
def applyPairNode {n : Nat} (op : Bool → Bool → Bool) (G₁ G₂ : SDD n)
    (u₁ u₂ : Nat) (isOp : Bool) : SDDNode n :=
  let N₁ := G₁.nodes.length
  let N₂ := G₂.nodes.length
  let op' : Bool → Bool → Bool := if isOp then op else (· && ·)
  match G₁.nodes[u₁]?, G₂.nodes[u₂]? with
  | some (.const b₁), some (.const b₂) => .const (op' b₁ b₂)
  | some (.const b₁), some (.lit v pos) =>
      let fF := op' b₁ (!pos); let fT := op' b₁ pos
      if fF == fT then .const fF else .lit v fT
  | some (.const b₁), some (.decomp u elems₂) =>
      if op' b₁ false == op' b₁ true then .const (op' b₁ false)
      else .decomp u (elems₂.map fun e => (N₁ + e.1, applyPairIdx N₁ N₂ u₁ e.2 isOp))
  | some (.lit v pos), some (.const b₂) =>
      let fF := op' (!pos) b₂; let fT := op' pos b₂
      if fF == fT then .const fF else .lit v fT
  | some (.decomp u elems₁), some (.const b₂) =>
      if op' false b₂ == op' true b₂ then .const (op' false b₂)
      else .decomp u (elems₁.map fun e => (e.1, applyPairIdx N₁ N₂ e.2 u₂ isOp))
  | some (.lit v₁ pos₁), some (.lit _ pos₂) =>
      let fF := op' (!pos₁) (!pos₂); let fT := op' pos₁ pos₂
      if fF == fT then .const fF else .lit v₁ fT
  | some (.decomp u₁ elems₁), some (.decomp _ elems₂) =>
      .decomp u₁ (elems₁.flatMap fun e₁ =>
        (elems₂.filter fun e₂ =>
          decide (∃ x : Fin n → Bool,
            evalSDDAt G₁.nodes x e₁.1 = true ∧ evalSDDAt G₂.nodes x e₂.1 = true)).map fun e₂ =>
          (applyPairIdx N₁ N₂ e₁.1 e₂.1 false, applyPairIdx N₁ N₂ e₁.2 e₂.2 isOp))
  | _, _ => .const false

/-- **Xue–Choi–Darwiche (`2012`) Quadratic-Size Uncompressed `APPLY`:**
given any binary Boolean operator `op` and two normalized SDDs `G₁, G₂` for the same vtree `v`,
computes an uncompressed normalized SDD for `op (evalSDD G₁) (evalSDD G₂)` in explicit quadratic
size `≤ 4 * (G₁.size + 1) * (G₂.size + 1)`. -/
def sddApplyUncompressed {n : Nat} (op : Bool → Bool → Bool) (G₁ G₂ : SDD n) : SDD n :=
  let N₁ := G₁.nodes.length
  let N₂ := G₂.nodes.length
  let shifted₂ := G₂.nodes.map (shiftSDDNode N₁)
  let prod := (List.range (2 * N₁ * N₂)).map fun t =>
    applyPairNode op G₁ G₂ (t / (2 * N₂)) ((t / 2) % N₂) (t % 2 == 1)
  ⟨G₁.nodes ++ shifted₂ ++ prod, applyPairIdx N₁ N₂ G₁.root G₂.root true⟩

/-- **Quadratic Size Bound for `sddApplyUncompressed`:** holds unconditionally for ALL `G₁, G₂`. -/
theorem sddApplyUncompressed_size_le {n : Nat} (op : Bool → Bool → Bool) (G₁ G₂ : SDD n) :
    (sddApplyUncompressed op G₁ G₂).size ≤ 4 * (G₁.size + 1) * (G₂.size + 1) := by
  let N₁ := G₁.nodes.length; let N₂ := G₂.nodes.length
  let d1 : Nat → Nat := fun u => match G₁.nodes[u]? with | some nd => nd.decompSize | none => 0
  let d2 : Nat → Nat := fun u => match G₂.nodes[u]? with | some nd => nd.decompSize | none => 0
  have hshD : ((G₂.nodes.map (shiftSDDNode N₁)).map SDDNode.decompSize).sum = G₂.decompSize := by
    unfold SDD.decompSize; rw [List.map_map]; congr 1
    exact List.map_congr_left fun nd _ => by cases nd <;> simp [shiftSDDNode, SDDNode.decompSize]
  have hcell : ∀ u₁ u₂ isOp,
      (applyPairNode op G₁ G₂ u₁ u₂ isOp).decompSize ≤ d1 u₁ + d2 u₂ + d1 u₁ * d2 u₂ := by
    intro u₁ u₂ isOp; unfold applyPairNode; dsimp only [d1, d2]
    cases h1 : G₁.nodes[u₁]? with
    | none => simp [SDDNode.decompSize]
    | some nd1 =>
      cases h2 : G₂.nodes[u₂]? with
      | none => simp [SDDNode.decompSize]
      | some nd2 =>
        cases nd1 <;> cases nd2 <;> simp [SDDNode.decompSize]
        all_goals try (split_ifs <;> simp)
        rename_i _ es1 _ es2
        have hmapSum : ∀ (l₁ : List (Nat × Nat)) (f : Nat × Nat → Nat),
            (∀ e ∈ l₁, f e ≤ es2.length) → (l₁.map f).sum ≤ l₁.length * es2.length := by
          intro l₁ f hf; induction l₁ with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1' := hf a (List.mem_cons_self ..); have h2' := ih (fun e he => hf e (List.mem_cons_of_mem _ he))
            nlinarith
        have hle := hmapSum es1 (fun a => (es2.filter fun e₂ =>
          decide (∃ x, evalSDDAt G₁.nodes x a.1 = true ∧ evalSDDAt G₂.nodes x e₂.1 = true)).length)
          (fun _ _ => List.length_filter_le _ _)
        omega
  have hsumD : ∀ (ls : List (SDDNode n)) (m : Nat), m ≤ ls.length →
      ((List.range m).map fun u => match ls[u]? with | some nd => nd.decompSize | none => 0).sum =
        ((ls.take m).map SDDNode.decompSize).sum := by
    intro ls m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append, List.sum_append, ih (Nat.le_of_succ_le hm),
        List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]
      simp [List.getElem?_eq_getElem (by omega : m < ls.length)]
  have hsum1 : ((List.range N₁).map d1).sum = G₁.decompSize := by
    have h := hsumD G₁.nodes N₁ (Nat.le_refl _); rwa [List.take_length] at h
  have hsum2 : ((List.range N₂).map d2).sum = G₂.decompSize := by
    have h := hsumD G₂.nodes N₂ (Nat.le_refl _); rwa [List.take_length] at h
  have hpairSum : ∀ m, m ≤ N₁ →
      ((List.range (2 * m * N₂)).map fun t =>
        (applyPairNode op G₁ G₂ (t / (2 * N₂)) ((t / 2) % N₂) (t % 2 == 1)).decompSize).sum ≤
      2 * (m * G₂.decompSize + ((List.range m).map d1).sum * N₂ +
        ((List.range m).map d1).sum * G₂.decompSize) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rcases Nat.eq_zero_or_pos N₂ with h0 | hpos
      · simp [h0]
      · have hsplit : 2 * (m + 1) * N₂ = 2 * m * N₂ + 2 * N₂ := by ring
        rw [hsplit, List.range_add, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append]
        have hih := ih (Nat.le_of_succ_le hm)
        have hrow : ∀ j, j ≤ N₂ →
            ((List.range (2 * j)).map fun r =>
              (applyPairNode op G₁ G₂ ((2 * m * N₂ + r) / (2 * N₂))
                (((2 * m * N₂ + r) / 2) % N₂) ((2 * m * N₂ + r) % 2 == 1)).decompSize).sum ≤
            2 * (j * d1 m + ((List.range j).map d2).sum + d1 m * ((List.range j).map d2).sum) := by
          intro j; induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj; have h2j : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
            rw [h2j, List.range_succ, List.map_append, List.sum_append, List.range_succ, List.map_append,
              List.sum_append, List.range_succ, List.map_append, List.sum_append]
            have hdm : ∀ b < 2, (2 * m * N₂ + (2 * j + b)) / (2 * N₂) = m ∧
                ((2 * m * N₂ + (2 * j + b)) / 2) % N₂ = j := fun b hb => by
              constructor
              · have : 2 * m * N₂ + (2 * j + b) = (2 * j + b) + m * (2 * N₂) := by ring
                rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
              · have hhalf : (2 * m * N₂ + (2 * j + b)) / 2 = N₂ * m + j := by
                  have : 2 * m * N₂ + (2 * j + b) = 2 * (N₂ * m + j) + b := by ring
                  omega
                rw [hhalf, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨hdiv0, hmod0⟩ := hdm 0 (by omega); obtain ⟨hdiv1, hmod1⟩ := hdm 1 (by omega)
            rw [Nat.add_zero] at hdiv0 hmod0
            have hc0 := hcell m j ((2 * m * N₂ + 2 * j) % 2 == 1)
            have hc1 := hcell m j ((2 * m * N₂ + (2 * j + 1)) % 2 == 1)
            have hihj' := ihj (Nat.le_of_succ_le hj)
            simp only [List.map_singleton, List.sum_singleton, hdiv0, hdiv1, hmod0, hmod1]; nlinarith
        have hrowN := hrow N₂ (Nat.le_refl _); rw [hsum2] at hrowN
        have hmapShift : ((List.range (2 * N₂)).map fun r =>
            (applyPairNode op G₁ G₂ ((2 * m * N₂ + r) / (2 * N₂))
              (((2 * m * N₂ + r) / 2) % N₂) ((2 * m * N₂ + r) % 2 == 1)).decompSize) =
            ((List.range (2 * N₂)).map (fun r => 2 * m * N₂ + r)).map fun t =>
              (applyPairNode op G₁ G₂ (t / (2 * N₂)) ((t / 2) % N₂) (t % 2 == 1)).decompSize := by
          rw [List.map_map]; rfl
        rw [← hmapShift]; simp only [List.map_singleton, List.sum_singleton]; nlinarith
  have h2 := hpairSum N₁ (Nat.le_refl _); rw [hsum1] at h2
  unfold sddApplyUncompressed SDD.size SDD.nodeCount SDD.decompSize
  simp only [List.length_append, List.length_map, List.length_range, List.map_append, List.sum_append]
  have hprodEq : (((List.range (2 * N₁ * N₂)).map fun t =>
      applyPairNode op G₁ G₂ (t / (2 * N₂)) ((t / 2) % N₂) (t % 2 == 1)).map SDDNode.decompSize).sum ≤
      2 * (N₁ * G₂.decompSize + G₁.decompSize * N₂ + G₁.decompSize * G₂.decompSize) := by
    rw [List.map_map]; exact h2
  have hD1 : G₁.decompSize = (G₁.nodes.map SDDNode.decompSize).sum := rfl
  have hD2 : G₂.decompSize = (G₂.nodes.map SDDNode.decompSize).sum := rfl
  rw [hshD]; nlinarith

/-- Helper for evaluating a unary Boolean table `(fF, fT)` compiled to `const`/`lit` on a variable. -/
private theorem eval_bool_pair_node {n : Nat} {nodes : List (SDDNode n)} {i : Nat}
    {v : Fin n} (fF fT : Bool)
    (hnd : nodes[i]? = some (if fF == fT then .const fF else .lit v fT)) :
    IsNormalizedAt nodes (.leaf v) i ∧
    ∀ x : Fin n → Bool, evalSDDAt nodes x i = (if x v then fT else fF) := by
  by_cases hc : (fF == fT) = true
  · simp only [hc, ↓reduceIte] at hnd
    have heq : fF = fT := eq_of_beq hc
    exact ⟨by rw [IsNormalizedAt, hnd]; trivial, fun x => by
      rw [evalSDDAt_const _ _ hnd]; cases x v <;> simp [heq]⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnd
    have hne : fF ≠ fT := fun h => hc (beq_iff_eq.2 h)
    refine ⟨by rw [IsNormalizedAt, hnd], fun x => ?_⟩
    rw [evalSDDAt_lit _ _ hnd]
    cases fF <;> cases fT <;> cases x v <;> simp_all

/-- Lookup lemmas for the 3 sections of `(sddApplyUncompressed op G₁ G₂).nodes`. -/
private theorem sddApplyUncompressed_lookups {n : Nat} (op : Bool → Bool → Bool) (G₁ G₂ : SDD n) :
    let ns := (sddApplyUncompressed op G₁ G₂).nodes
    let N₁ := G₁.nodes.length; let N₂ := G₂.nodes.length
    ns.length = N₁ + N₂ + 2 * N₁ * N₂ ∧
    (∀ u₁, u₁ < N₁ → ns[u₁]? = G₁.nodes[u₁]?) ∧
    (∀ u₂, u₂ < N₂ → ns[N₁ + u₂]? = (G₂.nodes[u₂]?).map (shiftSDDNode N₁)) ∧
    (∀ u₁ u₂, u₁ < N₁ → u₂ < N₂ → ∀ isOp : Bool,
      ns[applyPairIdx N₁ N₂ u₁ u₂ isOp]? = some (applyPairNode op G₁ G₂ u₁ u₂ isOp)) := by
  let N₁ := G₁.nodes.length; let N₂ := G₂.nodes.length
  let shifted₂ := G₂.nodes.map (shiftSDDNode N₁)
  let prod := (List.range (2 * N₁ * N₂)).map fun t =>
    applyPairNode op G₁ G₂ (t / (2 * N₂)) ((t / 2) % N₂) (t % 2 == 1)
  have hlen12 : (G₁.nodes ++ shifted₂).length = N₁ + N₂ := by simp [shifted₂, N₁, N₂]
  refine ⟨by simp [sddApplyUncompressed]; omega, fun u₁ hu => ?_, fun u₂ hu => ?_, fun u₁ u₂ h1' h2' isOp => ?_⟩
  · change (G₁.nodes ++ shifted₂ ++ prod)[u₁]? = G₁.nodes[u₁]?
    rw [List.append_assoc, List.getElem?_append_left hu]
  · change (G₁.nodes ++ shifted₂ ++ prod)[N₁ + u₂]? = (G₂.nodes[u₂]?).map (shiftSDDNode N₁)
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega : N₁ ≤ N₁ + u₂)]
    simp [shifted₂, show N₁ + u₂ - G₁.nodes.length = u₂ by omega]
  · change (G₁.nodes ++ shifted₂ ++ prod)[applyPairIdx N₁ N₂ u₁ u₂ isOp]? = some _
    have htLt : 2 * (u₁ * N₂ + u₂) + (if isOp then 1 else 0) < 2 * N₁ * N₂ := by
      have hmul : (u₁ + 1) * N₂ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ (Nat.succ_le_of_lt h1')
      cases isOp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith
    rw [List.getElem?_append_right (by unfold applyPairIdx; omega), hlen12]
    have hsub : applyPairIdx N₁ N₂ u₁ u₂ isOp - (N₁ + N₂) = 2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0 := by
      unfold applyPairIdx; omega
    rw [hsub]; simp only [prod, List.getElem?_map, List.getElem?_range htLt, Option.map_some]
    have hdiv : (2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0) / (2 * N₂) = u₁ := by
      have hrew : 2 * (u₁ * N₂ + u₂) + (if isOp then 1 else 0) =
          (2 * u₂ + if isOp then 1 else 0) + u₁ * (2 * N₂) := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by cases isOp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]; omega
    have hmod : ((2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0) / 2) % N₂ = u₂ := by
      have hhalf : (2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0) / 2 = N₂ * u₁ + u₂ := by
        cases isOp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          (have : u₁ * N₂ = N₂ * u₁ := Nat.mul_comm _ _; omega)
      rw [hhalf, Nat.mul_add_mod, Nat.mod_eq_of_lt h2']
    have hbit : ((2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0) % 2 == 1) = isOp := by
      cases isOp
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]; omega
      · simp only [↓reduceIte, beq_iff_eq]; omega
    rw [hdiv, hmod, hbit]

/-- Well-formedness of `sddApplyUncompressed op G₁ G₂`. -/
private theorem sddApplyUncompressed_wellFormed {n : Nat} (op : Bool → Bool → Bool) {G₁ G₂ : SDD n}
    (hwf1 : G₁.WellFormed) (hwf2 : G₂.WellFormed) :
    (sddApplyUncompressed op G₁ G₂).WellFormed := by
  rcases sddApplyUncompressed_lookups op G₁ G₂ with ⟨hlenAll, hget1, hget2, hgetP⟩
  let N₁ := G₁.nodes.length; let N₂ := G₂.nodes.length
  set allNodes := (sddApplyUncompressed op G₁ G₂).nodes
  refine ⟨?_, ?_⟩
  · change applyPairIdx N₁ N₂ G₁.root G₂.root true < allNodes.length
    rw [hlenAll]; unfold applyPairIdx
    have h1r := hwf1.1; have h2r := hwf2.1
    have hmul : (G₁.root + 1) * N₂ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ (Nat.succ_le_of_lt h1r)
    simp only [↓reduceIte]; nlinarith
  · intro i u elems hnd e he
    by_cases hi1 : i < N₁
    · rw [hget1 i hi1] at hnd; exact hwf1.2 i u elems hnd e he
    · by_cases hi2 : i < N₁ + N₂
      · have hieq : i = N₁ + (i - N₁) := by omega
        rw [hieq, hget2 (i - N₁) (by omega)] at hnd
        cases hg2 : G₂.nodes[i - N₁]? with
        | none => rw [hg2] at hnd; cases hnd
        | some nd2 =>
          rw [hg2, Option.map_some, Option.some.injEq] at hnd
          cases nd2 with
          | const _ | lit _ _ => simp [shiftSDDNode] at hnd
          | decomp u0 elems0 =>
            simp only [shiftSDDNode, SDDNode.decomp.injEq] at hnd; obtain ⟨rfl, rfl⟩ := hnd
            rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
            have hlt := hwf2.2 (i - N₁) u0 elems0 hg2 e0 he0; omega
      · have hi3 : i < allNodes.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
        let t := i - (N₁ + N₂)
        have htLt : t < 2 * N₁ * N₂ := by rw [hlenAll] at hi3; dsimp only [t, N₁, N₂] at hi3 ⊢; omega
        have hN2pos : 0 < N₂ := by
          by_contra h0; have h0' : N₂ = 0 := by omega
          rw [h0'] at htLt; simp at htLt
        let u₁ := t / (2 * N₂); let u₂ := (t / 2) % N₂; let isOp := (t % 2 == 1)
        have hu1 : u₁ < N₁ := by dsimp only [u₁]; exact Nat.div_lt_of_lt_mul (by linarith)
        have hu2 : u₂ < N₂ := Nat.mod_lt _ hN2pos
        have hiEq : i = applyPairIdx N₁ N₂ u₁ u₂ isOp := by
          unfold applyPairIdx
          have h1' : t = 2 * (u₁ * N₂ + u₂) + if isOp then 1 else 0 := by
            dsimp only [u₁, u₂, isOp]; have hd := Nat.div_add_mod t (2 * N₂)
            have hmul : 2 * N₂ * (t / (2 * N₂)) = 2 * (N₂ * u₁) := by dsimp only [u₁]; ring
            have hr : t % (2 * N₂) = 2 * u₂ + (t % 2) := by
              have h2d := Nat.div_add_mod (t % (2 * N₂)) 2
              have hu2' : u₂ = (t % (2 * N₂)) / 2 := by
                dsimp only [u₂]; have hdiv2 : t / 2 = N₂ * u₁ + (t % (2 * N₂)) / 2 := by omega
                rw [hdiv2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt t (by omega : 0 < 2 * N₂); omega)]
              have hm2 : (t % (2 * N₂)) % 2 = t % 2 := by omega
              omega
            have hmul2 : 2 * (t / (2 * N₂) * N₂ + t / 2 % N₂) = 2 * (N₂ * u₁) + 2 * u₂ := by
              dsimp only [u₁, u₂]; ring
            by_cases hpar : t % 2 = 1
            · simp only [hpar, beq_self_eq_true, ↓reduceIte]; omega
            · have hpar0 : t % 2 = 0 := by omega
              simp only [hpar0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
          omega
        rw [hiEq, hgetP u₁ u₂ hu1 hu2 isOp, Option.some.injEq] at hnd
        unfold applyPairNode at hnd
        cases hg1 : G₁.nodes[u₁]? with
        | none => simp [hg1] at hnd
        | some nd1 =>
          cases hg2 : G₂.nodes[u₂]? with
          | none => simp [hg1, hg2] at hnd
          | some nd2 =>
            simp only [hg1, hg2] at hnd
            cases nd1 <;> cases nd2 <;> simp only [] at hnd
            · cases hnd
            · split_ifs at hnd
            · rename_i b1 u2' es2
              by_cases hc : ((if isOp then op else (· && ·)) b1 false ==
                  (if isOp then op else (· && ·)) b1 true) = true
              · simp only [hc, ↓reduceIte] at hnd; cases hnd
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, SDDNode.decomp.injEq] at hnd
                obtain ⟨rfl, rfl⟩ := hnd; rcases List.mem_map.1 he with ⟨e2, he2, rfl⟩
                have hlt2 := hwf2.2 u₂ u2' es2 hg2 e2 he2
                rw [hiEq]; unfold applyPairIdx; dsimp only [N₁, N₂]; omega
            · split_ifs at hnd
            · split_ifs at hnd
            · cases hnd
            · rename_i u1' es1 b2
              by_cases hc : ((if isOp then op else (· && ·)) false b2 ==
                  (if isOp then op else (· && ·)) true b2) = true
              · simp only [hc, ↓reduceIte] at hnd; cases hnd
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, SDDNode.decomp.injEq] at hnd
                obtain ⟨rfl, rfl⟩ := hnd; rcases List.mem_map.1 he with ⟨e1, he1, rfl⟩
                have hlt1 := hwf1.2 u₁ u1' es1 hg1 e1 he1
                have hmul : e1.2 * G₂.nodes.length + G₂.nodes.length ≤ u₁ * G₂.nodes.length := by
                  have := Nat.mul_le_mul_right G₂.nodes.length (Nat.succ_le_of_lt hlt1.2); linarith
                rw [hiEq]; unfold applyPairIdx; dsimp only [N₁, N₂]; omega
            · cases hnd
            · rename_i u1' es1 u2' es2
              simp only [SDDNode.decomp.injEq] at hnd; obtain ⟨rfl, rfl⟩ := hnd
              rcases List.mem_flatMap.1 he with ⟨e1, he1, hme2⟩; rcases List.mem_map.1 hme2 with ⟨e2, he2f, rfl⟩
              have hlt1 := hwf1.2 u₁ u1' es1 hg1 e1 he1
              have hlt2 := hwf2.2 u₂ u2' es2 hg2 e2 (List.mem_filter.1 he2f).1
              have hmul1 : e1.1 * G₂.nodes.length + G₂.nodes.length ≤ u₁ * G₂.nodes.length := by
                have := Nat.mul_le_mul_right G₂.nodes.length (Nat.succ_le_of_lt hlt1.1); linarith
              have hmul2 : e1.2 * G₂.nodes.length + G₂.nodes.length ≤ u₁ * G₂.nodes.length := by
                have := Nat.mul_le_mul_right G₂.nodes.length (Nat.succ_le_of_lt hlt1.2); linarith
              rw [hiEq]; unfold applyPairIdx
              cases isOp <;> simp only [N₁, N₂, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Flagship Theorem 3 (Xue–Choi–Darwiche '12, Polynomial-Time Uncompressed `APPLY`):**
for any binary Boolean operator `op : Bool → Bool → Bool` and any two normalized SDDs `G₁, G₂`
for the same valid vtree `v`, `sddApplyUncompressed op G₁ G₂` is a valid normalized SDD for `v`
computing `fun x => op (evalSDD G₁ x) (evalSDD G₂ x)` in explicit quadratic size
`≤ 4 * (G₁.size + 1) * (G₂.size + 1)`. -/
theorem xcd12_uncompressed_apply_poly_size {n : Nat} {v : Vtree n}
    (op : Bool → Bool → Bool) {G₁ G₂ : SDD n}
    (h1 : IsNormalizedSDD v G₁) (h2 : IsNormalizedSDD v G₂) :
    let R := sddApplyUncompressed op G₁ G₂
    IsNormalizedSDD v R ∧
    R.size ≤ 4 * (G₁.size + 1) * (G₂.size + 1) ∧
    ∀ x : Fin n → Bool, evalSDD R x = op (evalSDD G₁ x) (evalSDD G₂ x) := by
  let N₁ := G₁.nodes.length; let N₂ := G₂.nodes.length
  set allNodes := (sddApplyUncompressed op G₁ G₂).nodes
  rcases sddApplyUncompressed_lookups op G₁ G₂ with ⟨_, hget1, hget2, hgetP⟩
  have hwf : (sddApplyUncompressed op G₁ G₂).WellFormed :=
    sddApplyUncompressed_wellFormed op h1.2.1 h2.2.1
  have hevalG1 : ∀ u₁ (hu : u₁ < N₁) x, evalSDDAt allNodes x u₁ = evalSDDAt G₁.nodes x u₁ := fun u₁ hu x => by
    change evalSDDAt (G₁.nodes ++ _ ++ _) x u₁ = _
    rw [List.append_assoc]; exact evalSDDAt_append_prefix G₁.nodes _ x u₁ hu
  have hnormG1 : ∀ u₁ (hu : u₁ < N₁) w, IsNormalizedAt G₁.nodes w u₁ → IsNormalizedAt allNodes w u₁ := by
    intro u₁; induction u₁ using Nat.strong_induction_on with
    | h u₁ ih =>
      intro hu w hn
      have hn' := hn; rw [IsNormalizedAt] at hn'; rw [IsNormalizedAt, hget1 u₁ hu]
      cases hnd : G₁.nodes[u₁]? with
      | none => simp [hnd] at hn'
      | some nd =>
        simp only [hnd] at hn' ⊢
        cases nd with
        | const _ | lit _ _ => exact hn'
        | decomp u elems =>
          rcases hn' with ⟨rfl, l, r, rfl, helems, hcons, hexcl, hexh⟩
          refine ⟨rfl, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
          · rcases helems e he with ⟨hp, hs, hpl, hsr⟩
            exact ⟨hp, hs, ih e.1 hp (Nat.lt_trans hp hu) l hpl, ih e.2 hs (Nat.lt_trans hs hu) r hsr⟩
          · intro e he; rcases hcons e he with ⟨x, hx⟩; rcases helems e he with ⟨hp, _, _, _⟩
            exact ⟨x, by rw [hevalG1 e.1 (Nat.lt_trans hp hu) x]; exact hx⟩
          · intro a b hab x
            rcases helems elems[a] (List.getElem_mem a.isLt) with ⟨hpa, _, _, _⟩
            rcases helems elems[b] (List.getElem_mem b.isLt) with ⟨hpb, _, _, _⟩
            rw [hevalG1 _ (Nat.lt_trans hpa hu) x, hevalG1 _ (Nat.lt_trans hpb hu) x]
            exact hexcl a b hab x
          · intro x; rcases hexh x with ⟨e, he, hx⟩; rcases helems e he with ⟨hp, _, _, _⟩
            exact ⟨e, he, by rw [hevalG1 e.1 (Nat.lt_trans hp hu) x]; exact hx⟩
  have hevalG2 : ∀ u₂ (hu : u₂ < N₂) x, evalSDDAt allNodes x (N₁ + u₂) = evalSDDAt G₂.nodes x u₂ := by
    intro u₂; induction u₂ using Nat.strong_induction_on with
    | h u₂ ih =>
      intro hu x; rw [evalSDDAt, evalSDDAt, hget2 u₂ hu]
      cases hnd : G₂.nodes[u₂]? with
      | none => rfl
      | some nd =>
        simp only [Option.map_some]
        cases nd with
        | const _ | lit _ _ => rfl
        | decomp u elems =>
          simp only [shiftSDDNode, List.any_map]
          have hterm : ∀ e ∈ elems,
              ((if h1 : G₁.nodes.length + e.1 < N₁ + u₂ then evalSDDAt allNodes x (G₁.nodes.length + e.1) else false) &&
               (if h2 : G₁.nodes.length + e.2 < N₁ + u₂ then evalSDDAt allNodes x (G₁.nodes.length + e.2) else false)) =
              ((if h1 : e.1 < u₂ then evalSDDAt G₂.nodes x e.1 else false) &&
               (if h2 : e.2 < u₂ then evalSDDAt G₂.nodes x e.2 else false)) := fun e _ => by
            by_cases hp : e.1 < u₂
            · by_cases hs : e.2 < u₂
              · have hp' : G₁.nodes.length + e.1 < N₁ + u₂ := by omega
                have hs' : G₁.nodes.length + e.2 < N₁ + u₂ := by omega
                simp only [hp, hs, hp', hs', ↓reduceDIte]
                have ih1 := ih e.1 hp (Nat.lt_trans hp hu) x; have ih2 := ih e.2 hs (Nat.lt_trans hs hu) x
                dsimp only [N₁] at ih1 ih2; rw [ih1, ih2]
              · have hs' : ¬(G₁.nodes.length + e.2 < N₁ + u₂) := by omega
                simp [hp, hs, hs']
            · have hp' : ¬(G₁.nodes.length + e.1 < N₁ + u₂) := by omega
              simp [hp, hp']
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
          exact ⟨fun ⟨e, he, hv⟩ => ⟨e, he, (hterm e he) ▸ hv⟩, fun ⟨e, he, hv⟩ => ⟨e, he, (hterm e he).symm ▸ hv⟩⟩
  have hnormG2 : ∀ u₂ (hu : u₂ < N₂) w, IsNormalizedAt G₂.nodes w u₂ →
      IsNormalizedAt allNodes w (N₁ + u₂) := by
    intro u₂; induction u₂ using Nat.strong_induction_on with
    | h u₂ ih =>
      intro hu w hn
      have hn' := hn; rw [IsNormalizedAt] at hn'; rw [IsNormalizedAt, hget2 u₂ hu]
      cases hnd : G₂.nodes[u₂]? with
      | none => simp [hnd] at hn'
      | some nd =>
        simp only [hnd] at hn'; simp only [Option.map_some]
        cases nd with
        | const _ | lit _ _ => exact hn'
        | decomp u elems =>
          rcases hn' with ⟨rfl, l, r, rfl, helems, hcons, hexcl, hexh⟩
          simp only [shiftSDDNode]
          refine ⟨trivial, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
          · rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
            rcases helems e0 he0 with ⟨hp, hs, hpl, hsr⟩
            exact ⟨by omega, by omega, ih e0.1 hp (Nat.lt_trans hp hu) l hpl,
              ih e0.2 hs (Nat.lt_trans hs hu) r hsr⟩
          · intro e he; rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
            rcases hcons e0 he0 with ⟨x, hx⟩; rcases helems e0 he0 with ⟨hp, _, _, _⟩
            exact ⟨x, by rw [hevalG2 e0.1 (Nat.lt_trans hp hu) x]; exact hx⟩
          · intro a b hab x
            have ha0 : a.val < elems.length := by simpa using a.isLt
            have hb0 : b.val < elems.length := by simpa using b.isLt
            rcases helems elems[a.val] (List.getElem_mem ha0) with ⟨hpa, _, _, _⟩
            rcases helems elems[b.val] (List.getElem_mem hb0) with ⟨hpb, _, _, _⟩
            change ¬(evalSDDAt allNodes x ((elems.map fun e => (N₁ + e.1, N₁ + e.2))[a.val]'a.isLt).1 = true ∧
              evalSDDAt allNodes x ((elems.map fun e => (N₁ + e.1, N₁ + e.2))[b.val]'b.isLt).1 = true)
            rw [List.getElem_map, List.getElem_map]; dsimp only
            rw [hevalG2 _ (Nat.lt_trans hpa hu) x, hevalG2 _ (Nat.lt_trans hpb hu) x]
            exact hexcl ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab x
          · intro x; rcases hexh x with ⟨e0, he0, hx⟩; rcases helems e0 he0 with ⟨hp, _, _, _⟩
            exact ⟨(N₁ + e0.1, N₁ + e0.2), List.mem_map.2 ⟨e0, he0, rfl⟩,
              by rw [hevalG2 e0.1 (Nat.lt_trans hp hu) x]; exact hx⟩
  -- Main joint induction on `m = u₁ + u₂`: exact evaluation & `IsNormalizedAt` for every `(u₁, u₂, isOp)`!
  have hmain : ∀ (m : Nat), ∀ (u₁ u₂ : Nat), u₁ + u₂ = m →
      u₁ < N₁ → u₂ < N₂ → ∀ (w : Vtree n),
      IsNormalizedAt G₁.nodes w u₁ → IsNormalizedAt G₂.nodes w u₂ →
      ∀ (isOp : Bool),
        let op' : Bool → Bool → Bool := if isOp then op else (· && ·)
        IsNormalizedAt allNodes w (applyPairIdx N₁ N₂ u₁ u₂ isOp) ∧
        ∀ x : Fin n → Bool,
          evalSDDAt allNodes x (applyPairIdx N₁ N₂ u₁ u₂ isOp) =
            op' (evalSDDAt G₁.nodes x u₁) (evalSDDAt G₂.nodes x u₂) := by
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u₁ u₂ hsum hu1 hu2 w hn1 hn2 isOp
      let op' : Bool → Bool → Bool := if isOp then op else (· && ·)
      have hn1' := hn1; have hn2' := hn2; rw [IsNormalizedAt] at hn1' hn2'
      have hpNode := hgetP u₁ u₂ hu1 hu2 isOp
      cases hg1 : G₁.nodes[u₁]? with
      | none => simp [hg1] at hn1'
      | some nd1 =>
        cases hg2 : G₂.nodes[u₂]? with
        | none => simp [hg2] at hn2'
        | some nd2 =>
          simp only [hg1] at hn1'; simp only [hg2] at hn2'
          cases nd1 with
          | const b1 =>
            cases nd2 with
            | const b2 =>
              have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? = some (.const (op' b1 b2)) := by
                rw [hpNode]; simp [applyPairNode, hg1, hg2, op']
              exact ⟨by rw [IsNormalizedAt, hnd]; trivial, fun x => by
                rw [evalSDDAt_const _ _ hnd, evalSDDAt_const _ _ hg1, evalSDDAt_const _ _ hg2]⟩
            | lit v2 pos2 =>
              subst hn2'
              have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? =
                  some (if (op' b1 (!pos2) == op' b1 pos2) then .const (op' b1 (!pos2))
                        else .lit v2 (op' b1 pos2)) := by
                rw [hpNode]; simp [applyPairNode, hg1, hg2, op']
              obtain ⟨hN, hE⟩ := eval_bool_pair_node (op' b1 (!pos2)) (op' b1 pos2) hnd
              refine ⟨hN, fun x => ?_⟩
              rw [hE x, evalSDDAt_const _ _ hg1, evalSDDAt_lit _ _ hg2]
              cases pos2 <;> cases x v2 <;> rfl
            | decomp u2 elems2 =>
              rcases hn2' with ⟨rfl, l, r, rfl, helems2, hpart2⟩
              by_cases hconst : (op' b1 false == op' b1 true) = true
              · have heqB : op' b1 false = op' b1 true := eq_of_beq hconst
                have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? = some (.const (op' b1 false)) := by
                  rw [hpNode]; simp [applyPairNode, hg1, hg2, op', hconst]
                refine ⟨by rw [IsNormalizedAt, hnd]; trivial, fun x => ?_⟩
                rw [evalSDDAt_const _ _ hnd, evalSDDAt_const _ _ hg1]
                cases evalSDDAt G₂.nodes x u₂ <;> simp [heqB, op']
              · have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? =
                    some (.decomp (.node l r)
                      (elems2.map fun e => (N₁ + e.1, applyPairIdx N₁ N₂ u₁ e.2 isOp))) := by
                  rw [hpNode]; simp [applyPairNode, hg1, hg2, op', hconst, N₁, N₂]
                have hltP : ∀ e ∈ elems2.map (fun e => (N₁ + e.1, applyPairIdx N₁ N₂ u₁ e.2 isOp)),
                    e.1 < applyPairIdx N₁ N₂ u₁ u₂ isOp ∧ e.2 < applyPairIdx N₁ N₂ u₁ u₂ isOp :=
                  hwf.2 _ _ _ hnd
                refine ⟨?_, fun x => ?_⟩
                · rw [IsNormalizedAt, hnd]
                  refine ⟨rfl, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
                  · rcases List.mem_map.1 he with ⟨e2, he2, rfl⟩
                    rcases helems2 e2 he2 with ⟨hp2, hs2, hpl2, hsr2⟩
                    obtain ⟨hpLt, hsLt⟩ := hltP _ he
                    exact ⟨hpLt, hsLt, hnormG2 e2.1 (Nat.lt_trans hp2 hu2) l hpl2,
                      (ih (u₁ + e2.2) (by omega) u₁ e2.2 rfl hu1 (Nat.lt_trans hs2 hu2) r
                        (by rw [IsNormalizedAt, hg1]; trivial) hsr2 isOp).1⟩
                  · intro e he; rcases List.mem_map.1 he with ⟨e2, he2, rfl⟩
                    rcases hpart2.1 e2 he2 with ⟨x, hx⟩; rcases helems2 e2 he2 with ⟨hp2, _, _, _⟩
                    exact ⟨x, by rw [hevalG2 e2.1 (Nat.lt_trans hp2 hu2) x]; exact hx⟩
                  · intro a b hab x
                    have ha0 : a.val < elems2.length := by simpa using a.isLt
                    have hb0 : b.val < elems2.length := by simpa using b.isLt
                    rcases helems2 elems2[a.val] (List.getElem_mem ha0) with ⟨hpa, _, _, _⟩
                    rcases helems2 elems2[b.val] (List.getElem_mem hb0) with ⟨hpb, _, _, _⟩
                    change ¬(evalSDDAt allNodes x ((elems2.map _)[a.val]'a.isLt).1 = true ∧
                      evalSDDAt allNodes x ((elems2.map _)[b.val]'b.isLt).1 = true)
                    rw [List.getElem_map, List.getElem_map]; dsimp only
                    rw [hevalG2 _ (Nat.lt_trans hpa hu2) x, hevalG2 _ (Nat.lt_trans hpb hu2) x]
                    exact hpart2.2.1 ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab x
                  · intro x; rcases hpart2.2.2 x with ⟨e2, he2, hx⟩; rcases helems2 e2 he2 with ⟨hp2, _, _, _⟩
                    exact ⟨(N₁ + e2.1, applyPairIdx N₁ N₂ u₁ e2.2 isOp), List.mem_map.2 ⟨e2, he2, rfl⟩,
                      by rw [hevalG2 e2.1 (Nat.lt_trans hp2 hu2) x]; exact hx⟩
                · have hlt2 : ∀ e ∈ elems2, e.1 < u₂ ∧ e.2 < u₂ := fun e he => by
                    rcases helems2 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
                  rw [evalSDDAt_decomp hnd hltP, evalSDDAt_const _ _ hg1, evalSDDAt_decomp hg2 hlt2]
                  rcases hpart2.2.2 x with ⟨e0, he0, hp0⟩
                  rcases List.getElem_of_mem he0 with ⟨k0, hk0, rfl⟩
                  rw [partition_any_eq_of_prime hpart2 x hk0 hp0 (fun e => evalSDDAt G₂.nodes x e.2),
                    List.any_map]
                  have heqM : elems2.any ((fun e => evalSDDAt allNodes x e.1 && evalSDDAt allNodes x e.2) ∘
                      fun e => (N₁ + e.1, applyPairIdx N₁ N₂ u₁ e.2 isOp)) =
                      elems2.any (fun e => evalSDDAt G₂.nodes x e.1 &&
                        evalSDDAt allNodes x (applyPairIdx N₁ N₂ u₁ e.2 isOp)) := by
                    apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
                    constructor <;> rintro ⟨e, he, hv⟩ <;> rcases helems2 e he with ⟨hp2, _, _, _⟩
                    · rw [hevalG2 _ (Nat.lt_trans hp2 hu2) x] at hv; exact ⟨e, he, hv⟩
                    · exact ⟨e, he, by rw [hevalG2 _ (Nat.lt_trans hp2 hu2) x]; exact hv⟩
                  rw [heqM, partition_any_eq_of_prime hpart2 x hk0 hp0]
                  rcases helems2 elems2[k0] (List.getElem_mem hk0) with ⟨_, hs2, _, hsr2⟩
                  rw [(ih (u₁ + elems2[k0].2) (by omega) u₁ elems2[k0].2 rfl hu1 (Nat.lt_trans hs2 hu2) r
                    (by rw [IsNormalizedAt, hg1]; trivial) hsr2 isOp).2 x, evalSDDAt_const _ _ hg1]
          | lit v1 pos1 =>
            subst hn1'
            cases nd2 with
            | const b2 =>
              have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? =
                  some (if (op' (!pos1) b2 == op' pos1 b2) then .const (op' (!pos1) b2)
                        else .lit v1 (op' pos1 b2)) := by
                rw [hpNode]; simp [applyPairNode, hg1, hg2, op']
              obtain ⟨hN, hE⟩ := eval_bool_pair_node (op' (!pos1) b2) (op' pos1 b2) hnd
              refine ⟨hN, fun x => ?_⟩
              rw [hE x, evalSDDAt_lit _ _ hg1, evalSDDAt_const _ _ hg2]
              cases pos1 <;> cases x v1 <;> rfl
            | lit v2 pos2 =>
              cases hn2'
              have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? =
                  some (if (op' (!pos1) (!pos2) == op' pos1 pos2) then .const (op' (!pos1) (!pos2))
                        else .lit v1 (op' pos1 pos2)) := by
                rw [hpNode]; simp [applyPairNode, hg1, hg2, op']
              obtain ⟨hN, hE⟩ := eval_bool_pair_node (op' (!pos1) (!pos2)) (op' pos1 pos2) hnd
              refine ⟨hN, fun x => ?_⟩
              rw [hE x, evalSDDAt_lit _ _ hg1, evalSDDAt_lit _ _ hg2]
              cases pos1 <;> cases pos2 <;> cases x v1 <;> rfl
            | decomp u2 elems2 =>
              rcases hn2' with ⟨rfl, l, r, hEq, _, _⟩; cases hEq
          | decomp u1 elems1 =>
            rcases hn1' with ⟨rfl, l, r, rfl, helems1, hpart1⟩
            cases nd2 with
            | const b2 =>
              by_cases hconst : (op' false b2 == op' true b2) = true
              · have heqB : op' false b2 = op' true b2 := eq_of_beq hconst
                have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? = some (.const (op' false b2)) := by
                  rw [hpNode]; simp [applyPairNode, hg1, hg2, op', hconst]
                refine ⟨by rw [IsNormalizedAt, hnd]; trivial, fun x => ?_⟩
                rw [evalSDDAt_const _ _ hnd, evalSDDAt_const _ _ hg2]
                cases evalSDDAt G₁.nodes x u₁ <;> simp [heqB, op']
              · have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? =
                    some (.decomp (.node l r)
                      (elems1.map fun e => (e.1, applyPairIdx N₁ N₂ e.2 u₂ isOp))) := by
                  rw [hpNode]; simp [applyPairNode, hg1, hg2, op', hconst, N₁, N₂]
                have hltP : ∀ e ∈ elems1.map (fun e => (e.1, applyPairIdx N₁ N₂ e.2 u₂ isOp)),
                    e.1 < applyPairIdx N₁ N₂ u₁ u₂ isOp ∧ e.2 < applyPairIdx N₁ N₂ u₁ u₂ isOp :=
                  hwf.2 _ _ _ hnd
                refine ⟨?_, fun x => ?_⟩
                · rw [IsNormalizedAt, hnd]
                  refine ⟨rfl, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
                  · rcases List.mem_map.1 he with ⟨e1, he1, rfl⟩
                    rcases helems1 e1 he1 with ⟨hp1, hs1, hpl1, hsr1⟩
                    obtain ⟨hpLt, hsLt⟩ := hltP _ he
                    exact ⟨hpLt, hsLt, hnormG1 e1.1 (Nat.lt_trans hp1 hu1) l hpl1,
                      (ih (e1.2 + u₂) (by omega) e1.2 u₂ rfl (Nat.lt_trans hs1 hu1) hu2 r hsr1
                        (by rw [IsNormalizedAt, hg2]; trivial) isOp).1⟩
                  · intro e he; rcases List.mem_map.1 he with ⟨e1, he1, rfl⟩
                    rcases hpart1.1 e1 he1 with ⟨x, hx⟩; rcases helems1 e1 he1 with ⟨hp1, _, _, _⟩
                    exact ⟨x, by rw [hevalG1 e1.1 (Nat.lt_trans hp1 hu1) x]; exact hx⟩
                  · intro a b hab x
                    have ha0 : a.val < elems1.length := by simpa using a.isLt
                    have hb0 : b.val < elems1.length := by simpa using b.isLt
                    rcases helems1 elems1[a.val] (List.getElem_mem ha0) with ⟨hpa, _, _, _⟩
                    rcases helems1 elems1[b.val] (List.getElem_mem hb0) with ⟨hpb, _, _, _⟩
                    change ¬(evalSDDAt allNodes x ((elems1.map _)[a.val]'a.isLt).1 = true ∧
                      evalSDDAt allNodes x ((elems1.map _)[b.val]'b.isLt).1 = true)
                    rw [List.getElem_map, List.getElem_map]; dsimp only
                    rw [hevalG1 _ (Nat.lt_trans hpa hu1) x, hevalG1 _ (Nat.lt_trans hpb hu1) x]
                    exact hpart1.2.1 ⟨a.val, ha0⟩ ⟨b.val, hb0⟩ hab x
                  · intro x; rcases hpart1.2.2 x with ⟨e1, he1, hx⟩; rcases helems1 e1 he1 with ⟨hp1, _, _, _⟩
                    exact ⟨(e1.1, applyPairIdx N₁ N₂ e1.2 u₂ isOp), List.mem_map.2 ⟨e1, he1, rfl⟩,
                      by rw [hevalG1 e1.1 (Nat.lt_trans hp1 hu1) x]; exact hx⟩
                · have hlt1 : ∀ e ∈ elems1, e.1 < u₁ ∧ e.2 < u₁ := fun e he => by
                    rcases helems1 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
                  rw [evalSDDAt_decomp hnd hltP, evalSDDAt_const _ _ hg2, evalSDDAt_decomp hg1 hlt1]
                  rcases hpart1.2.2 x with ⟨e0, he0, hp0⟩
                  rcases List.getElem_of_mem he0 with ⟨k0, hk0, rfl⟩
                  rw [partition_any_eq_of_prime hpart1 x hk0 hp0 (fun e => evalSDDAt G₁.nodes x e.2),
                    List.any_map]
                  have heqM : elems1.any ((fun e => evalSDDAt allNodes x e.1 && evalSDDAt allNodes x e.2) ∘
                      fun e => (e.1, applyPairIdx N₁ N₂ e.2 u₂ isOp)) =
                      elems1.any (fun e => evalSDDAt G₁.nodes x e.1 &&
                        evalSDDAt allNodes x (applyPairIdx N₁ N₂ e.2 u₂ isOp)) := by
                    apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
                    constructor <;> rintro ⟨e, he, hv⟩ <;> rcases helems1 e he with ⟨hp1, _, _, _⟩
                    · rw [hevalG1 _ (Nat.lt_trans hp1 hu1) x] at hv; exact ⟨e, he, hv⟩
                    · exact ⟨e, he, by rw [hevalG1 _ (Nat.lt_trans hp1 hu1) x]; exact hv⟩
                  rw [heqM, partition_any_eq_of_prime hpart1 x hk0 hp0]
                  rcases helems1 elems1[k0] (List.getElem_mem hk0) with ⟨_, hs1, _, hsr1⟩
                  rw [(ih (elems1[k0].2 + u₂) (by omega) elems1[k0].2 u₂ rfl (Nat.lt_trans hs1 hu1) hu2 r hsr1
                    (by rw [IsNormalizedAt, hg2]; trivial) isOp).2 x, evalSDDAt_const _ _ hg2]
            | lit _ _ => cases hn2'
            | decomp u2 elems2 =>
              rcases hn2' with ⟨rfl, l', r', hlrEq, helems2, hpart2⟩
              cases hlrEq
              let prodElems := elems1.flatMap fun e₁ =>
                (elems2.filter fun e₂ =>
                  decide (∃ x : Fin n → Bool,
                    evalSDDAt G₁.nodes x e₁.1 = true ∧ evalSDDAt G₂.nodes x e₂.1 = true)).map fun e₂ =>
                  (applyPairIdx N₁ N₂ e₁.1 e₂.1 false, applyPairIdx N₁ N₂ e₁.2 e₂.2 isOp)
              have hnd : allNodes[applyPairIdx N₁ N₂ u₁ u₂ isOp]? = some (.decomp (.node l r) prodElems) := by
                simpa [applyPairNode, hg1, hg2, prodElems] using hpNode
              have hltP : ∀ e ∈ prodElems,
                  e.1 < applyPairIdx N₁ N₂ u₁ u₂ isOp ∧ e.2 < applyPairIdx N₁ N₂ u₁ u₂ isOp :=
                hwf.2 _ _ _ hnd
              have hmemP : ∀ e, e ∈ prodElems ↔ ∃ e₁ ∈ elems1, ∃ e₂ ∈ elems2,
                  (∃ x, evalSDDAt G₁.nodes x e₁.1 = true ∧ evalSDDAt G₂.nodes x e₂.1 = true) ∧
                  e = (applyPairIdx N₁ N₂ e₁.1 e₂.1 false, applyPairIdx N₁ N₂ e₁.2 e₂.2 isOp) := by
                intro e; simp only [prodElems, List.mem_flatMap, List.mem_map, List.mem_filter,
                  decide_eq_true_eq]
                constructor
                · rintro ⟨e₁, he₁, e₂, ⟨he₂, hsat⟩, rfl⟩; exact ⟨e₁, he₁, e₂, he₂, hsat, rfl⟩
                · rintro ⟨e₁, he₁, e₂, he₂, hsat, rfl⟩; exact ⟨e₁, he₁, e₂, ⟨he₂, hsat⟩, rfl⟩
              refine ⟨?_, fun x => ?_⟩
              · rw [IsNormalizedAt, hnd]
                refine ⟨rfl, l, r, rfl, fun e he => ?_, ?_, ?_, ?_⟩
                · rcases (hmemP e).1 he with ⟨e₁, he₁, e₂, he₂, _, rfl⟩
                  rcases helems1 e₁ he₁ with ⟨hp1, hs1, hpl1, hsr1⟩
                  rcases helems2 e₂ he₂ with ⟨hp2, hs2, hpl2, hsr2⟩
                  obtain ⟨hpLt, hsLt⟩ := hltP _ he
                  exact ⟨hpLt, hsLt,
                    (ih (e₁.1 + e₂.1) (by omega) e₁.1 e₂.1 rfl (Nat.lt_trans hp1 hu1) (Nat.lt_trans hp2 hu2)
                      l hpl1 hpl2 false).1,
                    (ih (e₁.2 + e₂.2) (by omega) e₁.2 e₂.2 rfl (Nat.lt_trans hs1 hu1) (Nat.lt_trans hs2 hu2)
                      r hsr1 hsr2 isOp).1⟩
                · intro e he; rcases (hmemP e).1 he with ⟨e₁, he₁, e₂, he₂, ⟨x, hx1, hx2⟩, rfl⟩
                  rcases helems1 e₁ he₁ with ⟨hp1, _, hpl1, _⟩
                  rcases helems2 e₂ he₂ with ⟨hp2, _, hpl2, _⟩
                  refine ⟨x, ?_⟩
                  rw [(ih (e₁.1 + e₂.1) (by omega) e₁.1 e₂.1 rfl (Nat.lt_trans hp1 hu1) (Nat.lt_trans hp2 hu2)
                    l hpl1 hpl2 false).2 x]
                  simp [hx1, hx2]
                · -- Mutual exclusivity of `prodElems` via `List.Pairwise`.
                  have hpw : prodElems.Pairwise fun a b =>
                      ∀ x, ¬(evalSDDAt allNodes x a.1 = true ∧ evalSDDAt allNodes x b.1 = true) := by
                    have hpw1 : elems1.Pairwise fun a₁ b₁ =>
                        ∀ x, ¬(evalSDDAt G₁.nodes x a₁.1 = true ∧ evalSDDAt G₁.nodes x b₁.1 = true) := by
                      rw [List.pairwise_iff_getElem]; intro p q hp hq hpq x; exact hpart1.2.1 ⟨p, hp⟩ ⟨q, hq⟩ hpq x
                    have hpw2 : elems2.Pairwise fun a₂ b₂ =>
                        ∀ x, ¬(evalSDDAt G₂.nodes x a₂.1 = true ∧ evalSDDAt G₂.nodes x b₂.1 = true) := by
                      rw [List.pairwise_iff_getElem]; intro p q hp hq hpq x; exact hpart2.2.1 ⟨p, hp⟩ ⟨q, hq⟩ hpq x
                    -- Pairwise over flatMap: either same `e₁` and distinct `e₂`, or distinct `e₁`.
                    have haux : ∀ (l₁ : List (Nat × Nat)), (∀ e₁ ∈ l₁, e₁ ∈ elems1) →
                        l₁.Pairwise (fun a₁ b₁ =>
                          ∀ x, ¬(evalSDDAt G₁.nodes x a₁.1 = true ∧ evalSDDAt G₁.nodes x b₁.1 = true)) →
                        (l₁.flatMap fun e₁ =>
                          (elems2.filter fun e₂ =>
                            decide (∃ x : Fin n → Bool,
                              evalSDDAt G₁.nodes x e₁.1 = true ∧ evalSDDAt G₂.nodes x e₂.1 = true)).map
                            fun e₂ => (applyPairIdx N₁ N₂ e₁.1 e₂.1 false,
                              applyPairIdx N₁ N₂ e₁.2 e₂.2 isOp)).Pairwise
                          fun a b => ∀ x, ¬(evalSDDAt allNodes x a.1 = true ∧
                            evalSDDAt allNodes x b.1 = true) := by
                      intro l₁; induction l₁ with
                      | nil => intro _ _; simp
                      | cons e₁ rest ihr =>
                        intro hsubL hpwL
                        rcases List.pairwise_cons.1 hpwL with ⟨hhead, htail⟩
                        rw [List.flatMap_cons, List.pairwise_append]
                        refine ⟨?_, ihr (fun z hz => hsubL z (List.mem_cons_of_mem _ hz)) htail, ?_⟩
                        · rw [List.pairwise_map]
                          apply List.Pairwise.filter
                          exact hpw2.imp_of_mem fun {a₂ b₂} ha₂ hb₂ hab x ⟨hA, hB⟩ => by
                            rcases helems1 e₁ (hsubL e₁ (List.mem_cons_self ..)) with ⟨hp1, _, hpl1, _⟩
                            rcases helems2 a₂ ha₂ with ⟨hpa2, _, hpla2, _⟩
                            rcases helems2 b₂ hb₂ with ⟨hpb2, _, hplb2, _⟩
                            rw [(ih (e₁.1 + a₂.1) (by omega) e₁.1 a₂.1 rfl
                              (Nat.lt_trans hp1 hu1) (Nat.lt_trans hpa2 hu2) l hpl1 hpla2 false).2 x] at hA
                            rw [(ih (e₁.1 + b₂.1) (by omega) e₁.1 b₂.1 rfl
                              (Nat.lt_trans hp1 hu1) (Nat.lt_trans hpb2 hu2) l hpl1 hplb2 false).2 x] at hB
                            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hA hB
                            exact hab x ⟨hA.2, hB.2⟩
                        · intro a ha b hb x ⟨hA, hB⟩
                          rcases List.mem_map.1 ha with ⟨a₂, ha₂f, rfl⟩
                          have ha₂ := (List.mem_filter.1 ha₂f).1
                          rcases List.mem_flatMap.1 hb with ⟨b₁, hb₁r, hb₂m⟩
                          rcases List.mem_map.1 hb₂m with ⟨b₂, hb₂f, rfl⟩
                          have hb₂ := (List.mem_filter.1 hb₂f).1
                          rcases helems1 e₁ (hsubL e₁ (List.mem_cons_self ..)) with ⟨hp1, _, hpl1, _⟩
                          rcases helems1 b₁ (hsubL b₁ (List.mem_cons_of_mem _ hb₁r)) with ⟨hpb1, _, hplb1, _⟩
                          rcases helems2 a₂ ha₂ with ⟨hpa2, _, hpla2, _⟩
                          rcases helems2 b₂ hb₂ with ⟨hpb2, _, hplb2, _⟩
                          rw [(ih (e₁.1 + a₂.1) (by omega) e₁.1 a₂.1 rfl (Nat.lt_trans hp1 hu1) (Nat.lt_trans hpa2 hu2)
                            l hpl1 hpla2 false).2 x] at hA
                          rw [(ih (b₁.1 + b₂.1) (by omega) b₁.1 b₂.1 rfl (Nat.lt_trans hpb1 hu1) (Nat.lt_trans hpb2 hu2)
                            l hplb1 hplb2 false).2 x] at hB
                          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hA hB
                          exact hhead b₁ hb₁r x ⟨hA.1, hB.1⟩
                    exact haux elems1 (fun _ h => h) hpw1
                  intro a b hab x
                  exact (List.pairwise_iff_getElem.1 hpw) a.val b.val a.isLt b.isLt hab x
                · intro x
                  rcases hpart1.2.2 x with ⟨e₁, he₁, hx1⟩
                  rcases hpart2.2.2 x with ⟨e₂, he₂, hx2⟩
                  rcases helems1 e₁ he₁ with ⟨hp1, _, hpl1, _⟩
                  rcases helems2 e₂ he₂ with ⟨hp2, _, hpl2, _⟩
                  refine ⟨(applyPairIdx N₁ N₂ e₁.1 e₂.1 false, applyPairIdx N₁ N₂ e₁.2 e₂.2 isOp),
                    (hmemP _).2 ⟨e₁, he₁, e₂, he₂, ⟨x, hx1, hx2⟩, rfl⟩, ?_⟩
                  rw [(ih (e₁.1 + e₂.1) (by omega) e₁.1 e₂.1 rfl (Nat.lt_trans hp1 hu1) (Nat.lt_trans hp2 hu2)
                    l hpl1 hpl2 false).2 x]
                  simp [hx1, hx2]
              · have hlt1 : ∀ e ∈ elems1, e.1 < u₁ ∧ e.2 < u₁ := fun e he => by
                  rcases helems1 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
                have hlt2 : ∀ e ∈ elems2, e.1 < u₂ ∧ e.2 < u₂ := fun e he => by
                  rcases helems2 e he with ⟨hp, hs, _, _⟩; exact ⟨hp, hs⟩
                rw [evalSDDAt_decomp hnd hltP, evalSDDAt_decomp hg1 hlt1, evalSDDAt_decomp hg2 hlt2]
                rcases hpart1.2.2 x with ⟨e₁0, he₁0, hp10⟩
                rcases hpart2.2.2 x with ⟨e₂0, he₂0, hp20⟩
                rcases List.getElem_of_mem he₁0 with ⟨k1, hk1, rfl⟩
                rcases List.getElem_of_mem he₂0 with ⟨k2, hk2, rfl⟩
                have huniq1 : ∀ k (hk : k < elems1.length), evalSDDAt G₁.nodes x elems1[k].1 = true → k = k1 := by
                  intro k hk hpk; by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · exact hpart1.2.1 ⟨k, hk⟩ ⟨k1, hk1⟩ hlt x ⟨hpk, hp10⟩
                  · exact hpart1.2.1 ⟨k1, hk1⟩ ⟨k, hk⟩ hgt x ⟨hp10, hpk⟩
                have huniq2 : ∀ k (hk : k < elems2.length), evalSDDAt G₂.nodes x elems2[k].1 = true → k = k2 := by
                  intro k hk hpk; by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · exact hpart2.2.1 ⟨k, hk⟩ ⟨k2, hk2⟩ hlt x ⟨hpk, hp20⟩
                  · exact hpart2.2.1 ⟨k2, hk2⟩ ⟨k, hk⟩ hgt x ⟨hp20, hpk⟩
                rw [partition_any_eq_of_prime hpart1 x hk1 hp10 (fun e => evalSDDAt G₁.nodes x e.2),
                  partition_any_eq_of_prime hpart2 x hk2 hp20 (fun e => evalSDDAt G₂.nodes x e.2)]
                apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
                constructor
                · rintro ⟨e, he, hpe, hse⟩
                  rcases (hmemP e).1 he with ⟨e₁, he₁, e₂, he₂, _, rfl⟩
                  rcases List.getElem_of_mem he₁ with ⟨j1, hj1, rfl⟩
                  rcases List.getElem_of_mem he₂ with ⟨j2, hj2, rfl⟩
                  rcases helems1 elems1[j1] (List.getElem_mem hj1) with ⟨hp1, hs1, hpl1, hsr1⟩
                  rcases helems2 elems2[j2] (List.getElem_mem hj2) with ⟨hp2, hs2, hpl2, hsr2⟩
                  rw [(ih (elems1[j1].1 + elems2[j2].1) (by omega) elems1[j1].1 elems2[j2].1 rfl
                    (Nat.lt_trans hp1 hu1) (Nat.lt_trans hp2 hu2) l hpl1 hpl2 false).2 x] at hpe
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpe
                  have hj1' := huniq1 j1 hj1 hpe.1; have hj2' := huniq2 j2 hj2 hpe.2
                  subst hj1'; subst hj2'
                  rw [(ih (elems1[j1].2 + elems2[j2].2) (by omega) elems1[j1].2 elems2[j2].2 rfl
                    (Nat.lt_trans hs1 hu1) (Nat.lt_trans hs2 hu2) r hsr1 hsr2 isOp).2 x] at hse
                  exact hse
                · intro hop
                  rcases helems1 elems1[k1] (List.getElem_mem hk1) with ⟨hp1, hs1, hpl1, hsr1⟩
                  rcases helems2 elems2[k2] (List.getElem_mem hk2) with ⟨hp2, hs2, hpl2, hsr2⟩
                  refine ⟨(applyPairIdx N₁ N₂ elems1[k1].1 elems2[k2].1 false,
                      applyPairIdx N₁ N₂ elems1[k1].2 elems2[k2].2 isOp),
                    (hmemP _).2 ⟨elems1[k1], List.getElem_mem hk1, elems2[k2], List.getElem_mem hk2,
                      ⟨x, hp10, hp20⟩, rfl⟩, ?_, ?_⟩
                  · rw [(ih (elems1[k1].1 + elems2[k2].1) (by omega) elems1[k1].1 elems2[k2].1 rfl
                      (Nat.lt_trans hp1 hu1) (Nat.lt_trans hp2 hu2) l hpl1 hpl2 false).2 x]
                    simp [hp10, hp20]
                  · rw [(ih (elems1[k1].2 + elems2[k2].2) (by omega) elems1[k1].2 elems2[k2].2 rfl
                      (Nat.lt_trans hs1 hu1) (Nat.lt_trans hs2 hu2) r hsr1 hsr2 isOp).2 x]
                    exact hop
  have hroot := hmain (G₁.root + G₂.root) G₁.root G₂.root rfl h1.2.1.1 h2.2.1.1 v h1.2.2 h2.2.2 true
  exact ⟨⟨h1.1, hwf, hroot.1⟩, sddApplyUncompressed_size_le op G₁ G₂, hroot.2⟩

/-! ## Section 7: Kernel-Verified Concrete Witnesses (`n = 2`) -/

/-- Concrete right-linear vtree `(x_0, x_1)` over `Fin 2`. -/
def vtree2 : Vtree 2 :=
  .node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩)

/-- Concrete compressed, trimmed, normalized SDD for `x_0 ∨ x_1` on `vtree2`. -/
def witnessOrSDD2 : SDD 2 :=
  ⟨[.lit ⟨0, by decide⟩ false, .lit ⟨0, by decide⟩ true,
    .lit ⟨1, by decide⟩ true, .const true,
    .decomp vtree2 [(0, 2), (1, 3)]], 4⟩

/-- Kernel-verified concrete check of `robddToCompressedTrimmedSDD`, `sddNot`, `sddToDDNNF`, and
`sddModelCount` on `n = 2`. -/
theorem witness_xcd12_sdd_core_n2 :
    witnessOrSDD2.size = 7 ∧
    (sddNot witnessOrSDD2).size = 14 ∧
    (robddToCompressedTrimmedSDD (Equiv.refl (Fin 2)) (bddOr (Equiv.refl (Fin 2))
      (OBDD.var 2 ⟨0, by decide⟩) (OBDD.var 2 ⟨1, by decide⟩))).size ≤ 20 ∧
    (∀ x : Fin 2 → Bool, evalSDD witnessOrSDD2 x = (x ⟨0, by decide⟩ || x ⟨1, by decide⟩)) := by
  refine ⟨rfl, sddNot_size witnessOrSDD2, ?_, fun x => ?_⟩
  · have hred : IsReduced (Equiv.refl (Fin 2))
        (bddOr (Equiv.refl (Fin 2)) (OBDD.var 2 ⟨0, by decide⟩) (OBDD.var 2 ⟨1, by decide⟩)) := by
      exact (isReducedBool_iff _ _).1 (by decide)
    have hsp := robddToCompressedTrimmedSDD_spec (by decide : 0 < 2) (Equiv.refl (Fin 2)) _ hred
    have hsz : (bddOr (Equiv.refl (Fin 2)) (OBDD.var 2 ⟨0, by decide⟩) (OBDD.var 2 ⟨1, by decide⟩)).size = 4 := by
      decide
    have := hsp.2.2.2.1; omega
  · have h4 : witnessOrSDD2.nodes[4]? = some (.decomp vtree2 [(0, 2), (1, 3)]) := rfl
    have h0 : witnessOrSDD2.nodes[0]? = some (.lit ⟨0, by decide⟩ false) := rfl
    have h1 : witnessOrSDD2.nodes[1]? = some (.lit ⟨0, by decide⟩ true) := rfl
    have h2 : witnessOrSDD2.nodes[2]? = some (.lit ⟨1, by decide⟩ true) := rfl
    have h3 : witnessOrSDD2.nodes[3]? = some (.const true) := rfl
    change evalSDDAt witnessOrSDD2.nodes x 4 = (x ⟨0, by decide⟩ || x ⟨1, by decide⟩)
    rw [evalSDDAt_decomp h4 (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)]
    simp only [List.any_cons, List.any_nil, Bool.or_false,
      evalSDDAt_lit _ _ h0, evalSDDAt_lit _ _ h1, evalSDDAt_lit _ _ h2, evalSDDAt_const _ _ h3]
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl

end PNP.XCD12SDDCanonicityAndApplyCore

