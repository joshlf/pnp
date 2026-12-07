/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Computation Trees and Semi-Algebraic Cell Decomposition (Ben-Or 1983)

This module formalizes the foundational models and decomposition theorems of Michael Ben-Or,
*Lower bounds for algebraic computation trees*, *Proceedings of the Fifteenth Annual ACM Symposium
on Theory of Computing (STOC '83)*, pp. 80–86 (1983), `doi:10.1145/800061.808735`.

## Main contents

1. **Path-connected component counting (`IsPathSeparated`, `HasAtLeastComponents`,
   `ComponentBound`):**
   - Formalized directly over Mathlib's topological `JoinedIn` relation (continuous paths in
     `ℝ^n` staying inside `W`).
   - Proves the unconditional **Connected-Component Partition Inequality**
     (`componentBound_biUnion`, `componentBound_list_iUnion`), the **Projection Inequality**
     (`componentBound_image_continuous`), convexity and star-convexity unit bounds
     (`componentBound_of_convex`, `componentBound_of_starConvex`), and the **Intermediate Value
     Theorem Separation Lemma** (`not_joinedIn_of_continuous_ne_zero`).
2. **Semi-algebraic sign cells (`SignCell`):**
   - Systems of multivariate polynomial equalities `p_i(x) = 0` and strict inequalities `q_j(x) > 0`
     over any ordered ring/field `K`, tracking constraint count and maximum total degree.
3. **Algebraic Decision Trees (`ADT`, `BinADT`):**
   - Both ternary (`< 0 / = 0 / > 0`) and binary (`≤ 0 / > 0`) polynomial decision trees over any
     ordered field `K`, with exact leaf-region semi-algebraic cell decompositions into at most
     `3^h` (respectively `2^h`) disjoint cells of degree `≤ d` and constraint count `≤ h`.
4. **Algebraic Computation Trees (`ACT`) and Ben-Or's Quadratic Slack-Variable Lifting:**
   - Full algebraic computation trees supporting `+`, `-`, `*`, `/` (with explicit division
     well-definedness `WellDefinedAt` / `WellDefined`) and sign branching on computed registers.
   - Proves unconditionally that every root-to-leaf path lifts to a semi-algebraic system of
     polynomial equations and strict inequalities of **total degree `≤ 2`** whose coordinate
     projection equals the exact leaf acceptance region (`ACT.acceptSet_eq_biUnion_proj_yesLeaves`),
     with at most `3^h` leaves and `totalVars + strictIneqs ≤ n + h` (division-free) or
     `≤ n + 2h` (with divisions).
-/

set_option linter.unusedSectionVars false

namespace PNP.BenOr83AlgebraicCompTreeCore

/-! ## Section 1: Path-Connected Component Counting -/

section Components

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite set `S` is pairwise path-separated inside `W` if every point of `S` lies in `W` and
no two distinct points of `S` can be joined by a continuous path lying in `W`. -/
def IsPathSeparated (W : Set X) (S : Finset X) : Prop :=
  (∀ x ∈ S, x ∈ W) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ JoinedIn W x y

/-- `W` has at least `k` path-connected components, witnessed by a `k`-element pairwise
path-separated finite subset. -/
def HasAtLeastComponents (W : Set X) (k : ℕ) : Prop :=
  ∃ S : Finset X, S.card = k ∧ IsPathSeparated W S

/-- Every pairwise path-separated finite subset of `W` has cardinality at most `B`, expressing the
upper bound `#β₀(W) ≤ B` on path-connected components. -/
def ComponentBound (W : Set X) (B : ℕ) : Prop :=
  ∀ S : Finset X, IsPathSeparated W S → S.card ≤ B

/-- Lower and upper bounds on path-connected components combine immediately: `#β₀(W) ≥ k` and
`#β₀(W) ≤ B` imply `k ≤ B`. -/
theorem hasAtLeastComponents_le_componentBound {W : Set X} {k B : ℕ}
    (hlo : HasAtLeastComponents W k) (hhi : ComponentBound W B) : k ≤ B := by
  obtain ⟨S, hcard, hsep⟩ := hlo
  exact hcard ▸ hhi S hsep

/-- `HasAtLeastComponents` is monotone downward in `k`. -/
theorem hasAtLeastComponents_mono {W : Set X} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasAtLeastComponents W k₂) : HasAtLeastComponents W k₁ := by
  obtain ⟨S, hcard, hmem, hsep⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
  exact ⟨T, hTcard, fun x hx => hmem x (hTS hx),
    fun x hx y hy hne => hsep x (hTS hx) y (hTS hy) hne⟩

/-- `ComponentBound` is monotone upward in the upper bound `B`. -/
theorem componentBound_mono_bound {W : Set X} {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (h : ComponentBound W B₁) : ComponentBound W B₂ :=
  fun S hS => le_trans (h S hS) hle

/-- The empty set has `0` path-connected components. -/
theorem componentBound_empty : ComponentBound (∅ : Set X) 0 := by
  intro S hS
  have hempty : S = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact hS.1 x hx
  simp [hempty]

/-- Any path-connected set has at most one path-connected component. -/
theorem componentBound_of_isPathConnected {W : Set X} (hW : IsPathConnected W) :
    ComponentBound W 1 := by
  intro S ⟨hmem, hsep⟩
  by_contra hgt
  have hlt : 1 < S.card := Nat.lt_of_not_le hgt
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hlt
  exact hsep x hx y hy hne (hW.joinedIn x (hmem x hx) y (hmem y hy))

/-- Any convex subset of a real topological vector space has at most one path-connected
component. -/
theorem componentBound_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {W : Set E} (hconv : Convex ℝ W) : ComponentBound W 1 := by
  by_cases hne : W.Nonempty
  · exact componentBound_of_isPathConnected (hconv.isPathConnected hne)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact componentBound_mono_bound (Nat.zero_le 1) componentBound_empty

/-- Any star-convex subset of a real topological vector space has at most one path-connected
component. -/
theorem componentBound_of_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {a : E} {W : Set E} (hstar : StarConvex ℝ a W) (ha : a ∈ W) : ComponentBound W 1 :=
  componentBound_of_isPathConnected (hstar.isPathConnected ha)

/-- **Connected-Component Partition Inequality (finite index set):** if `W ⊆ ⋃ i ∈ I, C i` with
each piece `C i ⊆ W` satisfying `ComponentBound (C i) (B i)`, then
`ComponentBound W (∑ i ∈ I, B i)`. -/
theorem componentBound_biUnion {ι : Type*} [DecidableEq ι]
    {W : Set X} {I : Finset ι} {C : ι → Set X} {B : ι → ℕ}
    (hcov : W ⊆ ⋃ i ∈ I, C i) (hsub : ∀ i ∈ I, C i ⊆ W)
    (hB : ∀ i ∈ I, ComponentBound (C i) (B i)) :
    ComponentBound W (∑ i ∈ I, B i) := by
  classical
  intro S ⟨hmem, hsep⟩
  have hSsub : S ⊆ I.biUnion (fun i => S.filter (fun x => x ∈ C i)) := by
    intro x hx
    have hxW : x ∈ W := hmem x hx
    obtain ⟨i, hiI, hxi⟩ := Set.mem_iUnion₂.mp (hcov hxW)
    exact Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
  calc
    S.card ≤ (I.biUnion (fun i => S.filter (fun x => x ∈ C i))).card :=
      Finset.card_le_card hSsub
    _ ≤ ∑ i ∈ I, (S.filter (fun x => x ∈ C i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, B i := by
      apply Finset.sum_le_sum
      intro i hiI
      apply hB i hiI
      refine ⟨fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
      intro x hx y hy hne hjoin
      exact hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
        (hjoin.mono (hsub i hiI))

/-- **Connected-Component Partition Inequality (list cover with uniform per-cell bound):** if
`W = ⋃ C ∈ L, C` and every cell in `L` has at most `B` path-connected components, then `W` has at
most `L.length * B` path-connected components. -/
theorem componentBound_list_iUnion {W : Set X} {L : List (Set X)} {B : ℕ}
    (hcov : W ⊆ ⋃ C ∈ L, C) (hsub : ∀ C ∈ L, C ⊆ W)
    (hB : ∀ C ∈ L, ComponentBound C B) :
    ComponentBound W (L.length * B) := by
  let I : Finset (Fin L.length) := Finset.univ
  have hcov' : W ⊆ ⋃ i ∈ I, L[i.val] := by
    intro x hx
    obtain ⟨C, hCL, hxC⟩ := Set.mem_iUnion₂.mp (hcov hx)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hCL
    exact Set.mem_iUnion₂.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, hxC⟩
  have hsub' : ∀ i ∈ I, L[i.val] ⊆ W := fun i _ => hsub L[i.val] (List.getElem_mem i.isLt)
  have hB' : ∀ i ∈ I, ComponentBound L[i.val] B :=
    fun i _ => hB L[i.val] (List.getElem_mem i.isLt)
  have hsum : (∑ _i ∈ I, B) = L.length * B := by
    simp [I]
  exact hsum ▸ componentBound_biUnion hcov' hsub' hB'

/-- **Projection Inequality (Ben-Or's lifting lemma):** a continuous map `f : X → Y` cannot
increase the number of path-connected components: `ComponentBound C B → ComponentBound (f '' C) B`.
-/
theorem componentBound_image_continuous {f : X → Y} (hf : Continuous f)
    {C : Set X} {B : ℕ} (hC : ComponentBound C B) :
    ComponentBound (f '' C) B := by
  classical
  intro S ⟨hmem, hsep⟩
  have hpre : ∀ y : {y // y ∈ S}, ∃ x ∈ C, f x = y.1 := by
    intro y
    exact hmem y.1 y.2
  choose g hgC hgf using hpre
  let T : Finset X := S.attach.image g
  have hinj : Set.InjOn g (S.attach : Set {y // y ∈ S}) := by
    intro y₁ _ y₂ _ hEq
    apply Subtype.ext
    rw [← hgf y₁, ← hgf y₂, hEq]
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hTsep : IsPathSeparated C T := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact hgC y
    · intro x₁ hx₁ x₂ hx₂ hne hjoin
      obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.mp hx₂
      have hyne : y₁.1 ≠ y₂.1 := by
        intro hEq
        have : y₁ = y₂ := Subtype.ext hEq
        exact hne (congrArg g this)
      have hmap : JoinedIn (f '' C) (f (g y₁)) (f (g y₂)) := hjoin.map hf.continuousOn
      rw [hgf y₁, hgf y₂] at hmap
      exact hsep y₁.1 y₁.2 y₂.1 y₂.2 hyne hmap
  rw [← hTcard]
  exact hC T hTsep

/-- **IVT Separation Lemma:** if `f : X → ℝ` is continuous, never vanishes on `W`, and takes
opposite signs at `x` and `y`, then `x` and `y` lie in distinct path-connected components of `W`.
-/
theorem not_joinedIn_of_continuous_ne_zero {f : X → ℝ} (hf : Continuous f)
    {W : Set X} (hne : ∀ z ∈ W, f z ≠ 0) {x y : X} (hx : f x < 0) (hy : 0 < f y) :
    ¬ JoinedIn W x y := by
  intro hjoin
  let γ : Path x y := hjoin.somePath
  let g : ℝ → ℝ := fun t => f (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t))
  have hg_cont : Continuous g := hf.comp (γ.continuous.comp continuous_projIcc)
  have hg0 : g 0 = f x := by
    simp [g]
  have hg1 : g 1 = f y := by
    simp [g]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    exact ⟨le_of_lt hx, le_of_lt hy⟩
  obtain ⟨t, htI, hgt⟩ :=
    intermediate_value_Icc (zero_le_one (α := ℝ)) hg_cont.continuousOn hzero_mem
  have hmemW : γ (Set.projIcc (0 : ℝ) 1 zero_le_one t) ∈ W :=
    hjoin.somePath_mem (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  exact hne _ hmemW hgt

/-- A `Fintype`-indexed family of points in `W` whose distinct members are pairwise path-separated
yields `HasAtLeastComponents W (Fintype.card ι)`. -/
theorem hasAtLeastComponents_of_witnesses {ι : Type*} [Fintype ι] {W : Set X}
    (w : ι → X) (hmem : ∀ i, w i ∈ W)
    (hsep : ∀ i j, i ≠ j → ¬ JoinedIn W (w i) (w j)) :
    HasAtLeastComponents W (Fintype.card ι) := by
  classical
  have hinj : Function.Injective w := by
    intro i j hEq
    by_contra hne
    have hjoin : JoinedIn W (w i) (w j) := hEq ▸ JoinedIn.refl (hmem i)
    exact hsep i j hne hjoin
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  · intro x hx y hy hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hne (congrArg w h)
    exact hsep i j hij

end Components

/-! ## Section 2: Semi-Algebraic Sign Cells -/

section SignCells

/-- Maximum `totalDegree` of a list of multivariate polynomials (returning `0` on the empty list).
-/
noncomputable def listMaxDegree {K : Type*} [CommRing K] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) K)) : ℕ :=
  ps.foldr (fun p acc => max p.totalDegree acc) 0

/-- Every polynomial in `ps` has total degree at most `listMaxDegree ps`. -/
theorem totalDegree_le_listMaxDegree {K : Type*} [CommRing K] {n : ℕ}
    {ps : List (MvPolynomial (Fin n) K)} {p : MvPolynomial (Fin n) K} (hp : p ∈ ps) :
    p.totalDegree ≤ listMaxDegree ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [listMaxDegree, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- `listMaxDegree ps ≤ d` iff every polynomial in `ps` has total degree at most `d`. -/
theorem listMaxDegree_le_iff {K : Type*} [CommRing K] {n : ℕ}
    {ps : List (MvPolynomial (Fin n) K)} {d : ℕ} :
    listMaxDegree ps ≤ d ↔ ∀ p ∈ ps, p.totalDegree ≤ d := by
  induction ps with
  | nil => simp [listMaxDegree]
  | cons q qs ih =>
    simp only [listMaxDegree, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- A semi-algebraic sign cell in `K^n`, defined by polynomial equalities `p(x) = 0` (`eqs`) and
strict polynomial inequalities `q(x) > 0` (`pos`). -/
structure SignCell (K : Type*) [CommRing K] (n : ℕ) where
  -- Polynomials constrained to vanish (`p(x) = 0`).
  eqs : List (MvPolynomial (Fin n) K)
  -- Polynomials constrained to be strictly positive (`q(x) > 0`).
  pos : List (MvPolynomial (Fin n) K)

/-- The unconstrained sign cell representing all of `K^n`. -/
def SignCell.univ (K : Type*) [CommRing K] (n : ℕ) : SignCell K n :=
  ⟨[], []⟩

/-- Total number of polynomial constraints defining a sign cell. -/
def SignCell.numConstraints {K : Type*} [CommRing K] {n : ℕ} (c : SignCell K n) : ℕ :=
  c.eqs.length + c.pos.length

/-- Maximum total degree among all equality and strict-inequality polynomials in a sign cell. -/
noncomputable def SignCell.maxDegree {K : Type*} [CommRing K] {n : ℕ} (c : SignCell K n) : ℕ :=
  max (listMaxDegree c.eqs) (listMaxDegree c.pos)

/-- The solution set `{x ∈ K^n | ∀ p ∈ c.eqs, p(x) = 0 ∧ ∀ q ∈ c.pos, q(x) > 0}` of a sign cell.
-/
def SignCell.region {K : Type*} [CommRing K] [LT K] {n : ℕ} (c : SignCell K n) :
    Set (Fin n → K) :=
  {x | (∀ p ∈ c.eqs, MvPolynomial.eval x p = 0) ∧ (∀ q ∈ c.pos, 0 < MvPolynomial.eval x q)}

/-- Adjoining a polynomial equality `p(x) = 0` to a sign cell. -/
def SignCell.addEq {K : Type*} [CommRing K] {n : ℕ} (p : MvPolynomial (Fin n) K)
    (c : SignCell K n) : SignCell K n :=
  ⟨p :: c.eqs, c.pos⟩

/-- Adjoining a strict polynomial inequality `q(x) > 0` to a sign cell. -/
def SignCell.addPos {K : Type*} [CommRing K] {n : ℕ} (q : MvPolynomial (Fin n) K)
    (c : SignCell K n) : SignCell K n :=
  ⟨c.eqs, q :: c.pos⟩

/-- `SignCell.univ` has region `Set.univ`, zero constraints, and degree `0`. -/
theorem SignCell.region_univ {K : Type*} [CommRing K] [LT K] {n : ℕ} :
    (SignCell.univ K n).region = Set.univ := by
  ext x
  simp [SignCell.univ, SignCell.region]

/-- `SignCell.maxDegree ≤ d` iff every constraint polynomial has `totalDegree ≤ d`. -/
theorem SignCell.maxDegree_le_iff {K : Type*} [CommRing K] {n : ℕ}
    {c : SignCell K n} {d : ℕ} :
    c.maxDegree ≤ d ↔
      (∀ p ∈ c.eqs, p.totalDegree ≤ d) ∧ (∀ q ∈ c.pos, q.totalDegree ≤ d) := by
  simp [SignCell.maxDegree, listMaxDegree_le_iff]

/-- Coordinate projection `K^N → K^m` onto the first `m ≤ N` coordinates. -/
def projLE {K : Type*} {m N : ℕ} (hle : m ≤ N) (y : Fin N → K) : Fin m → K :=
  fun i => y (i.castLE hle)

/-- Coordinate projection `projLE` is continuous on `ℝ^N → ℝ^m`. -/
theorem continuous_projLE {m N : ℕ} (hle : m ≤ N) :
    Continuous (projLE (K := ℝ) hle) :=
  continuous_pi fun i => continuous_apply (i.castLE hle)

end SignCells

/-! ## Section 3: Algebraic Decision Trees (`ADT` and `BinADT`) -/

section AlgebraicDecisionTrees

/-- A ternary **Algebraic Decision Tree (`ADT`)** over `K^n`: internal nodes branch on the sign
(`p(x) < 0`, `p(x) = 0`, `p(x) > 0`) of a multivariate polynomial `p`, and leaves output a Boolean
verdict. -/
inductive ADT (K : Type*) [CommRing K] (n : ℕ) where
  -- Leaf outputting Boolean verdict `ans`.
  | leaf (ans : Bool) : ADT K n
  -- Sign-branch node testing `p(x)` against `0`.
  | branch (p : MvPolynomial (Fin n) K) (lt eq gt : ADT K n) : ADT K n

/-- Height (worst-case query depth) of an algebraic decision tree. -/
def ADT.depth {K : Type*} [CommRing K] {n : ℕ} : ADT K n → ℕ
  | .leaf _ => 0
  | .branch _ lt eq gt => 1 + max lt.depth (max eq.depth gt.depth)

/-- Maximum total degree of any branching polynomial in an algebraic decision tree. -/
noncomputable def ADT.maxDegree {K : Type*} [CommRing K] {n : ℕ} : ADT K n → ℕ
  | .leaf _ => 0
  | .branch p lt eq gt => max p.totalDegree (max lt.maxDegree (max eq.maxDegree gt.maxDegree))

/-- An algebraic decision tree is linear when every branching polynomial has total degree `≤ 1`. -/
def ADT.IsLinear {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) : Prop :=
  T.maxDegree ≤ 1

/-- Evaluate an algebraic decision tree at an input `x : Fin n → K`. -/
noncomputable def ADT.eval {K : Type*} [CommRing K] [LinearOrder K] {n : ℕ} :
    ADT K n → (Fin n → K) → Bool
  | .leaf ans, _ => ans
  | .branch p lt eq gt, x =>
    let v := MvPolynomial.eval x p
    if v < 0 then lt.eval x else if v = 0 then eq.eval x else gt.eval x

/-- Acceptance set `W = {x ∈ K^n | T.eval x = true}` of an algebraic decision tree. -/
def ADT.acceptSet {K : Type*} [CommRing K] [LinearOrder K] {n : ℕ} (T : ADT K n) :
    Set (Fin n → K) :=
  {x | T.eval x = true}

/-- Flipping every leaf verdict negates an algebraic decision tree without changing its depth or
maximum polynomial degree. -/
def ADT.negate {K : Type*} [CommRing K] {n : ℕ} : ADT K n → ADT K n
  | .leaf ans => .leaf (!ans)
  | .branch p lt eq gt => .branch p lt.negate eq.negate gt.negate

/-- `ADT.negate` preserves tree depth. -/
theorem ADT.depth_negate {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) :
    T.negate.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch p lt eq gt ih1 ih2 ih3 => simp [ADT.negate, ADT.depth, ih1, ih2, ih3]

/-- `ADT.negate` preserves maximum branching degree. -/
theorem ADT.maxDegree_negate {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) :
    T.negate.maxDegree = T.maxDegree := by
  induction T with
  | leaf _ => rfl
  | branch p lt eq gt ih1 ih2 ih3 => simp [ADT.negate, ADT.maxDegree, ih1, ih2, ih3]

/-- `ADT.negate` complements the acceptance set. -/
theorem ADT.acceptSet_negate {K : Type*} [CommRing K] [LinearOrder K] {n : ℕ} (T : ADT K n) :
    T.negate.acceptSet = T.acceptSetᶜ := by
  ext x
  simp only [ADT.acceptSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
  induction T with
  | leaf ans => cases ans <;> simp [ADT.negate, ADT.eval]
  | branch p lt eq gt ih1 ih2 ih3 =>
    simp only [ADT.negate, ADT.eval]
    split_ifs <;> assumption

/-- Enumerate all leaf semi-algebraic sign cells and verdicts of an `ADT`, converting `p(x) < 0`
into `(-p)(x) > 0`. -/
noncomputable def ADT.leafCells {K : Type*} [CommRing K] {n : ℕ} :
    ADT K n → List (SignCell K n × Bool)
  | .leaf ans => [(SignCell.univ K n, ans)]
  | .branch p lt eq gt =>
    (lt.leafCells.map fun cb => (cb.1.addPos (-p), cb.2)) ++
    (eq.leafCells.map fun cb => (cb.1.addEq p, cb.2)) ++
    (gt.leafCells.map fun cb => (cb.1.addPos p, cb.2))

/-- Accepting (`YES`) leaf cells of an `ADT`. -/
noncomputable def ADT.yesCells {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) :
    List (SignCell K n) :=
  (T.leafCells.filter fun cb => cb.2).map Prod.fst

/-- An `ADT` of depth `h` has at most `3 ^ h` leaf cells. -/
theorem ADT.leafCells_length_le {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) :
    T.leafCells.length ≤ 3 ^ T.depth := by
  induction T with
  | leaf _ => simp [ADT.leafCells, ADT.depth]
  | branch p lt eq gt ih1 ih2 ih3 =>
    simp only [ADT.leafCells, ADT.depth, List.length_append, List.length_map]
    set m := max lt.depth (max eq.depth gt.depth)
    have h1 : 3 ^ lt.depth ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 3 ^ eq.depth ≤ 3 ^ m :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h3 : 3 ^ gt.depth ≤ 3 ^ m :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    calc
      lt.leafCells.length + eq.leafCells.length + gt.leafCells.length
          ≤ 3 ^ m + 3 ^ m + 3 ^ m := by omega
      _ = 3 ^ (1 + m) := by rw [Nat.pow_add, Nat.pow_one]; ring

/-- An `ADT` of depth `h` has at most `3 ^ h` accepting leaf cells. -/
theorem ADT.yesCells_length_le {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) :
    T.yesCells.length ≤ 3 ^ T.depth := by
  calc
    T.yesCells.length = (T.leafCells.filter fun cb => cb.2).length := List.length_map _
    _ ≤ T.leafCells.length := List.length_filter_le _ _
    _ ≤ 3 ^ T.depth := T.leafCells_length_le

/-- Every leaf cell of an `ADT` has at most `T.depth` polynomial constraints and maximum degree
at most `T.maxDegree`. -/
theorem ADT.leafCells_bounds {K : Type*} [CommRing K] {n : ℕ} (T : ADT K n) :
    ∀ cb ∈ T.leafCells,
      cb.1.numConstraints ≤ T.depth ∧ cb.1.maxDegree ≤ T.maxDegree := by
  induction T with
  | leaf ans =>
    intro cb hcb
    simp only [ADT.leafCells, List.mem_singleton] at hcb
    subst hcb
    simp [SignCell.univ, SignCell.numConstraints, SignCell.maxDegree, listMaxDegree,
      ADT.depth, ADT.maxDegree]
  | branch p lt eq gt ih1 ih2 ih3 =>
    intro cb hcb
    simp only [ADT.leafCells, List.mem_append, List.mem_map] at hcb
    rcases hcb with (⟨⟨c, b⟩, hmem, rfl⟩ | ⟨⟨c, b⟩, hmem, rfl⟩) | ⟨⟨c, b⟩, hmem, rfl⟩
    · obtain ⟨hnum, hdeg⟩ := ih1 _ hmem
      refine ⟨?_, ?_⟩
      · simp only [SignCell.addPos, SignCell.numConstraints, List.length_cons, ADT.depth] at hnum ⊢
        have : lt.depth ≤ max lt.depth (max eq.depth gt.depth) := le_max_left _ _
        omega
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨fun q hq => le_trans (hdeg.1 q hq) ?_, fun q hq => ?_⟩
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · rcases List.mem_cons.mp hq with rfl | hq'
          · rw [MvPolynomial.totalDegree_neg]
            exact le_max_left _ _
          · exact le_trans (hdeg.2 q hq') (le_trans (le_max_left _ _) (le_max_right _ _))
    · obtain ⟨hnum, hdeg⟩ := ih2 _ hmem
      refine ⟨?_, ?_⟩
      · simp only [SignCell.addEq, SignCell.numConstraints, List.length_cons, ADT.depth] at hnum ⊢
        have : eq.depth ≤ max lt.depth (max eq.depth gt.depth) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_max_left _ _
          · exact le_trans (hdeg.1 q hq')
              (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        · exact le_trans (hdeg.2 q hq)
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · obtain ⟨hnum, hdeg⟩ := ih3 _ hmem
      refine ⟨?_, ?_⟩
      · simp only [SignCell.addPos, SignCell.numConstraints, List.length_cons, ADT.depth] at hnum ⊢
        have : gt.depth ≤ max lt.depth (max eq.depth gt.depth) :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · exact le_trans (hdeg.1 q hq)
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_max_left _ _
          · exact le_trans (hdeg.2 q hq')
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))

/-- Soundness and completeness of `ADT.leafCells`: every input `x` belongs to at least one leaf
cell with matching verdict, and every point in a leaf cell evaluates to that leaf's verdict. -/
theorem ADT.leafCells_spec {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (T : ADT K n) (x : Fin n → K) :
    (∃ cb ∈ T.leafCells, x ∈ cb.1.region ∧ cb.2 = T.eval x) ∧
      (∀ cb ∈ T.leafCells, x ∈ cb.1.region → T.eval x = cb.2) := by
  induction T with
  | leaf ans =>
    refine ⟨⟨(SignCell.univ K n, ans), by simp [ADT.leafCells], by simp [SignCell.region_univ],
      rfl⟩, ?_⟩
    intro cb hcb _
    simp only [ADT.leafCells, List.mem_singleton] at hcb
    subst hcb
    rfl
  | branch p lt eq gt ih1 ih2 ih3 =>
    constructor
    · simp only [ADT.eval]
      split_ifs with hlt heq
      · obtain ⟨cb, hcb, hx, hv⟩ := ih1.1
        refine ⟨(cb.1.addPos (-p), cb.2), ?_, ?_, hv⟩
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨cb, hcb, rfl⟩))
        · refine ⟨hx.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp only [map_neg, neg_pos]
            exact hlt
          · exact hx.2 q hq'
      · obtain ⟨cb, hcb, hx, hv⟩ := ih2.1
        refine ⟨(cb.1.addEq p, cb.2), ?_, ?_, hv⟩
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨cb, hcb, rfl⟩))
        · refine ⟨fun q hq => ?_, hx.2⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact heq
          · exact hx.1 q hq'
      · have hgt : 0 < MvPolynomial.eval x p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        obtain ⟨cb, hcb, hx, hv⟩ := ih3.1
        refine ⟨(cb.1.addPos p, cb.2), ?_, ?_, hv⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨cb, hcb, rfl⟩)
        · refine ⟨hx.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hgt
          · exact hx.2 q hq'
    · intro cb hcb hx
      simp only [ADT.leafCells, List.mem_append, List.mem_map] at hcb
      rcases hcb with (⟨⟨c, b⟩, hmem, rfl⟩ | ⟨⟨c, b⟩, hmem, rfl⟩) | ⟨⟨c, b⟩, hmem, rfl⟩
      · have hlt : MvPolynomial.eval x p < 0 := by
          have hp := hx.2 (-p) (List.mem_cons_self)
          simpa using hp
        have hxc : x ∈ c.region := ⟨hx.1, fun q hq => hx.2 q (List.mem_cons_of_mem _ hq)⟩
        simp [ADT.eval, hlt, ih1.2 (c, b) hmem hxc]
      · have heq : MvPolynomial.eval x p = 0 := hx.1 p List.mem_cons_self
        have hxc : x ∈ c.region := ⟨fun q hq => hx.1 q (List.mem_cons_of_mem _ hq), hx.2⟩
        simp [ADT.eval, heq, ih2.2 (c, b) hmem hxc]
      · have hgt : 0 < MvPolynomial.eval x p := hx.2 p List.mem_cons_self
        have hlt : ¬ MvPolynomial.eval x p < 0 := not_lt.mpr (le_of_lt hgt)
        have heq : MvPolynomial.eval x p ≠ 0 := ne_of_gt hgt
        have hxc : x ∈ c.region := ⟨hx.1, fun q hq => hx.2 q (List.mem_cons_of_mem _ hq)⟩
        simp [ADT.eval, hlt, heq, ih3.2 (c, b) hmem hxc]

/-- Distinct leaf cells of an `ADT` have pairwise disjoint regions. -/
theorem ADT.leafCells_pairwise_disjoint {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (T : ADT K n) :
    T.leafCells.Pairwise fun cb₁ cb₂ => Disjoint cb₁.1.region cb₂.1.region := by
  induction T with
  | leaf _ => simp [ADT.leafCells]
  | branch p lt eq gt ih1 ih2 ih3 =>
    simp only [ADT.leafCells]
    have hdisj_lt_eq : ∀ cb₁ ∈ lt.leafCells.map (fun cb => (cb.1.addPos (-p), cb.2)),
        ∀ cb₂ ∈ eq.leafCells.map (fun cb => (cb.1.addEq p, cb.2)),
        Disjoint cb₁.1.region cb₂.1.region := by
      intro cb₁ h₁ cb₂ h₂
      obtain ⟨c₁, -, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨c₂, -, rfl⟩ := List.mem_map.mp h₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hneg : 0 < MvPolynomial.eval x (-p) := hx₁.2 (-p) List.mem_cons_self
      have hzero : MvPolynomial.eval x p = 0 := hx₂.1 p List.mem_cons_self
      simp [hzero] at hneg
    have hdisj_lt_gt : ∀ cb₁ ∈ lt.leafCells.map (fun cb => (cb.1.addPos (-p), cb.2)),
        ∀ cb₂ ∈ gt.leafCells.map (fun cb => (cb.1.addPos p, cb.2)),
        Disjoint cb₁.1.region cb₂.1.region := by
      intro cb₁ h₁ cb₂ h₂
      obtain ⟨c₁, -, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨c₂, -, rfl⟩ := List.mem_map.mp h₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hneg : 0 < MvPolynomial.eval x (-p) := hx₁.2 (-p) List.mem_cons_self
      have hpos : 0 < MvPolynomial.eval x p := hx₂.2 p List.mem_cons_self
      simp only [map_neg, neg_pos] at hneg
      exact lt_asymm hneg hpos
    have hdisj_eq_gt : ∀ cb₁ ∈ eq.leafCells.map (fun cb => (cb.1.addEq p, cb.2)),
        ∀ cb₂ ∈ gt.leafCells.map (fun cb => (cb.1.addPos p, cb.2)),
        Disjoint cb₁.1.region cb₂.1.region := by
      intro cb₁ h₁ cb₂ h₂
      obtain ⟨c₁, -, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨c₂, -, rfl⟩ := List.mem_map.mp h₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hzero : MvPolynomial.eval x p = 0 := hx₁.1 p List.mem_cons_self
      have hpos : 0 < MvPolynomial.eval x p := hx₂.2 p List.mem_cons_self
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    have hmap_pos : ∀ {L : List (SignCell K n × Bool)} (q : MvPolynomial (Fin n) K),
        L.Pairwise (fun a b => Disjoint a.1.region b.1.region) →
        (L.map fun cb => (cb.1.addPos q, cb.2)).Pairwise
          (fun a b => Disjoint a.1.region b.1.region) := by
      intro L q hL
      rw [List.pairwise_map]
      refine hL.imp fun h => ?_
      rw [Set.disjoint_left] at h ⊢
      intro x hx₁ hx₂
      exact h ⟨hx₁.1, fun r hr => hx₁.2 r (List.mem_cons_of_mem _ hr)⟩
        ⟨hx₂.1, fun r hr => hx₂.2 r (List.mem_cons_of_mem _ hr)⟩
    have hmap_eq : ∀ {L : List (SignCell K n × Bool)} (q : MvPolynomial (Fin n) K),
        L.Pairwise (fun a b => Disjoint a.1.region b.1.region) →
        (L.map fun cb => (cb.1.addEq q, cb.2)).Pairwise
          (fun a b => Disjoint a.1.region b.1.region) := by
      intro L q hL
      rw [List.pairwise_map]
      refine hL.imp fun h => ?_
      rw [Set.disjoint_left] at h ⊢
      intro x hx₁ hx₂
      exact h ⟨fun r hr => hx₁.1 r (List.mem_cons_of_mem _ hr), hx₁.2⟩
        ⟨fun r hr => hx₂.1 r (List.mem_cons_of_mem _ hr), hx₂.2⟩
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hmap_pos (-p) ih1, hmap_eq p ih2, hdisj_lt_eq⟩, hmap_pos p ih3, ?_⟩
    intro cb₁ h₁ cb₂ h₂
    rcases List.mem_append.mp h₁ with h₁' | h₁'
    · exact hdisj_lt_gt cb₁ h₁' cb₂ h₂
    · exact hdisj_eq_gt cb₁ h₁' cb₂ h₂

/-- **ADT Leaf-Region Semi-Algebraic Cell Decomposition:** the acceptance set of an `ADT` is the
union of the regions of its accepting leaf cells. -/
theorem ADT.acceptSet_eq_biUnion_yesCells {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (T : ADT K n) :
    T.acceptSet = ⋃ c ∈ T.yesCells, c.region := by
  ext x
  simp only [ADT.acceptSet, Set.mem_ofPred_eq, Set.mem_iUnion, ADT.yesCells, List.mem_map,
    List.mem_filter]
  constructor
  · intro hx
    obtain ⟨cb, hcb, hxR, hv⟩ := (T.leafCells_spec x).1
    exact ⟨cb.1, ⟨cb, ⟨hcb, by rw [hv, hx]⟩, rfl⟩, hxR⟩
  · rintro ⟨c, ⟨cb, ⟨hcb, htrue⟩, rfl⟩, hxR⟩
    rw [(T.leafCells_spec x).2 cb hcb hxR, htrue]

/-- **ADT Component Partition Inequality:** if every accepting leaf cell of `T : ADT ℝ n` has at
most `B` path-connected components, then `T.acceptSet` has at most `3 ^ T.depth * B`
path-connected components. -/
theorem ADT.componentBound_acceptSet {n : ℕ} (T : ADT ℝ n) {B : ℕ}
    (hB : ∀ c ∈ T.yesCells, ComponentBound c.region B) :
    ComponentBound T.acceptSet (3 ^ T.depth * B) := by
  have hcov : T.acceptSet ⊆ ⋃ R ∈ T.yesCells.map SignCell.region, R := by
    rw [T.acceptSet_eq_biUnion_yesCells]
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨c.region, List.mem_map.mpr ⟨c, hc, rfl⟩, hxc⟩
  have hsub : ∀ R ∈ T.yesCells.map SignCell.region, R ⊆ T.acceptSet := by
    intro R hR
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
    rw [T.acceptSet_eq_biUnion_yesCells]
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩
  have hB' : ∀ R ∈ T.yesCells.map SignCell.region, ComponentBound R B := by
    intro R hR
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
    exact hB c hc
  have hbound := componentBound_list_iUnion hcov hsub hB'
  rw [List.length_map] at hbound
  exact componentBound_mono_bound (Nat.mul_le_mul_right B T.yesCells_length_le) hbound

/-- A binary **Algebraic Decision Tree (`BinADT`)** branching on `p(x) ≤ 0` vs `p(x) > 0`, giving a
`2^h` leaf-cell decomposition. -/
inductive BinADT (K : Type*) [CommRing K] (n : ℕ) where
  -- Leaf outputting Boolean verdict `ans`.
  | leaf (ans : Bool) : BinADT K n
  -- Binary branch testing `p(x) ≤ 0` (`le`) versus `p(x) > 0` (`gt`).
  | branch (p : MvPolynomial (Fin n) K) (le gt : BinADT K n) : BinADT K n

/-- Height (depth) of a binary algebraic decision tree. -/
def BinADT.depth {K : Type*} [CommRing K] {n : ℕ} : BinADT K n → ℕ
  | .leaf _ => 0
  | .branch _ le gt => 1 + max le.depth gt.depth

/-- Evaluate a binary algebraic decision tree at `x : Fin n → K`. -/
noncomputable def BinADT.eval {K : Type*} [CommRing K] [LinearOrder K] {n : ℕ} :
    BinADT K n → (Fin n → K) → Bool
  | .leaf ans, _ => ans
  | .branch p le gt, x => if MvPolynomial.eval x p ≤ 0 then le.eval x else gt.eval x

/-- Acceptance set of a binary algebraic decision tree. -/
def BinADT.acceptSet {K : Type*} [CommRing K] [LinearOrder K] {n : ℕ} (T : BinADT K n) :
    Set (Fin n → K) :=
  {x | T.eval x = true}

/-- A binary sign cell defined by nonpositive (`p(x) ≤ 0`) and strictly positive (`q(x) > 0`)
polynomial constraints. -/
structure BinSignCell (K : Type*) [CommRing K] (n : ℕ) where
  -- Polynomials constrained by `p(x) ≤ 0`.
  nonpos : List (MvPolynomial (Fin n) K)
  -- Polynomials constrained by `q(x) > 0`.
  pos : List (MvPolynomial (Fin n) K)

/-- Solution set of a binary sign cell. -/
def BinSignCell.region {K : Type*} [CommRing K] [LE K] [LT K] {n : ℕ} (c : BinSignCell K n) :
    Set (Fin n → K) :=
  {x | (∀ p ∈ c.nonpos, MvPolynomial.eval x p ≤ 0) ∧ (∀ q ∈ c.pos, 0 < MvPolynomial.eval x q)}

/-- Enumerate all leaf cells of a `BinADT`. -/
def BinADT.leafCells {K : Type*} [CommRing K] {n : ℕ} :
    BinADT K n → List (BinSignCell K n × Bool)
  | .leaf ans => [(⟨[], []⟩, ans)]
  | .branch p le gt =>
    (le.leafCells.map fun cb => (⟨p :: cb.1.nonpos, cb.1.pos⟩, cb.2)) ++
    (gt.leafCells.map fun cb => (⟨cb.1.nonpos, p :: cb.1.pos⟩, cb.2))

/-- A binary `ADT` of depth `h` has at most `2 ^ h` leaf cells. -/
theorem BinADT.leafCells_length_le {K : Type*} [CommRing K] {n : ℕ} (T : BinADT K n) :
    T.leafCells.length ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp [BinADT.leafCells, BinADT.depth]
  | branch p le gt ih1 ih2 =>
    simp only [BinADT.leafCells, BinADT.depth, List.length_append, List.length_map]
    set m := max le.depth gt.depth
    have h1 : 2 ^ le.depth ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ gt.depth ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc
      le.leafCells.length + gt.leafCells.length ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (1 + m) := by rw [Nat.pow_add, Nat.pow_one]; ring

/-- Embedding a `BinADT` into a ternary `ADT` with identical semantics and depth. -/
def BinADT.toADT {K : Type*} [CommRing K] {n : ℕ} : BinADT K n → ADT K n
  | .leaf ans => .leaf ans
  | .branch p le gt => .branch p le.toADT le.toADT gt.toADT

/-- `BinADT.toADT` preserves depth. -/
theorem BinADT.depth_toADT {K : Type*} [CommRing K] {n : ℕ} (T : BinADT K n) :
    T.toADT.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch p le gt ih1 ih2 =>
    simp [BinADT.toADT, ADT.depth, BinADT.depth, ih1, ih2]

/-- `BinADT.toADT` preserves evaluation on every input. -/
theorem BinADT.eval_toADT {K : Type*} [CommRing K] [LinearOrder K] {n : ℕ}
    (T : BinADT K n) (x : Fin n → K) :
    T.toADT.eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | branch p le gt ih1 ih2 =>
    simp only [BinADT.toADT, ADT.eval, BinADT.eval]
    by_cases hlt : MvPolynomial.eval x p < 0
    · simp [hlt, le_of_lt hlt, ih1]
    · by_cases heq : MvPolynomial.eval x p = 0
      · simp [heq, ih1]
      · have hgt : ¬ MvPolynomial.eval x p ≤ 0 := by
          intro hle
          exact hlt (lt_of_le_of_ne hle heq)
        simp [hlt, heq, hgt, ih2]

end AlgebraicDecisionTrees

/-! ## Section 4: Algebraic Computation Trees (`ACT`) and Quadratic Slack-Variable Lifting -/

section AlgebraicComputationTrees

/-- Arithmetic operations allowed at computation nodes of a Ben-Or algebraic computation tree. -/
inductive BinOp where
  -- Addition `u + w`.
  | add
  -- Subtraction `u - w`.
  | sub
  -- Multiplication `u * w`.
  | mul
  -- Division `u / w` (requires `w ≠ 0` along reachable paths).
  | div
  deriving DecidableEq, Repr

/-- An operand to a computation node with `m` currently available registers: either an existing
register `var i` or a field constant `const c`. -/
inductive Operand (m : ℕ) (K : Type*) where
  -- Reference to register `i : Fin m`.
  | var (i : Fin m)
  -- Field constant `c : K`.
  | const (c : K)

/-- Evaluate an operand against a register assignment `v : Fin m → K`. -/
def Operand.eval {m : ℕ} {K : Type*} (v : Fin m → K) : Operand m K → K
  | .var i => v i
  | .const c => c

/-- Embed an operand over `m` registers into `MvPolynomial (Fin N) K` for any `m ≤ N`. -/
noncomputable def Operand.toMvPoly {m N : ℕ} {K : Type*} [CommRing K] (hle : m ≤ N) :
    Operand m K → MvPolynomial (Fin N) K
  | .var i => MvPolynomial.X (i.castLE hle)
  | .const c => MvPolynomial.C c

/-- Evaluating `Operand.toMvPoly` at `y : Fin N → K` agrees with `Operand.eval` on the prefix
projection `projLE hle y`. -/
theorem Operand.eval_toMvPoly {m N : ℕ} {K : Type*} [CommRing K] (hle : m ≤ N)
    (o : Operand m K) (y : Fin N → K) :
    MvPolynomial.eval y (o.toMvPoly hle) = o.eval (projLE hle y) := by
  cases o <;> simp [Operand.toMvPoly, Operand.eval, projLE]

/-- Every operand polynomial has total degree at most `1`. -/
theorem Operand.totalDegree_toMvPoly_le_one {m N : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (hle : m ≤ N) (o : Operand m K) :
    (o.toMvPoly hle).totalDegree ≤ 1 := by
  cases o with
  | var i => simp [Operand.toMvPoly, MvPolynomial.totalDegree_X]
  | const c => simp [Operand.toMvPoly, MvPolynomial.totalDegree_C]

/-- Evaluate a binary field operation. -/
def BinOp.apply {K : Type*} [Field K] : BinOp → K → K → K
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b

/-- An **Algebraic Computation Tree (`ACT`)** over a field `K`, indexed by the number `m` of
currently available registers (starting at `m = n` for the `n` input coordinates). -/
inductive ACT (K : Type*) : ℕ → Type _ where
  -- Leaf outputting Boolean verdict `ans`.
  | leaf {m : ℕ} (ans : Bool) : ACT K m
  -- Compute `z_m := lhs ∘ rhs`, append it as register `m`, and continue with `m + 1` registers.
  | compute {m : ℕ} (op : BinOp) (lhs rhs : Operand m K) (next : ACT K (m + 1)) : ACT K m
  -- Three-way sign branch (`< 0 / = 0 / > 0`) on register `idx : Fin m`.
  | branch {m : ℕ} (idx : Fin m) (lt eq gt : ACT K m) : ACT K m

/-- Height (worst-case operation + branch depth) of an algebraic computation tree. -/
def ACT.depth {K : Type*} : {m : ℕ} → ACT K m → ℕ
  | _, .leaf _ => 0
  | _, .compute _ _ _ next => 1 + next.depth
  | _, .branch _ lt eq gt => 1 + max lt.depth (max eq.depth gt.depth)

/-- Predicate stating that an `ACT` uses no division nodes (only `+`, `-`, `*`). -/
def ACT.IsDivFree {K : Type*} : {m : ℕ} → ACT K m → Prop
  | _, .leaf _ => True
  | _, .compute op _ _ next => op ≠ .div ∧ next.IsDivFree
  | _, .branch _ lt eq gt => lt.IsDivFree ∧ eq.IsDivFree ∧ gt.IsDivFree

/-- Evaluate an algebraic computation tree on a register state `v : Fin m → K`. -/
noncomputable def ACT.eval {K : Type*} [Field K] [LinearOrder K] :
    {m : ℕ} → ACT K m → (Fin m → K) → Bool
  | _, .leaf ans, _ => ans
  | _, .compute op lhs rhs next, v =>
    let z := op.apply (lhs.eval v) (rhs.eval v)
    next.eval (Fin.snoc v z)
  | _, .branch idx lt eq gt, v =>
    if v idx < 0 then lt.eval v else if v idx = 0 then eq.eval v else gt.eval v

/-- Well-definedness at a state `v`: every `.div` node encountered along the execution path of `v`
has a nonzero denominator `rhs.eval v ≠ 0`. -/
def ACT.WellDefinedAt {K : Type*} [Field K] [LinearOrder K] :
    {m : ℕ} → ACT K m → (Fin m → K) → Prop
  | _, .leaf _, _ => True
  | _, .compute op lhs rhs next, v =>
    (op = .div → rhs.eval v ≠ 0) ∧ next.WellDefinedAt (Fin.snoc v (op.apply (lhs.eval v) (rhs.eval v)))
  | _, .branch idx lt eq gt, v =>
    if v idx < 0 then lt.WellDefinedAt v
    else if v idx = 0 then eq.WellDefinedAt v
    else gt.WellDefinedAt v

/-- An `ACT` is well-defined on `K^m` if no input triggers division by zero. -/
def ACT.WellDefined {K : Type*} [Field K] [LinearOrder K] {m : ℕ} (T : ACT K m) : Prop :=
  ∀ v : Fin m → K, T.WellDefinedAt v

/-- Every division-free `ACT` is automatically well-defined everywhere. -/
theorem ACT.wellDefined_of_isDivFree {K : Type*} [Field K] [LinearOrder K] {m : ℕ}
    {T : ACT K m} (h : T.IsDivFree) : T.WellDefined := by
  induction T with
  | leaf _ => intro _; trivial
  | compute op lhs rhs next ih =>
    intro v
    exact ⟨fun hop => absurd hop h.1, ih h.2 _⟩
  | branch idx lt eq gt ih1 ih2 ih3 =>
    intro v
    simp only [ACT.WellDefinedAt]
    split_ifs
    · exact ih1 h.1 v
    · exact ih2 h.2.1 v
    · exact ih3 h.2.2 v

/-- Acceptance set `W = {x ∈ K^n | T.eval x = true}` of an algebraic computation tree. -/
def ACT.acceptSet {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (T : ACT K n) :
    Set (Fin n → K) :=
  {x | T.eval x = true}

/-- Flipping every leaf verdict negates an `ACT` while preserving depth, well-definedness, and
division-freeness. -/
def ACT.negate {K : Type*} : {m : ℕ} → ACT K m → ACT K m
  | _, .leaf ans => .leaf (!ans)
  | _, .compute op lhs rhs next => .compute op lhs rhs next.negate
  | _, .branch idx lt eq gt => .branch idx lt.negate eq.negate gt.negate

/-- `ACT.negate` preserves depth. -/
theorem ACT.depth_negate {K : Type*} {m : ℕ} (T : ACT K m) : T.negate.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | compute _ _ _ _ ih => simp [ACT.negate, ACT.depth, ih]
  | branch _ _ _ _ ih1 ih2 ih3 => simp [ACT.negate, ACT.depth, ih1, ih2, ih3]

/-- `ACT.negate` preserves division-freeness. -/
theorem ACT.isDivFree_negate {K : Type*} {m : ℕ} {T : ACT K m} (h : T.IsDivFree) :
    T.negate.IsDivFree := by
  induction T with
  | leaf _ => trivial
  | compute _ _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | branch _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

/-- `ACT.negate` preserves well-definedness at every state. -/
theorem ACT.wellDefinedAt_negate {K : Type*} [Field K] [LinearOrder K] :
    {m : ℕ} → (T : ACT K m) → (v : Fin m → K) → (T.negate.WellDefinedAt v ↔ T.WellDefinedAt v)
  | _, .leaf _, _ => Iff.rfl
  | _, .compute op lhs rhs next, v => by
    simp only [ACT.negate, ACT.WellDefinedAt]
    exact and_congr_right fun _ => ACT.wellDefinedAt_negate next _
  | _, .branch idx lt eq gt, v => by
    simp only [ACT.negate, ACT.WellDefinedAt]
    split_ifs
    · exact ACT.wellDefinedAt_negate lt v
    · exact ACT.wellDefinedAt_negate eq v
    · exact ACT.wellDefinedAt_negate gt v

/-- `ACT.negate` preserves global well-definedness. -/
theorem ACT.wellDefined_negate {K : Type*} [Field K] [LinearOrder K] {m : ℕ}
    {T : ACT K m} (h : T.WellDefined) : T.negate.WellDefined :=
  fun v => (T.wellDefinedAt_negate v).mpr (h v)

/-- `ACT.negate` complements evaluation at every register state. -/
theorem ACT.eval_negate {K : Type*} [Field K] [LinearOrder K] :
    {m : ℕ} → (T : ACT K m) → (v : Fin m → K) → T.negate.eval v = !T.eval v
  | _, .leaf ans, _ => rfl
  | _, .compute op lhs rhs next, v => ACT.eval_negate next _
  | _, .branch idx lt eq gt, v => by
    simp only [ACT.negate, ACT.eval]
    split_ifs
    · exact ACT.eval_negate lt v
    · exact ACT.eval_negate eq v
    · exact ACT.eval_negate gt v

/-- `ACT.negate` complements the acceptance set. -/
theorem ACT.acceptSet_negate {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (T : ACT K n) :
    T.negate.acceptSet = T.acceptSetᶜ := by
  ext x
  simp [ACT.acceptSet, ACT.eval_negate]

/-- A lifted root-to-leaf semi-algebraic cell produced by Ben-Or's slack-variable lifting of an
`ACT K m`. The ambient space `K^totalVars` extends the `m` input coordinates by one auxiliary
register variable per computation node along the path. -/
structure LiftedLeafCell (K : Type*) [CommRing K] (m : ℕ) where
  -- Total number of variables (input registers + slack variables along the path).
  totalVars : ℕ
  -- The ambient space contains at least the `m` starting registers.
  hle : m ≤ totalVars
  -- The degree-`≤ 2` semi-algebraic sign cell in `K^totalVars`.
  cell : SignCell K totalVars
  -- Leaf verdict reached along this path.
  verdict : Bool
  -- Number of division steps encountered along this path.
  divCount : ℕ

/-- Quadratic equality polynomial encoding `z_m = lhs ∘ rhs` (for `add`, `sub`, `mul`) or the
cleared-denominator equation `z_m * rhs - lhs = 0` (for `div`). -/
noncomputable def stepEqPoly {m N : ℕ} {K : Type*} [CommRing K] (hsucc : m + 1 ≤ N)
    (op : BinOp) (lhs rhs : Operand m K) : MvPolynomial (Fin N) K :=
  let hle : m ≤ N := Nat.le_of_succ_le hsucc
  let z : MvPolynomial (Fin N) K := MvPolynomial.X ⟨m, hsucc⟩
  let u := lhs.toMvPoly hle
  let w := rhs.toMvPoly hle
  match op with
  | .add => z - (u + w)
  | .sub => z - (u - w)
  | .mul => z - u * w
  | .div => z * w - u

/-- Every lifted step equation `stepEqPoly` has total degree at most `2`. -/
theorem totalDegree_stepEqPoly_le_two {m N : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (hsucc : m + 1 ≤ N) (op : BinOp) (lhs rhs : Operand m K) :
    (stepEqPoly hsucc op lhs rhs).totalDegree ≤ 2 := by
  have hle : m ≤ N := Nat.le_of_succ_le hsucc
  set z : MvPolynomial (Fin N) K := MvPolynomial.X ⟨m, hsucc⟩
  set u : MvPolynomial (Fin N) K := lhs.toMvPoly hle
  set w : MvPolynomial (Fin N) K := rhs.toMvPoly hle
  have hz : z.totalDegree = 1 := MvPolynomial.totalDegree_X _
  have hu : u.totalDegree ≤ 1 := lhs.totalDegree_toMvPoly_le_one hle
  have hw : w.totalDegree ≤ 1 := rhs.totalDegree_toMvPoly_le_one hle
  cases op with
  | add =>
    change (z - (u + w)).totalDegree ≤ 2
    have h1 := MvPolynomial.totalDegree_sub z (u + w)
    have h2 := MvPolynomial.totalDegree_add u w
    omega
  | sub =>
    change (z - (u - w)).totalDegree ≤ 2
    have h1 := MvPolynomial.totalDegree_sub z (u - w)
    have h2 := MvPolynomial.totalDegree_sub u w
    omega
  | mul =>
    change (z - u * w).totalDegree ≤ 2
    have h1 := MvPolynomial.totalDegree_sub z (u * w)
    have h2 := MvPolynomial.totalDegree_mul u w
    omega
  | div =>
    change (z * w - u).totalDegree ≤ 2
    have h1 := MvPolynomial.totalDegree_sub (z * w) u
    have h2 := MvPolynomial.totalDegree_mul z w
    omega

/-- Extend a lifted leaf cell backward across one `.compute` node. -/
noncomputable def liftComputeCell {K : Type*} [CommRing K] {m : ℕ}
    (op : BinOp) (lhs rhs : Operand m K) (L : LiftedLeafCell K (m + 1)) :
    LiftedLeafCell K m :=
  let hle' : m ≤ L.totalVars := Nat.le_of_succ_le L.hle
  let eqP := stepEqPoly L.hle op lhs rhs
  match op with
  | .div =>
    let w := rhs.toMvPoly hle'
    ⟨L.totalVars, hle', (L.cell.addEq eqP).addPos (w * w), L.verdict, L.divCount + 1⟩
  | _ =>
    ⟨L.totalVars, hle', L.cell.addEq eqP, L.verdict, L.divCount⟩

/-- Ben-Or's quadratic slack-variable lifting: compiles every root-to-leaf path of `T : ACT K m`
into a `LiftedLeafCell` whose constraints all have total degree `≤ 2`. For division nodes
`z_m = u / w`, it emits `z_m * w - u = 0` and `w * w > 0` (encoding `w ≠ 0` at degree `≤ 2`). -/
noncomputable def ACT.liftLeaves {K : Type*} [CommRing K] :
    {m : ℕ} → ACT K m → List (LiftedLeafCell K m)
  | m, .leaf ans => [⟨m, le_rfl, SignCell.univ K m, ans, 0⟩]
  | _, .compute op lhs rhs next =>
    next.liftLeaves.map (liftComputeCell op lhs rhs)
  | _, .branch idx lt eq gt =>
    (lt.liftLeaves.map fun L =>
      ⟨L.totalVars, L.hle, L.cell.addPos (-MvPolynomial.X (idx.castLE L.hle)),
        L.verdict, L.divCount⟩) ++
    (eq.liftLeaves.map fun L =>
      ⟨L.totalVars, L.hle, L.cell.addEq (MvPolynomial.X (idx.castLE L.hle)),
        L.verdict, L.divCount⟩) ++
    (gt.liftLeaves.map fun L =>
      ⟨L.totalVars, L.hle, L.cell.addPos (MvPolynomial.X (idx.castLE L.hle)),
        L.verdict, L.divCount⟩)

/-- Accepting (`YES`) lifted leaf cells of an `ACT`. -/
noncomputable def ACT.yesLiftedLeaves {K : Type*} [CommRing K] {m : ℕ} (T : ACT K m) :
    List (LiftedLeafCell K m) :=
  T.liftLeaves.filter fun L => L.verdict

/-- An `ACT` of depth `h` lifts to at most `3 ^ h` leaf cells. -/
theorem ACT.liftLeaves_length_le {K : Type*} [CommRing K] {m : ℕ} (T : ACT K m) :
    T.liftLeaves.length ≤ 3 ^ T.depth := by
  induction T with
  | leaf _ => simp [ACT.liftLeaves, ACT.depth]
  | compute op lhs rhs next ih =>
    simp only [ACT.liftLeaves, ACT.depth, List.length_map]
    calc
      next.liftLeaves.length ≤ 3 ^ next.depth := ih
      _ ≤ 3 ^ (1 + next.depth) := Nat.pow_le_pow_right (by omega) (by omega)
  | branch idx lt eq gt ih1 ih2 ih3 =>
    simp only [ACT.liftLeaves, ACT.depth, List.length_append, List.length_map]
    set d := max lt.depth (max eq.depth gt.depth)
    have h1 : 3 ^ lt.depth ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 3 ^ eq.depth ≤ 3 ^ d :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h3 : 3 ^ gt.depth ≤ 3 ^ d :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    calc
      lt.liftLeaves.length + eq.liftLeaves.length + gt.liftLeaves.length
          ≤ 3 ^ d + 3 ^ d + 3 ^ d := by omega
      _ = 3 ^ (1 + d) := by rw [Nat.pow_add, Nat.pow_one]; ring

/-- An `ACT` of depth `h` has at most `3 ^ h` accepting lifted leaf cells. -/
theorem ACT.yesLiftedLeaves_length_le {K : Type*} [CommRing K] {m : ℕ} (T : ACT K m) :
    T.yesLiftedLeaves.length ≤ 3 ^ T.depth :=
  le_trans (List.length_filter_le _ _) T.liftLeaves_length_le

/-- **Quadratic Degree & Variable/Inequality Budget of Ben-Or Lifting:**
Every lifted leaf cell `L ∈ T.liftLeaves` satisfies:
1. every constraint polynomial has `totalDegree ≤ 2`,
2. `L.totalVars + L.cell.pos.length ≤ m + T.depth + L.divCount`,
3. `L.divCount ≤ T.depth`, and
4. if `T.IsDivFree`, then `L.divCount = 0` (hence `L.totalVars + L.cell.pos.length ≤ m + T.depth`).
-/
theorem ACT.liftLeaves_bounds {K : Type*} [CommRing K] [Nontrivial K] :
    {m : ℕ} → (T : ACT K m) → ∀ L ∈ T.liftLeaves,
      L.cell.maxDegree ≤ 2 ∧
      L.totalVars + L.cell.pos.length ≤ m + T.depth + L.divCount ∧
      L.divCount ≤ T.depth ∧
      (T.IsDivFree → L.divCount = 0)
  | m, .leaf ans => by
    intro L hL
    simp only [ACT.liftLeaves, List.mem_singleton] at hL
    subst hL
    simp [SignCell.univ, SignCell.maxDegree, listMaxDegree, ACT.depth]
  | m, .compute op lhs rhs next => by
    intro L hL
    simp only [ACT.liftLeaves, List.mem_map] at hL
    obtain ⟨L₀, hL₀, rfl⟩ := hL
    obtain ⟨hdeg, hbud, hdiv, hdf⟩ := ACT.liftLeaves_bounds next L₀ hL₀
    have heqDeg : (stepEqPoly L₀.hle op lhs rhs).totalDegree ≤ 2 :=
      totalDegree_stepEqPoly_le_two L₀.hle op lhs rhs
    cases op with
    | add | sub | mul =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨fun p hp => ?_, hdeg.2⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact heqDeg
        · exact hdeg.1 p hp'
      · simp only [liftComputeCell, ACT.depth, SignCell.addEq]
        omega
      · simp only [liftComputeCell, ACT.depth]
        omega
      · intro hfree
        exact hdf hfree.2
    | div =>
      have hwDeg : ((rhs.toMvPoly (Nat.le_of_succ_le L₀.hle)) *
          (rhs.toMvPoly (Nat.le_of_succ_le L₀.hle))).totalDegree ≤ 2 := by
        set w : MvPolynomial (Fin L₀.totalVars) K := rhs.toMvPoly (Nat.le_of_succ_le L₀.hle)
        have hw : w.totalDegree ≤ 1 := rhs.totalDegree_toMvPoly_le_one (Nat.le_of_succ_le L₀.hle)
        have hmul := MvPolynomial.totalDegree_mul w w
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨fun p hp => ?_, fun q hq => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact heqDeg
          · exact hdeg.1 p hp'
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact hwDeg
          · exact hdeg.2 q hq'
      · simp only [liftComputeCell, ACT.depth, SignCell.addPos, SignCell.addEq, List.length_cons]
        omega
      · simp only [liftComputeCell, ACT.depth]
        omega
      · intro hfree
        exact absurd rfl hfree.1
  | m, .branch idx lt eq gt => by
    intro L hL
    simp only [ACT.liftLeaves, List.mem_append, List.mem_map] at hL
    rcases hL with (⟨L₀, hL₀, rfl⟩ | ⟨L₀, hL₀, rfl⟩) | ⟨L₀, hL₀, rfl⟩
    · obtain ⟨hdeg, hbud, hdiv, hdf⟩ := ACT.liftLeaves_bounds lt L₀ hL₀
      have hX : (-MvPolynomial.X (R := K) (idx.castLE L₀.hle)).totalDegree ≤ 2 := by
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
        omega
      have hd : lt.depth ≤ max lt.depth (max eq.depth gt.depth) := le_max_left _ _
      refine ⟨?_, ?_, ?_, fun hfree => hdf hfree.1⟩
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨hdeg.1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hX
        · exact hdeg.2 q hq'
      · simp only [ACT.depth, SignCell.addPos, List.length_cons]
        omega
      · simp only [ACT.depth]
        omega
    · obtain ⟨hdeg, hbud, hdiv, hdf⟩ := ACT.liftLeaves_bounds eq L₀ hL₀
      have hX : (MvPolynomial.X (R := K) (idx.castLE L₀.hle)).totalDegree ≤ 2 := by
        rw [MvPolynomial.totalDegree_X]
        omega
      have hd : eq.depth ≤ max lt.depth (max eq.depth gt.depth) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      refine ⟨?_, ?_, ?_, fun hfree => hdf hfree.2.1⟩
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨fun p hp => ?_, hdeg.2⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hX
        · exact hdeg.1 p hp'
      · simp only [ACT.depth, SignCell.addEq]
        omega
      · simp only [ACT.depth]
        omega
    · obtain ⟨hdeg, hbud, hdiv, hdf⟩ := ACT.liftLeaves_bounds gt L₀ hL₀
      have hX : (MvPolynomial.X (R := K) (idx.castLE L₀.hle)).totalDegree ≤ 2 := by
        rw [MvPolynomial.totalDegree_X]
        omega
      have hd : gt.depth ≤ max lt.depth (max eq.depth gt.depth) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨?_, ?_, ?_, fun hfree => hdf hfree.2.2⟩
      · rw [SignCell.maxDegree_le_iff] at hdeg ⊢
        refine ⟨hdeg.1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hX
        · exact hdeg.2 q hq'
      · simp only [ACT.depth, SignCell.addPos, List.length_cons]
        omega
      · simp only [ACT.depth]
        omega

/-- Helper: `Fin.snoc` agrees with the original vector on `Fin.castLE` indices and evaluates to the
appended value at index `m`. -/
private theorem projLE_eq_snoc_of_step {K : Type*} {m N : ℕ} (hsucc : m + 1 ≤ N)
    (y : Fin N → K) (z : K) (hz : y ⟨m, hsucc⟩ = z) :
    projLE hsucc y = Fin.snoc (projLE (Nat.le_of_succ_le hsucc) y) z := by
  ext ⟨i, hi⟩
  simp only [projLE, Fin.snoc]
  by_cases hlt : i < m
  · simp only [hlt, dite_true]
    rfl
  · have hEq : i = m := by omega
    subst hEq
    simp only [lt_irrefl, dite_false, cast_eq]
    exact hz

/-- **Exact Lift-Projection Equivalence for Algebraic Computation Trees (Completeness & Soundness):**
1. If `T.WellDefinedAt v`, there exists a lifted leaf `L ∈ T.liftLeaves` with `L.verdict = T.eval v`
   and a lifted point `y ∈ L.cell.region` projecting to `v`.
2. Conversely, for any `L ∈ T.liftLeaves` and any `y ∈ L.cell.region`, the projection
   `v = projLE L.hle y` satisfies `T.WellDefinedAt v` and `T.eval v = L.verdict`. -/
theorem ACT.liftLeaves_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    {m : ℕ} → (T : ACT K m) →
    (∀ v : Fin m → K, T.WellDefinedAt v →
      ∃ L ∈ T.liftLeaves, L.verdict = T.eval v ∧
        ∃ y ∈ L.cell.region, projLE L.hle y = v) ∧
    (∀ L ∈ T.liftLeaves, ∀ y ∈ L.cell.region,
      T.WellDefinedAt (projLE L.hle y) ∧ T.eval (projLE L.hle y) = L.verdict)
  | m, .leaf ans => by
    constructor
    · intro v _
      refine ⟨⟨m, le_rfl, SignCell.univ K m, ans, 0⟩, by simp [ACT.liftLeaves], rfl,
        v, by simp [SignCell.region_univ], by ext i; rfl⟩
    · intro L hL y _
      simp only [ACT.liftLeaves, List.mem_singleton] at hL
      subst hL
      exact ⟨trivial, rfl⟩
  | m, .compute op lhs rhs next => by
    have ih := ACT.liftLeaves_spec next
    constructor
    · intro v ⟨hdiv_nz, hnext_wd⟩
      let z := op.apply (lhs.eval v) (rhs.eval v)
      obtain ⟨L₀, hL₀, hv, y, hy, hproj⟩ := ih.1 (Fin.snoc v z) hnext_wd
      have hle' : m ≤ L₀.totalVars := Nat.le_of_succ_le L₀.hle
      have hproj_m : projLE hle' y = v := by
        ext ⟨i, hi⟩
        have h := congrFun hproj ⟨i, Nat.lt_succ_of_lt hi⟩
        simpa [projLE, Fin.snoc, hi] using h
      have hy_m : y ⟨m, L₀.hle⟩ = z := by
        have h := congrFun hproj ⟨m, Nat.lt_succ_self m⟩
        simpa [projLE, Fin.snoc] using h
      have heq_zero : MvPolynomial.eval y (stepEqPoly L₀.hle op lhs rhs) = 0 := by
        cases op with
        | add =>
          simp [stepEqPoly, Operand.eval_toMvPoly, hproj_m, hy_m, z, BinOp.apply]
        | sub =>
          simp [stepEqPoly, Operand.eval_toMvPoly, hproj_m, hy_m, z, BinOp.apply]
        | mul =>
          simp [stepEqPoly, Operand.eval_toMvPoly, hproj_m, hy_m, z, BinOp.apply]
        | div =>
          have hnz : rhs.eval v ≠ 0 := hdiv_nz rfl
          simp [stepEqPoly, Operand.eval_toMvPoly, hproj_m, hy_m, z, BinOp.apply,
            div_mul_cancel₀ _ hnz]
      cases op with
      | add | sub | mul =>
        refine ⟨liftComputeCell _ lhs rhs L₀,
          List.mem_map.mpr ⟨L₀, hL₀, rfl⟩, hv, y, ?_, hproj_m⟩
        refine ⟨fun p hp => ?_, hy.2⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact heq_zero
        · exact hy.1 p hp'
      | div =>
        have hnz : rhs.eval v ≠ 0 := hdiv_nz rfl
        have hsq : 0 < MvPolynomial.eval y (rhs.toMvPoly hle' * rhs.toMvPoly hle') := by
          simp only [map_mul, Operand.eval_toMvPoly, hproj_m]
          exact mul_self_pos.mpr hnz
        refine ⟨liftComputeCell .div lhs rhs L₀,
          List.mem_map.mpr ⟨L₀, hL₀, rfl⟩, hv, y, ?_, hproj_m⟩
        refine ⟨fun p hp => ?_, fun q hq => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact heq_zero
          · exact hy.1 p hp'
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact hsq
          · exact hy.2 q hq'
    · intro L hL y hy
      simp only [ACT.liftLeaves, List.mem_map] at hL
      obtain ⟨L₀, hL₀, rfl⟩ := hL
      have hle' : m ≤ L₀.totalVars := Nat.le_of_succ_le L₀.hle
      cases op with
      | add =>
        set v := projLE hle' y
        have hy0 : y ∈ L₀.cell.region :=
          ⟨fun p hp => hy.1 p (List.mem_cons_of_mem _ hp), hy.2⟩
        have heq0 : MvPolynomial.eval y (stepEqPoly L₀.hle .add lhs rhs) = 0 :=
          hy.1 _ List.mem_cons_self
        have hz : y ⟨m, L₀.hle⟩ = lhs.eval v + rhs.eval v := by
          simp only [stepEqPoly, map_sub, map_add, MvPolynomial.eval_X,
            Operand.eval_toMvPoly, sub_eq_zero] at heq0
          exact heq0
        have hsnoc : projLE L₀.hle y = Fin.snoc v (lhs.eval v + rhs.eval v) :=
          projLE_eq_snoc_of_step L₀.hle y _ hz
        obtain ⟨hwd, hev⟩ := ih.2 L₀ hL₀ y hy0
        rw [hsnoc] at hwd hev
        exact ⟨⟨fun h => absurd h (by decide), hwd⟩, hev⟩
      | sub =>
        set v := projLE hle' y
        have hy0 : y ∈ L₀.cell.region :=
          ⟨fun p hp => hy.1 p (List.mem_cons_of_mem _ hp), hy.2⟩
        have heq0 : MvPolynomial.eval y (stepEqPoly L₀.hle .sub lhs rhs) = 0 :=
          hy.1 _ List.mem_cons_self
        have hz : y ⟨m, L₀.hle⟩ = lhs.eval v - rhs.eval v := by
          simp only [stepEqPoly, map_sub, MvPolynomial.eval_X,
            Operand.eval_toMvPoly, sub_eq_zero] at heq0
          exact heq0
        have hsnoc : projLE L₀.hle y = Fin.snoc v (lhs.eval v - rhs.eval v) :=
          projLE_eq_snoc_of_step L₀.hle y _ hz
        obtain ⟨hwd, hev⟩ := ih.2 L₀ hL₀ y hy0
        rw [hsnoc] at hwd hev
        exact ⟨⟨fun h => absurd h (by decide), hwd⟩, hev⟩
      | mul =>
        set v := projLE hle' y
        have hy0 : y ∈ L₀.cell.region :=
          ⟨fun p hp => hy.1 p (List.mem_cons_of_mem _ hp), hy.2⟩
        have heq0 : MvPolynomial.eval y (stepEqPoly L₀.hle .mul lhs rhs) = 0 :=
          hy.1 _ List.mem_cons_self
        have hz : y ⟨m, L₀.hle⟩ = lhs.eval v * rhs.eval v := by
          simp only [stepEqPoly, map_sub, map_mul, MvPolynomial.eval_X,
            Operand.eval_toMvPoly, sub_eq_zero] at heq0
          exact heq0
        have hsnoc : projLE L₀.hle y = Fin.snoc v (lhs.eval v * rhs.eval v) :=
          projLE_eq_snoc_of_step L₀.hle y _ hz
        obtain ⟨hwd, hev⟩ := ih.2 L₀ hL₀ y hy0
        rw [hsnoc] at hwd hev
        exact ⟨⟨fun h => absurd h (by decide), hwd⟩, hev⟩
      | div =>
        dsimp only [liftComputeCell] at y hy
        set v := projLE hle' y
        have hy0 : y ∈ L₀.cell.region :=
          ⟨fun p hp => hy.1 p (List.mem_cons_of_mem _ hp),
            fun q hq => hy.2 q (List.mem_cons_of_mem _ hq)⟩
        have heq0 : MvPolynomial.eval y (stepEqPoly L₀.hle .div lhs rhs) = 0 :=
          hy.1 _ List.mem_cons_self
        have hsq : 0 < MvPolynomial.eval y (rhs.toMvPoly hle' * rhs.toMvPoly hle') :=
          hy.2 _ List.mem_cons_self
        have hnz : rhs.eval v ≠ 0 := by
          rw [map_mul, Operand.eval_toMvPoly] at hsq
          exact mul_self_pos.mp hsq
        have hz : y ⟨m, L₀.hle⟩ = lhs.eval v / rhs.eval v := by
          simp only [stepEqPoly, map_sub, map_mul, MvPolynomial.eval_X,
            Operand.eval_toMvPoly, sub_eq_zero] at heq0
          exact eq_div_of_mul_eq hnz heq0
        have hsnoc : projLE L₀.hle y = Fin.snoc v (lhs.eval v / rhs.eval v) :=
          projLE_eq_snoc_of_step L₀.hle y _ hz
        obtain ⟨hwd, hev⟩ := ih.2 L₀ hL₀ y hy0
        rw [hsnoc] at hwd hev
        exact ⟨⟨fun _ => hnz, hwd⟩, hev⟩
  | m, .branch idx lt eq gt => by
    have ih1 := ACT.liftLeaves_spec lt
    have ih2 := ACT.liftLeaves_spec eq
    have ih3 := ACT.liftLeaves_spec gt
    constructor
    · intro v hwd
      simp only [ACT.WellDefinedAt, ACT.eval] at hwd ⊢
      split_ifs at hwd ⊢ with hlt heq
      · obtain ⟨L₀, hL₀, hv, y, hy, hproj⟩ := ih1.1 v hwd
        refine ⟨⟨L₀.totalVars, L₀.hle,
          L₀.cell.addPos (-MvPolynomial.X (idx.castLE L₀.hle)),
          L₀.verdict, L₀.divCount⟩, ?_, hv, y, ?_, hproj⟩
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨L₀, hL₀, rfl⟩))
        · refine ⟨hy.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · have hidx : y (idx.castLE L₀.hle) = v idx := congrFun hproj idx
            simp [hidx, hlt]
          · exact hy.2 q hq'
      · obtain ⟨L₀, hL₀, hv, y, hy, hproj⟩ := ih2.1 v hwd
        refine ⟨⟨L₀.totalVars, L₀.hle,
          L₀.cell.addEq (MvPolynomial.X (idx.castLE L₀.hle)),
          L₀.verdict, L₀.divCount⟩, ?_, hv, y, ?_, hproj⟩
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨L₀, hL₀, rfl⟩))
        · refine ⟨fun p hp => ?_, hy.2⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hidx : y (idx.castLE L₀.hle) = v idx := congrFun hproj idx
            simp [hidx, heq]
          · exact hy.1 p hp'
      · have hgt : 0 < v idx := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        obtain ⟨L₀, hL₀, hv, y, hy, hproj⟩ := ih3.1 v hwd
        refine ⟨⟨L₀.totalVars, L₀.hle,
          L₀.cell.addPos (MvPolynomial.X (idx.castLE L₀.hle)),
          L₀.verdict, L₀.divCount⟩, ?_, hv, y, ?_, hproj⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨L₀, hL₀, rfl⟩)
        · refine ⟨hy.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · have hidx : y (idx.castLE L₀.hle) = v idx := congrFun hproj idx
            simp [hidx, hgt]
          · exact hy.2 q hq'
    · intro L hL y hy
      simp only [ACT.liftLeaves, List.mem_append, List.mem_map] at hL
      rcases hL with (⟨L₀, hL₀, rfl⟩ | ⟨L₀, hL₀, rfl⟩) | ⟨L₀, hL₀, rfl⟩
      · have hlt : projLE L₀.hle y idx < 0 := by
          have hp := hy.2 (-MvPolynomial.X (idx.castLE L₀.hle)) List.mem_cons_self
          simpa [projLE] using hp
        have hy0 : y ∈ L₀.cell.region :=
          ⟨hy.1, fun q hq => hy.2 q (List.mem_cons_of_mem _ hq)⟩
        obtain ⟨hwd, hev⟩ := ih1.2 L₀ hL₀ y hy0
        simp [ACT.WellDefinedAt, ACT.eval, hlt, hwd, hev]
      · have heq : projLE L₀.hle y idx = 0 := by
          have hp := hy.1 (MvPolynomial.X (idx.castLE L₀.hle)) List.mem_cons_self
          simpa [projLE] using hp
        have hy0 : y ∈ L₀.cell.region :=
          ⟨fun p hp => hy.1 p (List.mem_cons_of_mem _ hp), hy.2⟩
        obtain ⟨hwd, hev⟩ := ih2.2 L₀ hL₀ y hy0
        simp [ACT.WellDefinedAt, ACT.eval, heq, hwd, hev]
      · have hgt : 0 < projLE L₀.hle y idx := by
          have hp := hy.2 (MvPolynomial.X (idx.castLE L₀.hle)) List.mem_cons_self
          simpa [projLE] using hp
        have hlt : ¬ projLE L₀.hle y idx < 0 := not_lt.mpr (le_of_lt hgt)
        have heq : projLE L₀.hle y idx ≠ 0 := ne_of_gt hgt
        have hy0 : y ∈ L₀.cell.region :=
          ⟨hy.1, fun q hq => hy.2 q (List.mem_cons_of_mem _ hq)⟩
        obtain ⟨hwd, hev⟩ := ih3.2 L₀ hL₀ y hy0
        simp [ACT.WellDefinedAt, ACT.eval, hlt, heq, hwd, hev]

/-- **Ben-Or Leaf-Projection Decomposition:** for any well-defined `ACT`, its acceptance set is
the exact union of the coordinate projections of its accepting quadratic lifted leaf cells. -/
theorem ACT.acceptSet_eq_biUnion_proj_yesLeaves {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (T : ACT K n) (hwd : T.WellDefined) :
    T.acceptSet = ⋃ L ∈ T.yesLiftedLeaves, projLE L.hle '' L.cell.region := by
  ext x
  simp only [ACT.acceptSet, Set.mem_ofPred_eq, Set.mem_iUnion, ACT.yesLiftedLeaves,
    List.mem_filter, Set.mem_image]
  constructor
  · intro hx
    obtain ⟨L, hL, hv, y, hy, hproj⟩ := T.liftLeaves_spec.1 x (hwd x)
    exact ⟨L, ⟨hL, by rw [hv, hx]⟩, y, hy, hproj⟩
  · rintro ⟨L, ⟨hL, htrue⟩, y, hy, rfl⟩
    rw [(T.liftLeaves_spec.2 L hL y hy).2, htrue]

/-- **ACT Component Partition Inequality:** if `T : ACT ℝ n` is well-defined and every accepting
lifted quadratic leaf cell `L.cell.region` has at most `B` path-connected components, then
`T.acceptSet` has at most `3 ^ T.depth * B` path-connected components. -/
theorem ACT.componentBound_acceptSet {n : ℕ} (T : ACT ℝ n) (hwd : T.WellDefined) {B : ℕ}
    (hB : ∀ L ∈ T.yesLiftedLeaves, ComponentBound L.cell.region B) :
    ComponentBound T.acceptSet (3 ^ T.depth * B) := by
  let sets : List (Set (Fin n → ℝ)) :=
    T.yesLiftedLeaves.map fun L => projLE L.hle '' L.cell.region
  have hcov : T.acceptSet ⊆ ⋃ R ∈ sets, R := by
    rw [T.acceptSet_eq_biUnion_proj_yesLeaves hwd]
    intro x hx
    obtain ⟨L, hL, hxL⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨projLE L.hle '' L.cell.region,
      List.mem_map.mpr ⟨L, hL, rfl⟩, hxL⟩
  have hsub : ∀ R ∈ sets, R ⊆ T.acceptSet := by
    intro R hR
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hR
    rw [T.acceptSet_eq_biUnion_proj_yesLeaves hwd]
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨L, hL, hx⟩
  have hB' : ∀ R ∈ sets, ComponentBound R B := by
    intro R hR
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hR
    exact componentBound_image_continuous (continuous_projLE L.hle) (hB L hL)
  have hbound := componentBound_list_iUnion hcov hsub hB'
  have hlen : sets.length ≤ 3 ^ T.depth := by
    simpa [sets] using T.yesLiftedLeaves_length_le
  exact componentBound_mono_bound (Nat.mul_le_mul_right B hlen) hbound

end AlgebraicComputationTrees

end PNP.BenOr83AlgebraicCompTreeCore
