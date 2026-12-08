/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Function.DependsOn
import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Richardson–Domingos (2006) Markov Logic Networks, Finite Grounding & Gibbs-WFOMC Equivalence

This module formalizes finite relational Markov Logic Networks (MLNs), their exact grounding to
undirected Markov Random Fields (MRFs), their Gibbs clique-factorization distribution, hard-limit
concentration properties, and their exact reduction to symmetric Weighted First-Order Model
Counting (WFOMC):

1. **Finite Relational Grounding & Exact Discharge of `MarkovLogicNetworkWanted` (`Section 1`–`2`):**
   - Defines `relationalLanguage arity`, ground predicate atoms `Atom C R arity`, Boolean world
     structures `worldStructure` and constant-named structures `namedStructure`, world-independent
     term evaluation `termValue`, syntactic grounding supports `atomSupport`, truth indicators
     `indicator`, the syntactic co-occurrence graph `groundGraph`, and `GibbsFactorization`.
   - Proves `termValue_eq_realize` and `boundedFormula_realize_iff_of_eq_on_atomSupport`, showing
     that first-order truth over a finite named domain depends strictly on the syntactic atom
     support (`indicator_dependsOn_atomSupport`, `potential_dependsOn_atomSupport`).
   - Discharges all 17 conjuncts of `gibbsFactorization_probability` (matching
     `facebookresearch/atlas-lean` `WantedExt/ComputerScience/MarkovLogicNetworkWanted.lean`
     lines 102–132), including exact atom/world/grounding cardinalities, log-linear potential
     identities, strict positivity and normalization (`0 < Z`, `0 < p x`, `∑ x, p x = 1`),
     co-occurrence clique soundness, factor locality (`DependsOn`), and full clique-grouped
     `GibbsFactorization G p` (absorbing `1 / Z` into the empty clique).

2. **MLN Log-Odds, Zero-Weight Deletion & Hard-Constraint Limit (`Section 3`):**
   - Bundles finite MLNs as `MarkovLogicNetwork C R I arity k`, proving exact log-odds
     (`mln_prob_ratio_eq_exp_diff`), zero-weight formula elimination (`mln_zero_weight_factor`),
     and exact finite-temperature hard-constraint suppression (`mln_hard_limit_prob_le_exp_neg`,
     showing that adding a hard penalty weight `β > 0` exponentially suppresses any world violating
     the maximum satisfaction count relative to a satisfying model).

3. **Symmetric WFOMC & Exact MLN-to-WFOMC Reduction (`Section 4`):**
   - Defines symmetric per-predicate weights `SymWeight R α`, world weights `worldWeight`, and
     symmetric Weighted First-Order Model Counting `wfomc` over any commutative semiring `α`.
   - Proves domain permutation invariance (`worldWeight_permAction`, `wfomc_perm_invariant`):
     for any bijection `π : C ≃ C` and isomorphism-invariant property `Φ`, `wfomc` is strictly
     invariant under relabeling the domain, explaining why symmetric WFOMC depends only on domain
     cardinality `|C|`.
   - Proves the exact Tseitin / auxiliary-predicate reduction from MLN partition functions to
     symmetric WFOMC (`mlnPartitionFn_eq_wfomc_aux`): introducing one auxiliary predicate `A_i` of
     arity `k i` per MLN formula `F_i` with equivalence `∀ v, A_i(v) ↔ F_i(v)` and weights
     `wPos(A_i) = exp(w_i), wNeg(A_i) = 1` preserves the partition function identically via an
     explicit world bijection.

## Prior Art Credit & Scope

Propositional Markov random fields, Hammersley–Clifford factorization, factor graphs, and bucket
elimination are strictly credited to existing Lean formalizations in `atlas-lean`
(`MarkovRandomField.lean`), `formal-papers`, and `TauCeti`. This module builds strictly above the
propositional MRF layer to formalize first-order relational MLN grounding, the full
`gibbsFactorization_probability` theorem, and the exact bridge to symmetric WFOMC.

## References

- M. Richardson and P. Domingos, *Markov Logic Networks*, *Machine Learning* **62**(1–2):107–136
  (2006), `doi:10.1007/s10994-006-5833-1`.
- P. Beame, G. Van den Broeck, E. Gribkoff, and D. Suciu, *Symmetric Weighted First-Order Model
  Counting*, *PODS 2015*, pp. 313–328 (2015), `doi:10.1145/2745754.2745760`.
- O. Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment With Counting
  Quantifiers*, *Journal of Artificial Intelligence Research* **70**:1281–1307 (2021),
  `doi:10.1613/jair.1.12320`.
- G. Van den Broeck and J. Davis, *Conditioning in First-Order Knowledge Compilation and Lifted
  Probabilistic Inference*, *AAAI 2012* (2012), `doi:10.1609/aaai.v26i1.8404`.
-/

set_option autoImplicit false

namespace PNP.RD06MLNGroundingGibbsCore

open scoped BigOperators

/-! ## Section 1: Finite Relational First-Order Vocabulary, Worlds & Grounding Semantics -/

/-- A purely relational first-order language with no function symbols and one relation symbol
for each predicate `r : R` at its declared arity `arity r`. -/
def relationalLanguage {R : Type*} (arity : R → ℕ) : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun n => { r : R // arity r = n }

/-- Ground predicate atoms `r(c_1, ..., c_{arity r})` over domain `C` and vocabulary `R`. -/
abbrev Atom (C R : Type*) (arity : R → ℕ) := Σ r : R, Fin (arity r) → C

/-- The first-order relational structure on domain `C` determined by a Boolean world
`x : Atom C R arity → Bool`. -/
@[instance_reducible]
def worldStructure {C R : Type*} (arity : R → ℕ) (x : Atom C R arity → Bool) :
    (relationalLanguage arity).Structure C where
  funMap := fun f => Empty.elim f
  RelMap := fun r cs => x ⟨r.1, fun j => cs (Fin.cast r.2 j)⟩ = true

/-- Expansion of `worldStructure arity x` with one constant name for every domain element `c : C`,
interpreted as `c` itself. -/
@[instance_reducible]
def namedStructure {C R : Type*} (arity : R → ℕ) (x : Atom C R arity → Bool) :
    ((relationalLanguage arity).withConstants C).Structure C :=
  letI := worldStructure arity x
  inferInstance

/-- Evaluate a term in `(relationalLanguage arity).withConstants C` using the fixed constant
interpretation (independent of the Boolean relational world). -/
def termValue {C R α : Type*} (arity : R → ℕ) (v : α → C)
    (t : ((relationalLanguage arity).withConstants C).Term α) : C :=
  letI := namedStructure (C := C) arity (fun _ => false)
  t.realize v

/-- Every term over `(relationalLanguage arity).withConstants C` realizes to `termValue arity v t`
in `namedStructure arity x`, regardless of the Boolean world `x`. -/
theorem termValue_eq_realize {C R α : Type*} (arity : R → ℕ)
    (x : Atom C R arity → Bool) (v : α → C)
    (t : ((relationalLanguage arity).withConstants C).Term α) :
    letI := namedStructure arity x
    t.realize v = termValue arity v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      cases f with
      | inl f0 => exact Empty.elim f0
      | inr c => rfl
    | succ m =>
      cases f with
      | inl f0 => exact Empty.elim f0
      | inr f0 => exact PEmpty.elim f0

/-- Syntactically occurring ground atoms of a bounded formula under free-variable valuation `v`
and bound-variable tuple `xs`; universal quantifiers collect atoms over the entire finite domain. -/
def atomSupport {C R α : Type*} [Fintype C] [DecidableEq C] [DecidableEq R]
    (arity : R → ℕ) :
    ∀ {n : ℕ}, ((relationalLanguage arity).withConstants C).BoundedFormula α n →
      (α → C) → (Fin n → C) → Finset (Atom C R arity)
  | _, .falsum, _, _ => ∅
  | _, .equal _ _, _, _ => ∅
  | _, .rel r ts, v, xs =>
    r.elim (fun r => {⟨r.1, fun j =>
      termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩}) Empty.elim
  | _, .imp φ ψ, v, xs => atomSupport arity φ v xs ∪ atomSupport arity ψ v xs
  | _, .all φ, v, xs => Finset.univ.biUnion fun c => atomSupport arity φ v (Fin.snoc xs c)

/-- Truth indicator (`1` if true, `0` if false) of a first-order formula `φ` under free-variable
assignment `v` in the finite named world `x`. -/
noncomputable def indicator {C R α : Type*} (arity : R → ℕ)
    (φ : ((relationalLanguage arity).withConstants C).Formula α)
    (v : α → C) (x : Atom C R arity → Bool) : ℕ := by
  classical
  letI := namedStructure arity x
  exact if φ.Realize v then 1 else 0

/-- Syntactic co-occurrence graph: two distinct atoms are adjacent iff they jointly appear in
some grounding support `S j`. -/
def groundGraph {A J : Type*} (S : J → Finset A) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ j, a ∈ S j ∧ b ∈ S j
  symm := ⟨by
    intro a b h
    obtain ⟨hne, j, ha, hb⟩ := h
    exact ⟨hne.symm, j, hb, ha⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- Gibbs clique factorization of a real weight `p` on configurations `V → α` with respect to an
undirected graph `G`: `p` is a finite product of nonnegative clique potentials `ψ C`, each
depending strictly on variables in clique `C` (with `∅` carrying global constants such as `1 / Z`). -/
def GibbsFactorization {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (p : (V → α) → ℝ) : Prop :=
  ∃ (𝒞 : Finset (Set V)) (ψ : Set V → (V → α) → ℝ),
    (∀ C ∈ 𝒞, G.IsClique C) ∧
    (∀ C ∈ 𝒞, ∀ x, 0 ≤ ψ C x) ∧
    (∀ C ∈ 𝒞, DependsOn (ψ C) C) ∧
    p = fun x => ∏ C ∈ 𝒞, ψ C x

/-- **Support Locality for Bounded Formulas:** if two Boolean worlds `x` and `y` agree on every
ground atom in `atomSupport arity φ v xs`, then `φ` holds in `namedStructure arity x` iff it
holds in `namedStructure arity y`. -/
theorem boundedFormula_realize_iff_of_eq_on_atomSupport
    {C R α : Type*} [Fintype C] [DecidableEq C] [DecidableEq R]
    (arity : R → ℕ) :
    ∀ {n : ℕ} (φ : ((relationalLanguage arity).withConstants C).BoundedFormula α n)
      (v : α → C) (xs : Fin n → C) (x y : Atom C R arity → Bool),
      (∀ a ∈ atomSupport arity φ v xs, x a = y a) →
      (@FirstOrder.Language.BoundedFormula.Realize _ C (namedStructure arity x) _ _ φ v xs ↔
       @FirstOrder.Language.BoundedFormula.Realize _ C (namedStructure arity y) _ _ φ v xs)
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs, x, y, _ => by
    change (@FirstOrder.Language.Term.realize _ C (namedStructure arity x) _ (Sum.elim v xs) t₁ =
        @FirstOrder.Language.Term.realize _ C (namedStructure arity x) _ (Sum.elim v xs) t₂) ↔
      (@FirstOrder.Language.Term.realize _ C (namedStructure arity y) _ (Sum.elim v xs) t₁ =
        @FirstOrder.Language.Term.realize _ C (namedStructure arity y) _ (Sum.elim v xs) t₂)
    rw [termValue_eq_realize arity x, termValue_eq_realize arity x,
        termValue_eq_realize arity y, termValue_eq_realize arity y]
  | _, .rel r ts, v, xs, x, y, hxy => by
    cases r with
    | inl r =>
      have ha : ⟨r.1, fun j => termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩ ∈
          atomSupport arity (.rel (Sum.inl r) ts) v xs := by
        exact Finset.mem_singleton_self _
      have hEq := hxy _ ha
      have hFunX : (fun j => @FirstOrder.Language.Term.realize _ C (namedStructure arity x) _
          (Sum.elim v xs) (ts (Fin.cast r.2 j))) =
          (fun j => termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))) := by
        funext j; exact termValue_eq_realize arity x _ _
      have hFunY : (fun j => @FirstOrder.Language.Term.realize _ C (namedStructure arity y) _
          (Sum.elim v xs) (ts (Fin.cast r.2 j))) =
          (fun j => termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))) := by
        funext j; exact termValue_eq_realize arity y _ _
      change (x ⟨r.1, fun j => @FirstOrder.Language.Term.realize _ C (namedStructure arity x) _
          (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩ = true) ↔
        (y ⟨r.1, fun j => @FirstOrder.Language.Term.realize _ C (namedStructure arity y) _
          (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩ = true)
      rw [hFunX, hFunY, hEq]
    | inr r0 => exact Empty.elim r0
  | _, .imp φ ψ, v, xs, x, y, hxy => by
    have h1 := boundedFormula_realize_iff_of_eq_on_atomSupport arity φ v xs x y
      (fun a ha => hxy a (Finset.mem_union_left _ ha))
    have h2 := boundedFormula_realize_iff_of_eq_on_atomSupport arity ψ v xs x y
      (fun a ha => hxy a (Finset.mem_union_right _ ha))
    exact imp_congr h1 h2
  | _, .all φ, v, xs, x, y, hxy => by
    refine forall_congr' fun c => ?_
    refine boundedFormula_realize_iff_of_eq_on_atomSupport arity φ v (Fin.snoc xs c) x y ?_
    intro a ha
    exact hxy a (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ha⟩)

/-- Every grounding indicator `indicator arity φ v` depends only on the ground atoms in
`atomSupport arity φ v Fin.elim0`. -/
theorem indicator_dependsOn_atomSupport
    {C R α : Type*} [Fintype C] [DecidableEq C] [DecidableEq R]
    (arity : R → ℕ)
    (φ : ((relationalLanguage arity).withConstants C).Formula α)
    (v : α → C) :
    DependsOn (indicator arity φ v)
      (atomSupport arity φ v Fin.elim0 : Set (Atom C R arity)) := by
  intro x y hxy
  classical
  have hiff := boundedFormula_realize_iff_of_eq_on_atomSupport arity φ v Fin.elim0 x y
    (fun a ha => hxy a ha)
  have hdef : (default : Fin 0 → C) = Fin.elim0 := Subsingleton.elim _ _
  have hiff' :
      (@FirstOrder.Language.Formula.Realize _ C (namedStructure arity x) _ φ v) ↔
      (@FirstOrder.Language.Formula.Realize _ C (namedStructure arity y) _ φ v) := by
    simpa only [FirstOrder.Language.Formula.Realize, hdef] using hiff
  unfold indicator
  exact if_congr hiff' rfl rfl

/-- Every grounding support `S j` forms a clique in the syntactic co-occurrence graph
`groundGraph S`. -/
theorem groundGraph_isClique_support {A J : Type*} (S : J → Finset A) (j : J) :
    (groundGraph S).IsClique (S j : Set A) := by
  intro a ha b hb hne
  exact ⟨hne, j, ha, hb⟩

/-- Multiplying a Gibbs-factorizable weight by a nonnegative constant `c ≥ 0` preserves
`GibbsFactorization` by absorbing `c` into the empty clique potential. -/
theorem gibbsFactorization_const_mul {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    {G : SimpleGraph V} {p : (V → α) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : GibbsFactorization G p) :
    GibbsFactorization G (fun x => c * p x) := by
  classical
  obtain ⟨𝒞, ψ, hcl, hnn, hdep, hp⟩ := h
  by_cases hmem : (∅ : Set V) ∈ 𝒞
  · refine ⟨𝒞, Function.update ψ ∅ (fun x => c * ψ ∅ x), ?_, ?_, ?_, ?_⟩
    · exact hcl
    · intro C hC x
      by_cases hC0 : C = ∅
      · subst hC0; simp only [Function.update_self]; exact mul_nonneg hc (hnn ∅ hmem x)
      · rw [Function.update_of_ne hC0]; exact hnn C hC x
    · intro C hC
      by_cases hC0 : C = ∅
      · subst hC0
        intro x y _
        have hψ : ψ ∅ x = ψ ∅ y := hdep ∅ hmem (fun v hv => False.elim hv)
        simp [hψ]
      · rw [Function.update_of_ne hC0]; exact hdep C hC
    · funext x
      have h1 : Function.update ψ ∅ (fun x => c * ψ ∅ x) ∅ x = c * ψ ∅ x := by simp
      have h2 : ∀ C ∈ 𝒞.erase ∅,
          Function.update ψ ∅ (fun x => c * ψ ∅ x) C x = ψ C x := by
        intro C hC
        exact congrFun (Function.update_of_ne (Finset.mem_erase.mp hC).1 _ _) x
      have e1 := Finset.mul_prod_erase 𝒞 (fun C => ψ C x) hmem
      have e2 := Finset.mul_prod_erase 𝒞
        (fun C => Function.update ψ ∅ (fun x => c * ψ ∅ x) C x) hmem
      simp only [hp]
      rw [← e1, ← e2, h1]
      have hE : ∏ C ∈ 𝒞.erase ∅, ψ C x =
          ∏ C ∈ 𝒞.erase ∅, Function.update ψ ∅ (fun x => c * ψ ∅ x) C x :=
        Finset.prod_congr rfl fun C hC => (h2 C hC).symm
      rw [hE]; ring
  · refine ⟨insert ∅ 𝒞, Function.update ψ ∅ (fun _ => c), ?_, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact SimpleGraph.isClique_empty
      · exact hcl C hC'
    · intro C hC x
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · simp only [Function.update_self]; exact hc
      · have hne : C ≠ ∅ := fun h0 => hmem (h0 ▸ hC')
        rw [Function.update_of_ne hne]; exact hnn C hC' x
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · intro x y _; simp
      · have hne : C ≠ ∅ := fun h0 => hmem (h0 ▸ hC')
        rw [Function.update_of_ne hne]; exact hdep C hC'
    · funext x
      have hprod : ∏ C ∈ insert ∅ 𝒞, Function.update ψ ∅ (fun _ => c) C x =
          c * ∏ C ∈ 𝒞, ψ C x := by
        rw [Finset.prod_insert hmem, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun C hC => ?_
        have hne : C ≠ ∅ := fun h0 => hmem (h0 ▸ hC)
        simp [hne]
      simp only [hp, hprod]

/-- Grouping an arbitrary finite product of nonnegative local clique potentials over an index type
`J` (where multiple groundings may share the same support clique) into a canonical
`GibbsFactorization G`. -/
theorem gibbsFactorization_of_indexed_cliques
    {V α J : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Fintype J]
    {G : SimpleGraph V} (S : J → Set V) (ψ : J → (V → α) → ℝ)
    (hcl : ∀ j, G.IsClique (S j))
    (hnn : ∀ j x, 0 ≤ ψ j x)
    (hdep : ∀ j, DependsOn (ψ j) (S j)) :
    GibbsFactorization G (fun x => ∏ j : J, ψ j x) := by
  classical
  let 𝒞 : Finset (Set V) := Finset.univ.image S
  let Φ : Set V → (V → α) → ℝ := fun C x =>
    ∏ j ∈ Finset.univ.filter (fun j : J => S j = C), ψ j x
  refine ⟨𝒞, Φ, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
    exact hcl j
  · intro C _ x
    exact Finset.prod_nonneg fun j _ => hnn j x
  · intro C _ x y hxy
    dsimp only [Φ]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hSj : S j = C := (Finset.mem_filter.mp hj).2
    exact hdep j (hSj.symm ▸ hxy)
  · funext x
    dsimp only [𝒞, Φ]
    exact (Finset.prod_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem S (Finset.mem_univ j))
      (fun j => ψ j x)).symm

/-! ## Section 2: Exact Discharge of `MarkovLogicNetworkWanted.gibbsFactorization_probability` -/

/-- **Finite Relational Markov Logic Networks (Richardson–Domingos 2006, Definition 4.1;
exact discharge of `MarkovLogicNetworkWanted.gibbsFactorization_probability`):**
A finite family of first-order formulas `F : (i : I) → Formula (Fin (k i))` with real log-weights
`w : I → ℝ` over a finite nonempty named domain `C` defines a strictly positive normalized
log-linear probability distribution `p x = q x / Z` whose co-occurrence graph `G = groundGraph S`
admits an exact clique `GibbsFactorization G p`, with all 17 quantitative and structural properties
verified unconditionally. -/
theorem gibbsFactorization_probability
    {C R I : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype R] [DecidableEq R] [Fintype I]
    (arity : R → ℕ) (k : I → ℕ)
    (F : (i : I) → ((relationalLanguage arity).withConstants C).Formula (Fin (k i)))
    (_hfree : ∀ i, (F i).freeVarFinset = Finset.univ) (w : I → ℝ) :
    let J := Σ i : I, Fin (k i) → C
    let S : J → Finset (Atom C R arity) := fun j =>
      atomSupport arity (F j.1) j.2 Fin.elim0
    let f : J → (Atom C R arity → Bool) → ℕ := fun j => indicator arity (F j.1) j.2
    let n : I → (Atom C R arity → Bool) → ℕ := fun i x => ∑ v : Fin (k i) → C, f ⟨i, v⟩ x
    let ψ : J → (Atom C R arity → Bool) → ℝ := fun j x => Real.exp (w j.1 * f j x)
    let q : (Atom C R arity → Bool) → ℝ := fun x => Real.exp (∑ i, w i * n i x)
    let Z : ℝ := ∑ x : Atom C R arity → Bool, q x
    let p : (Atom C R arity → Bool) → ℝ := fun x => q x / Z
    let G := groundGraph S
    (Fintype.card (Atom C R arity) = ∑ r, Fintype.card C ^ arity r) ∧
    (Fintype.card (Atom C R arity → Bool) = 2 ^ Fintype.card (Atom C R arity)) ∧
    (∀ i, Fintype.card (Fin (k i) → C) = Fintype.card C ^ k i) ∧
    (∀ j x, f j x = 0 ∨ f j x = 1) ∧
    (∀ i x, n i x = (Finset.univ.filter fun v => indicator arity (F i) v x = 1).card) ∧
    (∀ j x, ψ j x = if f j x = 1 then Real.exp (w j.1) else 1) ∧
    (∀ i, (0 < w i → 1 < Real.exp (w i)) ∧ (w i < 0 → Real.exp (w i) < 1)) ∧
    (∀ x, q x = ∏ j : J, ψ j x) ∧
    0 < Z ∧ (∀ x, 0 < p x) ∧ (∑ x, p x = 1) ∧
    (∀ a b, G.Adj a b ↔ a ≠ b ∧ ∃ j : J, a ∈ S j ∧ b ∈ S j) ∧
    (∀ j, G.IsClique (S j : Set (Atom C R arity))) ∧
    (∀ j, DependsOn (f j) (S j : Set (Atom C R arity))) ∧
    (∀ j, DependsOn (ψ j) (S j : Set (Atom C R arity))) ∧
    (∀ x, p x = (1 / Z) * ∏ j : J, ψ j x) ∧
    GibbsFactorization G p := by
  classical
  dsimp only
  have h1 : Fintype.card (Atom C R arity) = ∑ r : R, Fintype.card C ^ arity r := by
    simp [Atom, Fintype.card_sigma, Fintype.card_fin]
  have h2 : Fintype.card (Atom C R arity → Bool) = 2 ^ Fintype.card (Atom C R arity) := by
    simp [Fintype.card_bool]
  have h3 : ∀ i, Fintype.card (Fin (k i) → C) = Fintype.card C ^ k i := by
    intro i; simp [Fintype.card_fin]
  have h4 : ∀ (j : Σ i : I, Fin (k i) → C) (x : Atom C R arity → Bool),
      indicator arity (F j.1) j.2 x = 0 ∨ indicator arity (F j.1) j.2 x = 1 := by
    intro j x
    unfold indicator
    split_ifs <;> simp
  have h5 : ∀ (i : I) (x : Atom C R arity → Bool),
      (∑ v : Fin (k i) → C, indicator arity (F i) v x) =
      (Finset.univ.filter fun v : Fin (k i) → C => indicator arity (F i) v x = 1).card := by
    intro i x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases h4 ⟨i, v⟩ x with h0 | h1'
    · simp [h0]
    · simp [h1']
  have h6 : ∀ (j : Σ i : I, Fin (k i) → C) (x : Atom C R arity → Bool),
      Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x)) =
      if indicator arity (F j.1) j.2 x = 1 then Real.exp (w j.1) else 1 := by
    intro j x
    rcases h4 j x with h0 | h1'
    · simp [h0]
    · simp [h1']
  have h7 : ∀ i : I, (0 < w i → 1 < Real.exp (w i)) ∧ (w i < 0 → Real.exp (w i) < 1) := by
    intro i
    exact ⟨fun hw => Real.one_lt_exp_iff.mpr hw, fun hw => Real.exp_lt_one_iff.mpr hw⟩
  have h8' : ∀ x : Atom C R arity → Bool,
      Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) =
      ∏ j : Σ i : I, Fin (k i) → C, Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x)) := by
    intro x
    rw [Fintype.prod_sigma]
    have hinner : ∀ i : I,
        ∏ v : Fin (k i) → C, Real.exp (w i * ↑(indicator arity (F i) v x)) =
        Real.exp (w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) := by
      intro i
      rw [← Real.exp_sum, Nat.cast_sum, Finset.mul_sum]
    simp_rw [hinner, ← Real.exp_sum]
  have h9 : 0 < ∑ x : Atom C R arity → Bool,
      Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) := by
    refine Finset.sum_pos (fun x _ => Real.exp_pos _) ?_
    exact ⟨fun _ => false, Finset.mem_univ _⟩
  have h10 : ∀ x : Atom C R arity → Bool,
      0 < Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) /
        ∑ y : Atom C R arity → Bool,
          Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y)) :=
    fun x => div_pos (Real.exp_pos _) h9
  have h11 : ∑ x : Atom C R arity → Bool,
      Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) /
        ∑ y : Atom C R arity → Bool,
          Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y)) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt h9)]
  have h12 : ∀ a b : Atom C R arity,
      (groundGraph (fun j : Σ i : I, Fin (k i) → C =>
        atomSupport arity (F j.1) j.2 Fin.elim0)).Adj a b ↔
      a ≠ b ∧ ∃ j : Σ i : I, Fin (k i) → C,
        a ∈ atomSupport arity (F j.1) j.2 Fin.elim0 ∧
        b ∈ atomSupport arity (F j.1) j.2 Fin.elim0 :=
    fun _ _ => Iff.rfl
  have h13 : ∀ j : Σ i : I, Fin (k i) → C,
      (groundGraph (fun j' : Σ i : I, Fin (k i) → C =>
        atomSupport arity (F j'.1) j'.2 Fin.elim0)).IsClique
        (atomSupport arity (F j.1) j.2 Fin.elim0 : Set (Atom C R arity)) :=
    fun j => groundGraph_isClique_support _ j
  have h14 : ∀ j : Σ i : I, Fin (k i) → C,
      DependsOn (indicator arity (F j.1) j.2)
        (atomSupport arity (F j.1) j.2 Fin.elim0 : Set (Atom C R arity)) :=
    fun j => indicator_dependsOn_atomSupport arity (F j.1) j.2
  have h15 : ∀ j : Σ i : I, Fin (k i) → C,
      DependsOn (fun x => Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x)))
        (atomSupport arity (F j.1) j.2 Fin.elim0 : Set (Atom C R arity)) := by
    intro j x y hxy
    have hind := h14 j hxy
    simp [hind]
  have h16 : ∀ x : Atom C R arity → Bool,
      Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) /
        ∑ y : Atom C R arity → Bool,
          Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y)) =
      (1 / ∑ y : Atom C R arity → Bool,
        Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y))) *
      ∏ j : Σ i : I, Fin (k i) → C, Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x)) := by
    intro x
    rw [← h8' x, one_div, inv_mul_eq_div]
  have h17 : GibbsFactorization
      (groundGraph (fun j : Σ i : I, Fin (k i) → C =>
        atomSupport arity (F j.1) j.2 Fin.elim0))
      (fun x => Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) /
        ∑ y : Atom C R arity → Bool,
          Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y))) := by
    have hprod : GibbsFactorization
        (groundGraph (fun j : Σ i : I, Fin (k i) → C =>
          atomSupport arity (F j.1) j.2 Fin.elim0))
        (fun x => ∏ j : Σ i : I, Fin (k i) → C,
          Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x))) :=
      gibbsFactorization_of_indexed_cliques
        (fun j : Σ i : I, Fin (k i) → C =>
          (atomSupport arity (F j.1) j.2 Fin.elim0 : Set (Atom C R arity)))
        (fun (j : Σ i : I, Fin (k i) → C) x =>
          Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x)))
        h13 (fun _ _ => le_of_lt (Real.exp_pos _)) h15
    have hscaled := gibbsFactorization_const_mul
      (c := 1 / ∑ y : Atom C R arity → Bool,
        Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y)))
      (div_nonneg zero_le_one (le_of_lt h9)) hprod
    have hfun : (fun x =>
        (1 / ∑ y : Atom C R arity → Bool,
          Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y))) *
        ∏ j : Σ i : I, Fin (k i) → C, Real.exp (w j.1 * ↑(indicator arity (F j.1) j.2 x))) =
        (fun x => Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v x)) /
          ∑ y : Atom C R arity → Bool,
            Real.exp (∑ i : I, w i * ↑(∑ v : Fin (k i) → C, indicator arity (F i) v y))) :=
      funext fun x => (h16 x).symm
    rwa [hfun] at hscaled
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-! ## Section 3: MLN Structure, Log-Odds, Zero-Weight Invariance & Hard-Constraint Limit -/

/-- A finite relational Markov Logic Network over domain `C`, relation vocabulary `R`, and
formula index set `I` with arities `arity : R → ℕ` and free-variable counts `k : I → ℕ`. -/
structure MarkovLogicNetwork (C R I : Type*) (arity : R → ℕ) (k : I → ℕ) where
  -- First-order formulas indexed by `I`.
  formulas : (i : I) → ((relationalLanguage arity).withConstants C).Formula (Fin (k i))
  -- Real log-weights for each formula.
  weights : I → ℝ

/-- Number of satisfied groundings `n_i(x)` of formula `i` in world `x`. -/
noncomputable def MarkovLogicNetwork.trueGroundings
    {C R I : Type*} [Fintype C] {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (i : I) (x : Atom C R arity → Bool) : ℕ :=
  ∑ v : Fin (k i) → C, indicator arity (M.formulas i) v x

/-- Unnormalized Gibbs weight `q_M(x) = exp(∑_i w_i * n_i(x))` of world `x`. -/
noncomputable def MarkovLogicNetwork.unnormWeight
    {C R I : Type*} [Fintype C] [Fintype I] {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (x : Atom C R arity → Bool) : ℝ :=
  Real.exp (∑ i : I, M.weights i * (M.trueGroundings i x : ℝ))

/-- Partition function `Z_M = ∑_x q_M(x)` of an MLN `M`. -/
noncomputable def MarkovLogicNetwork.partitionFn
    {C R I : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype I]
    {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) : ℝ :=
  ∑ x : Atom C R arity → Bool, M.unnormWeight x

/-- Normalized Gibbs probability `P_M(x) = q_M(x) / Z_M` of world `x`. -/
noncomputable def MarkovLogicNetwork.prob
    {C R I : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype I]
    {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (x : Atom C R arity → Bool) : ℝ :=
  M.unnormWeight x / M.partitionFn

/-- Positivity of the MLN partition function `0 < M.partitionFn`. -/
theorem MarkovLogicNetwork.partitionFn_pos
    {C R I : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype I]
    {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) :
    0 < M.partitionFn := by
  refine Finset.sum_pos (fun x _ => Real.exp_pos _) ?_
  exact ⟨fun _ => false, Finset.mem_univ _⟩

/-- **Log-Odds Identity (Richardson & Domingos 2006, §4.1):**
The probability ratio between any two Boolean worlds `x` and `y` under an MLN `M` equals
`exp(∑_i w_i * (n_i(x) - n_i(y)))`, independent of the partition function `Z_M`. -/
theorem mln_prob_ratio_eq_exp_diff
    {C R I : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype I]
    {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (x y : Atom C R arity → Bool) :
    M.prob x / M.prob y =
      Real.exp (∑ i : I, M.weights i *
        ((M.trueGroundings i x : ℝ) - (M.trueGroundings i y : ℝ))) := by
  have hZ : M.partitionFn ≠ 0 := ne_of_gt M.partitionFn_pos
  unfold MarkovLogicNetwork.prob MarkovLogicNetwork.unnormWeight
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Zero-Weight Deletion:** any formula assigned weight `0` contributes factor `1` to every
grounding and has zero effect on the unnormalized weight of every world. -/
theorem mln_zero_weight_invariance
    {C R I : Type*} [Fintype C] [Fintype I] [DecidableEq I] {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (i₀ : I) (hw : M.weights i₀ = 0)
    (x : Atom C R arity → Bool) :
    M.unnormWeight x =
      Real.exp (∑ i ∈ Finset.univ.erase i₀, M.weights i * (M.trueGroundings i x : ℝ)) := by
  unfold MarkovLogicNetwork.unnormWeight
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun i => M.weights i * (M.trueGroundings i x : ℝ)) (Finset.mem_univ i₀), hw, zero_mul,
    zero_add]

/-- **Quantitative Hard-Constraint Limit (Richardson & Domingos 2006, Prop. 4.2):**
Adding a hard-constraint formula `φ` with penalty weight `β > 0` to a uniform (zero-weight) base
MLN suppresses every world `x` with fewer satisfied groundings of `φ` than a world `y`
(`n_φ(x) + d ≤ n_φ(y)`) by at least `exp(-β * d)`. -/
theorem mln_hard_limit_prob_le_exp_neg
    {C R : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    {arity : R → ℕ} {m : ℕ}
    (φ : ((relationalLanguage arity).withConstants C).Formula (Fin m))
    (β : ℝ) (hβ : 0 ≤ β)
    (x y : Atom C R arity → Bool) (d : ℕ)
    (hd : ∑ v : Fin m → C, indicator arity φ v x + d ≤
          ∑ v : Fin m → C, indicator arity φ v y) :
    let M : MarkovLogicNetwork C R Unit arity (fun _ => m) :=
      { formulas := fun _ => φ, weights := fun _ => β }
    M.prob x ≤ Real.exp (-(β * (d : ℝ))) := by
  intro M
  have hy_le_Z : M.unnormWeight y ≤ M.partitionFn := by
    unfold MarkovLogicNetwork.partitionFn
    exact Finset.single_le_sum (f := fun z => M.unnormWeight z)
      (fun z _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ y)
  have hprob_le : M.prob x ≤ M.unnormWeight x / M.unnormWeight y := by
    unfold MarkovLogicNetwork.prob
    exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (Real.exp_pos _) hy_le_Z
  have hratio : M.unnormWeight x / M.unnormWeight y =
      Real.exp (β * ((M.trueGroundings () x : ℝ) - (M.trueGroundings () y : ℝ))) := by
    unfold MarkovLogicNetwork.unnormWeight
    rw [← Real.exp_sub]
    dsimp only [M]
    simp [mul_sub]
  have hdiff : (M.trueGroundings () x : ℝ) - (M.trueGroundings () y : ℝ) ≤ -(d : ℝ) := by
    have hdR : (M.trueGroundings () x : ℝ) + (d : ℝ) ≤ (M.trueGroundings () y : ℝ) := by
      exact_mod_cast hd
    linarith
  have hexp_le : Real.exp (β * ((M.trueGroundings () x : ℝ) - (M.trueGroundings () y : ℝ))) ≤
      Real.exp (-(β * (d : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hdiff hβ
    linarith
  exact le_trans hprob_le (hratio ▸ hexp_le)

/-! ## Section 4: Symmetric WFOMC, Domain Permutation Invariance & Exact MLN-to-WFOMC Reduction -/

/-- Symmetric per-predicate weight assignment `(wPos, wNeg)` assigning a positive weight `wPos r`
and negative weight `wNeg r` to every ground atom of predicate `r : R`, independently of domain
elements. -/
structure SymWeight (R α : Type*) where
  -- Weight contributed by each true ground atom of relation `r`.
  wPos : R → α
  -- Weight contributed by each false ground atom of relation `r`.
  wNeg : R → α

/-- Weight of a Boolean world `x` under symmetric per-predicate weights `W`:
`∏_{a : Atom} (if x a then W.wPos a.1 else W.wNeg a.1)`. -/
def worldWeight {C R α : Type*} [Fintype C] [Fintype R] [CommSemiring α]
    (arity : R → ℕ) (W : SymWeight R α) (x : Atom C R arity → Bool) : α :=
  ∏ a : Atom C R arity, if x a then W.wPos a.1 else W.wNeg a.1

/-- Symmetric Weighted First-Order Model Count (`WFOMC`) of a world predicate `Φ` over finite domain
`C`, vocabulary `R`, and symmetric weight function `W`. -/
def wfomc {C R α : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    [CommSemiring α]
    (arity : R → ℕ) (Φ : (Atom C R arity → Bool) → Prop) [DecidablePred Φ]
    (W : SymWeight R α) : α :=
  ∑ x : Atom C R arity → Bool, if Φ x then worldWeight arity W x else 0

/-- Action of a domain bijection `π : C ≃ C` on ground atoms `Atom C R arity`. -/
def atomPermEquiv {C R : Type*} (arity : R → ℕ) (π : C ≃ C) :
    Atom C R arity ≃ Atom C R arity where
  toFun a := ⟨a.1, fun j => π (a.2 j)⟩
  invFun a := ⟨a.1, fun j => π.symm (a.2 j)⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

/-- Induced action of a domain bijection `π : C ≃ C` on Boolean worlds `Atom C R arity → Bool`. -/
def worldPermEquiv {C R : Type*} (arity : R → ℕ) (π : C ≃ C) :
    (Atom C R arity → Bool) ≃ (Atom C R arity → Bool) where
  toFun x a := x ((atomPermEquiv arity π).symm a)
  invFun x a := x (atomPermEquiv arity π a)
  left_inv x := by funext a; simp
  right_inv x := by funext a; simp

/-- **World Weight Permutation Invariance:** under symmetric weights `W`, relabeling the domain by
any bijection `π : C ≃ C` leaves `worldWeight` strictly unchanged. -/
theorem worldWeight_permAction {C R α : Type*} [Fintype C] [Fintype R] [CommSemiring α]
    (arity : R → ℕ) (W : SymWeight R α) (π : C ≃ C) (x : Atom C R arity → Bool) :
    worldWeight arity W (worldPermEquiv arity π x) = worldWeight arity W x := by
  unfold worldWeight
  refine Fintype.prod_equiv (atomPermEquiv arity π).symm _ _ fun a => ?_
  rfl

/-- **Domain Symmetry of Symmetric WFOMC (Beame–Van den Broeck–Gribkoff–Suciu 2015, §2):**
If a property `Φ` of worlds is invariant under a domain bijection `π : C ≃ C` (which holds for
every isomorphism-invariant first-order sentence without constants), then `wfomc` on `Φ` equals
`wfomc` on the permuted worlds; moreover, any two domains of the same cardinality (`C₁ ≃ C₂`)
yield identically equal symmetric WFOMCs. -/
theorem wfomc_domain_equiv_invariant
    {C₁ C₂ R α : Type*} [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    [Fintype R] [DecidableEq R] [CommSemiring α]
    (arity : R → ℕ) (e : C₁ ≃ C₂)
    (Φ₁ : (Atom C₁ R arity → Bool) → Prop) [DecidablePred Φ₁]
    (Φ₂ : (Atom C₂ R arity → Bool) → Prop) [DecidablePred Φ₂]
    (W : SymWeight R α)
    (hΦ : ∀ x : Atom C₁ R arity → Bool,
      Φ₁ x ↔ Φ₂ (fun a => x ⟨a.1, fun j => e.symm (a.2 j)⟩)) :
    wfomc arity Φ₁ W = wfomc arity Φ₂ W := by
  let atomE : Atom C₁ R arity ≃ Atom C₂ R arity :=
    { toFun := fun a => ⟨a.1, fun j => e (a.2 j)⟩
      invFun := fun a => ⟨a.1, fun j => e.symm (a.2 j)⟩
      left_inv := fun a => by cases a; simp
      right_inv := fun a => by cases a; simp }
  let worldE : (Atom C₁ R arity → Bool) ≃ (Atom C₂ R arity → Bool) :=
    { toFun := fun x a => x (atomE.symm a)
      invFun := fun y a => y (atomE a)
      left_inv := fun x => by funext a; simp
      right_inv := fun y => by funext a; simp }
  unfold wfomc
  refine Fintype.sum_equiv worldE _ _ fun x => ?_
  have hiff : Φ₁ x ↔ Φ₂ (worldE x) := hΦ x
  by_cases hx : Φ₁ x
  · have hy : Φ₂ (worldE x) := hiff.mp hx
    simp only [hx, hy, ↓reduceIte]
    unfold worldWeight
    refine Fintype.prod_equiv atomE _ _ fun a => ?_
    simp [worldE, atomE]
  · have hy : ¬ Φ₂ (worldE x) := fun h => hx (hiff.mpr h)
    simp only [hx, hy, ↓reduceIte]

/-- Extended arity function for the Tseitin / auxiliary-predicate MLN-to-WFOMC reduction:
keeps original predicates `Sum.inl r` at `arity r` and adds one auxiliary predicate `Sum.inr i`
of arity `k i` per MLN formula `i : I`. -/
def mlnAuxArity {R I : Type*} (arity : R → ℕ) (k : I → ℕ) : R ⊕ I → ℕ
  | Sum.inl r => arity r
  | Sum.inr i => k i

/-- Symmetric weights for the MLN-to-WFOMC reduction: original predicates have neutral weights
`(1, 1)` while each auxiliary predicate `Sum.inr i` has `wPos = exp(w_i)` and `wNeg = 1`. -/
noncomputable def mlnAuxWeights {C R I : Type*} {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) : SymWeight (R ⊕ I) ℝ where
  wPos
    | Sum.inl _ => 1
    | Sum.inr i => Real.exp (M.weights i)
  wNeg
    | Sum.inl _ => 1
    | Sum.inr _ => 1

/-- Project an extended world over `R ⊕ I` back to its base world over `R`. -/
def restrictAuxWorld {C R I : Type*} {arity : R → ℕ} {k : I → ℕ}
    (y : Atom C (R ⊕ I) (mlnAuxArity arity k) → Bool) : Atom C R arity → Bool :=
  fun a => y ⟨Sum.inl a.1, a.2⟩

/-- Hard equivalence constraint `∀ i v, A_i(v) ↔ F_i(v)` defining the auxiliary predicates in the
MLN-to-WFOMC reduction. -/
def mlnAuxEquivProp {C R I : Type*} {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k)
    (y : Atom C (R ⊕ I) (mlnAuxArity arity k) → Bool) : Prop :=
  ∀ (i : I) (v : Fin (k i) → C),
    y ⟨Sum.inr i, v⟩ = decide (indicator arity (M.formulas i) v (restrictAuxWorld y) = 1)

/-- Canonical extension of a base world `x` to the unique extended world satisfying
`mlnAuxEquivProp M`. -/
noncomputable def extendBaseWorld {C R I : Type*} {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (x : Atom C R arity → Bool) :
    Atom C (R ⊕ I) (mlnAuxArity arity k) → Bool
  | ⟨Sum.inl r, args⟩ => x ⟨r, args⟩
  | ⟨Sum.inr i, args⟩ => decide (indicator arity (M.formulas i) args x = 1)

/-- The canonical extension `extendBaseWorld M x` satisfies `mlnAuxEquivProp M`. -/
theorem extendBaseWorld_satisfies {C R I : Type*} {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (x : Atom C R arity → Bool) :
    mlnAuxEquivProp M (extendBaseWorld M x) := by
  intro i v
  rfl

/-- Any extended world satisfying `mlnAuxEquivProp M` equals `extendBaseWorld M (restrictAuxWorld y)`. -/
theorem eq_extendBaseWorld_of_auxEquiv {C R I : Type*} {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k)
    (y : Atom C (R ⊕ I) (mlnAuxArity arity k) → Bool)
    (hy : mlnAuxEquivProp M y) :
    y = extendBaseWorld M (restrictAuxWorld y) := by
  funext a
  rcases a with ⟨r | i, args⟩
  · rfl
  · exact hy i args

/-- The extended-world weight of `extendBaseWorld M x` equals the MLN unnormalized Gibbs weight
`M.unnormWeight x`. -/
theorem worldWeight_extendBaseWorld_eq_unnormWeight
    {C R I : Type*} [Fintype C] [Fintype R] [Fintype I] {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) (x : Atom C R arity → Bool) :
    worldWeight (mlnAuxArity arity k) (mlnAuxWeights M) (extendBaseWorld M x) =
      M.unnormWeight x := by
  unfold worldWeight
  rw [Fintype.prod_sigma, Fintype.prod_sum_type]
  have hleft : ∏ r : R, ∏ args : Fin (mlnAuxArity arity k (Sum.inl r)) → C,
      (if extendBaseWorld M x ⟨Sum.inl r, args⟩ then (mlnAuxWeights M).wPos (Sum.inl r)
        else (mlnAuxWeights M).wNeg (Sum.inl r)) = 1 := by
    refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun args _ => ?_
    simp [mlnAuxWeights]
  rw [hleft, one_mul]
  unfold MarkovLogicNetwork.unnormWeight MarkovLogicNetwork.trueGroundings
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only [extendBaseWorld, mlnAuxWeights, mlnAuxArity]
  have hind : indicator arity (M.formulas i) v x = 0 ∨ indicator arity (M.formulas i) v x = 1 := by
    unfold indicator
    split_ifs <;> simp
  rcases hind with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Exact MLN-to-WFOMC Partition-Function Equivalence (Beame–Van den Broeck–Gribkoff–Suciu 2015,
§2; Kuželka 2021, §2.4.1; Van den Broeck & Davis 2012):**
The partition function `M.partitionFn` of any finite relational Markov Logic Network `M` equals
identically the symmetric `WFOMC` of the auxiliary-predicate equivalence theory `mlnAuxEquivProp M`
under `mlnAuxWeights M`. -/
theorem mlnPartitionFn_eq_wfomc_aux
    {C R I : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] {arity : R → ℕ} {k : I → ℕ}
    (M : MarkovLogicNetwork C R I arity k) :
    letI : DecidablePred (mlnAuxEquivProp M) := Classical.decPred _
    M.partitionFn = wfomc (mlnAuxArity arity k) (mlnAuxEquivProp M) (mlnAuxWeights M) := by
  classical
  unfold MarkovLogicNetwork.partitionFn wfomc
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => extendBaseWorld M x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendBaseWorld_satisfies M x⟩
  · intro x₁ _ x₂ _ heq
    funext a
    exact congrFun heq ⟨Sum.inl a.1, a.2⟩
  · intro y hy
    have hsat : mlnAuxEquivProp M y := (Finset.mem_filter.mp hy).2
    exact ⟨restrictAuxWorld y, Finset.mem_univ _, (eq_extendBaseWorld_of_auxEquiv M y hsat).symm⟩
  · intro x _
    exact (worldWeight_extendBaseWorld_eq_unnormWeight M x).symm

end PNP.RD06MLNGroundingGibbsCore
