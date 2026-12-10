/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialMatchingWidthCore
import PNP.PigeonholeTreeResolution
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Positivity

/-!
# Solution Counting Decision Trees (`SCDT`) & Positive `2`-CNF Solution-Reduction Bound

Formalizes Appendix A (`Definition 5`, `Definition 6`, `Claim 3`, `Claim 4`, `Lemmas 9–17`, and
`Theorem 6`) and Section 3 (`Theorem 4`) of Igor Razgon, *Partial matching width and its
application to lower bounds for branching programs*, arXiv:1709.08890v2 (`2017-09-27`,
`https://arxiv.org/abs/1709.08890`, `https://doi.org/10.48550/arXiv.1709.08890`), completely over
exact rationals `ℚ` with zero real-analysis dependencies:

1. **Positive `2`-CNF `ϕ(G)`, Partial Assignments, & Projection (`Claim 3`, `Section 1`):**
   - `phiCNF G` (`[⟨e.1, true⟩, ⟨e.2, true⟩]` over `G.edgePairs`), `phiSet G`, `phiSatSet G A`,
     and `phiRestrict G U` (`ϕ(G) ← U`).
   - `forcedToOne G A x`, `Nu G A x` (`N^u(x)`), and `claim3_proj_card_le` via exact fiber
     counting (`|phiSatSet G A| ≤ |Proj| * 2 ^ |V_rem|`).
2. **`Claim 4`, `Lemma 10`, & `Lemma 11` (`Section 2`):**
   - `claim4_proj_subset_card_le`, `lemma10_counts` (`|F_u| ≤ 2 ^ (|N^u(x)| + 1) * |F_u|_{¬x}|`
     and `|F_u| ≤ 2 * |F_u|_x|`), and exact rational edge-weight bounds (`lemma11_weights`).
3. **Solution Counting Decision Trees (`Def 5–6`, `Lemma 9`, `Lemmas 12–17`, `Theorem 6`):**
   - Inductive `SCDTree G A`, `SCDTPath`, `lemma9_path_weight` (`weight(P) = 1 / |F_u|`), exact
     leaf-assignment bijection `weightPu_eq_card_div`, `Lemmas 12–17` (including the explicit
     `A y = none` premise in `Lemma 14` and corrected `c_{|N^u(y)|}` subscript), and
     `theorem6_scdt_weight_le_alphaU` (`weight(P_u(S)) ≤ α_u(S)`).
4. **`G^2`-Independent Greedy Set & `Theorem 4` (`Section 4`):**
   - Pure-`ℚ` Bernoulli bound `one_sub_inv_pow_le_half` (`(1 - 1 / m) ^ m ≤ 1 / 2` for `m ≥ 2`),
     greedy `G^2`-independent extraction `greedyG2Indep` of size `|S| ≥ |U| / (d^2 + 1)` (fixing
     the `G^2`-vs-`G` independence oversight), and `theorem4_solution_counting_bound`:
     `(phiRestrict G U).card * 2 ^ (U.card / scdtBoundDivisor d) ≤ (phiSet G).card` with
     `scdtBoundDivisor d = (d ^ 2 + 1) * 2 ^ (2 * d + 1)`.
-/

set_option autoImplicit false

namespace PNP.SolutionCountingDecisionTreeCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.PartialMatchingWidthCore

/-! ## Section 1: Positive `2`-CNF `ϕ(G)`, Partial Assignments, & `Claim 3` -/

/-- Partial Boolean assignment mapping variables in `Fin n` to `Option Bool`. -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- Empty partial assignment assigning no variables. -/
def emptyPA (n : Nat) : PartialAssign n := fun _ => none

/-- Extend a partial assignment `A` at variable `x` with Boolean value `b`. -/
def setPA {n : Nat} (A : PartialAssign n) (x : Fin n) (b : Bool) : PartialAssign n :=
  fun v => if v = x then some b else A v

/-- Partial assignment `B` refines `A` (`A ⊆ B`) when `B` agrees with every variable assigned by `A`. -/
def ExtendsPA {n : Nat} (B A : PartialAssign n) : Prop :=
  ∀ v : Fin n, ∀ b : Bool, A v = some b → B v = some b

/-- Reflexivity of partial-assignment refinement. -/
theorem ExtendsPA.refl {n : Nat} (A : PartialAssign n) : ExtendsPA A A := fun _ _ h => h

/-- `setPA A x b` refines `A` whenever `A x = none`. -/
theorem extendsPA_setPA {n : Nat} {A : PartialAssign n} {x : Fin n} (hx : A x = none) (b : Bool) :
    ExtendsPA (setPA A x b) A := by
  intro v c hvc
  by_cases hv : v = x
  · subst hv; rw [hx] at hvc; cases hvc
  · simp [setPA, hv, hvc]

/-- Boolean check that total assignment `a : Assignment n` extends partial assignment `A`. -/
def extendsBool {n : Nat} (a : Assignment n) (A : PartialAssign n) : Bool :=
  (List.finRange n).all fun v =>
    match A v with
    | none => true
    | some b => a v == b

/-- Characterization of `extendsBool a A = true`. -/
theorem extendsBool_eq_true_iff {n : Nat} {a : Assignment n} {A : PartialAssign n} :
    extendsBool a A = true ↔ ∀ v : Fin n, ∀ b : Bool, A v = some b → a v = b := by
  simp only [extendsBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h v b hvb
    have hv := h v
    rw [hvb] at hv
    exact beq_iff_eq.mp hv
  · intro h v
    cases hAv : A v with
    | none => rfl
    | some b => exact beq_iff_eq.mpr (h v b hAv)

/-- Extending `A` under `setPA A x b` matches extending `A` and assigning `a x = b`. -/
theorem extendsBool_setPA_iff {n : Nat} {a : Assignment n} {A : PartialAssign n}
    {x : Fin n} (hx : A x = none) (b : Bool) :
    extendsBool a (setPA A x b) = true ↔ extendsBool a A = true ∧ a x = b := by
  rw [extendsBool_eq_true_iff, extendsBool_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun v c hvc => h v c ?_, h x b (by simp [setPA])⟩
    by_cases hv : v = x
    · subst hv; rw [hx] at hvc; cases hvc
    · simp [setPA, hv, hvc]
  · rintro ⟨hA, hax⟩ v c hvc
    by_cases hv : v = x
    · subst hv; simp only [setPA, ↓reduceIte, Option.some.injEq] at hvc; exact hvc ▸ hax
    · simp only [setPA, hv, ↓reduceIte] at hvc; exact hA v c hvc

/-- Positive `2`-CNF `ϕ(G)` having clause `(u ∨ v)` for every edge `{u, v}` of `G`. -/
def phiCNF (G : SGraph) : CNF G.numV :=
  G.edgePairs.map fun e => [⟨e.1, true⟩, ⟨e.2, true⟩]

/-- A total assignment `a` satisfies `phiCNF G` iff every edge `{u, v}` of `G` has `a u = true ∨ a v = true`. -/
theorem phiCNF_eval_eq_true_iff (G : SGraph) (a : Assignment G.numV) :
    (phiCNF G).eval a = true ↔ ∀ u v : Fin G.numV, G.adj u v = true → a u = true ∨ a v = true := by
  rw [CNF.eval_eq_true_iff]
  simp only [phiCNF, List.mem_map, SGraph.mem_edgePairs_iff, Clause.eval_eq_true_iff]
  constructor
  · intro h u v hadj
    have hne : u ≠ v := fun heq => by subst heq; rw [G.loopless] at hadj; cases hadj
    rcases Nat.lt_trichotomy u.1 v.1 with hlt | heq | hlt
    · obtain ⟨l, hl, hla⟩ := h _ ⟨(u, v), ⟨hlt, hadj⟩, rfl⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inl (by simpa [Lit.eval] using hla)
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inr (by simpa [Lit.eval] using hla)
        · cases hl
    · exact False.elim (hne (Fin.ext heq))
    · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      obtain ⟨l, hl, hla⟩ := h _ ⟨(v, u), ⟨hlt, hadj'⟩, rfl⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr (by simpa [Lit.eval] using hla)
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (by simpa [Lit.eval] using hla)
        · cases hl
  · intro h c ⟨e, ⟨_, hadj⟩, hc⟩
    subst hc
    rcases h e.1 e.2 hadj with h1 | h2
    · exact ⟨⟨e.1, true⟩, by simp, by simp [Lit.eval, h1]⟩
    · exact ⟨⟨e.2, true⟩, by simp, by simp [Lit.eval, h2]⟩

/-- Set of all satisfying assignments of `ϕ(G)`. -/
def phiSet (G : SGraph) : Finset (Assignment G.numV) :=
  Finset.univ.filter fun a => (phiCNF G).eval a

/-- Set of satisfying assignments of `ϕ(G)|_A` (satisfying extensions of partial assignment `A`). -/
def phiSatSet (G : SGraph) (A : PartialAssign G.numV) : Finset (Assignment G.numV) :=
  (phiSet G).filter fun a => extendsBool a A

/-- Set of satisfying assignments of `ϕ(G) ← U` forcing every vertex `u ∈ U` to `true`. -/
def phiRestrict (G : SGraph) (U : Finset (Fin G.numV)) : Finset (Assignment G.numV) :=
  (phiSet G).filter fun a => decide (∀ u ∈ U, a u = true)

/-- Membership characterization for `phiSatSet G A`. -/
theorem mem_phiSatSet_iff {G : SGraph} {A : PartialAssign G.numV} {a : Assignment G.numV} :
    a ∈ phiSatSet G A ↔
      (∀ u v : Fin G.numV, G.adj u v = true → a u = true ∨ a v = true) ∧
      (∀ v : Fin G.numV, ∀ b : Bool, A v = some b → a v = b) := by
  simp only [phiSatSet, phiSet, Finset.mem_filter, Finset.mem_univ, true_and,
    phiCNF_eval_eq_true_iff, extendsBool_eq_true_iff]

/-- At the empty partial assignment, `phiSatSet G (emptyPA G.numV) = phiSet G`. -/
theorem phiSatSet_emptyPA (G : SGraph) : phiSatSet G (emptyPA G.numV) = phiSet G := by
  ext a
  simp [phiSatSet, extendsBool_eq_true_iff, emptyPA]

/-- The all-`true` assignment always satisfies `ϕ(G)`, so `0 < (phiSet G).card`. -/
theorem phiSet_card_pos (G : SGraph) : 0 < (phiSet G).card := by
  refine Finset.card_pos.mpr ⟨fun _ => true, ?_⟩
  simp [phiSet, phiCNF_eval_eq_true_iff]

/-- Every `phiRestrict G U` at empty root assignment matches `phiSatSet` filtered by `∀ u ∈ U, a u = true`. -/
theorem phiRestrict_eq_phiSatSet_filter (G : SGraph) (U : Finset (Fin G.numV)) :
    phiRestrict G U =
      (phiSatSet G (emptyPA G.numV)).filter
        (fun a => decide (∀ s ∈ U, emptyPA G.numV s = none ∧ a s = true)) := by
  ext a
  simp [phiRestrict, phiSatSet_emptyPA, emptyPA]

/-- Splitting `phiSatSet G A` on an unassigned variable `x` decomposes its cardinality cleanly. -/
theorem phiSatSet_card_split {G : SGraph} {A : PartialAssign G.numV}
    {x : Fin G.numV} (hx : A x = none) :
    (phiSatSet G A).card =
      (phiSatSet G (setPA A x true)).card + (phiSatSet G (setPA A x false)).card := by
  have huni : phiSatSet G A = phiSatSet G (setPA A x true) ∪ phiSatSet G (setPA A x false) := by
    ext a
    simp only [phiSatSet, Finset.mem_union, Finset.mem_filter]
    rw [extendsBool_setPA_iff hx true, extendsBool_setPA_iff hx false]
    cases a x <;> tauto
  have hdisj : Disjoint (phiSatSet G (setPA A x true)) (phiSatSet G (setPA A x false)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have hm1 := (mem_phiSatSet_iff.mp h1).2 x true (by simp [setPA])
    have hm2 := (mem_phiSatSet_iff.mp h2).2 x false (by simp [setPA])
    rw [hm1] at hm2; cases hm2
  rw [huni, Finset.card_union_of_disjoint hdisj]

/-- Flipping `x` to `true` embeds `phiSatSet G (setPA A x false)` injectively into
`phiSatSet G (setPA A x true)` (monotonicity of positive `2`-CNF). -/
theorem phiSatSet_neg_card_le_pos {G : SGraph} {A : PartialAssign G.numV}
    {x : Fin G.numV} (hx : A x = none) :
    (phiSatSet G (setPA A x false)).card ≤ (phiSatSet G (setPA A x true)).card := by
  let flip : Assignment G.numV → Assignment G.numV := fun a v => if v = x then true else a v
  have himg : (phiSatSet G (setPA A x false)).image flip ⊆ phiSatSet G (setPA A x true) := by
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨hsat, hext⟩ := mem_phiSatSet_iff.mp ha
    refine mem_phiSatSet_iff.mpr ⟨?_, ?_⟩
    · intro u v hadj
      rcases hsat u v hadj with h | h
      · by_cases hu : u = x
        · left; simp [flip, hu]
        · left; simp [flip, hu, h]
      · by_cases hv : v = x
        · right; simp [flip, hv]
        · right; simp [flip, hv, h]
    · intro v b hvb
      by_cases hv : v = x
      · subst hv
        simp only [setPA, ↓reduceIte, Option.some.injEq] at hvb
        subst hvb; simp [flip]
      · simp only [setPA, hv, ↓reduceIte] at hvb
        have hv' := hext v b (by simp [setPA, hv, hvb])
        simp [flip, hv, hv']
  have hinj : Set.InjOn flip (phiSatSet G (setPA A x false)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    funext v
    by_cases hv : v = x
    · subst hv
      have h1 := (mem_phiSatSet_iff.mp ha₁).2 v false (by simp [setPA])
      have h2 := (mem_phiSatSet_iff.mp ha₂).2 v false (by simp [setPA])
      exact h1.trans h2.symm
    · have := congrFun heq v
      simpa [flip, hv] using this
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card himg

/-- Consequently, whenever `A x = none`, `|phiSatSet G A| ≤ 2 * |phiSatSet G (setPA A x true)|`. -/
theorem phiSatSet_card_le_two_mul_pos {G : SGraph} {A : PartialAssign G.numV}
    {x : Fin G.numV} (hx : A x = none) :
    (phiSatSet G A).card ≤ 2 * (phiSatSet G (setPA A x true)).card := by
  have hsp := phiSatSet_card_split (G := G) hx
  have hle := phiSatSet_neg_card_le_pos (G := G) hx
  omega

/-- Whenever every variable in `Fin G.numV` is assigned by `A` and `0 < |phiSatSet G A|`, the
cardinality of `phiSatSet G A` is exactly `1`. -/
theorem phiSatSet_card_eq_one_of_allAssigned {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) (hfull : ∀ v : Fin G.numV, (A v).isSome = true) :
    (phiSatSet G A).card = 1 := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hsat
  have hsub : phiSatSet G A ⊆ {a₀} := by
    intro a ha
    rw [Finset.mem_singleton]
    funext v
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hfull v)
    have h1 := (mem_phiSatSet_iff.mp ha).2 v b hb
    have h2 := (mem_phiSatSet_iff.mp ha₀).2 v b hb
    exact h1.trans h2.symm
  have hle : (phiSatSet G A).card ≤ 1 := by simpa using Finset.card_le_card hsub
  omega

/-- Variable `x` is forced to `1` by partial assignment `A` when `A x = none` and some neighbor `z`
of `x` is assigned `false` by `A`. -/
def forcedToOne (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) : Prop :=
  A x = none ∧ ∃ z : Fin G.numV, G.adj x z = true ∧ A z = some false

/-- Decidable Boolean test for `forcedToOne G A x`. -/
def forcedToOneB (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) : Bool :=
  (A x).isNone && (List.finRange G.numV).any fun z => G.adj x z && (A z == some false)

/-- Equivalence between `forcedToOneB G A x = true` and `forcedToOne G A x`. -/
theorem forcedToOneB_eq_true_iff {G : SGraph} {A : PartialAssign G.numV} {x : Fin G.numV} :
    forcedToOneB G A x = true ↔ forcedToOne G A x := by
  simp only [forcedToOneB, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true,
    List.mem_finRange, true_and, beq_iff_eq, forcedToOne]

/-- For satisfiable `A` with `A x = none`, `forcedToOne G A x` holds iff `phiSatSet G (setPA A x false)`
is empty. -/
theorem forcedToOne_iff_neg_card_eq_zero {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none) :
    forcedToOne G A x ↔ (phiSatSet G (setPA A x false)).card = 0 := by
  constructor
  · rintro ⟨_, z, hadj, hz⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp ha
    have hzx : z ≠ x := fun h => by subst h; rw [hx] at hz; cases hz
    have hax : a x = false := hext x false (by simp [setPA])
    have haz : a z = false := hext z false (by simp [setPA, hzx, hz])
    rcases hsa x z hadj with h | h
    · rw [hax] at h; cases h
    · rw [haz] at h; cases h
  · intro hzero
    by_contra hnf
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hsat
    obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp ha
    let a' : Assignment G.numV := fun v =>
      if v = x then false else if G.adj x v && (A v).isNone then true else a v
    have hmem : a' ∈ phiSatSet G (setPA A x false) := by
      refine mem_phiSatSet_iff.mpr ⟨?_, ?_⟩
      · intro u v hadj
        by_cases hu : u = x
        · subst hu
          right
          have hne : v ≠ u := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
          cases hAv : A v with
          | none => simp [a', hne, hadj, hAv]
          | some b =>
              cases b with
              | true =>
                  have hav := hext v true hAv
                  simp [a', hne, hAv, hav]
              | false => exact False.elim (hnf ⟨hx, v, hadj, hAv⟩)
        · by_cases hv : v = x
          · subst hv
            have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
            left
            have hne : u ≠ v := hu
            cases hAu : A u with
            | none => simp [a', hne, hadj', hAu]
            | some b =>
                cases b with
                | true =>
                    have hau := hext u true hAu
                    simp [a', hne, hAu, hau]
                | false => exact False.elim (hnf ⟨hx, u, hadj', hAu⟩)
          · have a_mono : ∀ w, w ≠ x → a w = true → a' w = true := by
              intro w hwx haw
              simp only [a', hwx, ↓reduceIte]
              split_ifs <;> simp [haw]
            rcases hsa u v hadj with h | h
            · exact Or.inl (a_mono u hu h)
            · exact Or.inr (a_mono v hv h)
      · intro v b hvb
        by_cases hv : v = x
        · subst hv
          simp only [setPA, ↓reduceIte, Option.some.injEq] at hvb
          subst hvb; simp [a']
        · simp only [setPA, hv, ↓reduceIte] at hvb
          have hav := hext v b hvb
          simp [a', hv, hvb, hav]
    have hpos : 0 < (phiSatSet G (setPA A x false)).card := Finset.card_pos.mpr ⟨a', hmem⟩
    omega

/-- Neighbor set `N^u(x)` of `x` consisting of neighbors `y` of `x` that are neither assigned nor
forced to `1` by partial assignment `A`. -/
def Nu (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) : Finset (Fin G.numV) :=
  (G.neighbors x).filter fun y => (A y).isNone && !(forcedToOneB G A y)

/-- Membership characterization for `Nu G A x`. -/
theorem mem_Nu_iff {G : SGraph} {A : PartialAssign G.numV} {x y : Fin G.numV} :
    y ∈ Nu G A x ↔ G.adj x y = true ∧ A y = none ∧ ¬ forcedToOne G A y := by
  simp only [Nu, Finset.mem_filter, SGraph.mem_neighbors, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨hadj, hy, hnf⟩
    exact ⟨hadj, hy, fun h => by rw [forcedToOneB_eq_true_iff.mpr h] at hnf; cases hnf⟩
  · rintro ⟨hadj, hy, hnf⟩
    refine ⟨hadj, hy, ?_⟩
    cases hb : forcedToOneB G A y with
    | false => rfl
    | true => exact False.elim (hnf (forcedToOneB_eq_true_iff.mp hb))

/-- `Nu` shrinks monotonically under partial-assignment refinement `ExtendsPA B A`. -/
theorem Nu_subset_of_extendsPA {G : SGraph} {A B : PartialAssign G.numV}
    (hAB : ExtendsPA B A) (x : Fin G.numV) : Nu G B x ⊆ Nu G A x := by
  intro y hy
  obtain ⟨hadj, hBy, hnfB⟩ := mem_Nu_iff.mp hy
  have hAy : A y = none := by
    cases h : A y with
    | none => rfl
    | some b => have h2 := hAB y b h; rw [hBy] at h2; cases h2
  refine mem_Nu_iff.mpr ⟨hadj, hAy, ?_⟩
  rintro ⟨_, z, hzy, hAz⟩
  exact hnfB ⟨hBy, z, hzy, hAB z false hAz⟩

/-- Project an assignment `a` onto the variable set `Vkeep` (zeroing variables outside `Vkeep`). -/
def projFun {n : Nat} (Vkeep : Finset (Fin n)) (a : Assignment n) : Assignment n :=
  fun v => if v ∈ Vkeep then a v else false

private theorem sum_const_nat {α : Type} [DecidableEq α] (s : Finset α) (c : Nat) :
    (∑ _x ∈ s, c) = s.card * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih, Nat.succ_mul]
      omega

/-- **Claim 3 (`claim3_proj_card_le`):** For any subset `Vkeep` of variables, projecting `phiSatSet G A`
onto `Vkeep` shrinks the set of assignments by at most `2 ^ |Vrem|` where `Vrem` is the set of
unassigned variables outside `Vkeep`. -/
theorem claim3_proj_card_le (G : SGraph) (A : PartialAssign G.numV)
    (Vkeep : Finset (Fin G.numV)) :
    (phiSatSet G A).card ≤
      ((phiSatSet G A).image (projFun Vkeep)).card *
        2 ^ (Finset.univ.filter fun v : Fin G.numV => A v = none ∧ v ∉ Vkeep).card := by
  classical
  let s := phiSatSet G A
  let Vrem : Finset (Fin G.numV) := Finset.univ.filter fun v => A v = none ∧ v ∉ Vkeep
  have hsub : s ⊆ (s.image (projFun Vkeep)).biUnion fun p => s.filter fun a => projFun Vkeep a = p := by
    intro a ha
    exact Finset.mem_biUnion.mpr
      ⟨projFun Vkeep a, Finset.mem_image_of_mem _ ha, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hfib : ∀ p ∈ s.image (projFun Vkeep),
      (s.filter fun a => projFun Vkeep a = p).card ≤ 2 ^ Vrem.card := by
    intro p _
    let fib := s.filter fun a => projFun Vkeep a = p
    let toRem : {a : Assignment G.numV // a ∈ fib} → (Vrem → Bool) := fun a v => a.1 v.1
    have hinj : Function.Injective toRem := by
      rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
      apply Subtype.ext
      funext v
      obtain ⟨hs1, hp1⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨hs2, hp2⟩ := Finset.mem_filter.mp ha₂
      by_cases hvk : v ∈ Vkeep
      · have h1 := congrFun hp1 v
        have h2 := congrFun hp2 v
        simpa [projFun, hvk] using h1.trans h2.symm
      · cases hAv : A v with
        | some b =>
            exact ((mem_phiSatSet_iff.mp hs1).2 v b hAv).trans
              ((mem_phiSatSet_iff.mp hs2).2 v b hAv).symm
        | none =>
            have hv : v ∈ Vrem := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hAv, hvk⟩
            exact congrFun heq ⟨v, hv⟩
    have hle := Fintype.card_le_of_injective toRem hinj
    simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using hle
  calc s.card
      ≤ ((s.image (projFun Vkeep)).biUnion fun p => s.filter fun a => projFun Vkeep a = p).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ s.image (projFun Vkeep), (s.filter fun a => projFun Vkeep a = p).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ s.image (projFun Vkeep), 2 ^ Vrem.card :=
          Finset.sum_le_sum hfib
    _ = (s.image (projFun Vkeep)).card * 2 ^ Vrem.card := sum_const_nat _ _

/-! ## Section 2: `Claim 4`, `Lemma 10`, & `Lemma 11` -/

/-- Remaining unassigned variables excluding `x` and `N^u(x)` (`V_u = Var(F_u) \ (N^u(x) ∪ {x})`). -/
def Vu (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) : Finset (Fin G.numV) :=
  Finset.univ.filter fun v => A v = none ∧ v ≠ x ∧ v ∉ Nu G A x

/-- **Claim 4 (`claim4_proj_subset_card_le`):** When `x` is unassigned and not forced to `1` by `A`,
every projection of `phiSatSet G A` onto `Vu G A x` extends to a member of `phiSatSet G (setPA A x false)`,
yielding `|Proj(F_u, V_u)| ≤ |F_u|_{¬x}|`. -/
theorem claim4_proj_subset_card_le {G : SGraph} {A : PartialAssign G.numV}
    {x : Fin G.numV} (hx : A x = none) (hnf : ¬ forcedToOne G A x) :
    ((phiSatSet G A).image (projFun (Vu G A x))).card ≤
      (phiSatSet G (setPA A x false)).card := by
  classical
  let sImg := (phiSatSet G A).image (projFun (Vu G A x))
  let ext (p : Assignment G.numV) : Assignment G.numV := fun v =>
    if v = x then false else if v ∈ Nu G A x then true else
      if A v = none then p v else (A v).getD false
  have hmem : ∀ p ∈ sImg, ext p ∈ phiSatSet G (setPA A x false) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp ha
    have hag : ∀ v, v ∉ insert x (Nu G A x) → ext (projFun (Vu G A x) a) v = a v := by
      intro v hv
      simp only [Finset.mem_insert, not_or] at hv
      simp only [ext, hv.1, ↓reduceIte, hv.2]
      cases hAv : A v with
      | none =>
          have hvu : v ∈ Vu G A x := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hAv, hv.1, hv.2⟩
          simp [projFun, hvu]
      | some b =>
          simp [hext v b hAv]
    refine mem_phiSatSet_iff.mpr ⟨?_, ?_⟩
    · intro u v hadj
      by_cases hu : u = x
      · subst hu
        right
        have hne : v ≠ u := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
        by_cases hnu : v ∈ Nu G A u
        · simp [ext, hne, hnu]
        · have hv_not : v ∉ insert u (Nu G A u) := by simp [hne, hnu]
          rw [hag v hv_not]
          cases hAv : A v with
          | some b =>
              cases b with
              | true => exact hext v true hAv
              | false => exact False.elim (hnf ⟨hx, v, hadj, hAv⟩)
          | none =>
              have hf : forcedToOne G A v := by
                by_contra hnfv
                exact hnu (mem_Nu_iff.mpr ⟨hadj, hAv, hnfv⟩)
              obtain ⟨_, w, hvw, hAw⟩ := hf
              have haw := hext w false hAw
              rcases hsa v w hvw with h | h
              · exact h
              · rw [haw] at h; cases h
      · by_cases hv : v = x
        · subst hv
          left
          have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
          have hne : u ≠ v := hu
          by_cases hnu : u ∈ Nu G A v
          · simp [ext, hne, hnu]
          · have hu_not : u ∉ insert v (Nu G A v) := by simp [hne, hnu]
            rw [hag u hu_not]
            cases hAu : A u with
            | some b =>
                cases b with
                | true => exact hext u true hAu
                | false => exact False.elim (hnf ⟨hx, u, hadj', hAu⟩)
            | none =>
                have hf : forcedToOne G A u := by
                  by_contra hnfu
                  exact hnu (mem_Nu_iff.mpr ⟨hadj', hAu, hnfu⟩)
                obtain ⟨_, w, huw, hAw⟩ := hf
                have haw := hext w false hAw
                rcases hsa u w huw with h | h
                · exact h
                · rw [haw] at h; cases h
        · have a_mono : ∀ w, w ≠ x → a w = true → ext (projFun (Vu G A x) a) w = true := by
            intro w hwx haw
            by_cases hnu : w ∈ Nu G A x
            · simp [ext, hwx, hnu]
            · rw [hag w (by simp [hwx, hnu])]; exact haw
          rcases hsa u v hadj with h | h
          · exact Or.inl (a_mono u hu h)
          · exact Or.inr (a_mono v hv h)
    · intro v b hvb
      by_cases hv : v = x
      · subst hv
        simp only [setPA, ↓reduceIte, Option.some.injEq] at hvb
        subst hvb; simp [ext]
      · simp only [setPA, hv, ↓reduceIte] at hvb
        have hv_nu : v ∉ Nu G A x := fun h => by
          have hvn := (mem_Nu_iff.mp h).2.1
          rw [hvb] at hvn; cases hvn
        simp [ext, hv, hv_nu, hvb]
  have hinj : Set.InjOn ext sImg := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hp₂
    funext v
    by_cases hvu : v ∈ Vu G A x
    · obtain ⟨hAv, hvx, hvnu⟩ := (Finset.mem_filter.mp hvu).2
      have h12 := congrFun heq v
      simpa [ext, hvx, hvnu, hAv] using h12
    · simp [projFun, hvu]
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hmem)

/-- **Lemma 10 (`lemma10_counts`):** When `x` is unassigned and not forced to `1` by `A`,
`|F_u| ≤ 2 ^ (|N^u(x)| + 1) * |F_u|_{¬x}|` and `|F_u| ≤ 2 * |F_u|_x|`. -/
theorem lemma10_counts {G : SGraph} {A : PartialAssign G.numV}
    {x : Fin G.numV} (hsat : 0 < (phiSatSet G A).card) (hx : A x = none)
    (hnf : ¬ forcedToOne G A x) :
    (phiSatSet G A).card ≤ 2 ^ ((Nu G A x).card + 1) * (phiSatSet G (setPA A x false)).card ∧
    (phiSatSet G A).card ≤ 2 * (phiSatSet G (setPA A x true)).card := by
  classical
  have hc3 := claim3_proj_card_le G A (Vu G A x)
  have hc4 := claim4_proj_subset_card_le hx hnf
  have hvrem : (Finset.univ.filter fun v : Fin G.numV => A v = none ∧ v ∉ Vu G A x) =
      insert x (Nu G A x) := by
    ext v
    simp only [Vu, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hAv, hnv⟩
      by_cases hvx : v = x
      · exact Or.inl hvx
      · right; by_contra hnu; exact hnv ⟨hAv, hvx, hnu⟩
    · rintro (rfl | hnu)
      · exact ⟨hx, fun h => h.2.1 rfl⟩
      · exact ⟨(mem_Nu_iff.mp hnu).2.1, fun h => h.2.2 hnu⟩
  have hxnu : x ∉ Nu G A x := fun h => by
    have hadj := (mem_Nu_iff.mp h).1
    rw [G.loopless] at hadj; cases hadj
  have hcard : (Finset.univ.filter fun v : Fin G.numV => A v = none ∧ v ∉ Vu G A x).card =
      (Nu G A x).card + 1 := by
    rw [hvrem, Finset.card_insert_of_notMem hxnu, Nat.add_comm]
  rw [hcard] at hc3
  have _ := hsat
  exact ⟨Nat.le_trans hc3 (Nat.le_trans (Nat.mul_le_mul_right _ hc4)
      (Nat.le_of_eq (Nat.mul_comm _ _))), phiSatSet_card_le_two_mul_pos hx⟩

/-- Rational weight `(F_u|_x) / F_u` of the positive outgoing edge from `A` on variable `x`. -/
noncomputable def edgeWeightPos (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) : ℚ :=
  ((phiSatSet G (setPA A x true)).card : ℚ) / ((phiSatSet G A).card : ℚ)

/-- Rational weight `(F_u|_{¬x}) / F_u` of the negative outgoing edge from `A` on variable `x`. -/
noncomputable def edgeWeightNeg (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) : ℚ :=
  ((phiSatSet G (setPA A x false)).card : ℚ) / ((phiSatSet G A).card : ℚ)

/-- Sum of positive and negative outgoing edge weights equals `1`. -/
theorem edgeWeightPos_add_neg {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none) :
    edgeWeightPos G A x + edgeWeightNeg G A x = 1 := by
  have hA : (0 : ℚ) < ((phiSatSet G A).card : ℚ) := Nat.cast_pos.mpr hsat
  have hsp : (phiSatSet G A).card =
      (phiSatSet G (setPA A x true)).card + (phiSatSet G (setPA A x false)).card :=
    phiSatSet_card_split hx
  rw [edgeWeightPos, edgeWeightNeg, ← add_div, div_eq_one_iff_eq (ne_of_gt hA)]
  exact_mod_cast hsp.symm

/-- Nonnegativity of `edgeWeightPos` and `edgeWeightNeg`. -/
theorem edgeWeight_nonneg (G : SGraph) (A : PartialAssign G.numV) (x : Fin G.numV) :
    0 ≤ edgeWeightPos G A x ∧ 0 ≤ edgeWeightNeg G A x := by
  constructor
  · rw [edgeWeightPos]; positivity
  · rw [edgeWeightNeg]; positivity

/-- **Lemma 11 (`lemma11_weights`):** When `x` is unassigned and not forced to `1` by `A`,
`edgeWeightPos ∈ [1/2, 1 - (1/2)^(|N^u(x)|+1)]` and `edgeWeightNeg ∈ [(1/2)^(|N^u(x)|+1), 1/2]`. -/
theorem lemma11_weights {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none)
    (hnf : ¬ forcedToOne G A x) :
    (1 / 2 : ℚ) ≤ edgeWeightPos G A x ∧
    edgeWeightPos G A x ≤ 1 - (1 / 2 : ℚ) ^ ((Nu G A x).card + 1) ∧
    (1 / 2 : ℚ) ^ ((Nu G A x).card + 1) ≤ edgeWeightNeg G A x ∧
    edgeWeightNeg G A x ≤ 1 / 2 := by
  obtain ⟨hneg_nat, hpos_nat⟩ := lemma10_counts hsat hx hnf
  have hA : (0 : ℚ) < ((phiSatSet G A).card : ℚ) := Nat.cast_pos.mpr hsat
  have hsum := edgeWeightPos_add_neg hsat hx
  have hpos_ge : (1 / 2 : ℚ) ≤ edgeWeightPos G A x := by
    rw [edgeWeightPos, le_div_iff₀ hA]
    have hq : ((phiSatSet G A).card : ℚ) ≤ 2 * ((phiSatSet G (setPA A x true)).card : ℚ) := by
      exact_mod_cast hpos_nat
    linarith
  have hneg_ge : (1 / 2 : ℚ) ^ ((Nu G A x).card + 1) ≤ edgeWeightNeg G A x := by
    have hpow : (0 : ℚ) < (2 : ℚ) ^ ((Nu G A x).card + 1) := by positivity
    rw [edgeWeightNeg, one_div, inv_pow, le_div_iff₀ hA, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpow]
    have hq : ((phiSatSet G A).card : ℚ) ≤
        2 ^ ((Nu G A x).card + 1) * ((phiSatSet G (setPA A x false)).card : ℚ) := by
      exact_mod_cast hneg_nat
    linarith
  exact ⟨hpos_ge, by linarith, hneg_ge, by linarith⟩

/-! ## Section 3: Solution Counting Decision Trees (`Def 5–6`), `Lemmas 9, 12–17`, & `Theorem 6` -/

/-- **Definitions 5–6 (`SCDTree`):** Read-once solution-counting decision tree for `ϕ(G)|_A`
reaching leaves exactly when all `G.numV` variables are assigned (`|F_leaf| = 1`), with one
positive child when `x` is forced to `1` (`|F_u|_{¬x}| = 0`) and two children otherwise. -/
inductive SCDTree (G : SGraph) : PartialAssign G.numV → Type where
  | leaf {A : PartialAssign G.numV}
      (hsat : 0 < (phiSatSet G A).card)
      (hfull : ∀ v : Fin G.numV, (A v).isSome = true) : SCDTree G A
  | forcedBranch {A : PartialAssign G.numV}
      (hsat : 0 < (phiSatSet G A).card)
      (x : Fin G.numV) (hx : A x = none)
      (hzero : (phiSatSet G (setPA A x false)).card = 0)
      (posChild : SCDTree G (setPA A x true)) : SCDTree G A
  | splitBranch {A : PartialAssign G.numV}
      (hsat : 0 < (phiSatSet G A).card)
      (x : Fin G.numV) (hx : A x = none)
      (hposN : 0 < (phiSatSet G (setPA A x false)).card)
      (posChild : SCDTree G (setPA A x true))
      (negChild : SCDTree G (setPA A x false)) : SCDTree G A

/-- Root-to-leaf path starting at node `u` (partial assignment `A`) inside `T : SCDTree G A`. -/
inductive SCDTPath {G : SGraph} : ∀ {A : PartialAssign G.numV}, SCDTree G A → Type where
  | leaf {A : PartialAssign G.numV} {hsat : 0 < (phiSatSet G A).card}
      {hfull : ∀ v : Fin G.numV, (A v).isSome = true} : SCDTPath (.leaf hsat hfull)
  | pos {A : PartialAssign G.numV} {hsat : 0 < (phiSatSet G A).card}
      {x : Fin G.numV} {hx : A x = none}
      {hzero : (phiSatSet G (setPA A x false)).card = 0}
      {child : SCDTree G (setPA A x true)} :
      SCDTPath child → SCDTPath (.forcedBranch hsat x hx hzero child)
  | splitPos {A : PartialAssign G.numV} {hsat : 0 < (phiSatSet G A).card}
      {x : Fin G.numV} {hx : A x = none}
      {hposN : 0 < (phiSatSet G (setPA A x false)).card}
      {pc : SCDTree G (setPA A x true)} {nc : SCDTree G (setPA A x false)} :
      SCDTPath pc → SCDTPath (.splitBranch hsat x hx hposN pc nc)
  | splitNeg {A : PartialAssign G.numV} {hsat : 0 < (phiSatSet G A).card}
      {x : Fin G.numV} {hx : A x = none}
      {hposN : 0 < (phiSatSet G (setPA A x false)).card}
      {pc : SCDTree G (setPA A x true)} {nc : SCDTree G (setPA A x false)} :
      SCDTPath nc → SCDTPath (.splitBranch hsat x hx hposN pc nc)

/-- Positive edge-label literals appearing on a path `P : SCDTPath T`. -/
def SCDTPath.posLits {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A}, SCDTPath T → Finset (Fin G.numV)
  | _, _, .leaf => ∅
  | _, _, .pos (x := x) sub => insert x sub.posLits
  | _, _, .splitPos (x := x) sub => insert x sub.posLits
  | _, _, .splitNeg sub => sub.posLits

/-- Complete total assignment induced by the leaf partial assignment of `P : SCDTPath T`. -/
def SCDTPath.leafAssign {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A}, SCDTPath T → Assignment G.numV
  | A, _, .leaf => fun v => (A v).getD false
  | _, _, .pos sub => sub.leafAssign
  | _, _, .splitPos sub => sub.leafAssign
  | _, _, .splitNeg sub => sub.leafAssign

/-- Exact rational weight `weight(P)` (`Def 6`) equal to the product of edge weights along `P`. -/
noncomputable def SCDTPath.weight {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A}, SCDTPath T → ℚ
  | _, _, .leaf => 1
  | A, _, .pos (x := x) sub => edgeWeightPos G A x * sub.weight
  | A, _, .splitPos (x := x) sub => edgeWeightPos G A x * sub.weight
  | A, _, .splitNeg (x := x) sub => edgeWeightNeg G A x * sub.weight

/-- Satisfiability invariant on every node of `SCDTree G A`. -/
theorem SCDTree.hsat {G : SGraph} :
    ∀ {A : PartialAssign G.numV}, SCDTree G A → 0 < (phiSatSet G A).card
  | _, .leaf h _ => h
  | _, .forcedBranch h _ _ _ _ => h
  | _, .splitBranch h _ _ _ _ _ => h

/-- **Lemma 9 (`lemma9_path_weight`):** Every path `P` starting at node `u` (with `F_u = phiSatSet G A`)
in a `SCDTree G A` has `P.weight = 1 / |F_u|`. -/
theorem lemma9_path_weight {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A} (P : SCDTPath T),
      P.weight = 1 / ((phiSatSet G A).card : ℚ)
  | _, .leaf hsat hfull, .leaf => by
      rw [SCDTPath.weight, phiSatSet_card_eq_one_of_allAssigned hsat hfull]
      norm_num
  | A, .forcedBranch hsat x hx hzero child, .pos sub => by
      have ih := lemma9_path_weight sub
      have hA_ne : ((phiSatSet G A).card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hsat)
      have hsp := phiSatSet_card_split (G := G) hx
      have heq : (phiSatSet G (setPA A x true)).card = (phiSatSet G A).card := by omega
      rw [SCDTPath.weight, ih, edgeWeightPos, heq, div_self hA_ne, one_mul]
  | A, .splitBranch hsat x hx _ pc _, .splitPos sub => by
      have ih := lemma9_path_weight sub
      have hc : 0 < (phiSatSet G (setPA A x true)).card := pc.hsat
      have hpos_ne : ((phiSatSet G (setPA A x true)).card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hc)
      rw [SCDTPath.weight, ih, edgeWeightPos]
      calc (((phiSatSet G (setPA A x true)).card : ℚ) / ((phiSatSet G A).card : ℚ)) *
            (1 / ((phiSatSet G (setPA A x true)).card : ℚ))
          = (((phiSatSet G (setPA A x true)).card : ℚ) /
              ((phiSatSet G (setPA A x true)).card : ℚ)) *
            (1 / ((phiSatSet G A).card : ℚ)) := by ring
        _ = 1 / ((phiSatSet G A).card : ℚ) := by rw [div_self hpos_ne, one_mul]
  | A, .splitBranch _ _ _ hposN _ nc, .splitNeg sub => by
      have ih := lemma9_path_weight sub
      have hc : 0 < (phiSatSet G (setPA A _ false)).card := hposN
      have hneg_ne : ((phiSatSet G (setPA A _ false)).card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hc)
      rw [SCDTPath.weight, ih, edgeWeightNeg]
      calc (((phiSatSet G (setPA A _ false)).card : ℚ) / ((phiSatSet G A).card : ℚ)) *
            (1 / ((phiSatSet G (setPA A _ false)).card : ℚ))
          = (((phiSatSet G (setPA A _ false)).card : ℚ) /
              ((phiSatSet G (setPA A _ false)).card : ℚ)) *
            (1 / ((phiSatSet G A).card : ℚ)) := by ring
        _ = 1 / ((phiSatSet G A).card : ℚ) := by rw [div_self hneg_ne, one_mul]

/-- The leaf assignment of any path in `SCDTree G A` lies in `phiSatSet G A`. -/
theorem SCDTPath.leafAssign_mem {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A} (P : SCDTPath T),
      P.leafAssign ∈ phiSatSet G A
  | A, .leaf hsat hfull, .leaf => by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hsat
      have heq : SCDTPath.leafAssign (.leaf (hsat := hsat) (hfull := hfull)) = a := by
        funext v
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hfull v)
        have hav := (mem_phiSatSet_iff.mp ha).2 v b hb
        simp [SCDTPath.leafAssign, hb, hav]
      rw [heq]; exact ha
  | A, .forcedBranch _ x hx _ _, .pos sub => by
      have hmem := sub.leafAssign_mem
      obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp hmem
      refine mem_phiSatSet_iff.mpr ⟨hsa, fun v b hvb => ?_⟩
      exact hext v b ((extendsPA_setPA hx true) v b hvb)
  | A, .splitBranch _ x hx _ _ _, .splitPos sub => by
      have hmem := sub.leafAssign_mem
      obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp hmem
      refine mem_phiSatSet_iff.mpr ⟨hsa, fun v b hvb => ?_⟩
      exact hext v b ((extendsPA_setPA hx true) v b hvb)
  | A, .splitBranch _ x hx _ _ _, .splitNeg sub => by
      have hmem := sub.leafAssign_mem
      obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp hmem
      refine mem_phiSatSet_iff.mpr ⟨hsa, fun v b hvb => ?_⟩
      exact hext v b ((extendsPA_setPA hx false) v b hvb)

/-- Read-once membership characterization: `s ∈ P.posLits` iff `s` is unassigned at root `A` and
`P.leafAssign s = true`. -/
theorem SCDTPath.mem_posLits_iff {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A} (P : SCDTPath T) {s : Fin G.numV},
      s ∈ P.posLits ↔ A s = none ∧ P.leafAssign s = true
  | A, .leaf _ hfull, .leaf, s => by
      simp only [posLits, Finset.notMem_empty, false_iff, not_and]
      intro hnone
      have hs := hfull s
      rw [hnone] at hs; cases hs
  | A, .forcedBranch _ x hx _ _, .pos sub, s => by
      rw [posLits, Finset.mem_insert, sub.mem_posLits_iff, leafAssign]
      have hmem := sub.leafAssign_mem
      have hxs : sub.leafAssign x = true :=
        (mem_phiSatSet_iff.mp hmem).2 x true (by simp [setPA])
      constructor
      · rintro (rfl | ⟨hAs, hval⟩)
        · exact ⟨hx, hxs⟩
        · have hsx : s ≠ x := fun h => by subst h; simp [setPA] at hAs
          simp only [setPA, hsx, ↓reduceIte] at hAs
          exact ⟨hAs, hval⟩
      · rintro ⟨hAs, hval⟩
        by_cases hsx : s = x
        · left; exact hsx
        · right; exact ⟨by simp [setPA, hsx, hAs], hval⟩
  | A, .splitBranch _ x hx _ _ _, .splitPos sub, s => by
      rw [posLits, Finset.mem_insert, sub.mem_posLits_iff, leafAssign]
      have hmem := sub.leafAssign_mem
      have hxs : sub.leafAssign x = true :=
        (mem_phiSatSet_iff.mp hmem).2 x true (by simp [setPA])
      constructor
      · rintro (rfl | ⟨hAs, hval⟩)
        · exact ⟨hx, hxs⟩
        · have hsx : s ≠ x := fun h => by subst h; simp [setPA] at hAs
          simp only [setPA, hsx, ↓reduceIte] at hAs
          exact ⟨hAs, hval⟩
      · rintro ⟨hAs, hval⟩
        by_cases hsx : s = x
        · left; exact hsx
        · right; exact ⟨by simp [setPA, hsx, hAs], hval⟩
  | A, .splitBranch _ x _ _ _ _, .splitNeg sub, s => by
      rw [posLits, sub.mem_posLits_iff, leafAssign]
      have hmem := sub.leafAssign_mem
      have hxs : sub.leafAssign x = false :=
        (mem_phiSatSet_iff.mp hmem).2 x false (by simp [setPA])
      constructor
      · rintro ⟨hAs, hval⟩
        have hsx : s ≠ x := fun h => by subst h; simp [setPA] at hAs
        simp only [setPA, hsx, ↓reduceIte] at hAs
        exact ⟨hAs, hval⟩
      · rintro ⟨hAs, hval⟩
        have hsx : s ≠ x := fun h => by subst h; rw [hval] at hxs; cases hxs
        exact ⟨by simp [setPA, hsx, hAs], hval⟩

/-- Enumerate all root-to-leaf paths in `T : SCDTree G A`. -/
def allPaths {G : SGraph} : ∀ {A : PartialAssign G.numV} (T : SCDTree G A), List (SCDTPath T)
  | _, .leaf _ _ => [.leaf]
  | _, .forcedBranch _ _ _ _ child => (allPaths child).map SCDTPath.pos
  | _, .splitBranch _ _ _ _ pc nc =>
      (allPaths pc).map SCDTPath.splitPos ++ (allPaths nc).map SCDTPath.splitNeg

/-- Every `P : SCDTPath T` appears in `allPaths T`. -/
theorem mem_allPaths {G : SGraph} :
    ∀ {A : PartialAssign G.numV} {T : SCDTree G A} (P : SCDTPath T), P ∈ allPaths T
  | _, .leaf _ _, .leaf => by simp [allPaths]
  | _, .forcedBranch _ _ _ _ _, .pos sub =>
      List.mem_map.mpr ⟨sub, mem_allPaths sub, rfl⟩
  | _, .splitBranch _ _ _ _ _ _, .splitPos sub =>
      List.mem_append_left _ (List.mem_map.mpr ⟨sub, mem_allPaths sub, rfl⟩)
  | _, .splitBranch _ _ _ _ _ _, .splitNeg sub =>
      List.mem_append_right _ (List.mem_map.mpr ⟨sub, mem_allPaths sub, rfl⟩)

/-- Leaf assignments of `allPaths T` form a duplicate-free list matching `phiSatSet G A`. -/
theorem allPaths_leafAssign_nodup_and_mem {G : SGraph} :
    ∀ {A : PartialAssign G.numV} (T : SCDTree G A),
      ((allPaths T).map SCDTPath.leafAssign).Nodup ∧
      ∀ a : Assignment G.numV, a ∈ (allPaths T).map SCDTPath.leafAssign ↔ a ∈ phiSatSet G A
  | A, .leaf hsat hfull => by
      constructor
      · simp [allPaths]
      · intro a
        simp only [allPaths, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        have hmem := SCDTPath.leafAssign_mem (.leaf (hsat := hsat) (hfull := hfull))
        have hcard1 := phiSatSet_card_eq_one_of_allAssigned hsat hfull
        constructor
        · rintro rfl; exact hmem
        · intro ha
          have : (phiSatSet G A).card ≤ 1 := by omega
          obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp this
          have h1 := hx ha; have h2 := hx hmem
          rw [Finset.mem_singleton] at h1 h2
          rw [h1, h2]
  | A, .forcedBranch hsat x hx hzero child => by
      obtain ⟨hnd, hmem_c⟩ := allPaths_leafAssign_nodup_and_mem child
      have hmap : (allPaths (.forcedBranch hsat x hx hzero child)).map SCDTPath.leafAssign =
          (allPaths child).map SCDTPath.leafAssign := by
        simp [allPaths, List.map_map, Function.comp_def, SCDTPath.leafAssign]
      rw [hmap]
      refine ⟨hnd, fun a => ?_⟩
      rw [hmem_c]
      constructor
      · intro ha
        exact mem_phiSatSet_iff.mpr ⟨(mem_phiSatSet_iff.mp ha).1,
          fun v b hvb => (mem_phiSatSet_iff.mp ha).2 v b ((extendsPA_setPA hx true) v b hvb)⟩
      · intro ha
        rcases Bool.dichotomy (a x) with hax | hax
        · have hmemF : a ∈ phiSatSet G (setPA A x false) := by
            rw [phiSatSet, Finset.mem_filter, extendsBool_setPA_iff hx false]
            exact ⟨(Finset.mem_filter.mp ha).1, ⟨(Finset.mem_filter.mp ha).2, hax⟩⟩
          exact False.elim (by
            have hne : (phiSatSet G (setPA A x false)).Nonempty := ⟨a, hmemF⟩
            have hpos := Finset.card_pos.mpr hne
            omega)
        · rw [phiSatSet, Finset.mem_filter, extendsBool_setPA_iff hx true]
          exact ⟨(Finset.mem_filter.mp ha).1, ⟨(Finset.mem_filter.mp ha).2, hax⟩⟩
  | A, .splitBranch hsat x hx hposN pc nc => by
      obtain ⟨hnd_p, hmem_p⟩ := allPaths_leafAssign_nodup_and_mem pc
      obtain ⟨hnd_n, hmem_n⟩ := allPaths_leafAssign_nodup_and_mem nc
      have hmap : (allPaths (.splitBranch hsat x hx hposN pc nc)).map SCDTPath.leafAssign =
          (allPaths pc).map SCDTPath.leafAssign ++ (allPaths nc).map SCDTPath.leafAssign := by
        simp [allPaths, List.map_append, List.map_map, Function.comp_def, SCDTPath.leafAssign]
      rw [hmap]
      refine ⟨List.nodup_append.mpr ⟨hnd_p, hnd_n, ?_⟩, fun a => ?_⟩
      · intro a hap b han heq
        subst heq
        have h1 := (mem_phiSatSet_iff.mp ((hmem_p a).mp hap)).2 x true (by simp [setPA])
        have h2 := (mem_phiSatSet_iff.mp ((hmem_n a).mp han)).2 x false (by simp [setPA])
        rw [h1] at h2; cases h2
      · rw [List.mem_append, hmem_p, hmem_n]
        constructor
        · rintro (ha | ha)
          · exact mem_phiSatSet_iff.mpr ⟨(mem_phiSatSet_iff.mp ha).1,
              fun v b hvb => (mem_phiSatSet_iff.mp ha).2 v b ((extendsPA_setPA hx true) v b hvb)⟩
          · exact mem_phiSatSet_iff.mpr ⟨(mem_phiSatSet_iff.mp ha).1,
              fun v b hvb => (mem_phiSatSet_iff.mp ha).2 v b ((extendsPA_setPA hx false) v b hvb)⟩
        · intro ha
          cases hax : a x with
          | true =>
              left; rw [phiSatSet, Finset.mem_filter, extendsBool_setPA_iff hx true]
              exact ⟨(Finset.mem_filter.mp ha).1, ⟨(Finset.mem_filter.mp ha).2, hax⟩⟩
          | false =>
              right; rw [phiSatSet, Finset.mem_filter, extendsBool_setPA_iff hx false]
              exact ⟨(Finset.mem_filter.mp ha).1, ⟨(Finset.mem_filter.mp ha).2, hax⟩⟩

/-- Set `P_u(S)` of paths in `T` whose positive edge literals cover `S`. -/
def PuSet {G : SGraph} {A : PartialAssign G.numV}
    (T : SCDTree G A) (S : Finset (Fin G.numV)) : List (SCDTPath T) :=
  (allPaths T).filter fun P => decide (S ⊆ P.posLits)

/-- Total rational weight `weight(P_u(S))` of `PuSet T S`. -/
noncomputable def weightPu {G : SGraph} {A : PartialAssign G.numV}
    (T : SCDTree G A) (S : Finset (Fin G.numV)) : ℚ :=
  ((PuSet T S).map SCDTPath.weight).sum

/-- `weightPu` is always nonnegative. -/
theorem weightPu_nonneg {G : SGraph} {A : PartialAssign G.numV}
    (T : SCDTree G A) (S : Finset (Fin G.numV)) : 0 ≤ weightPu T S := by
  have hw_nn : ∀ {A' : PartialAssign G.numV} {T' : SCDTree G A'} (P : SCDTPath T'),
      0 ≤ P.weight := by
    intro A' T' P
    induction P with
    | leaf => norm_num [SCDTPath.weight]
    | pos sub ih =>
        rw [SCDTPath.weight]
        exact mul_nonneg (edgeWeight_nonneg G _ _).1 ih
    | splitPos sub ih =>
        rw [SCDTPath.weight]
        exact mul_nonneg (edgeWeight_nonneg G _ _).1 ih
    | splitNeg sub ih =>
        rw [SCDTPath.weight]
        exact mul_nonneg (edgeWeight_nonneg G _ _).2 ih
  refine List.sum_nonneg ?_
  intro q hq
  obtain ⟨P, _, rfl⟩ := List.mem_map.mp hq
  exact hw_nn P

private theorem list_sum_map_const_rat {α : Type} (l : List α) (c : ℚ) :
    (l.map fun _ => c).sum = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih]; push_cast; ring

/-- Bridge between `weightPu T S` and exact solution counts:
`weightPu T S = |{a ∈ F_u | ∀ s ∈ S, A s = none ∧ a s = true}| / |F_u|`. -/
theorem weightPu_eq_card_div {G : SGraph} {A : PartialAssign G.numV}
    (T : SCDTree G A) (S : Finset (Fin G.numV)) :
    weightPu T S =
      (((phiSatSet G A).filter fun a => decide (∀ s ∈ S, A s = none ∧ a s = true)).card : ℚ) /
        ((phiSatSet G A).card : ℚ) := by
  classical
  have hmap_w : (PuSet T S).map SCDTPath.weight =
      (PuSet T S).map fun _ => (1 / ((phiSatSet G A).card : ℚ)) :=
    List.map_congr_left fun P _ => lemma9_path_weight P
  rw [weightPu, hmap_w, list_sum_map_const_rat, mul_one_div]
  congr 1
  congr 1
  obtain ⟨hnd, hmem⟩ := allPaths_leafAssign_nodup_and_mem T
  have hsub : ((PuSet T S).map SCDTPath.leafAssign).Sublist ((allPaths T).map SCDTPath.leafAssign) :=
    List.filter_sublist.map SCDTPath.leafAssign
  have hnd_pu : ((PuSet T S).map SCDTPath.leafAssign).Nodup := hnd.sublist hsub
  have hlen : (PuSet T S).length = ((PuSet T S).map SCDTPath.leafAssign).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd_pu, List.length_map]
  rw [hlen]
  apply congrArg Finset.card
  ext a
  simp only [List.mem_toFinset, List.mem_map, PuSet, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter]
  constructor
  · rintro ⟨P, ⟨_, hsubP⟩, rfl⟩
    refine ⟨P.leafAssign_mem, fun s hs => P.mem_posLits_iff.mp (hsubP hs)⟩
  · rintro ⟨ha, hcond⟩
    obtain ⟨P, hP, hPa⟩ := List.mem_map.mp ((hmem a).mpr ha)
    exact ⟨P, ⟨hP, fun s hs => P.mem_posLits_iff.mpr (hPa ▸ hcond s hs)⟩, hPa⟩

private theorem filter_map_sum_rat {α β : Type} (l : List α) (f : α → β)
    (p : β → Bool) (q : α → Bool) (w : β → ℚ) (c : ℚ) (u : α → ℚ)
    (hpq : ∀ x ∈ l, p (f x) = q x) (hwu : ∀ x ∈ l, w (f x) = c * u x) :
    (((l.map f).filter p).map w).sum = c * ((l.filter q).map u).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hpq' : p (f x) = q x := hpq x (List.mem_cons_self ..)
      have hwu' : w (f x) = c * u x := hwu x (List.mem_cons_self ..)
      have ih' := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
        (fun y hy => hwu y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.filter_cons, hpq']
      cases hqx : q x with
      | true => simp [hwu', ih']; ring
      | false => simp [ih']

/-- If any `s ∈ S` is already assigned by `A`, then `weightPu T S = 0`. -/
theorem weightPu_eq_zero_of_assigned {G : SGraph} {A : PartialAssign G.numV}
    (T : SCDTree G A) {S : Finset (Fin G.numV)} {s : Fin G.numV}
    (hs : s ∈ S) (hAs : A s ≠ none) : weightPu T S = 0 := by
  have hflt : ((phiSatSet G A).filter fun a => decide (∀ t ∈ S, A t = none ∧ a t = true)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hc := decide_eq_true_eq.mp (Finset.mem_filter.mp ha).2 s hs
    exact hAs hc.1
  rw [weightPu_eq_card_div, hflt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Lemma 15 (`lemma15_forced`, forced branch, `x ∉ S`):** `weightPu` passes directly to the
positive child. -/
theorem lemma15_weightPu_forced {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none)
    (hzero : (phiSatSet G (setPA A x false)).card = 0)
    (child : SCDTree G (setPA A x true)) {S : Finset (Fin G.numV)} (hxS : x ∉ S) :
    weightPu (.forcedBranch hsat x hx hzero child) S = weightPu child S := by
  have hsp := phiSatSet_card_split (G := G) hx
  have heq : (phiSatSet G (setPA A x true)).card = (phiSatSet G A).card := by omega
  have hw : edgeWeightPos G A x = 1 := by
    rw [edgeWeightPos, heq, div_self (ne_of_gt (Nat.cast_pos.mpr hsat))]
  unfold weightPu PuSet
  rw [allPaths]
  have hres := filter_map_sum_rat (allPaths child)
    (SCDTPath.pos (hsat := hsat) (hx := hx) (hzero := hzero))
    (fun P => decide (S ⊆ P.posLits)) (fun P => decide (S ⊆ P.posLits))
    SCDTPath.weight 1 SCDTPath.weight
    (fun sub _ => by
      rw [SCDTPath.posLits, decide_eq_decide]
      constructor
      · intro h s hs
        exact (Finset.mem_insert.mp (h hs)).resolve_left fun h' => hxS (by rw [← h']; exact hs)
      · intro h s hs; exact Finset.mem_insert_of_mem (h hs))
    (fun sub _ => by rw [SCDTPath.weight, hw, one_mul])
  simpa using hres

/-- **Lemma 15 (`lemma15_split`, split branch, `x ∉ S`):** `weightPu` decomposes additively across
positive and negative branches. -/
theorem lemma15_weightPu_split {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none)
    (hposN : 0 < (phiSatSet G (setPA A x false)).card)
    (pc : SCDTree G (setPA A x true)) (nc : SCDTree G (setPA A x false))
    {S : Finset (Fin G.numV)} (hxS : x ∉ S) :
    weightPu (.splitBranch hsat x hx hposN pc nc) S =
      edgeWeightPos G A x * weightPu pc S + edgeWeightNeg G A x * weightPu nc S := by
  unfold weightPu PuSet
  rw [allPaths, List.filter_append, List.map_append, List.sum_append]
  have hp := filter_map_sum_rat (allPaths pc)
    (SCDTPath.splitPos (hsat := hsat) (hx := hx) (hposN := hposN) (nc := nc))
    (fun P => decide (S ⊆ P.posLits)) (fun P => decide (S ⊆ P.posLits))
    SCDTPath.weight (edgeWeightPos G A x) SCDTPath.weight
    (fun sub _ => by
      rw [SCDTPath.posLits, decide_eq_decide]
      constructor
      · intro h s hs
        exact (Finset.mem_insert.mp (h hs)).resolve_left fun h' => hxS (by rw [← h']; exact hs)
      · intro h s hs; exact Finset.mem_insert_of_mem (h hs))
    (fun sub _ => by rw [SCDTPath.weight])
  have hn := filter_map_sum_rat (allPaths nc)
    (SCDTPath.splitNeg (hsat := hsat) (hx := hx) (hposN := hposN) (pc := pc))
    (fun P => decide (S ⊆ P.posLits)) (fun P => decide (S ⊆ P.posLits))
    SCDTPath.weight (edgeWeightNeg G A x) SCDTPath.weight
    (fun sub _ => by rw [SCDTPath.posLits])
    (fun sub _ => by rw [SCDTPath.weight])
  rw [hp, hn]

/-- **Lemma 16 (`lemma16_weightPu_split`, `x ∈ S`):** Every path covering `S` takes the positive
branch out of `u` and covers `S.erase x` from `vp`. -/
theorem lemma16_weightPu_split {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none)
    (hposN : 0 < (phiSatSet G (setPA A x false)).card)
    (pc : SCDTree G (setPA A x true)) (nc : SCDTree G (setPA A x false))
    {S : Finset (Fin G.numV)} (hxS : x ∈ S) :
    weightPu (.splitBranch hsat x hx hposN pc nc) S =
      edgeWeightPos G A x * weightPu pc (S.erase x) := by
  unfold weightPu PuSet
  rw [allPaths, List.filter_append, List.map_append, List.sum_append]
  have hp := filter_map_sum_rat (allPaths pc)
    (SCDTPath.splitPos (hsat := hsat) (hx := hx) (hposN := hposN) (nc := nc))
    (fun P => decide (S ⊆ P.posLits)) (fun P => decide (S.erase x ⊆ P.posLits))
    SCDTPath.weight (edgeWeightPos G A x) SCDTPath.weight
    (fun sub _ => by
      rw [SCDTPath.posLits, decide_eq_decide]
      constructor
      · intro h s hs
        obtain ⟨hne, hs'⟩ := Finset.mem_erase.mp hs
        exact (Finset.mem_insert.mp (h hs')).resolve_left hne
      · intro h s hs
        by_cases hsx : s = x
        · subst hsx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hsx, hs⟩)))
    (fun sub _ => by rw [SCDTPath.weight])
  have hn : ((((allPaths nc).map
      (SCDTPath.splitNeg (hsat := hsat) (hx := hx) (hposN := hposN) (pc := pc))).filter
      fun P => decide (S ⊆ P.posLits)).map SCDTPath.weight).sum = 0 := by
    have hflt : ((allPaths nc).map
        (SCDTPath.splitNeg (hsat := hsat) (hx := hx) (hposN := hposN) (pc := pc))).filter
        (fun P => decide (S ⊆ P.posLits)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro P hP
      obtain ⟨sub, _, rfl⟩ := List.mem_map.mp hP
      simp only [decide_eq_true_eq]
      rw [SCDTPath.posLits]
      intro hsub
      have hxs := (sub.mem_posLits_iff).mp (hsub hxS)
      simp [setPA] at hxs
    rw [hflt]; simp
  rw [hp, hn, add_zero]

/-- **Lemma 17 (`lemma17_weightPu_neighbor`, `x ∉ S`, `y ∈ S` neighbor, `A y = none`):**
On the negative branch `¬x`, `y` is forced to `1`, reducing `S` to `S.erase y`. -/
theorem lemma17_weightPu_neighbor {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x y : Fin G.numV} (hx : A x = none)
    (hposN : 0 < (phiSatSet G (setPA A x false)).card)
    (pc : SCDTree G (setPA A x true)) (nc : SCDTree G (setPA A x false))
    {S : Finset (Fin G.numV)} (hxS : x ∉ S) (hyS : y ∈ S)
    (hadj : G.adj x y = true) (hy : A y = none) :
    weightPu (.splitBranch hsat x hx hposN pc nc) S =
      edgeWeightPos G A x * weightPu pc S + edgeWeightNeg G A x * weightPu nc (S.erase y) := by
  have hyx : y ≠ x := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
  unfold weightPu PuSet
  rw [allPaths, List.filter_append, List.map_append, List.sum_append]
  have hp := filter_map_sum_rat (allPaths pc)
    (SCDTPath.splitPos (hsat := hsat) (hx := hx) (hposN := hposN) (nc := nc))
    (fun P => decide (S ⊆ P.posLits)) (fun P => decide (S ⊆ P.posLits))
    SCDTPath.weight (edgeWeightPos G A x) SCDTPath.weight
    (fun sub _ => by
      rw [SCDTPath.posLits, decide_eq_decide]
      constructor
      · intro h s hs
        exact (Finset.mem_insert.mp (h hs)).resolve_left fun h' => hxS (by rw [← h']; exact hs)
      · intro h s hs; exact Finset.mem_insert_of_mem (h hs))
    (fun sub _ => by rw [SCDTPath.weight])
  have hn := filter_map_sum_rat (allPaths nc)
    (SCDTPath.splitNeg (hsat := hsat) (hx := hx) (hposN := hposN) (pc := pc))
    (fun P => decide (S ⊆ P.posLits)) (fun P => decide (S.erase y ⊆ P.posLits))
    SCDTPath.weight (edgeWeightNeg G A x) SCDTPath.weight
    (fun sub _ => by
      rw [SCDTPath.posLits, decide_eq_decide]
      constructor
      · intro h s hs; exact h (Finset.erase_subset y S hs)
      · intro h s hs
        by_cases hsy : s = y
        · subst hsy
          refine sub.mem_posLits_iff.mpr ⟨by simp [setPA, hyx, hy], ?_⟩
          have hmem := sub.leafAssign_mem
          obtain ⟨hsa, hext⟩ := mem_phiSatSet_iff.mp hmem
          have hax : sub.leafAssign x = false := hext x false (by simp [setPA])
          rcases hsa x s hadj with h1 | h2
          · rw [h1] at hax; cases hax
          · exact h2
        · exact h (Finset.mem_erase.mpr ⟨hsy, hs⟩))
    (fun sub _ => by rw [SCDTPath.weight])
  rw [hp, hn]

/-- Exact rational constant `c_d = 1 - 2 ^ -(2 * d + 1)`. -/
noncomputable def cVal (d : Nat) : ℚ :=
  1 - (1 / 2 : ℚ) ^ (2 * d + 1)

private theorem pow_half_antitone {a b : Nat} (h : a ≤ b) :
    (1 / 2 : ℚ) ^ b ≤ (1 / 2 : ℚ) ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (a + k) := by positivity
      linarith

/-- Nonnegativity `0 ≤ cVal d`. -/
theorem cVal_nonneg (d : Nat) : 0 ≤ cVal d := by
  rw [cVal]
  have h := pow_half_antitone (show 0 ≤ 2 * d + 1 by omega)
  norm_num at h
  linarith

/-- Upper bound `cVal d ≤ 1`. -/
theorem cVal_le_one (d : Nat) : cVal d ≤ 1 := by
  rw [cVal]
  have hp : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (2 * d + 1) := by positivity
  linarith

/-- Monotonicity `d₁ ≤ d₂ → cVal d₁ ≤ cVal d₂`. -/
theorem cVal_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) : cVal d₁ ≤ cVal d₂ := by
  rw [cVal, cVal]
  have hp := pow_half_antitone (show 2 * d₁ + 1 ≤ 2 * d₂ + 1 by omega)
  linarith

/-- Product `α_u(S) = ∏ x ∈ S, c_{|N^u(x)|}`. -/
noncomputable def alphaU (G : SGraph) (A : PartialAssign G.numV) (S : Finset (Fin G.numV)) : ℚ :=
  ∏ x ∈ S, cVal (Nu G A x).card

private theorem prod_nonneg_rat {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem prod_le_prod_rat {α : Type} [DecidableEq α] (s : Finset α) (f g : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
        (prod_nonneg_rat s f fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Nonnegativity `0 ≤ alphaU G A S`. -/
theorem alphaU_nonneg (G : SGraph) (A : PartialAssign G.numV) (S : Finset (Fin G.numV)) :
    0 ≤ alphaU G A S :=
  prod_nonneg_rat S _ fun _ _ => cVal_nonneg _

/-- **Lemma 12 (`lemma12_alphaU_mono`):** `alphaU` decreases monotonically under assignment extension. -/
theorem lemma12_alphaU_mono {G : SGraph} {A B : PartialAssign G.numV}
    (hAB : ExtendsPA B A) (S : Finset (Fin G.numV)) :
    alphaU G B S ≤ alphaU G A S :=
  prod_le_prod_rat S _ _ (fun _ _ => cVal_nonneg _)
    fun x _ => cVal_mono (Finset.card_le_card (Nu_subset_of_extendsPA hAB x))

/-- **Lemma 13 (`lemma13_pos_step`):** For `x ∈ S` unassigned and not forced to `1` by `A`,
`edgeWeightPos G A x * alphaU G (setPA A x true) (S.erase x) ≤ alphaU G A S`. -/
theorem lemma13_pos_step {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x : Fin G.numV} (hx : A x = none)
    (hnf : ¬ forcedToOne G A x) {S : Finset (Fin G.numV)} (hxS : x ∈ S) :
    edgeWeightPos G A x * alphaU G (setPA A x true) (S.erase x) ≤ alphaU G A S := by
  have hp := (lemma11_weights hsat hx hnf).2.1
  have hpow : (1 / 2 : ℚ) ^ (2 * (Nu G A x).card + 1) ≤ (1 / 2 : ℚ) ^ ((Nu G A x).card + 1) :=
    pow_half_antitone (by omega)
  have hpc : edgeWeightPos G A x ≤ cVal (Nu G A x).card := by
    rw [cVal]; linarith
  have hsub := lemma12_alphaU_mono (extendsPA_setPA hx true) (S.erase x) (G := G)
  have hal := alphaU_nonneg G (setPA A x true) (S.erase x)
  calc edgeWeightPos G A x * alphaU G (setPA A x true) (S.erase x)
      ≤ cVal (Nu G A x).card * alphaU G A (S.erase x) :=
          mul_le_mul hpc hsub hal (cVal_nonneg _)
    _ = alphaU G A S := by
          rw [alphaU, alphaU, Finset.mul_prod_erase S (fun z => cVal (Nu G A z).card) hxS]

/-- **Lemma 14 (`lemma14_neighbor_step`):** For `x ∉ S` unassigned and not forced to `1` by `A`,
neighbor `y ∈ S` with **`A y = none`** (explicit missing hypothesis `[R3]`), we have
`p * alphaU G (setPA A x true) S + (1 - p) * alphaU G (setPA A x false) (S.erase y) ≤ alphaU G A S`
with corrected subscript `c_{|N^u(y)|}`. -/
theorem lemma14_neighbor_step {G : SGraph} {A : PartialAssign G.numV}
    (hsat : 0 < (phiSatSet G A).card) {x y : Fin G.numV} (hx : A x = none)
    (hnf : ¬ forcedToOne G A x) {S : Finset (Fin G.numV)} (hxS : x ∉ S) (hyS : y ∈ S)
    (hadj : G.adj x y = true) (hy : A y = none) :
    edgeWeightPos G A x * alphaU G (setPA A x true) S +
      edgeWeightNeg G A x * alphaU G (setPA A x false) (S.erase y) ≤ alphaU G A S := by
  have _ := hy
  have hadj_yx : G.adj y x = true := by rw [G.symm]; exact hadj
  have hx_in : x ∈ Nu G A y := mem_Nu_iff.mpr ⟨hadj_yx, hx, hnf⟩
  have hcard_pos : 1 ≤ (Nu G A y).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
  have hsub_nu : Nu G (setPA A x true) y ⊆ (Nu G A y).erase x := by
    intro z hz
    have hzne : z ≠ x := by
      rintro rfl
      have hzn := (mem_Nu_iff.mp hz).2.1
      simp [setPA] at hzn
    exact Finset.mem_erase.mpr ⟨hzne, Nu_subset_of_extendsPA (extendsPA_setPA hx true) y hz⟩
  have hcard_lt : (Nu G (setPA A x true) y).card ≤ (Nu G A y).card - 1 := by
    have h1 := Finset.card_le_card hsub_nu
    rwa [Finset.card_erase_of_mem hx_in] at h1
  have hc_lt : cVal (Nu G (setPA A x true) y).card ≤ 1 - (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1) := by
    have hcm := cVal_mono hcard_lt
    dsimp only [cVal] at hcm
    rw [show 2 * ((Nu G A y).card - 1) + 1 = 2 * (Nu G A y).card - 1 by omega] at hcm
    exact hcm
  have hsum := edgeWeightPos_add_neg hsat hx
  have hp_ge := (lemma11_weights hsat hx hnf).1
  have hw_nn := edgeWeight_nonneg G A x
  have hcombine : edgeWeightPos G A x * cVal (Nu G (setPA A x true) y).card +
      edgeWeightNeg G A x ≤ cVal (Nu G A y).card := by
    have hmul : edgeWeightPos G A x * cVal (Nu G (setPA A x true) y).card ≤
        edgeWeightPos G A x * (1 - (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1)) :=
      mul_le_mul_of_nonneg_left hc_lt hw_nn.1
    have hstep1 : edgeWeightPos G A x * (1 - (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1)) +
        edgeWeightNeg G A x = 1 - edgeWeightPos G A x * (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1) := by
      have hneg : edgeWeightNeg G A x = 1 - edgeWeightPos G A x := by linarith
      rw [hneg]; ring
    have hpow_ge : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1) ≤
        edgeWeightPos G A x * (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1) :=
      mul_le_mul_of_nonneg_right hp_ge (by positivity)
    have hpow_eq : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1) =
        (1 / 2 : ℚ) ^ (2 * (Nu G A y).card) := by
      rw [← pow_succ', show 2 * (Nu G A y).card - 1 + 1 = 2 * (Nu G A y).card by omega]
    have hpow_ant : (1 / 2 : ℚ) ^ (2 * (Nu G A y).card + 1) ≤ (1 / 2 : ℚ) ^ (2 * (Nu G A y).card) :=
      pow_half_antitone (by omega)
    calc edgeWeightPos G A x * cVal (Nu G (setPA A x true) y).card + edgeWeightNeg G A x
        ≤ edgeWeightPos G A x * (1 - (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1)) +
            edgeWeightNeg G A x := by linarith
      _ = 1 - edgeWeightPos G A x * (1 / 2 : ℚ) ^ (2 * (Nu G A y).card - 1) := hstep1
      _ ≤ 1 - (1 / 2 : ℚ) ^ (2 * (Nu G A y).card + 1) := by linarith
      _ = cVal (Nu G A y).card := rfl
  have hm_p := lemma12_alphaU_mono (extendsPA_setPA hx true) (S.erase y) (G := G)
  have hm_n := lemma12_alphaU_mono (extendsPA_setPA hx false) (S.erase y) (G := G)
  have hal_A := alphaU_nonneg G A (S.erase y)
  have hp_de : alphaU G (setPA A x true) S =
      cVal (Nu G (setPA A x true) y).card * alphaU G (setPA A x true) (S.erase y) := by
    rw [alphaU, alphaU, Finset.mul_prod_erase S (fun z => cVal (Nu G (setPA A x true) z).card) hyS]
  have hA_de : alphaU G A S = cVal (Nu G A y).card * alphaU G A (S.erase y) := by
    rw [alphaU, alphaU, Finset.mul_prod_erase S (fun z => cVal (Nu G A z).card) hyS]
  rw [hp_de, hA_de]
  calc edgeWeightPos G A x *
        (cVal (Nu G (setPA A x true) y).card * alphaU G (setPA A x true) (S.erase y)) +
      edgeWeightNeg G A x * alphaU G (setPA A x false) (S.erase y)
      ≤ edgeWeightPos G A x * (cVal (Nu G (setPA A x true) y).card * alphaU G A (S.erase y)) +
        edgeWeightNeg G A x * alphaU G A (S.erase y) := by
          gcongr
          · exact cVal_nonneg _
          · exact hw_nn.2
    _ = (edgeWeightPos G A x * cVal (Nu G (setPA A x true) y).card + edgeWeightNeg G A x) *
          alphaU G A (S.erase y) := by ring
    _ ≤ cVal (Nu G A y).card * alphaU G A (S.erase y) :=
          mul_le_mul_of_nonneg_right hcombine hal_A

/-- Two vertices `u ≠ v` are `G^2`-independent if they are neither adjacent nor share a common neighbor. -/
def IsG2Independent (G : SGraph) (S : Finset (Fin G.numV)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    G.adj u v = false ∧ ∀ w : Fin G.numV, ¬ (G.adj u w = true ∧ G.adj w v = true)

/-- Subsets preserve `IsG2Independent`. -/
theorem IsG2Independent.subset {G : SGraph} {S₁ S₂ : Finset (Fin G.numV)}
    (h : IsG2Independent G S₂) (hsub : S₁ ⊆ S₂) : IsG2Independent G S₁ :=
  fun u hu v hv hne => h u (hsub hu) v (hsub hv) hne

/-- **Theorem 6 (`theorem6_scdt_weight_le_alphaU`):** For every node `u` of an `SCDTree` and
`G^2`-independent `S` containing no vertex forced to `1` by `A_u`, `weight(P_u(S)) ≤ α_u(S)`. -/
theorem theorem6_scdt_weight_le_alphaU {G : SGraph} :
    ∀ {A : PartialAssign G.numV} (T : SCDTree G A) (S : Finset (Fin G.numV)),
      IsG2Independent G S → (∀ s ∈ S, ¬ forcedToOne G A s) →
      weightPu T S ≤ alphaU G A S
  | A, .leaf hsat hfull, S, _, _ => by
      by_cases hdom : ∃ s ∈ S, A s ≠ none
      · obtain ⟨s, hs, hAs⟩ := hdom
        rw [weightPu_eq_zero_of_assigned (.leaf hsat hfull) hs hAs]
        exact alphaU_nonneg G A S
      · have hS : S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro s hs
          have h1 : A s = none := not_not.mp fun hne => hdom ⟨s, hs, hne⟩
          have h2 := hfull s
          rw [h1] at h2; cases h2
        subst hS
        rw [weightPu_eq_card_div, alphaU, Finset.prod_empty]
        have hflt : (phiSatSet G A).filter
            (fun a => decide (∀ s ∈ (∅ : Finset (Fin G.numV)), A s = none ∧ a s = true)) =
            phiSatSet G A := by ext a; simp
        rw [hflt, div_self (ne_of_gt (Nat.cast_pos.mpr hsat))]
  | A, .forcedBranch hsat x hx hzero pc, S, hind, hnfS => by
      by_cases hdom : ∃ s ∈ S, A s ≠ none
      · obtain ⟨s, hs, hAs⟩ := hdom
        rw [weightPu_eq_zero_of_assigned (.forcedBranch hsat x hx hzero pc) hs hAs]
        exact alphaU_nonneg G A S
      · have hx_forced : forcedToOne G A x :=
          (forcedToOne_iff_neg_card_eq_zero hsat hx).mpr hzero
        have hxS : x ∉ S := fun hmem => hnfS x hmem hx_forced
        have hnf_pc : ∀ s ∈ S, ¬ forcedToOne G (setPA A x true) s := by
          intro s hs ⟨hsp, z, hadj, hzp⟩
          have hAs : A s = none := not_not.mp fun hne => hdom ⟨s, hs, hne⟩
          have hzx : z ≠ x := fun h => by subst h; simp [setPA] at hzp
          simp only [setPA, hzx, ↓reduceIte] at hzp
          exact hnfS s hs ⟨hAs, z, hadj, hzp⟩
        have ih := theorem6_scdt_weight_le_alphaU pc S hind hnf_pc
        rw [lemma15_weightPu_forced hsat hx hzero pc hxS]
        exact le_trans ih (lemma12_alphaU_mono (extendsPA_setPA hx true) S)
  | A, .splitBranch hsat x hx hposN pc nc, S, hind, hnfS => by
      by_cases hdom : ∃ s ∈ S, A s ≠ none
      · obtain ⟨s, hs, hAs⟩ := hdom
        rw [weightPu_eq_zero_of_assigned (.splitBranch hsat x hx hposN pc nc) hs hAs]
        exact alphaU_nonneg G A S
      · have hnf_x : ¬ forcedToOne G A x := by
          intro hf
          have hz := (forcedToOne_iff_neg_card_eq_zero hsat hx).mp hf
          omega
        have hnf_pos : ∀ (S' : Finset (Fin G.numV)), S' ⊆ S →
            ∀ s ∈ S', ¬ forcedToOne G (setPA A x true) s := by
          intro S' hsub s hs ⟨_, z, hadj, hzp⟩
          have hAs : A s = none := not_not.mp fun hne => hdom ⟨s, hsub hs, hne⟩
          have hzx : z ≠ x := fun h => by subst h; simp [setPA] at hzp
          simp only [setPA, hzx, ↓reduceIte] at hzp
          exact hnfS s (hsub hs) ⟨hAs, z, hadj, hzp⟩
        by_cases hxS : x ∈ S
        · rw [lemma16_weightPu_split hsat hx hposN pc nc hxS]
          have ih := theorem6_scdt_weight_le_alphaU pc (S.erase x)
            (hind.subset (Finset.erase_subset x S)) (hnf_pos _ (Finset.erase_subset x S))
          have hw := (edgeWeight_nonneg G A x).1
          exact le_trans (mul_le_mul_of_nonneg_left ih hw)
            (lemma13_pos_step hsat hx hnf_x hxS)
        · by_cases hnbr : ∃ y ∈ S, G.adj x y = true
          · obtain ⟨y, hyS, hadj⟩ := hnbr
            have hy : A y = none := not_not.mp fun hne => hdom ⟨y, hyS, hne⟩
            have hnf_neg : ∀ s ∈ S.erase y, ¬ forcedToOne G (setPA A x false) s := by
              intro s hs ⟨_, z, hsz, hzn⟩
              have hs_in := (Finset.mem_erase.mp hs).2
              have hsy : s ≠ y := (Finset.mem_erase.mp hs).1
              have hAs : A s = none := not_not.mp fun hne => hdom ⟨s, hs_in, hne⟩
              by_cases hzx : z = x
              · subst hzx
                have hzs : G.adj z s = true := by rw [G.symm]; exact hsz
                have hadj_y : G.adj y z = true := by rw [G.symm]; exact hadj
                exact (hind y hyS s hs_in hsy.symm).2 z ⟨hadj_y, hzs⟩
              · simp only [setPA, hzx, ↓reduceIte] at hzn
                exact hnfS s hs_in ⟨hAs, z, hsz, hzn⟩
            have ih_p := theorem6_scdt_weight_le_alphaU pc S hind (hnf_pos S Finset.Subset.rfl)
            have ih_n := theorem6_scdt_weight_le_alphaU nc (S.erase y)
              (hind.subset (Finset.erase_subset y S)) hnf_neg
            have hw := edgeWeight_nonneg G A x
            rw [lemma17_weightPu_neighbor hsat hx hposN pc nc hxS hyS hadj hy]
            have hmul : edgeWeightPos G A x * weightPu pc S +
                edgeWeightNeg G A x * weightPu nc (S.erase y) ≤
                edgeWeightPos G A x * alphaU G (setPA A x true) S +
                edgeWeightNeg G A x * alphaU G (setPA A x false) (S.erase y) := by
              gcongr
              · exact hw.1
              · exact hw.2
            exact le_trans hmul (lemma14_neighbor_step hsat hx hnf_x hxS hyS hadj hy)
          · have hnf_neg : ∀ s ∈ S, ¬ forcedToOne G (setPA A x false) s := by
              intro s hs ⟨_, z, hsz, hzn⟩
              have hAs : A s = none := not_not.mp fun hne => hdom ⟨s, hs, hne⟩
              by_cases hzx : z = x
              · subst hzx; rw [G.symm] at hsz; exact hnbr ⟨s, hs, hsz⟩
              · simp only [setPA, hzx, ↓reduceIte] at hzn
                exact hnfS s hs ⟨hAs, z, hsz, hzn⟩
            have ih_p := theorem6_scdt_weight_le_alphaU pc S hind (hnf_pos S Finset.Subset.rfl)
            have ih_n := theorem6_scdt_weight_le_alphaU nc S hind hnf_neg
            have hm_p := lemma12_alphaU_mono (extendsPA_setPA hx true) S (G := G)
            have hm_n := lemma12_alphaU_mono (extendsPA_setPA hx false) S (G := G)
            have hw := edgeWeight_nonneg G A x
            have hsum := edgeWeightPos_add_neg hsat hx
            rw [lemma15_weightPu_split hsat hx hposN pc nc hxS]
            calc edgeWeightPos G A x * weightPu pc S + edgeWeightNeg G A x * weightPu nc S
                ≤ edgeWeightPos G A x * alphaU G A S + edgeWeightNeg G A x * alphaU G A S := by
                    have hp' := le_trans ih_p hm_p
                    have hn' := le_trans ih_n hm_n
                    gcongr
                    · exact hw.1
                    · exact hw.2
              _ = (edgeWeightPos G A x + edgeWeightNeg G A x) * alphaU G A S := by ring
              _ = alphaU G A S := by rw [hsum, one_mul]

/-- Number of unassigned variables in `A`. -/
private def unassignedCount {n : Nat} (A : PartialAssign n) : Nat :=
  (Finset.univ.filter fun v : Fin n => (A v).isNone).card

private theorem unassignedCount_setPA_lt {n : Nat} {A : PartialAssign n} {x : Fin n}
    (hx : A x = none) (b : Bool) :
    unassignedCount (setPA A x b) < unassignedCount A := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hv ⊢
    by_cases hvx : v = x
    · subst hvx; simp [setPA] at hv
    · simpa [setPA, hvx] using hv
  · intro heq
    have hx_mem : x ∈ Finset.univ.filter fun v : Fin n => (A v).isNone := by
      simp [hx]
    rw [← heq] at hx_mem
    simp [setPA] at hx_mem

/-- Canonical constructive construction of a `SCDTree G A` from any satisfiable partial
assignment `A`. -/
noncomputable def buildSCDT (G : SGraph) :
    (A : PartialAssign G.numV) → 0 < (phiSatSet G A).card → SCDTree G A
  | A, hsat =>
      if hfull : ∀ v : Fin G.numV, (A v).isSome = true then
        .leaf hsat hfull
      else
        have hex : ∃ v : Fin G.numV, A v = none := by
          by_contra hnone
          apply hfull
          intro v
          cases hAv : A v with
          | none => exact False.elim (hnone ⟨v, hAv⟩)
          | some _ => rfl
        let x := Classical.choose hex
        have hx : A x = none := Classical.choose_spec hex
        have hposP : 0 < (phiSatSet G (setPA A x true)).card := by
          have := phiSatSet_card_le_two_mul_pos hx
          omega
        have _hltP : unassignedCount (setPA A x true) < unassignedCount A :=
          unassignedCount_setPA_lt hx true
        if hzero : (phiSatSet G (setPA A x false)).card = 0 then
          .forcedBranch hsat x hx hzero (buildSCDT G (setPA A x true) hposP)
        else
          have hposN : 0 < (phiSatSet G (setPA A x false)).card := Nat.pos_of_ne_zero hzero
          have _hltN : unassignedCount (setPA A x false) < unassignedCount A :=
            unassignedCount_setPA_lt hx false
          .splitBranch hsat x hx hposN (buildSCDT G (setPA A x true) hposP)
            (buildSCDT G (setPA A x false) hposN)
termination_by A _ => unassignedCount A

/-- Root `SCDTree` for `ϕ(G)` at the empty partial assignment. -/
noncomputable def buildRootSCDT (G : SGraph) : SCDTree G (emptyPA G.numV) :=
  buildSCDT G (emptyPA G.numV) (by rw [phiSatSet_emptyPA]; exact phiSet_card_pos G)

/-! ## Section 4: Greedy `G^2`-Independent Extraction (`[L897]`), Pure-`ℚ` Bernoulli Bound, & `Theorem 4` -/

/-- Closed `G^2`-neighborhood `N_2[v]` (distance `≤ 2` from `v`, deduplicated at `v`). -/
def ball2 (G : SGraph) (v : Fin G.numV) : Finset (Fin G.numV) :=
  insert v (G.neighbors v ∪ (G.neighbors v).biUnion fun w => (G.neighbors w).erase v)

/-- `v` belongs to `ball2 G v`. -/
theorem mem_ball2_self (G : SGraph) (v : Fin G.numV) : v ∈ ball2 G v :=
  Finset.mem_insert_self v _

/-- Upper bound `|(ball2 G v)| ≤ d ^ 2 + 1` in a graph with max degree `d`. -/
theorem ball2_card_le {G : SGraph} {d : Nat} (hd : G.HasMaxDeg d) (v : Fin G.numV) :
    (ball2 G v).card ≤ d ^ 2 + 1 := by
  have h1 : (G.neighbors v).card ≤ d := hd v
  have h2 : ((G.neighbors v).biUnion fun w => (G.neighbors w).erase v).card ≤ d * (d - 1) := by
    calc ((G.neighbors v).biUnion fun w => (G.neighbors w).erase v).card
        ≤ ∑ w ∈ G.neighbors v, ((G.neighbors w).erase v).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighbors v, (d - 1) := by
            apply Finset.sum_le_sum
            intro w hw
            have hvw : v ∈ G.neighbors w :=
              SGraph.mem_neighbors.mpr (by rw [G.symm]; exact SGraph.mem_neighbors.mp hw)
            rw [Finset.card_erase_of_mem hvw]
            exact Nat.sub_le_sub_right (hd w) 1
      _ = (G.neighbors v).card * (d - 1) := sum_const_nat _ _
      _ ≤ d * (d - 1) := Nat.mul_le_mul_right _ h1
  have h3 : (ball2 G v).card ≤ 1 + (d + d * (d - 1)) := by
    calc (ball2 G v).card
        ≤ (G.neighbors v ∪ (G.neighbors v).biUnion fun w => (G.neighbors w).erase v).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ ((G.neighbors v).card +
            ((G.neighbors v).biUnion fun w => (G.neighbors w).erase v).card) + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ 1 + (d + d * (d - 1)) := by omega
  cases d with
  | zero => simpa using h3
  | succ k =>
      have heq : 1 + ((k + 1) + (k + 1) * ((k + 1) - 1)) = (k + 1) ^ 2 + 1 := by
        simp only [Nat.add_sub_cancel]; ring
      omega

/-- Greedy `G^2`-independent set extracted from `W`. -/
noncomputable def greedyG2Indep (G : SGraph) (W : Finset (Fin G.numV)) : Finset (Fin G.numV) :=
  if hne : W.Nonempty then
    let v := Classical.choose hne
    have _hlt : (W \ ball2 G v).card < W.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
      have hv : v ∈ W \ ball2 G v := heq.symm ▸ Classical.choose_spec hne
      exact (Finset.mem_sdiff.mp hv).2 (mem_ball2_self G v)
    insert v (greedyG2Indep G (W \ ball2 G v))
  else
    ∅
termination_by W.card

/-- Properties of `greedyG2Indep`: subset of `W`, `G^2`-independent, and size `|S| ≥ |W| / (d^2 + 1)`. -/
theorem greedyG2Indep_spec {G : SGraph} {d : Nat} (hd : G.HasMaxDeg d)
    (W : Finset (Fin G.numV)) :
    greedyG2Indep G W ⊆ W ∧
    IsG2Independent G (greedyG2Indep G W) ∧
    W.card ≤ (d ^ 2 + 1) * (greedyG2Indep G W).card := by
  suffices h : ∀ (m : Nat) (W : Finset (Fin G.numV)), W.card = m →
      greedyG2Indep G W ⊆ W ∧
      IsG2Independent G (greedyG2Indep G W) ∧
      W.card ≤ (d ^ 2 + 1) * (greedyG2Indep G W).card from h W.card W rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro W hm
      subst hm
      by_cases hne : W.Nonempty
      · let v := Classical.choose hne
        have hv : v ∈ W := Classical.choose_spec hne
        have hlt : (W \ ball2 G v).card < W.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have hv' : v ∈ W \ ball2 G v := heq.symm ▸ hv
          exact (Finset.mem_sdiff.mp hv').2 (mem_ball2_self G v)
        obtain ⟨hsub', hind', hcard'⟩ := ih _ hlt (W \ ball2 G v) rfl
        have hrec : greedyG2Indep G W = insert v (greedyG2Indep G (W \ ball2 G v)) := by
          conv_lhs => rw [greedyG2Indep]
          simp [hne, v]
        rw [hrec]
        have hsub : insert v (greedyG2Indep G (W \ ball2 G v)) ⊆ W := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv
          · exact (Finset.mem_sdiff.mp (hsub' hx')).1
        have hv_notin : v ∉ greedyG2Indep G (W \ ball2 G v) := fun h =>
          (Finset.mem_sdiff.mp (hsub' h)).2 (mem_ball2_self G v)
        have hnot_ball2 : ∀ x ∈ greedyG2Indep G (W \ ball2 G v), x ∉ ball2 G v := fun x hx =>
          (Finset.mem_sdiff.mp (hsub' hx)).2
        have hpair : ∀ x ∈ greedyG2Indep G (W \ ball2 G v),
            G.adj v x = false ∧ ∀ w, ¬ (G.adj v w = true ∧ G.adj w x = true) := by
          intro x hx
          have hxb := hnot_ball2 x hx
          refine ⟨?_, ?_⟩
          · cases hadj : G.adj v x with
            | false => rfl
            | true =>
                exfalso; apply hxb
                exact Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (SGraph.mem_neighbors.mpr hadj))
          · rintro w ⟨hvw, hwx⟩
            apply hxb
            by_cases hxv : x = v
            · rw [hxv]; exact mem_ball2_self G v
            · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_))
              exact ⟨w, SGraph.mem_neighbors.mpr hvw,
                Finset.mem_erase.mpr ⟨hxv, SGraph.mem_neighbors.mpr hwx⟩⟩
        have hind : IsG2Independent G (insert v (greedyG2Indep G (W \ ball2 G v))) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact False.elim (hab rfl)
          · exact hpair b hb'
          · obtain ⟨hadj, hcm⟩ := hpair a ha'
            refine ⟨by rw [G.symm]; exact hadj, ?_⟩
            rintro w ⟨haw, hwb⟩
            exact hcm w ⟨by rw [G.symm]; exact hwb, by rw [G.symm]; exact haw⟩
          · exact hind' a ha' b hb' hab
        have hw_le : W.card ≤ (W \ ball2 G v).card + (ball2 G v).card := by
          have hsubW : W ⊆ (W \ ball2 G v) ∪ ball2 G v := fun x hx => by
            by_cases hxb : x ∈ ball2 G v
            · exact Finset.mem_union_right _ hxb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
          exact le_trans (Finset.card_le_card hsubW) (Finset.card_union_le _ _)
        have hball := ball2_card_le hd v
        have hcard : W.card ≤ (d ^ 2 + 1) * (insert v (greedyG2Indep G (W \ ball2 G v))).card := by
          rw [Finset.card_insert_of_notMem hv_notin, Nat.mul_succ]
          omega
        exact ⟨hsub, hind, hcard⟩
      · have hemp : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hemp
        have hrec : greedyG2Indep G ∅ = ∅ := by
          conv_lhs => rw [greedyG2Indep]
          simp [hne]
        simp [hrec, IsG2Independent]

private theorem bernoulli_rat (x : ℚ) (hx : 0 ≤ x) : ∀ m : Nat, 1 + (m : ℚ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_rat x hx m
      have hx2 : 0 ≤ (m : ℚ) * x * x := by positivity
      calc 1 + ((m + 1 : Nat) : ℚ) * x
          = (1 + (m : ℚ) * x) + x := by push_cast; ring
        _ ≤ (1 + (m : ℚ) * x) * (1 + x) := by linarith
        _ ≤ (1 + x) ^ m * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + x) ^ (m + 1) := by rw [pow_succ]

/-- Pure-`ℚ` Bernoulli inequality: `(1 - 1 / m) ^ m ≤ 1 / 2` for every `m ≥ 2`. -/
theorem one_sub_inv_pow_le_half {m : Nat} (hm : 2 ≤ m) :
    (1 - (1 : ℚ) / m) ^ m ≤ 1 / 2 := by
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
  let x : ℚ := 1 / ((m : ℚ) - 1)
  have hx_nn : 0 ≤ x := by positivity
  have h1x_eq : 1 + x = (m : ℚ) / ((m : ℚ) - 1) := by
    rw [show x = 1 / ((m : ℚ) - 1) from rfl, one_add_div (ne_of_gt hm1_pos)]
    congr 1; ring
  have hprod1 : (1 - (1 : ℚ) / m) * (1 + x) = 1 := by
    rw [h1x_eq, one_sub_div (ne_of_gt hm_pos), div_mul_div_cancel₀ (ne_of_gt hm_pos),
      div_self (ne_of_gt hm1_pos)]
  have hprod_pow : (1 - (1 : ℚ) / m) ^ m * (1 + x) ^ m = 1 := by
    rw [← mul_pow, hprod1, one_pow]
  have hbern := bernoulli_rat x hx_nn m
  have hbern2 : (2 : ℚ) ≤ (1 + x) ^ m := by
    have hm_le : (1 : ℚ) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
      rw [one_le_div hm1_pos]; linarith
    have hmul_eq : (m : ℚ) * x = (m : ℚ) / ((m : ℚ) - 1) := by ring
    linarith
  have hsub_nn : 0 ≤ (1 - (1 : ℚ) / m) ^ m := by
    have : 0 ≤ 1 - (1 : ℚ) / m := by
      have : (1 : ℚ) / m ≤ 1 := by rw [div_le_one hm_pos]; linarith
      linarith
    exact pow_nonneg this m
  have h2le : 2 * (1 - (1 : ℚ) / m) ^ m ≤ 1 := by
    calc 2 * (1 - (1 : ℚ) / m) ^ m
        ≤ (1 + x) ^ m * (1 - (1 : ℚ) / m) ^ m := mul_le_mul_of_nonneg_right hbern2 hsub_nn
      _ = 1 := by rw [mul_comm]; exact hprod_pow
  linarith

/-- Explicit integer constant `B(d) = (d^2 + 1) * 2 ^ (2 * d + 1)` for `Theorem 4`. -/
def scdtBoundDivisor (d : Nat) : Nat :=
  (d ^ 2 + 1) * 2 ^ (2 * d + 1)

/-- `scdtBoundDivisor d` is always strictly positive. -/
theorem scdtBoundDivisor_pos (d : Nat) : 0 < scdtBoundDivisor d :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega : 0 < 2))

/-- **Theorem 4 (`theorem4_solution_counting_bound`):** For every graph `G` with maximum degree `≤ d`
and every vertex subset `U ⊆ V(G)`, forcing all variables in `U` to `1` reduces the satisfying-assignment
count of `ϕ(G)` by at least `2 ^ (|U| / B(d))`, i.e.,
`|ϕ(G) ← U| * 2 ^ (|U| / B(d)) ≤ |ϕ(G)|` with `B(d) = (d^2 + 1) * 2 ^ (2 * d + 1)`. -/
theorem theorem4_solution_counting_bound {G : SGraph} {d : Nat} (hd : G.HasMaxDeg d)
    (U : Finset (Fin G.numV)) :
    (phiRestrict G U).card * 2 ^ (U.card / scdtBoundDivisor d) ≤ (phiSet G).card := by
  obtain ⟨hS_sub, hS_ind, hS_card⟩ := greedyG2Indep_spec hd U
  let S := greedyG2Indep G U
  have h_res_le : (phiRestrict G U).card ≤ (phiRestrict G S).card := by
    apply Finset.card_le_card
    intro a ha
    simp only [phiRestrict, Finset.mem_filter, decide_eq_true_eq] at ha ⊢
    exact ⟨ha.1, fun s hs => ha.2 s (hS_sub hs)⟩
  let T := buildRootSCDT G
  have hnf_empty : ∀ s ∈ S, ¬ forcedToOne G (emptyPA G.numV) s := fun s _ ⟨_, z, _, hz⟩ => by
    simp [emptyPA] at hz
  have ht6 := theorem6_scdt_weight_le_alphaU T S hS_ind hnf_empty
  have hwp : weightPu T S = ((phiRestrict G S).card : ℚ) / ((phiSet G).card : ℚ) := by
    rw [weightPu_eq_card_div, ← phiRestrict_eq_phiSatSet_filter, phiSatSet_emptyPA]
  have hal_le : alphaU G (emptyPA G.numV) S ≤ (cVal d) ^ S.card := by
    have hprod : alphaU G (emptyPA G.numV) S ≤ ∏ _s ∈ S, cVal d := by
      apply prod_le_prod_rat S _ _ (fun _ _ => cVal_nonneg _)
      intro s _
      apply cVal_mono
      have hsub_n : Nu G (emptyPA G.numV) s ⊆ G.neighbors s := Finset.filter_subset _ _
      exact le_trans (Finset.card_le_card hsub_n) (hd s)
    simpa [Finset.prod_const] using hprod
  let m : Nat := 2 ^ (2 * d + 1)
  have hm : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  let q : Nat := U.card / scdtBoundDivisor d
  have hqm : q * m ≤ S.card := by
    have hmul : q * scdtBoundDivisor d ≤ U.card := Nat.div_mul_le_self _ _
    have h2 : (d ^ 2 + 1) * (q * m) ≤ (d ^ 2 + 1) * S.card := by
      calc (d ^ 2 + 1) * (q * m)
          = q * scdtBoundDivisor d := by simp [scdtBoundDivisor, m]; ring
        _ ≤ U.card := hmul
        _ ≤ (d ^ 2 + 1) * S.card := hS_card
    exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos _)
  have hcVal_eq : cVal d = 1 - (1 : ℚ) / m := by
    rw [cVal]
    push_cast [m]
    rw [one_div, one_div, inv_pow]
  have hpow_le : (cVal d) ^ S.card ≤ (1 / 2 : ℚ) ^ q := by
    have hc_nn : 0 ≤ cVal d := cVal_nonneg d
    have hc_le1 : cVal d ≤ 1 := cVal_le_one d
    have hstep1 : (cVal d) ^ S.card ≤ (cVal d) ^ (q * m) := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hqm
      rw [hr, pow_add]
      have hr_le : (cVal d) ^ r ≤ 1 := pow_le_one₀ hc_nn hc_le1
      have hqm_nn : 0 ≤ (cVal d) ^ (q * m) := pow_nonneg hc_nn _
      simpa using mul_le_mul_of_nonneg_left hr_le hqm_nn
    have hstep2 : (cVal d) ^ (q * m) ≤ (1 / 2 : ℚ) ^ q := by
      rw [mul_comm, pow_mul, hcVal_eq]
      exact pow_le_pow_left₀ (pow_nonneg (by rw [← hcVal_eq]; exact hc_nn) m)
        (one_sub_inv_pow_le_half hm) q
    exact le_trans hstep1 hstep2
  have hrat : ((phiRestrict G S).card : ℚ) / ((phiSet G).card : ℚ) ≤ (1 / 2 : ℚ) ^ q :=
    le_trans (by rw [← hwp]; exact le_trans ht6 hal_le) hpow_le
  have hphi_pos : (0 : ℚ) < ((phiSet G).card : ℚ) := Nat.cast_pos.mpr (phiSet_card_pos G)
  have hpow2_pos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
  have hrat_mul : ((phiRestrict G S).card : ℚ) * (2 : ℚ) ^ q ≤ ((phiSet G).card : ℚ) := by
    rw [div_le_iff₀ hphi_pos, one_div, inv_pow] at hrat
    have h := mul_le_mul_of_nonneg_right hrat (le_of_lt hpow2_pos)
    calc ((phiRestrict G S).card : ℚ) * (2 : ℚ) ^ q
        = ((phiRestrict G S).card : ℚ) * (2 : ℚ) ^ q := rfl
      _ ≤ ((2 : ℚ) ^ q)⁻¹ * ((phiSet G).card : ℚ) * (2 : ℚ) ^ q := h
      _ = ((phiSet G).card : ℚ) := by
            rw [mul_comm (((2 : ℚ) ^ q)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow2_pos),
              mul_one]
  have hnat_S : (phiRestrict G S).card * 2 ^ q ≤ (phiSet G).card := by
    exact_mod_cast hrat_mul
  exact le_trans (Nat.mul_le_mul_right _ h_res_le) hnat_S

end PNP.SolutionCountingDecisionTreeCore
