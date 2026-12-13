/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PropositionalRamseyCore
import PNP.BGHMPChvatalGomoryProtectionCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Fractional Graphs & Overlapping-Coordinate Chvátal–Gomory Protection (`Lau12` Lemmas 5–6)

Formalizes the fractional-graph protection machinery of Massimo Lauria,
*A Rank Lower Bound for Cutting Planes Proofs of Ramsey's Theorem* (*ACM Trans. Comput. Theory*
8(3):2016, `doi:10.1145/2903266`; *SAT 2013*, LNCS 7962, pp. 299–309,
`doi:10.1007/978-3-642-39071-5_26`; *ECCC TR12-124*, 2012):

1. **Section 1 — Ordered Edge `Finset`s & Symmetric Edge Evaluation:**
   Bijects `Fin (ramseyNumVars N)` with `orderedPairsFinset Finset.univ` and rewrites `dotQ c x`
   via `symCoeff` and `symEdgeVal`.
2. **Section 2 — Fractional Graphs (`Def 3`), Complementary Pair Extensions & `ProtectionSet`
   (`Def 4`, Repaired `[LAU12-E1]`):**
   Defines `IsFracGraphOn I x`, `IsCompPairExt` with the repaired `[LAU12-E1]` overlap condition
   `1 ≤ ({a, b} ∩ {u, v}).card` (fixing the paper's strict `> 1` typo that dropped all `2|I|`
   cross-edges), and `IsProtectionSet I x S`.
3. **Section 3 — Repaired `Lemma 5` (Linear-Form Shift Parity):**
   Shows `2 * (dotQ c x' - dotQ c x)` is an integer congruent mod `2` to
   `symCoeff c u v + crossSum c I u + crossSum c I v`, giving an odd-parity rounding witness.
4. **Section 4 — `[LAU12-E5]` `J₀ / J₁` Even-Parity Theorem & Formalized Counterexamples:**
   Proves even-`|J|` integrality of `dotQ c x` when all pairs have even shift parity, plus
   formalized counterexamples for odd `|J| = 3` (parity lemma and `Lemma 6`) and empty `J = ∅`
   (confirming the mandatory `2 ≤ (Finset.univ \ I).card` guard).
5. **Section 5 — `[LAU12-E3]` `CGClosure`/`ConicClosure` Alignment & `Lemma 6`:**
   Proves `lau12_lemma6_cgProtected`, aligns `CGStep` with `ConicClosure.holdsQ`, and establishes
   `lau12_lemma6_overlapping_protection` (`CGPolytope r P → CGPolytope (r + 1) P`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Lau12FractionalGraphProtectionCore

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.BGHMPChvatalGomoryProtectionCore
open PNP.PropositionalRamseyCore

/-! ## Section 1: Ordered Edge `Finset`s & Symmetric Edge Evaluation -/

/-- The `Finset` of strictly ordered vertex pairs `(u, v)` (`u.val < v.val`) inside `S`. -/
def orderedPairsFinset {N : Nat} (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (S ×ˢ S).filter (fun p => p.1.val < p.2.val)

/-- Membership characterization for `orderedPairsFinset`. -/
@[simp] theorem mem_orderedPairsFinset {N : Nat} {S : Finset (Fin N)} {p : Fin N × Fin N} :
    p ∈ orderedPairsFinset S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.val < p.2.val := by
  simp [orderedPairsFinset, and_assoc]

/-- Canonical ordered-pair orientation of two vertices `a, b : Fin N`. -/
def unorderedPairEdge {N : Nat} (a b : Fin N) : Fin N × Fin N :=
  if a.val < b.val then (a, b) else (b, a)

/-- Equality characterization for `unorderedPairEdge`. -/
theorem unorderedPairEdge_eq_iff {N : Nat} {a b c d : Fin N} :
    unorderedPairEdge a b = unorderedPairEdge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  dsimp only [unorderedPairEdge]; split_ifs with h1 h2 h2 <;> simp only [Prod.mk.injEq]
  · exact ⟨Or.inl, fun h => h.elim id fun ⟨rfl, rfl⟩ => by omega⟩
  · exact ⟨Or.inr, fun h => h.elim (fun ⟨rfl, rfl⟩ => by omega) id⟩
  · exact ⟨fun ⟨h1', h2'⟩ => Or.inr ⟨h2', h1'⟩,
      fun h => h.elim (fun ⟨rfl, rfl⟩ => by omega) fun ⟨h1', h2'⟩ => ⟨h2', h1'⟩⟩
  · exact ⟨fun ⟨h1', h2'⟩ => Or.inl ⟨h2', h1'⟩, fun h => h.elim (fun ⟨h1', h2'⟩ => ⟨h2', h1'⟩)
      fun ⟨rfl, rfl⟩ => by have : a = b := Fin.ext (by omega); exact ⟨this.symm, this⟩⟩

/-- Distinct vertices `a, b ∈ S` orient into `orderedPairsFinset S`. -/
theorem unorderedPairEdge_mem {N : Nat} {S : Finset (Fin N)} {a b : Fin N}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    unorderedPairEdge a b ∈ orderedPairsFinset S := by
  dsimp only [unorderedPairEdge]
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · simp only [hlt, ↓reduceIte]; exact mem_orderedPairsFinset.mpr ⟨ha, hb, hlt⟩
  · have hnot : ¬ a.val < b.val := by omega
    simp only [hnot, ↓reduceIte]; exact mem_orderedPairsFinset.mpr ⟨hb, ha, hgt⟩

/-- Applying a symmetric binary function to `unorderedPairEdge a b` returns `f a b`. -/
theorem unorderedPairEdge_symm_apply {N : Nat} {α : Type*} (f : Fin N → Fin N → α)
    (hsym : ∀ u v, f u v = f v u) (a b : Fin N) :
    f (unorderedPairEdge a b).1 (unorderedPairEdge a b).2 = f a b := by
  dsimp only [unorderedPairEdge]; split_ifs <;> [rfl; exact hsym b a]

/-- Exact cardinality of `orderedPairsFinset S`: `Nat.choose S.card 2`. -/
theorem card_orderedPairsFinset {N : Nat} (S : Finset (Fin N)) :
    (orderedPairsFinset S).card = Nat.choose S.card 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [orderedPairsFinset]
  | insert a S ha ih =>
      let newE := S.image (fun b => unorderedPairEdge a b)
      have hdisj : Disjoint (orderedPairsFinset S) newE := Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨h1a, h1b, _⟩ := mem_orderedPairsFinset.mp h1
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
        dsimp only [unorderedPairEdge] at h1a h1b; split_ifs at h1a h1b <;> [exact ha h1a; exact ha h1b]
      have hunion : orderedPairsFinset (insert a S) = orderedPairsFinset S ∪ newE := by
        ext p; simp only [mem_orderedPairsFinset, Finset.mem_insert, Finset.mem_union,
          newE, Finset.mem_image]
        constructor
        · rintro ⟨h1 | h1, h2 | h2, hlt⟩
          · rw [h1, h2] at hlt; exact absurd hlt (Nat.lt_irrefl _)
          · exact Or.inr ⟨p.2, h2, by dsimp [unorderedPairEdge]; rw [← h1]; simp [hlt]⟩
          · exact Or.inr ⟨p.1, h1, by dsimp [unorderedPairEdge]; rw [← h2]; simp [show ¬ p.2.val < p.1.val by omega]⟩
          · exact Or.inl ⟨h1, h2, hlt⟩
        · rintro (⟨h1, h2, hlt⟩ | ⟨b, hb, rfl⟩)
          · exact ⟨Or.inr h1, Or.inr h2, hlt⟩
          · simpa only [mem_orderedPairsFinset, Finset.mem_insert] using
              unorderedPairEdge_mem (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hb)
                (fun h => ha (h ▸ hb))
      have hinj : Set.InjOn (fun b => unorderedPairEdge a b) (S : Set (Fin N)) :=
        fun _ _ b₂ hb₂ hEq => (unorderedPairEdge_eq_iff.mp hEq).elim And.right
          (fun ⟨h, _⟩ => absurd (h ▸ hb₂) ha)
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
        Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Symmetrized rational edge value of `x` on `{u, v}` (`0` on the diagonal `u = v`). -/
def symEdgeVal {N : Nat} (x : Fin (ramseyNumVars N) → ℚ) (u v : Fin N) : ℚ :=
  if h : u = v then 0 else x (symEdgeVar u v h)

/-- `symEdgeVal` is symmetric in `u` and `v`. -/
theorem symEdgeVal_symm {N : Nat} (x : Fin (ramseyNumVars N) → ℚ) (u v : Fin N) :
    symEdgeVal x u v = symEdgeVal x v u := by
  by_cases h : u = v <;> [(subst h; rfl); simp only [symEdgeVal, h, Ne.symm h, ↓reduceDIte, symEdgeVar_symm u v h]]

/-- On `u.val < v.val`, `symEdgeVal x u v` equals `x (edgeVar u v h)`. -/
theorem symEdgeVal_of_lt {N : Nat} (x : Fin (ramseyNumVars N) → ℚ) {u v : Fin N}
    (h : u.val < v.val) : symEdgeVal x u v = x (edgeVar u v h) := by
  simp only [symEdgeVal, show u ≠ v from fun he => Nat.ne_of_lt h (congrArg Fin.val he), ↓reduceDIte,
    symEdgeVar_of_lt u v h]

/-- Symmetrized integer normal coefficient `c` on `{u, v}` (`0` on the diagonal `u = v`). -/
def symCoeff {N : Nat} (c : Fin (ramseyNumVars N) → Int) (u v : Fin N) : Int :=
  if h : u = v then 0 else c (symEdgeVar u v h)

/-- `symCoeff` is symmetric in `u` and `v`. -/
theorem symCoeff_symm {N : Nat} (c : Fin (ramseyNumVars N) → Int) (u v : Fin N) :
    symCoeff c u v = symCoeff c v u := by
  by_cases h : u = v <;> [(subst h; rfl); simp only [symCoeff, h, Ne.symm h, ↓reduceDIte, symEdgeVar_symm u v h]]

/-- On `u.val < v.val`, `symCoeff c u v` equals `c (edgeVar u v h)`. -/
theorem symCoeff_of_lt {N : Nat} (c : Fin (ramseyNumVars N) → Int) {u v : Fin N}
    (h : u.val < v.val) : symCoeff c u v = c (edgeVar u v h) := by
  simp only [symCoeff, show u ≠ v from fun he => Nat.ne_of_lt h (congrArg Fin.val he), ↓reduceDIte,
    symEdgeVar_of_lt u v h]

/-- Decode an edge variable `e : Fin (ramseyNumVars N)` to its ordered vertex pair `(u, v)`. -/
def decodePair {N : Nat} (e : Fin (ramseyNumVars N)) : Fin N × Fin N := (decodeEdgeVar e).1

/-- Any sum over edge variables `Fin (ramseyNumVars N)` equals the sum over `orderedPairsFinset Finset.univ`. -/
theorem sum_edgeVars_eq_sum_orderedPairs {N : Nat} {α : Type*} [AddCommMonoid α]
    (f : Fin N → Fin N → α) :
    (∑ e : Fin (ramseyNumVars N), f (decodePair e).1 (decodePair e).2) =
      ∑ p ∈ orderedPairsFinset (Finset.univ : Finset (Fin N)), f p.1 p.2 :=
  Finset.sum_nbij (fun e => decodePair e)
    (fun e _ => mem_orderedPairsFinset.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (decodeEdgeVar e).2⟩)
    (fun e₁ _ e₂ _ h => by
      simp only [decodePair] at h
      have h1 := edgeVar_decodeEdgeVar e₁; have h2 := edgeVar_decodeEdgeVar e₂
      rw [← h1, ← h2]; apply Fin.ext
      simp only [edgeVar, congrArg Prod.fst h, congrArg Prod.snd h])
    (fun p hp => by
      obtain ⟨_, _, hlt⟩ := mem_orderedPairsFinset.mp hp
      exact ⟨edgeVar p.1 p.2 hlt, Finset.mem_univ _, by simp [decodePair]⟩)
    (fun _ _ => rfl)

/-- Express `dotQ c x` as a `Finset` sum over `orderedPairsFinset Finset.univ`. -/
theorem dotQ_eq_sum_orderedPairs {N : Nat} (c : Fin (ramseyNumVars N) → Int)
    (x : Fin (ramseyNumVars N) → ℚ) :
    dotQ c x = ∑ p ∈ orderedPairsFinset (Finset.univ : Finset (Fin N)),
      (symCoeff c p.1 p.2 : ℚ) * symEdgeVal x p.1 p.2 := by
  rw [dotQ_eq_sum, ← sum_edgeVars_eq_sum_orderedPairs
    (fun u v => (symCoeff c u v : ℚ) * symEdgeVal x u v)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlt := (decodeEdgeVar e).2
  rw [decodePair, symCoeff_of_lt c hlt, symEdgeVal_of_lt x hlt, edgeVar_decodeEdgeVar]

/-! ## Section 2: Fractional Graphs, Complementary Pair Extensions & `ProtectionSet` -/

/-- **Lauria Definition 3 (Fractional Graph on `I`):**
Every edge inside `I` lies in `{0, 1}`, and every edge with an endpoint outside `I` equals `1/2`. -/
def IsFracGraphOn {N : Nat} (I : Finset (Fin N)) (x : Fin (ramseyNumVars N) → ℚ) : Prop :=
  ∀ (u v : Fin N) (h : u.val < v.val),
    if u ∈ I ∧ v ∈ I then (x (edgeVar u v h) = 0 ∨ x (edgeVar u v h) = 1)
    else x (edgeVar u v h) = (1 : ℚ) / 2

/-- Every fractional graph is half-integral (`∈ {0, 1/2, 1}`). -/
theorem isFracGraphOn_halfIntegral {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x) : HalfIntegral x := fun e => by
  have h := hx (decodeEdgeVar e).1.1 (decodeEdgeVar e).1.2 (decodeEdgeVar e).2
  rw [edgeVar_decodeEdgeVar] at h
  split_ifs at h <;> [exact h.elim Or.inl (fun h1 => Or.inr (Or.inr h1)); exact Or.inr (Or.inl h)]

/-- Every fractional graph lies in `[0, 1]^n`. -/
theorem isFracGraphOn_inUnitCube {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x) : InUnitCube x :=
  halfIntegral_inUnitCube (isFracGraphOn_halfIntegral hx)

/-- Symmetric characterization of `IsFracGraphOn` on distinct vertices `u ≠ v`. -/
theorem isFracGraphOn_symEdgeVal {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x) {u v : Fin N} (hne : u ≠ v) :
    if u ∈ I ∧ v ∈ I then (symEdgeVal x u v = 0 ∨ symEdgeVal x u v = 1)
    else symEdgeVal x u v = (1 : ℚ) / 2 := by
  rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
  · rw [symEdgeVal_of_lt x hlt]; exact hx u v hlt
  · rw [symEdgeVal_symm, symEdgeVal_of_lt x hgt]; have h := hx v u hgt
    by_cases hI : u ∈ I ∧ v ∈ I
    · simpa only [hI, hI.2, hI.1, and_self, ↓reduceIte] using h
    · have hI' : ¬ (v ∈ I ∧ u ∈ I) := fun hc => hI ⟨hc.2, hc.1⟩
      simpa only [hI, hI', ↓reduceIte] using h

/-- The all-`1/2` point is a fractional graph on `∅`. -/
theorem allHalf_isFracGraphOn_empty (N : Nat) :
    IsFracGraphOn (∅ : Finset (Fin N)) (fun _ => (1 : ℚ) / 2) := fun _ _ _ => by simp

/-- **Repaired `[LAU12-E1]` Complementary Pair Extension (`IsCompPairExt`):**
Two fractional graphs `x', x''` on `I ∪ {u, v}` agree with `x` inside `I`, and for every edge
`{a, b} ⊆ I ∪ {u, v}` with `1 ≤ ({a, b} ∩ {u, v}).card` (repairing the paper's strict `> 1` typo),
`x_{a,b} = 1/2` and `x'_{a,b} = 1 - x''_{a,b}`. -/
def IsCompPairExt {N : Nat} (I : Finset (Fin N)) (x : Fin (ramseyNumVars N) → ℚ)
    (u v : Fin N) (x' x'' : Fin (ramseyNumVars N) → ℚ) : Prop :=
  IsFracGraphOn (insert u (insert v I)) x' ∧ IsFracGraphOn (insert u (insert v I)) x'' ∧
  (∀ a ∈ I, ∀ b ∈ I, a ≠ b →
    symEdgeVal x' a b = symEdgeVal x a b ∧ symEdgeVal x'' a b = symEdgeVal x a b) ∧
  (∀ a ∈ insert u (insert v I), ∀ b ∈ insert u (insert v I), a ≠ b →
    1 ≤ (({a, b} : Finset (Fin N)) ∩ ({u, v} : Finset (Fin N))).card →
    symEdgeVal x a b = (1 : ℚ) / 2 ∧ symEdgeVal x' a b = 1 - symEdgeVal x'' a b)

/-- **Concrete `[LAU12-E1]` Cross-Edge Witness:**
On `N = 3` (`I = {0}`, `{u, v} = {1, 2}`), cross-edge `{0, 1}` has `|{0, 1} ∩ {1, 2}| = 1`
(matching repaired `≥ 1` and missed by printed `> 1`), whereas `{1, 2}` has cardinality `2`. -/
theorem lau12_e1_cross_edge_card_witness :
    let u : Fin 3 := ⟨1, by decide⟩; let v : Fin 3 := ⟨2, by decide⟩; let a : Fin 3 := ⟨0, by decide⟩
    (({a, u} : Finset (Fin 3)) ∩ {u, v}).card = 1 ∧
    (({u, v} : Finset (Fin 3)) ∩ {u, v}).card = 2 := by decide

/-- Every complementary pair extension `(x', x'')` averages coordinatewise to `x`. -/
theorem isCompPairExt_add_eq_two_mul {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    {u v : Fin N} (_hu : u ∉ I) (_hv : v ∉ I)
    {x' x'' : Fin (ramseyNumVars N) → ℚ} (hext : IsCompPairExt I x u v x' x'') :
    ∀ e : Fin (ramseyNumVars N), x' e + x'' e = 2 * x e := fun e => by
  set a := (decodeEdgeVar e).1.1; set b := (decodeEdgeVar e).1.2
  have hlt : a.val < b.val := (decodeEdgeVar e).2
  have hne : a ≠ b := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
  rw [← edgeVar_decodeEdgeVar e, ← symEdgeVal_of_lt x' hlt, ← symEdgeVal_of_lt x'' hlt,
    ← symEdgeVal_of_lt x hlt]
  by_cases habI : a ∈ I ∧ b ∈ I
  · obtain ⟨h1, h2⟩ := hext.2.2.1 a habI.1 b habI.2 hne; rw [h1, h2]; ring
  · by_cases habI' : a ∈ insert u (insert v I) ∧ b ∈ insert u (insert v I)
    · have hinter : 1 ≤ (({a, b} : Finset (Fin N)) ∩ {u, v}).card := Finset.card_pos.mpr <| by
        by_cases haI : a ∈ I
        · have hbI : b ∉ I := fun hb => habI ⟨haI, hb⟩
          have hbuv : b = u ∨ b = v := by simp only [Finset.mem_insert, hbI, or_false] at habI'; exact habI'.2
          exact ⟨b, Finset.mem_inter.mpr ⟨by simp, by simpa using hbuv⟩⟩
        · have hauv : a = u ∨ a = v := by simp only [Finset.mem_insert, haI, or_false] at habI'; exact habI'.1
          exact ⟨a, Finset.mem_inter.mpr ⟨by simp, by simpa using hauv⟩⟩
      obtain ⟨hx_half, hcomp⟩ := hext.2.2.2 a habI'.1 b habI'.2 hne hinter; rw [hx_half, hcomp]; ring
    · have hx1 := isFracGraphOn_symEdgeVal hx hne; have hx'1 := isFracGraphOn_symEdgeVal hext.1 hne
      have hx''1 := isFracGraphOn_symEdgeVal hext.2.1 hne
      simp only [habI, habI', ↓reduceIte] at hx1 hx'1 hx''1; rw [hx1, hx'1, hx''1]; ring

/-- Midpoint dot-product identity: `dotQ c x' + dotQ c x'' = 2 * dotQ c x`. -/
theorem isCompPairExt_dotQ_avg {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    {u v : Fin N} (hu : u ∉ I) (hv : v ∉ I)
    {x' x'' : Fin (ramseyNumVars N) → ℚ} (hext : IsCompPairExt I x u v x' x'')
    (c : Fin (ramseyNumVars N) → Int) :
    dotQ c x' + dotQ c x'' = 2 * dotQ c x := by
  have hpt := isCompPairExt_add_eq_two_mul hx hu hv hext
  rw [dotQ_eq_sum, dotQ_eq_sum, dotQ_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by
    calc (c e : ℚ) * x' e + (c e : ℚ) * x'' e = (c e : ℚ) * (x' e + x'' e) := by ring
      _ = 2 * ((c e : ℚ) * x e) := by rw [hpt e]; ring

/-- **Lauria Definition 4 (Protection Set for a Fractional Graph):**
For every distinct `u, v ∉ I`, `S` contains a complementary pair extension `(x', x'')` of `x`. -/
def IsProtectionSet {N : Nat} (I : Finset (Fin N)) (x : Fin (ramseyNumVars N) → ℚ)
    (S : (Fin (ramseyNumVars N) → ℚ) → Prop) : Prop :=
  ∀ u v : Fin N, u ∉ I → v ∉ I → u ≠ v →
    ∃ x' x'' : Fin (ramseyNumVars N) → ℚ, S x' ∧ S x'' ∧ IsCompPairExt I x u v x' x''

/-! ## Section 3: Repaired `[LAU12-E1]` `Lemma 5` (Linear-Form Shift Parity) -/

/-- Sum of normal coefficients on cross-edges between `u` and `I` (`b_u := ∑_{a ∈ I} c_{a,u}`). -/
def crossSum {N : Nat} (c : Fin (ramseyNumVars N) → Int) (I : Finset (Fin N)) (u : Fin N) : Int :=
  ∑ a ∈ I, symCoeff c a u

private theorem sum_int_mod_two_congr {α : Type*} (s : Finset α) (f g : α → Int)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) : (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have := h a (Finset.mem_insert_self a s); have := ih fun x hx => h x (Finset.mem_insert_of_mem hx); omega

private theorem signedBit_spec (q : ℚ) (hq : q = 0 ∨ q = 1) :
    2 * q - 1 = ((if q = 1 then (1 : Int) else -1 : Int) : ℚ) := by rcases hq with rfl | rfl <;> norm_num

private theorem signedBit_mul_mod_two (k : Int) (q : ℚ) :
    (k * (if q = 1 then (1 : Int) else -1)) % 2 = k % 2 := by split_ifs <;> omega

/-- **Repaired `[LAU12-E1]` Lauria Lemma 5 (Parity of Linear-Form Shift on a Pair Extension):**
For any complementary pair extension `(x', x'')` of `x` on `{u, v}` (`u, v ∉ I`, `u ≠ v`),
`2 * (dotQ c x' - dotQ c x)` is an integer congruent mod `2` to
`symCoeff c u v + crossSum c I u + crossSum c I v`. -/
theorem lau12_lemma5_shift_parity {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    {u v : Fin N} (hu : u ∉ I) (hv : v ∉ I) (hne : u ≠ v)
    {x' x'' : Fin (ramseyNumVars N) → ℚ} (hext : IsCompPairExt I x u v x' x'')
    (c : Fin (ramseyNumVars N) → Int) :
    ∃ D : Int,
      (2 : ℚ) * (dotQ c x' - dotQ c x) = (D : ℚ) ∧
      D % 2 = (symCoeff c u v + crossSum c I u + crossSum c I v) % 2 := by
  classical
  let sgn : Fin N → Fin N → Int := fun a b => if symEdgeVal x' a b = 1 then 1 else -1
  let D : Int := symCoeff c u v * sgn u v +
    (∑ a ∈ I, symCoeff c a u * sgn a u) + (∑ a ∈ I, symCoeff c a v * sgn a v)
  refine ⟨D, ?_, ?_⟩
  · let Eall := orderedPairsFinset (Finset.univ : Finset (Fin N))
    let g : Fin N × Fin N → ℚ := fun p =>
      (symCoeff c p.1 p.2 : ℚ) * (2 * symEdgeVal x' p.1 p.2 - 2 * symEdgeVal x p.1 p.2)
    have hdot : (2 : ℚ) * (dotQ c x' - dotQ c x) = ∑ p ∈ Eall, g p := by
      rw [dotQ_eq_sum_orderedPairs, dotQ_eq_sum_orderedPairs, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by dsimp only [g]; ring
    let Euv : Finset (Fin N × Fin N) := {unorderedPairEdge u v}
    let Eu := I.image (fun a => unorderedPairEdge a u); let Ev := I.image (fun a => unorderedPairEdge a v)
    let Enew := Euv ∪ (Eu ∪ Ev)
    have hsub : Enew ⊆ Eall := fun p hp => by
      simp only [Enew, Euv, Eu, Ev, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hp
      rcases hp with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact unorderedPairEdge_mem (Finset.mem_univ u) (Finset.mem_univ v) hne
      · exact unorderedPairEdge_mem (Finset.mem_univ a) (Finset.mem_univ u) (fun h => hu (h ▸ ha))
      · exact unorderedPairEdge_mem (Finset.mem_univ a) (Finset.mem_univ v) (fun h => hv (h ▸ ha))
    have hzero : ∀ p ∈ Eall, p ∉ Enew → g p = 0 := fun p hp hnot => by
      obtain ⟨_, _, hlt⟩ := mem_orderedPairsFinset.mp hp
      have hpne : p.1 ≠ p.2 := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
      have heq_x : symEdgeVal x' p.1 p.2 = symEdgeVal x p.1 p.2 := by
        by_cases hI : p.1 ∈ I ∧ p.2 ∈ I
        · exact (hext.2.2.1 p.1 hI.1 p.2 hI.2 hpne).1
        · by_cases hI' : p.1 ∈ insert u (insert v I) ∧ p.2 ∈ insert u (insert v I)
          · exfalso; apply hnot
            simp only [Enew, Euv, Eu, Ev, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
            rw [show p = unorderedPairEdge p.1 p.2 by simp [unorderedPairEdge, hlt]]
            simp only [Finset.mem_insert] at hI'
            rcases hI'.1 with h1 | h1 | h1 <;> rcases hI'.2 with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) hpne
            · exact Or.inl (unorderedPairEdge_eq_iff.mpr (Or.inl ⟨h1, h2⟩))
            · exact Or.inr (Or.inl ⟨p.2, h2, unorderedPairEdge_eq_iff.mpr (Or.inr ⟨rfl, h1.symm⟩)⟩)
            · exact Or.inl (unorderedPairEdge_eq_iff.mpr (Or.inr ⟨h1, h2⟩))
            · exact absurd (h1.trans h2.symm) hpne
            · exact Or.inr (Or.inr ⟨p.2, h2, unorderedPairEdge_eq_iff.mpr (Or.inr ⟨rfl, h1.symm⟩)⟩)
            · exact Or.inr (Or.inl ⟨p.1, h1, unorderedPairEdge_eq_iff.mpr (Or.inl ⟨rfl, h2.symm⟩)⟩)
            · exact Or.inr (Or.inr ⟨p.1, h1, unorderedPairEdge_eq_iff.mpr (Or.inl ⟨rfl, h2.symm⟩)⟩)
            · exact absurd ⟨h1, h2⟩ hI
          · have hx1 := isFracGraphOn_symEdgeVal hx hpne; have hx'1 := isFracGraphOn_symEdgeVal hext.1 hpne
            simp only [hI, hI', ↓reduceIte] at hx1 hx'1; rw [hx1, hx'1]
      dsimp only [g]; rw [heq_x]; ring
    have hdisj_u_v : Disjoint Eu Ev := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp h2
      rcases unorderedPairEdge_eq_iff.mp hEq with ⟨_, hvu⟩ | ⟨h2u, _⟩ <;> [exact hne hvu.symm; exact hu (h2u ▸ ha₂)]
    have hdisj_uv : Disjoint Euv (Eu ∪ Ev) := Finset.disjoint_singleton_left.mpr <| by
      rw [Finset.mem_union]; rintro (h | h) <;>
        (obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp h;
         rcases unorderedPairEdge_eq_iff.mp hEq with ⟨hau, _⟩ | ⟨hav, _⟩ <;> [exact hu (hau ▸ ha); exact hv (hav ▸ ha)])
    have hinj_w : ∀ {w : Fin N}, w ∉ I → Set.InjOn (fun a => unorderedPairEdge a w) (I : Set (Fin N)) :=
      fun hw a₁ ha₁ a₂ _ hEq => (unorderedPairEdge_eq_iff.mp hEq).elim And.left (fun ⟨h, _⟩ => absurd (h ▸ ha₁) hw)
    have hgsym : ∀ a b, g (unorderedPairEdge a b) =
        (symCoeff c a b : ℚ) * (2 * symEdgeVal x' a b - 2 * symEdgeVal x a b) := fun a b =>
      unorderedPairEdge_symm_apply
        (fun p q => (symCoeff c p q : ℚ) * (2 * symEdgeVal x' p q - 2 * symEdgeVal x p q))
        (fun p q => by rw [symCoeff_symm, symEdgeVal_symm x', symEdgeVal_symm x]) a b
    rw [hdot, ← Finset.sum_subset hsub hzero, Finset.sum_union hdisj_uv, Finset.sum_union hdisj_u_v,
      Finset.sum_singleton, Finset.sum_image (hinj_w hu), Finset.sum_image (hinj_w hv), ← add_assoc]
    dsimp only [D]; push_cast
    have hterm : ∀ {a b : Fin N}, a ∈ insert u (insert v I) → b ∈ insert u (insert v I) →
        a ≠ b → ¬ (a ∈ I ∧ b ∈ I) →
        g (unorderedPairEdge a b) = (symCoeff c a b : ℚ) * (sgn a b : ℚ) := fun ha' hb' hab hnotI => by
      rw [hgsym]; have hx1 := isFracGraphOn_symEdgeVal hx hab; have hx'1 := isFracGraphOn_symEdgeVal hext.1 hab
      simp only [hnotI, ha', hb', and_self, ↓reduceIte] at hx1 hx'1
      rw [hx1, show (2 : ℚ) * ((1 : ℚ) / 2) = 1 by norm_num, signedBit_spec _ hx'1]
    rw [hterm (by simp) (by simp) hne (fun h => hu h.1)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact Finset.sum_congr rfl fun a ha =>
        hterm (by simp [ha]) (by simp) (fun h => hu (h ▸ ha)) (fun h => hu h.2)
    · exact Finset.sum_congr rfl fun a ha =>
        hterm (by simp [ha]) (by simp) (fun h => hv (h ▸ ha)) (fun h => hv h.2)
  · dsimp only [D, crossSum, sgn]
    have h1 := signedBit_mul_mod_two (symCoeff c u v) (symEdgeVal x' u v)
    have h2 := sum_int_mod_two_congr I _ _ (fun a _ => signedBit_mul_mod_two (symCoeff c a u) (symEdgeVal x' a u))
    have h3 := sum_int_mod_two_congr I _ _ (fun a _ => signedBit_mul_mod_two (symCoeff c a v) (symEdgeVal x' a v))
    omega

/-- **Odd-Parity Witness Extraction from `Lemma 5`:**
When `symCoeff c u v + crossSum c I u + crossSum c I v` is odd, one of `x', x''` shifts `dotQ c`
down by at least `1/2`, producing an integer `m` with `dotQ c y ≤ m ≤ dotQ c x`. -/
theorem lau12_lemma5_odd_protects {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    {u v : Fin N} (hu : u ∉ I) (hv : v ∉ I) (hne : u ≠ v)
    {x' x'' : Fin (ramseyNumVars N) → ℚ} (hext : IsCompPairExt I x u v x' x'')
    (c : Fin (ramseyNumVars N) → Int)
    (hodd : (symCoeff c u v + crossSum c I u + crossSum c I v) % 2 ≠ 0) :
    ∃ y : Fin (ramseyNumVars N) → ℚ, (y = x' ∨ y = x'') ∧
      ∃ m : Int, dotQ c y ≤ (m : ℚ) ∧ (m : ℚ) ≤ dotQ c x := by
  obtain ⟨D, hD, hDmod⟩ := lau12_lemma5_shift_parity hx hu hv hne hext c
  have havg := isCompPairExt_dotQ_avg hx hu hv hext c
  have hhalf := isFracGraphOn_halfIntegral hx
  by_cases hneg : D ≤ -1
  · have hDq : (D : ℚ) ≤ -1 := by exact_mod_cast hneg
    exact ⟨x', Or.inl rfl, halfIntegral_shift_protects hhalf c (by linarith)⟩
  · have hDq : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast (show 1 ≤ D by omega)
    exact ⟨x'', Or.inr rfl, halfIntegral_shift_protects hhalf c (by linarith)⟩

/-! ## Section 4: `[LAU12-E5]` `J₀ / J₁` Even-Parity Theorem & Formalized Counterexamples -/

/-- **Lauria `J₀ / J₁` Parity Theorem (`[LAU12-E5]`):**
For any even-cardinality `J`, symmetric `a`, and `b`, if `a u v + b u + b v` is even for all
distinct `u, v ∈ J`, then `(∑ u ∈ J, b u) + ∑ p ∈ orderedPairsFinset J, a p.1 p.2` is even. -/
theorem lau12_j0_j1_even_parity_sum {N : Nat} (J : Finset (Fin N)) (heven : Even J.card)
    (a : Fin N → Fin N → Int) (_ha_sym : ∀ u v, a u v = a v u) (b : Fin N → Int)
    (hpair : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → (a u v + b u + b v) % 2 = 0) :
    ((∑ u ∈ J, b u) + ∑ p ∈ orderedPairsFinset J, a p.1 p.2) % 2 = 0 := by
  classical
  let J0 := J.filter (fun u => b u % 2 = 0); let J1 := J.filter (fun u => b u % 2 ≠ 0)
  have hdisj : Disjoint J0 J1 := Finset.disjoint_left.mpr fun u h0 h1 =>
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hunion : J0 ∪ J1 = J := by ext u; simp only [J0, J1, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard : J0.card + J1.card = J.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hb_mod : (∑ u ∈ J, b u) % 2 = (J1.card : Int) % 2 := by
    rw [sum_int_mod_two_congr J b (fun u => if b u % 2 = 0 then 0 else 1) (fun u _ => by split_ifs <;> omega),
      ← hunion, Finset.sum_union hdisj]
    have hs0 : ∑ u ∈ J0, (if b u % 2 = 0 then (0 : Int) else 1) = 0 :=
      Finset.sum_eq_zero fun u hu => by simp [(Finset.mem_filter.mp hu).2]
    have hs1 : ∑ u ∈ J1, (if b u % 2 = 0 then (0 : Int) else 1) = (J1.card : Int) := by
      rw [Finset.sum_congr rfl fun u hu => (by simp [(Finset.mem_filter.mp hu).2] :
        (if b u % 2 = 0 then (0 : Int) else 1) = 1), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hs0, hs1, zero_add]
  let crossPairs := (orderedPairsFinset J).filter (fun p => (p.1 ∈ J0 ∧ p.2 ∈ J1) ∨ (p.1 ∈ J1 ∧ p.2 ∈ J0))
  have hcross_card : crossPairs.card = J0.card * J1.card := by
    rw [← Finset.card_product]; symm
    refine Finset.card_bij (fun q _ => unorderedPairEdge q.1 q.2)
      (fun q hq => by
        obtain ⟨h0, h1⟩ := Finset.mem_product.mp hq
        refine Finset.mem_filter.mpr ⟨unorderedPairEdge_mem (Finset.mem_filter.mp h0).1
          (Finset.mem_filter.mp h1).1 (fun h => Finset.disjoint_left.mp hdisj h0 (h ▸ h1)), ?_⟩
        dsimp only [unorderedPairEdge]; split_ifs <;> [exact Or.inl ⟨h0, h1⟩; exact Or.inr ⟨h1, h0⟩])
      (fun q₁ hq₁ q₂ hq₂ hEq => by
        obtain ⟨h10, _⟩ := Finset.mem_product.mp hq₁; obtain ⟨_, h21⟩ := Finset.mem_product.mp hq₂
        rcases unorderedPairEdge_eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩ <;>
          [exact Prod.ext h1 h2; exact absurd (h1 ▸ h10) (fun hc => Finset.disjoint_left.mp hdisj hc h21)])
      (fun p hp => by
        obtain ⟨hpO, hcases⟩ := Finset.mem_filter.mp hp; obtain ⟨_, _, hlt⟩ := mem_orderedPairsFinset.mp hpO
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(p.1, p.2), Finset.mem_product.mpr ⟨h1, h2⟩, by simp [unorderedPairEdge, hlt]⟩
        · exact ⟨(p.2, p.1), Finset.mem_product.mpr ⟨h2, h1⟩, by simp [unorderedPairEdge, Nat.not_lt_of_gt hlt]⟩)
  have ha_mod : (∑ p ∈ orderedPairsFinset J, a p.1 p.2) % 2 = ((J0.card * J1.card : Nat) : Int) % 2 := by
    rw [sum_int_mod_two_congr (orderedPairsFinset J) (fun p => a p.1 p.2)
      (fun p => if p ∈ crossPairs then 1 else 0) fun p hp => by
      obtain ⟨hp1, hp2, hlt⟩ := mem_orderedPairsFinset.mp hp
      have hpair_p := hpair p.1 hp1 p.2 hp2 (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
      by_cases hpc : p ∈ crossPairs
      · simp only [hpc, ↓reduceIte]; simp only [crossPairs, J0, J1, Finset.mem_filter] at hpc
        rcases hpc.2 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> omega
      · simp only [hpc, ↓reduceIte]
        have hnot : ¬ ((p.1 ∈ J0 ∧ p.2 ∈ J1) ∨ (p.1 ∈ J1 ∧ p.2 ∈ J0)) := fun hc => hpc (Finset.mem_filter.mpr ⟨hp, hc⟩)
        by_cases hb1 : b p.1 % 2 = 0 <;> by_cases hb2 : b p.2 % 2 = 0 <;> try omega
        · exact absurd (Or.inl ⟨Finset.mem_filter.mpr ⟨hp1, hb1⟩, Finset.mem_filter.mpr ⟨hp2, hb2⟩⟩) hnot
        · exact absurd (Or.inr ⟨Finset.mem_filter.mpr ⟨hp1, hb1⟩, Finset.mem_filter.mpr ⟨hp2, hb2⟩⟩) hnot,
      ← Finset.sum_filter]
    have hfilt : (orderedPairsFinset J).filter (fun p => p ∈ crossPairs) = crossPairs := by
      ext p; simp only [crossPairs, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, hcross_card]
  obtain ⟨r, hr⟩ := heven
  have hprod : Even (J1.card * (J0.card + 1)) := by
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]; omega
  obtain ⟨q, hq⟩ := hprod
  have hprod_int : (J1.card : Int) + ((J0.card * J1.card : Nat) : Int) = 2 * (q : Int) := by
    have hnat : J1.card + J0.card * J1.card = 2 * q := by
      calc J1.card + J0.card * J1.card = J1.card * (J0.card + 1) := by ring
        _ = 2 * q := by omega
    exact_mod_cast hnat
  omega

/-- When `|V \ I|` is even and every unordered pair in `V \ I` has even shift parity, `dotQ c x`
is an exact integer. -/
theorem lau12_even_all_pairs_implies_dotQ_int {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    (heven : Even (Finset.univ \ I).card) (c : Fin (ramseyNumVars N) → Int)
    (hall : ∀ u ∈ Finset.univ \ I, ∀ v ∈ Finset.univ \ I, u ≠ v →
      (symCoeff c u v + crossSum c I u + crossSum c I v) % 2 = 0) :
    ∃ m : Int, dotQ c x = (m : ℚ) := by
  classical
  let J := (Finset.univ : Finset (Fin N)) \ I
  let Eall := orderedPairsFinset (Finset.univ : Finset (Fin N))
  let EI := orderedPairsFinset I; let EJ := orderedPairsFinset J
  let EIJ := Eall.filter (fun p => (p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.1 ∈ J ∧ p.2 ∈ I))
  have hdisj1 : Disjoint EI EIJ := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨hp1, hp2, _⟩ := mem_orderedPairsFinset.mp h1
    exact (Finset.mem_filter.mp h2).2.elim (fun h => (Finset.mem_sdiff.mp h.2).2 hp2)
      (fun h => (Finset.mem_sdiff.mp h.1).2 hp1)
  have hdisj2 : Disjoint (EI ∪ EIJ) EJ := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨hp1, hp2, _⟩ := mem_orderedPairsFinset.mp h2
    rcases Finset.mem_union.mp h1 with hI | hIJ
    · exact (Finset.mem_sdiff.mp hp1).2 (mem_orderedPairsFinset.mp hI).1
    · exact (Finset.mem_filter.mp hIJ).2.elim (fun h => (Finset.mem_sdiff.mp hp1).2 h.1)
        (fun h => (Finset.mem_sdiff.mp hp2).2 h.2)
  have hunion : (EI ∪ EIJ) ∪ EJ = Eall := by
    ext p; simp only [EI, EJ, EIJ, Eall, J, Finset.mem_union, Finset.mem_filter,
      mem_orderedPairsFinset, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases h1 : p.1 ∈ I <;> by_cases h2 : p.2 ∈ I <;> tauto
  have h2dot : (2 : ℚ) * dotQ c x =
      (∑ p ∈ EI, (symCoeff c p.1 p.2 : ℚ) * (2 * symEdgeVal x p.1 p.2)) +
      (∑ p ∈ EIJ, (symCoeff c p.1 p.2 : ℚ)) + (∑ p ∈ EJ, (symCoeff c p.1 p.2 : ℚ)) := by
    rw [dotQ_eq_sum_orderedPairs, Finset.mul_sum]
    change ∑ p ∈ Eall, 2 * ((symCoeff c p.1 p.2 : ℚ) * symEdgeVal x p.1 p.2) = _
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hhalf_p : ∀ {p : Fin N × Fin N}, p.1.val < p.2.val → ¬ (p.1 ∈ I ∧ p.2 ∈ I) →
        2 * ((symCoeff c p.1 p.2 : ℚ) * symEdgeVal x p.1 p.2) = (symCoeff c p.1 p.2 : ℚ) := fun hlt hnotI => by
      have hxv := isFracGraphOn_symEdgeVal hx (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
      simp only [hnotI, ↓reduceIte] at hxv; rw [hxv]; ring
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun p hp => hhalf_p (mem_orderedPairsFinset.mp (Finset.mem_filter.mp hp).1).2.2
          (fun ⟨h1, h2⟩ => (Finset.mem_filter.mp hp).2.elim (fun h => (Finset.mem_sdiff.mp h.2).2 h2)
            (fun h => (Finset.mem_sdiff.mp h.1).2 h1))
    · exact Finset.sum_congr rfl fun p hp => hhalf_p (mem_orderedPairsFinset.mp hp).2.2
        (fun h => (Finset.mem_sdiff.mp (mem_orderedPairsFinset.mp hp).1).2 h.1)
  let SI : Int := ∑ p ∈ EI, symCoeff c p.1 p.2 * (if symEdgeVal x p.1 p.2 = 1 then 1 else 0)
  have hSI : ∑ p ∈ EI, (symCoeff c p.1 p.2 : ℚ) * (2 * symEdgeVal x p.1 p.2) = (2 : ℚ) * (SI : ℚ) := by
    dsimp only [SI]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2, hlt⟩ := mem_orderedPairsFinset.mp hp
    have hxv := isFracGraphOn_symEdgeVal hx (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
    simp only [hp1, hp2, and_self, ↓reduceIte] at hxv
    rcases hxv with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; simp only [↓reduceIte, Int.cast_one, mul_one]; ring
  have hEIJ : ∑ p ∈ EIJ, symCoeff c p.1 p.2 = ∑ u ∈ J, crossSum c I u := by
    simp only [crossSum]; rw [← Finset.sum_product']; symm
    refine Finset.sum_nbij (fun q => unorderedPairEdge q.2 q.1)
      (fun q hq => by
        obtain ⟨hqJ, hqI⟩ := Finset.mem_product.mp hq
        refine Finset.mem_filter.mpr ⟨unorderedPairEdge_mem (Finset.mem_univ _) (Finset.mem_univ _)
          (fun h => (Finset.mem_sdiff.mp hqJ).2 (h ▸ hqI)), ?_⟩
        dsimp only [unorderedPairEdge]; split_ifs <;> [exact Or.inl ⟨hqI, hqJ⟩; exact Or.inr ⟨hqJ, hqI⟩])
      (fun q₁ hq₁ q₂ hq₂ hEq => by
        obtain ⟨_, h1I⟩ := Finset.mem_product.mp hq₁; obtain ⟨h2J, _⟩ := Finset.mem_product.mp hq₂
        rcases unorderedPairEdge_eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩ <;>
          [exact Prod.ext h2 h1; exact absurd (h1 ▸ h1I) (Finset.mem_sdiff.mp h2J).2])
      (fun p hp => by
        obtain ⟨hpO, hcases⟩ := Finset.mem_filter.mp hp; obtain ⟨_, _, hlt⟩ := mem_orderedPairsFinset.mp hpO
        rcases hcases with ⟨h1I, h2J⟩ | ⟨h1J, h2I⟩
        · exact ⟨(p.2, p.1), Finset.mem_product.mpr ⟨h2J, h1I⟩, by simp [unorderedPairEdge, hlt]⟩
        · exact ⟨(p.1, p.2), Finset.mem_product.mpr ⟨h1J, h2I⟩, by simp [unorderedPairEdge, Nat.not_lt_of_gt hlt]⟩)
      (fun q _ => (unorderedPairEdge_symm_apply (symCoeff c) (symCoeff_symm c) q.2 q.1).symm)
  let S := (∑ u ∈ J, crossSum c I u) + ∑ p ∈ EJ, symCoeff c p.1 p.2
  have hS_even : S % 2 = 0 := lau12_j0_j1_even_parity_sum J heven (symCoeff c) (symCoeff_symm c) (crossSum c I) hall
  refine ⟨SI + S / 2, ?_⟩
  have hS_eq : (S : ℚ) = (2 : ℚ) * ((S / 2 : Int) : ℚ) := by
    conv_lhs => rw [show S = 2 * (S / 2) by omega]
    push_cast; rfl
  rw [hSI, show (∑ p ∈ EIJ, (symCoeff c p.1 p.2 : ℚ)) = ((∑ u ∈ J, crossSum c I u : Int) : ℚ) by
    rw [← Int.cast_sum, hEIJ], ← Int.cast_sum] at h2dot
  have hS_add : ((∑ u ∈ J, crossSum c I u : Int) : ℚ) + ((∑ p ∈ EJ, symCoeff c p.1 p.2 : Int) : ℚ) = (S : ℚ) := by
    dsimp only [S]; push_cast; rfl
  have h2dot' : (2 : ℚ) * dotQ c x = (2 : ℚ) * ((SI + S / 2 : Int) : ℚ) := by push_cast; linarith [h2dot, hS_add, hS_eq]
  linarith

/-- **Formalized `[LAU12-E5]` Odd-`|J|` Counterexample to the Parity Lemma:**
On `N = 3` (`|J| = 3`, odd) with `a = 0` and `b = 1`, every distinct pair satisfies
`(a u v + b u + b v) % 2 = 0`, yet `(∑ b + ∑ a) % 2 = 1 ≠ 0`. -/
theorem lau12_e5_odd_J_parity_counterexample :
    let J : Finset (Fin 3) := Finset.univ
    let a : Fin 3 → Fin 3 → Int := fun _ _ => 0; let b : Fin 3 → Int := fun _ => 1
    J.card = 3 ∧ (∀ u ∈ J, ∀ v ∈ J, u ≠ v → (a u v + b u + b v) % 2 = 0) ∧
    ((∑ u ∈ J, b u) + ∑ p ∈ orderedPairsFinset J, a p.1 p.2) % 2 = 1 := by decide

/-- **Formalized `[LAU12-E5]` Odd-`|J|` Polytope Counterexample to `Lemma 6`:**
On `N = 4` (`I = {0}`, `|J| = 3` odd) and `P = [2 * (x_{0,1} + x_{0,2} + x_{0,3}) ≥ 3]`, the
all-`1/2` graph `x` on `I` has a protection set `S ⊆ CGPolytope 0 P`, yet `x ∉ CGPolytope 1 P`. -/
theorem lau12_e5_odd_J_lemma6_counterexample :
    let I : Finset (Fin 4) := {⟨0, by decide⟩}
    let x : Fin (ramseyNumVars 4) → ℚ := fun _ => (1 : ℚ) / 2
    let l₀ : CPLineq (ramseyNumVars 4) :=
      ⟨fun e => if e.val = 0 ∨ e.val = 1 ∨ e.val = 3 then 2 else 0, 3⟩
    let P : PolySystem (ramseyNumVars 4) := [l₀]
    (Finset.univ \ I).card = 3 ∧ IsFracGraphOn I x ∧
    (∃ S, IsProtectionSet I x S ∧ ∀ y, S y → CGPolytope 0 P y) ∧
    ¬ CGPolytope 1 P x := by
  let I : Finset (Fin 4) := {⟨0, by decide⟩}; let x : Fin (ramseyNumVars 4) → ℚ := fun _ => (1 : ℚ) / 2
  let l₀ : CPLineq (ramseyNumVars 4) := ⟨fun e => if e.val = 0 ∨ e.val = 1 ∨ e.val = 3 then 2 else 0, 3⟩
  let P : PolySystem (ramseyNumVars 4) := [l₀]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro u v hlt
    have hnot : ¬ (u ∈ I ∧ v ∈ I) := fun ⟨hu, hv⟩ => by
      simp only [I, Finset.mem_singleton] at hu hv; have := congrArg Fin.val (hu.trans hv.symm); omega
    simp only [I] at hnot; simp only [hnot, ↓reduceIte, x]
  · let mkExt (u v : Fin 4) (b : Bool) : Fin (ramseyNumVars 4) → ℚ := fun e =>
      let a := (decodeEdgeVar e).1.1; let w := (decodeEdgeVar e).1.2
      if a ∈ insert u (insert v I) ∧ w ∈ insert u (insert v I) then
        if a.val = 0 then (if w = u then (if b then 1 else 0) else (if b then 0 else 1))
        else (if b then 1 else 0)
      else (1 : ℚ) / 2
    let S : (Fin (ramseyNumVars 4) → ℚ) → Prop := fun y =>
      ∃ u v : Fin 4, u ∉ I ∧ v ∉ I ∧ u ≠ v ∧ (y = mkExt u v true ∨ y = mkExt u v false)
    have hfrac_mk : ∀ (u v : Fin 4) (b : Bool), IsFracGraphOn (insert u (insert v I)) (mkExt u v b) :=
      fun u v b p q hlt => by simp only [mkExt, decodeEdgeVar_edgeVar]; split_ifs <;> simp
    have hmk_holds : ∀ (u v : Fin 4), u ∉ I → v ∉ I → u ≠ v → ∀ (b : Bool),
        CGPolytope 0 P (mkExt u v b) := fun u v hu hv hne b => by
      rw [cgPolytope_zero_iff_fracSol]
      refine ⟨isFracGraphOn_inUnitCube (hfrac_mk u v b), fun l hl => ?_⟩
      rw [List.mem_singleton.mp hl]; dsimp only [cpHoldsQ, cpLhsQ]; rw [ratSum_finRange_eq_sum]
      have hval : ∀ w : Fin 4, w ≠ ⟨0, by decide⟩ → (h0w : (⟨0, by decide⟩ : Fin 4).val < w.val) →
          mkExt u v b (edgeVar ⟨0, by decide⟩ w h0w) =
            if w = u then (if b then 1 else 0) else if w = v then (if b then 0 else 1) else 1 / 2 :=
        fun w hw0 h0w => by
          have hwI : w ∉ I := by simpa [I] using hw0
          simp only [mkExt, decodeEdgeVar_edgeVar, show (⟨0, by decide⟩ : Fin 4) ∈ insert u (insert v I) by simp [I],
            true_and, ↓reduceIte]
          by_cases hwu : w = u
          · subst hwu; simp only [Finset.mem_insert_self, ↓reduceIte]
          · by_cases hwv : w = v
            · subst hwv; simp only [Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hwu, ↓reduceIte]
            · simp only [show w ∉ insert u (insert v I) by simp [hwu, hwv, hwI], hwu, hwv, ↓reduceIte]
      have h1 := hval ⟨1, by decide⟩ (by decide) (by decide); change mkExt u v b (0 : Fin 6) = _ at h1
      have h2 := hval ⟨2, by decide⟩ (by decide) (by decide); change mkExt u v b (1 : Fin 6) = _ at h2
      have h3 := hval ⟨3, by decide⟩ (by decide) (by decide); change mkExt u v b (3 : Fin 6) = _ at h3
      have hlhs : ∑ e : Fin 6, (l₀.coeffs e : ℚ) * mkExt u v b e =
          2 * mkExt u v b (0 : Fin 6) + 2 * mkExt u v b (1 : Fin 6) + 2 * mkExt u v b (3 : Fin 6) := by
        rw [Fin.sum_univ_six]; dsimp only [l₀]; norm_num
      change (3 : ℚ) ≤ ∑ e : Fin 6, (l₀.coeffs e : ℚ) * mkExt u v b e; rw [hlhs, h1, h2, h3]
      have hfin3 : ∀ z : Fin 4, z ∉ I → z = ⟨1, by decide⟩ ∨ z = ⟨2, by decide⟩ ∨ z = ⟨3, by decide⟩ :=
        fun ⟨val, hlt⟩ hz => by
          have : val ≠ 0 := fun h => hz (Finset.mem_singleton.mpr (Fin.ext h))
          rcases (show val = 1 ∨ val = 2 ∨ val = 3 by omega) with rfl | rfl | rfl <;> simp
      rcases hfin3 u hu with rfl | rfl | rfl <;> rcases hfin3 v hv with rfl | rfl | rfl <;>
        cases b <;> first | exact absurd rfl hne | (simp only [Fin.mk.injEq]; norm_num)
    refine ⟨S, fun u v hu hv hne => ⟨mkExt u v true, mkExt u v false,
      ⟨u, v, hu, hv, hne, Or.inl rfl⟩, ⟨u, v, hu, hv, hne, Or.inr rfl⟩,
      hfrac_mk u v true, hfrac_mk u v false,
      fun a ha b hb hab => by simp only [I, Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab,
      fun a ha b hb hab _ => ⟨?_, ?_⟩⟩,
      fun y ⟨u, v, hu, hv, hne, hy⟩ => hy.elim (fun h => h ▸ hmk_holds u v hu hv hne true)
        (fun h => h ▸ hmk_holds u v hu hv hne false)⟩
    · rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt <;>
        [rw [symEdgeVal_of_lt x hlt]; rw [symEdgeVal_symm, symEdgeVal_of_lt x hgt]]
    · rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt <;>
        [rw [symEdgeVal_of_lt _ hlt, symEdgeVal_of_lt _ hlt];
         rw [symEdgeVal_symm, symEdgeVal_symm (mkExt u v false), symEdgeVal_of_lt _ hgt, symEdgeVal_of_lt _ hgt]] <;>
        (simp only [mkExt, decodeEdgeVar_edgeVar, ha, hb, and_self, ↓reduceIte, Bool.false_eq_true]
         split_ifs <;> norm_num)
  · intro hcg
    have hholds := hcg.2 (l₀.div 2)
      (cgClosure_div 2 (by decide) (fun e => by dsimp only [l₀]; split_ifs <;> decide)
        (ConicClosure.mem (List.mem_singleton_self l₀)))
    dsimp only [cpHoldsQ, cpLhsQ] at hholds
    rw [ratSum_finRange_eq_sum, (by decide : ((l₀.div 2).rhs : ℚ) = 2)] at hholds
    change (2 : ℚ) ≤ ∑ e : Fin 6, ((l₀.div 2).coeffs e : ℚ) * x e at hholds
    rw [Fin.sum_univ_six] at hholds; simp only [CPLineq.div, l₀, x] at hholds; norm_num at hholds

/-- **Formalized `[LAU12-E5]` Empty-`J` (`I = V`) Vacuity Counterexample to Unguarded `Lemma 6`:**
On `N = 2` (even), `I = Finset.univ` (`J = ∅`), and `P = [0 ≥ 1]`, `S = ∅` vacuously satisfies
`IsProtectionSet I x S` and `S ⊆ CGPolytope 0 P`, yet `x ∉ CGPolytope 1 P`. -/
theorem lau12_e5_empty_J_vacuity_counterexample :
    let I : Finset (Fin 2) := Finset.univ; let x : Fin (ramseyNumVars 2) → ℚ := fun _ => 0
    let lcontra : CPLineq (ramseyNumVars 2) := ⟨fun _ => 0, 1⟩
    let P : PolySystem (ramseyNumVars 2) := [lcontra]; let S : (Fin (ramseyNumVars 2) → ℚ) → Prop := fun _ => False
    Even (2 : Nat) ∧ Even I.card ∧ (Finset.univ \ I).card = 0 ∧
    IsFracGraphOn I x ∧ IsProtectionSet I x S ∧
    (∀ y, S y → CGPolytope 0 P y) ∧ ¬ CGPolytope 1 P x := by
  let I : Finset (Fin 2) := Finset.univ; let x : Fin (ramseyNumVars 2) → ℚ := fun _ => 0
  let lcontra : CPLineq (ramseyNumVars 2) := ⟨fun _ => 0, 1⟩
  let P : PolySystem (ramseyNumVars 2) := [lcontra]; let S : (Fin (ramseyNumVars 2) → ℚ) → Prop := fun _ => False
  refine ⟨⟨1, rfl⟩, ⟨1, by decide⟩, by decide, fun _ _ _ => by simp [I, x],
    fun u _ hu => False.elim (hu (Finset.mem_univ u)), fun _ h => False.elim h, fun hcg =>
      not_cpHoldsQ_of_isContradiction (by decide : lcontra.isContradiction = true) x
        (hcg.2 lcontra (cgClosure_mem_init 1 (List.mem_singleton_self lcontra)))⟩

/-! ## Section 5: `[LAU12-E3]` `CGClosure`/`ConicClosure` Alignment & `Lemma 6` -/

/-- **Overlapping-Coordinate `CGProtected` Core (`lau12_lemma6_cgProtected`):**
If `x` is a fractional graph on `I`, `|V \ I|` is even and at least `2` (`[LAU12-E5]`), and `S`
is a protection set for `x` (`Def 4`, repaired `[LAU12-E1]`), then `CGProtected S x`. -/
theorem lau12_lemma6_cgProtected {N : Nat} {I : Finset (Fin N)}
    {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    (heven : Even (Finset.univ \ I).card) (hge2 : 2 ≤ (Finset.univ \ I).card)
    {S : (Fin (ramseyNumVars N) → ℚ) → Prop} (hprot : IsProtectionSet I x S) :
    CGProtected S x := by
  classical
  intro c; let J := (Finset.univ : Finset (Fin N)) \ I
  by_cases hodd : ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ (symCoeff c u v + crossSum c I u + crossSum c I v) % 2 ≠ 0
  · obtain ⟨u, huJ, v, hvJ, hne, hp⟩ := hodd
    have hu : u ∉ I := (Finset.mem_sdiff.mp huJ).2; have hv : v ∉ I := (Finset.mem_sdiff.mp hvJ).2
    obtain ⟨x', x'', hx'S, hx''S, hext⟩ := hprot u v hu hv hne
    obtain ⟨y, hy, m, hmy, hmx⟩ := lau12_lemma5_odd_protects hx hu hv hne hext c hp
    exact ⟨y, hy.elim (fun h => h ▸ hx'S) (fun h => h ▸ hx''S), m, hmy, hmx⟩
  · have hall : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → (symCoeff c u v + crossSum c I u + crossSum c I v) % 2 = 0 :=
      fun u hu v hv hne => by by_contra hne0; exact hodd ⟨u, hu, v, hv, hne, hne0⟩
    obtain ⟨m, hm⟩ := lau12_even_all_pairs_implies_dotQ_int hx heven c hall
    obtain ⟨u, huJ, v, hvJ, hne⟩ := Finset.one_lt_card.mp (show 1 < J.card by dsimp only [J]; omega)
    have hu : u ∉ I := (Finset.mem_sdiff.mp huJ).2; have hv : v ∉ I := (Finset.mem_sdiff.mp hvJ).2
    obtain ⟨x', x'', hx'S, hx''S, hext⟩ := hprot u v hu hv hne
    have havg := isCompPairExt_dotQ_avg hx hu hv hext c
    by_cases hle : dotQ c x' ≤ dotQ c x <;>
      [exact ⟨x', hx'S, m, by linarith, by linarith⟩; exact ⟨x'', hx''S, m, by linarith, by linarith⟩]

/-- **`[LAU12-E3]` `CGClosure` / `ConicClosure` Alignment:**
`CGProtected S x` over `S ⊆ CGPolytope r P` satisfies every `CGStep (CGClosure r P)` inequality
and lifts through `ConicClosure.holdsQ` to `CGPolytope (r + 1) P`. -/
theorem lau12_e3_cgStep_to_conicClosure_holdsQ {n r : Nat} {P : PolySystem n}
    {S : (Fin n → ℚ) → Prop} {x : Fin n → ℚ}
    (hx : InUnitCube x) (hS : ∀ y, S y → CGPolytope r P y) (hprot : CGProtected S x) :
    (∀ l, CGStep (CGClosure r P) l → cpHoldsQ l x) ∧ CGPolytope (r + 1) P x := by
  have hpoly : CGPolytope (r + 1) P x := cg_protection_step hx hS hprot
  exact ⟨fun l hl => hpoly.2 l (ConicClosure.mem hl), hpoly⟩

/-- **Lauria Lemma 6 (Overlapping-Coordinate Fractional-Graph Protection Theorem):**
If `x` is a fractional graph on `I` with `Even |V \ I|` and `2 ≤ |V \ I|` (`[LAU12-E5]`), and
`S ⊆ CGPolytope r P` is a protection set for `x` (`Def 4`, repaired `[LAU12-E1]`), then
`x ∈ CGPolytope (r + 1) P`. -/
theorem lau12_lemma6_overlapping_protection {N r : Nat} {P : PolySystem (ramseyNumVars N)}
    {I : Finset (Fin N)} {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    (heven : Even (Finset.univ \ I).card) (hge2 : 2 ≤ (Finset.univ \ I).card)
    {S : (Fin (ramseyNumVars N) → ℚ) → Prop} (hprot : IsProtectionSet I x S)
    (hS : ∀ y, S y → CGPolytope r P y) : CGPolytope (r + 1) P x :=
  cg_protection_step (isFracGraphOn_inUnitCube hx) hS (lau12_lemma6_cgProtected hx heven hge2 hprot)

/-- Convexity corollary of `IsProtectionSet` under `2 ≤ |V \ I|`: `x` lies in `CGPolytope r P`. -/
theorem lau12_isProtectionSet_self_mem {N r : Nat} {P : PolySystem (ramseyNumVars N)}
    {I : Finset (Fin N)} {x : Fin (ramseyNumVars N) → ℚ} (hx : IsFracGraphOn I x)
    (hge2 : 2 ≤ (Finset.univ \ I).card)
    {S : (Fin (ramseyNumVars N) → ℚ) → Prop} (hprot : IsProtectionSet I x S)
    (hS : ∀ y, S y → CGPolytope r P y) : CGPolytope r P x := by
  obtain ⟨u, huJ, v, hvJ, hne⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ \ I).card by omega)
  have hu : u ∉ I := (Finset.mem_sdiff.mp huJ).2; have hv : v ∉ I := (Finset.mem_sdiff.mp hvJ).2
  obtain ⟨x', x'', hx'S, hx''S, hext⟩ := hprot u v hu hv hne
  refine cgPolytope_convex_avg (Y := [x', x'']) (by simp)
    (fun e => by
      simp only [ratSum_cons, ratSum_nil, add_zero, List.length_cons, List.length_nil]
      norm_num; exact isCompPairExt_add_eq_two_mul hx hu hv hext e)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h <;> [exact h ▸ hS x' hx'S; exact h ▸ hS x'' hx''S])

end PNP.Lau12FractionalGraphProtectionCore
