/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Hall.Basic
import PNP.ABSRWResolutionClauseSpaceLowerBounds
import PNP.BonacinaGalesiMatchingFamiliesCore

/-!
# Ben-Sasson–Galesi Matching Games & Hall-Expansion Clause-Space Core

Formalizes the bipartite clause–variable matching, Hall-expansion, and dynamic matching-game
framework of Eli Ben-Sasson and Nicola Galesi (*Random Structures & Algorithms* **23**(1):92–109,
2003, `doi:10.1002/rsa.10089`; *CCC* 2001, `doi:10.1109/ccc.2001.933871`):

1. **Bipartite Clause–Variable Graph & `(r, c)`-Expansion (`Section 1`):**
   - `clauseVarNbr cnf ci` and `clauseSetNbr cnf S`: the bipartite clause–variable incidence graph
     `G(F)` and neighborhood `N(S)` of a clause subset `S`, together with `clauseBoundary cnf S`
     for unique-neighbor boundary variables `∂S`.
   - `IsBSGExpander cnf r cNum cDen` (rational `(r, cNum / cDen)`-expansion `|N(S)| ≥ (cNum / cDen) · |S|`
     for `|S| ≤ r`), integer specialization `IsBSGIntExpander`, additive Hall-surplus expansion
     `HasHallSurplus` (`|N(S)| ≥ |S| + δ`), and `IsBSGBoundaryExpander`.
2. **Hall's Marriage Theorem, `k`-Matchings, & Local Satisfiability (`Section 2`):**
   - `bsg_hall_matching_of_hall` and `bsg_hall_k_matching_of_hall`: via Mathlib's Hall Marriage
     Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`), every `S` obeying
     `|N(S')| ≥ k · |S'|` on all `S' ⊆ S` admits a `k`-matching assigning `k` distinct variables per
     clause (`ClauseVarMatching` at `k = 1`, `ClauseVarKMatching` for arbitrary `k`).
   - `bsg_expander_local_satisfiability`: if `IsBSGExpander cnf r cNum cDen` with `cDen ≤ cNum`,
     every `≤ r`-clause subset `S` admits a 1-to-1 matching `ClauseVarMatching cnf S` and a partial
     assignment `ρ` of exact support size `paCard ρ = S.card ≤ r` forcing every clause in `S` true.
3. **BSG Dynamic Matchmaker & Blackboard Matching-Game Invariant (`Section 3`):**
   - `bsg_rational_expander_has_online_matching`: every `(2 * s, 1 + p / cDen)`-expander
     (`1 ≤ p`, `1 ≤ cDen`) admits an `OnlineMatching cnf ((p * s) / cDen) 1` via submodular
     balance, unifying `(r, 2)`-expanders (`p = cDen = 1`) and fractional `(r, 2 - ε)`-expanders
     (`3`-CNFs).
   - `bsg_matching_game_trace_invariant` and `bsg_r2_expander_matching_game_invariant`: any
     valid blackboard Resolution configuration sequence of clause space `≤ s_cap` (`≤ r / 2` for
     `(r, 2)`-expanders) preserves a small partial assignment `ρ` with `paCard ρ ≤ cfgResClauseSpace cfg ≤ s_cap`
     forcing every clause on the blackboard true (`satByPA ρ c`).

## References

- Eli Ben-Sasson and Nicola Galesi (2003), *Space complexity of random formulae in resolution*,
  Random Structures & Algorithms 23(1), 92–109 (`doi:10.1002/rsa.10089`).
- Eli Ben-Sasson and Nicola Galesi (2001), *Space complexity of random formulae in resolution*,
  Proc. 16th IEEE Conf. Comput. Complexity (CCC 2001), 42–51 (`doi:10.1109/ccc.2001.933871`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSGMatchingGameSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace (paCard paCard_emptyAssign)
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.PCRShadowLocalityAndMatching
open PNP.ABSRWResolutionClauseSpaceLowerBounds
open PNP.BonacinaGalesiMatchingFamiliesCore

/-! ## Section 1: Bipartite Clause–Variable Graph `G(F)` and `(r, c)`-Expansion -/

/-- Variable neighborhood `N(ci)` of clause index `ci : Fin cnf.length` in `cnf : CNF n`. -/
def clauseVarNbr {n : Nat} (cnf : CNF n) (ci : Fin cnf.length) : Finset (Fin n) :=
  clauseVarFinset (cnf[ci])

/-- Variable neighborhood `N(S) = ⋃_{ci ∈ S} N(ci)` of a clause subset `S` in `G(cnf)`. -/
def clauseSetNbr {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length)) : Finset (Fin n) :=
  S.biUnion (clauseVarNbr cnf)

/-- Unique-neighbor boundary `∂S` of a clause subset `S`: variables appearing in exactly one
clause of `S`. -/
noncomputable def clauseBoundary {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length)) :
    Finset (Fin n) := by
  classical
  exact (clauseSetNbr cnf S).filter (fun v =>
    (S.filter (fun ci => v ∈ clauseVarNbr cnf ci)).card = 1)

/-- Membership characterization for `clauseVarNbr`. -/
theorem mem_clauseVarNbr_iff {n : Nat} {cnf : CNF n} {ci : Fin cnf.length} {v : Fin n} :
    v ∈ clauseVarNbr cnf ci ↔ ∃ l ∈ cnf[ci], l.var = v :=
  mem_clauseVarFinset_iff

/-- Membership characterization for `clauseSetNbr`. -/
theorem mem_clauseSetNbr_iff {n : Nat} {cnf : CNF n} {S : Finset (Fin cnf.length)} {v : Fin n} :
    v ∈ clauseSetNbr cnf S ↔ ∃ ci ∈ S, v ∈ clauseVarNbr cnf ci :=
  Finset.mem_biUnion

/-- Every unique-neighbor boundary variable lies in `clauseSetNbr cnf S`. -/
theorem clauseBoundary_subset_nbr {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length)) :
    clauseBoundary cnf S ⊆ clauseSetNbr cnf S := by
  classical
  exact Finset.filter_subset _ _

/-- Rational `(r, cNum / cDen)`-expansion of the bipartite clause–variable graph `G(cnf)`:
`1 ≤ cDen` and `cNum * |S| ≤ cDen * |N(S)|` for every clause subset `S` of cardinality `≤ r`. -/
def IsBSGExpander {n : Nat} (cnf : CNF n) (r cNum cDen : Nat) : Prop :=
  1 ≤ cDen ∧ ∀ S : Finset (Fin cnf.length), S.card ≤ r →
    cNum * S.card ≤ cDen * (clauseSetNbr cnf S).card

/-- Integer `(r, c)`-expansion of `G(cnf)`: `|N(S)| ≥ c * |S|` for every `|S| ≤ r`. -/
def IsBSGIntExpander {n : Nat} (cnf : CNF n) (r c : Nat) : Prop :=
  IsBSGExpander cnf r c 1

/-- Additive Hall-surplus expansion `|N(S)| ≥ |S| + δ` for every nonempty `|S| ≤ r`. -/
def HasHallSurplus {n : Nat} (cnf : CNF n) (r delta : Nat) : Prop :=
  ∀ S : Finset (Fin cnf.length), S.Nonempty → S.card ≤ r →
    S.card + delta ≤ (clauseSetNbr cnf S).card

/-- Rational `(r, cNum / cDen)`-boundary expansion of `G(cnf)`:
`1 ≤ cDen` and `cNum * |S| ≤ cDen * |∂S|` for every `|S| ≤ r`. -/
def IsBSGBoundaryExpander {n : Nat} (cnf : CNF n) (r cNum cDen : Nat) : Prop :=
  1 ≤ cDen ∧ ∀ S : Finset (Fin cnf.length), S.card ≤ r →
    cNum * S.card ≤ cDen * (clauseBoundary cnf S).card

/-- Shrinking radius preserves `IsBSGExpander`. -/
theorem isBSGExpander_mono_r {n r r' cNum cDen : Nat} {cnf : CNF n} (hrr : r' ≤ r)
    (h : IsBSGExpander cnf r cNum cDen) : IsBSGExpander cnf r' cNum cDen :=
  ⟨h.1, fun S hS => h.2 S (le_trans hS hrr)⟩

/-- Lowering rational expansion factor preserves `IsBSGExpander`. -/
theorem isBSGExpander_mono_coeff {n r cNum cNum' cDen : Nat} {cnf : CNF n}
    (hc : cNum' ≤ cNum) (h : IsBSGExpander cnf r cNum cDen) :
    IsBSGExpander cnf r cNum' cDen :=
  ⟨h.1, fun S hS => le_trans (Nat.mul_le_mul_right S.card hc) (h.2 S hS)⟩

/-- Convert `PCRShadowLocalityAndMatching.IsBipartiteExpander cnf r c` into `IsBSGIntExpander`. -/
theorem isBSGIntExpander_of_isBipartiteExpander {n r c : Nat} {cnf : CNF n}
    (h : IsBipartiteExpander cnf r c) : IsBSGIntExpander cnf r c :=
  ⟨le_refl 1, fun S hS => by
    dsimp only [clauseSetNbr, clauseVarNbr]
    rw [Nat.one_mul]
    exact h S hS⟩

/-- Convert `BonacinaGalesiMatchingFamiliesCore.IsRatBipartiteExpander` into `IsBSGExpander`. -/
theorem isBSGExpander_of_isRatBipartiteExpander {n sMax r p q : Nat} {cnf : CNF n}
    (hq : 1 ≤ q) (h : IsRatBipartiteExpander (clauseVarNbr cnf) sMax r p q) :
    IsBSGExpander cnf sMax (r * q + p) q :=
  ⟨hq, fun S hS => h S hS⟩

/-- Convert `IsBSGExpander cnf sMax (r * q + p) q` into `IsRatBipartiteExpander`. -/
theorem isRatBipartiteExpander_of_isBSGExpander {n sMax r p q : Nat} {cnf : CNF n}
    (h : IsBSGExpander cnf sMax (r * q + p) q) :
    IsRatBipartiteExpander (clauseVarNbr cnf) sMax r p q :=
  fun S hS => h.2 S hS

/-- Any `IsBSGBoundaryExpander cnf r cNum cDen` is an `IsBSGExpander cnf r cNum cDen`. -/
theorem isBSGBoundaryExpander_to_expander {n r cNum cDen : Nat} {cnf : CNF n}
    (h : IsBSGBoundaryExpander cnf r cNum cDen) : IsBSGExpander cnf r cNum cDen :=
  ⟨h.1, fun S hS => le_trans (h.2 S hS)
    (Nat.mul_le_mul_left cDen (Finset.card_le_card (clauseBoundary_subset_nbr cnf S)))⟩

/-- Additive Hall surplus (`|N(S)| ≥ |S| + δ`) implies `(r, 1)`-expansion (`|N(S)| ≥ |S|`). -/
theorem isBSGIntExpander_one_of_hallSurplus {n r delta : Nat} {cnf : CNF n}
    (h : HasHallSurplus cnf r delta) : IsBSGIntExpander cnf r 1 := by
  refine ⟨le_refl 1, fun S hS => ?_⟩
  by_cases hne : S.Nonempty
  · have := h S hne hS
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ## Section 2: Hall's Marriage Theorem, `k`-Matchings, & Local Satisfiability -/

/-- A 1-to-1 clause–variable matching on clause subset `S` of `cnf`. -/
structure ClauseVarMatching {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length)) where
  matchVar : { ci : Fin cnf.length // ci ∈ S } → Fin n
  inj : Function.Injective matchVar
  mem_nbr : ∀ x, matchVar x ∈ clauseVarNbr cnf x.1

/-- A `k`-matching on clause subset `S` of `cnf`: assigns `k` pairwise-distinct incident variables
to every clause in `S`, disjoint across distinct clauses. -/
structure ClauseVarKMatching {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length)) (k : Nat) where
  matchVar : { ci : Fin cnf.length // ci ∈ S } → Fin k → Fin n
  inj : Function.Injective (fun p : { ci : Fin cnf.length // ci ∈ S } × Fin k => matchVar p.1 p.2)
  mem_nbr : ∀ x j, matchVar x j ∈ clauseVarNbr cnf x.1

/-- **Hall's `k`-Matching Theorem (`bsg_hall_k_matching_of_hall`):**
whenever `k * S'.card ≤ (clauseSetNbr cnf S').card` for all `S' ⊆ S`, there exists a
`ClauseVarKMatching cnf S k` via `Mathlib.Combinatorics.Hall.Basic`. -/
theorem bsg_hall_k_matching_of_hall {n k : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length))
    (hhall : ∀ S' ⊆ S, k * S'.card ≤ (clauseSetNbr cnf S').card) :
    Nonempty (ClauseVarKMatching cnf S k) := by
  classical
  let U := { ci : Fin cnf.length // ci ∈ S } × Fin k
  let t : U → Finset (Fin n) := fun p => clauseVarNbr cnf p.1.1
  have hcond : ∀ A : Finset U, A.card ≤ (A.biUnion t).card := by
    intro A
    let S' : Finset (Fin cnf.length) := A.image (fun p => p.1.1)
    have hS'sub : S' ⊆ S := by
      intro ci hci
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hci
      exact p.1.2
    have hA_prod : A ⊆ (A.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin k)) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    have hfst_card : (A.image Prod.fst).card = S'.card := by
      have hfst : S' = (A.image Prod.fst).image Subtype.val := by
        rw [Finset.image_image]
        rfl
      rw [hfst, Finset.card_image_of_injective _ Subtype.val_injective]
    have hA_le : A.card ≤ k * S'.card := by
      have h1 := Finset.card_le_card hA_prod
      rw [Finset.card_product, hfst_card, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at h1
      exact h1
    have hbi : A.biUnion t = clauseSetNbr cnf S' := by
      ext v
      simp only [Finset.mem_biUnion, clauseSetNbr, t, S', Finset.mem_image]
      constructor
      · rintro ⟨p, hp, hv⟩
        exact ⟨p.1.1, ⟨p, hp, rfl⟩, hv⟩
      · rintro ⟨ci, ⟨p, hp, rfl⟩, hv⟩
        exact ⟨p, hp, hv⟩
    rw [hbi]
    exact le_trans hA_le (hhall S' hS'sub)
  obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  exact ⟨{
    matchVar := fun x j => f (x, j)
    inj := hinj
    mem_nbr := fun x j => hmem (x, j)
  }⟩

/-- **Hall's 1-to-1 Clause–Variable Matching (`bsg_hall_matching_of_hall`):**
if `S'.card ≤ (clauseSetNbr cnf S').card` for all `S' ⊆ S`, then `S` has a 1-to-1 matching
into `Fin n`. -/
theorem bsg_hall_matching_of_hall {n : Nat} (cnf : CNF n) (S : Finset (Fin cnf.length))
    (hhall : ∀ S' ⊆ S, S'.card ≤ (clauseSetNbr cnf S').card) :
    Nonempty (ClauseVarMatching cnf S) := by
  obtain ⟨K⟩ := bsg_hall_k_matching_of_hall (k := 1) cnf S (fun S' hS' => by simpa using hhall S' hS')
  refine ⟨{
    matchVar := fun x => K.matchVar x 0
    inj := fun x y hxy => by
      have h := K.inj (a₁ := (x, 0)) (a₂ := (y, 0)) hxy
      exact congrArg Prod.fst h
    mem_nbr := fun x => K.mem_nbr x 0
  }⟩

/-- Every `≤ r`-clause subset of an `(r, cNum / cDen)`-expander with `cDen ≤ cNum` admits a
1-to-1 matching into variables. -/
theorem bsg_hall_matching_of_expander {n r cNum cDen : Nat} {cnf : CNF n}
    (hge : cDen ≤ cNum) (hexp : IsBSGExpander cnf r cNum cDen)
    {S : Finset (Fin cnf.length)} (hS : S.card ≤ r) :
    Nonempty (ClauseVarMatching cnf S) := by
  refine bsg_hall_matching_of_hall cnf S fun S' hS' => ?_
  have h1 := hexp.2 S' (le_trans (Finset.card_le_card hS') hS)
  have h2 : cDen * S'.card ≤ cNum * S'.card := Nat.mul_le_mul_right S'.card hge
  have hle : cDen * S'.card ≤ cDen * (clauseSetNbr cnf S').card := le_trans h2 h1
  exact Nat.le_of_mul_le_mul_left hle hexp.1

/-- Every `≤ r`-clause subset of an `(r, k)`-expander admits a `k`-matching. -/
theorem bsg_hall_k_matching_of_expander {n r k : Nat} {cnf : CNF n}
    (hexp : IsBSGIntExpander cnf r k) {S : Finset (Fin cnf.length)} (hS : S.card ≤ r) :
    Nonempty (ClauseVarKMatching cnf S k) :=
  bsg_hall_k_matching_of_hall cnf S fun S' hS' => by
    simpa using hexp.2 S' (le_trans (Finset.card_le_card hS') hS)

private noncomputable def matchingWitnessLit {n : Nat} {cnf : CNF n}
    {S : Finset (Fin cnf.length)} (M : ClauseVarMatching cnf S)
    (x : { ci : Fin cnf.length // ci ∈ S }) : Lit n :=
  Classical.choose (mem_clauseVarNbr_iff.mp (M.mem_nbr x))

private theorem matchingWitnessLit_mem {n : Nat} {cnf : CNF n}
    {S : Finset (Fin cnf.length)} (M : ClauseVarMatching cnf S)
    (x : { ci : Fin cnf.length // ci ∈ S }) :
    matchingWitnessLit M x ∈ cnf[x.1] :=
  (Classical.choose_spec (mem_clauseVarNbr_iff.mp (M.mem_nbr x))).1

private theorem matchingWitnessLit_var {n : Nat} {cnf : CNF n}
    {S : Finset (Fin cnf.length)} (M : ClauseVarMatching cnf S)
    (x : { ci : Fin cnf.length // ci ∈ S }) :
    (matchingWitnessLit M x).var = M.matchVar x :=
  (Classical.choose_spec (mem_clauseVarNbr_iff.mp (M.mem_nbr x))).2

/-- Partial assignment induced by a 1-to-1 clause–variable matching `M : ClauseVarMatching cnf S`:
assigns each matched variable `M.matchVar x` to force `cnf[x.1]` true, leaving all other variables
unassigned. -/
noncomputable def clauseVarMatchingPA {n : Nat} {cnf : CNF n} {S : Finset (Fin cnf.length)}
    (M : ClauseVarMatching cnf S) : PartialAssign n := by
  classical
  exact fun v =>
    if h : ∃ x : { ci : Fin cnf.length // ci ∈ S }, M.matchVar x = v then
      some (matchingWitnessLit M (Classical.choose h)).sign
    else none

/-- Exact support cardinality `paCard (clauseVarMatchingPA M) = S.card`. -/
theorem paCard_clauseVarMatchingPA_eq {n : Nat} {cnf : CNF n} {S : Finset (Fin cnf.length)}
    (M : ClauseVarMatching cnf S) :
    paCard (clauseVarMatchingPA M) = S.card := by
  classical
  have hfilt : Finset.univ.filter (fun v : Fin n => (clauseVarMatchingPA M v).isSome) =
      Finset.univ.image M.matchVar := by
    ext v
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      dsimp only [clauseVarMatchingPA] at h
      by_cases hex : ∃ x : { ci : Fin cnf.length // ci ∈ S }, M.matchVar x = v
      · obtain ⟨x, hx⟩ := hex
        exact ⟨x, hx⟩
      · simp [hex] at h
    · rintro ⟨x, rfl⟩
      have hex : ∃ y : { ci : Fin cnf.length // ci ∈ S }, M.matchVar y = M.matchVar x := ⟨x, rfl⟩
      dsimp only [clauseVarMatchingPA]
      simp [hex]
  dsimp only [paCard]
  rw [hfilt, Finset.card_image_of_injective _ M.inj, Finset.card_univ, Fintype.card_coe]

/-- `clauseVarMatchingPA M` satisfies every clause in `S` via `satByPA`. -/
theorem clauseVarMatchingPA_sat {n : Nat} {cnf : CNF n} {S : Finset (Fin cnf.length)}
    (M : ClauseVarMatching cnf S) (x : { ci : Fin cnf.length // ci ∈ S }) :
    satByPA (clauseVarMatchingPA M) cnf[x.1] := by
  classical
  refine ⟨matchingWitnessLit M x, matchingWitnessLit_mem M x, ?_⟩
  rw [matchingWitnessLit_var M x]
  have hex : ∃ y : { ci : Fin cnf.length // ci ∈ S }, M.matchVar y = M.matchVar x := ⟨x, rfl⟩
  dsimp only [clauseVarMatchingPA]
  simp only [hex, ↓reduceDIte]
  have hxy : Classical.choose hex = x := M.inj (Classical.choose_spec hex)
  rw [hxy]

/-- **BSG Local Satisfiability (`bsg_expander_local_satisfiability`):**
if `IsBSGExpander cnf r cNum cDen` with `cDen ≤ cNum`, then every `≤ r`-clause subset `S` of
`cnf` is forced true by a partial assignment of support size `paCard ρ = S.card ≤ r`, and hence
admits a total satisfying Boolean assignment. -/
theorem bsg_expander_local_satisfiability {n r cNum cDen : Nat} {cnf : CNF n}
    (hge : cDen ≤ cNum) (hexp : IsBSGExpander cnf r cNum cDen)
    {S : Finset (Fin cnf.length)} (hS : S.card ≤ r) :
    (∃ ρ : PartialAssign n, paCard ρ = S.card ∧ ∀ ci ∈ S, satByPA ρ cnf[ci]) ∧
    (∃ a : Assignment n, ∀ ci ∈ S, cnf[ci].eval a = true) := by
  obtain ⟨M⟩ := bsg_hall_matching_of_expander hge hexp hS
  let ρ := clauseVarMatchingPA M
  refine ⟨⟨ρ, paCard_clauseVarMatchingPA_eq M, fun ci hci => clauseVarMatchingPA_sat M ⟨ci, hci⟩⟩, ?_⟩
  refine ⟨fun v => (ρ v).getD false, fun ci hci => ?_⟩
  obtain ⟨l, hl, hlv⟩ := clauseVarMatchingPA_sat M ⟨ci, hci⟩
  refine (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, ?_⟩
  dsimp only [Lit.eval, ρ]
  rw [hlv, Option.getD_some, beq_self_eq_true]

/-! ## Section 3: BSG Dynamic Matchmaker & Blackboard Matching-Game Invariant (`BSG` Theorem 3.3) -/

/-- Convert any `BGOnlineMatching (clauseVarNbr cnf) s r` directly into `OnlineMatching cnf s r`. -/
def onlineMatchingOfBG {n s r : Nat} {cnf : CNF n}
    (M : BGOnlineMatching (clauseVarNbr cnf) s r) : OnlineMatching cnf s r where
  mem := M.mem
  valid_edge := M.valid_edge
  deg_U := M.deg_U
  deg_V := M.deg_V
  empty_mem := M.empty_mem
  sub_closed := M.sub_closed
  extend := M.extend

/-- **BSG Rational Expander → Online Matchmaker (`bsg_rational_expander_has_online_matching`):**
every `(2 * s, 1 + p / cDen)`-expander (`1 ≤ p`, `1 ≤ cDen`) admits an
`OnlineMatching cnf ((p * s) / cDen) 1` on its clause–variable graph. -/
theorem bsg_rational_expander_has_online_matching {n s p cDen : Nat} {cnf : CNF n}
    (hp : 1 ≤ p) (hcDen : 1 ≤ cDen)
    (hexp : IsBSGExpander cnf (2 * s) (cDen + p) cDen) :
    Nonempty (OnlineMatching cnf ((p * s) / cDen) 1) := by
  have hrat : IsRatBipartiteExpander (clauseVarNbr cnf) (2 * s) 1 p cDen :=
    isRatBipartiteExpander_of_isBSGExpander (by simpa [Nat.one_mul] using hexp)
  obtain ⟨M⟩ := bg_rat_expander_has_online_matching (clauseVarNbr cnf) hp hcDen hrat
  exact ⟨onlineMatchingOfBG M⟩

/-- **BSG `(r, 2)`-Expander Online Matchmaker (`bsg_r2_expander_has_online_matching`):**
every `(r, 2)`-expander admits an `OnlineMatching cnf (r / 2) 1`. -/
theorem bsg_r2_expander_has_online_matching {n r : Nat} {cnf : CNF n}
    (hexp : IsBSGIntExpander cnf r 2) :
    Nonempty (OnlineMatching cnf (r / 2) 1) := by
  have hexp' : IsBSGExpander cnf (2 * (r / 2)) (1 + 1) 1 :=
    isBSGExpander_mono_r (by omega) hexp
  simpa using bsg_rational_expander_has_online_matching (le_refl 1) (le_refl 1) hexp'

/-- Support cardinality of `onlineMatchingPA M L` never exceeds `L.1.card`. -/
theorem paCard_onlineMatchingPA_le {n s : Nat} {cnf : CNF n} (M : OnlineMatching cnf s 1)
    (L : { L : Finset (Fin cnf.length × Fin n) // M.mem L }) :
    paCard (onlineMatchingPA M L) ≤ L.1.card := by
  classical
  dsimp only [paCard]
  have hsub : Finset.univ.filter (fun v : Fin n => (onlineMatchingPA M L v).isSome) ⊆
      L.1.image Prod.snd := by
    intro v hv
    have hs := (Finset.mem_filter.mp hv).2
    dsimp only [onlineMatchingPA] at hs
    by_cases hex : ∃ e ∈ L.1, e.2 = v
    · obtain ⟨e, heL, he2⟩ := hex
      exact Finset.mem_image.mpr ⟨e, heL, he2⟩
    · simp [hex] at hs
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Build an `ABSRWClauseSpaceAdversary cnf ((p * s) / cDen) 1` directly from rational
`(2 * s, 1 + p / cDen)`-expansion (`1 ≤ p`, `1 ≤ cDen`). -/
theorem bsg_matching_game_adversary_of_expander {n s p cDen : Nat} {cnf : CNF n}
    (hp : 1 ≤ p) (hcDen : 1 ≤ cDen)
    (hexp : IsBSGExpander cnf (2 * s) (cDen + p) cDen) :
    Nonempty (ABSRWClauseSpaceAdversary cnf ((p * s) / cDen) 1) := by
  obtain ⟨M⟩ := bsg_rational_expander_has_online_matching hp hcDen hexp
  exact ⟨onlineMatchingAdversary M⟩

/-- **BSG Dynamic Matching-Game Invariant (`bsg_matching_game_trace_invariant`, `BSG` Theorem 3.3):**
along any valid blackboard Resolution derivation `absrwResValid cnf [] ss` whose configurations all
have clause space `≤ s_cap`, an `OnlineMatching cnf s_cap 1` maintains a matching state `L` and
partial assignment `ρ = onlineMatchingPA M L` satisfying EVERY clause of the current configuration
with bounded assignment support `paCard ρ ≤ L.1.card ≤ cfgResClauseSpace cfg ≤ s_cap`! -/
theorem bsg_matching_game_trace_invariant {n s_cap : Nat} {cnf : CNF n}
    (M : OnlineMatching cnf s_cap 1) (ss : List (ABSRWResStep n))
    (hval : absrwResValid cnf [] ss)
    (hcs : ∀ m ∈ absrwResTrace [] ss, cfgResClauseSpace m ≤ s_cap) :
    ∃ L : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
      paCard (onlineMatchingPA M L) ≤ cfgResClauseSpace (absrwResRun [] ss) ∧
      L.1.card ≤ cfgResClauseSpace (absrwResRun [] ss) ∧
      ∀ c ∈ absrwResRun [] ss, satByPA (onlineMatchingPA M L) c := by
  classical
  let adv := onlineMatchingAdversary M
  have hstep : ∀ {cfg : List (Clause n)} {st : ABSRWResStep n},
      st.isValid cnf cfg →
      cfgResClauseSpace (st.next cfg) ≤ s_cap →
      (∃ L : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
        (∀ c ∈ cfg, satByPA (onlineMatchingPA M L) c) ∧
        L.1.card ≤ cfgResClauseSpace cfg) →
      ∃ L' : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
        (∀ c ∈ st.next cfg, satByPA (onlineMatchingPA M L') c) ∧
        L'.1.card ≤ cfgResClauseSpace (st.next cfg) := by
    intro cfg st hv hnext ⟨L, hsat, _⟩
    have hkeep : ∀ (keep : List Nat), (∀ k ∈ keep, k < cfg.length) →
        ∀ c ∈ keep.map (fun k => cfg.getD k []), satByPA (onlineMatchingPA M L) c := by
      intro keep hk c hc
      obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hc
      rw [bbGetD_eq_getElem cfg (hk k hkm) []]
      exact hsat _ (List.getElem_mem _)
    cases st with
    | erase keep =>
        obtain ⟨L', h1, h2⟩ := adv.shrink L (ABSRWResStep.next cfg (.erase keep)) (hkeep keep hv.2)
        exact ⟨L', h1, by simpa [adv, onlineMatchingAdversary] using h2⟩
    | weaken i c0 keep =>
        rcases hv with ⟨hi, hsub, _, hk⟩
        obtain ⟨L', h1, h2⟩ := adv.shrink L (ABSRWResStep.next cfg (.weaken i c0 keep)) (by
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hkeep keep hk c h1
          · obtain rfl := List.mem_singleton.mp h2
            exact satByPA_mono_clause hsub (hsat _ (List.getElem_mem hi)))
        exact ⟨L', h1, by simpa [adv, onlineMatchingAdversary] using h2⟩
    | resolve v iL iR keep =>
        rcases hv with ⟨hL, hR, _, _, _, hk⟩
        obtain ⟨L', h1, h2⟩ := adv.shrink L (ABSRWResStep.next cfg (.resolve v iL iR keep)) (by
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hkeep keep hk c h1
          · obtain rfl := List.mem_singleton.mp h2
            rw [bbGetD_eq_getElem cfg hL [], bbGetD_eq_getElem cfg hR []]
            exact exactResolvent_satByPA (hsat _ (List.getElem_mem hL))
              (hsat _ (List.getElem_mem hR)))
        exact ⟨L', h1, by simpa [adv, onlineMatchingAdversary] using h2⟩
    | download c0 keep =>
        rcases hv with ⟨hc0, _, hk⟩
        let K := keep.map (fun k => cfg.getD k [])
        obtain ⟨L₁, hsat₁, hrk₁⟩ := adv.shrink L K (hkeep keep hk)
        change L₁.1.card ≤ 1 * cfgResClauseSpace K at hrk₁
        change ∀ c ∈ K, satByPA (onlineMatchingPA M L₁) c at hsat₁
        by_cases hcsat : satByPA (onlineMatchingPA M L₁) c0
        · obtain ⟨L', h1, h2⟩ := adv.shrink L₁ (K ++ [c0]) (by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hsat₁ c h1
            · obtain rfl := List.mem_singleton.mp h2; exact hcsat)
          exact ⟨L', h1, by
            dsimp only [adv, onlineMatchingAdversary, ABSRWResStep.next, K] at h2 ⊢
            simpa using h2⟩
        · have hnotmem : clauseSet c0 ∉ (K.map clauseSet).toFinset := by
            intro hmem
            obtain ⟨c', hc', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
            exact hcsat (satByPA_of_clauseSet_eq heq (hsat₁ c' hc'))
          have hcard_eq : cfgResClauseSpace (K ++ [c0]) = cfgResClauseSpace K + 1 := by
            dsimp only [cfgResClauseSpace]
            simp only [List.map_append, List.map_singleton, List.toFinset_append,
              List.toFinset_cons, List.toFinset_nil]
            rw [Finset.union_insert, Finset.union_empty, Finset.card_insert_of_notMem hnotmem]
          have hK_le : cfgResClauseSpace K ≤ s_cap - 1 := by
            dsimp only [ABSRWResStep.next] at hnext
            change cfgResClauseSpace (K ++ [c0]) ≤ s_cap at hnext
            omega
          have hpos_cap : 1 ≤ s_cap := by
            dsimp only [ABSRWResStep.next] at hnext
            change cfgResClauseSpace (K ++ [c0]) ≤ s_cap at hnext
            omega
          have hrk_lt : adv.rank L₁ < s_cap := by
            change L₁.1.card < s_cap
            omega
          obtain ⟨L₂, hext, hsatc0⟩ := adv.extend L₁ c0 hc0 hcsat hrk_lt
          obtain ⟨L', h1, h2⟩ := adv.shrink L₂ (K ++ [c0]) (by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact satByPA_mono_pa hext (hsat₁ c h1)
            · obtain rfl := List.mem_singleton.mp h2; exact hsatc0)
          exact ⟨L', h1, by
            dsimp only [adv, onlineMatchingAdversary, ABSRWResStep.next, K] at h2 ⊢
            simpa using h2⟩
  have hrun : ∀ (cfg : List (Clause n)) (steps : List (ABSRWResStep n)),
      absrwResValid cnf cfg steps →
      (∀ m ∈ absrwResTrace cfg steps, cfgResClauseSpace m ≤ s_cap) →
      (∃ L : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
        (∀ c ∈ cfg, satByPA (onlineMatchingPA M L) c) ∧
        L.1.card ≤ cfgResClauseSpace cfg) →
      ∃ L' : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
        (∀ c ∈ absrwResRun cfg steps, satByPA (onlineMatchingPA M L') c) ∧
        L'.1.card ≤ cfgResClauseSpace (absrwResRun cfg steps) := by
    intro cfg steps
    induction steps generalizing cfg with
    | nil => intro _ _ h0; exact h0
    | cons st rest ih =>
        intro ⟨hs, hss⟩ htr h0
        have hnext : cfgResClauseSpace (st.next cfg) ≤ s_cap :=
          htr (st.next cfg) (List.mem_cons_of_mem _ (by cases rest <;> exact List.mem_cons_self))
        exact ih (st.next cfg) hss (fun m hm => htr m (List.mem_cons_of_mem _ hm))
          (hstep hs hnext h0)
  have hinit : ∃ L : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
      (∀ c ∈ ([] : List (Clause n)), satByPA (onlineMatchingPA M L) c) ∧
      L.1.card ≤ cfgResClauseSpace ([] : List (Clause n)) :=
    ⟨⟨∅, M.empty_mem⟩, fun _ h => absurd h List.not_mem_nil, by simp [cfgResClauseSpace]⟩
  obtain ⟨Lfin, hsatfin, hcardfin⟩ := hrun [] ss hval hcs hinit
  exact ⟨Lfin, le_trans (paCard_onlineMatchingPA_le M Lfin) hcardfin, hcardfin, hsatfin⟩

/-- **BSG `(r, 2)`-Expander Matching-Game Invariant (`bsg_r2_expander_matching_game_invariant`):**
for any `(r, 2)`-expander `cnf`, every valid blackboard Resolution trace of clause space `≤ r / 2`
admits a partial assignment `ρ` of support size `paCard ρ ≤ r / 2` forcing every clause in the
final configuration true (contradicting refutation of empty clause `[]` in space `≤ r / 2`). -/
theorem bsg_r2_expander_matching_game_invariant {n r : Nat} {cnf : CNF n}
    (hexp : IsBSGIntExpander cnf r 2) (ss : List (ABSRWResStep n))
    (hval : absrwResValid cnf [] ss)
    (hcs : ∀ m ∈ absrwResTrace [] ss, cfgResClauseSpace m ≤ r / 2) :
    ∃ ρ : PartialAssign n,
      paCard ρ ≤ r / 2 ∧
      ∀ c ∈ absrwResRun [] ss, satByPA ρ c := by
  obtain ⟨M⟩ := bsg_r2_expander_has_online_matching hexp
  obtain ⟨L, hpa, hL, hsat⟩ := bsg_matching_game_trace_invariant M ss hval hcs
  have hfin_le : cfgResClauseSpace (absrwResRun [] ss) ≤ r / 2 :=
    hcs _ (absrwResRun_mem_trace [] ss)
  exact ⟨onlineMatchingPA M L, le_trans hpa hfin_le, hsat⟩

end PNP.BSGMatchingGameSpaceCore
