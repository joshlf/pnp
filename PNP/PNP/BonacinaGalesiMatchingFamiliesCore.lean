/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Hall.Basic
import PNP.BlackboardProofSpaceCore
import PNP.GalesiKolodziejczykThapenPCRSpace
import PNP.PCRShadowLocalityAndMatching
import PNP.AlgebraicPebblingSpaceCore

/-!
# Bonacina–Galesi `k`-Matching Families & All-Field `PCR` Monomial-Space Framework

Formalizes the abstract combinatorial framework of Bonacina and Galesi (*J. ACM* 62(3):23, 2015,
`doi:10.1145/2699438`) together with the Filmus–Lauria–Mikša–Nordström–Vinyals (*ICALP 2013*,
*Theory of Computing* 2025) rational-expansion online-matching extension for proving unconditional
monomial-space lower bounds in blackboard Polynomial Calculus with Resolution (`PCRSpaceProof F`)
over **every** field `[Field F]`:

1. **Partial-Assignment Consistency Closure & Coordinate Decompositions (`Section 1`):**
   - `paConsistent`, `paUnion`, `paExtends`, and basic closure/extension lemmas over `PartialAssign n`.
   - `BGCoordSpace n`: field-independent coordinate decomposition `(ι, Val, coord, evalWorld)` of
     Boolean assignments `Assignment n` with local Boolean witnessability (`exists_bool_witness`),
     covering both single-variable CNFs (`boolCoordSpace n`) and hole-indexed Pigeonhole spaces.
   - `BGCoordSpace.exists_kill_twin`: derives uniform twin-literal vanishing witnesses across every
     `[Field F]` from the purely Boolean `exists_bool_witness` axiom.

2. **Abstract `2`-Merge Configurations & Universal Locality Lemma (`Section 2`):**
   - `BGBlock S` (disjunction `P₁ (ω c₁) ∨ P₂ (ω c₂)` on two distinct coordinates) and
     `BGConfig S` (pairwise coordinate-disjoint list of `BGBlock S`), inducing nonempty partial-
     and total-assignment families (`BGConfig.partialFamily`, `BGConfig.satisfiable`).
   - `bg_locality_lemma`: over every `[Field F]`, if `Z : BGConfig S` semantically implies a `PCR`
     configuration `cfg`, then Hall's `2`-matching theorem yields a compressed `Z' : BGConfig S`
     with `Z'.coords ⊆ Z.coords`, `Z'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg`, and
     `Z'.implies cfg`.

3. **Abstract `k`-Matching Families (`IsKFamily`) & Master Monomial-Space Invariant (`Section 3`):**
   - `IsKFamily S cnf k`: purely combinatorial (`Field`-independent) family of admissible coordinate
     sets satisfying `empty_adm`, restriction monotonicity `sub_closed`, and `2`-block clause
     extension `extend_clause` up to rank `k`.
   - `bg_kfamily_space_invariant`: along any `PCRSpaceProof F cnf` trace of peak monomial space `s`
     with `4 * s ≤ k + 2`, a nonempty `Z : BGConfig S` with `ℋ.adm Z.coords` survives every step.
   - `bg_kfamily_pcr_monomial_space_lb`: Master Space Lower-Bound Theorem `(k + 2) / 4 < pcrMonomialSpace π`
     (hence `k / 4 < pcrMonomialSpace π`) over every `[Field F]`, with immediate `NSSpaceProof F`
     and `ResSpaceProof` corollaries.

4. **General Coordinate Online Matchings, Rational Bipartite Expansion, & Tracked `2`-Merges (`Section 4`):**
   - `BGOnlineMatching S inc s r` and `IsRatBipartiteExpander inc sMax p q`: generalizes online
     matchings and submodular balance `Ass_L(X) - Lia_L(X)` to arbitrary `BGCoordSpace S` and
     **rational** expansion `q * |N(A)| ≥ (r * q + p) * |A|` (`1 ≤ p`, `1 ≤ q`), yielding
     `bg_rat_expander_has_online_matching` (`((p * s) / q, r)`-online matching — capturing `k = 4`
     random CNFs with `2 + 7/8` vertex expansion directly!).
   - `BGTrackedBlock`, `BGTrackedConfig`, `bg_tracked_locality_lemma`, and
     `bg_online_matching_pcr_monomial_space_lb`: unifies bounded-degree expander Graph `PHP`/`OntoPHP`
     and boundary-expander / random `k`-CNFs under one all-field `s / 8 < pcrMonomialSpace π` engine.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BonacinaGalesiMatchingFamiliesCore

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.IdealProofSystem
open PNP.DAGResolutionWidthSize PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.PCRShadowLocalityAndMatching
open PNP.AlgebraicPebblingSpaceCore

/-! ## Section 1: Partial-Assignment Consistency Closure & Coordinate Spaces -/

/-- Two partial assignments `ρ₁, ρ₂ : PartialAssign n` are consistent if they agree on every
variable assigned by both. -/
def paConsistent {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ (v : Fin n) (b₁ b₂ : Bool), ρ₁ v = some b₁ → ρ₂ v = some b₂ → b₁ = b₂

/-- Symmetry of `paConsistent`. -/
theorem paConsistent_symm {n : Nat} {ρ₁ ρ₂ : PartialAssign n} (h : paConsistent ρ₁ ρ₂) :
    paConsistent ρ₂ ρ₁ :=
  fun v b₁ b₂ h₁ h₂ => (h v b₂ b₁ h₂ h₁).symm

/-- Reflexivity of `paConsistent`. -/
theorem paConsistent_refl {n : Nat} (ρ : PartialAssign n) : paConsistent ρ ρ :=
  fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)

/-- Left-biased union of two partial assignments: prefers `ρ₁` where defined, else `ρ₂`. -/
def paUnion {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : PartialAssign n :=
  fun v => match ρ₁ v with
    | some b => some b
    | none => ρ₂ v

/-- `ρ₁` is always a sub-assignment of `paUnion ρ₁ ρ₂`. -/
theorem paSub_paUnion_left {n : Nat} (ρ₁ ρ₂ : PartialAssign n) :
    paSub ρ₁ (paUnion ρ₁ ρ₂) := by
  intro v b hv
  simp [paUnion, hv]

/-- If `ρ₁` and `ρ₂` are consistent, then `ρ₂` is a sub-assignment of `paUnion ρ₁ ρ₂`. -/
theorem paSub_paUnion_right {n : Nat} {ρ₁ ρ₂ : PartialAssign n} (hc : paConsistent ρ₁ ρ₂) :
    paSub ρ₂ (paUnion ρ₁ ρ₂) := by
  intro v b hv
  dsimp only [paUnion]
  cases h₁ : ρ₁ v with
  | none => exact hv
  | some b₁ =>
      have heq := hc v b₁ b h₁ hv
      rw [heq]

/-- Total Boolean assignment `a : Assignment n` extends partial assignment `ρ : PartialAssign n`. -/
def paExtends {n : Nat} (ρ : PartialAssign n) (a : Assignment n) : Prop :=
  ∀ (v : Fin n) (b : Bool), ρ v = some b → a v = b

/-- Extension to a total assignment is anti-monotone under `paSub`. -/
theorem paExtends_mono {n : Nat} {ρ₁ ρ₂ : PartialAssign n} {a : Assignment n}
    (hsub : paSub ρ₁ ρ₂) (hext : paExtends ρ₂ a) : paExtends ρ₁ a :=
  fun v b hv => hext v b (hsub v b hv)

/-- Every partial assignment `ρ : PartialAssign n` extends to at least one total assignment. -/
theorem paExtends_exists {n : Nat} (ρ : PartialAssign n) :
    ∃ a : Assignment n, paExtends ρ a :=
  ⟨fun v => (ρ v).getD false, fun v b hv => by simp [hv]⟩

/-- Two partial assignments admit a common total extension iff they are consistent. -/
theorem paConsistent_iff_exists_common_ext {n : Nat} (ρ₁ ρ₂ : PartialAssign n) :
    paConsistent ρ₁ ρ₂ ↔ ∃ a : Assignment n, paExtends ρ₁ a ∧ paExtends ρ₂ a := by
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := paExtends_exists (paUnion ρ₁ ρ₂)
    exact ⟨a, paExtends_mono (paSub_paUnion_left ρ₁ ρ₂) ha,
      paExtends_mono (paSub_paUnion_right hc) ha⟩
  · rintro ⟨a, ha₁, ha₂⟩ v b₁ b₂ h₁ h₂
    rw [← ha₁ v b₁ h₁, ← ha₂ v b₂ h₂]

/-- Field-independent coordinate decomposition of Boolean assignments `Assignment n`.
Each Boolean variable `v : Fin n` depends only on a single atomic coordinate `coord v : ι`, and
every variable can be forced to either Boolean truth value by choosing an appropriate local value
at its coordinate. -/
structure BGCoordSpace (n : Nat) where
  ι : Type
  [fintype_ι : Fintype ι]
  [decEq_ι : DecidableEq ι]
  Val : ι → Type
  defaultVal : ∀ j : ι, Val j
  coord : Fin n → ι
  evalWorld : (∀ j : ι, Val j) → Assignment n
  evalWorld_local : ∀ (ω₁ ω₂ : ∀ j : ι, Val j) (v : Fin n),
    ω₁ (coord v) = ω₂ (coord v) → evalWorld ω₁ v = evalWorld ω₂ v
  exists_bool_witness : ∀ (v : Fin n) (b : Bool),
    ∃ val : Val (coord v), ∀ ω : ∀ j : ι, Val j, ω (coord v) = val → evalWorld ω v = b

attribute [instance] BGCoordSpace.fintype_ι BGCoordSpace.decEq_ι

/-- Ambient product world type `∀ j : S.ι, S.Val j` of a coordinate space `S`. -/
abbrev BGWorld {n : Nat} (S : BGCoordSpace n) : Type :=
  ∀ j : S.ι, S.Val j

/-- Coordinate associated with a `PCR` twin variable `w : Fin (2 * n)`. -/
def BGCoordSpace.twinCoord {n : Nat} (S : BGCoordSpace n) (w : Fin (2 * n)) : S.ι :=
  S.coord (twinVarBase w)

/-- Local predicate on `S.Val (S.twinCoord w)` certifying that `w` evaluates to `0` over every
commutative ring `F` (equivalently, `evalWorld ω (twinVarBase w)` kills `w`). -/
def BGCoordSpace.killsTwinVal {n : Nat} (S : BGCoordSpace n) (w : Fin (2 * n))
    (val : S.Val (S.twinCoord w)) : Prop :=
  ∀ ω : BGWorld S, ω (S.twinCoord w) = val →
    S.evalWorld ω (twinVarBase w) = (litForTwinVar w).sign

/-- Every twin variable `w : Fin (2 * n)` admits a local killing value in `S.Val (S.twinCoord w)`. -/
theorem BGCoordSpace.exists_killsTwinVal {n : Nat} (S : BGCoordSpace n) (w : Fin (2 * n)) :
    ∃ val : S.Val (S.twinCoord w), S.killsTwinVal w val :=
  S.exists_bool_witness (twinVarBase w) (litForTwinVar w).sign

/-- Any world satisfying `S.killsTwinVal w (ω (S.twinCoord w))` makes `pcrBoolAssign F (S.evalWorld ω) w = 0`
over EVERY commutative ring `[CommRing F]`. -/
theorem BGCoordSpace.pcrBoolAssign_zero_of_killsTwinVal {F : Type} [CommRing F] {n : Nat}
    (S : BGCoordSpace n) {w : Fin (2 * n)} {ω : BGWorld S}
    (hk : S.killsTwinVal w (ω (S.twinCoord w))) :
    pcrBoolAssign F (S.evalWorld ω) w = 0 := by
  have hev : (litForTwinVar w).eval (S.evalWorld ω) = true := by
    dsimp only [Lit.eval]
    rw [litForTwinVar_var, hk ω rfl]
    exact beq_self_eq_true _
  exact pcrBoolAssign_eq_zero_of_litForTwinVar (F := F) (a := S.evalWorld ω) (w := w) hev

/-- If two worlds agree on all coordinates touched by monomial `e`, then `e` evaluates identically
under `pcrBoolAssign F (S.evalWorld _)`. -/
theorem BGCoordSpace.eval_monomial_eq_of_agree {F : Type} [CommRing F] {n : Nat}
    (S : BGCoordSpace n) (e : Fin (2 * n) →₀ Nat) {ω₁ ω₂ : BGWorld S}
    (hag : ∀ w ∈ e.support, ω₁ (S.twinCoord w) = ω₂ (S.twinCoord w)) :
    (e.prod fun w k => pcrBoolAssign F (S.evalWorld ω₁) w ^ k) =
      (e.prod fun w k => pcrBoolAssign F (S.evalWorld ω₂) w ^ k) := by
  apply eval_monomial_eq_of_agree_on_baseVars
  intro v hv
  dsimp only [monoBaseVars] at hv
  rw [Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact S.evalWorld_local ω₁ ω₂ (twinVarBase w) (hag w hw)

/-- Canonical single-variable Boolean coordinate space `boolCoordSpace n` (`ι = Fin n`, `Val = Bool`). -/
def boolCoordSpace (n : Nat) : BGCoordSpace n where
  ι := Fin n
  Val := fun _ => Bool
  defaultVal := fun _ => false
  coord := fun v => v
  evalWorld := fun ω => ω
  evalWorld_local := fun _ _ _ h => h
  exists_bool_witness := fun _ b => ⟨b, fun _ h => h⟩

/-! ## Section 2: Abstract `2`-Merge Configurations & Universal Bonacina–Galesi Locality Lemma -/

/-- A Bonacina–Galesi `2`-merge block (`BGBlock S`): two distinct coordinates `c₁ ≠ c₂` equipped
with nonempty local predicates `P₁` and `P₂`, satisfied whenever `P₁ (ω c₁) ∨ P₂ (ω c₂)`. -/
structure BGBlock {n : Nat} (S : BGCoordSpace n) where
  c₁ : S.ι
  c₂ : S.ι
  hne : c₁ ≠ c₂
  P₁ : S.Val c₁ → Prop
  P₂ : S.Val c₂ → Prop
  hP₁ : ∃ x : S.Val c₁, P₁ x
  hP₂ : ∃ y : S.Val c₂, P₂ y

/-- Two-element coordinate support `{B.c₁, B.c₂}` of a `BGBlock S`. -/
def BGBlock.coords {n : Nat} {S : BGCoordSpace n} (B : BGBlock S) : Finset S.ι :=
  {B.c₁, B.c₂}

/-- Cardinality of `B.coords` is always `2`. -/
theorem BGBlock.card_coords {n : Nat} {S : BGCoordSpace n} (B : BGBlock S) :
    B.coords.card = 2 :=
  Finset.card_pair B.hne

/-- Membership characterization for `B.coords`. -/
theorem BGBlock.mem_coords_iff {n : Nat} {S : BGCoordSpace n} (B : BGBlock S) (j : S.ι) :
    j ∈ B.coords ↔ j = B.c₁ ∨ j = B.c₂ := by
  simp [BGBlock.coords]

/-- Semantic satisfaction of a `BGBlock S` by a world `ω : BGWorld S`. -/
def BGBlock.sat {n : Nat} {S : BGCoordSpace n} (B : BGBlock S) (ω : BGWorld S) : Prop :=
  B.P₁ (ω B.c₁) ∨ B.P₂ (ω B.c₂)

/-- Locality of `BGBlock.sat`: depends only on `ω B.c₁` and `ω B.c₂`. -/
theorem BGBlock.sat_of_agree {n : Nat} {S : BGCoordSpace n} (B : BGBlock S)
    {ω₁ ω₂ : BGWorld S} (h₁ : ω₁ B.c₁ = ω₂ B.c₁) (h₂ : ω₁ B.c₂ = ω₂ B.c₂)
    (hs : B.sat ω₁) : B.sat ω₂ := by
  rcases hs with h | h
  · exact Or.inl (h₁ ▸ h)
  · exact Or.inr (h₂ ▸ h)

/-- **Core `2`-Merge Extension Property (`BGBlock.exists_sat_fixing`):**
Given any coordinate `j ∈ B.coords` and any desired local value `v : S.Val j`, there exists a
world `ω` satisfying `B` with `ω j = v`. -/
theorem BGBlock.exists_sat_fixing {n : Nat} {S : BGCoordSpace n} (B : BGBlock S)
    {j : S.ι} (hj : j ∈ B.coords) (v : S.Val j) :
    ∃ ω : BGWorld S, B.sat ω ∧ ω j = v := by
  classical
  rcases (B.mem_coords_iff j).mp hj with rfl | rfl
  · obtain ⟨y, hy⟩ := B.hP₂
    let ω : BGWorld S := fun k =>
      if h1 : k = B.c₁ then h1 ▸ v
      else if h2 : k = B.c₂ then h2 ▸ y
      else S.defaultVal k
    refine ⟨ω, Or.inr ?_, ?_⟩
    · have h21 : B.c₂ ≠ B.c₁ := B.hne.symm
      simpa [ω, h21] using hy
    · simp [ω]
  · obtain ⟨x, hx⟩ := B.hP₁
    let ω : BGWorld S := fun k =>
      if h2 : k = B.c₂ then h2 ▸ v
      else if h1 : k = B.c₁ then h1 ▸ x
      else S.defaultVal k
    refine ⟨ω, Or.inl ?_, ?_⟩
    · simpa [ω, B.hne] using hx
    · simp [ω]

/-- A Bonacina–Galesi `2`-merge configuration `BGConfig S`: a list of pairwise coordinate-disjoint
`BGBlock S` blocks. -/
structure BGConfig {n : Nat} (S : BGCoordSpace n) where
  blocks : List (BGBlock S)
  disjoint_blocks : blocks.Pairwise (fun A B => Disjoint A.coords B.coords)

/-- The empty `BGConfig S` with `0` blocks. -/
def BGConfig.empty {n : Nat} (S : BGCoordSpace n) : BGConfig S where
  blocks := []
  disjoint_blocks := List.Pairwise.nil

/-- Union of all coordinate supports appearing in `Z.blocks`. -/
def BGConfig.coords {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) : Finset S.ι :=
  Z.blocks.foldr (fun B acc => B.coords ∪ acc) ∅

/-- Membership in `Z.coords` iff membership in some `B.coords` for `B ∈ Z.blocks`. -/
theorem BGConfig.mem_coords_iff {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) (j : S.ι) :
    j ∈ Z.coords ↔ ∃ B ∈ Z.blocks, j ∈ B.coords := by
  dsimp only [BGConfig.coords]
  induction Z.blocks with
  | nil => simp
  | cons B bs ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨B', hB', hj⟩)
        · exact ⟨B, Or.inl rfl, h⟩
        · exact ⟨B', Or.inr hB', hj⟩
      · rintro ⟨B', rfl | hB', hj⟩
        · exact Or.inl hj
        · exact Or.inr ⟨B', hB', hj⟩

/-- Exact coordinate cardinality `Z.coords.card = 2 * Z.blocks.length`. -/
theorem BGConfig.card_coords {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) :
    Z.coords.card = 2 * Z.blocks.length := by
  suffices h : ∀ (bs : List (BGBlock S)),
      bs.Pairwise (fun A B => Disjoint A.coords B.coords) →
      (bs.foldr (fun (B : BGBlock S) acc => B.coords ∪ acc) ∅).card = 2 * bs.length from
    h Z.blocks Z.disjoint_blocks
  intro bs hpw
  induction bs with
  | nil => simp
  | cons B bs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hB, hbs⟩
      have hdisj : Disjoint B.coords (bs.foldr (fun (B' : BGBlock S) acc => B'.coords ∪ acc) ∅) := by
        rw [Finset.disjoint_right]
        intro j hj
        have hex : ∃ B' ∈ bs, j ∈ B'.coords := by
          clear hpw hB hbs ih
          induction bs with
          | nil => simp at hj
          | cons B0 bs0 ih0 =>
              simp only [List.foldr_cons, Finset.mem_union] at hj
              rcases hj with h0 | h1
              · exact ⟨B0, List.mem_cons_self, h0⟩
              · obtain ⟨B', hB', hj'⟩ := ih0 h1
                exact ⟨B', List.mem_cons_of_mem _ hB', hj'⟩
        obtain ⟨B', hB', hj'⟩ := hex
        exact Finset.disjoint_right.mp (hB B' hB') hj'
      simp only [List.foldr_cons, List.length_cons]
      rw [Finset.card_union_of_disjoint hdisj, B.card_coords, ih hbs]
      omega

/-- World `ω : BGWorld S` satisfies `Z : BGConfig S` if it satisfies every block in `Z.blocks`. -/
def BGConfig.satisfies {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) (ω : BGWorld S) : Prop :=
  ∀ B ∈ Z.blocks, B.sat ω

/-- Partial-assignment family induced by `Z : BGConfig S`: all partial assignments consistent with
at least one `Z`-satisfying world. -/
def BGConfig.partialFamily {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) :
    Set (PartialAssign n) :=
  { ρ | ∃ ω : BGWorld S, Z.satisfies ω ∧ paExtends ρ (S.evalWorld ω) }

/-- Semantic implication `Z.implies cfg` over any `[CommRing F]`: every `Z`-satisfying world
makes every polynomial in `cfg` vanish under `pcrBoolAssign F (S.evalWorld ω)`. -/
def BGConfig.implies {F : Type} [CommRing F] {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S)
    (cfg : List (SparsePoly F (2 * n))) : Prop :=
  ∀ ω : BGWorld S, Z.satisfies ω → ∀ p ∈ cfg,
    SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F (S.evalWorld ω)) = 0

/-- Every `BGConfig S` is satisfiable (nonempty family of worlds). -/
theorem BGConfig.satisfiable {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) :
    ∃ ω : BGWorld S, Z.satisfies ω := by
  classical
  have hidx_disj : ∀ (b₁ b₂ : Fin Z.blocks.length) (j : S.ι),
      j ∈ (Z.blocks[b₁]).coords → j ∈ (Z.blocks[b₂]).coords → b₁ = b₂ := by
    intro b₁ b₂ j hj₁ hj₂
    by_contra hne
    have hlt_or : b₁.val < b₂.val ∨ b₂.val < b₁.val :=
      Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv))
    rcases hlt_or with hlt | hlt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp Z.disjoint_blocks
        b₁.val b₂.val b₁.isLt b₂.isLt hlt) hj₁ hj₂
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp Z.disjoint_blocks
        b₂.val b₁.val b₂.isLt b₁.isLt hlt) hj₂ hj₁
  let blkW : Fin Z.blocks.length → BGWorld S := fun bi =>
    Classical.choose ((Z.blocks[bi]).exists_sat_fixing
      (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inl rfl))
      (Classical.choose (Z.blocks[bi]).hP₁))
  have hblkW : ∀ bi : Fin Z.blocks.length, (Z.blocks[bi]).sat (blkW bi) := fun bi =>
    (Classical.choose_spec ((Z.blocks[bi]).exists_sat_fixing
      (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inl rfl))
      (Classical.choose (Z.blocks[bi]).hP₁))).1
  let ω : BGWorld S := fun j =>
    if hex : ∃ b : Fin Z.blocks.length, j ∈ (Z.blocks[b]).coords then
      blkW (Classical.choose hex) j
    else
      S.defaultVal j
  refine ⟨ω, fun B hB => ?_⟩
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hB
  let bi : Fin Z.blocks.length := ⟨idx, hlt⟩
  have hag : ∀ j ∈ (Z.blocks[bi]).coords, blkW bi j = ω j := by
    intro j hj
    have hex : ∃ b : Fin Z.blocks.length, j ∈ (Z.blocks[b]).coords := ⟨bi, hj⟩
    dsimp only [ω]
    simp only [hex, ↓reduceDIte]
    exact congrArg (fun k => blkW k j)
      (hidx_disj bi (Classical.choose hex) j hj (Classical.choose_spec hex))
  exact (Z.blocks[bi]).sat_of_agree
    (hag _ (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inl rfl)))
    (hag _ (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inr rfl)))
    (hblkW bi)

/-- Appending a coordinate-disjoint block `B` to `Z : BGConfig S` yields a valid `BGConfig S`. -/
def BGConfig.appendBlock {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) (B : BGBlock S)
    (hdisj : Disjoint B.coords Z.coords) : BGConfig S where
  blocks := Z.blocks ++ [B]
  disjoint_blocks := by
    rw [List.pairwise_append]
    refine ⟨Z.disjoint_blocks, List.pairwise_singleton _ _, fun A hA B' hB' => ?_⟩
    rw [List.mem_singleton] at hB'
    subst hB'
    rw [Finset.disjoint_left]
    intro j hjA hjB
    exact Finset.disjoint_left.mp hdisj hjB ((Z.mem_coords_iff j).mpr ⟨A, hA, hjA⟩)

/-- Coordinate support of `Z.appendBlock B hdisj` equals `Z.coords ∪ B.coords`. -/
theorem BGConfig.coords_appendBlock {n : Nat} {S : BGCoordSpace n} (Z : BGConfig S) (B : BGBlock S)
    (hdisj : Disjoint B.coords Z.coords) :
    (Z.appendBlock B hdisj).coords = Z.coords ∪ B.coords := by
  ext j
  simp only [BGConfig.mem_coords_iff, BGConfig.appendBlock, List.mem_append, List.mem_singleton,
    Finset.mem_union]
  constructor
  · rintro ⟨A, hA | rfl, hj⟩
    · exact Or.inl ⟨A, hA, hj⟩
    · exact Or.inr hj
  · rintro (⟨A, hA, hj⟩ | hj)
    · exact ⟨A, Or.inl hA, hj⟩
    · exact ⟨B, Or.inr rfl, hj⟩

/-- **Universal Bonacina–Galesi Locality Lemma (`bg_locality_lemma`):**
Over EVERY `[Field F]` and EVERY coordinate space `S : BGCoordSpace n`, if `Z : BGConfig S`
semantically implies `cfg : List (SparsePoly F (2 * n))`, then there exists a compressed
`Z' : BGConfig S` such that:
1. `Z'.coords ⊆ Z.coords`,
2. `Z'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg`, and
3. `Z'.implies cfg`. -/
theorem bg_locality_lemma {F : Type} [Field F] {n : Nat} {S : BGCoordSpace n}
    (Z : BGConfig S) (cfg : List (SparsePoly F (2 * n))) (himp : Z.implies cfg) :
    ∃ Z' : BGConfig S,
      Z'.coords ⊆ Z.coords ∧
      Z'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg ∧
      Z'.implies cfg := by
  classical
  let U : Finset (Fin (2 * n) →₀ Nat) := cfgAllMonos cfg
  have hU_le : U.card ≤ cfgPCRMonomialSpace cfg := card_cfgAllMonos_le_cfgPCRMonomialSpace cfg
  let nbr : (Fin (2 * n) →₀ Nat) → Finset (Fin Z.blocks.length) := fun e =>
    Finset.univ.filter (fun bi => ∃ w ∈ e.support, S.twinCoord w ∈ (Z.blocks[bi]).coords)
  let score : Finset (Fin (2 * n) →₀ Nat) → Int := fun A =>
    2 * (A.card : Int) - ((A.biUnion nbr).card : Int)
  have hpow_ne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ := Finset.exists_max_image U.powerset score hpow_ne
  have hU₁_sub : U₁ ⊆ U := Finset.mem_powerset.mp hU₁_mem
  have hscore_ge0 : 0 ≤ score U₁ := by
    have h0 := hU₁_max ∅ (Finset.empty_mem_powerset U)
    simp only [score, Finset.card_empty, Finset.biUnion_empty, Nat.cast_zero, mul_zero,
      sub_zero] at h0
    exact h0
  let M₁ : Finset (Fin Z.blocks.length) := U₁.biUnion nbr
  have hM₁_le : M₁.card ≤ 2 * U₁.card := by
    change 0 ≤ 2 * (U₁.card : Int) - (M₁.card : Int) at hscore_ge0
    omega
  let U₂ : Finset (Fin (2 * n) →₀ Nat) := U \ U₁
  let M₂ : Finset (Fin Z.blocks.length) := Finset.univ \ M₁
  have hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion nbr) ∩ M₂).card := by
    intro A hA
    have hA_sub : A ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hA hx)).1
    have hdisj_AU : Disjoint U₁ A := by
      rw [Finset.disjoint_right]
      intro x hx
      exact (Finset.mem_sdiff.mp (hA hx)).2
    have hUA_sub : U₁ ∪ A ⊆ U := Finset.union_subset hU₁_sub hA_sub
    have hmax := hU₁_max (U₁ ∪ A) (Finset.mem_powerset.mpr hUA_sub)
    have hcard_union : (U₁ ∪ A).card = U₁.card + A.card := Finset.card_union_of_disjoint hdisj_AU
    have hbi_union : (U₁ ∪ A).biUnion nbr = M₁ ∪ ((A.biUnion nbr) ∩ M₂) := by
      ext bi
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_inter, M₁, M₂, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he1 | he2, hbi⟩
        · exact Or.inl ⟨e, he1, hbi⟩
        · by_cases hm : ∃ e' ∈ U₁, bi ∈ nbr e'
          · exact Or.inl hm
          · exact Or.inr ⟨⟨e, he2, hbi⟩, hm⟩
      · rintro (⟨e, he, hbi⟩ | ⟨⟨e, he, hbi⟩, _⟩)
        · exact ⟨e, Or.inl he, hbi⟩
        · exact ⟨e, Or.inr he, hbi⟩
    have hdisj_M : Disjoint M₁ ((A.biUnion nbr) ∩ M₂) := by
      rw [Finset.disjoint_right]
      intro bi hbi
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hbi).2).2
    have hbi_card : ((U₁ ∪ A).biUnion nbr).card = M₁.card + ((A.biUnion nbr) ∩ M₂).card := by
      rw [hbi_union, Finset.card_union_of_disjoint hdisj_M]
    dsimp only [score] at hmax
    change 2 * ((U₁ ∪ A).card : Int) - (((U₁ ∪ A).biUnion nbr).card : Int) ≤
      2 * (U₁.card : Int) - (M₁.card : Int) at hmax
    rw [hcard_union, hbi_card] at hmax
    push_cast at hmax
    omega
  obtain ⟨f₁, f₂, hf₁_inj, hf₂_inj, hf_disj, hf_mem⟩ :=
    exists_two_matching_on_finset U₂ M₂ nbr hhall
  -- For each `e ∈ U₂`, extract twin variables `w₁, w₂ ∈ e.support` hitting blocks `f₁ e` and `f₂ e`.
  have hw₁_ex : ∀ e : { x // x ∈ U₂ },
      ∃ w : Fin (2 * n), w ∈ e.1.support ∧ S.twinCoord w ∈ (Z.blocks[f₁ e]).coords := fun e => by
    have h := (Finset.mem_inter.mp (hf_mem e).1).1
    exact (Finset.mem_filter.mp h).2
  have hw₂_ex : ∀ e : { x // x ∈ U₂ },
      ∃ w : Fin (2 * n), w ∈ e.1.support ∧ S.twinCoord w ∈ (Z.blocks[f₂ e]).coords := fun e => by
    have h := (Finset.mem_inter.mp (hf_mem e).2).1
    exact (Finset.mem_filter.mp h).2
  let w₁Of : (e : { x // x ∈ U₂ }) → { w : Fin (2 * n) // w ∈ e.1.support } := fun e =>
    ⟨Classical.choose (hw₁_ex e), (Classical.choose_spec (hw₁_ex e)).1⟩
  let w₂Of : (e : { x // x ∈ U₂ }) → { w : Fin (2 * n) // w ∈ e.1.support } := fun e =>
    ⟨Classical.choose (hw₂_ex e), (Classical.choose_spec (hw₂_ex e)).1⟩
  have hw₁_in : ∀ e, S.twinCoord (w₁Of e).1 ∈ (Z.blocks[f₁ e]).coords := fun e =>
    (Classical.choose_spec (hw₁_ex e)).2
  have hw₂_in : ∀ e, S.twinCoord (w₂Of e).1 ∈ (Z.blocks[f₂ e]).coords := fun e =>
    (Classical.choose_spec (hw₂_ex e)).2
  have hZ_idx_disj : ∀ (b₁ b₂ : Fin Z.blocks.length) (j : S.ι),
      j ∈ (Z.blocks[b₁]).coords → j ∈ (Z.blocks[b₂]).coords → b₁ = b₂ := by
    intro b₁ b₂ j hj₁ hj₂
    by_contra hne
    have hlt_or : b₁.val < b₂.val ∨ b₂.val < b₁.val :=
      Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv))
    rcases hlt_or with hlt | hlt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp Z.disjoint_blocks
        b₁.val b₂.val b₁.isLt b₂.isLt hlt) hj₁ hj₂
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp Z.disjoint_blocks
        b₂.val b₁.val b₂.isLt b₁.isLt hlt) hj₂ hj₁
  let newBlock : { x // x ∈ U₂ } → BGBlock S := fun e =>
    { c₁ := S.twinCoord (w₁Of e).1
      c₂ := S.twinCoord (w₂Of e).1
      hne := fun heq => hf_disj e e (hZ_idx_disj (f₁ e) (f₂ e) _ (hw₁_in e) (heq ▸ hw₂_in e))
      P₁ := S.killsTwinVal (w₁Of e).1
      P₂ := S.killsTwinVal (w₂Of e).1
      hP₁ := S.exists_killsTwinVal (w₁Of e).1
      hP₂ := S.exists_killsTwinVal (w₂Of e).1 }
  let keptBlocks : List (BGBlock S) := M₁.toList.map (fun bi => Z.blocks[bi])
  let addedBlocks : List (BGBlock S) := U₂.attach.toList.map newBlock
  have hdisj_kept : keptBlocks.Pairwise (fun A B => Disjoint A.coords B.coords) := by
    dsimp only [keptBlocks]
    rw [List.pairwise_map]
    refine (Finset.nodup_toList M₁).imp_of_mem ?_
    intro bi₁ bi₂ _ _ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne (hZ_idx_disj bi₁ bi₂ j hj₁ hj₂)
  have hdisj_added : addedBlocks.Pairwise (fun A B => Disjoint A.coords B.coords) := by
    dsimp only [addedBlocks]
    rw [List.pairwise_map]
    refine (Finset.nodup_toList U₂.attach).imp_of_mem ?_
    intro e₁ e₂ _ _ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [newBlock, BGBlock.mem_coords_iff] at hj₁ hj₂
    rcases hj₁ with rfl | rfl <;> rcases hj₂ with h | h
    · exact hne (hf₁_inj (hZ_idx_disj (f₁ e₁) (f₁ e₂) _ (hw₁_in e₁) (h ▸ hw₁_in e₂)))
    · exact hf_disj e₁ e₂ (hZ_idx_disj (f₁ e₁) (f₂ e₂) _ (hw₁_in e₁) (h ▸ hw₂_in e₂))
    · exact hf_disj e₂ e₁ (hZ_idx_disj (f₁ e₂) (f₂ e₁) _ (h ▸ hw₁_in e₂) (hw₂_in e₁))
    · exact hne (hf₂_inj (hZ_idx_disj (f₂ e₁) (f₂ e₂) _ (hw₂_in e₁) (h ▸ hw₂_in e₂)))
  have hdisj_cross : ∀ A ∈ keptBlocks, ∀ B ∈ addedBlocks, Disjoint A.coords B.coords := by
    intro A hA B hB
    obtain ⟨bi, hbi, rfl⟩ := List.mem_map.mp hA
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hB
    have hbi_M₁ : bi ∈ M₁ := Finset.mem_toList.mp hbi
    have hf₁_M₂ : f₁ e ∉ M₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2
    have hf₂_M₂ : f₂ e ∉ M₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2
    rw [Finset.disjoint_right]
    intro j hjB hjA
    simp only [newBlock, BGBlock.mem_coords_iff] at hjB
    rcases hjB with rfl | rfl
    · exact hf₁_M₂ (hZ_idx_disj (f₁ e) bi _ (hw₁_in e) hjA ▸ hbi_M₁)
    · exact hf₂_M₂ (hZ_idx_disj (f₂ e) bi _ (hw₂_in e) hjA ▸ hbi_M₁)
  let Z' : BGConfig S :=
    { blocks := keptBlocks ++ addedBlocks
      disjoint_blocks := by
        rw [List.pairwise_append]
        exact ⟨hdisj_kept, hdisj_added, hdisj_cross⟩ }
  have hZ'_coords_sub : Z'.coords ⊆ Z.coords := by
    intro j hj
    obtain ⟨B, hB, hjB⟩ := (Z'.mem_coords_iff j).mp hj
    rcases List.mem_append.mp hB with hkept | hadded
    · obtain ⟨bi, _, rfl⟩ := List.mem_map.mp hkept
      exact (Z.mem_coords_iff j).mpr ⟨Z.blocks[bi], List.getElem_mem bi.isLt, hjB⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hadded
      simp only [newBlock, BGBlock.mem_coords_iff] at hjB
      rcases hjB with rfl | rfl
      · exact (Z.mem_coords_iff _).mpr ⟨Z.blocks[f₁ e], List.getElem_mem (f₁ e).isLt, hw₁_in e⟩
      · exact (Z.mem_coords_iff _).mpr ⟨Z.blocks[f₂ e], List.getElem_mem (f₂ e).isLt, hw₂_in e⟩
  have hZ'_len : Z'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg := by
    have hlen : Z'.blocks.length = M₁.card + U₂.card := by
      simp [Z', keptBlocks, addedBlocks, Finset.length_toList]
    have hU_sum : U₁.card + U₂.card = U.card := by
      have hcard := Finset.card_sdiff_add_card_inter U U₁
      have hinter : U ∩ U₁ = U₁ := Finset.inter_eq_right.mpr hU₁_sub
      rw [hinter] at hcard
      dsimp only [U₂]
      omega
    omega
  refine ⟨Z', hZ'_coords_sub, hZ'_len, ?_⟩
  intro ω hZ'_sat p hp
  -- For each block `bi` of `Z`, build a local world `blkWorld bi` satisfying `Z.blocks[bi]` while
  -- preserving `ω` on `M₁`, and preserving the killing coordinate on `f₁ e` / `f₂ e` when active.
  have hblk_ex : ∀ bi : Fin Z.blocks.length,
      ∃ w : BGWorld S,
        (Z.blocks[bi]).sat w ∧
        (bi ∈ M₁ → w = ω) ∧
        (∀ e : { x // x ∈ U₂ }, f₁ e = bi →
          S.killsTwinVal (w₁Of e).1 (ω (S.twinCoord (w₁Of e).1)) →
          w (S.twinCoord (w₁Of e).1) = ω (S.twinCoord (w₁Of e).1)) ∧
        (∀ e : { x // x ∈ U₂ }, f₂ e = bi →
          S.killsTwinVal (w₂Of e).1 (ω (S.twinCoord (w₂Of e).1)) →
          w (S.twinCoord (w₂Of e).1) = ω (S.twinCoord (w₂Of e).1)) := by
    intro bi
    by_cases hbi_M₁ : bi ∈ M₁
    · have hsat_bi : (Z.blocks[bi]).sat ω :=
        hZ'_sat (Z.blocks[bi]) (List.mem_append_left _
          (List.mem_map.mpr ⟨bi, Finset.mem_toList.mpr hbi_M₁, rfl⟩))
      exact ⟨ω, hsat_bi, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · by_cases hf1 : ∃ e : { x // x ∈ U₂ }, f₁ e = bi
      · obtain ⟨e₀, he₀⟩ := hf1
        have hw1_bi : S.twinCoord (w₁Of e₀).1 ∈ (Z.blocks[bi]).coords := by
          have hblk_eq : Z.blocks[bi] = Z.blocks[f₁ e₀] := by cases he₀; rfl
          rw [hblk_eq]; exact hw₁_in e₀
        obtain ⟨w, hwsat, hwfix⟩ := (Z.blocks[bi]).exists_sat_fixing
          hw1_bi (ω (S.twinCoord (w₁Of e₀).1))
        refine ⟨w, hwsat, fun h => absurd h hbi_M₁, ?_, ?_⟩
        · intro e he _
          have heq : e = e₀ := hf₁_inj (he.trans he₀.symm)
          subst heq; exact hwfix
        · intro e he _
          exact False.elim (hf_disj e₀ e (he₀.trans he.symm))
      · by_cases hf2 : ∃ e : { x // x ∈ U₂ }, f₂ e = bi
        · obtain ⟨e₀, he₀⟩ := hf2
          have hw2_bi : S.twinCoord (w₂Of e₀).1 ∈ (Z.blocks[bi]).coords := by
            have hblk_eq : Z.blocks[bi] = Z.blocks[f₂ e₀] := by cases he₀; rfl
            rw [hblk_eq]; exact hw₂_in e₀
          obtain ⟨w, hwsat, hwfix⟩ := (Z.blocks[bi]).exists_sat_fixing
            hw2_bi (ω (S.twinCoord (w₂Of e₀).1))
          refine ⟨w, hwsat, fun h => absurd h hbi_M₁, ?_, ?_⟩
          · intro e he _
            exact False.elim (hf1 ⟨e, he⟩)
          · intro e he _
            have heq : e = e₀ := hf₂_inj (he.trans he₀.symm)
            subst heq; exact hwfix
        · obtain ⟨x, hx⟩ := (Z.blocks[bi]).hP₁
          obtain ⟨w, hwsat, _⟩ := (Z.blocks[bi]).exists_sat_fixing
            (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inl rfl)) x
          exact ⟨w, hwsat, fun h => absurd h hbi_M₁,
            fun e he _ => False.elim (hf1 ⟨e, he⟩),
            fun e he _ => False.elim (hf2 ⟨e, he⟩)⟩
  let blkWorld : Fin Z.blocks.length → BGWorld S := fun bi => Classical.choose (hblk_ex bi)
  have hblk_spec := fun bi => Classical.choose_spec (hblk_ex bi)
  let ω' : BGWorld S := fun j =>
    if hex : ∃ bi : Fin Z.blocks.length, j ∈ (Z.blocks[bi]).coords then
      blkWorld (Classical.choose hex) j
    else
      ω j
  have hω'_blk : ∀ (bi : Fin Z.blocks.length) (j : S.ι),
      j ∈ (Z.blocks[bi]).coords → ω' j = blkWorld bi j := by
    intro bi j hj
    have hex : ∃ bj : Fin Z.blocks.length, j ∈ (Z.blocks[bj]).coords := ⟨bi, hj⟩
    dsimp only [ω']
    simp only [hex, ↓reduceDIte]
    exact congrArg (fun k => blkWorld k j)
      (hZ_idx_disj (Classical.choose hex) bi j (Classical.choose_spec hex) hj)
  have hZ_sat' : Z.satisfies ω' := by
    intro B hB
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hB
    let bi : Fin Z.blocks.length := ⟨idx, hlt⟩
    exact (Z.blocks[bi]).sat_of_agree
      (hω'_blk bi _ (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inl rfl))).symm
      (hω'_blk bi _ (((Z.blocks[bi]).mem_coords_iff _).mpr (Or.inr rfl))).symm
      (hblk_spec bi).1
  have hp_zero := himp ω' hZ_sat' p hp
  rw [eval_sparsePolyToMvPoly_eq_sum] at hp_zero ⊢
  rw [← hp_zero]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  have heU : e ∈ U := mem_cfgAllMonos_iff.mpr ⟨p, hp, he⟩
  by_cases heU₁ : e ∈ U₁
  · apply S.eval_monomial_eq_of_agree
    intro w hw
    by_cases hex : ∃ bi : Fin Z.blocks.length, S.twinCoord w ∈ (Z.blocks[bi]).coords
    · obtain ⟨bi, hbi⟩ := hex
      have hbi_M₁ : bi ∈ M₁ :=
        Finset.mem_biUnion.mpr ⟨e, heU₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hbi⟩⟩
      have hbw : blkWorld bi = ω := (hblk_spec bi).2.1 hbi_M₁
      rw [hω'_blk bi _ hbi, hbw]
    · dsimp only [ω']
      exact (dite_eq_right_iff.mpr (fun h => False.elim (hex h))).symm
  · have heU₂ : e ∈ U₂ := Finset.mem_sdiff.mpr ⟨heU, heU₁⟩
    let eSub : { x // x ∈ U₂ } := ⟨e, heU₂⟩
    have hBe_in : newBlock eSub ∈ Z'.blocks :=
      List.mem_append_right _ (List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    rcases hZ'_sat _ hBe_in with hk1 | hk2
    · have hz1 : pcrBoolAssign F (S.evalWorld ω) (w₁Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal hk1
      have hagree1 : ω' (S.twinCoord (w₁Of eSub).1) = ω (S.twinCoord (w₁Of eSub).1) := by
        rw [hω'_blk (f₁ eSub) _ (hw₁_in eSub)]
        exact (hblk_spec (f₁ eSub)).2.2.1 eSub rfl hk1
      have hz1' : pcrBoolAssign F (S.evalWorld ω') (w₁Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal (hagree1.symm ▸ hk1)
      rw [eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2 hz1,
        eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2 hz1']
    · have hz2 : pcrBoolAssign F (S.evalWorld ω) (w₂Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal hk2
      have hagree2 : ω' (S.twinCoord (w₂Of eSub).1) = ω (S.twinCoord (w₂Of eSub).1) := by
        rw [hω'_blk (f₂ eSub) _ (hw₂_in eSub)]
        exact (hblk_spec (f₂ eSub)).2.2.2 eSub rfl hk2
      have hz2' : pcrBoolAssign F (S.evalWorld ω') (w₂Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal (hagree2.symm ▸ hk2)
      rw [eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2 hz2,
        eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2 hz2']

/-! ## Section 3: Abstract `k`-Matching Families (`IsKFamily`) & Master Space Lower Bound -/

/-- **Bonacina–Galesi `k`-Matching Family (`IsKFamily S cnf k`):**
Purely combinatorial (`Field`-independent) family of admissible coordinate subsets `adm` over a
coordinate space `S : BGCoordSpace n` for a CNF formula `cnf : CNF n`, satisfying:
1. `empty_adm`: the empty coordinate set is admissible;
2. `sub_closed`: admissibility is downward-closed under coordinate restriction;
3. `extend_clause`: whenever `adm C` holds with `C.card + 2 ≤ k` and `c ∈ cnf`, either `c` is
   already satisfied by every world in `S`, or there exists a coordinate-disjoint `BGBlock S`
   whose addition keeps `C ∪ B.coords` admissible and forces `c` to evaluate to `true`. -/
structure IsKFamily {n : Nat} (S : BGCoordSpace n) (cnf : CNF n) (k : Nat) where
  adm : Finset S.ι → Prop
  empty_adm : adm ∅
  sub_closed : ∀ {C₁ C₂ : Finset S.ι}, adm C₂ → C₁ ⊆ C₂ → adm C₁
  extend_clause : ∀ {C : Finset S.ι}, adm C → C.card + 2 ≤ k → ∀ c ∈ cnf,
    (∀ ω : BGWorld S, c.eval (S.evalWorld ω) = true) ∨
    ∃ B : BGBlock S, Disjoint B.coords C ∧ adm (C ∪ B.coords) ∧
      (∀ ω : BGWorld S, B.sat ω → c.eval (S.evalWorld ω) = true)

private theorem pcrBoolAssign_sq_sub_bg {F : Type} [CommRing F] {n : Nat}
    (a : Assignment n) (v : Fin (2 * n)) :
    pcrBoolAssign F a v ^ 2 - pcrBoolAssign F a v = 0 := by
  dsimp only [pcrBoolAssign]
  split_ifs <;> ring

private theorem mem_map_getD_of_lt_bg {α : Type} {xs : List α} {keep : List Nat} {d : α}
    (hlt : ∀ i ∈ keep, i < xs.length) {y : α} (hy : y ∈ keep.map fun i => xs.getD i d) :
    y ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  have hiLt := hlt i hi
  rw [bbGetD_eq_getElem xs hiLt d]
  exact List.getElem_mem hiLt

/-- **Bonacina–Galesi Monomial-Space Invariant (`bg_kfamily_space_invariant`):**
Over EVERY field `[Field F]`, if `cnf : CNF n` admits a `k`-matching family `ℋ : IsKFamily S cnf k`,
then along ANY valid `PCRSpaceStep` sequence of peak monomial space `s` satisfying `4 * s ≤ k + 2`,
starting from an admissible `Z : BGConfig S` with `Z.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg`
and `Z.implies cfg`, there survives an admissible configuration `Z'` implying the final blackboard. -/
theorem bg_kfamily_space_invariant {F : Type} [Field F] {n k s : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} (ℋ : IsKFamily S cnf k)
    (hs : 4 * s ≤ k + 2)
    (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n))
    (hvalid : pcrSpaceValid cnf cfg ss)
    (htrace : ∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ s)
    (Z : BGConfig S) (hadm : ℋ.adm Z.coords)
    (hZlen : Z.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg)
    (hZimp : Z.implies cfg) :
    ∃ Z' : BGConfig S, ℋ.adm Z'.coords ∧ Z'.implies (pcrSpaceRun cfg ss) := by
  classical
  induction ss generalizing cfg Z with
  | nil => exact ⟨Z, hadm, hZimp⟩
  | cons st rest ih =>
      rw [pcrSpaceValid] at hvalid
      have hnext_le : cfgPCRMonomialSpace (st.next cfg) ≤ s := by
        apply htrace
        apply List.mem_cons_of_mem
        clear htrace hvalid hZlen hZimp hadm ih
        cases rest <;> simp [pcrSpaceTrace]
      have htrace_rest : ∀ m ∈ pcrSpaceTrace (st.next cfg) rest, cfgPCRMonomialSpace m ≤ s :=
        fun m hm => htrace m (List.mem_cons_of_mem _ hm)
      have step_append_preserve : ∀ (pNew : SparsePoly F (2 * n)),
          st.next cfg = cfg ++ [pNew] →
          (∀ ω : BGWorld S, Z.satisfies ω →
            SparsePoly.evalHom (RingHom.id F) pNew (pcrBoolAssign F (S.evalWorld ω)) = 0) →
          ∃ Z' : BGConfig S, ℋ.adm Z'.coords ∧ Z'.implies (pcrSpaceRun (st.next cfg) rest) := by
        intro pNew hnext_eq hpNew
        rw [hnext_eq]
        rw [hnext_eq] at hvalid htrace_rest
        apply ih (cfg ++ [pNew]) hvalid.2 htrace_rest Z hadm
        · have hmon : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace (cfg ++ [pNew]) := by
            simp [cfgPCRMonomialSpace, List.map_append]
          exact le_trans hZlen (Nat.mul_le_mul_left 2 hmon)
        · intro ω hsat q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hZimp ω hsat q h1
          · rw [List.mem_singleton] at h2; subst h2; exact hpNew ω hsat
      cases st with
      | zeroStep =>
          apply step_append_preserve [] rfl
          intro _ _; rfl
      | boolStep v p =>
          apply step_append_preserve p rfl
          intro ω _
          rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
          simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
          exact pcrBoolAssign_sq_sub_bg (S.evalWorld ω) v
      | twinStep v p =>
          apply step_append_preserve p rfl
          intro ω _
          rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
          simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X']
          exact pcrBoolAssign_twin (S.evalWorld ω) v
      | linCombStep c₁ c₂ i j p =>
          apply step_append_preserve p rfl
          intro ω hsat
          obtain ⟨hi, hj, hp⟩ := hvalid.1
          rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
          simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly]
          rw [hZimp ω hsat _ (List.getElem_mem hi), hZimp ω hsat _ (List.getElem_mem hj),
            mul_zero, mul_zero, add_zero]
      | mulVarStep v i p =>
          apply step_append_preserve p rfl
          intro ω hsat
          obtain ⟨hi, hp⟩ := hvalid.1
          rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
          simp only [map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly]
          rw [hZimp ω hsat _ (List.getElem_mem hi), mul_zero]
      | erase keep =>
          have himp_next : Z.implies (keep.map fun i => cfg.getD i []) := by
            intro ω hsat p hp
            exact hZimp ω hsat p (mem_map_getD_of_lt_bg hvalid.1.2 hp)
          obtain ⟨Z', hZ'sub, hZ'len, hZ'imp⟩ := bg_locality_lemma Z _ himp_next
          exact ih _ hvalid.2 htrace_rest Z' (ℋ.sub_closed hadm hZ'sub) hZ'len hZ'imp
      | axiomClause c p =>
          obtain ⟨hc_mem, hp_eq⟩ := hvalid.1
          obtain ⟨Z₀, hZ₀sub, hZ₀len, hZ₀imp⟩ := bg_locality_lemma Z cfg hZimp
          have hZ₀adm : ℋ.adm Z₀.coords := ℋ.sub_closed hadm hZ₀sub
          have hp_card : (pcrPolyMonomials p).card = 1 := card_pcrPolyMonomials_axiomClause c hp_eq
          have hcfg_add : cfgPCRMonomialSpace cfg + 1 = cfgPCRMonomialSpace (cfg ++ [p]) := by
            simp only [cfgPCRMonomialSpace, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, hp_card]
          change cfgPCRMonomialSpace (cfg ++ [p]) ≤ s at hnext_le
          have hZ₀_card : Z₀.coords.card + 2 ≤ k := by
            have hcc := Z₀.card_coords
            omega
          rcases ℋ.extend_clause hZ₀adm hZ₀_card c hc_mem with hall | ⟨B, hdisj, hadm', hBsat⟩
          · refine ih (cfg ++ [p]) hvalid.2 htrace_rest Z₀ hZ₀adm (by omega) ?_
            intro ω hsat q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hZ₀imp ω hsat q h1
            · rw [List.mem_singleton] at h2; subst h2
              rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hall ω]
              rfl
          · let Z₁ := Z₀.appendBlock B hdisj
            have hZ₁adm : ℋ.adm Z₁.coords := by
              simpa [Z₁, BGConfig.coords_appendBlock] using hadm'
            have hZ₁len : Z₁.blocks.length ≤ 2 * cfgPCRMonomialSpace (cfg ++ [p]) := by
              simp only [Z₁, BGConfig.appendBlock, List.length_append, List.length_singleton]
              omega
            refine ih (cfg ++ [p]) hvalid.2 htrace_rest Z₁ hZ₁adm hZ₁len ?_
            intro ω hsat q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hZ₀imp ω (fun A hA => hsat A (List.mem_append_left _ hA)) q h1
            · rw [List.mem_singleton] at h2; subst h2
              have hsatB : B.sat ω := hsat B (List.mem_append_right _ List.mem_cons_self)
              rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hBsat ω hsatB]
              rfl

/-- Helper: every configuration in `pcrSpaceTrace [] π.steps` has monomial space at most
`pcrMonomialSpace π`. -/
theorem cfgPCRMonomialSpace_le_pcrMonomialSpace_bg {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ pcrSpaceTrace [] π.steps) :
    cfgPCRMonomialSpace m ≤ pcrMonomialSpace π := by
  dsimp only [pcrMonomialSpace, pcrTraceMonomialSpace]
  suffices h : ∀ (xs : List (List (SparsePoly F (2 * n)))) (init : Nat),
      m ∈ xs → cfgPCRMonomialSpace m ≤
        xs.foldl (fun acc cfg => max acc (cfgPCRMonomialSpace cfg)) init from
    h (pcrSpaceTrace [] π.steps) 0 hm
  intro xs init hm'
  induction xs generalizing init with
  | nil => cases hm'
  | cons y ys ih =>
      have hmono : ∀ (zs : List (List (SparsePoly F (2 * n)))) (z0 : Nat),
          z0 ≤ zs.foldl (fun acc cfg => max acc (cfgPCRMonomialSpace cfg)) z0 := by
        intro zs z0
        induction zs generalizing z0 with
        | nil => exact le_refl _
        | cons z zs' ihz => exact le_trans (le_max_left z0 _) (ihz _)
      rcases List.mem_cons.mp hm' with rfl | htail
      · exact le_trans (le_max_right init _) (hmono ys _)
      · exact ih (max init (cfgPCRMonomialSpace y)) htail

/-- **Bonacina–Galesi Master `PCR` Monomial-Space Lower-Bound Theorem (`bg_kfamily_pcr_monomial_space_lb`):**
Over EVERY field `[Field F]` (independent of `char F`), if `cnf : CNF n` admits a `k`-matching
family `ℋ : IsKFamily S cnf k`, then EVERY blackboard `PCRSpaceProof F cnf` requires monomial space
strictly exceeding `(k + 2) / 4` (and hence strictly exceeding `k / 4`). -/
theorem bg_kfamily_pcr_monomial_space_lb {F : Type} [Field F] {n k : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} (ℋ : IsKFamily S cnf k)
    (π : PCRSpaceProof F cnf) :
    (k + 2) / 4 < pcrMonomialSpace π := by
  by_contra hle
  have hs_le : pcrMonomialSpace π ≤ (k + 2) / 4 := Nat.le_of_not_lt hle
  have h4 : 4 * pcrMonomialSpace π ≤ k + 2 := by omega
  have htrace : ∀ m ∈ pcrSpaceTrace [] π.steps, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
    fun _ hm => cfgPCRMonomialSpace_le_pcrMonomialSpace_bg π hm
  obtain ⟨Z_end, _, hZ_end_imp⟩ :=
    bg_kfamily_space_invariant ℋ h4 [] π.steps π.valid htrace (BGConfig.empty S)
      (by simpa [BGConfig.empty, BGConfig.coords] using ℋ.empty_adm)
      (by simp [BGConfig.empty]) (fun _ _ _ h => by cases h)
  obtain ⟨ω_end, hsat_end⟩ := Z_end.satisfiable
  obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
  have hev := hZ_end_imp ω_end hsat_end p_one hp_mem
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one, map_one] at hev
  exact one_ne_zero hev

/-- Corollary: `k / 4 < pcrMonomialSpace π` over every `[Field F]` for any `IsKFamily S cnf k`. -/
theorem bg_kfamily_pcr_monomial_space_gt_quarter {F : Type} [Field F] {n k : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} (ℋ : IsKFamily S cnf k)
    (π : PCRSpaceProof F cnf) :
    k / 4 < pcrMonomialSpace π :=
  lt_of_le_of_lt (Nat.div_le_div_right (by omega)) (bg_kfamily_pcr_monomial_space_lb ℋ π)

/-- Corollary for Blackboard Nullstellensatz (`NSSpaceProof F cnf`):
`(k + 2) / 4 < nsMonomialSpace π + 6` over every `[Field F]`. -/
theorem bg_kfamily_ns_monomial_space_lb {F : Type} [Field F] {n k : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} (ℋ : IsKFamily S cnf k)
    (π : NSSpaceProof F cnf) :
    (k + 2) / 4 < nsMonomialSpace π + 6 := by
  let sim := nsSpace_to_pcrSpace π
  exact lt_of_lt_of_le (bg_kfamily_pcr_monomial_space_lb ℋ sim.1) sim.2.1

/-- Corollary for Blackboard Resolution (`ResSpaceProof cnf`):
`(k + 2) / 4 < resClauseSpace π + 6` (proved via `ℚ`-valued `PCR` simulation). -/
theorem bg_kfamily_res_clause_space_lb {n k : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} (ℋ : IsKFamily S cnf k)
    (π : ResSpaceProof cnf) :
    (k + 2) / 4 < resClauseSpace π + 6 := by
  let sim := resSpace_to_pcrSpace Rat π
  exact lt_of_lt_of_le (bg_kfamily_pcr_monomial_space_lb ℋ sim.1) sim.2.1

/-! ## Section 4: Coordinate Online Matchings, Rational Bipartite Expansion, & Tracked `2`-Merges -/

/-- General `(s, r)`-online matching family on a bipartite incidence relation `inc : Fin m → Finset ι`
between `m` left items (clauses or pigeon groups) and coordinate indices `ι`. -/
structure BGOnlineMatching {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (s r : Nat) where
  mem : Finset (Fin m × ι) → Prop
  valid_edge : ∀ {L e}, mem L → e ∈ L → e.2 ∈ inc e.1
  deg_U : ∀ {L} (ci : Fin m), mem L → (L.filter (fun e => e.1 = ci)).card ≤ r
  deg_V : ∀ {L} (v : ι), mem L → (L.filter (fun e => e.2 = v)).card ≤ 1
  empty_mem : mem ∅
  sub_closed : ∀ {L L'}, mem L → L' ⊆ L → mem L'
  extend : ∀ {L}, mem L → L.card < s → ∀ ci : Fin m,
    (L.filter (fun e => e.1 = ci)).card < r →
    ∃ v : ι, v ∈ inc ci ∧ (∀ e ∈ L, e.2 ≠ v) ∧ mem (insert (ci, v) L)

/-- Rational `(sMax, r + p / q)`-bipartite expander condition on `inc : Fin m → Finset ι`:
for every subset `A : Finset (Fin m)` with `A.card ≤ sMax`,
`(r * q + p) * A.card ≤ q * (A.biUnion inc).card`.
At `q = 1` this reduces to integer `(sMax, r + p)`-bipartite expansion; at `q = 8, p = 7, r = 2`
it captures `4`-CNF random formulas (`|N(A)| ≥ (23 / 8) * |A|`). -/
def IsRatBipartiteExpander {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (sMax r p q : Nat) : Prop :=
  ∀ A : Finset (Fin m), A.card ≤ sMax →
    (r * q + p) * A.card ≤ q * (A.biUnion inc).card

private def bgMatchedRight {ι : Type} [DecidableEq ι] {m : Nat}
    (L : Finset (Fin m × ι)) : Finset ι :=
  L.image Prod.snd

private def bgIdleNbr {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (L : Finset (Fin m × ι)) (X : Finset (Fin m)) : Finset ι :=
  (X.biUnion inc) \ bgMatchedRight L

private def bgExpLia {ι : Type} [DecidableEq ι] {m : Nat}
    (r : Nat) (L : Finset (Fin m × ι)) (X : Finset (Fin m)) : Int :=
  (r : Int) * (X.card : Int) - ((L.filter (fun e => e.1 ∈ X)).card : Int)

private def bgExpBal {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (r : Nat) (L : Finset (Fin m × ι)) (X : Finset (Fin m)) : Int :=
  ((bgIdleNbr inc L X).card : Int) - bgExpLia r L X

private theorem bgIdleNbr_submodular {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (L : Finset (Fin m × ι)) (X Y : Finset (Fin m)) :
    (bgIdleNbr inc L (X ∪ Y)).card + (bgIdleNbr inc L (X ∩ Y)).card ≤
      (bgIdleNbr inc L X).card + (bgIdleNbr inc L Y).card := by
  classical
  have hunion : bgIdleNbr inc L (X ∪ Y) = bgIdleNbr inc L X ∪ bgIdleNbr inc L Y := by
    ext v
    simp only [bgIdleNbr, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨a, ha | ha, hv⟩, hm⟩
      · exact Or.inl ⟨⟨a, ha, hv⟩, hm⟩
      · exact Or.inr ⟨⟨a, ha, hv⟩, hm⟩
    · rintro (⟨⟨a, ha, hv⟩, hm⟩ | ⟨⟨a, ha, hv⟩, hm⟩)
      · exact ⟨⟨a, Or.inl ha, hv⟩, hm⟩
      · exact ⟨⟨a, Or.inr ha, hv⟩, hm⟩
  have hinter : bgIdleNbr inc L (X ∩ Y) ⊆ bgIdleNbr inc L X ∩ bgIdleNbr inc L Y := by
    intro v hv
    simp only [bgIdleNbr, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter] at hv ⊢
    rcases hv with ⟨⟨ci, ⟨hciX, hciY⟩, hvc⟩, hnm⟩
    exact ⟨⟨⟨ci, hciX, hvc⟩, hnm⟩, ⟨⟨ci, hciY, hvc⟩, hnm⟩⟩
  have h1 := Finset.card_le_card hinter
  have h2 := Finset.card_union_add_card_inter (bgIdleNbr inc L X) (bgIdleNbr inc L Y)
  rw [hunion]
  omega

private theorem bgExpBal_submodular {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (r : Nat) (L : Finset (Fin m × ι)) (X Y : Finset (Fin m)) :
    bgExpBal inc r L (X ∪ Y) + bgExpBal inc r L (X ∩ Y) ≤
      bgExpBal inc r L X + bgExpBal inc r L Y := by
  classical
  dsimp only [bgExpBal, bgExpLia]
  have hass := bgIdleNbr_submodular inc L X Y
  have hmod : (L.filter (fun e => e.1 ∈ X ∪ Y)).card + (L.filter (fun e => e.1 ∈ X ∩ Y)).card =
      (L.filter (fun e => e.1 ∈ X)).card + (L.filter (fun e => e.1 ∈ Y)).card := by
    have hu : L.filter (fun e => e.1 ∈ X ∪ Y) =
        L.filter (fun e => e.1 ∈ X) ∪ L.filter (fun e => e.1 ∈ Y) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hi : L.filter (fun e => e.1 ∈ X ∩ Y) =
        L.filter (fun e => e.1 ∈ X) ∩ L.filter (fun e => e.1 ∈ Y) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    rw [hu, hi]
    exact Finset.card_union_add_card_inter _ _
  have hxy := Finset.card_union_add_card_inter X Y
  have hrxy : (r : Int) * ((X ∪ Y).card : Int) + (r : Int) * ((X ∩ Y).card : Int) =
      (r : Int) * (X.card : Int) + (r : Int) * (Y.card : Int) := by
    have hxy' : ((X ∪ Y).card : Int) + ((X ∩ Y).card : Int) = (X.card : Int) + (Y.card : Int) := by
      exact_mod_cast hxy
    rw [← Int.mul_add, hxy', Int.mul_add]
  omega

private theorem bgExpBal_erase_edge {ι : Type} [DecidableEq ι] {m : Nat}
    (inc : Fin m → Finset ι) (r : Nat) {L : Finset (Fin m × ι)}
    (hdegV : ∀ v, (L.filter (fun e => e.2 = v)).card ≤ 1)
    {e : Fin m × ι} (he : e ∈ L) (hvalid : e.2 ∈ inc e.1) (X : Finset (Fin m)) :
    bgExpBal inc r (L.erase e) X =
      bgExpBal inc r L X +
        (if e.1 ∉ X ∧ e.2 ∈ X.biUnion inc then (1 : Int) else 0) := by
  classical
  let K := L.erase e
  have hmatched : bgMatchedRight L = insert e.2 (bgMatchedRight K) := by
    ext v
    simp only [bgMatchedRight, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, K]
    constructor
    · rintro ⟨e', he', rfl⟩
      by_cases heq : e' = e
      · exact Or.inl (congrArg Prod.snd heq)
      · exact Or.inr ⟨e', ⟨heq, he'⟩, rfl⟩
    · rintro (rfl | ⟨e', ⟨_, he'⟩, rfl⟩)
      · exact ⟨e, he, rfl⟩
      · exact ⟨e', he', rfl⟩
  have hnin_v : e.2 ∉ bgMatchedRight K := by
    intro hm
    obtain ⟨e', he', hve'⟩ := Finset.mem_image.mp hm
    obtain ⟨hne, he'L⟩ := Finset.mem_erase.mp he'
    have hcard : 2 ≤ (L.filter (fun x => x.2 = e.2)).card := by
      have hsub : ({e, e'} : Finset (Fin m × ι)) ⊆ L.filter (fun x => x.2 = e.2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨he, rfl⟩
        · exact Finset.mem_filter.mpr ⟨he'L, hve'⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at h2
      exact h2
    have hle1 := hdegV e.2
    omega
  have hass : (bgIdleNbr inc K X).card =
      (bgIdleNbr inc L X).card + (if e.2 ∈ X.biUnion inc then 1 else 0) := by
    by_cases hv : e.2 ∈ X.biUnion inc
    · simp only [hv, ↓reduceIte]
      have heq : bgIdleNbr inc K X = insert e.2 (bgIdleNbr inc L X) := by
        ext w
        simp only [bgIdleNbr, Finset.mem_sdiff, Finset.mem_insert, hmatched]
        by_cases hw : w = e.2
        · subst hw; simp [hv, hnin_v]
        · simp [hw]
      have hnin : e.2 ∉ bgIdleNbr inc L X := by
        simp only [bgIdleNbr, Finset.mem_sdiff, hmatched, Finset.mem_insert, true_or, not_true_eq_false,
          and_false, not_false_eq_true]
      rw [heq, Finset.card_insert_of_notMem hnin]
    · simp only [hv, ↓reduceIte, Nat.add_zero]
      congr 1
      ext w
      simp only [bgIdleNbr, Finset.mem_sdiff, hmatched, Finset.mem_insert]
      constructor
      · rintro ⟨hwX, hwK⟩
        refine ⟨hwX, fun h => ?_⟩
        rcases h with rfl | hK
        · exact hv hwX
        · exact hwK hK
      · rintro ⟨hwX, hwL⟩
        exact ⟨hwX, fun hK => hwL (Or.inr hK)⟩
  have hfilt : (K.filter (fun x => x.1 ∈ X)).card + (if e.1 ∈ X then 1 else 0) =
      (L.filter (fun x => x.1 ∈ X)).card := by
    by_cases hX : e.1 ∈ X
    · simp only [hX, ↓reduceIte]
      have heq : L.filter (fun x => x.1 ∈ X) = insert e (K.filter (fun x => x.1 ∈ X)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, K, Finset.mem_erase]
        by_cases hx : x = e
        · subst hx; simp [he, hX]
        · simp [hx]
      have hnin : e ∉ K.filter (fun x => x.1 ∈ X) := by simp [K]
      rw [heq, Finset.card_insert_of_notMem hnin]
    · simp only [hX, ↓reduceIte, Nat.add_zero]
      congr 1
      ext x
      simp only [Finset.mem_filter, K, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxL⟩, hxX⟩; exact ⟨hxL, hxX⟩
      · rintro ⟨hxL, hxX⟩
        refine ⟨⟨fun h => hX (h ▸ hxX), hxL⟩, hxX⟩
  dsimp only [bgExpBal, bgExpLia]
  dsimp only [K] at hass hfilt
  by_cases hX : e.1 ∈ X
  · have hvX : e.2 ∈ X.biUnion inc := Finset.mem_biUnion.mpr ⟨e.1, hX, hvalid⟩
    simp only [hX, hvX, ↓reduceIte, not_true_eq_false, false_and, add_zero] at hass hfilt ⊢
    omega
  · simp only [hX, ↓reduceIte, Nat.add_zero, not_false_eq_true, true_and] at hfilt ⊢
    by_cases hvX : e.2 ∈ X.biUnion inc
    · simp only [hvX, ↓reduceIte] at hass ⊢; omega
    · simp only [hvX, ↓reduceIte, Nat.add_zero] at hass ⊢; omega

/-- **Rational Bipartite Expander → Online Matching (`bg_rat_expander_has_online_matching`):**
Any rational `(2 * s, r + p / q)`-bipartite expander (`1 ≤ p`, `1 ≤ q`) on `inc : Fin m → Finset ι`
admits a `((p * s) / q, r)`-online matching family (`BGOnlineMatching inc ((p * s) / q) r`).
This extends FLMNV25 Theorem 3.3 to fractional expansion slacks `p / q` (such as `2 + 7/8` for
random `4`-CNFs). -/
theorem bg_rat_expander_has_online_matching {ι : Type} [DecidableEq ι] {m s r p q : Nat}
    (inc : Fin m → Finset ι) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : IsRatBipartiteExpander inc (2 * s) r p q) :
    Nonempty (BGOnlineMatching inc ((p * s) / q) r) := by
  classical
  let sCap : Nat := (p * s) / q
  let goodMatch : Finset (Fin m × ι) → Prop := fun L =>
    L.card ≤ sCap ∧
    (∀ e ∈ L, e.2 ∈ inc e.1) ∧
    (∀ ci : Fin m, (L.filter (fun e => e.1 = ci)).card ≤ r) ∧
    (∀ v : ι, (L.filter (fun e => e.2 = v)).card ≤ 1) ∧
    (∀ X : Finset (Fin m), X.card ≤ s → 0 ≤ bgExpBal inc r L X)
  have hbal_big : ∀ (L : Finset (Fin m × ι)) (X : Finset (Fin m)),
      L.card < sCap → s ≤ X.card → X.card ≤ 2 * s → 1 ≤ bgExpBal inc r L X := by
    intro L X hLcard hXge hXle
    have hex := hexp X hXle
    have hL_q : q * L.card < p * s := by
      have hle : q * sCap ≤ p * s := Nat.mul_div_le (p * s) q
      have hlt : q * L.card + q ≤ q * sCap := by
        calc q * L.card + q = q * (L.card + 1) := by ring
          _ ≤ q * sCap := Nat.mul_le_mul_left q hLcard
      omega
    have hmatch_le : (bgMatchedRight L).card ≤ L.card := Finset.card_image_le
    have hdiff : (X.biUnion inc).card ≤ (bgIdleNbr inc L X).card + L.card := by
      have h1 : (X.biUnion inc).card - (bgMatchedRight L).card ≤ (bgIdleNbr inc L X).card := by
        dsimp only [bgIdleNbr]
        exact Finset.le_card_sdiff _ _
      omega
    have hq_idle : r * q * X.card + 1 ≤ q * (bgIdleNbr inc L X).card := by
      have h1 : (r * q + p) * X.card ≤ q * (bgIdleNbr inc L X).card + q * L.card := by
        calc (r * q + p) * X.card ≤ q * (X.biUnion inc).card := hex
          _ ≤ q * ((bgIdleNbr inc L X).card + L.card) := Nat.mul_le_mul_left q hdiff
          _ = q * (bgIdleNbr inc L X).card + q * L.card := by ring
      have hpX : p * s ≤ p * X.card := Nat.mul_le_mul_left p hXge
      nlinarith
    have hidle_gt : r * X.card < (bgIdleNbr inc L X).card := by
      by_contra hle
      have hle' : (bgIdleNbr inc L X).card ≤ r * X.card := Nat.le_of_not_lt hle
      have hmul : q * (bgIdleNbr inc L X).card ≤ r * q * X.card := by
        calc q * (bgIdleNbr inc L X).card ≤ q * (r * X.card) := Nat.mul_le_mul_left q hle'
          _ = r * q * X.card := by ring
      omega
    dsimp only [bgExpBal, bgExpLia]
    omega
  refine ⟨{
    mem := goodMatch
    valid_edge := fun hL he => hL.2.1 _ he
    deg_U := fun ci hL => hL.2.2.1 ci
    deg_V := fun v hL => hL.2.2.2.1 v
    empty_mem := by
      refine ⟨Nat.zero_le _, fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ => by simp, fun _ => by simp, ?_⟩
      intro X hX
      have hex := hexp X (by omega)
      have hq_le : q * (r * X.card) ≤ q * (X.biUnion inc).card := by
        calc q * (r * X.card) = (r * q) * X.card := by ring
          _ ≤ (r * q + p) * X.card := Nat.mul_le_mul_right _ (by omega)
          _ ≤ q * (X.biUnion inc).card := hex
      have hrx : r * X.card ≤ (X.biUnion inc).card := Nat.le_of_mul_le_mul_left hq_le (by omega)
      dsimp only [bgExpBal, bgExpLia, bgIdleNbr, bgMatchedRight]
      simp only [Finset.image_empty, Finset.sdiff_empty, Finset.filter_empty, Finset.card_empty,
        Nat.cast_zero, sub_zero]
      omega
    sub_closed := by
      intro L L' hL hsub
      have hcard_le : L'.card ≤ sCap := le_trans (Finset.card_le_card hsub) hL.1
      have hval' : ∀ e ∈ L', e.2 ∈ inc e.1 := fun e he => hL.2.1 e (hsub he)
      have hdegU' : ∀ ci, (L'.filter (fun e => e.1 = ci)).card ≤ r := fun ci =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hL.2.2.1 ci)
      have hdegV' : ∀ v, (L'.filter (fun e => e.2 = v)).card ≤ 1 := fun v =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hL.2.2.2.1 v)
      have hbal' : ∀ X : Finset (Fin m), X.card ≤ s → 0 ≤ bgExpBal inc r L' X := by
        have hstep : ∀ (K : Finset (Fin m × ι)),
            (∀ e ∈ K, e.2 ∈ inc e.1) →
            (∀ v, (K.filter (fun e => e.2 = v)).card ≤ 1) →
            (∀ X : Finset (Fin m), X.card ≤ s → 0 ≤ bgExpBal inc r K X) →
            ∀ D : Finset (Fin m × ι), D ⊆ K →
              ∀ X : Finset (Fin m), X.card ≤ s → 0 ≤ bgExpBal inc r (K \ D) X := by
          intro K hKv hKdV hKb D
          induction D using Finset.induction_on generalizing K with
          | empty => intro _ X hX; simpa using hKb X hX
          | @insert e D' he_nin ih =>
              intro hsubD X hX
              have heK : e ∈ K := hsubD (Finset.mem_insert_self e D')
              have hD'sub : D' ⊆ K.erase e := by
                intro x hx
                exact Finset.mem_erase.mpr ⟨fun h => he_nin (h ▸ hx),
                  hsubD (Finset.mem_insert_of_mem hx)⟩
              have hKe_val : ∀ x ∈ K.erase e, x.2 ∈ inc x.1 := fun x hx =>
                hKv x (Finset.mem_of_mem_erase hx)
              have hKe_degV : ∀ v, ((K.erase e).filter (fun x => x.2 = v)).card ≤ 1 := fun v =>
                le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset e K)))
                  (hKdV v)
              have hKe_bal : ∀ Y : Finset (Fin m), Y.card ≤ s → 0 ≤ bgExpBal inc r (K.erase e) Y := by
                intro Y hY
                rw [bgExpBal_erase_edge inc r hKdV heK (hKv e heK) Y]
                have h0 := hKb Y hY
                split_ifs <;> omega
              have hsdiff : K \ insert e D' = (K.erase e) \ D' := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
                tauto
              rw [hsdiff]
              exact ih (K.erase e) hKe_val hKe_degV hKe_bal hD'sub X hX
        have hEq : L' = L \ (L \ L') := (Finset.sdiff_sdiff_eq_self hsub).symm
        intro X hX
        rw [hEq]
        exact hstep L hL.2.1 hL.2.2.2.1 hL.2.2.2.2 (L \ L') Finset.sdiff_subset X hX
      exact ⟨hcard_le, hval', hdegU', hdegV', hbal'⟩
    extend := by
      intro L hL hLlt ci hdeg_ci
      have hspos : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        have hsc0 : sCap = 0 := by simp [sCap, hs0]
        omega
      let N_idle : Finset ι := bgIdleNbr inc L {ci}
      by_contra hno_v
      push Not at hno_v
      -- For every idle neighbor `v ∈ N_idle`, inserting `(ci, v)` must break balance on some `X` with
      -- `|X| ≤ s`, `bgExpBal L X = 0`, `ci ∉ X`, and `v ∈ X.biUnion inc`.
      have hcrit : ∀ v ∈ N_idle, ∃ X : Finset (Fin m),
          X.card ≤ s ∧ bgExpBal inc r L X = 0 ∧ ci ∉ X ∧ v ∈ X.biUnion inc := by
        intro v hv
        have hv_in : v ∈ inc ci := by
          simp only [N_idle, bgIdleNbr, Finset.mem_sdiff, Finset.mem_biUnion,
            Finset.mem_singleton] at hv
          obtain ⟨_, rfl, hv'⟩ := hv.1
          exact hv'
        have hv_free : ∀ e ∈ L, e.2 ≠ v := by
          intro e he hev
          simp only [N_idle, bgIdleNbr, Finset.mem_sdiff, bgMatchedRight, Finset.mem_image] at hv
          exact hv.2 ⟨e, he, hev⟩
        have hnin_L : (ci, v) ∉ L := fun h => hv_free (ci, v) h rfl
        have hcard_ins : (insert (ci, v) L).card ≤ sCap := by
          rw [Finset.card_insert_of_notMem hnin_L]
          omega
        have hval_ins : ∀ e ∈ insert (ci, v) L, e.2 ∈ inc e.1 := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heL
          · exact hv_in
          · exact hL.2.1 e heL
        have hdegU_ins : ∀ c', ((insert (ci, v) L).filter (fun e => e.1 = c')).card ≤ r := by
          intro c'
          by_cases hcc : c' = ci
          · subst hcc
            rw [Finset.filter_insert]
            simp only [↓reduceIte,
              Finset.card_insert_of_notMem (fun h => hnin_L (Finset.mem_filter.mp h).1)]
            exact hdeg_ci
          · have heq : (insert (ci, v) L).filter (fun e => e.1 = c') =
                L.filter (fun e => e.1 = c') := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | h1, h2⟩
                · exact False.elim (hcc h2.symm)
                · exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
            rw [heq]; exact hL.2.2.1 c'
        have hdegV_ins : ∀ w, ((insert (ci, v) L).filter (fun e => e.2 = w)).card ≤ 1 := by
          intro w
          by_cases hwv : w = v
          · subst w
            have heq : (insert (ci, v) L).filter (fun e => e.2 = v) = {(ci, v)} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | heL, h2⟩
                · rfl
                · exact False.elim (hv_free e heL h2)
              · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
            rw [heq, Finset.card_singleton]
          · have heq : (insert (ci, v) L).filter (fun e => e.2 = w) =
                L.filter (fun e => e.2 = w) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | heL, h2⟩
                · exact False.elim (hwv h2.symm)
                · exact ⟨heL, h2⟩
              · rintro ⟨heL, h2⟩; exact ⟨Or.inr heL, h2⟩
            rw [heq]; exact hL.2.2.2.1 w
        have hfail : ¬ ∀ X : Finset (Fin m), X.card ≤ s →
            0 ≤ bgExpBal inc r (insert (ci, v) L) X := by
          intro hbal'
          exact hno_v v hv_in hv_free ⟨hcard_ins, hval_ins, hdegU_ins, hdegV_ins, hbal'⟩
        push Not at hfail
        obtain ⟨X, hXs, hXneg⟩ := hfail
        have hX0 := hL.2.2.2.2 X hXs
        have her := bgExpBal_erase_edge inc r hdegV_ins (Finset.mem_insert_self _ _) hv_in X
        rw [Finset.erase_insert hnin_L] at her
        dsimp only at her
        split_ifs at her with hc
        · exact ⟨X, hXs, by omega, hc.1, hc.2⟩
        · omega
      have hcrit_lt_s : ∀ Z : Finset (Fin m), Z.card ≤ 2 * s → bgExpBal inc r L Z ≤ 0 →
          Z.card < s ∧ bgExpBal inc r L Z = 0 := by
        intro Z hZ2s hZle
        by_cases hZge : s ≤ Z.card
        · have hpos := hbal_big L Z hLlt hZge hZ2s
          omega
        · have hZlt : Z.card < s := Nat.lt_of_not_ge hZge
          have hZge0 := hL.2.2.2.2 Z hZlt.le
          exact ⟨hZlt, by omega⟩
      have hunion_crit : ∀ (vs : List ι), (∀ v ∈ vs, v ∈ N_idle) →
          ∃ X : Finset (Fin m), X.card < s ∧ bgExpBal inc r L X = 0 ∧ ci ∉ X ∧
            ∀ v ∈ vs, v ∈ X.biUnion inc := by
        intro vs
        induction vs with
        | nil =>
            intro _
            refine ⟨∅, by simp; omega, ?_, by simp, fun _ h => by cases h⟩
            simp [bgExpBal, bgExpLia, bgIdleNbr]
        | cons v vs ih =>
            intro hvs
            obtain ⟨X, hXs, hXbal, hXci, hXcov⟩ := ih fun w hw => hvs w (List.mem_cons_of_mem v hw)
            obtain ⟨Y, hYs, hYbal, hYci, hYcov⟩ := hcrit v (hvs v List.mem_cons_self)
            have hXY2s : (X ∪ Y).card ≤ 2 * s := by
              have := Finset.card_union_le X Y; omega
            have hinter_le : (X ∩ Y).card ≤ s :=
              le_trans (Finset.card_le_card Finset.inter_subset_left) hXs.le
            have hinter_ge0 := hL.2.2.2.2 (X ∩ Y) hinter_le
            have hsubmod := bgExpBal_submodular inc r L X Y
            obtain ⟨hXY_lt, hXY_bal⟩ := hcrit_lt_s (X ∪ Y) hXY2s (by omega)
            refine ⟨X ∪ Y, hXY_lt, hXY_bal, by simp [hXci, hYci], fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hwt
            · exact Finset.mem_biUnion.mpr (let ⟨a, ha, hwa⟩ := Finset.mem_biUnion.mp hYcov;
                ⟨a, Finset.mem_union_right X ha, hwa⟩)
            · exact Finset.mem_biUnion.mpr (let ⟨a, ha, hwa⟩ := Finset.mem_biUnion.mp (hXcov w hwt);
                ⟨a, Finset.mem_union_left Y ha, hwa⟩)
      obtain ⟨X, hXlt, hXbal, hXci, hXcov⟩ := hunion_crit N_idle.toList (fun _ h => Finset.mem_toList.mp h)
      have hXins_le : (insert ci X).card ≤ s := by
        rw [Finset.card_insert_of_notMem hXci]; omega
      have hXins_idle : bgIdleNbr inc L (insert ci X) = bgIdleNbr inc L X := by
        ext v
        simp only [bgIdleNbr, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert]
        constructor
        · rintro ⟨⟨a, rfl | ha, hva⟩, hnm⟩
          · have hv_idle : v ∈ N_idle := by
              simp only [N_idle, bgIdleNbr, Finset.mem_sdiff, Finset.mem_biUnion,
                Finset.mem_singleton]
              exact ⟨⟨a, rfl, hva⟩, hnm⟩
            exact ⟨Finset.mem_biUnion.mp (hXcov v (Finset.mem_toList.mpr hv_idle)), hnm⟩
          · exact ⟨⟨a, ha, hva⟩, hnm⟩
        · rintro ⟨⟨a, ha, hva⟩, hnm⟩
          exact ⟨⟨a, Or.inr ha, hva⟩, hnm⟩
      have hXins_filt : (L.filter (fun e => e.1 ∈ insert ci X)).card =
          (L.filter (fun e => e.1 ∈ X)).card + (L.filter (fun e => e.1 = ci)).card := by
        have hu : L.filter (fun e => e.1 ∈ insert ci X) =
            L.filter (fun e => e.1 ∈ X) ∪ L.filter (fun e => e.1 = ci) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]; tauto
        have hd : Disjoint (L.filter (fun e => e.1 ∈ X)) (L.filter (fun e => e.1 = ci)) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact hXci ((Finset.mem_filter.mp he2).2 ▸ (Finset.mem_filter.mp he1).2)
        rw [hu, Finset.card_union_of_disjoint hd]
      have hbal_ins := hL.2.2.2.2 (insert ci X) hXins_le
      dsimp only [bgExpBal, bgExpLia] at hXbal hbal_ins
      rw [hXins_idle, hXins_filt, Finset.card_insert_of_notMem hXci] at hbal_ins
      push_cast at hbal_ins
      have hdeg_int : ((L.filter (fun e => e.1 = ci)).card : Int) < (r : Int) := by
        exact_mod_cast hdeg_ci
      linarith }⟩

/-- Half-block of a tracked Bonacina–Galesi online-matching configuration: one left item `ci : Fin m`
paired with two distinct incident coordinates `c₁, c₂ ∈ inc ci`. -/
structure BGHalfBlock {n m : Nat} (S : BGCoordSpace n) (inc : Fin m → Finset S.ι) where
  ci : Fin m
  c₁ : S.ι
  c₂ : S.ι
  hc₁ : c₁ ∈ inc ci
  hc₂ : c₂ ∈ inc ci
  hne : c₁ ≠ c₂

/-- Coordinate pair `{H.c₁, H.c₂}` of a `BGHalfBlock`. -/
def BGHalfBlock.coords {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (H : BGHalfBlock S inc) : Finset S.ι :=
  {H.c₁, H.c₂}

/-- Matching edge pair `{(H.ci, H.c₁), (H.ci, H.c₂)}` of a `BGHalfBlock`. -/
def BGHalfBlock.edges {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (H : BGHalfBlock S inc) : Finset (Fin m × S.ι) :=
  {(H.ci, H.c₁), (H.ci, H.c₂)}

/-- Cardinality of `H.edges` is `2`. -/
theorem BGHalfBlock.card_edges {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (H : BGHalfBlock S inc) : H.edges.card = 2 := by
  apply Finset.card_pair
  intro heq
  exact H.hne (congrArg Prod.snd heq)

/-- Satisfaction of a `BGHalfBlock` relative to local covering predicates `cov`:
`cov H.ci H.c₁ H.hc₁ (ω H.c₁) ∨ cov H.ci H.c₂ H.hc₂ (ω H.c₂)`. -/
def BGHalfBlock.sat {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop)
    (H : BGHalfBlock S inc) (ω : BGWorld S) : Prop :=
  cov H.ci H.c₁ H.hc₁ (ω H.c₁) ∨ cov H.ci H.c₂ H.hc₂ (ω H.c₂)

/-- Locality of `BGHalfBlock.sat`. -/
theorem BGHalfBlock.sat_of_agree {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop)
    (H : BGHalfBlock S inc) {ω₁ ω₂ : BGWorld S}
    (hag : ∀ j ∈ H.coords, ω₁ j = ω₂ j) (hs : H.sat cov ω₁) : H.sat cov ω₂ := by
  have h1 : ω₁ H.c₁ = ω₂ H.c₁ := hag H.c₁ (by simp [BGHalfBlock.coords])
  have h2 : ω₁ H.c₂ = ω₂ H.c₂ := hag H.c₂ (by simp [BGHalfBlock.coords])
  rcases hs with h | h
  · exact Or.inl (h1 ▸ h)
  · exact Or.inr (h2 ▸ h)

/-- Any coordinate `j ∈ H.coords` can be fixed to any value `v : S.Val j` while still satisfying `H`. -/
theorem BGHalfBlock.exists_sat_fixing {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (H : BGHalfBlock S inc) {j : S.ι} (hj : j ∈ H.coords) (v : S.Val j) :
    ∃ ω : BGWorld S, H.sat cov ω ∧ ω j = v := by
  classical
  simp only [BGHalfBlock.coords, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · obtain ⟨y, hy⟩ := hcov_ne H.ci H.c₂ H.hc₂
    let ω : BGWorld S := fun k =>
      if h1 : k = H.c₁ then h1 ▸ v
      else if h2 : k = H.c₂ then h2 ▸ y
      else S.defaultVal k
    refine ⟨ω, Or.inr ?_, by simp [ω]⟩
    have h21 : H.c₂ ≠ H.c₁ := H.hne.symm
    simpa [ω, h21] using hy
  · obtain ⟨x, hx⟩ := hcov_ne H.ci H.c₁ H.hc₁
    let ω : BGWorld S := fun k =>
      if h2 : k = H.c₂ then h2 ▸ v
      else if h1 : k = H.c₁ then h1 ▸ x
      else S.defaultVal k
    refine ⟨ω, Or.inl ?_, by simp [ω]⟩
    simpa [ω, H.hne] using hx

/-- A tracked Bonacina–Galesi matching block: either a single `2`-coordinate clause half-block
(`single H`), or a `4`-coordinate merged block (`merged H₁ H₂ m₁ m₂ ...`) preserving both disjoint
halves `H₁, H₂` together with a cross-half `2`-disjunction `P₁ (ω m₁) ∨ P₂ (ω m₂)` that kills a
monomial. -/
inductive BGTrackedBlock {n m : Nat} (S : BGCoordSpace n) (inc : Fin m → Finset S.ι) where
  | single (H : BGHalfBlock S inc)
  | merged (H₁ H₂ : BGHalfBlock S inc) (hdisj : Disjoint H₁.coords H₂.coords)
      (m₁ m₂ : S.ι) (hm₁ : m₁ ∈ H₁.coords) (hm₂ : m₂ ∈ H₂.coords)
      (P₁ : S.Val m₁ → Prop) (P₂ : S.Val m₂ → Prop)
      (hP₁ : ∃ x : S.Val m₁, P₁ x) (hP₂ : ∃ y : S.Val m₂, P₂ y)

/-- Coordinate support of a `BGTrackedBlock` (size `2` for `single`, `4` for `merged`). -/
def BGTrackedBlock.coords {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι} :
    BGTrackedBlock S inc → Finset S.ι
  | .single H => H.coords
  | .merged H₁ H₂ _ _ _ _ _ _ _ _ _ => H₁.coords ∪ H₂.coords

/-- Matching edge set of a `BGTrackedBlock` (size `2` for `single`, `4` for `merged`). -/
def BGTrackedBlock.edges {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι} :
    BGTrackedBlock S inc → Finset (Fin m × S.ι)
  | .single H => H.edges
  | .merged H₁ H₂ _ _ _ _ _ _ _ _ _ => H₁.edges ∪ H₂.edges

/-- Every `BGTrackedBlock` contributes at most `4` matching edges. -/
theorem BGTrackedBlock.card_edges_le {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (B : BGTrackedBlock S inc) : B.edges.card ≤ 4 := by
  cases B with
  | single H => simp [BGTrackedBlock.edges, H.card_edges]
  | merged H₁ H₂ _ _ _ _ _ _ _ _ _ =>
      dsimp only [BGTrackedBlock.edges]
      have h1 := Finset.card_union_le H₁.edges H₂.edges
      rw [H₁.card_edges, H₂.card_edges] at h1
      exact h1

/-- Every edge `(ci, j) ∈ B.edges` has `j ∈ B.coords`. -/
theorem BGTrackedBlock.snd_mem_coords_of_mem_edges {n m : Nat} {S : BGCoordSpace n}
    {inc : Fin m → Finset S.ι} (B : BGTrackedBlock S inc) {e : Fin m × S.ι} (he : e ∈ B.edges) :
    e.2 ∈ B.coords := by
  cases B with
  | single H =>
      simp only [BGTrackedBlock.edges, BGHalfBlock.edges, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [BGTrackedBlock.coords, BGHalfBlock.coords]
  | merged H₁ H₂ _ _ _ _ _ _ _ _ _ =>
      simp only [BGTrackedBlock.edges, Finset.mem_union, BGHalfBlock.edges, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with (rfl | rfl) | (rfl | rfl) <;>
        simp [BGTrackedBlock.coords, BGHalfBlock.coords]

/-- Satisfaction of a `BGTrackedBlock` relative to `cov`. -/
def BGTrackedBlock.sat {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop) :
    BGTrackedBlock S inc → BGWorld S → Prop
  | .single H, ω => H.sat cov ω
  | .merged H₁ H₂ _ m₁ m₂ _ _ P₁ P₂ _ _, ω =>
      H₁.sat cov ω ∧ H₂.sat cov ω ∧ (P₁ (ω m₁) ∨ P₂ (ω m₂))

/-- Locality of `BGTrackedBlock.sat`. -/
theorem BGTrackedBlock.sat_of_agree {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop)
    (B : BGTrackedBlock S inc) {ω₁ ω₂ : BGWorld S}
    (hag : ∀ j ∈ B.coords, ω₁ j = ω₂ j) (hs : B.sat cov ω₁) : B.sat cov ω₂ := by
  cases B with
  | single H => exact H.sat_of_agree cov hag hs
  | merged H₁ H₂ _ m₁ m₂ hm₁ hm₂ P₁ P₂ _ _ =>
      refine ⟨H₁.sat_of_agree cov (fun j hj => hag j (Finset.mem_union_left _ hj)) hs.1,
        H₂.sat_of_agree cov (fun j hj => hag j (Finset.mem_union_right _ hj)) hs.2.1, ?_⟩
      have h1 : ω₁ m₁ = ω₂ m₁ := hag m₁ (Finset.mem_union_left _ hm₁)
      have h2 : ω₁ m₂ = ω₂ m₂ := hag m₂ (Finset.mem_union_right _ hm₂)
      rcases hs.2.2 with hp1 | hp2
      · exact Or.inl (h1 ▸ hp1)
      · exact Or.inr (h2 ▸ hp2)

/-- Extract the half-block of `B` containing a coordinate `j ∈ B.coords`. -/
theorem BGTrackedBlock.half_containing {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (B : BGTrackedBlock S inc) {j : S.ι} (hj : j ∈ B.coords) :
    ∃ H : BGHalfBlock S inc,
      H.coords ⊆ B.coords ∧ H.edges ⊆ B.edges ∧ j ∈ H.coords ∧
      (∀ (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop) (ω : BGWorld S), B.sat cov ω → H.sat cov ω) := by
  cases B with
  | single H =>
      exact ⟨H, Finset.Subset.refl _, Finset.Subset.refl _, hj, fun _ _ h => h⟩
  | merged H₁ H₂ _ _ _ _ _ _ _ _ _ =>
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · exact ⟨H₁, Finset.subset_union_left, Finset.subset_union_left, hj1, fun _ _ h => h.1⟩
      · exact ⟨H₂, Finset.subset_union_right, Finset.subset_union_right, hj2, fun _ _ h => h.2.1⟩

/-- **Core Tracked `2`-Merge Extension Property (`BGTrackedBlock.exists_sat_fixing`):**
Given any coordinate `j ∈ B.coords` and any desired local value `v : S.Val j`, there exists a
world `ω` satisfying the ENTIRE tracked block `B` (`B.sat cov ω`) with `ω j = v`. -/
theorem BGTrackedBlock.exists_sat_fixing {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (B : BGTrackedBlock S inc) {j : S.ι} (hj : j ∈ B.coords) (v : S.Val j) :
    ∃ ω : BGWorld S, B.sat cov ω ∧ ω j = v := by
  classical
  cases B with
  | single H => exact H.exists_sat_fixing cov hcov_ne hj v
  | merged H₁ H₂ hdisj m₁ m₂ hm₁ hm₂ P₁ P₂ hP₁ hP₂ =>
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · obtain ⟨ω₁, hω₁_sat, hω₁_fix⟩ := H₁.exists_sat_fixing cov hcov_ne hj1 v
        obtain ⟨y₂, hy₂⟩ := hP₂
        obtain ⟨ω₂, hω₂_sat, hω₂_fix⟩ := H₂.exists_sat_fixing cov hcov_ne hm₂ y₂
        let ω : BGWorld S := fun k => if k ∈ H₁.coords then ω₁ k else ω₂ k
        have hagree1 : ∀ k ∈ H₁.coords, ω k = ω₁ k := fun k hk => by simp [ω, hk]
        have hagree2 : ∀ k ∈ H₂.coords, ω k = ω₂ k := fun k hk => by
          have hnin : k ∉ H₁.coords := Finset.disjoint_right.mp hdisj hk
          simp [ω, hnin]
        refine ⟨ω, ⟨H₁.sat_of_agree cov (fun k hk => (hagree1 k hk).symm) hω₁_sat,
          H₂.sat_of_agree cov (fun k hk => (hagree2 k hk).symm) hω₂_sat,
          Or.inr (by rw [hagree2 m₂ hm₂, hω₂_fix]; exact hy₂)⟩, by rw [hagree1 j hj1, hω₁_fix]⟩
      · obtain ⟨ω₂, hω₂_sat, hω₂_fix⟩ := H₂.exists_sat_fixing cov hcov_ne hj2 v
        obtain ⟨x₁, hx₁⟩ := hP₁
        obtain ⟨ω₁, hω₁_sat, hω₁_fix⟩ := H₁.exists_sat_fixing cov hcov_ne hm₁ x₁
        let ω : BGWorld S := fun k => if k ∈ H₁.coords then ω₁ k else ω₂ k
        have hagree1 : ∀ k ∈ H₁.coords, ω k = ω₁ k := fun k hk => by simp [ω, hk]
        have hagree2 : ∀ k ∈ H₂.coords, ω k = ω₂ k := fun k hk => by
          have hnin : k ∉ H₁.coords := Finset.disjoint_right.mp hdisj hk
          simp [ω, hnin]
        refine ⟨ω, ⟨H₁.sat_of_agree cov (fun k hk => (hagree1 k hk).symm) hω₁_sat,
          H₂.sat_of_agree cov (fun k hk => (hagree2 k hk).symm) hω₂_sat,
          Or.inl (by rw [hagree1 m₁ hm₁, hω₁_fix]; exact hx₁)⟩, by rw [hagree2 j hj2, hω₂_fix]⟩

/-- Every `BGTrackedBlock` is satisfiable. -/
theorem BGTrackedBlock.satisfiable {n m : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    (cov : ∀ (ci : Fin m) (j : S.ι), j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (B : BGTrackedBlock S inc) : ∃ ω : BGWorld S, B.sat cov ω := by
  cases B with
  | single H =>
      obtain ⟨ω, hsat, _⟩ := H.exists_sat_fixing cov hcov_ne
        (by simp [BGHalfBlock.coords] : H.c₁ ∈ H.coords) (S.defaultVal H.c₁)
      exact ⟨ω, hsat⟩
  | merged H₁ H₂ hdisj m₁ m₂ hm₁ hm₂ P₁ P₂ hP₁ hP₂ =>
      obtain ⟨ω, hsat, _⟩ :=
        (BGTrackedBlock.merged H₁ H₂ hdisj m₁ m₂ hm₁ hm₂ P₁ P₂ hP₁ hP₂).exists_sat_fixing cov
          hcov_ne (Finset.mem_union_left _ hm₁) (S.defaultVal m₁)
      exact ⟨ω, hsat⟩

/-- A tracked online-matching configuration `BGTrackedConfig S inc s OM`: pairwise
coordinate-disjoint `BGTrackedBlock`s whose combined edge set belongs to the `(s, 2)`-online
matching `OM`. -/
structure BGTrackedConfig {n m s : Nat} (S : BGCoordSpace n) (inc : Fin m → Finset S.ι)
    (OM : BGOnlineMatching inc s 2) where
  blocks : List (BGTrackedBlock S inc)
  disjoint_blocks : blocks.Pairwise (fun A B => Disjoint A.coords B.coords)
  in_matching : OM.mem (blocks.foldr (fun B acc => B.edges ∪ acc) ∅)

/-- Combined coordinate support of a `BGTrackedConfig`. -/
def BGTrackedConfig.coords {n m s : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    {OM : BGOnlineMatching inc s 2} (D : BGTrackedConfig S inc OM) : Finset S.ι :=
  D.blocks.foldr (fun B acc => B.coords ∪ acc) ∅

/-- Combined matching edge set of a `BGTrackedConfig`. -/
def BGTrackedConfig.edgeFinset {n m s : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    {OM : BGOnlineMatching inc s 2} (D : BGTrackedConfig S inc OM) : Finset (Fin m × S.ι) :=
  D.blocks.foldr (fun B acc => B.edges ∪ acc) ∅

/-- Edge count bound `D.edgeFinset.card ≤ 4 * D.blocks.length`. -/
theorem BGTrackedConfig.card_edgeFinset_le {n m s : Nat} {S : BGCoordSpace n}
    {inc : Fin m → Finset S.ι} {OM : BGOnlineMatching inc s 2}
    (D : BGTrackedConfig S inc OM) : D.edgeFinset.card ≤ 4 * D.blocks.length := by
  dsimp only [BGTrackedConfig.edgeFinset]
  induction D.blocks with
  | nil => simp
  | cons B bs ih =>
      simp only [List.foldr_cons, List.length_cons]
      have h1 := Finset.card_union_le B.edges (bs.foldr (fun B' acc => B'.edges ∪ acc) ∅)
      have h2 := B.card_edges_le
      omega

/-- Satisfaction of a `BGTrackedConfig`. -/
def BGTrackedConfig.satisfies {n m s : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    {OM : BGOnlineMatching inc s 2} (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop)
    (D : BGTrackedConfig S inc OM) (ω : BGWorld S) : Prop :=
  ∀ B ∈ D.blocks, B.sat cov ω

/-- Semantic implication `D.implies cov cfg` over any `[CommRing F]`. -/
def BGTrackedConfig.implies {F : Type} [CommRing F] {n m s : Nat} {S : BGCoordSpace n}
    {inc : Fin m → Finset S.ι} {OM : BGOnlineMatching inc s 2}
    (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop)
    (D : BGTrackedConfig S inc OM) (cfg : List (SparsePoly F (2 * n))) : Prop :=
  ∀ ω : BGWorld S, D.satisfies cov ω → ∀ p ∈ cfg,
    SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F (S.evalWorld ω)) = 0

/-- Every `BGTrackedConfig` is satisfiable. -/
theorem BGTrackedConfig.satisfiable {n m s : Nat} {S : BGCoordSpace n} {inc : Fin m → Finset S.ι}
    {OM : BGOnlineMatching inc s 2} (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (D : BGTrackedConfig S inc OM) : ∃ ω : BGWorld S, D.satisfies cov ω := by
  classical
  have hidx_disj : ∀ (b₁ b₂ : Fin D.blocks.length) (j : S.ι),
      j ∈ (D.blocks[b₁]).coords → j ∈ (D.blocks[b₂]).coords → b₁ = b₂ := by
    intro b₁ b₂ j hj₁ hj₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hlt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint_blocks
        b₁.val b₂.val b₁.isLt b₂.isLt hlt) hj₁ hj₂
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint_blocks
        b₂.val b₁.val b₂.isLt b₁.isLt hlt) hj₂ hj₁
  let blkW : Fin D.blocks.length → BGWorld S := fun bi =>
    Classical.choose ((D.blocks[bi]).satisfiable cov hcov_ne)
  have hblkW : ∀ bi : Fin D.blocks.length, (D.blocks[bi]).sat cov (blkW bi) := fun bi =>
    Classical.choose_spec ((D.blocks[bi]).satisfiable cov hcov_ne)
  let ω : BGWorld S := fun j =>
    if hex : ∃ bi : Fin D.blocks.length, j ∈ (D.blocks[bi]).coords then
      blkW (Classical.choose hex) j
    else
      S.defaultVal j
  refine ⟨ω, fun B hB => ?_⟩
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hB
  let bi : Fin D.blocks.length := ⟨idx, hlt⟩
  apply (D.blocks[bi]).sat_of_agree cov _ (hblkW bi)
  intro j hj
  have hex : ∃ bj : Fin D.blocks.length, j ∈ (D.blocks[bj]).coords := ⟨bi, hj⟩
  dsimp only [ω]
  simp only [hex, ↓reduceDIte]
  exact congrArg (fun k => blkW k j)
    (hidx_disj bi (Classical.choose hex) j hj (Classical.choose_spec hex))

/-- **Tracked Online-Matching Locality Lemma (`bg_tracked_locality_lemma`):**
Over EVERY `[Field F]` and EVERY `BGCoordSpace S`, if `D : BGTrackedConfig S inc OM` semantically
implies `cfg`, then Hall's `2`-matching theorem yields a compressed `D' : BGTrackedConfig S inc OM`
with `D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg` and `D'.implies cov cfg`. -/
theorem bg_tracked_locality_lemma {F : Type} [Field F] {n m s : Nat} {S : BGCoordSpace n}
    {inc : Fin m → Finset S.ι} {OM : BGOnlineMatching inc s 2}
    (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (D : BGTrackedConfig S inc OM) (cfg : List (SparsePoly F (2 * n)))
    (himp : D.implies cov cfg) :
    ∃ D' : BGTrackedConfig S inc OM,
      D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg ∧
      D'.implies cov cfg := by
  classical
  let U : Finset (Fin (2 * n) →₀ Nat) := cfgAllMonos cfg
  have hU_le : U.card ≤ cfgPCRMonomialSpace cfg := card_cfgAllMonos_le_cfgPCRMonomialSpace cfg
  let nbr : (Fin (2 * n) →₀ Nat) → Finset (Fin D.blocks.length) := fun e =>
    Finset.univ.filter (fun bi => ∃ w ∈ e.support, S.twinCoord w ∈ (D.blocks[bi]).coords)
  let score : Finset (Fin (2 * n) →₀ Nat) → Int := fun A =>
    2 * (A.card : Int) - ((A.biUnion nbr).card : Int)
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ :=
    Finset.exists_max_image U.powerset score ⟨∅, Finset.empty_mem_powerset U⟩
  have hU₁_sub : U₁ ⊆ U := Finset.mem_powerset.mp hU₁_mem
  have hscore_ge0 : 0 ≤ score U₁ := by
    have h0 := hU₁_max ∅ (Finset.empty_mem_powerset U)
    simp only [score, Finset.card_empty, Finset.biUnion_empty, Nat.cast_zero, mul_zero,
      sub_zero] at h0
    exact h0
  let M₁ : Finset (Fin D.blocks.length) := U₁.biUnion nbr
  have hM₁_le : M₁.card ≤ 2 * U₁.card := by
    change 0 ≤ 2 * (U₁.card : Int) - (M₁.card : Int) at hscore_ge0
    omega
  let U₂ : Finset (Fin (2 * n) →₀ Nat) := U \ U₁
  let M₂ : Finset (Fin D.blocks.length) := Finset.univ \ M₁
  have hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion nbr) ∩ M₂).card := by
    intro A hA
    have hA_sub : A ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hA hx)).1
    have hdisj_AU : Disjoint U₁ A := by
      rw [Finset.disjoint_right]; intro x hx; exact (Finset.mem_sdiff.mp (hA hx)).2
    have hmax := hU₁_max (U₁ ∪ A) (Finset.mem_powerset.mpr (Finset.union_subset hU₁_sub hA_sub))
    have hcard_union : (U₁ ∪ A).card = U₁.card + A.card := Finset.card_union_of_disjoint hdisj_AU
    have hbi_union : (U₁ ∪ A).biUnion nbr = M₁ ∪ ((A.biUnion nbr) ∩ M₂) := by
      ext bi
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_inter, M₁, M₂, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he1 | he2, hbi⟩
        · exact Or.inl ⟨e, he1, hbi⟩
        · by_cases hm : ∃ e' ∈ U₁, bi ∈ nbr e'
          · exact Or.inl hm
          · exact Or.inr ⟨⟨e, he2, hbi⟩, hm⟩
      · rintro (⟨e, he, hbi⟩ | ⟨⟨e, he, hbi⟩, _⟩)
        · exact ⟨e, Or.inl he, hbi⟩
        · exact ⟨e, Or.inr he, hbi⟩
    have hdisj_M : Disjoint M₁ ((A.biUnion nbr) ∩ M₂) := by
      rw [Finset.disjoint_right]; intro bi hbi
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hbi).2).2
    have hbi_card : ((U₁ ∪ A).biUnion nbr).card = M₁.card + ((A.biUnion nbr) ∩ M₂).card := by
      rw [hbi_union, Finset.card_union_of_disjoint hdisj_M]
    change 2 * ((U₁ ∪ A).card : Int) - (((U₁ ∪ A).biUnion nbr).card : Int) ≤
      2 * (U₁.card : Int) - (M₁.card : Int) at hmax
    rw [hcard_union, hbi_card] at hmax
    push_cast at hmax
    omega
  obtain ⟨f₁, f₂, hf₁_inj, hf₂_inj, hf_disj, hf_mem⟩ :=
    exists_two_matching_on_finset U₂ M₂ nbr hhall
  have hD_idx_disj : ∀ (b₁ b₂ : Fin D.blocks.length) (j : S.ι),
      j ∈ (D.blocks[b₁]).coords → j ∈ (D.blocks[b₂]).coords → b₁ = b₂ := by
    intro b₁ b₂ j hj₁ hj₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hlt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint_blocks
        b₁.val b₂.val b₁.isLt b₂.isLt hlt) hj₁ hj₂
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint_blocks
        b₂.val b₁.val b₂.isLt b₁.isLt hlt) hj₂ hj₁
  have hw₁_ex : ∀ e : { x // x ∈ U₂ },
      ∃ w : Fin (2 * n), w ∈ e.1.support ∧ S.twinCoord w ∈ (D.blocks[f₁ e]).coords := fun e =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hf_mem e).1).1).2
  have hw₂_ex : ∀ e : { x // x ∈ U₂ },
      ∃ w : Fin (2 * n), w ∈ e.1.support ∧ S.twinCoord w ∈ (D.blocks[f₂ e]).coords := fun e =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hf_mem e).2).1).2
  let w₁Of : (e : { x // x ∈ U₂ }) → { w : Fin (2 * n) // w ∈ e.1.support } := fun e =>
    ⟨Classical.choose (hw₁_ex e), (Classical.choose_spec (hw₁_ex e)).1⟩
  let w₂Of : (e : { x // x ∈ U₂ }) → { w : Fin (2 * n) // w ∈ e.1.support } := fun e =>
    ⟨Classical.choose (hw₂_ex e), (Classical.choose_spec (hw₂_ex e)).1⟩
  have hw₁_in : ∀ e, S.twinCoord (w₁Of e).1 ∈ (D.blocks[f₁ e]).coords := fun e =>
    (Classical.choose_spec (hw₁_ex e)).2
  have hw₂_in : ∀ e, S.twinCoord (w₂Of e).1 ∈ (D.blocks[f₂ e]).coords := fun e =>
    (Classical.choose_spec (hw₂_ex e)).2
  let H₁Of : { x // x ∈ U₂ } → BGHalfBlock S inc := fun e =>
    Classical.choose ((D.blocks[f₁ e]).half_containing (hw₁_in e))
  let H₂Of : { x // x ∈ U₂ } → BGHalfBlock S inc := fun e =>
    Classical.choose ((D.blocks[f₂ e]).half_containing (hw₂_in e))
  have hH₁_spec := fun e => Classical.choose_spec ((D.blocks[f₁ e]).half_containing (hw₁_in e))
  have hH₂_spec := fun e => Classical.choose_spec ((D.blocks[f₂ e]).half_containing (hw₂_in e))
  let newBlock : { x // x ∈ U₂ } → BGTrackedBlock S inc := fun e =>
    .merged (H₁Of e) (H₂Of e)
      (by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact hf_disj e e (hD_idx_disj (f₁ e) (f₂ e) j ((hH₁_spec e).1 hj1) ((hH₂_spec e).1 hj2)))
      (S.twinCoord (w₁Of e).1) (S.twinCoord (w₂Of e).1)
      (hH₁_spec e).2.2.1 (hH₂_spec e).2.2.1
      (S.killsTwinVal (w₁Of e).1) (S.killsTwinVal (w₂Of e).1)
      (S.exists_killsTwinVal (w₁Of e).1) (S.exists_killsTwinVal (w₂Of e).1)
  let keptBlocks : List (BGTrackedBlock S inc) := M₁.toList.map (fun bi => D.blocks[bi])
  let addedBlocks : List (BGTrackedBlock S inc) := U₂.attach.toList.map newBlock
  have hdisj_kept : keptBlocks.Pairwise (fun A B => Disjoint A.coords B.coords) := by
    dsimp only [keptBlocks]; rw [List.pairwise_map]
    refine (Finset.nodup_toList M₁).imp_of_mem fun {bi₁ bi₂} _ _ hne => ?_
    rw [Finset.disjoint_left]; intro j hj1 hj2; exact hne (hD_idx_disj bi₁ bi₂ j hj1 hj2)
  have hdisj_added : addedBlocks.Pairwise (fun A B => Disjoint A.coords B.coords) := by
    dsimp only [addedBlocks]; rw [List.pairwise_map]
    refine (Finset.nodup_toList U₂.attach).imp_of_mem fun {e₁ e₂} _ _ hne => ?_
    dsimp only [newBlock, BGTrackedBlock.coords]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_union.mp hj1 with h1 | h1 <;> rcases Finset.mem_union.mp hj2 with h2 | h2
    · exact hne (hf₁_inj (hD_idx_disj (f₁ e₁) (f₁ e₂) j ((hH₁_spec e₁).1 h1) ((hH₁_spec e₂).1 h2)))
    · exact hf_disj e₁ e₂ (hD_idx_disj (f₁ e₁) (f₂ e₂) j ((hH₁_spec e₁).1 h1) ((hH₂_spec e₂).1 h2))
    · exact hf_disj e₂ e₁ (hD_idx_disj (f₁ e₂) (f₂ e₁) j ((hH₁_spec e₂).1 h2) ((hH₂_spec e₁).1 h1))
    · exact hne (hf₂_inj (hD_idx_disj (f₂ e₁) (f₂ e₂) j ((hH₂_spec e₁).1 h1) ((hH₂_spec e₂).1 h2)))
  have hdisj_cross : ∀ A ∈ keptBlocks, ∀ B ∈ addedBlocks, Disjoint A.coords B.coords := by
    intro A hA B hB
    obtain ⟨bi, hbi, rfl⟩ := List.mem_map.mp hA
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hB
    have hbi_M₁ : bi ∈ M₁ := Finset.mem_toList.mp hbi
    have hf₁_M₂ : f₁ e ∉ M₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2
    have hf₂_M₂ : f₂ e ∉ M₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2
    rw [Finset.disjoint_right]
    intro j hjB hjA
    rcases Finset.mem_union.mp hjB with h1 | h2
    · exact hf₁_M₂ (hD_idx_disj (f₁ e) bi j ((hH₁_spec e).1 h1) hjA ▸ hbi_M₁)
    · exact hf₂_M₂ (hD_idx_disj (f₂ e) bi j ((hH₂_spec e).1 h2) hjA ▸ hbi_M₁)
  have hfold_edge_iff : ∀ (bs : List (BGTrackedBlock S inc)) (ed : Fin m × S.ι),
      ed ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ ↔ ∃ B ∈ bs, ed ∈ B.edges := by
    intro bs ed
    induction bs with
    | nil => simp
    | cons B bs ihb =>
        simp only [List.foldr_cons, Finset.mem_union, ihb, List.mem_cons]
        constructor
        · rintro (h | ⟨B', hB', he'⟩); exact ⟨B, Or.inl rfl, h⟩; exact ⟨B', Or.inr hB', he'⟩
        · rintro ⟨B', rfl | hB', he'⟩; exact Or.inl he'; exact Or.inr ⟨B', hB', he'⟩
  have hedges_sub : ((keptBlocks ++ addedBlocks).foldr (fun B acc => B.edges ∪ acc) ∅) ⊆
      D.edgeFinset := by
    intro ed hed
    obtain ⟨B, hB, hedB⟩ := (hfold_edge_iff _ ed).mp hed
    rw [BGTrackedConfig.edgeFinset, hfold_edge_iff]
    rcases List.mem_append.mp hB with hkept | hadded
    · obtain ⟨bi, _, rfl⟩ := List.mem_map.mp hkept
      exact ⟨D.blocks[bi], List.getElem_mem bi.isLt, hedB⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hadded
      rcases Finset.mem_union.mp hedB with h1 | h2
      · exact ⟨D.blocks[f₁ e], List.getElem_mem (f₁ e).isLt, (hH₁_spec e).2.1 h1⟩
      · exact ⟨D.blocks[f₂ e], List.getElem_mem (f₂ e).isLt, (hH₂_spec e).2.1 h2⟩
  let D' : BGTrackedConfig S inc OM :=
    { blocks := keptBlocks ++ addedBlocks
      disjoint_blocks := by
        rw [List.pairwise_append]; exact ⟨hdisj_kept, hdisj_added, hdisj_cross⟩
      in_matching := OM.sub_closed D.in_matching hedges_sub }
  have hD'_len : D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg := by
    have hlen : D'.blocks.length = M₁.card + U₂.card := by
      simp [D', keptBlocks, addedBlocks, Finset.length_toList]
    have hU_sum : U₁.card + U₂.card = U.card := by
      have hcard := Finset.card_sdiff_add_card_inter U U₁
      have hinter : U ∩ U₁ = U₁ := Finset.inter_eq_right.mpr hU₁_sub
      rw [hinter] at hcard; dsimp only [U₂]; omega
    omega
  refine ⟨D', hD'_len, ?_⟩
  intro ω hD'_sat p hp
  have hblk_ex : ∀ bi : Fin D.blocks.length,
      ∃ w : BGWorld S,
        (D.blocks[bi]).sat cov w ∧
        (bi ∈ M₁ → w = ω) ∧
        (∀ e : { x // x ∈ U₂ }, f₁ e = bi →
          S.killsTwinVal (w₁Of e).1 (ω (S.twinCoord (w₁Of e).1)) →
          w (S.twinCoord (w₁Of e).1) = ω (S.twinCoord (w₁Of e).1)) ∧
        (∀ e : { x // x ∈ U₂ }, f₂ e = bi →
          S.killsTwinVal (w₂Of e).1 (ω (S.twinCoord (w₂Of e).1)) →
          w (S.twinCoord (w₂Of e).1) = ω (S.twinCoord (w₂Of e).1)) := by
    intro bi
    by_cases hbi_M₁ : bi ∈ M₁
    · have hsat_bi : (D.blocks[bi]).sat cov ω :=
        hD'_sat (D.blocks[bi]) (List.mem_append_left _
          (List.mem_map.mpr ⟨bi, Finset.mem_toList.mpr hbi_M₁, rfl⟩))
      exact ⟨ω, hsat_bi, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · by_cases hf1 : ∃ e : { x // x ∈ U₂ }, f₁ e = bi
      · obtain ⟨e₀, he₀⟩ := hf1
        have hw1_bi : S.twinCoord (w₁Of e₀).1 ∈ (D.blocks[bi]).coords := by
          have hblk_eq : D.blocks[bi] = D.blocks[f₁ e₀] := by cases he₀; rfl
          rw [hblk_eq]; exact hw₁_in e₀
        obtain ⟨w, hwsat, hwfix⟩ := (D.blocks[bi]).exists_sat_fixing cov hcov_ne
          hw1_bi (ω (S.twinCoord (w₁Of e₀).1))
        refine ⟨w, hwsat, fun h => absurd h hbi_M₁, ?_, ?_⟩
        · intro e he _
          have heq : e = e₀ := hf₁_inj (he.trans he₀.symm)
          subst heq; exact hwfix
        · intro e he _; exact False.elim (hf_disj e₀ e (he₀.trans he.symm))
      · by_cases hf2 : ∃ e : { x // x ∈ U₂ }, f₂ e = bi
        · obtain ⟨e₀, he₀⟩ := hf2
          have hw2_bi : S.twinCoord (w₂Of e₀).1 ∈ (D.blocks[bi]).coords := by
            have hblk_eq : D.blocks[bi] = D.blocks[f₂ e₀] := by cases he₀; rfl
            rw [hblk_eq]; exact hw₂_in e₀
          obtain ⟨w, hwsat, hwfix⟩ := (D.blocks[bi]).exists_sat_fixing cov hcov_ne
            hw2_bi (ω (S.twinCoord (w₂Of e₀).1))
          refine ⟨w, hwsat, fun h => absurd h hbi_M₁, ?_, ?_⟩
          · intro e he _; exact False.elim (hf1 ⟨e, he⟩)
          · intro e he _
            have heq : e = e₀ := hf₂_inj (he.trans he₀.symm)
            subst heq; exact hwfix
        · obtain ⟨w, hwsat⟩ := (D.blocks[bi]).satisfiable cov hcov_ne
          exact ⟨w, hwsat, fun h => absurd h hbi_M₁,
            fun e he _ => False.elim (hf1 ⟨e, he⟩),
            fun e he _ => False.elim (hf2 ⟨e, he⟩)⟩
  let blkW : Fin D.blocks.length → BGWorld S := fun bi => Classical.choose (hblk_ex bi)
  have hblk_spec := fun bi => Classical.choose_spec (hblk_ex bi)
  let ω' : BGWorld S := fun j =>
    if hex : ∃ bi : Fin D.blocks.length, j ∈ (D.blocks[bi]).coords then
      blkW (Classical.choose hex) j
    else
      ω j
  have hω'_blk : ∀ (bi : Fin D.blocks.length) (j : S.ι),
      j ∈ (D.blocks[bi]).coords → ω' j = blkW bi j := by
    intro bi j hj
    have hex : ∃ bj : Fin D.blocks.length, j ∈ (D.blocks[bj]).coords := ⟨bi, hj⟩
    dsimp only [ω']; simp only [hex, ↓reduceDIte]
    exact congrArg (fun k => blkW k j)
      (hD_idx_disj (Classical.choose hex) bi j (Classical.choose_spec hex) hj)
  have hD_sat' : D.satisfies cov ω' := by
    intro B hB
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hB
    let bi : Fin D.blocks.length := ⟨idx, hlt⟩
    exact (D.blocks[bi]).sat_of_agree cov (fun j hj => (hω'_blk bi j hj).symm) (hblk_spec bi).1
  have hp_zero := himp ω' hD_sat' p hp
  rw [eval_sparsePolyToMvPoly_eq_sum] at hp_zero ⊢
  rw [← hp_zero]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  have heU : e ∈ U := mem_cfgAllMonos_iff.mpr ⟨p, hp, he⟩
  by_cases heU₁ : e ∈ U₁
  · apply S.eval_monomial_eq_of_agree
    intro w hw
    by_cases hex : ∃ bi : Fin D.blocks.length, S.twinCoord w ∈ (D.blocks[bi]).coords
    · obtain ⟨bi, hbi⟩ := hex
      have hbi_M₁ : bi ∈ M₁ :=
        Finset.mem_biUnion.mpr ⟨e, heU₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hbi⟩⟩
      have hbw : blkW bi = ω := (hblk_spec bi).2.1 hbi_M₁
      rw [hω'_blk bi _ hbi, hbw]
    · dsimp only [ω']
      exact (dite_eq_right_iff.mpr (fun h => False.elim (hex h))).symm
  · have heU₂ : e ∈ U₂ := Finset.mem_sdiff.mpr ⟨heU, heU₁⟩
    let eSub : { x // x ∈ U₂ } := ⟨e, heU₂⟩
    have hBe_in : newBlock eSub ∈ D'.blocks :=
      List.mem_append_right _ (List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    rcases (hD'_sat _ hBe_in).2.2 with hk1 | hk2
    · have hz1 : pcrBoolAssign F (S.evalWorld ω) (w₁Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal hk1
      have hagree1 : ω' (S.twinCoord (w₁Of eSub).1) = ω (S.twinCoord (w₁Of eSub).1) := by
        rw [hω'_blk (f₁ eSub) _ (hw₁_in eSub)]
        exact (hblk_spec (f₁ eSub)).2.2.1 eSub rfl hk1
      have hz1' : pcrBoolAssign F (S.evalWorld ω') (w₁Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal (hagree1.symm ▸ hk1)
      rw [eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2 hz1,
        eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2 hz1']
    · have hz2 : pcrBoolAssign F (S.evalWorld ω) (w₂Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal hk2
      have hagree2 : ω' (S.twinCoord (w₂Of eSub).1) = ω (S.twinCoord (w₂Of eSub).1) := by
        rw [hω'_blk (f₂ eSub) _ (hw₂_in eSub)]
        exact (hblk_spec (f₂ eSub)).2.2.2 eSub rfl hk2
      have hz2' : pcrBoolAssign F (S.evalWorld ω') (w₂Of eSub).1 = 0 :=
        S.pcrBoolAssign_zero_of_killsTwinVal (hagree2.symm ▸ hk2)
      rw [eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2 hz2,
        eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2 hz2']

/-- **Generalized Bonacina–Galesi Online-Matching `PCR` Monomial-Space Lower Bound
(`bg_online_matching_pcr_monomial_space_lb`):**
Let `S : BGCoordSpace n`, `inc : Fin m → Finset S.ι`, and `cov` be nonempty local predicates
satisfying `hclause`: every clause `c ∈ cnf` is either satisfied by every world `ω : BGWorld S`,
or covered by some left item `ci : Fin m` in the sense that whenever any `j ∈ inc ci` satisfies
`cov ci j hj (ω j)`, `c.eval (S.evalWorld ω) = true`.
Then for ANY `(s, 2)`-online matching `OM : BGOnlineMatching inc s 2` and ANY field `[Field F]`,
every `PCRSpaceProof F cnf` requires `(s + 6) / 8 < pcrMonomialSpace π` (hence `s / 8 < pcrMonomialSpace π`). -/
theorem bg_online_matching_pcr_monomial_space_lb {F : Type} [Field F] {n m s : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} {inc : Fin m → Finset S.ι}
    (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (hclause : ∀ c ∈ cnf,
      (∀ ω : BGWorld S, c.eval (S.evalWorld ω) = true) ∨
      ∃ ci : Fin m, ∀ (j : S.ι) (hj : j ∈ inc ci) (ω : BGWorld S),
        cov ci j hj (ω j) → c.eval (S.evalWorld ω) = true)
    (OM : BGOnlineMatching inc s 2) (π : PCRSpaceProof F cnf) :
    (s + 6) / 8 < pcrMonomialSpace π := by
  classical
  have hge1 : 1 ≤ pcrMonomialSpace π := one_le_pcrMonomialSpace π
  by_contra hle
  have hs_le : pcrMonomialSpace π ≤ (s + 6) / 8 := Nat.le_of_not_lt hle
  have h8 : 8 * pcrMonomialSpace π ≤ s + 6 := by omega
  have hfold_edge_iff : ∀ (bs : List (BGTrackedBlock S inc)) (ed : Fin m × S.ι),
      ed ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ ↔ ∃ B ∈ bs, ed ∈ B.edges := by
    intro bs ed
    induction bs with
    | nil => simp
    | cons B bs ihb =>
        simp only [List.foldr_cons, Finset.mem_union, ihb, List.mem_cons]
        constructor
        · rintro (h | ⟨B', hB', he'⟩); exact ⟨B, Or.inl rfl, h⟩; exact ⟨B', Or.inr hB', he'⟩
        · rintro ⟨B', rfl | hB', he'⟩; exact Or.inl he'; exact Or.inr ⟨B', hB', he'⟩
  have hstep_inv : ∀ (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n))
      (D : BGTrackedConfig S inc OM),
      pcrSpaceValid cnf cfg ss →
      (∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π) →
      D.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg →
      D.implies cov cfg →
      ∃ D' : BGTrackedConfig S inc OM, D'.implies cov (pcrSpaceRun cfg ss) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro D _ _ _ himp; exact ⟨D, himp⟩
    | cons st rest ih =>
        intro D hvalid htrace hDlen hDimp
        rw [pcrSpaceValid] at hvalid
        have hnext_le : cfgPCRMonomialSpace (st.next cfg) ≤ pcrMonomialSpace π := by
          apply htrace; apply List.mem_cons_of_mem
          clear htrace hvalid hDlen hDimp ih
          cases rest <;> simp [pcrSpaceTrace]
        have htrace_rest : ∀ m ∈ pcrSpaceTrace (st.next cfg) rest,
            cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
          fun m hm => htrace m (List.mem_cons_of_mem _ hm)
        have step_append_preserve : ∀ (pNew : SparsePoly F (2 * n)),
            st.next cfg = cfg ++ [pNew] →
            (∀ ω : BGWorld S, D.satisfies cov ω →
              SparsePoly.evalHom (RingHom.id F) pNew (pcrBoolAssign F (S.evalWorld ω)) = 0) →
            ∃ D' : BGTrackedConfig S inc OM, D'.implies cov (pcrSpaceRun (st.next cfg) rest) := by
          intro pNew hnext_eq hpNew
          rw [hnext_eq] at hvalid htrace_rest ⊢
          apply ih (cfg ++ [pNew]) D hvalid.2 htrace_rest
          · have hmon : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace (cfg ++ [pNew]) := by
              simp [cfgPCRMonomialSpace, List.map_append]
            exact le_trans hDlen (Nat.mul_le_mul_left 2 hmon)
          · intro ω hsat q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hDimp ω hsat q h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpNew ω hsat
        cases st with
        | zeroStep => apply step_append_preserve [] rfl; intro _ _; rfl
        | boolStep v p =>
            apply step_append_preserve p rfl
            intro ω _
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
            simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
            exact pcrBoolAssign_sq_sub_bg (S.evalWorld ω) v
        | twinStep v p =>
            apply step_append_preserve p rfl
            intro ω _
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
            simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X']
            exact pcrBoolAssign_twin (S.evalWorld ω) v
        | linCombStep c₁ c₂ i j p =>
            apply step_append_preserve p rfl
            intro ω hsat
            obtain ⟨hi, hj, hp⟩ := hvalid.1
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
            simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly]
            rw [hDimp ω hsat _ (List.getElem_mem hi), hDimp ω hsat _ (List.getElem_mem hj),
              mul_zero, mul_zero, add_zero]
        | mulVarStep v i p =>
            apply step_append_preserve p rfl
            intro ω hsat
            obtain ⟨hi, hp⟩ := hvalid.1
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
            simp only [map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly]
            rw [hDimp ω hsat _ (List.getElem_mem hi), mul_zero]
        | erase keep =>
            have himp_next : D.implies cov (keep.map fun i => cfg.getD i []) := by
              intro ω hsat p hp
              exact hDimp ω hsat p (mem_map_getD_of_lt_bg hvalid.1.2 hp)
            obtain ⟨D', hD'len, hD'imp⟩ := bg_tracked_locality_lemma cov hcov_ne D _ himp_next
            exact ih _ D' hvalid.2 htrace_rest hD'len hD'imp
        | axiomClause c p =>
            obtain ⟨hc_mem, hp_eq⟩ := hvalid.1
            obtain ⟨D₀, hD₀len, hD₀imp⟩ := bg_tracked_locality_lemma cov hcov_ne D cfg hDimp
            change cfgPCRMonomialSpace (cfg ++ [p]) ≤ pcrMonomialSpace π at hnext_le
            by_cases hsat_c : ∀ ω : BGWorld S, D₀.satisfies cov ω → c.eval (S.evalWorld ω) = true
            · refine ih (cfg ++ [p]) D₀ hvalid.2 htrace_rest ?_ ?_
              · have hmon : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace (cfg ++ [p]) := by
                  simp [cfgPCRMonomialSpace, List.map_append]
                exact le_trans hD₀len (Nat.mul_le_mul_left 2 hmon)
              · intro ω hsat q hq
                rcases List.mem_append.mp hq with h1 | h2
                · exact hD₀imp ω hsat q h1
                · rw [List.mem_singleton] at h2; subst h2
                  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                    eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hsat_c ω hsat]
                  rfl
            · push Not at hsat_c
              obtain ⟨ω₀, hω₀_sat, hω₀_false⟩ := hsat_c
              have hc_false : c.eval (S.evalWorld ω₀) = false := Bool.eq_false_iff.mpr hω₀_false
              rcases hclause c hc_mem with hall | ⟨ci, hci_cov⟩
              · exact False.elim (hω₀_false (hall ω₀))
              · have hp_card : (pcrPolyMonomials p).card = 1 :=
                  card_pcrPolyMonomials_axiomClause c hp_eq
                have hcfg_add : cfgPCRMonomialSpace cfg + 1 = cfgPCRMonomialSpace (cfg ++ [p]) := by
                  simp only [cfgPCRMonomialSpace, List.map_append, List.map_singleton,
                    List.sum_append, List.sum_singleton, hp_card]
                have hD₀_edges : D₀.edgeFinset.card + 2 ≤ s := by
                  have := D₀.card_edgeFinset_le
                  omega
                -- No edge of `D₀` can be incident to `ci` since `D₀.satisfies cov ω₀` while `c` is false on `ω₀`.
                have hci_deg0 : (D₀.edgeFinset.filter (fun e => e.1 = ci)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro ⟨ci', j⟩ hed hcieq
                  dsimp only at hcieq; subst ci'
                  obtain ⟨B, hB, hedB⟩ := (hfold_edge_iff D₀.blocks (ci, j)).mp hed
                  have hBsat : B.sat cov ω₀ := hω₀_sat B hB
                  cases B with
                  | single H =>
                      simp only [BGTrackedBlock.edges, BGHalfBlock.edges, Finset.mem_insert,
                        Finset.mem_singleton, Prod.mk.injEq] at hedB
                      have hci_eq : H.ci = ci := by rcases hedB with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm
                      subst hci_eq
                      rcases hBsat with h1 | h2
                      · exact Bool.false_ne_true (hc_false ▸ hci_cov H.c₁ H.hc₁ ω₀ h1)
                      · exact Bool.false_ne_true (hc_false ▸ hci_cov H.c₂ H.hc₂ ω₀ h2)
                  | merged H₁ H₂ _ _ _ _ _ _ _ _ _ =>
                      simp only [BGTrackedBlock.edges, Finset.mem_union, BGHalfBlock.edges,
                        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedB
                      rcases hedB with (⟨hci_eq, _⟩ | ⟨hci_eq, _⟩) | (⟨hci_eq, _⟩ | ⟨hci_eq, _⟩)
                      · subst hci_eq
                        rcases hBsat.1 with h1 | h2
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₁.c₁ H₁.hc₁ ω₀ h1)
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₁.c₂ H₁.hc₂ ω₀ h2)
                      · subst hci_eq
                        rcases hBsat.1 with h1 | h2
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₁.c₁ H₁.hc₁ ω₀ h1)
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₁.c₂ H₁.hc₂ ω₀ h2)
                      · subst hci_eq
                        rcases hBsat.2.1 with h1 | h2
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₂.c₁ H₂.hc₁ ω₀ h1)
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₂.c₂ H₂.hc₂ ω₀ h2)
                      · subst hci_eq
                        rcases hBsat.2.1 with h1 | h2
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₂.c₁ H₂.hc₁ ω₀ h1)
                        · exact Bool.false_ne_true (hc_false ▸ hci_cov H₂.c₂ H₂.hc₂ ω₀ h2)
                -- Extend `D₀.edgeFinset` twice along `ci` via `OM.extend`.
                have hD₀_in : OM.mem D₀.edgeFinset := D₀.in_matching
                obtain ⟨v₁, hv₁_in, hv₁_fr, hL₁_mem⟩ :=
                  OM.extend hD₀_in (by omega) ci (by omega)
                have hL₁_card : (insert (ci, v₁) D₀.edgeFinset).card = D₀.edgeFinset.card + 1 :=
                  Finset.card_insert_of_notMem (fun h => hv₁_fr (ci, v₁) h rfl)
                have hci_deg1 : ((insert (ci, v₁) D₀.edgeFinset).filter (fun e => e.1 = ci)).card < 2 := by
                  rw [Finset.filter_insert]
                  simp only [↓reduceIte]
                  have hle := Finset.card_insert_le (ci, v₁) (D₀.edgeFinset.filter (fun e => e.1 = ci))
                  omega
                obtain ⟨v₂, hv₂_in, hv₂_fr, hL₂_mem⟩ :=
                  OM.extend hL₁_mem (by omega) ci hci_deg1
                have hv12 : v₁ ≠ v₂ := fun h => hv₂_fr (ci, v₁) (Finset.mem_insert_self _ _) h
                let H_new : BGHalfBlock S inc :=
                  { ci := ci, c₁ := v₁, c₂ := v₂, hc₁ := hv₁_in, hc₂ := hv₂_in, hne := hv12 }
                let B_new : BGTrackedBlock S inc := .single H_new
                have hdisj_new : ∀ B ∈ D₀.blocks, Disjoint B.coords B_new.coords := by
                  intro B hB
                  rw [Finset.disjoint_right]
                  intro j hjNew hjB
                  -- Every coordinate in `B.coords` appears as the second component of an edge in `B.edges`.
                  have hex_ed : ∃ ci', (ci', j) ∈ B.edges := by
                    cases B with
                    | single H =>
                        simp only [BGTrackedBlock.coords, BGHalfBlock.coords, Finset.mem_insert,
                          Finset.mem_singleton] at hjB
                        rcases hjB with rfl | rfl
                        · exact ⟨H.ci, by simp [BGTrackedBlock.edges, BGHalfBlock.edges]⟩
                        · exact ⟨H.ci, by simp [BGTrackedBlock.edges, BGHalfBlock.edges]⟩
                    | merged H₁ H₂ _ _ _ _ _ _ _ _ _ =>
                        simp only [BGTrackedBlock.coords, Finset.mem_union, BGHalfBlock.coords,
                          Finset.mem_insert, Finset.mem_singleton] at hjB
                        rcases hjB with (rfl | rfl) | (rfl | rfl)
                        · exact ⟨H₁.ci, Finset.mem_union_left _ (by simp [BGHalfBlock.edges])⟩
                        · exact ⟨H₁.ci, Finset.mem_union_left _ (by simp [BGHalfBlock.edges])⟩
                        · exact ⟨H₂.ci, Finset.mem_union_right _ (by simp [BGHalfBlock.edges])⟩
                        · exact ⟨H₂.ci, Finset.mem_union_right _ (by simp [BGHalfBlock.edges])⟩
                  obtain ⟨ci', hci'_ed⟩ := hex_ed
                  have hmem_D₀ : (ci', j) ∈ D₀.edgeFinset :=
                    (hfold_edge_iff D₀.blocks (ci', j)).mpr ⟨B, hB, hci'_ed⟩
                  simp only [B_new, H_new, BGTrackedBlock.coords, BGHalfBlock.coords,
                    Finset.mem_insert, Finset.mem_singleton] at hjNew
                  rcases hjNew with hj1 | hj2
                  · exact hv₁_fr (ci', j) hmem_D₀ hj1
                  · exact hv₂_fr (ci', j) (Finset.mem_insert_of_mem hmem_D₀) hj2
                have hfold_snoc : ((D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅) =
                    insert (ci, v₂) (insert (ci, v₁) D₀.edgeFinset) := by
                  ext ed
                  rw [hfold_edge_iff]
                  simp only [List.mem_append, List.mem_singleton, Finset.mem_insert,
                    BGTrackedConfig.edgeFinset, hfold_edge_iff]
                  constructor
                  · rintro ⟨B, hB | rfl, hed⟩
                    · exact Or.inr (Or.inr ⟨B, hB, hed⟩)
                    · simp only [B_new, H_new, BGTrackedBlock.edges, BGHalfBlock.edges,
                        Finset.mem_insert, Finset.mem_singleton] at hed
                      rcases hed with rfl | rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inl rfl
                  · rintro (rfl | rfl | ⟨B, hB, hed⟩)
                    · exact ⟨B_new, Or.inr rfl, by simp [B_new, H_new, BGTrackedBlock.edges, BGHalfBlock.edges]⟩
                    · exact ⟨B_new, Or.inr rfl, by simp [B_new, H_new, BGTrackedBlock.edges, BGHalfBlock.edges]⟩
                    · exact ⟨B, Or.inl hB, hed⟩
                let D₁ : BGTrackedConfig S inc OM :=
                  { blocks := D₀.blocks ++ [B_new]
                    disjoint_blocks := by
                      rw [List.pairwise_append]
                      refine ⟨D₀.disjoint_blocks, List.pairwise_singleton _ _, fun B hB B' hB' => ?_⟩
                      rw [List.mem_singleton] at hB'; subst hB'; exact hdisj_new B hB
                    in_matching := by rw [hfold_snoc]; exact hL₂_mem }
                refine ih (cfg ++ [p]) D₁ hvalid.2 htrace_rest ?_ ?_
                · simp only [D₁, List.length_append, List.length_singleton]; omega
                · intro ω hsat q hq
                  rcases List.mem_append.mp hq with h1 | h2
                  · exact hD₀imp ω (fun B hB => hsat B (List.mem_append_left _ hB)) q h1
                  · rw [List.mem_singleton] at h2; subst h2
                    have hBnew : B_new.sat cov ω := hsat B_new (List.mem_append_right _ List.mem_cons_self)
                    have hc_true : c.eval (S.evalWorld ω) = true := by
                      rcases hBnew with h1 | h2
                      · exact hci_cov v₁ hv₁_in ω h1
                      · exact hci_cov v₂ hv₂_in ω h2
                    rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                      eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hc_true]
                    rfl
  let D_init : BGTrackedConfig S inc OM :=
    { blocks := []
      disjoint_blocks := List.Pairwise.nil
      in_matching := by simpa using OM.empty_mem }
  have htrace_all : ∀ m ∈ pcrSpaceTrace [] π.steps, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
    fun _ hm => cfgPCRMonomialSpace_le_pcrMonomialSpace_bg π hm
  obtain ⟨D_end, hD_end_imp⟩ :=
    hstep_inv [] π.steps D_init π.valid htrace_all (by simp [D_init]) (fun _ _ _ h => by cases h)
  obtain ⟨ω_end, hsat_end⟩ := D_end.satisfiable cov hcov_ne
  obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
  have hev := hD_end_imp ω_end hsat_end p_one hp_mem
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one, map_one] at hev
  exact one_ne_zero hev

/-- **Rational-Expander All-Field `PCR` Monomial-Space Master Theorem
(`bg_rat_expander_pcr_monomial_space_lb`):**
Combining `bg_rat_expander_has_online_matching` with `bg_online_matching_pcr_monomial_space_lb`:
any CNF covered by a rational `(2 * s, 2 + p / q)`-bipartite expander (`1 ≤ p`, `1 ≤ q`) over
ANY `BGCoordSpace S` requires `(((p * s) / q) + 6) / 8 < pcrMonomialSpace π` over EVERY `[Field F]`. -/
theorem bg_rat_expander_pcr_monomial_space_lb {F : Type} [Field F] {n m s p q : Nat}
    {S : BGCoordSpace n} {cnf : CNF n} {inc : Fin m → Finset S.ι}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : IsRatBipartiteExpander inc (2 * s) 2 p q)
    (cov : ∀ ci j, j ∈ inc ci → S.Val j → Prop)
    (hcov_ne : ∀ ci j hj, ∃ x : S.Val j, cov ci j hj x)
    (hclause : ∀ c ∈ cnf,
      (∀ ω : BGWorld S, c.eval (S.evalWorld ω) = true) ∨
      ∃ ci : Fin m, ∀ (j : S.ι) (hj : j ∈ inc ci) (ω : BGWorld S),
        cov ci j hj (ω j) → c.eval (S.evalWorld ω) = true)
    (π : PCRSpaceProof F cnf) :
    (((p * s) / q) + 6) / 8 < pcrMonomialSpace π := by
  obtain ⟨OM⟩ := bg_rat_expander_has_online_matching inc hp hq hexp
  exact bg_online_matching_pcr_monomial_space_lb cov hcov_ne hclause OM π

end PNP.BonacinaGalesiMatchingFamiliesCore
