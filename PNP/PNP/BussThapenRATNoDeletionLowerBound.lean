/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussThapenDeletionCollapseAndPolyProofs

/-!
# Exponential Lower Bound for `RAT⁻` on the Bit Pigeonhole Principle

This module formalizes Section 5 of Samuel R. Buss and Neil Thapen, *"DRAT and Propagation
Redundancy Proofs Without New Variables"* (*SAT* 2019; *Logical Methods in Computer Science*
17(2):12, 2021, `doi:10.23638/LMCS-17(2:12)2021`): refutations of the bit pigeonhole principle
`bitPHPCNF m` (`2 ^ m + 1` pigeons, `2 ^ m` holes) in `RAT⁻` — `RAT` with neither new variables nor
deletion — require exponential size.

## Proof Strategy

We follow the structure of Buss–Thapen (pigeon-width bound under a partial matching, then a
restriction argument), with two technical departures that keep the argument self-contained:

1. **Semantic matching invariant instead of a Prover–Adversary game.** For a partial matching `ρ`
   of pigeons to holes, a clause `C` is `MatchGood ρ C` if every total assignment that realizes `ρ`
   and places the pigeons of `C` (together with `dom ρ`) into distinct holes satisfies `C`. The
   key lemmas `rup_matchGood` and `rat_matchGood` show that `RUP` and `RAT` steps preserve this
   invariant as long as all clauses involved have small pigeon-width or are satisfied by `ρ`;
   the `RAT` case follows Buss–Thapen Theorem 5.3, Case 2 (flip the pivot bit, use the hole axiom
   `(x ↛ y') ∨ (x' ↛ y')`). The empty clause is never `MatchGood`, giving the pigeon-width
   theorem `ratProof_bitPHP_has_wide_unmatched_clause`.
2. **Deterministic greedy matching instead of a random restriction.** A double-counting argument
   (`greedy_matching_step`) picks a free pigeon-hole pair satisfying at least a `1/8` fraction of
   the remaining wide clauses, so fewer than `(8/7) ^ t` wide clauses can all be satisfied by a
   partial matching of size `t` (`exists_matching_satisfying_wide`).

## Main Results

- `ratProof_bitPHP_has_wide_unmatched_clause`: for every partial matching `ρ` and `w ≥ 2` with
  `2w + |dom ρ| + 1 ≤ 2 ^ m`, every `RAT⁻` refutation of `bitPHPCNF m` contains a clause of
  pigeon-width `> w` not satisfied by `ρ`; with `ρ = ∅` this is a pigeon-width lower bound.
- `bitPHPCNF_ratNoDel_wide_clause_count`: for `m ≥ 4` and `t = 2 ^ m / 16`, every `RAT⁻` refutation
  contains at least `(8/7) ^ t` clauses (counted as `8 ^ t ≤ count * 7 ^ t`) of pigeon-width `> 6t`.
- `bitPHPCNF_ratNoDel_exp_lb`: every `RAT⁻` refutation of `bitPHPCNF m` (`m ≥ 4`) has size at least
  `2 ^ (2 ^ m / 96)`, while `bitPHPCNF m` has `≤ (2 ^ m + 1) ^ 2 * 2 ^ m` clauses of width `2m`.
- `bitPHPCNF_dratNoAxiomDel_exp_lb`: the same bound for `DRAT⁻` refutations that never delete a
  clause of `bitPHPCNF m` (the full scope of Buss–Thapen Theorem 5.4).
- `ratNoDel_not_pSimulates_of_bitPHP_poly`: `RAT⁻` does not `p`-simulate any system with
  `≤ 8 * (2 ^ m + 1) ^ 6`-size refutations of every `bitPHPCNF m`.
- **Strict separations (Buss–Thapen Corollary 5.5):** `ratNoDel_strictly_p_dominated_by_sprNoDel`
  (`RAT⁻ ⊊_p SPR⁻`), `ratNoDel_strictly_p_dominated_by_dratNoNewVars` (`RAT⁻ ⊊_p DRAT⁻`), and the
  analogous statements for `PR⁻`, `SR⁻`, `DSPR⁻`, `DPR⁻`, `DSR⁻`, using the polynomial-size `SPR⁻`
  refutations of `PNP.BussThapenBitPHPSPRProofs` and the `DPR⁻ → DRAT⁻` compiler of
  `PNP.BussThapenDeletionCollapseAndPolyProofs`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.BussThapen

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

/-! ## Section 1: Pigeons, Holes, Partial Matchings, and the Matching Invariant -/

/-- Pigeons of `bitPHPCNF m`. -/
abbrev Pigeon (m : Nat) := Fin (2 ^ m + 1)

/-- Holes of `bitPHPCNF m`. -/
abbrev Hole (m : Nat) := Fin (2 ^ m)

/-- Variables of `bitPHPCNF m`. -/
abbrev BVar (m : Nat) := (2 ^ m + 1) * m

/-- Set of pigeons mentioned by a clause. -/
def clausePigeons {m : Nat} (C : Clause (BVar m)) : Finset (Pigeon m) :=
  (C.map (fun l => bpPigeon m l.var)).toFinset

/-- Pigeon-width of a clause (Buss–Thapen §5): the number of distinct pigeons it mentions. -/
def pigeonWidth {m : Nat} (C : Clause (BVar m)) : Nat :=
  (clausePigeons C).card

/-- The pigeon of every literal of `C` lies in `clausePigeons C`. -/
theorem mem_clausePigeons {m : Nat} {C : Clause (BVar m)} {l : Lit (BVar m)} (hl : l ∈ C) :
    bpPigeon m l.var ∈ clausePigeons C :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- Every pigeon of `clausePigeons C` comes from a literal of `C`. -/
theorem exists_lit_of_mem_clausePigeons {m : Nat} {C : Clause (BVar m)} {x : Pigeon m}
    (hx : x ∈ clausePigeons C) : ∃ l ∈ C, bpPigeon m l.var = x := by
  obtain ⟨l, hl, hlx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact ⟨l, hl, hlx⟩

/-- Partial matching of pigeons to holes (an injective partial map). -/
structure PartialMatching (m : Nat) where
  map : Pigeon m → Option (Hole m)
  inj : ∀ x x' y, map x = some y → map x' = some y → x = x'

/-- Domain of a partial matching. -/
def PartialMatching.dom {m : Nat} (ρ : PartialMatching m) : Finset (Pigeon m) :=
  Finset.univ.filter (fun x => (ρ.map x).isSome)

/-- Membership in the domain of a partial matching. -/
theorem PartialMatching.mem_dom {m : Nat} {ρ : PartialMatching m} {x : Pigeon m} :
    x ∈ ρ.dom ↔ ∃ y, ρ.map x = some y := by
  simp only [PartialMatching.dom, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.isSome_iff_exists]

/-- The empty partial matching. -/
def PartialMatching.empty (m : Nat) : PartialMatching m where
  map := fun _ => none
  inj := fun _ _ _ h => by cases h

/-- The empty partial matching has empty domain. -/
theorem PartialMatching.dom_empty (m : Nat) : (PartialMatching.empty m).dom = ∅ := by
  ext x
  simp only [PartialMatching.dom, PartialMatching.empty, Finset.mem_filter, Finset.mem_univ,
    true_and, Option.isSome_none, Bool.false_eq_true, Finset.notMem_empty]

/-- A total assignment realizes `ρ` if every matched pigeon sits in its matched hole. -/
def PartialMatching.Agrees {m : Nat} (ρ : PartialMatching m) (α : Assignment (BVar m)) : Prop :=
  ∀ x y, ρ.map x = some y → holeOf m α x = y

/-- Pigeons of `T` sit in pairwise distinct holes under `α`. -/
def InjOnPigeons {m : Nat} (α : Assignment (BVar m)) (T : Finset (Pigeon m)) : Prop :=
  ∀ x ∈ T, ∀ x' ∈ T, holeOf m α x = holeOf m α x' → x = x'

/-- Injectivity on a set is inherited by subsets. -/
theorem InjOnPigeons.mono {m : Nat} {α : Assignment (BVar m)} {S T : Finset (Pigeon m)}
    (h : InjOnPigeons α T) (hST : S ⊆ T) : InjOnPigeons α S :=
  fun x hx x' hx' hh => h x (hST hx) x' (hST hx') hh

/-- Literal `l` is satisfied by the matching `ρ` (its pigeon is matched to a hole with the right bit). -/
def litMatchSat {m : Nat} (ρ : PartialMatching m) (l : Lit (BVar m)) : Bool :=
  match ρ.map (bpPigeon m l.var) with
  | some y => holeBit y (bpBit m l.var) == l.sign
  | none => false

/-- Clause `C` is satisfied by the matching `ρ` (Buss–Thapen: `C` is subsumed by `ρ`). -/
def matchSat {m : Nat} (ρ : PartialMatching m) (C : Clause (BVar m)) : Bool :=
  C.any (litMatchSat ρ)

/-- **Matching invariant:** every assignment realizing `ρ` that places the pigeons of `C` and of
`dom ρ` into distinct holes satisfies `C`. -/
def MatchGood {m : Nat} (ρ : PartialMatching m) (C : Clause (BVar m)) : Prop :=
  ∀ α : Assignment (BVar m), ρ.Agrees α → InjOnPigeons α (clausePigeons C ∪ ρ.dom) →
    C.eval α = true

/-- Every clause of a CNF is `MatchGood` of pigeon-width `≤ w`, or is satisfied by `ρ`. -/
def FormulaOK {m : Nat} (ρ : PartialMatching m) (w : Nat) (F : CNF (BVar m)) : Prop :=
  ∀ D ∈ F, (MatchGood ρ D ∧ pigeonWidth D ≤ w) ∨ matchSat ρ D = true

/-! ## Section 2: Re-Placing Pigeons (Assignment Surgery) -/

/-- Holes depend only on the pigeon's own bits. -/
theorem holeOf_congr {m : Nat} {α β : Assignment (BVar m)} {x : Pigeon m}
    (h : ∀ i : Fin m, α (bpVar m x i) = β (bpVar m x i)) : holeOf m α x = holeOf m β x :=
  hole_ext fun i => by rw [holeBit_holeOf, holeBit_holeOf, h i]

/-- Under `α`, the variable `v` carries bit `bpBit v` of the hole of its pigeon. -/
theorem assign_eq_holeBit {m : Nat} (α : Assignment (BVar m)) (v : Fin (BVar m)) :
    α v = holeBit (holeOf m α (bpPigeon m v)) (bpBit m v) := by
  rw [holeBit_holeOf, bpVar_bpPigeon_bpBit]

/-- Two assignments agreeing on all variables of the pigeons of `C` give `C` the same value. -/
theorem eval_congr_pigeons {m : Nat} {C : Clause (BVar m)} {α β : Assignment (BVar m)}
    (h : ∀ v : Fin (BVar m), bpPigeon m v ∈ clausePigeons C → α v = β v) :
    C.eval α = C.eval β := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hle⟩
    refine ⟨l, hl, ?_⟩
    dsimp only [Lit.eval] at hle ⊢
    rw [← h l.var (mem_clausePigeons hl)]; exact hle
  · rintro ⟨l, hl, hle⟩
    refine ⟨l, hl, ?_⟩
    dsimp only [Lit.eval] at hle ⊢
    rw [h l.var (mem_clausePigeons hl)]; exact hle

/-- Move pigeon `x` to hole `y`, leaving all other pigeons in place. -/
def setPigeon {m : Nat} (α : Assignment (BVar m)) (x : Pigeon m) (y : Hole m) :
    Assignment (BVar m) :=
  fun v => if bpPigeon m v = x then holeBit y (bpBit m v) else α v

/-- `setPigeon` places pigeon `x` in hole `y`. -/
theorem holeOf_setPigeon_self {m : Nat} (α : Assignment (BVar m)) (x : Pigeon m) (y : Hole m) :
    holeOf m (setPigeon α x y) x = y :=
  hole_ext fun i => by
    rw [holeBit_holeOf]
    dsimp only [setPigeon]
    rw [bpPigeon_bpVar, ite_pos_eq rfl, bpBit_bpVar]

/-- `setPigeon` does not change variables of other pigeons. -/
theorem setPigeon_of_ne {m : Nat} (α : Assignment (BVar m)) {x : Pigeon m} (y : Hole m)
    {v : Fin (BVar m)} (hv : bpPigeon m v ≠ x) : setPigeon α x y v = α v := by
  dsimp only [setPigeon]; rw [ite_neg_eq hv]

/-- `setPigeon` does not move other pigeons. -/
theorem holeOf_setPigeon_ne {m : Nat} (α : Assignment (BVar m)) {x x' : Pigeon m} (y : Hole m)
    (hne : x' ≠ x) : holeOf m (setPigeon α x y) x' = holeOf m α x' :=
  holeOf_congr fun i => setPigeon_of_ne α y (by rw [bpPigeon_bpVar]; exact hne)

/-- If fewer than `2 ^ m` pigeons are listed, some hole is free of all of them. -/
theorem exists_free_hole {m : Nat} (α : Assignment (BVar m)) (T : Finset (Pigeon m))
    (hT : T.card < 2 ^ m) : ∃ y : Hole m, ∀ x ∈ T, holeOf m α x ≠ y := by
  have himg : (T.image (holeOf m α)).card < (Finset.univ : Finset (Hole m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_of_le_of_lt Finset.card_image_le hT
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  exact ⟨y, fun x hx hxy => hy (Finset.mem_image.mpr ⟨x, hx, hxy⟩)⟩

/-- **Injective extension:** if `α` is injective on `T` and `|T ∪ S| ≤ 2 ^ m`, then pigeons of `S`
can be re-placed so that the result is injective on `T ∪ S` and unchanged on the pigeons of `T`. -/
theorem exists_injective_extension {m : Nat} (α : Assignment (BVar m)) (T : Finset (Pigeon m))
    (hα : InjOnPigeons α T) :
    ∀ S : Finset (Pigeon m), (T ∪ S).card ≤ 2 ^ m →
      ∃ β : Assignment (BVar m), (∀ v, bpPigeon m v ∈ T → β v = α v) ∧ InjOnPigeons β (T ∪ S) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨α, fun _ _ => rfl, by rw [Finset.union_empty]; exact hα⟩
  | insert z S hz ih =>
      intro hcard
      have hcard' : (T ∪ S).card ≤ 2 ^ m :=
        Nat.le_trans (Finset.card_le_card (Finset.union_subset_union (le_refl T)
          (Finset.subset_insert z S))) hcard
      obtain ⟨β, hβT, hβinj⟩ := ih hcard'
      by_cases hzTS : z ∈ T ∪ S
      · refine ⟨β, hβT, ?_⟩
        have : T ∪ insert z S = T ∪ S := by
          ext a; simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Finset.mem_union.mp hzTS
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        rw [this]; exact hβinj
      · have hlt : (T ∪ S).card < 2 ^ m := by
          have hins : T ∪ insert z S = insert z (T ∪ S) := by
            ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rw [hins, Finset.card_insert_of_notMem hzTS] at hcard
          omega
        obtain ⟨y, hy⟩ := exists_free_hole β (T ∪ S) hlt
        have hzT : z ∉ T := fun h => hzTS (Finset.mem_union_left _ h)
        refine ⟨setPigeon β z y, fun v hv => ?_, ?_⟩
        · rw [setPigeon_of_ne β y (x := z) (v := v) (fun h => hzT (h ▸ hv))]; exact hβT v hv
        · intro a ha b hb hab
          have hmem : ∀ c ∈ T ∪ insert z S, c = z ∨ c ∈ T ∪ S := by
            intro c hc
            simp only [Finset.mem_union, Finset.mem_insert] at hc ⊢
            tauto
          rcases hmem a ha with rfl | ha'
          · rcases hmem b hb with rfl | hb'
            · rfl
            · have hbz : b ≠ a := fun h => hzTS (h ▸ hb')
              rw [holeOf_setPigeon_self, holeOf_setPigeon_ne β y hbz] at hab
              exact absurd hab.symm (hy b hb')
          · have haz : a ≠ z := fun h => hzTS (h ▸ ha')
            rcases hmem b hb with rfl | hb'
            · rw [holeOf_setPigeon_self, holeOf_setPigeon_ne β y haz] at hab
              exact absurd hab (hy a ha')
            · have hbz : b ≠ z := fun h => hzTS (h ▸ hb')
              rw [holeOf_setPigeon_ne β y haz, holeOf_setPigeon_ne β y hbz] at hab
              exact hβinj a ha' b hb' hab

/-- Agreement on the pigeons of `dom ρ` transfers realization of `ρ`. -/
theorem PartialMatching.agrees_of_eq_on {m : Nat} {ρ : PartialMatching m}
    {α β : Assignment (BVar m)} (hα : ρ.Agrees α) (T : Finset (Pigeon m)) (hT : ρ.dom ⊆ T)
    (h : ∀ v, bpPigeon m v ∈ T → β v = α v) : ρ.Agrees β := by
  intro x y hxy
  have hx : x ∈ T := hT (PartialMatching.mem_dom.mpr ⟨y, hxy⟩)
  rw [holeOf_congr (fun i => h (bpVar m x i) (by rw [bpPigeon_bpVar]; exact hx))]
  exact hα x y hxy

/-- A literal satisfied by `ρ` is true under every assignment realizing `ρ`. -/
theorem lit_eval_of_litMatchSat {m : Nat} {ρ : PartialMatching m} {α : Assignment (BVar m)}
    (hα : ρ.Agrees α) {l : Lit (BVar m)} (hl : litMatchSat ρ l = true) : l.eval α = true := by
  dsimp only [litMatchSat] at hl
  cases hρ : ρ.map (bpPigeon m l.var) with
  | none => rw [hρ] at hl; cases hl
  | some y =>
      rw [hρ] at hl
      dsimp only [Lit.eval]
      rw [assign_eq_holeBit α l.var, hα _ y hρ]
      exact hl

/-- The pigeon of a literal satisfied by `ρ` is matched. -/
theorem mem_dom_of_litMatchSat {m : Nat} {ρ : PartialMatching m} {l : Lit (BVar m)}
    (hl : litMatchSat ρ l = true) : bpPigeon m l.var ∈ ρ.dom := by
  dsimp only [litMatchSat] at hl
  cases hρ : ρ.map (bpPigeon m l.var) with
  | none => rw [hρ] at hl; cases hl
  | some y => exact PartialMatching.mem_dom.mpr ⟨y, hρ⟩

/-- A canonical assignment realizing `ρ`: matched pigeons sit in their holes, others in hole `0`. -/
def PartialMatching.realize {m : Nat} (ρ : PartialMatching m) : Assignment (BVar m) :=
  fun v => match ρ.map (bpPigeon m v) with
    | some y => holeBit y (bpBit m v)
    | none => false

/-- `ρ.realize` realizes `ρ`. -/
theorem PartialMatching.realize_agrees {m : Nat} (ρ : PartialMatching m) : ρ.Agrees ρ.realize := by
  intro x y hxy
  apply hole_ext
  intro i
  rw [holeBit_holeOf]
  dsimp only [PartialMatching.realize]
  rw [bpPigeon_bpVar, hxy, bpBit_bpVar]

/-- `ρ.realize` is injective on `dom ρ`. -/
theorem PartialMatching.realize_inj {m : Nat} (ρ : PartialMatching m) :
    InjOnPigeons ρ.realize ρ.dom := by
  intro x hx x' hx' hh
  obtain ⟨y, hy⟩ := PartialMatching.mem_dom.mp hx
  obtain ⟨y', hy'⟩ := PartialMatching.mem_dom.mp hx'
  rw [ρ.realize_agrees x y hy, ρ.realize_agrees x' y' hy'] at hh
  subst hh
  exact ρ.inj x x' y hy hy'

/-- The empty clause is never `MatchGood`. -/
theorem not_matchGood_nil {m : Nat} (ρ : PartialMatching m) : ¬ MatchGood ρ [] := by
  intro h
  have := h ρ.realize ρ.realize_agrees (by
    have : clausePigeons ([] : Clause (BVar m)) ∪ ρ.dom = ρ.dom := by
      simp only [clausePigeons, List.map_nil, List.toFinset_nil, Finset.empty_union]
    rw [this]; exact ρ.realize_inj)
  cases this

/-! ## Section 3: `RUP` Steps Preserve the Matching Invariant -/

/-- A false clause has only false literals. -/
theorem lit_eval_false_of_clause_false {n : Nat} {C : Clause n} {α : Assignment n}
    (hC : C.eval α = false) {l : Lit n} (hl : l ∈ C) : l.eval α = false := by
  cases h : l.eval α with
  | false => rfl
  | true =>
      have : C.eval α = true := (Clause.eval_eq_true_iff C α).mpr ⟨l, hl, h⟩
      rw [hC] at this; cases this

/-- A literal cannot be true when its variable carries the opposite sign. -/
theorem lit_eval_of_eq_not {n : Nat} {l : Lit n} {α : Assignment n} (h : α l.var = !l.sign) :
    l.eval α = false := by
  dsimp only [Lit.eval]; rw [h]; cases l.sign <;> rfl

/-- `ForcedBy ρ C v b`: every assignment realizing `ρ`, injective on the pigeons of `C`, `dom ρ` and
the pigeon of `v`, and falsifying `C`, gives `v` the value `b` (the semantic content of a literal
derived by unit propagation from `¬C`). -/
def ForcedBy {m : Nat} (ρ : PartialMatching m) (C : Clause (BVar m)) (v : Fin (BVar m)) (b : Bool) :
    Prop :=
  ∀ α : Assignment (BVar m), ρ.Agrees α →
    InjOnPigeons α (insert (bpPigeon m v) (clausePigeons C ∪ ρ.dom)) → C.eval α = false → α v = b

/-- Every assignment of the partial assignment `σ` is `ForcedBy ρ C`. -/
def ChainInv {m : Nat} (ρ : PartialMatching m) (C : Clause (BVar m))
    (σ : PartialAssign (BVar m)) : Prop :=
  ∀ v b, σ v = some b → ForcedBy ρ C v b

/-- The initial assignment `¬C` satisfies the chain invariant. -/
theorem chainInv_assignNegClause {m : Nat} (ρ : PartialMatching m) (C : Clause (BVar m)) :
    ChainInv ρ C (assignNegClause C) := by
  intro v b h α _ _ hC
  have hm := assignNegClause_some_mem h
  have hf := lit_eval_false_of_clause_false hC hm
  dsimp only [Lit.eval] at hf
  cases hv : α v <;> cases b <;> rw [hv] at hf <;> first | rfl | cases hf

/-- Set identity used for extensions: adding a pigeon of `E` before uniting with `E` is harmless. -/
private theorem insert_union_eq {m : Nat} {z : Pigeon m} {T S : Finset (Pigeon m)} (hz : z ∈ S) :
    insert z T ∪ S = T ∪ S := by
  ext a
  simp only [Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro ((rfl | h) | h)
    · exact Or.inr hz
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Re-place the pigeons of a narrow `MatchGood` clause `E` injectively, keeping the pigeons of
`T1 ⊇ T0` fixed: the resulting assignment still realizes `ρ`, still falsifies `C`, and satisfies `E`. -/
private theorem extend_for_clause {m : Nat} {ρ : PartialMatching m} {C E : Clause (BVar m)}
    {α : Assignment (BVar m)} {T1 : Finset (Pigeon m)}
    (hgood : MatchGood ρ E) (hT0 : clausePigeons C ∪ ρ.dom ⊆ T1)
    (hcard : (T1 ∪ clausePigeons E).card ≤ 2 ^ m)
    (hag : ρ.Agrees α) (hinj : InjOnPigeons α T1) (hC : C.eval α = false) :
    ∃ β : Assignment (BVar m), (∀ v, bpPigeon m v ∈ T1 → β v = α v) ∧ ρ.Agrees β ∧
      InjOnPigeons β (T1 ∪ clausePigeons E) ∧ C.eval β = false ∧ E.eval β = true := by
  obtain ⟨β, hβeq, hβinj⟩ := exists_injective_extension α T1 hinj (clausePigeons E) hcard
  have hdom : ρ.dom ⊆ T1 := fun x hx => hT0 (Finset.mem_union_right _ hx)
  have hβag : ρ.Agrees β := PartialMatching.agrees_of_eq_on hag T1 hdom hβeq
  have hβC : C.eval β = false := by
    rw [eval_congr_pigeons (β := α) (fun v hv => hβeq v (hT0 (Finset.mem_union_left _ hv)))]
    exact hC
  refine ⟨β, hβeq, hβag, hβinj, hβC, hgood β hβag (hβinj.mono ?_)⟩
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (hdom h)

/-- **Unit propagation step lemma:** a literal `u` propagated from a clause `E` of an OK formula
(all other literals of `E` falsified by `σ`) is forced, provided `|pigeons(C) ∪ dom ρ| + w ≤ 2 ^ m`. -/
theorem forcedBy_of_unit {m : Nat} {ρ : PartialMatching m} {w : Nat} {F : CNF (BVar m)}
    {C E : Clause (BVar m)} {σ : PartialAssign (BVar m)} {u : Lit (BVar m)}
    (hF : FormulaOK ρ w F) (hT : (clausePigeons C ∪ ρ.dom).card + w ≤ 2 ^ m)
    (hinv : ChainInv ρ C σ) (hE : E ∈ F) (hu : u ∈ E)
    (hall : ∀ l ∈ E, l = u ∨ l.falsifiedBy σ = true) : ForcedBy ρ C u.var u.sign := by
  intro α hag hinj hC
  have hsub0 : clausePigeons C ∪ ρ.dom ⊆ insert (bpPigeon m u.var) (clausePigeons C ∪ ρ.dom) :=
    Finset.subset_insert _ _
  rcases hF E hE with ⟨hgood, hw⟩ | hsat
  · have hw' : (clausePigeons E).card ≤ w := hw
    have hpu : bpPigeon m u.var ∈ clausePigeons E := mem_clausePigeons hu
    have hcard : (insert (bpPigeon m u.var) (clausePigeons C ∪ ρ.dom) ∪ clausePigeons E).card ≤
        2 ^ m := by
      rw [insert_union_eq hpu]
      exact Nat.le_trans (Finset.card_union_le _ _) (by omega)
    obtain ⟨β, hβeq, hβag, hβinj, hβC, hEβ⟩ := extend_for_clause hgood hsub0 hcard hag hinj hC
    obtain ⟨q, hq, hqe⟩ := (Clause.eval_eq_true_iff E β).mp hEβ
    rcases hall q hq with rfl | hqf
    · have h1 := hβeq q.var (Finset.mem_insert_self _ _)
      dsimp only [Lit.eval] at hqe
      rw [h1] at hqe
      exact beq_iff_eq.mp hqe
    · exfalso
      have hσ : σ q.var = some (!q.sign) := beq_iff_eq.mp hqf
      have hforced := hinv q.var (!q.sign) hσ β hβag (hβinj.mono (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact Finset.mem_union_right _ (mem_clausePigeons hq)
        · exact Finset.mem_union_left _ (hsub0 h))) hβC
      rw [lit_eval_of_eq_not hforced] at hqe; cases hqe
  · obtain ⟨q, hq, hqs⟩ := List.any_eq_true.mp hsat
    have hqe : q.eval α = true := lit_eval_of_litMatchSat hag hqs
    rcases hall q hq with rfl | hqf
    · dsimp only [Lit.eval] at hqe; exact beq_iff_eq.mp hqe
    · exfalso
      have hσ : σ q.var = some (!q.sign) := beq_iff_eq.mp hqf
      have hqdom := mem_dom_of_litMatchSat hqs
      have hforced := hinv q.var (!q.sign) hσ α hag (hinj.mono (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact hsub0 (Finset.mem_union_right _ hqdom)
        · exact hsub0 h)) hC
      rw [lit_eval_of_eq_not hforced] at hqe; cases hqe

/-- **Conflict lemma:** a clause of an OK formula falsified by a chain-invariant `σ` contradicts any
assignment realizing `ρ`, injective on `pigeons(C) ∪ dom ρ`, and falsifying `C`. -/
theorem false_of_conflict {m : Nat} {ρ : PartialMatching m} {w : Nat} {F : CNF (BVar m)}
    {C E : Clause (BVar m)} {σ : PartialAssign (BVar m)}
    (hF : FormulaOK ρ w F) (hT : (clausePigeons C ∪ ρ.dom).card + w ≤ 2 ^ m)
    (hinv : ChainInv ρ C σ) (hE : E ∈ F) (hfal : E.falsifiedBy σ = true)
    {α : Assignment (BVar m)} (hag : ρ.Agrees α) (hinj : InjOnPigeons α (clausePigeons C ∪ ρ.dom))
    (hC : C.eval α = false) : False := by
  have hfalE := (Clause.falsifiedBy_iff σ E).mp hfal
  rcases hF E hE with ⟨hgood, hw⟩ | hsat
  · have hw' : (clausePigeons E).card ≤ w := hw
    have hcard : ((clausePigeons C ∪ ρ.dom) ∪ clausePigeons E).card ≤ 2 ^ m :=
      Nat.le_trans (Finset.card_union_le _ _) (by omega)
    obtain ⟨β, _, hβag, hβinj, hβC, hEβ⟩ := extend_for_clause hgood (le_refl _) hcard hag hinj hC
    obtain ⟨q, hq, hqe⟩ := (Clause.eval_eq_true_iff E β).mp hEβ
    have hforced := hinv q.var (!q.sign) (hfalE q hq) β hβag (hβinj.mono (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact Finset.mem_union_right _ (mem_clausePigeons hq)
      · exact Finset.mem_union_left _ h)) hβC
    rw [lit_eval_of_eq_not hforced] at hqe; cases hqe
  · obtain ⟨q, hq, hqs⟩ := List.any_eq_true.mp hsat
    have hqe : q.eval α = true := lit_eval_of_litMatchSat hag hqs
    have hqdom := mem_dom_of_litMatchSat hqs
    have hforced := hinv q.var (!q.sign) (hfalE q hq) α hag (hinj.mono (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact Finset.mem_union_right _ hqdom
      · exact h)) hC
    rw [lit_eval_of_eq_not hforced] at hqe; cases hqe

/-- The chain invariant is preserved along any successful `unitPropChain` over an OK formula. -/
theorem chainInv_unitPropChain {m : Nat} {ρ : PartialMatching m} {w : Nat} {F : CNF (BVar m)}
    {C : Clause (BVar m)} (hF : FormulaOK ρ w F)
    (hT : (clausePigeons C ∪ ρ.dom).card + w ≤ 2 ^ m) :
    ∀ {steps : List (Clause (BVar m) × Lit (BVar m))} {σ σ' : PartialAssign (BVar m)},
      ChainInv ρ C σ → unitPropChain F σ steps = some σ' → ChainInv ρ C σ'
  | [], _, _, hσ, h => by
      injection h with heq
      subst heq
      exact hσ
  | (E, u) :: rest, σ, σ', hσ, h => by
      dsimp only [unitPropChain] at h
      cases hok : (memBool E F && isUnitClauseUnder σ E u) with
      | false => rw [hok] at h; cases h
      | true =>
          rw [hok, ite_pos_eq rfl] at h
          simp only [Bool.and_eq_true, isUnitClauseUnder, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hok
          obtain ⟨hEF, huE, hallE⟩ := hok
          cases hru : σ u.var with
          | some bu =>
              rw [hru] at h
              dsimp only at h
              cases hbs : (bu == u.sign) with
              | false => rw [hbs] at h; cases h
              | true =>
                  rw [hbs, ite_pos_eq rfl] at h
                  exact chainInv_unitPropChain hF hT hσ h
          | none =>
              rw [hru] at h
              dsimp only at h
              refine chainInv_unitPropChain hF hT ?_ h
              intro v b hvb
              by_cases hv : v = u.var
              · subst hv
                rw [assignSet_self] at hvb
                injection hvb with hb
                subst hb
                exact forcedBy_of_unit hF hT hσ (memBool_iff.mp hEF) (memBool_iff.mp huE) hallE
              · rw [assignSet_ne _ hv] at hvb
                exact hσ v b hvb

/-- **`RUP` steps preserve the matching invariant:** if `F` is OK for `(ρ, w)` and `F ⊢_1 C` (via a
valid certificate) with `|pigeons(C) ∪ dom ρ| + w ≤ 2 ^ m`, then `C` is `MatchGood`. -/
theorem rup_matchGood {m : Nat} {ρ : PartialMatching m} {w : Nat} {F : CNF (BVar m)}
    {C : Clause (BVar m)} {cert : RUPCert (BVar m)} (hF : FormulaOK ρ w F)
    (hT : (clausePigeons C ∪ ρ.dom).card + w ≤ 2 ^ m) (hv : cert.isValid F C = true) :
    MatchGood ρ C := by
  intro α hag hinj
  cases hCe : C.eval α with
  | true => rfl
  | false =>
      exfalso
      cases cert with
      | taut l =>
          simp only [RUPCert.isValid, Bool.and_eq_true] at hv
          have h1 := lit_eval_false_of_clause_false hCe (memBool_iff.mp hv.1)
          have h2 := lit_eval_false_of_clause_false hCe (memBool_iff.mp hv.2)
          rw [lit_eval_neg, h1] at h2; cases h2
      | chain steps conflict =>
          dsimp only [RUPCert.isValid] at hv
          cases hch : unitPropChain F (assignNegClause C) steps with
          | none => rw [hch] at hv; cases hv
          | some σ' =>
              rw [hch, Bool.and_eq_true] at hv
              have hinv := chainInv_unitPropChain hF hT (chainInv_assignNegClause ρ C) hch
              exact false_of_conflict hF hT hinv (memBool_iff.mp hv.1) hv.2 hag hinj hCe

/-! ## Section 4: `RAT` Steps Preserve the Matching Invariant (Buss–Thapen Theorem 5.3) -/

/-- Hole obtained from `y` by setting bit `i` to `b`. -/
def setHoleBit {m : Nat} (y : Hole m) (i : Fin m) (b : Bool) : Hole m :=
  PNP.BitPigeonholeCPLowerBound.bitDecode m (fun j => if j = i then b else holeBit y j)

/-- Bits of `setHoleBit`. -/
theorem holeBit_setHoleBit {m : Nat} (y : Hole m) (i : Fin m) (b : Bool) (j : Fin m) :
    holeBit (setHoleBit y i b) j = if j = i then b else holeBit y j :=
  PNP.BitPigeonholeCPLowerBound.bitDecode_testBit m _ j

/-- Every literal of `(x ↛ y)` mentions pigeon `x`. -/
theorem bpPigeon_of_mem_notAtHole {m : Nat} {x : Pigeon m} {y : Hole m} {l : Lit (BVar m)}
    (hl : l ∈ notAtHole m x y) : bpPigeon m l.var = x := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
  exact bpPigeon_bpVar m x i

/-- The `BPHP` hole axiom for two distinct pigeons, in either order. -/
theorem exists_bitPHP_axiom {m : Nat} {x x' : Pigeon m} (hne : x ≠ x') (y : Hole m) :
    ∃ H ∈ bitPHPCNF m, ∀ l, l ∈ H ↔ l ∈ notAtHole m x y ∨ l ∈ notAtHole m x' y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨bitPHPClause m x x' y, mem_bitPHPCNF.mpr ⟨x, x', y, hlt, rfl⟩, fun l => ?_⟩
    simp only [bitPHPClause, List.mem_append]
  · refine ⟨bitPHPClause m x' x y, mem_bitPHPCNF.mpr ⟨x', x, y, hgt, rfl⟩, fun l => ?_⟩
    simp only [bitPHPClause, List.mem_append]; exact Or.comm

/-- **`RAT` steps preserve the matching invariant (Buss–Thapen Theorem 5.3, Case 2):** if `F ⊇ BPHP`
is OK for `(ρ, w)` and `C` is `RAT` on pivot `p` with respect to `F`, with
`|pigeons(C) ∪ dom ρ| + 1 + w ≤ 2 ^ m`, then `C` is `MatchGood`. -/
theorem rat_matchGood {m : Nat} {ρ : PartialMatching m} {w : Nat} {F : CNF (BVar m)}
    {C : Clause (BVar m)} {p : Lit (BVar m)} {certs : List (Clause (BVar m) × RUPCert (BVar m))}
    (hF : FormulaOK ρ w F) (hcnf : ∀ D ∈ bitPHPCNF m, D ∈ F)
    (hT : (clausePigeons C ∪ ρ.dom).card + 1 + w ≤ 2 ^ m)
    (hv : RATLine.isValid F (.rat C p certs) = true) : MatchGood ρ C := by
  simp only [RATLine.isValid, Bool.and_eq_true] at hv
  obtain ⟨hpCb, hcerts⟩ := hv
  have hpC : p ∈ C := memBool_iff.mp hpCb
  intro α hag hinj
  cases hCe : C.eval α with
  | true => rfl
  | false =>
      exfalso
      let T0 := clausePigeons C ∪ ρ.dom
      let x := bpPigeon m p.var
      let i := bpBit m p.var
      let y := holeOf m α x
      let y' := setHoleBit y i p.sign
      have hT0c : T0.card + 1 + w ≤ 2 ^ m := hT
      have hxT0 : x ∈ T0 := Finset.mem_union_left _ (mem_clausePigeons hpC)
      have hpf := lit_eval_false_of_clause_false hCe hpC
      have hαp : α p.var = !p.sign := by
        dsimp only [Lit.eval] at hpf
        cases h : α p.var <;> cases hs : p.sign <;> rw [h, hs] at hpf <;> first | rfl | cases hpf
      have hyi : holeBit y i = !p.sign := by
        rw [← hαp, assign_eq_holeBit α p.var]
      have hy'i : holeBit y' i = p.sign := by
        dsimp only [y']; rw [holeBit_setHoleBit, ite_pos_eq rfl]
      have hy'j : ∀ j, j ≠ i → holeBit y' j = holeBit y j := fun j hj => by
        dsimp only [y']; rw [holeBit_setHoleBit, ite_neg_eq hj]
      have hyy' : y ≠ y' := fun h => by
        have := hy'i; rw [← h, hyi] at this; cases hs : p.sign <;> rw [hs] at this <;> cases this
      -- Choose the second pigeon `x'` and the assignment `α'`.
      have hchoose : ∃ (x' : Pigeon m) (α' : Assignment (BVar m)), x' ≠ x ∧
          (∀ v, bpPigeon m v ∈ T0 → α' v = α v) ∧ holeOf m α' x' = y' ∧
          InjOnPigeons α' (insert x' T0) := by
        by_cases hex : ∃ x' ∈ T0, holeOf m α x' = y'
        · obtain ⟨x', hx', hx'y⟩ := hex
          refine ⟨x', α, fun h => hyy' (by rw [← hx'y, h]), fun _ _ => rfl, hx'y, ?_⟩
          rw [Finset.insert_eq_of_mem hx']; exact hinj
        · have hlt : T0.card < (Finset.univ : Finset (Pigeon m)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨x', _, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          refine ⟨x', setPigeon α x' y', fun h => hx' (h ▸ hxT0), fun v hv => ?_,
            holeOf_setPigeon_self α x' y', ?_⟩
          · exact setPigeon_of_ne α y' (x := x') (v := v) (fun h => hx' (h ▸ hv))
          · intro a ha b hb hab
            have hne : ∀ c ∈ T0, c ≠ x' := fun c hc h => hx' (h ▸ hc)
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · rcases Finset.mem_insert.mp hb with rfl | hb'
              · rfl
              · rw [holeOf_setPigeon_self, holeOf_setPigeon_ne α y' (hne b hb')] at hab
                exact absurd ⟨b, hb', hab.symm⟩ hex
            · rcases Finset.mem_insert.mp hb with rfl | hb'
              · rw [holeOf_setPigeon_self, holeOf_setPigeon_ne α y' (hne a ha')] at hab
                exact absurd ⟨a, ha', hab⟩ hex
              · rw [holeOf_setPigeon_ne α y' (hne a ha'), holeOf_setPigeon_ne α y' (hne b hb')] at hab
                exact hinj a ha' b hb' hab
      obtain ⟨x', α', hx'x, hα'eq, hα'x', hα'inj⟩ := hchoose
      obtain ⟨H, hHcnf, hHmem⟩ := exists_bitPHP_axiom (Ne.symm hx'x) y'
      have hHF : H ∈ F := hcnf H hHcnf
      have hpnegH : p.neg ∈ H := by
        refine (hHmem _).mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩))
        dsimp only [holeLit, Lit.neg]
        rw [hy'i, bpVar_bpPigeon_bpBit]
      have hHfilt : H ∈ F.filter (fun D => memBool p.neg D) :=
        List.mem_filter.mpr ⟨hHF, memBool_iff.mpr hpnegH⟩
      obtain ⟨⟨D, cert⟩, _, hpair⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcerts H hHfilt)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
      obtain ⟨hDH, hcert⟩ := hpair
      subst hDH
      let C' := C ++ D.filter (fun l => decide (l ≠ p.neg))
      have hC'pig : clausePigeons C' ∪ ρ.dom ⊆ insert x' T0 := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨l, hl, rfl⟩ := exists_lit_of_mem_clausePigeons hz
          rcases List.mem_append.mp hl with hlC | hlD
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_clausePigeons hlC))
          · rcases (hHmem l).mp (List.mem_filter.mp hlD).1 with h | h
            · rw [bpPigeon_of_mem_notAtHole h]; exact Finset.mem_insert_of_mem hxT0
            · rw [bpPigeon_of_mem_notAtHole h]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
      have hT' : (clausePigeons C' ∪ ρ.dom).card + w ≤ 2 ^ m := by
        have h1 := Finset.card_le_card hC'pig
        have h2 := Finset.card_insert_le x' T0
        omega
      have hgood := rup_matchGood hF hT' hcert
      have hdom : ρ.dom ⊆ T0 := Finset.subset_union_right
      have hα'ag : ρ.Agrees α' := PartialMatching.agrees_of_eq_on hag T0 hdom hα'eq
      have hC'true := hgood α' hα'ag (hα'inj.mono hC'pig)
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff C' α').mp hC'true
      rcases List.mem_append.mp hl with hlC | hlD
      · have hCα' : C.eval α' = false := by
          rw [eval_congr_pigeons (β := α) (fun v hv => hα'eq v (Finset.mem_union_left _ hv))]
          exact hCe
        rw [lit_eval_false_of_clause_false hCα' hlC] at hle; cases hle
      · obtain ⟨hlH, hlne⟩ := List.mem_filter.mp hlD
        have hlne' : l ≠ p.neg := of_decide_eq_true hlne
        rcases (hHmem l).mp hlH with h | h
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
          by_cases hji : j = i
          · subst hji
            apply hlne'
            dsimp only [holeLit, Lit.neg]
            rw [hy'i, bpVar_bpPigeon_bpBit]
          · have hval : α' (bpVar m x j) = holeBit y j := by
              rw [hα'eq _ (by rw [bpPigeon_bpVar]; exact hxT0)]
              exact (holeBit_holeOf m α x j).symm
            dsimp only [holeLit, Lit.eval] at hle
            rw [hval, hy'j j hji] at hle
            revert hle; cases holeBit y j <;> decide
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
          have hval : α' (bpVar m x' j) = holeBit y' j := by
            rw [← hα'x']; exact (holeBit_holeOf m α' x' j).symm
          dsimp only [holeLit, Lit.eval] at hle
          rw [hval] at hle
          revert hle; cases holeBit y' j <;> decide

/-! ## Section 5: Pigeon-Width Lower Bound Under a Partial Matching -/

/-- With `m ≥ 1`, the clause `(x ↛ y) ∨ (x' ↛ y)` mentions pigeon `x`. -/
theorem mem_clausePigeons_bitPHPClause_left {m : Nat} (hm : 1 ≤ m) (x x' : Pigeon m) (y : Hole m) :
    x ∈ clausePigeons (bitPHPClause m x x' y) := by
  have h := mem_clausePigeons (C := bitPHPClause m x x' y) (l := holeLit m x y ⟨0, hm⟩)
    (List.mem_append_left _ (List.mem_map.mpr ⟨⟨0, hm⟩, List.mem_finRange _, rfl⟩))
  rwa [show bpPigeon m (holeLit m x y ⟨0, hm⟩).var = x from bpPigeon_bpVar m x _] at h

/-- With `m ≥ 1`, the clause `(x ↛ y) ∨ (x' ↛ y)` mentions pigeon `x'`. -/
theorem mem_clausePigeons_bitPHPClause_right {m : Nat} (hm : 1 ≤ m) (x x' : Pigeon m) (y : Hole m) :
    x' ∈ clausePigeons (bitPHPClause m x x' y) := by
  have h := mem_clausePigeons (C := bitPHPClause m x x' y) (l := holeLit m x' y ⟨0, hm⟩)
    (List.mem_append_right _ (List.mem_map.mpr ⟨⟨0, hm⟩, List.mem_finRange _, rfl⟩))
  rwa [show bpPigeon m (holeLit m x' y ⟨0, hm⟩).var = x' from bpPigeon_bpVar m x' _] at h

/-- A pigeon outside hole `y` satisfies `(x ↛ y)`. -/
theorem notAtHole_eval_true_of_ne {m : Nat} {α : Assignment (BVar m)} {x : Pigeon m} {y : Hole m}
    (h : holeOf m α x ≠ y) : (notAtHole m x y).eval α = true := by
  cases hev : (notAtHole m x y).eval α with
  | true => rfl
  | false => exact absurd ((notAtHole_eval_false_iff m α x y).mp hev) h

/-- **Initial clauses:** every `BPHP` axiom is `MatchGood` of pigeon-width `≤ 2`. -/
theorem formulaOK_bitPHPCNF {m : Nat} (ρ : PartialMatching m) {w : Nat} (hw : 2 ≤ w) (hm : 1 ≤ m) :
    FormulaOK ρ w (bitPHPCNF m) := by
  intro D hD
  obtain ⟨x, x', y, hlt, rfl⟩ := mem_bitPHPCNF.mp hD
  left
  have hpig : clausePigeons (bitPHPClause m x x' y) ⊆ {x, x'} := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := exists_lit_of_mem_clausePigeons hz
    rcases List.mem_append.mp hl with h | h
    · rw [bpPigeon_of_mem_notAtHole h]; exact Finset.mem_insert_self _ _
    · rw [bpPigeon_of_mem_notAtHole h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc2 : ({x, x'} : Finset (Pigeon m)).card ≤ 2 :=
    Nat.le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_singleton])
  refine ⟨?_, Nat.le_trans (Finset.card_le_card hpig) (Nat.le_trans hc2 hw)⟩
  intro α _ hinj
  have hx := Finset.mem_union_left ρ.dom (mem_clausePigeons_bitPHPClause_left hm x x' y)
  have hx' := Finset.mem_union_left ρ.dom (mem_clausePigeons_bitPHPClause_right hm x x' y)
  have hne : holeOf m α x ≠ holeOf m α x' := fun h => (ne_of_lt hlt) (hinj x hx x' hx' h)
  dsimp only [bitPHPClause]
  by_cases hxy : holeOf m α x = y
  · obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ α).mp
      (notAtHole_eval_true_of_ne (x := x') (fun h => hne (hxy.trans h.symm)))
    exact (Clause.eval_eq_true_iff _ α).mpr ⟨l, List.mem_append_right _ hl, hle⟩
  · obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ α).mp (notAtHole_eval_true_of_ne hxy)
    exact (Clause.eval_eq_true_iff _ α).mpr ⟨l, List.mem_append_left _ hl, hle⟩

/-- Appending an OK clause keeps a formula OK. -/
theorem formulaOK_append {m : Nat} {ρ : PartialMatching m} {w : Nat} {F : CNF (BVar m)}
    {C : Clause (BVar m)} (hF : FormulaOK ρ w F)
    (hC : (MatchGood ρ C ∧ pigeonWidth C ≤ w) ∨ matchSat ρ C = true) : FormulaOK ρ w (F ++ [C]) := by
  intro D hD
  rcases List.mem_append.mp hD with h | h
  · exact hF D h
  · obtain rfl := List.mem_singleton.mp h; exact hC

/-- **Line-by-line invariant for `RAT⁻` derivations from `BPHP`:** if every derived clause has
pigeon-width `≤ w` or is satisfied by `ρ`, and `2w + |dom ρ| + 1 ≤ 2 ^ m`, then every derived
clause is `MatchGood` (or satisfied by `ρ`). -/
theorem ratLines_matchGood {m : Nat} {ρ : PartialMatching m} {w : Nat}
    (hT : 2 * w + ρ.dom.card + 1 ≤ 2 ^ m) :
    ∀ (ls : List (RATLine (BVar m))) (F : CNF (BVar m)), FormulaOK ρ w F →
      (∀ D ∈ bitPHPCNF m, D ∈ F) → ratLinesValid F ls = true →
      (∀ l ∈ ls, pigeonWidth l.clause ≤ w ∨ matchSat ρ l.clause = true) →
      ∀ l ∈ ls, (MatchGood ρ l.clause ∧ pigeonWidth l.clause ≤ w) ∨ matchSat ρ l.clause = true
  | [], _, _, _, _, _, l, hl => by cases hl
  | l :: ls, F, hF, hcnf, hv, hnar, l', hl' => by
      simp only [ratLinesValid, Bool.and_eq_true] at hv
      have hl : (MatchGood ρ l.clause ∧ pigeonWidth l.clause ≤ w) ∨ matchSat ρ l.clause = true := by
        rcases hnar l List.mem_cons_self with hw | hs
        · by_cases hs : matchSat ρ l.clause = true
          · exact Or.inr hs
          · left
            refine ⟨?_, hw⟩
            have hw' : (clausePigeons l.clause).card ≤ w := hw
            have hcard := Finset.card_union_le (clausePigeons l.clause) ρ.dom
            cases l with
            | rup C cert => exact rup_matchGood hF (by dsimp only [RATLine.clause] at *; omega) hv.1
            | rat C p certs =>
                exact rat_matchGood hF hcnf (by dsimp only [RATLine.clause] at *; omega) hv.1
        · exact Or.inr hs
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl
      · exact ratLines_matchGood hT ls (F ++ [l.clause]) (formulaOK_append hF hl)
          (fun D hD => List.mem_append_left _ (hcnf D hD)) hv.2
          (fun l'' h => hnar l'' (List.mem_cons_of_mem _ h)) l' hl'

/-- `2 * w + |dom ρ| + 1 ≤ 2 ^ m` with `w ≥ 2` forces `m ≥ 1`. -/
private theorem one_le_m_of_bound {m w r : Nat} (hw : 2 ≤ w) (hT : 2 * w + r + 1 ≤ 2 ^ m) :
    1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; rw [Nat.pow_zero] at hT; omega
  · exact h

/-- **Pigeon-width theorem under a partial matching (Buss–Thapen Theorem 5.3, `RAT⁻` case):**
for every partial matching `ρ` and `w ≥ 2` with `2w + |dom ρ| + 1 ≤ 2 ^ m`, every `RAT⁻` refutation
of `bitPHPCNF m` contains a clause of pigeon-width `> w` that is not satisfied by `ρ`. -/
theorem ratProof_bitPHP_has_wide_unmatched_clause {m : Nat} (ρ : PartialMatching m) {w : Nat}
    (hw : 2 ≤ w) (hT : 2 * w + ρ.dom.card + 1 ≤ 2 ^ m) (π : RATProof (bitPHPCNF m)) :
    ∃ l ∈ π.lines, w < pigeonWidth l.clause ∧ matchSat ρ l.clause = false := by
  have hm := one_le_m_of_bound hw hT
  by_contra hcon
  have hnar : ∀ l ∈ π.lines, pigeonWidth l.clause ≤ w ∨ matchSat ρ l.clause = true := by
    intro l hl
    by_cases h : w < pigeonWidth l.clause
    · right
      cases hb : matchSat ρ l.clause with
      | true => rfl
      | false => exact absurd ⟨l, hl, h, hb⟩ hcon
    · left; omega
  have hall := ratLines_matchGood hT π.lines (bitPHPCNF m) (formulaOK_bitPHPCNF ρ hw hm)
    (fun _ h => h) π.valid hnar
  have hlast := hall _ (List.getLast_mem π.nonempty)
  rw [π.last_nil] at hlast
  rcases hlast with ⟨hg, _⟩ | hs
  · exact not_matchGood_nil ρ hg
  · cases hs

/-- **Pigeon-width lower bound for `RAT⁻` on `BPHP`:** if `w ≥ 2` and `2w + 1 ≤ 2 ^ m`, every `RAT⁻`
refutation of `bitPHPCNF m` contains a clause mentioning more than `w` pigeons. -/
theorem ratProof_bitPHP_pigeonWidth_lb {m w : Nat} (hw : 2 ≤ w) (hT : 2 * w + 1 ≤ 2 ^ m)
    (π : RATProof (bitPHPCNF m)) : ∃ l ∈ π.lines, w < pigeonWidth l.clause := by
  have hT' : 2 * w + (PartialMatching.empty m).dom.card + 1 ≤ 2 ^ m := by
    rw [PartialMatching.dom_empty, Finset.card_empty]; omega
  obtain ⟨l, hl, hwl, _⟩ := ratProof_bitPHP_has_wide_unmatched_clause _ hw hT' π
  exact ⟨l, hl, hwl⟩

/-! ## Section 6: Greedy Partial Matchings Satisfying All Wide Clauses -/

/-- Placing pigeon `x` into hole `y` satisfies literal `l`. -/
def pairSatLit {m : Nat} (x : Pigeon m) (y : Hole m) (l : Lit (BVar m)) : Bool :=
  decide (bpPigeon m l.var = x) && (holeBit y (bpBit m l.var) == l.sign)

/-- Placing pigeon `x` into hole `y` satisfies clause `C`. -/
def pairSat {m : Nat} (x : Pigeon m) (y : Hole m) (C : Clause (BVar m)) : Bool :=
  C.any (pairSatLit x y)

/-- Holes used by a partial matching. -/
def PartialMatching.range {m : Nat} (ρ : PartialMatching m) : Finset (Hole m) :=
  Finset.univ.filter (fun y => ∃ x, ρ.map x = some y)

/-- A partial matching uses at most as many holes as it matches pigeons. -/
theorem PartialMatching.range_card_le {m : Nat} (ρ : PartialMatching m) :
    ρ.range.card ≤ ρ.dom.card := by
  let y0 : Hole m := ⟨0, Nat.two_pow_pos m⟩
  have hsub : ρ.range ⊆ ρ.dom.image (fun x => (ρ.map x).getD y0) := by
    intro y hy
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨x, PartialMatching.mem_dom.mpr ⟨y, hx⟩, by rw [hx]; rfl⟩
  exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Extend a partial matching by `x ↦ y` for a free hole `y`. -/
def PartialMatching.extend {m : Nat} (ρ : PartialMatching m) (x : Pigeon m) (y : Hole m)
    (hy : y ∉ ρ.range) : PartialMatching m where
  map := fun x' => if x' = x then some y else ρ.map x'
  inj := by
    intro a b z ha hb
    have hfree : ∀ c, ρ.map c ≠ some y := fun c hc =>
      hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc⟩)
    by_cases hax : a = x
    · by_cases hbx : b = x
      · rw [hax, hbx]
      · rw [ite_pos_eq hax] at ha
        rw [ite_neg_eq hbx] at hb
        injection ha with hyz
        subst hyz
        exact absurd hb (hfree b)
    · by_cases hbx : b = x
      · rw [ite_neg_eq hax] at ha
        rw [ite_pos_eq hbx] at hb
        injection hb with hyz
        subst hyz
        exact absurd ha (hfree a)
      · rw [ite_neg_eq hax] at ha
        rw [ite_neg_eq hbx] at hb
        exact ρ.inj a b z ha hb

/-- Domain of an extension by a fresh pigeon. -/
theorem PartialMatching.dom_extend {m : Nat} (ρ : PartialMatching m) {x : Pigeon m} {y : Hole m}
    (hy : y ∉ ρ.range) : (ρ.extend x y hy).dom = insert x ρ.dom := by
  ext z
  rw [PartialMatching.mem_dom, Finset.mem_insert, PartialMatching.mem_dom]
  dsimp only [PartialMatching.extend]
  by_cases hz : z = x
  · rw [ite_pos_eq hz]; exact ⟨fun _ => Or.inl hz, fun _ => ⟨y, rfl⟩⟩
  · rw [ite_neg_eq hz]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hz⟩

/-- Literal satisfaction after extending by a fresh pigeon `x`. -/
theorem litMatchSat_extend {m : Nat} (ρ : PartialMatching m) {x : Pigeon m} {y : Hole m}
    (hy : y ∉ ρ.range) (hx : x ∉ ρ.dom) (l : Lit (BVar m)) :
    litMatchSat (ρ.extend x y hy) l = (litMatchSat ρ l || pairSatLit x y l) := by
  dsimp only [litMatchSat, pairSatLit, PartialMatching.extend]
  by_cases hl : bpPigeon m l.var = x
  · rw [ite_pos_eq hl, hl]
    have hnone : ρ.map x = none := by
      cases h : ρ.map x with
      | none => rfl
      | some y' => exact absurd (PartialMatching.mem_dom.mpr ⟨y', h⟩) hx
    rw [hnone, decide_eq_true rfl, Bool.true_and, Bool.false_or]
  · rw [ite_neg_eq hl, decide_eq_false hl, Bool.false_and, Bool.or_false]

/-- Clause satisfaction after extending by a fresh pigeon `x`. -/
theorem matchSat_extend {m : Nat} (ρ : PartialMatching m) {x : Pigeon m} {y : Hole m}
    (hy : y ∉ ρ.range) (hx : x ∉ ρ.dom) (C : Clause (BVar m)) :
    matchSat (ρ.extend x y hy) C = (matchSat ρ C || pairSat x y C) := by
  dsimp only [matchSat, pairSat]
  induction C with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.any_cons, litMatchSat_extend ρ hy hx l, ih]
      cases litMatchSat ρ l <;> cases pairSatLit x y l <;> cases ls.any (litMatchSat ρ) <;>
        cases ls.any (pairSatLit x y) <;> rfl

/-- Half of all holes have bit `i` equal to `b`. -/
theorem card_holes_with_bit {m : Nat} (i : Fin m) (b : Bool) :
    2 * (Finset.univ.filter (fun y : Hole m => holeBit y i = b)).card = 2 ^ m := by
  have hpow : 2 ^ i.val < 2 ^ m := Nat.pow_lt_pow_right (by decide) i.isLt
  let f : Hole m → Hole m := fun y => ⟨y.val ^^^ 2 ^ i.val, Nat.xor_lt_two_pow y.isLt hpow⟩
  have hf : ∀ y, holeBit (f y) i = !holeBit y i := by
    intro y
    dsimp only [holeBit, f]
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases Nat.testBit y.val i.val <;> rfl
  have hff : ∀ y, f (f y) = y := by
    intro y; apply Fin.ext; dsimp only [f]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hcard : ∀ c : Bool, (Finset.univ.filter (fun y : Hole m => holeBit y i = c)).card =
      (Finset.univ.filter (fun y : Hole m => holeBit y i = !c)).card := by
    intro c
    refine Finset.card_bij' (fun y _ => f y) (fun y _ => f y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hf, hy]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hf, hy, Bool.not_not]
    · intro y _; exact hff y
    · intro y _; exact hff y
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Hole m))) (fun y : Hole m => holeBit y i = b)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hneg : (Finset.univ.filter (fun y : Hole m => ¬ holeBit y i = b)) =
      (Finset.univ.filter (fun y : Hole m => holeBit y i = !b)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases holeBit y i <;> cases b <;> decide
  rw [hneg, ← hcard b] at hsplit
  omega

/-- Free pigeon-hole pairs of a partial matching. -/
def PartialMatching.freePairs {m : Nat} (ρ : PartialMatching m) : Finset (Pigeon m × Hole m) :=
  (Finset.univ.filter (fun x => x ∉ ρ.dom)) ×ˢ (Finset.univ.filter (fun y => y ∉ ρ.range))

/-- There are at most `(2 ^ m + 1) * 2 ^ m` free pairs. -/
theorem PartialMatching.card_freePairs_le {m : Nat} (ρ : PartialMatching m) :
    ρ.freePairs.card ≤ (2 ^ m + 1) * 2 ^ m := by
  dsimp only [PartialMatching.freePairs]
  rw [Finset.card_product]
  refine Nat.mul_le_mul ?_ ?_
  · exact Nat.le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
  · exact Nat.le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])

/-- **Counting satisfying pairs:** a wide clause not satisfied by `ρ` (`|dom ρ| = k ≤ t`,
`2 ^ m = 16 t`) is satisfied by at least `(6t + 1 - k) * (8t - k)` free pigeon-hole pairs. -/
theorem card_satPairs_ge {m t k : Nat} (ht : 2 ^ m = 16 * t) (ρ : PartialMatching m)
    (hρ : ρ.dom.card = k) (C : Clause (BVar m)) (hC : 6 * t < pigeonWidth C) :
    (6 * t + 1 - k) * (8 * t - k) ≤ (ρ.freePairs.filter (fun a => pairSat a.1 a.2 C)).card := by
  subst hρ
  let P := clausePigeons C \ ρ.dom
  have hP : 6 * t + 1 - ρ.dom.card ≤ P.card := by
    have h1 : (clausePigeons C).card - ρ.dom.card ≤ (clausePigeons C \ ρ.dom).card :=
      Finset.le_card_sdiff ρ.dom (clausePigeons C)
    have h2 : 6 * t < (clausePigeons C).card := hC
    change 6 * t + 1 - ρ.dom.card ≤ (clausePigeons C \ ρ.dom).card
    omega
  let S : Pigeon m → Finset (Hole m) :=
    fun x => Finset.univ.filter (fun y => y ∉ ρ.range ∧ pairSat x y C = true)
  have hS : ∀ x ∈ P, 8 * t - ρ.dom.card ≤ (S x).card := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := exists_lit_of_mem_clausePigeons (Finset.mem_sdiff.mp hx).1
    let Bq := Finset.univ.filter (fun y : Hole m => holeBit y (bpBit m q.var) = q.sign)
    have hBq : Bq.card = 8 * t := by
      have h := card_holes_with_bit (m := m) (bpBit m q.var) q.sign
      change 2 * Bq.card = 2 ^ m at h
      omega
    have hsub : Bq \ ρ.range ⊆ S x := by
      intro y hy
      obtain ⟨hyB, hyr⟩ := Finset.mem_sdiff.mp hy
      have hbit := (Finset.mem_filter.mp hyB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyr, List.any_eq_true.mpr ⟨q, hq, ?_⟩⟩
      dsimp only [pairSatLit]
      rw [decide_eq_true hqx, hbit, beq_self_eq_true, Bool.true_and]
    have h1 := Finset.le_card_sdiff ρ.range Bq
    have h2 := ρ.range_card_le
    have h3 := Finset.card_le_card hsub
    omega
  let B := P.biUnion (fun x => (S x).image (fun y => (x, y)))
  have hBcard : B.card = ∑ x ∈ P, (S x).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
    · intro x _ x' _ hne
      refine Finset.disjoint_left.mpr fun a ha ha' => ?_
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp ha'
      exact hne (congrArg Prod.fst hy').symm
  have hsum : P.card * (8 * t - ρ.dom.card) ≤ ∑ x ∈ P, (S x).card := by
    have := Finset.sum_le_sum (s := P) (f := fun _ => 8 * t - ρ.dom.card) (g := fun x => (S x).card) hS
    rwa [Finset.sum_const_nat (fun _ _ => rfl)] at this
  have hBsub : B ⊆ ρ.freePairs.filter (fun a => pairSat a.1 a.2 C) := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hax
    obtain ⟨_, hyr, hsat⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsat⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyr⟩
  calc (6 * t + 1 - ρ.dom.card) * (8 * t - ρ.dom.card) ≤ P.card * (8 * t - ρ.dom.card) :=
        Nat.mul_le_mul_right _ hP
    _ ≤ B.card := by rw [hBcard]; exact hsum
    _ ≤ _ := Finset.card_le_card hBsub

/-- **Greedy step:** for `|dom ρ| = k < t` (`2 ^ m = 16 t`) and a set `R` of wide clauses not
satisfied by `ρ`, some free pair `(x, y)` satisfies at least `1/8` of `R`. -/
theorem greedy_matching_step {m t k : Nat} (ht : 2 ^ m = 16 * t) (hk : k < t)
    (ρ : PartialMatching m) (hρ : ρ.dom.card = k) (R : Finset (Clause (BVar m)))
    (hR : ∀ C ∈ R, 6 * t < pigeonWidth C ∧ matchSat ρ C = false) :
    ∃ (x : Pigeon m) (y : Hole m) (hy : y ∉ ρ.range), x ∉ ρ.dom ∧
      8 * (R.filter (fun C => matchSat (ρ.extend x y hy) C = false)).card ≤ 7 * R.card := by
  let A := ρ.freePairs
  let g : Pigeon m × Hole m → Nat := fun a => (R.filter (fun C => pairSat a.1 a.2 C = true)).card
  let c := (6 * t + 1 - k) * (8 * t - k)
  -- Double counting.
  have hdc : ∑ a ∈ A, g a = ∑ C ∈ R, (A.filter (fun a => pairSat a.1 a.2 C = true)).card := by
    simp only [g, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge : R.card * c ≤ ∑ a ∈ A, g a := by
    rw [hdc]
    have := Finset.sum_le_sum (s := R) (f := fun _ => c)
      (g := fun C => (A.filter (fun a => pairSat a.1 a.2 C = true)).card)
      (fun C hC => card_satPairs_ge ht ρ hρ C (hR C hC).1)
    rwa [Finset.sum_const_nat (fun _ _ => rfl)] at this
  -- `A` is nonempty.
  have hA : A.Nonempty := by
    have hxlt : ρ.dom.card < (Finset.univ : Finset (Pigeon m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hxlt
    have hylt : ρ.range.card < (Finset.univ : Finset (Hole m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; have := ρ.range_card_le; omega
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hylt
    exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
  -- Averaging.
  have hc8 : (16 * t + 1) * (16 * t) ≤ 8 * c := by
    have h1 : 5 * t + 2 ≤ 6 * t + 1 - k := by omega
    have h2 : 7 * t + 1 ≤ 8 * t - k := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (16 * t + 1) * (16 * t) ≤ 8 * ((5 * t + 2) * (7 * t + 1)) := by nlinarith
    exact Nat.le_trans h4 (Nat.mul_le_mul_left 8 h3)
  have hex : ∃ a ∈ A, R.card ≤ 8 * g a := by
    by_contra hno
    have hlt : ∀ a ∈ A, 8 * g a < R.card := fun a ha => by
      by_contra h; exact hno ⟨a, ha, Nat.le_of_not_lt h⟩
    have hs := Finset.sum_lt_sum_of_nonempty hA hlt
    rw [Finset.sum_const_nat (fun _ _ => rfl), ← Finset.mul_sum] at hs
    have hAc : A.card ≤ (16 * t + 1) * (16 * t) := by
      have := ρ.card_freePairs_le; rw [ht] at this; exact this
    have e1 : 8 * (R.card * c) ≤ 8 * ∑ a ∈ A, g a := Nat.mul_le_mul_left 8 hsum_ge
    have e2 : A.card * R.card ≤ (16 * t + 1) * (16 * t) * R.card := Nat.mul_le_mul_right _ hAc
    have e3 : (16 * t + 1) * (16 * t) * R.card ≤ 8 * c * R.card := Nat.mul_le_mul_right _ hc8
    have e4 : 8 * c * R.card = 8 * (R.card * c) := by ring
    omega
  obtain ⟨⟨x, y⟩, ha, hga⟩ := hex
  obtain ⟨hxA, hyA⟩ := Finset.mem_product.mp ha
  have hx : x ∉ ρ.dom := (Finset.mem_filter.mp hxA).2
  have hy : y ∉ ρ.range := (Finset.mem_filter.mp hyA).2
  refine ⟨x, y, hy, hx, ?_⟩
  have hfeq : R.filter (fun C => matchSat (ρ.extend x y hy) C = false) =
      R.filter (fun C => ¬ (pairSat x y C = true)) := by
    refine Finset.filter_congr fun C hC => ?_
    rw [matchSat_extend ρ hy hx, (hR C hC).2, Bool.false_or]
    cases pairSat x y C <;> decide
  rw [hfeq]
  have hsplit : (R.filter (fun C => pairSat x y C = true)).card +
      (R.filter (fun C => ¬ (pairSat x y C = true))).card = R.card :=
    Finset.card_filter_add_card_filter_not _
  change R.card ≤ 8 * (R.filter (fun C => pairSat x y C = true)).card at hga
  omega

/-- **Greedy matching (deterministic substitute for Buss–Thapen's random restriction):** with
`2 ^ m = 16 t`, for every `k ≤ t` there is a partial matching of size `k` leaving at most
`|L| * (7/8) ^ k` of the wide clauses `L` unsatisfied. -/
theorem exists_matching_greedy {m t : Nat} (ht : 2 ^ m = 16 * t) (L : Finset (Clause (BVar m)))
    (hL : ∀ C ∈ L, 6 * t < pigeonWidth C) :
    ∀ k, k ≤ t → ∃ ρ : PartialMatching m, ρ.dom.card = k ∧
      (L.filter (fun C => matchSat ρ C = false)).card * 8 ^ k ≤ L.card * 7 ^ k
  | 0, _ => ⟨PartialMatching.empty m, by rw [PartialMatching.dom_empty, Finset.card_empty],
      by rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]; exact Finset.card_filter_le _ _⟩
  | k + 1, hk => by
      obtain ⟨ρ, hρ, hbound⟩ := exists_matching_greedy ht L hL k (by omega)
      let R := L.filter (fun C => matchSat ρ C = false)
      have hR : ∀ C ∈ R, 6 * t < pigeonWidth C ∧ matchSat ρ C = false := fun C hC =>
        ⟨hL C (Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2⟩
      obtain ⟨x, y, hy, hx, hstep⟩ := greedy_matching_step ht (by omega) ρ hρ R hR
      refine ⟨ρ.extend x y hy, ?_, ?_⟩
      · rw [PartialMatching.dom_extend, Finset.card_insert_of_notMem hx, hρ]
      · have hsub : L.filter (fun C => matchSat (ρ.extend x y hy) C = false) =
            R.filter (fun C => matchSat (ρ.extend x y hy) C = false) := by
          ext C
          simp only [R, Finset.mem_filter]
          constructor
          · rintro ⟨hCL, hC⟩
            refine ⟨⟨hCL, ?_⟩, hC⟩
            rw [matchSat_extend ρ hy hx] at hC
            cases h : matchSat ρ C
            · rfl
            · rw [h, Bool.true_or] at hC; cases hC
          · rintro ⟨⟨hCL, _⟩, hC⟩; exact ⟨hCL, hC⟩
        rw [hsub, Nat.pow_succ, Nat.pow_succ]
        calc (R.filter (fun C => matchSat (ρ.extend x y hy) C = false)).card * (8 ^ k * 8)
            = 8 * (R.filter (fun C => matchSat (ρ.extend x y hy) C = false)).card * 8 ^ k := by
              ring
          _ ≤ 7 * R.card * 8 ^ k := Nat.mul_le_mul_right _ hstep
          _ = 7 * (R.card * 8 ^ k) := by ring
          _ ≤ 7 * (L.card * 7 ^ k) := Nat.mul_le_mul_left 7 hbound
          _ = L.card * (7 ^ k * 7) := by ring

/-- If fewer than `(8/7) ^ t` wide clauses are given (`2 ^ m = 16 t`), a partial matching of size `t`
satisfies all of them. -/
theorem exists_matching_satisfying_wide {m t : Nat} (ht : 2 ^ m = 16 * t)
    (L : Finset (Clause (BVar m))) (hL : ∀ C ∈ L, 6 * t < pigeonWidth C)
    (hcount : L.card * 7 ^ t < 8 ^ t) :
    ∃ ρ : PartialMatching m, ρ.dom.card = t ∧ ∀ C ∈ L, matchSat ρ C = true := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_matching_greedy ht L hL t (le_refl t)
  refine ⟨ρ, hρ, fun C hC => ?_⟩
  have hzero : (L.filter (fun C => matchSat ρ C = false)).card = 0 := by
    by_contra hne
    have h1 : 1 ≤ (L.filter (fun C => matchSat ρ C = false)).card := Nat.pos_of_ne_zero hne
    have h2 : 8 ^ t ≤ (L.filter (fun C => matchSat ρ C = false)).card * 8 ^ t := by
      calc 8 ^ t = 1 * 8 ^ t := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  cases h : matchSat ρ C
  · exact absurd h (hzero hC)
  · rfl

/-! ## Section 7: The Exponential `RAT⁻` Lower Bound (Buss–Thapen Theorem 5.4) -/

/-- Wide clauses (pigeon-width `> w`) of a `RAT⁻` refutation, as a list. -/
def wideClauses {m : Nat} (w : Nat) (π : RATProof (bitPHPCNF m)) : List (Clause (BVar m)) :=
  (π.lines.map RATLine.clause).filter (fun C => decide (w < pigeonWidth C))

/-- The number of wide clauses is at most the proof size. -/
theorem wideClauses_length_le_size {m : Nat} (w : Nat) (π : RATProof (bitPHPCNF m)) :
    (wideClauses w π).length ≤ π.size := by
  dsimp only [wideClauses]
  calc ((π.lines.map RATLine.clause).filter _).length ≤ (π.lines.map RATLine.clause).length :=
        List.length_filter_le _ _
    _ = π.lines.length := List.length_map _
    _ ≤ π.size := ratLines_len_le_size π.lines

/-- For `m ≥ 4`, `2 ^ m = 16 * (2 ^ m / 16)` and `2 ^ m / 16 ≥ 1`. -/
theorem two_pow_eq_sixteen_mul {m : Nat} (hm : 4 ≤ m) :
    2 ^ m = 16 * (2 ^ m / 16) ∧ 1 ≤ 2 ^ m / 16 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add, show (2 : Nat) ^ 4 = 16 from rfl, Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨rfl, Nat.one_le_two_pow⟩

/-- **Wide-clause count (Buss–Thapen Theorem 5.4, deterministic form):** for `m ≥ 4` and
`t = 2 ^ m / 16`, every `RAT⁻` refutation of `bitPHPCNF m` contains at least `(8/7) ^ t` clauses of
pigeon-width `> 6t` (stated as `8 ^ t ≤ count * 7 ^ t`). -/
theorem bitPHPCNF_ratNoDel_wide_clause_count {m : Nat} (hm : 4 ≤ m) (π : RATProof (bitPHPCNF m)) :
    8 ^ (2 ^ m / 16) ≤ (wideClauses (6 * (2 ^ m / 16)) π).length * 7 ^ (2 ^ m / 16) := by
  obtain ⟨ht, ht1⟩ := two_pow_eq_sixteen_mul hm
  generalize hT : 2 ^ m / 16 = t at ht ht1 ⊢
  by_contra hcon
  have hlt : (wideClauses (6 * t) π).length * 7 ^ t < 8 ^ t := Nat.lt_of_not_le hcon
  let L := (wideClauses (6 * t) π).toFinset
  have hL : ∀ C ∈ L, 6 * t < pigeonWidth C := fun C hC =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hC)).2
  have hLc : L.card * 7 ^ t < 8 ^ t :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (List.toFinset_card_le _)) hlt
  obtain ⟨ρ, hρ, hsat⟩ := exists_matching_satisfying_wide ht L hL hLc
  have hT' : 2 * (6 * t) + ρ.dom.card + 1 ≤ 2 ^ m := by rw [hρ, ht]; omega
  obtain ⟨l, hl, hwl, hns⟩ := ratProof_bitPHP_has_wide_unmatched_clause ρ (by omega) hT' π
  have hmem : l.clause ∈ L := List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, decide_eq_true hwl⟩)
  rw [hsat _ hmem] at hns; cases hns

/-- `2 ^ (t / 6) * 7 ^ t ≤ 8 ^ t` (since `2 * 7 ^ 6 ≤ 8 ^ 6`). -/
theorem two_pow_div_six_mul_seven_pow_le (t : Nat) : 2 ^ (t / 6) * 7 ^ t ≤ 8 ^ t := by
  have ht : t = 6 * (t / 6) + t % 6 := (Nat.div_add_mod t 6).symm
  generalize t / 6 = j at ht
  generalize t % 6 = r at ht
  subst ht
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j) (Nat.pow_le_pow_left (by decide) r)

/-- **Exponential size lower bound for `RAT⁻` on the bit pigeonhole principle (Buss–Thapen
Theorem 5.4, `RAT⁻` case):** for `m ≥ 4`, every `RAT⁻` refutation of `bitPHPCNF m` (`2 ^ m + 1`
pigeons, `2 ^ m` holes) has size at least `2 ^ (2 ^ m / 96)`. -/
theorem bitPHPCNF_ratNoDel_exp_lb {m : Nat} (hm : 4 ≤ m) (π : RATProof (bitPHPCNF m)) :
    2 ^ (2 ^ m / 96) ≤ π.size := by
  have hcount := bitPHPCNF_ratNoDel_wide_clause_count hm π
  have hdiv : 2 ^ m / 96 = 2 ^ m / 16 / 6 := by rw [Nat.div_div_eq_div_mul]
  rw [hdiv]
  generalize 2 ^ m / 16 = t at hcount
  have h1 := two_pow_div_six_mul_seven_pow_le t
  have h7 : 0 < 7 ^ t := Nat.pow_pos (by decide)
  have h2 : 2 ^ (t / 6) ≤ (wideClauses (6 * t) π).length :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans h1 hcount) h7
  exact Nat.le_trans h2 (wideClauses_length_le_size _ π)

/-! ## Section 8: `RAT⁻` Does Not Simulate Systems With Short `BPHP` Refutations -/

/-- `m < 2 ^ m` (Cantor). -/
private theorem lt_two_pow_self' (m : Nat) : m < 2 ^ m := Nat.lt_two_pow_self

/-- Polynomial bound on the input of a `p`-simulation applied to a `bitPHPCNF m` refutation of size
`≤ 8 * (2 ^ m + 1) ^ 6`. -/
theorem bitPHP_simulation_input_le (m s : Nat) (hs : s ≤ 8 * (2 ^ m + 1) ^ 6) :
    s + cnfSize (bitPHPCNF m) + (2 ^ m + 1) * m + 2 ≤ 16 * (2 ^ m + 1) ^ 6 := by
  have hcnf := cnfSize_bitPHPCNF_le m
  have hmN := lt_two_pow_self' m
  generalize cnfSize (bitPHPCNF m) = Y at hcnf ⊢
  generalize 2 ^ m = N at hcnf hmN hs ⊢
  have hX : 1 ≤ N + 1 := Nat.succ_pos N
  have h2m : 2 * m + 1 ≤ 2 * (N + 1) := by omega
  have hX4 : (N + 1) * (N + 1) * N * (2 * m + 1) ≤ 2 * (N + 1) ^ 6 := by
    calc (N + 1) * (N + 1) * N * (2 * m + 1) ≤ (N + 1) * (N + 1) * (N + 1) * (2 * (N + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ N)) h2m
      _ = 2 * (N + 1) ^ 4 := by ring
      _ ≤ 2 * (N + 1) ^ 6 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hX (by decide))
  have hXm : (N + 1) * m ≤ (N + 1) ^ 6 := by
    calc (N + 1) * m ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (N + 1) ^ 2 := (Nat.pow_two _).symm
      _ ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right hX (by decide)
  have h1 : 1 ≤ (N + 1) ^ 6 := Nat.one_le_pow _ _ hX
  omega

/-- **Generic separation from `RAT⁻` via `BPHP`:** if a proof system `S` refutes every `bitPHPCNF m`
in size `≤ 8 * (2 ^ m + 1) ^ 6`, then `RAT⁻` does not `p`-simulate `S` (by
`bitPHPCNF_ratNoDel_exp_lb`). -/
theorem ratNoDel_not_pSimulates_of_bitPHP_poly (S : CNFProofSystem)
    (hS : ∀ m : Nat, ∃ π : S.Proof (bitPHPCNF m), S.size π ≤ 8 * (2 ^ m + 1) ^ 6) :
    ¬ PSimulates ratNoDelSystem S := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨n, hn2, hn⟩ := exp_dominates_poly (6 * k) (c * 16 ^ k * 192 ^ (6 * k))
  have hNlo : 96 * n < 2 ^ (Nat.log 2 (96 * n) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hNhi : 2 ^ (Nat.log 2 (96 * n) + 1) ≤ 192 * n := by
    have := Nat.pow_log_le_self 2 (show 96 * n ≠ 0 by omega)
    rw [Nat.pow_succ]; omega
  generalize Nat.log 2 (96 * n) + 1 = m at hNlo hNhi
  have hm4 : 4 ≤ m := by
    by_contra h
    have : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (2 : Nat) ^ 3 = 8 := rfl
    omega
  obtain ⟨πS, hπS⟩ := hS m
  obtain ⟨πR, hπR⟩ := hsim πS
  have hlb := bitPHPCNF_ratNoDel_exp_lb hm4 πR
  have hZ := bitPHP_simulation_input_le m (S.size πS) hπS
  have hnN : n ≤ 2 ^ m / 96 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hX : 2 ^ m + 1 ≤ 192 * (n + 2) := by omega
  have hup : ratNoDelSystem.size πR ≤ c * 16 ^ k * 192 ^ (6 * k) * (n + 2) ^ (6 * k) := by
    calc ratNoDelSystem.size πR
        ≤ c * (S.size πS + cnfSize (bitPHPCNF m) + (2 ^ m + 1) * m + 2) ^ k := hπR
      _ ≤ c * (16 * (2 ^ m + 1) ^ 6) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      _ ≤ c * (16 * (192 * (n + 2)) ^ 6) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hX 6)) k)
      _ = c * 16 ^ k * 192 ^ (6 * k) * (n + 2) ^ (6 * k) := by
          have e : (16 * (192 * (n + 2)) ^ 6) ^ k = 16 ^ k * 192 ^ (6 * k) * (n + 2) ^ (6 * k) := by
            rw [Nat.mul_pow 192 (n + 2) 6, Nat.mul_pow 16, Nat.mul_pow (192 ^ 6), ← Nat.pow_mul,
              ← Nat.pow_mul, Nat.mul_assoc]
          rw [e, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have h2n : 2 ^ n ≤ 2 ^ (2 ^ m / 96) := Nat.pow_le_pow_right (by decide) hnN
  change 2 ^ (2 ^ m / 96) ≤ ratNoDelSystem.size πR at hlb
  omega

/-! ## Section 9: Deleting Only Derived Clauses (Buss–Thapen Theorem 5.4, Full Scope) -/

/-- **Line-by-line invariant for `DRAT⁻` derivations that never delete a `BPHP` axiom:** deletions only
remove clauses, so the invariant of `ratLines_matchGood` survives them. -/
theorem dratLines_matchGood {m : Nat} {ρ : PartialMatching m} {w : Nat}
    (hT : 2 * w + ρ.dom.card + 1 ≤ 2 ^ m) :
    ∀ (ds : List (DelLine ratRule (BVar m))) (F : CNF (BVar m)), FormulaOK ρ w F →
      (∀ D ∈ bitPHPCNF m, D ∈ F) → delLinesValid F ds = true →
      (∀ C, DelLine.del C ∈ ds → C ∉ bitPHPCNF m) →
      (∀ l, DelLine.add l ∈ ds →
        pigeonWidth (RATLine.clause l) ≤ w ∨ matchSat ρ (RATLine.clause l) = true) →
      ∀ l, DelLine.add l ∈ ds →
        (MatchGood ρ (RATLine.clause l) ∧ pigeonWidth (RATLine.clause l) ≤ w) ∨
          matchSat ρ (RATLine.clause l) = true
  | [], _, _, _, _, _, _, l, hl => by cases hl
  | d :: ds, F, hF, hcnf, hv, hdel, hnar, l, hl => by
      simp only [delLinesValid, Bool.and_eq_true] at hv
      have hdel' : ∀ C, DelLine.del C ∈ ds → C ∉ bitPHPCNF m :=
        fun C h => hdel C (List.mem_cons_of_mem _ h)
      have hnar' : ∀ l', DelLine.add l' ∈ ds →
          pigeonWidth (RATLine.clause l') ≤ w ∨ matchSat ρ (RATLine.clause l') = true :=
        fun l' h => hnar l' (List.mem_cons_of_mem _ h)
      cases d with
      | del C =>
          have hC : C ∉ bitPHPCNF m := hdel C List.mem_cons_self
          have hF' : FormulaOK ρ w (F.erase C) := fun D hD => hF D (List.mem_of_mem_erase hD)
          have hcnf' : ∀ D ∈ bitPHPCNF m, D ∈ F.erase C := fun D hD =>
            (List.mem_erase_of_ne (a := D) (b := C) (fun h => hC (h ▸ hD))).mpr (hcnf D hD)
          rcases List.mem_cons.mp hl with h | h
          · cases h
          · exact dratLines_matchGood hT ds (F.erase C) hF' hcnf' hv.2 hdel' hnar' l h
      | add l0 =>
          have hl0 : (MatchGood ρ (RATLine.clause l0) ∧ pigeonWidth (RATLine.clause l0) ≤ w) ∨
              matchSat ρ (RATLine.clause l0) = true := by
            rcases hnar l0 List.mem_cons_self with hw | hs
            · by_cases hs : matchSat ρ (RATLine.clause l0) = true
              · exact Or.inr hs
              · left
                refine ⟨?_, hw⟩
                have hw' : (clausePigeons (RATLine.clause l0)).card ≤ w := hw
                have hcard := Finset.card_union_le (clausePigeons (RATLine.clause l0)) ρ.dom
                have hv1 : RATLine.isValid F l0 = true := hv.1
                cases l0 with
                | rup C cert => exact rup_matchGood hF (by dsimp only [RATLine.clause] at *; omega) hv1
                | rat C p certs =>
                    exact rat_matchGood hF hcnf (by dsimp only [RATLine.clause] at *; omega) hv1
            · exact Or.inr hs
          have hF' : FormulaOK ρ w (F ++ [RATLine.clause l0]) := formulaOK_append hF hl0
          rcases List.mem_cons.mp hl with h | h
          · injection h with h'
            subst h'
            exact hl0
          · exact dratLines_matchGood hT ds (F ++ [RATLine.clause l0]) hF'
              (fun D hD => List.mem_append_left _ (hcnf D hD)) hv.2 hdel' hnar' l h

/-- **Pigeon-width theorem for `DRAT⁻` without deleting axioms (Buss–Thapen Theorem 5.3):** under the
same hypotheses as `ratProof_bitPHP_has_wide_unmatched_clause`, every `DRAT⁻` refutation of
`bitPHPCNF m` that never deletes a `BPHP` axiom adds a clause of pigeon-width `> w` not satisfied
by `ρ`. -/
theorem dratProof_bitPHP_has_wide_unmatched_clause {m : Nat} (ρ : PartialMatching m) {w : Nat}
    (hw : 2 ≤ w) (hT : 2 * w + ρ.dom.card + 1 ≤ 2 ^ m) (π : DRATNoNewVarsProof (bitPHPCNF m))
    (hnodel : ∀ C, DelLine.del C ∈ π.lines → C ∉ bitPHPCNF m) :
    ∃ l, DelLine.add l ∈ π.lines ∧ w < pigeonWidth (RATLine.clause l) ∧
      matchSat ρ (RATLine.clause l) = false := by
  have hm := one_le_m_of_bound hw hT
  by_contra hcon
  have hnar : ∀ l, DelLine.add l ∈ π.lines →
      pigeonWidth (RATLine.clause l) ≤ w ∨ matchSat ρ (RATLine.clause l) = true := by
    intro l hl
    by_cases h : w < pigeonWidth (RATLine.clause l)
    · right
      cases hb : matchSat ρ (RATLine.clause l) with
      | true => rfl
      | false => exact absurd ⟨l, hl, h, hb⟩ hcon
    · left; omega
  have hall := dratLines_matchGood hT π.lines (bitPHPCNF m) (formulaOK_bitPHPCNF ρ hw hm)
    (fun _ h => h) π.valid hnodel hnar
  have hlastmem := List.getLast_mem π.nonempty
  have hlast := π.last_nil
  revert hlastmem hlast
  generalize π.lines.getLast π.nonempty = d
  intro hlastmem hlast
  cases d with
  | del C => cases hlast
  | add l =>
      have hnil : RATLine.clause l = [] := of_decide_eq_true hlast
      rcases hall l hlastmem with ⟨hg, _⟩ | hs
      · rw [hnil] at hg; exact not_matchGood_nil ρ hg
      · rw [hnil] at hs; cases hs

/-- Wide added clauses (pigeon-width `> w`) of a `DRAT⁻` refutation, as a list. -/
def delWideClauses {m : Nat} (w : Nat) (π : DRATNoNewVarsProof (bitPHPCNF m)) :
    List (Clause (BVar m)) :=
  π.lines.filterMap fun d =>
    match d with
    | .add l => if w < pigeonWidth (RATLine.clause l) then some (RATLine.clause l) else none
    | .del _ => none

/-- The number of wide added clauses is at most the proof size. -/
theorem delWideClauses_length_le_size {m : Nat} (w : Nat) (π : DRATNoNewVarsProof (bitPHPCNF m)) :
    (delWideClauses w π).length ≤ π.size :=
  Nat.le_trans (List.length_filterMap_le _ _) (delProof_lines_le_size ratRule_size_pos π)

/-- **Wide-clause count for `DRAT⁻` without deleting axioms:** for `m ≥ 4` and `t = 2 ^ m / 16`,
`8 ^ t ≤ count * 7 ^ t` for the added clauses of pigeon-width `> 6t`. -/
theorem bitPHPCNF_dratNoAxiomDel_wide_clause_count {m : Nat} (hm : 4 ≤ m)
    (π : DRATNoNewVarsProof (bitPHPCNF m))
    (hnodel : ∀ C, DelLine.del C ∈ π.lines → C ∉ bitPHPCNF m) :
    8 ^ (2 ^ m / 16) ≤ (delWideClauses (6 * (2 ^ m / 16)) π).length * 7 ^ (2 ^ m / 16) := by
  obtain ⟨ht, ht1⟩ := two_pow_eq_sixteen_mul hm
  generalize hT : 2 ^ m / 16 = t at ht ht1 ⊢
  by_contra hcon
  have hlt : (delWideClauses (6 * t) π).length * 7 ^ t < 8 ^ t := Nat.lt_of_not_le hcon
  let L := (delWideClauses (6 * t) π).toFinset
  have hL : ∀ C ∈ L, 6 * t < pigeonWidth C := by
    intro C hC
    obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hC)
    cases d with
    | del _ => cases hd
    | add l =>
        dsimp only at hd
        by_cases hw : 6 * t < pigeonWidth (RATLine.clause l)
        · rw [ite_pos_eq hw] at hd; injection hd with hd'; rw [← hd']; exact hw
        · rw [ite_neg_eq hw] at hd; cases hd
  have hLc : L.card * 7 ^ t < 8 ^ t :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (List.toFinset_card_le _)) hlt
  obtain ⟨ρ, hρ, hsat⟩ := exists_matching_satisfying_wide ht L hL hLc
  have hT' : 2 * (6 * t) + ρ.dom.card + 1 ≤ 2 ^ m := by rw [hρ, ht]; omega
  obtain ⟨l, hl, hwl, hns⟩ := dratProof_bitPHP_has_wide_unmatched_clause ρ (by omega) hT' π hnodel
  have hmem : RATLine.clause l ∈ L := List.mem_toFinset.mpr (List.mem_filterMap.mpr
    ⟨DelLine.add l, hl, by dsimp only; rw [ite_pos_eq hwl]⟩)
  rw [hsat _ hmem] at hns; cases hns

/-- **Exponential lower bound for `DRAT⁻` refutations that never delete a `BPHP` axiom
(Buss–Thapen Theorem 5.4):** for `m ≥ 4`, every such refutation of `bitPHPCNF m` has size at least
`2 ^ (2 ^ m / 96)`. (Unrestricted deletion admits polynomial-size refutations, Buss–Thapen
Corollary 5.5.) -/
theorem bitPHPCNF_dratNoAxiomDel_exp_lb {m : Nat} (hm : 4 ≤ m)
    (π : DRATNoNewVarsProof (bitPHPCNF m))
    (hnodel : ∀ C, DelLine.del C ∈ π.lines → C ∉ bitPHPCNF m) :
    2 ^ (2 ^ m / 96) ≤ π.size := by
  have hcount := bitPHPCNF_dratNoAxiomDel_wide_clause_count hm π hnodel
  have hdiv : 2 ^ m / 96 = 2 ^ m / 16 / 6 := by rw [Nat.div_div_eq_div_mul]
  rw [hdiv]
  generalize 2 ^ m / 16 = t at hcount
  have h1 := two_pow_div_six_mul_seven_pow_le t
  have h7 : 0 < 7 ^ t := Nat.pow_pos (by decide)
  have h2 : 2 ^ (t / 6) ≤ (delWideClauses (6 * t) π).length :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans h1 hcount) h7
  exact Nat.le_trans h2 (delWideClauses_length_le_size _ π)

/-! ## Section 10: Strict Separations (Buss–Thapen Corollary 5.5) -/

/-- Identity conversion of an `SPRProof` into a deletion-free `AddProof sprRule`. -/
def sprProof_to_addProof {n : Nat} {cnf : CNF n} (π : SPRProof cnf) : AddProof sprRule cnf where
  lines := π.lines
  valid := by
    have h : ∀ (ls : List (SPRLine n)) (F : CNF n),
        sprLinesValid F ls = addLinesValid sprRule F ls := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih => intro F; simp only [sprLinesValid, addLinesValid, ih]
    rw [← h]; exact π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `SPR⁻ ≤_p DSPR⁻` (size preserved). -/
theorem dspr_p_simulates_sprNoDel : PSimulates dsprNoNewVarsSystem sprNoDelSystem :=
  ⟨1, 1, fun {n cnf} (π : SPRProof cnf) =>
    ⟨addProof_to_delProof (sprProof_to_addProof π), by
      change (addProof_to_delProof (sprProof_to_addProof π)).size ≤ _
      rw [addProof_to_delProof_size, Nat.pow_one, Nat.one_mul]
      change π.lines.foldl (fun acc l => acc + SPRLine.size l) 0 ≤ _
      change π.size ≤ π.size + cnfSize cnf + n + 2
      omega⟩⟩

/-- `SPR⁻ ≤_p DRAT⁻`, via `SPR⁻ ≤_p DSPR⁻ ≤_p DPR⁻ ≤_p DRAT⁻` (Buss–Thapen Theorem 3.3). -/
theorem drat_p_simulates_sprNoDel : PSimulates dratNoNewVarsSystem sprNoDelSystem :=
  pSimulates_trans drat_p_simulates_dpr (pSimulates_trans dpr_p_simulates_dspr dspr_p_simulates_sprNoDel)

/-- **`RAT⁻` does not `p`-simulate `SPR⁻`** (Buss–Thapen Corollary 5.5): `bitPHPCNF m` has
`SPR⁻` refutations of size `≤ 8 * (2 ^ m + 1) ^ 6` but needs `RAT⁻` size `≥ 2 ^ (2 ^ m / 96)`. -/
theorem ratNoDel_not_pSimulates_sprNoDel : ¬ PSimulates ratNoDelSystem sprNoDelSystem :=
  ratNoDel_not_pSimulates_of_bitPHP_poly sprNoDelSystem (fun m => bitPHPCNF_poly_sprNoDel m)

/-- Any system that `p`-simulates `SPR⁻` is not `p`-simulated by `RAT⁻`. -/
theorem ratNoDel_not_pSimulates_of_pSimulates_spr {S : CNFProofSystem}
    (h : PSimulates S sprNoDelSystem) : ¬ PSimulates ratNoDelSystem S :=
  fun h' => ratNoDel_not_pSimulates_sprNoDel (pSimulates_trans h' h)

/-- **`RAT⁻ ⊊_p SPR⁻`:** subset propagation redundancy is exponentially stronger than `RAT`, both
without new variables and without deletion. -/
theorem ratNoDel_strictly_p_dominated_by_sprNoDel :
    PSimulates sprNoDelSystem ratNoDelSystem ∧ ¬ PSimulates ratNoDelSystem sprNoDelSystem :=
  ⟨(interference_hierarchy_p_simulations).2.1, ratNoDel_not_pSimulates_sprNoDel⟩

/-- **`RAT⁻ ⊊_p DRAT⁻`:** without new variables, allowing deletion gives `RAT` an exponential
speed-up (Buss–Thapen Corollary 5.5). -/
theorem ratNoDel_strictly_p_dominated_by_dratNoNewVars :
    PSimulates dratNoNewVarsSystem ratNoDelSystem ∧
      ¬ PSimulates ratNoDelSystem dratNoNewVarsSystem :=
  ⟨drat_p_simulates_ratNoDel, ratNoDel_not_pSimulates_of_pSimulates_spr drat_p_simulates_sprNoDel⟩

/-- `RAT⁻ ⊊_p PR⁻`. -/
theorem ratNoDel_strictly_p_dominated_by_prNoDel :
    PSimulates prNoDelSystem ratNoDelSystem ∧ ¬ PSimulates ratNoDelSystem prNoDelSystem :=
  ⟨pSimulates_trans (interference_hierarchy_p_simulations).2.2
      (interference_hierarchy_p_simulations).2.1,
    ratNoDel_not_pSimulates_of_pSimulates_spr (interference_hierarchy_p_simulations).2.2⟩

/-- `RAT⁻ ⊊_p SR⁻`. -/
theorem ratNoDel_strictly_p_dominated_by_srNoDel :
    PSimulates srNoDelSystem ratNoDelSystem ∧ ¬ PSimulates ratNoDelSystem srNoDelSystem :=
  ⟨pSimulates_trans srNoDel_p_simulates_prNoDel (ratNoDel_strictly_p_dominated_by_prNoDel).1,
    ratNoDel_not_pSimulates_of_pSimulates_spr
      (pSimulates_trans srNoDel_p_simulates_prNoDel (interference_hierarchy_p_simulations).2.2)⟩

/-- `RAT⁻ ⊊_p DSPR⁻`, `RAT⁻ ⊊_p DPR⁻`, and `RAT⁻ ⊊_p DSR⁻`. -/
theorem ratNoDel_strictly_p_dominated_by_deletion_systems :
    (PSimulates dsprNoNewVarsSystem ratNoDelSystem ∧
      ¬ PSimulates ratNoDelSystem dsprNoNewVarsSystem) ∧
    (PSimulates dprNoNewVarsSystem ratNoDelSystem ∧
      ¬ PSimulates ratNoDelSystem dprNoNewVarsSystem) ∧
    (PSimulates dsrNoNewVarsSystem ratNoDelSystem ∧
      ¬ PSimulates ratNoDelSystem dsrNoNewVarsSystem) := by
  have hdspr : PSimulates dsprNoNewVarsSystem ratNoDelSystem :=
    pSimulates_trans dspr_p_simulates_drat drat_p_simulates_ratNoDel
  have hdpr : PSimulates dprNoNewVarsSystem ratNoDelSystem :=
    pSimulates_trans dpr_p_simulates_dspr hdspr
  have hdsr : PSimulates dsrNoNewVarsSystem ratNoDelSystem :=
    pSimulates_trans dsr_p_simulates_dpr hdpr
  have hdpr_spr : PSimulates dprNoNewVarsSystem sprNoDelSystem :=
    pSimulates_trans dpr_p_simulates_dspr dspr_p_simulates_sprNoDel
  exact ⟨⟨hdspr, ratNoDel_not_pSimulates_of_pSimulates_spr dspr_p_simulates_sprNoDel⟩,
    ⟨hdpr, ratNoDel_not_pSimulates_of_pSimulates_spr hdpr_spr⟩,
    ⟨hdsr, ratNoDel_not_pSimulates_of_pSimulates_spr (pSimulates_trans dsr_p_simulates_dpr hdpr_spr)⟩⟩

end PNP.BussThapen
