/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Basic

/-!
# Post (1943) Canonical, Semi-Thue, and Normal Systems Core

This module defines the three concrete string-rewriting formalisms from Emil L. Post,
*Formal Reductions of the General Combinatorial Decision Problem*, American Journal of
Mathematics 65(2):197–215 (1943), `doi:10.2307/2371809`:

1. **Post Canonical Systems (`PostCanonicalSys`):** Finite alphabet `Σ`, terminal subalphabet
   `terminals : Finset α`, finite list of axiom words, and finite list of multi-antecedent
   pattern production rules `g_{i,0} P_{j_1} g_{i,1} ... P_{j_k} g_{i,k} ⊢ h_0 P_{l_1} ... h_m`,
   with inductive derivability `CanonDerives` and generated terminal language `canonLang`.
2. **Semi-Thue String Rewriting Systems (`SemiThueSys`):** Single-antecedent local substring
   rewriting rules `u → v` applied anywhere inside a word (`x ++ u ++ y ⊢ x ++ v ++ y`), with
   inductive derivability `SemiThueDerives` and terminal language `semiThueLang`.
3. **Post Normal Systems (`PostNormalSys`):** Strictly single-antecedent queue-rotation rules
   `g P ⊢ P g'` deleting prefix `g` and appending suffix `g'`, with inductive derivability
   `NormalDerives` and terminal language `normalLang`.

We prove the fundamental inclusions `PostNormal ⊆ SemiThue ⊆ PostCanonical` (both directly for
`PostNormal ⊆ PostCanonical` and `SemiThue ⊆ PostCanonical`, and via an explicit boundary-marked
carrier/ack Semi-Thue simulator `normalToSemiThue` for `PostNormal ⊆ SemiThue`), and prove exact
`RE` soundness (`postCanonical_isRE`): every Post Canonical System generates a recursively
enumerable language via a primitive-recursive staged derivation enumerator `canonStage`.
-/

namespace PNP.Post43

open Encodable Denumerable

/-! ## Section 1: Post Canonical Systems -/

/-- A string pattern `g_0 P_{j_1} g_1 ... P_{j_k} g_k` over alphabet `Σ`, represented by a leading
constant word `head` and a list of `(variableIndex, trailingConstant)` segments. -/
structure CanonPattern (α : Type) where
  -- Leading constant prefix `g_0`.
  head : List α
  -- Pairs `(v, g)` representing `P_v ++ g`.
  segments : List (Nat × List α)
  deriving DecidableEq

/-- Instantiate a canonical pattern under a variable assignment `env : Nat → List α`. -/
def CanonPattern.instantiate {α : Type} (p : CanonPattern α) (env : Nat → List α) : List α :=
  p.head ++ p.segments.flatMap (fun seg => env seg.1 ++ seg.2)

/-- Instantiate a canonical pattern using a list of variable values (defaulting to `[]`). -/
def CanonPattern.instantiateList {α : Type} (p : CanonPattern α) (vals : List (List α)) : List α :=
  p.instantiate (fun i => vals.getD i [])

/-- Strict upper bound on all variable indices appearing in a canonical pattern. -/
def CanonPattern.varBound {α : Type} (p : CanonPattern α) : Nat :=
  p.segments.foldl (fun acc seg => max acc (seg.1 + 1)) 0

/-- Map every symbol in a canonical pattern through `f : α → Γ`. -/
def CanonPattern.map {α Γ : Type} (f : α → Γ) (p : CanonPattern α) : CanonPattern Γ where
  head := p.head.map f
  segments := p.segments.map (fun seg => (seg.1, seg.2.map f))

/-- Instantiating a mapped pattern equals mapping the instantiated word under the mapped
environment. -/
theorem CanonPattern.instantiate_map {α Γ : Type} (f : α → Γ) (p : CanonPattern α)
    (env : Nat → List α) :
    (p.map f).instantiate (fun i => (env i).map f) = (p.instantiate env).map f := by
  unfold CanonPattern.instantiate CanonPattern.map
  rw [List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro seg _
  simp [List.map_append]

/-- Pattern instantiation depends only on variable indices strictly below `p.varBound`. -/
theorem CanonPattern.instantiate_congr_lt {α : Type} (p : CanonPattern α)
    {env₁ env₂ : Nat → List α} (h : ∀ i < p.varBound, env₁ i = env₂ i) :
    p.instantiate env₁ = p.instantiate env₂ := by
  unfold CanonPattern.instantiate
  congr 1
  apply List.flatMap_congr
  intro seg hseg
  have hlt : seg.1 < p.varBound := by
    have hfold : ∀ (l : List (Nat × List α)) (acc : Nat),
        acc ≤ l.foldl (fun a s => max a (s.1 + 1)) acc ∧
        ∀ s ∈ l, s.1 + 1 ≤ l.foldl (fun a s => max a (s.1 + 1)) acc := by
      intro l
      induction l with
      | nil =>
        intro acc
        exact ⟨Nat.le_refl _, fun _ hs => False.elim (List.not_mem_nil hs)⟩
      | cons hd tl ih =>
        intro acc
        obtain ⟨hle, hmem⟩ := ih (max acc (hd.1 + 1))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | htl
        · exact Nat.le_trans (Nat.le_max_right _ _) hle
        · exact hmem s htl
    exact (hfold p.segments 0).2 seg hseg
  rw [h seg.1 hlt]

/-- A multi-antecedent Post canonical production rule `P_1, ..., P_m ⊢ C`. -/
structure CanonRule (α : Type) where
  -- Premise patterns that must all be derived under a shared variable assignment.
  premises : List (CanonPattern α)
  -- Conclusion pattern produced by firing the rule.
  conclusion : CanonPattern α
  deriving DecidableEq

/-- Strict upper bound on all variable indices appearing in a canonical rule. -/
def CanonRule.varBound {α : Type} (r : CanonRule α) : Nat :=
  r.premises.foldl (fun acc p => max acc p.varBound) r.conclusion.varBound

/-- Map every symbol in a canonical rule through `f : α → Γ`. -/
def CanonRule.map {α Γ : Type} (f : α → Γ) (r : CanonRule α) : CanonRule Γ where
  premises := r.premises.map (CanonPattern.map f)
  conclusion := r.conclusion.map f

/-- A concrete Post Canonical System over working alphabet `Σ` with terminal subalphabet
`terminals`, finite axiom list `axioms`, and finite production rule list `rules`. -/
structure PostCanonicalSys (α : Type) where
  -- Terminal subalphabet `T ⊆ Σ`.
  terminals : Finset α
  -- Initial axiom words `A`.
  axioms : List (List α)
  -- Multi-antecedent canonical production rules.
  rules : List (CanonRule α)

/-- Strict upper bound on all variable indices appearing in any rule of a Post Canonical System. -/
def PostCanonicalSys.varBound {α : Type} (S : PostCanonicalSys α) : Nat :=
  S.rules.foldl (fun acc r => max acc r.varBound) 0

/-- Transport a Post Canonical System along a symbol map `f : α → Γ`. -/
def PostCanonicalSys.map {α Γ : Type} [DecidableEq Γ] (f : α → Γ) (S : PostCanonicalSys α) :
    PostCanonicalSys Γ where
  terminals := S.terminals.image f
  axioms := S.axioms.map (List.map f)
  rules := S.rules.map (CanonRule.map f)

/-- Inductive derivability relation for a Post Canonical System. -/
inductive CanonDerives {α : Type} (S : PostCanonicalSys α) : List α → Prop where
  | axiom_mem {w : List α} : w ∈ S.axioms → CanonDerives S w
  | apply_rule {r : CanonRule α} {env : Nat → List α} :
      r ∈ S.rules →
      (∀ p ∈ r.premises, CanonDerives S (p.instantiate env)) →
      CanonDerives S (r.conclusion.instantiate env)

/-- Terminal language generated by a Post Canonical System over its working alphabet `Σ`. -/
def PostCanonicalSys.canonLang {α : Type} (S : PostCanonicalSys α) : Set (List α) :=
  { w | (∀ a ∈ w, a ∈ S.terminals) ∧ CanonDerives S w }

/-- Language class predicate: `L : Set (List Γ)` is generated by some finite-alphabet Post
Canonical System with an injective terminal embedding `ι : Γ → α`. -/
def IsPostCanonicalLang {Γ : Type} (L : Set (List Γ)) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (ι : Γ → α) (S : PostCanonicalSys α),
    Function.Injective ι ∧ ∀ w : List Γ, w ∈ L ↔ CanonDerives S (w.map ι)

/-- Transporting a Post Canonical System along an equivalence preserves derivability exactly. -/
theorem canonDerives_map_equiv {α Γ : Type} [DecidableEq Γ] (e : α ≃ Γ)
    (S : PostCanonicalSys α) (w : List α) :
    CanonDerives (S.map e) (w.map e) ↔ CanonDerives S w := by
  constructor
  · intro h
    suffices ∀ u : List Γ, CanonDerives (S.map e) u → CanonDerives S (u.map e.symm) by
      have h' := this (w.map e) h
      simpa [List.map_map] using h'
    intro u hu
    induction hu with
    | axiom_mem hax =>
      rcases List.mem_map.mp hax with ⟨w₀, hw₀, rfl⟩
      have heq : (w₀.map e).map e.symm = w₀ := by simp [List.map_map]
      rw [heq]
      exact CanonDerives.axiom_mem hw₀
    | @apply_rule r' env hr' _ ih =>
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      have hconcl : (r.map e).conclusion.instantiate env =
          (r.conclusion.instantiate (fun i => (env i).map e.symm)).map e := by
        dsimp only [CanonRule.map]
        rw [← CanonPattern.instantiate_map]
        congr 1
        funext i
        simp [List.map_map]
      rw [hconcl]
      have hinv : ((r.conclusion.instantiate (fun i => (env i).map e.symm)).map e).map e.symm =
          r.conclusion.instantiate (fun i => (env i).map e.symm) := by
        simp [List.map_map]
      rw [hinv]
      refine CanonDerives.apply_rule hr ?_
      intro p hp
      have hpm : p.map e ∈ (r.map e).premises := List.mem_map_of_mem (f := CanonPattern.map e) hp
      have hih := ih (p.map e) hpm
      have hpre : (p.map e).instantiate env =
          (p.instantiate (fun i => (env i).map e.symm)).map e := by
        rw [← CanonPattern.instantiate_map]
        congr 1
        funext i
        simp [List.map_map]
      rw [hpre] at hih
      simpa [List.map_map] using hih
  · intro h
    induction h with
    | axiom_mem hax =>
      exact CanonDerives.axiom_mem (List.mem_map_of_mem (f := List.map e) hax)
    | @apply_rule r env hr _ ih =>
      have hconcl : (r.conclusion.instantiate env).map e =
          (r.map e).conclusion.instantiate (fun i => (env i).map e) := by
        dsimp only [CanonRule.map]
        exact (CanonPattern.instantiate_map e r.conclusion env).symm
      rw [hconcl]
      refine CanonDerives.apply_rule (List.mem_map_of_mem (f := CanonRule.map e) hr) ?_
      intro p' hp'
      rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      rw [CanonPattern.instantiate_map]
      exact ih p hp

/-! ## Section 2: Semi-Thue String Rewriting Systems -/

/-- A Semi-Thue string rewriting rule `lhs → rhs`. -/
structure SemiThueRule (α : Type) where
  -- Substring matched on the left-hand side.
  lhs : List α
  -- Replacement substring on the right-hand side.
  rhs : List α
  deriving DecidableEq

/-- A concrete Semi-Thue system over working alphabet `Σ`. -/
structure SemiThueSys (α : Type) where
  -- Terminal subalphabet `T ⊆ Σ`.
  terminals : Finset α
  -- Initial axiom words.
  axioms : List (List α)
  -- Local substring rewriting rules.
  rules : List (SemiThueRule α)

/-- Single Semi-Thue rewrite step: replace a contiguous occurrence of `r.lhs` by `r.rhs`. -/
def SemiThueStep {α : Type} (S : SemiThueSys α) (w₁ w₂ : List α) : Prop :=
  ∃ r ∈ S.rules, ∃ x y : List α, w₁ = x ++ r.lhs ++ y ∧ w₂ = x ++ r.rhs ++ y

/-- Inductive derivability relation for a Semi-Thue system. -/
inductive SemiThueDerives {α : Type} (S : SemiThueSys α) : List α → Prop where
  | axiom_mem {w : List α} : w ∈ S.axioms → SemiThueDerives S w
  | step {w₁ w₂ : List α} :
      SemiThueDerives S w₁ → SemiThueStep S w₁ w₂ → SemiThueDerives S w₂

/-- Multi-step reflexive-transitive Semi-Thue rewriting from an arbitrary starting word. -/
abbrev SemiThueReach {α : Type} (S : SemiThueSys α) : List α → List α → Prop :=
  Relation.ReflTransGen (SemiThueStep S)

/-- If `w₁` is derivable and `w₁ ⊢* w₂`, then `w₂` is derivable. -/
theorem semiThueDerives_of_reach {α : Type} {S : SemiThueSys α} {w₁ w₂ : List α}
    (h₁ : SemiThueDerives S w₁) (hreach : SemiThueReach S w₁ w₂) :
    SemiThueDerives S w₂ := by
  induction hreach with
  | refl => exact h₁
  | tail _ hstep ih => exact SemiThueDerives.step ih hstep

/-- Terminal language generated by a Semi-Thue system over its working alphabet `Σ`. -/
def SemiThueSys.semiThueLang {α : Type} (S : SemiThueSys α) : Set (List α) :=
  { w | (∀ a ∈ w, a ∈ S.terminals) ∧ SemiThueDerives S w }

/-- Language class predicate: `L : Set (List Γ)` is generated by some finite-alphabet
Semi-Thue system with an injective terminal embedding `ι : Γ → α`. -/
def IsSemiThueLang {Γ : Type} (L : Set (List Γ)) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (ι : Γ → α) (S : SemiThueSys α),
    Function.Injective ι ∧ ∀ w : List Γ, w ∈ L ↔ SemiThueDerives S (w.map ι)

/-! ## Section 3: Post Normal Systems -/

/-- A Post Normal System production rule `lhs P ⊢ P rhs` (delete prefix `lhs`, append suffix
`rhs`). -/
structure NormalRule (α : Type) where
  -- Prefix deleted from the front of the word.
  lhs : List α
  -- Suffix appended to the back of the word.
  rhs : List α
  deriving DecidableEq

/-- A concrete Post Normal System over working alphabet `Σ`. -/
structure PostNormalSys (α : Type) where
  -- Terminal subalphabet `T ⊆ Σ`.
  terminals : Finset α
  -- Initial axiom words.
  axioms : List (List α)
  -- Single-antecedent queue-rotation rules `g P ⊢ P g'`.
  rules : List (NormalRule α)

/-- Single Post Normal derivation step: `r.lhs ++ p ⊢ p ++ r.rhs`. -/
def NormalStep {α : Type} (N : PostNormalSys α) (w₁ w₂ : List α) : Prop :=
  ∃ r ∈ N.rules, ∃ p : List α, w₁ = r.lhs ++ p ∧ w₂ = p ++ r.rhs

/-- Inductive derivability relation for a Post Normal System. -/
inductive NormalDerives {α : Type} (N : PostNormalSys α) : List α → Prop where
  | axiom_mem {w : List α} : w ∈ N.axioms → NormalDerives N w
  | step {w₁ w₂ : List α} :
      NormalDerives N w₁ → NormalStep N w₁ w₂ → NormalDerives N w₂

/-- Multi-step reflexive-transitive Post Normal rewriting from an arbitrary starting word. -/
abbrev NormalReach {α : Type} (N : PostNormalSys α) : List α → List α → Prop :=
  Relation.ReflTransGen (NormalStep N)

/-- If `w₁` is derivable in a Post Normal System and `w₁ ⊢* w₂`, then `w₂` is derivable. -/
theorem normalDerives_of_reach {α : Type} {N : PostNormalSys α} {w₁ w₂ : List α}
    (h₁ : NormalDerives N w₁) (hreach : NormalReach N w₁ w₂) :
    NormalDerives N w₂ := by
  induction hreach with
  | refl => exact h₁
  | tail _ hstep ih => exact NormalDerives.step ih hstep

/-- Terminal language generated by a Post Normal System over its working alphabet `Σ`. -/
def PostNormalSys.normalLang {α : Type} (N : PostNormalSys α) : Set (List α) :=
  { w | (∀ a ∈ w, a ∈ N.terminals) ∧ NormalDerives N w }

/-- Language class predicate: `L : Set (List Γ)` is generated by some finite-alphabet Post
Normal System with an injective terminal embedding `ι : Γ → α`. -/
def IsPostNormalLang {Γ : Type} (L : Set (List Γ)) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (ι : Γ → α) (N : PostNormalSys α),
    Function.Injective ι ∧ ∀ w : List Γ, w ∈ L ↔ NormalDerives N (w.map ι)

/-! ## Section 4: Fundamental Inclusions `PostNormal ⊆ SemiThue ⊆ PostCanonical` -/

/-- Embed a Semi-Thue rule `u → v` directly as the 1-premise Post canonical rule
`P_0 u P_1 ⊢ P_0 v P_1`. -/
def semiThueRuleToCanon {α : Type} (r : SemiThueRule α) : CanonRule α where
  premises := [{ head := [], segments := [(0, r.lhs), (1, [])] }]
  conclusion := { head := [], segments := [(0, r.rhs), (1, [])] }

/-- Embed a Semi-Thue system directly as a Post Canonical System on the same alphabet. -/
def semiThueToCanon {α : Type} (S : SemiThueSys α) : PostCanonicalSys α where
  terminals := S.terminals
  axioms := S.axioms
  rules := S.rules.map semiThueRuleToCanon

/-- Direct Semi-Thue-to-Canonical embedding preserves derivability word for word. -/
theorem semiThueToCanon_derives_iff {α : Type} (S : SemiThueSys α) (w : List α) :
    CanonDerives (semiThueToCanon S) w ↔ SemiThueDerives S w := by
  constructor
  · intro h
    induction h with
    | axiom_mem hax => exact SemiThueDerives.axiom_mem hax
    | @apply_rule cr env hcr _ ih =>
      rcases List.mem_map.mp hcr with ⟨r, hr, rfl⟩
      have hpre := ih { head := [], segments := [(0, r.lhs), (1, [])] } (by simp [semiThueRuleToCanon])
      have hpre' : SemiThueDerives S (env 0 ++ r.lhs ++ env 1) := by
        simpa [CanonPattern.instantiate, List.append_assoc] using hpre
      have hconcl : (semiThueRuleToCanon r).conclusion.instantiate env = env 0 ++ r.rhs ++ env 1 := by
        simp [semiThueRuleToCanon, CanonPattern.instantiate, List.append_assoc]
      rw [hconcl]
      exact SemiThueDerives.step hpre' ⟨r, hr, env 0, env 1, rfl, rfl⟩
  · intro h
    induction h with
    | axiom_mem hax => exact CanonDerives.axiom_mem hax
    | @step w₁ w₂ _ hstep ih =>
      rcases hstep with ⟨r, hr, x, y, rfl, rfl⟩
      let env : Nat → List α := fun i => if i = 0 then x else y
      have hconcl : (semiThueRuleToCanon r).conclusion.instantiate env = x ++ r.rhs ++ y := by
        simp [semiThueRuleToCanon, CanonPattern.instantiate, env, List.append_assoc]
      rw [← hconcl]
      refine CanonDerives.apply_rule (List.mem_map_of_mem hr) ?_
      intro p hp
      simp only [semiThueRuleToCanon, List.mem_singleton] at hp
      subst hp
      simpa [CanonPattern.instantiate, env, List.append_assoc] using ih

/-- Every Semi-Thue language is a Post Canonical language. -/
theorem isSemiThueLang_to_isPostCanonicalLang {Γ : Type} {L : Set (List Γ)}
    (h : IsSemiThueLang L) : IsPostCanonicalLang L := by
  rcases h with ⟨α, hfin, hdec, ι, S, hinj, heq⟩
  exact ⟨α, hfin, hdec, ι, semiThueToCanon S, hinj, fun w =>
    (heq w).trans (semiThueToCanon_derives_iff S (w.map ι)).symm⟩

/-- Embed a Post Normal rule `g P ⊢ P g'` directly as the 1-premise Post canonical rule
`g P_0 ⊢ P_0 g'`. -/
def normalRuleToCanon {α : Type} (r : NormalRule α) : CanonRule α where
  premises := [{ head := r.lhs, segments := [(0, [])] }]
  conclusion := { head := [], segments := [(0, r.rhs)] }

/-- Embed a Post Normal System directly as a Post Canonical System on the same alphabet. -/
def normalToCanon {α : Type} (N : PostNormalSys α) : PostCanonicalSys α where
  terminals := N.terminals
  axioms := N.axioms
  rules := N.rules.map normalRuleToCanon

/-- Direct Post-Normal-to-Canonical embedding preserves derivability word for word. -/
theorem normalToCanon_derives_iff {α : Type} (N : PostNormalSys α) (w : List α) :
    CanonDerives (normalToCanon N) w ↔ NormalDerives N w := by
  constructor
  · intro h
    induction h with
    | axiom_mem hax => exact NormalDerives.axiom_mem hax
    | @apply_rule cr env hcr _ ih =>
      rcases List.mem_map.mp hcr with ⟨r, hr, rfl⟩
      have hpre := ih { head := r.lhs, segments := [(0, [])] } (by simp [normalRuleToCanon])
      have hpre' : NormalDerives N (r.lhs ++ env 0) := by
        simpa [CanonPattern.instantiate] using hpre
      have hconcl : (normalRuleToCanon r).conclusion.instantiate env = env 0 ++ r.rhs := by
        simp [normalRuleToCanon, CanonPattern.instantiate]
      rw [hconcl]
      exact NormalDerives.step hpre' ⟨r, hr, env 0, rfl, rfl⟩
  · intro h
    induction h with
    | axiom_mem hax => exact CanonDerives.axiom_mem hax
    | @step w₁ w₂ _ hstep ih =>
      rcases hstep with ⟨r, hr, p, rfl, rfl⟩
      let env : Nat → List α := fun _ => p
      have hconcl : (normalRuleToCanon r).conclusion.instantiate env = p ++ r.rhs := by
        simp [normalRuleToCanon, CanonPattern.instantiate, env]
      rw [← hconcl]
      refine CanonDerives.apply_rule (List.mem_map_of_mem hr) ?_
      intro pat hpat
      simp only [normalRuleToCanon, List.mem_singleton] at hpat
      subst hpat
      simpa [CanonPattern.instantiate, env] using ih

/-- Every Post Normal language is a Post Canonical language. -/
theorem isPostNormalLang_to_isPostCanonicalLang {Γ : Type} {L : Set (List Γ)}
    (h : IsPostNormalLang L) : IsPostCanonicalLang L := by
  rcases h with ⟨α, hfin, hdec, ι, N, hinj, heq⟩
  exact ⟨α, hfin, hdec, ι, normalToCanon N, hinj, fun w =>
    (heq w).trans (normalToCanon_derives_iff N (w.map ι)).symm⟩

/-! ### Direct Inclusion `PostNormal ⊆ SemiThue` via Boundary-Marked Carrier/Ack Simulation -/

/-- Extended working alphabet for simulating a Post Normal System with `n` rules inside a
Semi-Thue system via boundary markers, a rule-index carrier, a return acknowledgement, and a
terminal extraction scanner. -/
inductive NormalSimSym (α : Type) (n : Nat) where
  | orig (a : α)
  | work (a : α)
  | carry (i : Fin n)
  | leftMark
  | leftBusy
  | ack
  | rightMark
  | scan
  deriving DecidableEq

/-- `Fintype` instance for `NormalSimSym α n` whenever `Σ` is finite. -/
instance instFintypeNormalSimSym {α : Type} {n : Nat} [Fintype α] [DecidableEq α] :
    Fintype (NormalSimSym α n) :=
  Fintype.ofEquiv (α ⊕ α ⊕ Fin n ⊕ Fin 5)
    { toFun := fun
        | .inl a => .orig a
        | .inr (.inl a) => .work a
        | .inr (.inr (.inl i)) => .carry i
        | .inr (.inr (.inr ⟨0, _⟩)) => .leftMark
        | .inr (.inr (.inr ⟨1, _⟩)) => .leftBusy
        | .inr (.inr (.inr ⟨2, _⟩)) => .ack
        | .inr (.inr (.inr ⟨3, _⟩)) => .rightMark
        | .inr (.inr (.inr ⟨4, _⟩)) => .scan
      invFun := fun
        | .orig a => .inl a
        | .work a => .inr (.inl a)
        | .carry i => .inr (.inr (.inl i))
        | .leftMark => .inr (.inr (.inr ⟨0, by omega⟩))
        | .leftBusy => .inr (.inr (.inr ⟨1, by omega⟩))
        | .ack => .inr (.inr (.inr ⟨2, by omega⟩))
        | .rightMark => .inr (.inr (.inr ⟨3, by omega⟩))
        | .scan => .inr (.inr (.inr ⟨4, by omega⟩))
      left_inv := fun x => by
        rcases x with a | a | i | ⟨k, hk⟩
        · rfl
        · rfl
        · rfl
        · match k, hk with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Constructive compilation of a Post Normal System `N` into a Semi-Thue system simulating each
prefix-deletion / suffix-append step with a single carrier-and-acknowledgement sweep between left
and right boundary markers. -/
noncomputable def normalToSemiThue {α : Type} [Fintype α] [DecidableEq α] (N : PostNormalSys α) :
    SemiThueSys (NormalSimSym α N.rules.length) :=
  let allSyms : List α := Finset.univ.toList
  let ruleIndices : List (Fin N.rules.length) := List.finRange N.rules.length
  let startRules : List (SemiThueRule (NormalSimSym α N.rules.length)) :=
    ruleIndices.map fun i =>
      { lhs := .leftMark :: (N.rules[i].lhs.map .work)
        rhs := [.leftBusy, .carry i] }
  let carryMoveRules : List (SemiThueRule (NormalSimSym α N.rules.length)) :=
    ruleIndices.flatMap fun i =>
      allSyms.map fun a =>
        { lhs := [.carry i, .work a]
          rhs := [.work a, .carry i] }
  let depositRules : List (SemiThueRule (NormalSimSym α N.rules.length)) :=
    ruleIndices.map fun i =>
      { lhs := [.carry i, .rightMark]
        rhs := N.rules[i].rhs.map .work ++ [.ack, .rightMark] }
  let ackMoveRules : List (SemiThueRule (NormalSimSym α N.rules.length)) :=
    allSyms.map fun a =>
      { lhs := [.work a, .ack]
        rhs := [.ack, .work a] }
  let ackFinishRule : SemiThueRule (NormalSimSym α N.rules.length) :=
    { lhs := [.leftBusy, .ack], rhs := [.leftMark] }
  let scanStartRule : SemiThueRule (NormalSimSym α N.rules.length) :=
    { lhs := [.leftMark], rhs := [.scan] }
  let scanMoveRules : List (SemiThueRule (NormalSimSym α N.rules.length)) :=
    allSyms.map fun a =>
      { lhs := [.scan, .work a], rhs := [.orig a, .scan] }
  let scanFinishRule : SemiThueRule (NormalSimSym α N.rules.length) :=
    { lhs := [.scan, .rightMark], rhs := [] }
  { terminals := N.terminals.image .orig
    axioms := N.axioms.map fun w => .leftMark :: w.map .work ++ [.rightMark]
    rules := startRules ++ carryMoveRules ++ depositRules ++ ackMoveRules ++
      [ackFinishRule, scanStartRule] ++ scanMoveRules ++ [scanFinishRule] }

private theorem map_work_inj {α : Type} {n : Nat} {u v : List α}
    (h : u.map (NormalSimSym.work (n := n)) = v.map NormalSimSym.work) : u = v :=
  List.map_injective_iff.mpr (fun _ _ h' => NormalSimSym.work.inj h') h

private theorem map_orig_inj {α : Type} {n : Nat} {u v : List α}
    (h : u.map (NormalSimSym.orig (n := n)) = v.map NormalSimSym.orig) : u = v :=
  List.map_injective_iff.mpr (fun _ _ h' => NormalSimSym.orig.inj h') h

private theorem not_mem_map_work {α : Type} {n : Nat} (s : NormalSimSym α n)
    (hs : ∀ a, s ≠ .work a) (u : List α) : s ∉ u.map .work := by
  intro hm
  rcases List.mem_map.mp hm with ⟨a, _, ha⟩
  exact hs a ha.symm

private theorem not_mem_map_orig {α : Type} {n : Nat} (s : NormalSimSym α n)
    (hs : ∀ a, s ≠ .orig a) (u : List α) : s ∉ u.map .orig := by
  intro hm
  rcases List.mem_map.mp hm with ⟨a, _, ha⟩
  exact hs a ha.symm

private theorem split_unique_marker {α : Type} {m : α} {a₁ b₁ a₂ b₂ : List α}
    (hm₁ : m ∉ a₁) (hm₂ : m ∉ a₂)
    (heq : a₁ ++ m :: b₁ = a₂ ++ m :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hm₂ (heq.1 ▸ List.mem_cons_self))
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hm₁ (heq.1.symm ▸ List.mem_cons_self))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have ⟨hxs, hbs⟩ := ih (fun h => hm₁ (List.mem_cons_of_mem _ h))
        (fun h => hm₂ (List.mem_cons_of_mem _ h)) heq.2
      exact ⟨congrArg₂ List.cons heq.1 hxs, hbs⟩

private theorem list_map_work_append_split {α : Type} {n : Nat} {u v : List α}
    {x y : List (NormalSimSym α n)}
    (heq : u.map .work = x ++ v.map .work ++ y) :
    ∃ x' y' : List α, x = x'.map .work ∧ y = y'.map .work ∧ u = x' ++ v ++ y' := by
  have hx : ∀ s ∈ x, ∃ a, s = NormalSimSym.work a := by
    intro s hs
    have hm : s ∈ u.map .work := by
      rw [heq]; exact List.mem_append_left _ (List.mem_append_left _ hs)
    rcases List.mem_map.mp hm with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hy : ∀ s ∈ y, ∃ a, s = NormalSimSym.work a := by
    intro s hs
    have hm : s ∈ u.map .work := by
      rw [heq]; exact List.mem_append_right _ hs
    rcases List.mem_map.mp hm with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have lift : ∀ l : List (NormalSimSym α n), (∀ s ∈ l, ∃ a, s = .work a) →
      ∃ l' : List α, l = l'.map .work := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons hd tl ih =>
      intro hall
      obtain ⟨a, rfl⟩ := hall hd List.mem_cons_self
      obtain ⟨tl', rfl⟩ := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
      exact ⟨a :: tl', rfl⟩
  obtain ⟨x', rfl⟩ := lift x hx
  obtain ⟨y', rfl⟩ := lift y hy
  refine ⟨x', y', rfl, rfl, map_work_inj (n := n) ?_⟩
  simpa [List.map_append, List.append_assoc] using heq

private theorem list_map_work_cons_left {α : Type} {n : Nat} {x : List (NormalSimSym α n)}
    {a : α} {u : List α} (h : u.map .work = x ++ [.work a]) :
    ∃ x' : List α, x = x'.map .work ∧ u = x' ++ [a] := by
  obtain ⟨x', y', rfl, hy, hu⟩ := list_map_work_append_split (v := [a]) (y := []) (by simpa using h)
  cases y' with
  | nil => exact ⟨x', rfl, by simpa using hu⟩
  | cons _ _ => simp at hy

private theorem list_map_work_cons_right {α : Type} {n : Nat} {y : List (NormalSimSym α n)}
    {a : α} {u : List α} (h : u.map .work = .work a :: y) :
    ∃ y' : List α, y = y'.map .work ∧ u = a :: y' := by
  cases u with
  | nil => simp at h
  | cons hd tl =>
    simp only [List.map_cons, List.cons.injEq] at h
    cases NormalSimSym.work.inj h.1
    exact ⟨tl, h.2.symm, rfl⟩

/-- Five-phase soundness invariant for `normalToSemiThue N`. -/
private inductive NormalSimInv {α : Type} (N : PostNormalSys α) :
    List (NormalSimSym α N.rules.length) → Prop where
  | idle (w : List α) (hw : NormalDerives N w) :
      NormalSimInv N (.leftMark :: w.map .work ++ [.rightMark])
  | carrying (i : Fin N.rules.length) (pre suf : List α)
      (hw : NormalDerives N (N.rules[i].lhs ++ pre ++ suf)) :
      NormalSimInv N (.leftBusy :: pre.map .work ++ [.carry i] ++ suf.map .work ++ [.rightMark])
  | acking (pre suf : List α) (hw : NormalDerives N (pre ++ suf)) :
      NormalSimInv N (.leftBusy :: pre.map .work ++ [.ack] ++ suf.map .work ++ [.rightMark])
  | scanning (done rest : List α) (hw : NormalDerives N (done ++ rest)) :
      NormalSimInv N (done.map .orig ++ [.scan] ++ rest.map .work ++ [.rightMark])
  | finished (w : List α) (hw : NormalDerives N w) :
      NormalSimInv N (w.map .orig)

private theorem normalToSemiThue_step_inv {α : Type} [Fintype α] [DecidableEq α]
    (N : PostNormalSys α) {W₁ W₂ : List (NormalSimSym α N.rules.length)}
    (hinv : NormalSimInv N W₁) (hstep : SemiThueStep (normalToSemiThue N) W₁ W₂) :
    NormalSimInv N W₂ := by
  rcases hstep with ⟨r, hr, x, y, hW₁, rfl⟩
  simp only [normalToSemiThue, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_and, List.not_mem_nil,
    or_false] at hr
  -- Dispatch on which rule family `r` belongs to.
  rcases hr with ((((((⟨i, rfl⟩ | ⟨i, a, rfl⟩) | ⟨i, rfl⟩) | ⟨a, rfl⟩) | (rfl | rfl)) | ⟨a, rfl⟩) | rfl)
  · -- Rule: `[leftMark] ++ lhs.map work → [leftBusy, carry i]`
    cases hinv with
    | idle w hw =>
      have hlm : (NormalSimSym.leftMark (α := α) (n := N.rules.length)) ∉
          (w.map .work ++ [.rightMark]) := by
        simp [not_mem_map_work]
      have hsplit : x ++ .leftMark :: (N.rules[i].lhs.map .work ++ y) =
          [] ++ .leftMark :: (w.map .work ++ [.rightMark]) := by
        simpa [List.append_assoc] using hW₁.symm
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, true_and] at hsplit
        have hrm₁ : (NormalSimSym.rightMark (α := α) (n := N.rules.length)) ∉
            (N.rules[i].lhs.map .work) :=
          not_mem_map_work _ (fun _ h => by cases h) _
        -- `rightMark` must lie at the end of `y`, so `y = suf.map work ++ [rightMark]`.
        have hy_end : ∃ suf : List α, y = suf.map .work ++ [.rightMark] ∧
            w = N.rules[i].lhs ++ suf := by
          have hmem_rm : NormalSimSym.rightMark ∈ y := by
            have h1 : NormalSimSym.rightMark ∈ N.rules[i].lhs.map .work ++ y := by
              rw [hsplit]; simp
            rcases List.mem_append.mp h1 with h2 | h2
            · exact False.elim (hrm₁ h2)
            · exact h2
          obtain ⟨y₁, y₂, rfl⟩ := List.append_of_mem hmem_rm
          have hrm_w : (NormalSimSym.rightMark (α := α) (n := N.rules.length)) ∉ w.map .work :=
            not_mem_map_work _ (fun _ h => by cases h) _
          have hrm_y₁ : (NormalSimSym.rightMark (α := α) (n := N.rules.length)) ∉
              N.rules[i].lhs.map .work ++ y₁ := by
            intro hm
            rcases List.mem_append.mp hm with h2 | h2
            · exact hrm₁ h2
            · -- `w.map work ++ [rightMark]` has only one `rightMark`, so `y₁` cannot contain one.
              have hcnt := congrArg (List.count NormalSimSym.rightMark) hsplit
              have hcR : List.count (NormalSimSym.rightMark (α := α) (n := N.rules.length))
                  (w.map .work ++ [.rightMark]) = 1 := by
                rw [List.count_append, List.count_eq_zero.mpr hrm_w]; rfl
              rw [hcR] at hcnt
              have hge2 : 2 ≤ List.count NormalSimSym.rightMark
                  (N.rules[i].lhs.map .work ++ (y₁ ++ .rightMark :: y₂)) := by
                rw [List.count_append, List.count_append, List.count_cons_self]
                have hpos : 1 ≤ List.count NormalSimSym.rightMark y₁ :=
                  List.count_pos_iff.mpr h2
                omega
              omega
          have hsplit' : (N.rules[i].lhs.map .work ++ y₁) ++
              (NormalSimSym.rightMark (α := α) (n := N.rules.length)) :: y₂ =
              w.map .work ++ (NormalSimSym.rightMark (α := α) (n := N.rules.length)) :: [] := by
            simpa [List.append_assoc] using hsplit
          obtain ⟨hpre, hpost⟩ := split_unique_marker hrm_y₁ hrm_w hsplit'
          subst hpost
          obtain ⟨x', suf, hx', hsuf, hw'⟩ := list_map_work_append_split
            (u := w) (v := N.rules[i].lhs) (x := []) (y := y₁) (by simpa using hpre.symm)
          cases x' with
          | nil => exact ⟨suf, by simp [hsuf], by simpa using hw'⟩
          | cons _ _ => simp at hx'
        obtain ⟨suf, rfl, rfl⟩ := hy_end
        simpa [List.append_assoc] using NormalSimInv.carrying i [] suf (by simpa using hw)
      | cons hd tl =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        have hmem : (NormalSimSym.leftMark (α := α) (n := N.rules.length)) ∈
            w.map .work ++ [.rightMark] := by
          rw [← hsplit.2]; simp
        exact False.elim (hlm hmem)
    | carrying _ _ _ _ | acking _ _ _ | scanning _ _ _ | finished _ _ =>
      have hm : (NormalSimSym.leftMark (α := α) (n := N.rules.length)) ∈
          x ++ (.leftMark :: N.rules[i].lhs.map .work) ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[carry i, work a] → [work a, carry i]`
    cases hinv with
    | carrying j pre suf hw =>
      have hc₁ : NormalSimSym.carry i ∉ (NormalSimSym.leftBusy :: pre.map .work) := by
        simp [not_mem_map_work]
      have hmem : NormalSimSym.carry i ∈
          (.leftBusy :: pre.map .work ++ [.carry j] ++ suf.map .work ++ [.rightMark]) := by
        rw [hW₁]; simp
      have hij : i = j := by
        simp [not_mem_map_work] at hmem
        exact hmem
      subst hij
      have hcnt : List.count (NormalSimSym.carry i)
          (.leftBusy :: pre.map .work ++ [.carry i] ++ suf.map .work ++ [.rightMark]) = 1 := by
        have h1 : NormalSimSym.carry i ∉ pre.map .work := not_mem_map_work _ (fun _ h => by cases h) _
        have h2 : NormalSimSym.carry i ∉ suf.map .work := not_mem_map_work _ (fun _ h => by cases h) _
        simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
      have hc₂ : NormalSimSym.carry i ∉ x := by
        intro hx
        have hcW := congrArg (List.count (NormalSimSym.carry i)) hW₁
        dsimp only at hcW
        rw [hcnt] at hcW
        have hge : 2 ≤ List.count (NormalSimSym.carry i) (x ++ [.carry i, .work a] ++ y) := by
          simp only [List.count_append, List.count_cons_self]
          have := List.count_pos_iff.mpr hx
          omega
        omega
      have hW₁' : (.leftBusy :: pre.map .work) ++ .carry i :: (suf.map .work ++ [.rightMark]) =
          x ++ .carry i :: (.work a :: y) := by
        simpa [List.append_assoc] using hW₁
      obtain ⟨hx, hy⟩ := split_unique_marker hc₁ hc₂ hW₁'
      cases suf with
      | nil => simp at hy
      | cons b suf' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hy
        cases NormalSimSym.work.inj hy.1
        rw [← hx, ← hy.2]
        simpa [List.map_append, List.append_assoc] using
          NormalSimInv.carrying i (pre ++ [a]) suf' (by simpa [List.append_assoc] using hw)
    | idle _ _ | acking _ _ _ | scanning _ _ _ | finished _ _ =>
      have hm : NormalSimSym.carry i ∈ x ++ [.carry i, .work a] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[carry i, rightMark] → rhs.map work ++ [ack, rightMark]`
    cases hinv with
    | carrying j pre suf hw =>
      have hmem : NormalSimSym.carry i ∈
          (.leftBusy :: pre.map .work ++ [.carry j] ++ suf.map .work ++ [.rightMark]) := by
        rw [hW₁]; simp
      have hij : i = j := by
        simp [not_mem_map_work] at hmem
        exact hmem
      subst hij
      have hc₁ : NormalSimSym.carry i ∉ (NormalSimSym.leftBusy :: pre.map .work) := by
        simp [not_mem_map_work]
      have hcnt : List.count (NormalSimSym.carry i)
          (.leftBusy :: pre.map .work ++ [.carry i] ++ suf.map .work ++ [.rightMark]) = 1 := by
        have h1 : NormalSimSym.carry i ∉ pre.map .work := not_mem_map_work _ (fun _ h => by cases h) _
        have h2 : NormalSimSym.carry i ∉ suf.map .work := not_mem_map_work _ (fun _ h => by cases h) _
        simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
      have hc₂ : NormalSimSym.carry i ∉ x := by
        intro hx
        have hcW := congrArg (List.count (NormalSimSym.carry i)) hW₁
        dsimp only at hcW
        rw [hcnt] at hcW
        have hge : 2 ≤ List.count (NormalSimSym.carry i) (x ++ [.carry i, .rightMark] ++ y) := by
          simp only [List.count_append, List.count_cons_self]
          have := List.count_pos_iff.mpr hx
          omega
        omega
      have hW₁' : (.leftBusy :: pre.map .work) ++ .carry i :: (suf.map .work ++ [.rightMark]) =
          x ++ .carry i :: (.rightMark :: y) := by
        simpa [List.append_assoc] using hW₁
      obtain ⟨hx, hy⟩ := split_unique_marker hc₁ hc₂ hW₁'
      cases suf with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hy
        rw [← hx, ← hy]
        have hstepN : NormalDerives N (pre ++ N.rules[i].rhs) :=
          NormalDerives.step (by simpa [List.append_assoc] using hw)
            ⟨N.rules[i], List.getElem_mem i.isLt, pre, rfl, rfl⟩
        simpa [List.map_append, List.append_assoc] using
          NormalSimInv.acking (pre ++ N.rules[i].rhs) [] (by simpa using hstepN)
      | cons b suf' =>
        simp at hy
    | idle _ _ | acking _ _ _ | scanning _ _ _ | finished _ _ =>
      have hm : NormalSimSym.carry i ∈ x ++ [.carry i, .rightMark] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[work a, ack] → [ack, work a]`
    cases hinv with
    | acking pre suf hw =>
      have ha₁ : (NormalSimSym.ack (α := α) (n := N.rules.length)) ∉
          (NormalSimSym.leftBusy :: pre.map .work) := by
        simp [not_mem_map_work]
      have hcnt : List.count (NormalSimSym.ack (α := α) (n := N.rules.length))
          (.leftBusy :: pre.map .work ++ [.ack] ++ suf.map .work ++ [.rightMark]) = 1 := by
        have h1 : (NormalSimSym.ack (α := α) (n := N.rules.length)) ∉ pre.map .work :=
          not_mem_map_work _ (fun _ h => by cases h) _
        have h2 : (NormalSimSym.ack (α := α) (n := N.rules.length)) ∉ suf.map .work :=
          not_mem_map_work _ (fun _ h => by cases h) _
        simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
      have ha₂ : NormalSimSym.ack ∉ (x ++ [.work a]) := by
        intro hx
        have hcW := congrArg (List.count (NormalSimSym.ack (α := α) (n := N.rules.length))) hW₁
        dsimp only at hcW
        rw [hcnt] at hcW
        have hge : 2 ≤ List.count NormalSimSym.ack ((x ++ [.work a]) ++ .ack :: y) := by
          have hpos := List.count_pos_iff.mpr hx
          rw [List.count_append, List.count_cons_self]
          omega
        have hW' : x ++ [.work a, .ack] ++ y = (x ++ [.work a]) ++ .ack :: y := by
          simp [List.append_assoc]
        rw [hW'] at hcW
        omega
      have hW₁' : (.leftBusy :: pre.map .work) ++ .ack :: (suf.map .work ++ [.rightMark]) =
          (x ++ [.work a]) ++ .ack :: y := by
        simpa [List.append_assoc] using hW₁
      obtain ⟨hx, hy⟩ := split_unique_marker ha₁ ha₂ hW₁'
      cases x with
      | nil => simp at hx
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hx
        obtain ⟨rfl, htl⟩ := hx
        obtain ⟨pre', rfl, rfl⟩ := list_map_work_cons_left htl
        rw [← hy]
        simpa [List.append_assoc] using
          NormalSimInv.acking pre' (a :: suf) (by simpa [List.append_assoc] using hw)
    | idle _ _ | carrying _ _ _ _ | scanning _ _ _ | finished _ _ =>
      have hm : (NormalSimSym.ack (α := α) (n := N.rules.length)) ∈ x ++ [.work a, .ack] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[leftBusy, ack] → [leftMark]`
    cases hinv with
    | acking pre suf hw =>
      have hlb : (NormalSimSym.leftBusy (α := α) (n := N.rules.length)) ∉
          (pre.map .work ++ [.ack] ++ suf.map .work ++ [.rightMark]) := by
        simp [not_mem_map_work]
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
        cases pre with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq,
            true_and] at hW₁
          rw [← hW₁]
          simpa using NormalSimInv.idle suf (by simpa using hw)
        | cons _ _ => simp at hW₁
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hW₁
        have hm : (NormalSimSym.leftBusy (α := α) (n := N.rules.length)) ∈
            (pre.map .work ++ [.ack] ++ suf.map .work ++ [.rightMark]) := by
          rw [hW₁.2]; simp
        exact False.elim (hlb hm)
    | idle _ _ | carrying _ _ _ _ | scanning _ _ _ | finished _ _ =>
      have hm : (NormalSimSym.ack (α := α) (n := N.rules.length)) ∈ x ++ [.leftBusy, .ack] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[leftMark] → [scan]`
    cases hinv with
    | idle w hw =>
      have hlm : (NormalSimSym.leftMark (α := α) (n := N.rules.length)) ∉
          (w.map .work ++ [.rightMark]) := by
        simp [not_mem_map_work]
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
        rw [← hW₁]
        simpa [List.append_assoc] using NormalSimInv.scanning [] w (by simpa using hw)
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hW₁
        have hm : (NormalSimSym.leftMark (α := α) (n := N.rules.length)) ∈
            w.map .work ++ [.rightMark] := by rw [hW₁.2]; simp
        exact False.elim (hlm hm)
    | carrying _ _ _ _ | acking _ _ _ | scanning _ _ _ | finished _ _ =>
      have hm : (NormalSimSym.leftMark (α := α) (n := N.rules.length)) ∈ x ++ [.leftMark] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[scan, work a] → [orig a, scan]`
    cases hinv with
    | scanning done rest hw =>
      have hs₁ : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∉ done.map .orig :=
        not_mem_map_orig _ (fun _ h => by cases h) _
      have hcnt : List.count (NormalSimSym.scan (α := α) (n := N.rules.length))
          (done.map .orig ++ [.scan] ++ rest.map .work ++ [.rightMark]) = 1 := by
        have h1 : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∉ done.map .orig :=
          not_mem_map_orig _ (fun _ h => by cases h) _
        have h2 : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∉ rest.map .work :=
          not_mem_map_work _ (fun _ h => by cases h) _
        simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
      have hs₂ : NormalSimSym.scan ∉ x := by
        intro hx
        have hcW := congrArg (List.count (NormalSimSym.scan (α := α) (n := N.rules.length))) hW₁
        dsimp only at hcW
        rw [hcnt] at hcW
        have hge : 2 ≤ List.count NormalSimSym.scan (x ++ [.scan, .work a] ++ y) := by
          simp only [List.count_append, List.count_cons_self]
          have := List.count_pos_iff.mpr hx
          omega
        omega
      have hW₁' : done.map .orig ++ .scan :: (rest.map .work ++ [.rightMark]) =
          x ++ .scan :: (.work a :: y) := by
        simpa [List.append_assoc] using hW₁
      obtain ⟨hx, hy⟩ := split_unique_marker hs₁ hs₂ hW₁'
      cases rest with
      | nil => simp at hy
      | cons b rest' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hy
        cases NormalSimSym.work.inj hy.1
        rw [← hx, ← hy.2]
        simpa [List.map_append, List.append_assoc] using
          NormalSimInv.scanning (done ++ [a]) rest' (by simpa [List.append_assoc] using hw)
    | idle _ _ | carrying _ _ _ _ | acking _ _ _ | finished _ _ =>
      have hm : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∈ x ++ [.scan, .work a] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm
  · -- Rule: `[scan, rightMark] → []`
    cases hinv with
    | scanning done rest hw =>
      have hs₁ : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∉ done.map .orig :=
        not_mem_map_orig _ (fun _ h => by cases h) _
      have hcnt : List.count (NormalSimSym.scan (α := α) (n := N.rules.length))
          (done.map .orig ++ [.scan] ++ rest.map .work ++ [.rightMark]) = 1 := by
        have h1 : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∉ done.map .orig :=
          not_mem_map_orig _ (fun _ h => by cases h) _
        have h2 : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∉ rest.map .work :=
          not_mem_map_work _ (fun _ h => by cases h) _
        simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
      have hs₂ : NormalSimSym.scan ∉ x := by
        intro hx
        have hcW := congrArg (List.count (NormalSimSym.scan (α := α) (n := N.rules.length))) hW₁
        dsimp only at hcW
        rw [hcnt] at hcW
        have hge : 2 ≤ List.count NormalSimSym.scan (x ++ [.scan, .rightMark] ++ y) := by
          simp only [List.count_append, List.count_cons_self]
          have := List.count_pos_iff.mpr hx
          omega
        omega
      have hW₁' : done.map .orig ++ .scan :: (rest.map .work ++ [.rightMark]) =
          x ++ .scan :: (.rightMark :: y) := by
        simpa [List.append_assoc] using hW₁
      obtain ⟨hx, hy⟩ := split_unique_marker hs₁ hs₂ hW₁'
      cases rest with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hy
        rw [← hx, ← hy]
        simpa using NormalSimInv.finished done (by simpa using hw)
      | cons _ _ => simp at hy
    | idle _ _ | carrying _ _ _ _ | acking _ _ _ | finished _ _ =>
      have hm : (NormalSimSym.scan (α := α) (n := N.rules.length)) ∈ x ++ [.scan, .rightMark] ++ y := by simp
      rw [← hW₁] at hm
      simp [not_mem_map_work, not_mem_map_orig] at hm

private theorem normalToSemiThue_carry_sweep {α : Type} [Fintype α] [DecidableEq α]
    (N : PostNormalSys α) (i : Fin N.rules.length) (pre suf : List α) :
    SemiThueReach (normalToSemiThue N)
      (.leftBusy :: pre.map .work ++ [.carry i] ++ suf.map .work ++ [.rightMark])
      (.leftBusy :: (pre ++ suf).map .work ++ [.carry i, .rightMark]) := by
  induction suf generalizing pre with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons a suf' ih =>
    have hstep : SemiThueStep (normalToSemiThue N)
        (.leftBusy :: pre.map .work ++ [.carry i] ++ (a :: suf').map .work ++ [.rightMark])
        (.leftBusy :: (pre ++ [a]).map .work ++ [.carry i] ++ suf'.map .work ++ [.rightMark]) := by
      refine ⟨{ lhs := [.carry i, .work a], rhs := [.work a, .carry i] }, ?_,
        .leftBusy :: pre.map .work, suf'.map .work ++ [.rightMark], ?_, ?_⟩
      · simp [normalToSemiThue]
      · simp [List.append_assoc]
      · simp [List.map_append, List.append_assoc]
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.append_assoc] using ih (pre ++ [a])

private theorem normalToSemiThue_ack_sweep {α : Type} [Fintype α] [DecidableEq α]
    (N : PostNormalSys α) (pre suf : List α) :
    SemiThueReach (normalToSemiThue N)
      (.leftBusy :: pre.map .work ++ [.ack] ++ suf.map .work ++ [.rightMark])
      (.leftBusy :: [.ack] ++ (pre ++ suf).map .work ++ [.rightMark]) := by
  induction pre using List.reverseRecOn generalizing suf with
  | nil => simpa using Relation.ReflTransGen.refl
  | append_singleton pre' a ih =>
    have hstep : SemiThueStep (normalToSemiThue N)
        (.leftBusy :: (pre' ++ [a]).map .work ++ [.ack] ++ suf.map .work ++ [.rightMark])
        (.leftBusy :: pre'.map .work ++ [.ack] ++ (a :: suf).map .work ++ [.rightMark]) := by
      refine ⟨{ lhs := [.work a, .ack], rhs := [.ack, .work a] }, ?_,
        .leftBusy :: pre'.map .work, suf.map .work ++ [.rightMark], ?_, ?_⟩
      · simp [normalToSemiThue]
      · simp [List.map_append, List.append_assoc]
      · simp [List.append_assoc]
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.append_assoc] using ih (a :: suf)

private theorem normalToSemiThue_scan_sweep {α : Type} [Fintype α] [DecidableEq α]
    (N : PostNormalSys α) (done rest : List α) :
    SemiThueReach (normalToSemiThue N)
      (done.map .orig ++ [.scan] ++ rest.map .work ++ [.rightMark])
      ((done ++ rest).map .orig ++ [.scan, .rightMark]) := by
  induction rest generalizing done with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons a rest' ih =>
    have hstep : SemiThueStep (normalToSemiThue N)
        (done.map .orig ++ [.scan] ++ (a :: rest').map .work ++ [.rightMark])
        ((done ++ [a]).map .orig ++ [.scan] ++ rest'.map .work ++ [.rightMark]) := by
      refine ⟨{ lhs := [.scan, .work a], rhs := [.orig a, .scan] }, ?_,
        done.map .orig, rest'.map .work ++ [.rightMark], ?_, ?_⟩
      · simp [normalToSemiThue]
      · simp [List.append_assoc]
      · simp [List.map_append, List.append_assoc]
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.append_assoc] using ih (done ++ [a])

/-- Exact simulation theorem: `normalToSemiThue N` derives `w.map orig` if and only if `N`
derives `w`. -/
theorem normalToSemiThue_derives_iff {α : Type} [Fintype α] [DecidableEq α]
    (N : PostNormalSys α) (w : List α) :
    SemiThueDerives (normalToSemiThue N) (w.map .orig) ↔ NormalDerives N w := by
  constructor
  · intro h
    have hinv : ∀ W, SemiThueDerives (normalToSemiThue N) W → NormalSimInv N W := by
      intro W hW
      induction hW with
      | axiom_mem hax =>
        rcases List.mem_map.mp hax with ⟨w₀, hw₀, rfl⟩
        exact NormalSimInv.idle w₀ (NormalDerives.axiom_mem hw₀)
      | step _ hstep ih =>
        exact normalToSemiThue_step_inv N ih hstep
    have hfinal := hinv (w.map .orig) h
    generalize hW : w.map (NormalSimSym.orig (n := N.rules.length)) = W at hfinal
    cases hfinal with
    | finished w' hw' =>
      cases map_orig_inj hW
      exact hw'
    | idle w₀ _ =>
      have hm : NormalSimSym.leftMark ∈ w.map (NormalSimSym.orig (n := N.rules.length)) := by
        rw [hW]; simp
      exact False.elim (not_mem_map_orig _ (fun _ h' => by cases h') w hm)
    | carrying _ _ _ _ =>
      have hm : NormalSimSym.leftBusy ∈ w.map (NormalSimSym.orig (n := N.rules.length)) := by
        rw [hW]; simp
      exact False.elim (not_mem_map_orig _ (fun _ h' => by cases h') w hm)
    | acking _ _ _ =>
      have hm : NormalSimSym.leftBusy ∈ w.map (NormalSimSym.orig (n := N.rules.length)) := by
        rw [hW]; simp
      exact False.elim (not_mem_map_orig _ (fun _ h' => by cases h') w hm)
    | scanning _ _ _ =>
      have hm : NormalSimSym.scan ∈ w.map (NormalSimSym.orig (n := N.rules.length)) := by
        rw [hW]; simp
      exact False.elim (not_mem_map_orig _ (fun _ h' => by cases h') w hm)
  · intro h
    have hmarked : SemiThueDerives (normalToSemiThue N)
        (.leftMark :: w.map .work ++ [.rightMark]) := by
      induction h with
      | axiom_mem hax =>
        exact SemiThueDerives.axiom_mem (List.mem_map_of_mem hax)
      | @step w₁ w₂ _ hstep ih =>
        rcases hstep with ⟨r, hr, p, rfl, rfl⟩
        obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hr
        let i : Fin N.rules.length := ⟨idx, hlt⟩
        -- Step 1: `[leftMark] ++ lhs.map work → [leftBusy, carry i]`
        have hs1 : SemiThueStep (normalToSemiThue N)
            (.leftMark :: (N.rules[i].lhs ++ p).map .work ++ [.rightMark])
            (.leftBusy :: ([] : List α).map .work ++ [.carry i] ++ p.map .work ++ [.rightMark]) := by
          refine ⟨{ lhs := .leftMark :: N.rules[i].lhs.map .work, rhs := [.leftBusy, .carry i] },
            ?_, [], p.map .work ++ [.rightMark], ?_, ?_⟩
          · simp [normalToSemiThue]
          · simp [List.map_append, List.append_assoc]
          · simp
        have hd1 := SemiThueDerives.step ih hs1
        -- Step 2: Carry sweep to `rightMark`
        have hd2 := semiThueDerives_of_reach hd1 (normalToSemiThue_carry_sweep N i [] p)
        -- Step 3: Deposit `rhs` and spawn `ack`
        have hs3 : SemiThueStep (normalToSemiThue N)
            (.leftBusy :: ([] ++ p).map .work ++ [.carry i, .rightMark])
            (.leftBusy :: (p ++ N.rules[i].rhs).map .work ++ [.ack] ++ ([] : List α).map .work ++
              [.rightMark]) := by
          refine ⟨{ lhs := [.carry i, .rightMark],
                    rhs := N.rules[i].rhs.map .work ++ [.ack, .rightMark] },
            ?_, .leftBusy :: p.map .work, [], ?_, ?_⟩
          · simp [normalToSemiThue]
          · simp
          · simp [List.map_append, List.append_assoc]
        have hd3 := SemiThueDerives.step hd2 hs3
        -- Step 4: Return `ack` to `leftBusy`
        have hd4 := semiThueDerives_of_reach hd3 (normalToSemiThue_ack_sweep N (p ++ N.rules[i].rhs) [])
        -- Step 5: Finish `ack`
        have hs5 : SemiThueStep (normalToSemiThue N)
            (.leftBusy :: [.ack] ++ ((p ++ N.rules[i].rhs) ++ []).map .work ++ [.rightMark])
            (.leftMark :: (p ++ N.rules[i].rhs).map .work ++ [.rightMark]) := by
          refine ⟨{ lhs := [.leftBusy, .ack], rhs := [.leftMark] },
            ?_, [], (p ++ N.rules[i].rhs).map .work ++ [.rightMark], ?_, ?_⟩
          · simp [normalToSemiThue]
          · simp [List.append_assoc]
          · simp [List.append_assoc]
        exact SemiThueDerives.step hd4 hs5
    -- Extract terminal word via `[leftMark] → [scan]` + scan sweep + `[scan, rightMark] → []`
    have he1 : SemiThueStep (normalToSemiThue N)
        (.leftMark :: w.map .work ++ [.rightMark])
        (([] : List α).map .orig ++ [.scan] ++ w.map .work ++ [.rightMark]) := by
      refine ⟨{ lhs := [.leftMark], rhs := [.scan] }, ?_, [], w.map .work ++ [.rightMark], ?_, ?_⟩
      · simp [normalToSemiThue]
      · simp
      · simp
    have hd1 := SemiThueDerives.step hmarked he1
    have hd2 := semiThueDerives_of_reach hd1 (normalToSemiThue_scan_sweep N [] w)
    have he3 : SemiThueStep (normalToSemiThue N)
        (([] ++ w).map .orig ++ [.scan, .rightMark]) (w.map .orig) := by
      refine ⟨{ lhs := [.scan, .rightMark], rhs := [] }, ?_, w.map .orig, [], ?_, ?_⟩
      · simp [normalToSemiThue]
      · simp
      · simp
    exact SemiThueDerives.step hd2 he3

/-- Every Post Normal language is a Semi-Thue language (`PostNormal ⊆ SemiThue`). -/
theorem isPostNormalLang_to_isSemiThueLang {Γ : Type} {L : Set (List Γ)}
    (h : IsPostNormalLang L) : IsSemiThueLang L := by
  rcases h with ⟨α, hfin, hdec, ι, N, hinj, heq⟩
  refine ⟨NormalSimSym α N.rules.length, inferInstance, inferInstance,
    fun a => .orig (ι a), normalToSemiThue N, ?_, fun w => ?_⟩
  · intro a b hab
    exact hinj (NormalSimSym.orig.inj hab)
  · rw [heq w, ← normalToSemiThue_derives_iff N (w.map ι), List.map_map]
    rfl

/-! ## Section 5: Staged Enumeration and Exact `RE` Soundness (`postCanonical_isRE`) -/

/-- All words of length at most `n` formed from symbols in `alpha`. -/
def wordsUpTo {α : Type} (alpha : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 =>
    let prev := wordsUpTo alpha n
    prev ++ alpha.flatMap (fun a => prev.map (a :: ·))

/-- Membership characterization for `wordsUpTo`. -/
theorem mem_wordsUpTo_iff {α : Type} (alpha : List α) (n : Nat) (w : List α) :
    w ∈ wordsUpTo alpha n ↔ w.length ≤ n ∧ ∀ a ∈ w, a ∈ alpha := by
  induction n generalizing w with
  | zero =>
    simp only [wordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [wordsUpTo, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (hp | ⟨a, ha, u, hu, rfl⟩)
      · obtain ⟨hlen, hall⟩ := (ih w).mp hp
        exact ⟨Nat.le_succ_of_le hlen, hall⟩
      · obtain ⟨hlen, hall⟩ := (ih u).mp hu
        refine ⟨Nat.succ_le_succ hlen, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbu
        · exact ha
        · exact hall b hbu
    · rintro ⟨hlen, hall⟩
      cases w with
      | nil =>
        exact Or.inl ((ih []).mpr ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩)
      | cons a u =>
        refine Or.inr ⟨a, hall a List.mem_cons_self, u, ?_, rfl⟩
        exact (ih u).mpr ⟨Nat.le_of_succ_le_succ hlen, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩

/-- All lists of exact length `k` whose entries come from `xs`. -/
def listsOfLen {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 =>
    let prev := listsOfLen xs k
    xs.flatMap (fun x => prev.map (x :: ·))

/-- Membership characterization for `listsOfLen`. -/
theorem mem_listsOfLen_iff {α : Type} (xs : List α) (k : Nat) (l : List α) :
    l ∈ listsOfLen xs k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ xs := by
  induction k generalizing l with
  | zero =>
    simp only [listsOfLen, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨hlen, hall⟩ := (ih tl).mp htl
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact hx
      · exact hall y hytl
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons x tl =>
        exact ⟨x, hall x List.mem_cons_self, tl,
          (ih tl).mpr ⟨Nat.succ.inj hlen, fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

/-- One staged application of a single canonical rule `r` over all candidate variable assignments in
`envs`, keeping conclusions whose premises all appear in `prev`. -/
def applyCanonRuleStage {α : Type} [DecidableEq α] (r : CanonRule α)
    (prev : List (List α)) (envs : List (List (List α))) : List (List α) :=
  (envs.filter fun vals => r.premises.all fun p => decide (p.instantiateList vals ∈ prev)).map
    fun vals => r.conclusion.instantiateList vals

/-- One staged BFS expansion step for a Post Canonical System `S` at depth/word-length bound `n`. -/
def stepCanonStage {α : Type} [DecidableEq α] (S : PostCanonicalSys α) (alpha : List α)
    (n : Nat) (prev : List (List α)) : List (List α) :=
  let envs := listsOfLen (wordsUpTo alpha n) S.varBound
  prev ++ S.rules.flatMap (fun r => applyCanonRuleStage r prev envs)

/-- Stage `n` of the computable breadth-first derivation enumerator for a Post Canonical System. -/
def canonStage {α : Type} [DecidableEq α] (S : PostCanonicalSys α) (alpha : List α) :
    Nat → List (List α)
  | 0 => S.axioms
  | n + 1 => stepCanonStage S alpha n (canonStage S alpha n)

/-- `canonStage` is monotone in stage index `n`. -/
theorem canonStage_mono {α : Type} [DecidableEq α] (S : PostCanonicalSys α) (alpha : List α)
    {m n : Nat} (hmn : m ≤ n) {w : List α} (hw : w ∈ canonStage S alpha m) :
    w ∈ canonStage S alpha n := by
  induction hmn with
  | refl => exact hw
  | step _ ih =>
    exact List.mem_append_left _ ih

/-- Every word enumerated by `canonStage` is derivable in `S`. -/
theorem canonStage_sound {α : Type} [DecidableEq α] (S : PostCanonicalSys α) (alpha : List α)
    (n : Nat) {w : List α} (hw : w ∈ canonStage S alpha n) : CanonDerives S w := by
  induction n generalizing w with
  | zero => exact CanonDerives.axiom_mem hw
  | succ n ih =>
    simp only [canonStage, stepCanonStage, List.mem_append, List.mem_flatMap] at hw
    rcases hw with hprev | ⟨r, hr, hgen⟩
    · exact ih hprev
    · simp only [applyCanonRuleStage, List.mem_map, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq] at hgen
      rcases hgen with ⟨vals, ⟨_, hprems⟩, rfl⟩
      exact CanonDerives.apply_rule hr fun p hp => ih (hprems p hp)

private theorem le_foldl_max_rule {α : Type} (l : List (CanonRule α)) (acc : Nat) :
    acc ≤ l.foldl (fun a r => max a r.varBound) acc ∧
    ∀ r ∈ l, r.varBound ≤ l.foldl (fun a r => max a r.varBound) acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    obtain ⟨hle, hmem⟩ := ih (max acc hd.varBound)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) hle
    · exact hmem r htl

private theorem le_foldl_max_pat {α : Type} (l : List (CanonPattern α)) (acc : Nat) :
    acc ≤ l.foldl (fun a p => max a p.varBound) acc ∧
    ∀ p ∈ l, p.varBound ≤ l.foldl (fun a p => max a p.varBound) acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    obtain ⟨hle, hmem⟩ := ih (max acc hd.varBound)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) hle
    · exact hmem p htl

/-- Every derivable word appears at some finite stage of `canonStage` whenever `alpha` covers `Σ`. -/
theorem canonStage_complete {α : Type} [DecidableEq α] (S : PostCanonicalSys α) (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) {w : List α} (hw : CanonDerives S w) :
    ∃ n : Nat, w ∈ canonStage S alpha n := by
  induction hw with
  | axiom_mem hax => exact ⟨0, hax⟩
  | @apply_rule r env hr _ ih =>
    -- Collect a uniform stage bound `N_p` covering all premises of `r`.
    have hpre_bound : ∀ ps : List (CanonPattern α), (∀ p ∈ ps, ∃ n, p.instantiate env ∈ canonStage S alpha n) →
        ∃ N : Nat, ∀ p ∈ ps, p.instantiate env ∈ canonStage S alpha N := by
      intro ps
      induction ps with
      | nil => intro _; exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons p ps' ihp =>
        intro hall
        obtain ⟨n₁, hn₁⟩ := hall p List.mem_cons_self
        obtain ⟨n₂, hn₂⟩ := ihp (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        refine ⟨max n₁ n₂, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact canonStage_mono S alpha (Nat.le_max_left _ _) hn₁
        · exact canonStage_mono S alpha (Nat.le_max_right _ _) (hn₂ q hq')
    obtain ⟨N₁, hN₁⟩ := hpre_bound r.premises ih
    -- Collect a length bound `N₂` covering `env i` for all `i < S.varBound`.
    let vals : List (List α) := List.ofFn (fun i : Fin S.varBound => env i.1)
    let N₂ : Nat := vals.foldl (fun acc v => max acc v.length) 0
    have hval_le : ∀ v ∈ vals, v.length ≤ N₂ := by
      have hfold : ∀ (l : List (List α)) (acc : Nat),
          acc ≤ l.foldl (fun a v => max a v.length) acc ∧
          ∀ v ∈ l, v.length ≤ l.foldl (fun a v => max a v.length) acc := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
        | cons hd tl iht =>
          intro acc
          obtain ⟨hle, hm⟩ := iht (max acc hd.length)
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | htl
          · exact Nat.le_trans (Nat.le_max_right _ _) hle
          · exact hm v htl
      exact (hfold vals 0).2
    let N := max N₁ N₂
    refine ⟨N + 1, ?_⟩
    simp only [canonStage, stepCanonStage, List.mem_append, List.mem_flatMap]
    refine Or.inr ⟨r, hr, ?_⟩
    simp only [applyCanonRuleStage, List.mem_map, List.mem_filter, List.all_eq_true,
      decide_eq_true_eq]
    have hr_le : r.varBound ≤ S.varBound := (le_foldl_max_rule S.rules 0).2 r hr
    have hget : ∀ i < S.varBound, vals.getD i [] = env i := by
      intro i hi
      simp [vals, List.getD_eq_getElem?_getD, hi]
    refine ⟨vals, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_listsOfLen_iff]
      refine ⟨by simp [vals], fun v hv => ?_⟩
      rw [mem_wordsUpTo_iff]
      exact ⟨Nat.le_trans (hval_le v hv) (Nat.le_max_right _ _), fun a _ => halpha a⟩
    · intro p hp
      have hp_le : p.varBound ≤ S.varBound :=
        Nat.le_trans ((le_foldl_max_pat r.premises r.conclusion.varBound).2 p hp) hr_le
      have heq : p.instantiateList vals = p.instantiate env :=
        CanonPattern.instantiate_congr_lt p fun i hi => hget i (Nat.lt_of_lt_of_le hi hp_le)
      rw [heq]
      exact canonStage_mono S alpha (Nat.le_max_left _ _) (hN₁ p hp)
    · have hc_le : r.conclusion.varBound ≤ S.varBound :=
        Nat.le_trans (le_foldl_max_pat r.premises r.conclusion.varBound).1 hr_le
      exact CanonPattern.instantiate_congr_lt r.conclusion fun i hi =>
        hget i (Nat.lt_of_lt_of_le hi hc_le)

/-! ### Primitive Recursiveness of `canonStage` -/

private theorem primrec_wordsUpTo {α : Type} [Primcodable α] (alpha : List α) :
    Primrec (wordsUpTo alpha) := by
  have hstep : Primrec₂ (fun (_ : Nat) (prev : List (List α)) =>
      prev ++ alpha.flatMap (fun a => prev.map (a :: ·))) := by
    refine Primrec.list_append.comp Primrec.snd ?_
    refine Primrec.list_flatMap (Primrec.const alpha) ?_
    refine Primrec.list_map (Primrec.snd.comp Primrec.fst) ?_
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (Primrec.nat_rec₁ [[]] hstep).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [wordsUpTo, ih]

private theorem primrec_listsOfLen {α : Type} [Primcodable α] (k : Nat) :
    Primrec (fun xs : List α => listsOfLen xs k) := by
  induction k with
  | zero => exact Primrec.const [[]]
  | succ k ih =>
    refine Primrec.list_flatMap Primrec.id ?_
    refine Primrec.list_map (ih.comp Primrec.fst) ?_
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

private theorem primrec_instantiateList {α : Type} [Primcodable α] (p : CanonPattern α) :
    Primrec (p.instantiateList) := by
  have hseg : ∀ segs : List (Nat × List α),
      Primrec (fun vals : List (List α) => segs.flatMap (fun seg => vals.getD seg.1 [] ++ seg.2)) := by
    intro segs
    induction segs with
    | nil => exact Primrec.const []
    | cons seg tl ih =>
      have hhd : Primrec (fun vals : List (List α) => vals.getD seg.1 [] ++ seg.2) :=
        Primrec.list_append.comp
          ((Primrec.list_getD ([] : List α)).comp Primrec.id (Primrec.const seg.1))
          (Primrec.const seg.2)
      exact (Primrec.list_append.comp hhd ih).of_eq fun vals => by simp
  exact (Primrec.list_append.comp (Primrec.const p.head) (hseg p.segments)).of_eq fun vals => rfl

private theorem primrec_applyCanonRuleStage {α : Type} [Primcodable α] [DecidableEq α]
    (r : CanonRule α) :
    Primrec₂ (applyCanonRuleStage r) := by
  have hmemPred : PrimrecRel (fun (prev : List (List α)) (w : List α) => w ∈ prev) := by
    have heq : PrimrecRel (fun (a : List α) (b : List α) => a = b) := Primrec.eq
    exact (PrimrecRel.exists_mem_list heq).of_eq fun prev w => by
      simp
  have hpremPred : ∀ ps : List (CanonPattern α),
      PrimrecPred (fun q : List (List α) × List (List α) =>
        ∀ p ∈ ps, p.instantiateList q.2 ∈ q.1) := by
    intro ps
    induction ps with
    | nil =>
      exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp
    | cons p tl ih =>
      have hp : PrimrecPred (fun q : List (List α) × List (List α) =>
          p.instantiateList q.2 ∈ q.1) :=
        hmemPred.comp Primrec.fst ((primrec_instantiateList p).comp Primrec.snd)
      exact (hp.and ih).of_eq fun q => by simp
  have hrel : PrimrecRel (fun (vals : List (List α)) (prev : List (List α)) =>
      ∀ p ∈ r.premises, p.instantiateList vals ∈ prev) :=
    (hpremPred r.premises).comp (Primrec.snd.pair Primrec.fst)
  have hfilt : Primrec (fun q : List (List α) × List (List (List α)) =>
      q.2.filter (fun vals => decide (∀ p ∈ r.premises, p.instantiateList vals ∈ q.1))) :=
    (PrimrecRel.listFilter hrel).comp Primrec.snd Primrec.fst
  have hmapConcl : Primrec₂ (fun (_ : List (List α) × List (List (List α)))
      (vals : List (List α)) => r.conclusion.instantiateList vals) :=
    (primrec_instantiateList r.conclusion).comp Primrec.snd
  refine (Primrec.list_map hfilt hmapConcl).of_eq ?_
  intro q
  simp only [applyCanonRuleStage]
  congr 1
  apply List.filter_congr
  intro vals _
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true]

private theorem primrec_stepCanonStage {α : Type} [Primcodable α] [DecidableEq α]
    (S : PostCanonicalSys α) (alpha : List α) :
    Primrec (fun p : Nat × List (List α) => stepCanonStage S alpha p.1 p.2) := by
  have henvs : Primrec (fun n : Nat => listsOfLen (wordsUpTo alpha n) S.varBound) :=
    (primrec_listsOfLen S.varBound).comp (primrec_wordsUpTo alpha)
  have hrules : ∀ rs : List (CanonRule α),
      Primrec (fun p : Nat × List (List α) =>
        rs.flatMap (fun r => applyCanonRuleStage r p.2 (listsOfLen (wordsUpTo alpha p.1) S.varBound))) := by
    intro rs
    induction rs with
    | nil => exact Primrec.const []
    | cons r tl ih =>
      have hr := (primrec_applyCanonRuleStage r).comp Primrec.snd (henvs.comp Primrec.fst)
      exact (Primrec.list_append.comp hr ih).of_eq fun p => by simp
  exact (Primrec.list_append.comp Primrec.snd (hrules S.rules)).of_eq fun p => rfl

/-- The staged enumerator `canonStage S alpha` is primitive recursive. -/
theorem primrec_canonStage {α : Type} [Primcodable α] [DecidableEq α]
    (S : PostCanonicalSys α) (alpha : List α) :
    Primrec (canonStage S alpha) := by
  have hstep : Primrec₂ (fun (n : Nat) (prev : List (List α)) => stepCanonStage S alpha n prev) :=
    primrec_stepCanonStage S alpha
  exact (Primrec.nat_rec₁ S.axioms hstep).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [canonStage, ih]

/-- Every Post Canonical System over a finite `Primcodable` alphabet has an `REPred` derivability
predicate. -/
theorem postCanonical_derives_isRE {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
    (S : PostCanonicalSys α) : REPred (CanonDerives S) := by
  let alpha : List α := Finset.univ.toList
  have hmem : PrimrecPred (fun p : List α × Nat => p.1 ∈ canonStage S alpha p.2) := by
    have heq : PrimrecRel (fun (a : List α) (b : List α) => a = b) := Primrec.eq
    have hrel : PrimrecRel (fun (L : List (List α)) (w : List α) => w ∈ L) :=
      (PrimrecRel.exists_mem_list heq).of_eq fun L w => by
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hw; exact ⟨w, hw, rfl⟩
    exact hrel.comp ((primrec_canonStage S alpha).comp Primrec.snd) Primrec.fst
  obtain ⟨f, hfComp, hfEq⟩ := ComputablePred.computable_iff.mp hmem.computablePred
  let pred : List α → Nat →. Bool := fun w n => Part.some (f (w, n))
  have hSearch : Partrec (fun w : List α => Nat.rfind (pred w)) :=
    Partrec.rfind hfComp.partrec
  refine hSearch.dom_re.of_eq fun w => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    have htrue : f (w, n) = true := by simpa [pred, Part.mem_some_iff] using hn
    have hiff : (w ∈ canonStage S alpha n) ↔ (f (w, n) : Prop) := of_eq (congrFun hfEq (w, n))
    exact canonStage_sound S alpha n (hiff.mpr htrue)
  · intro hder
    obtain ⟨n, hn⟩ := canonStage_complete S alpha
      (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) hder
    have hiff : (w ∈ canonStage S alpha n) ↔ (f (w, n) : Prop) := of_eq (congrFun hfEq (w, n))
    refine ⟨n, ?_, fun _ => trivial⟩
    simpa [pred, Part.mem_some_iff] using hiff.mp hn

/-- Every Post Canonical System over a finite `Primcodable` alphabet generates an `REPred` terminal
language. -/
theorem postCanonical_lang_isRE {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
    (S : PostCanonicalSys α) : REPred (fun w : List α => w ∈ S.canonLang) := by
  have hterm : ComputablePred (fun w : List α => ∀ a ∈ w, a ∈ S.terminals) := by
    let tlist : List α := S.terminals.toList
    have heq : PrimrecRel (fun (a : α) (b : α) => a = b) := Primrec.eq
    have hmem : PrimrecPred (fun a : α => a ∈ tlist) :=
      ((PrimrecRel.exists_mem_list heq).comp (Primrec.const tlist) Primrec.id).of_eq fun a => by
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro ha; exact ⟨a, ha, rfl⟩
    have hall : PrimrecPred (fun w : List α => ∀ a ∈ w, a ∈ tlist) :=
      PrimrecPred.forall_mem_list hmem
    exact hall.computablePred.of_eq fun w => by simp [tlist]
  obtain ⟨ft, hftComp, hftEq⟩ := ComputablePred.computable_iff.mp hterm
  have hder := postCanonical_derives_isRE S
  have hcomb : Partrec (fun w : List α =>
      cond (ft w) (Part.assert (CanonDerives S w) fun _ => Part.some ()) Part.none) :=
    Partrec.cond hftComp hder Partrec.none
  refine hcomb.dom_re.of_eq fun w => ?_
  have hiff : (∀ a ∈ w, a ∈ S.terminals) ↔ (ft w : Prop) := of_eq (congrFun hftEq w)
  cases hft : ft w
  · simp [PostCanonicalSys.canonLang, hiff, hft]
  · simp [PostCanonicalSys.canonLang, hiff, hft, Part.dom_iff_mem, Part.mem_assert_iff]

/-- Every function from a finite `Primcodable` type to a `Primcodable` type is primitive
recursive. -/
theorem primrec_of_fintype {α β : Type} [Fintype α] [Primcodable α]
    [Primcodable β] (f : α → β) : Primrec f :=
  Primrec.dom_finite f

/-- **Exact `RE` Soundness of Post Canonical Systems (`postCanonical_isRE`):** Every language over
a finite alphabet `Γ` generated by a Post Canonical System is recursively enumerable (`REPred`). -/
theorem postCanonical_isRE {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    {L : Set (List Γ)} (h : IsPostCanonicalLang L) : REPred (fun w : List Γ => w ∈ L) := by
  rcases h with ⟨α, hfin, hdec, ι, S, _, heq⟩
  let e : α ≃ Fin (Fintype.card α) := (Fintype.truncEquivFin α).out
  let S' : PostCanonicalSys (Fin (Fintype.card α)) := S.map e
  have hRE' : REPred (CanonDerives S') := postCanonical_derives_isRE S'
  have hmap : Primrec (fun w : List Γ => w.map (fun a => e (ι a))) :=
    Primrec.list_map Primrec.id ((primrec_of_fintype (fun a => e (ι a))).comp Primrec.snd)
  have hcomp : Partrec (fun w : List Γ =>
      Part.assert (CanonDerives S' (w.map (fun a => e (ι a)))) fun _ => Part.some ()) :=
    hRE'.comp hmap.to_comp
  refine hcomp.dom_re.of_eq fun w => ?_
  rw [Part.dom_iff_mem]
  simp only [Part.mem_assert_iff, Part.mem_some_iff, S']
  rw [heq w, ← canonDerives_map_equiv e S (w.map ι), List.map_map]
  exact ⟨fun ⟨_, h', _⟩ => h', fun h' => ⟨(), h', trivial⟩⟩

/-- Every Semi-Thue language is recursively enumerable (`REPred`). -/
theorem semiThue_isRE {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    {L : Set (List Γ)} (h : IsSemiThueLang L) : REPred (fun w : List Γ => w ∈ L) :=
  postCanonical_isRE (isSemiThueLang_to_isPostCanonicalLang h)

/-- Every Post Normal language is recursively enumerable (`REPred`). -/
theorem postNormal_isRE {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    {L : Set (List Γ)} (h : IsPostNormalLang L) : REPred (fun w : List Γ => w ∈ L) :=
  postCanonical_isRE (isPostNormalLang_to_isPostCanonicalLang h)

end PNP.Post43
