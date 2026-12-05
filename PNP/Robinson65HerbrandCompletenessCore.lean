/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Robinson65UnificationLiftingCore
import Mathlib.Data.Nat.Pairing

/-!
# First-Order Semantics, Ground Resolution Completeness, & Herbrand's Theorem (Robinson 1965)

Formalizes the semantic and propositional-grounding core of J. A. Robinson,
*"A Machine-Oriented Logic Based on the Resolution Principle"*, *Journal of the ACM*
**12**(1):23–41 (January 1965), `doi:10.1145/321250.321253`, building on J. Herbrand (1930):

1. **First-Order Tarskian Semantics & Rule Soundness:**
   - First-order structures `FOStruct` (non-empty domain, function/predicate interpretations),
     clause satisfaction `SatisfiesClause` (universally quantified over all variable assignments),
     and satisfiability/unsatisfiability of arbitrary clause sets (`SatClauseSet`, `UnsatClauseSet`).
   - Substitution evaluation lemma (`evalTerm_applySubst`, `satisfiesClause_applySubst`) and
     soundness of binary factoring (`foFactor_sound`, `foFactorStar_sound`) and binary resolution
     (`foBinaryResolvent_sound`).
2. **Ground Terms, Herbrand Universe, & Herbrand Interpretations:**
   - Dedicated ground syntax (`GroundTerm`, `GroundAtom`, `GroundLit`, `GroundClause`) with
     injective embeddings into `FOTerm`/`FOAtom`/`FOLit`/`FOClause` and exact correspondence with
     ground substitutions `GroundSubst := Nat → GroundTerm`.
   - Bidirectional Herbrand bridge: `herbrandModel H` turns any Herbrand truth valuation
     `H : GroundAtom → Bool` into a genuine `FOStruct` (`evalClause_herbrandModel`), and
     `herbrandOfModel M` extracts a Herbrand valuation from any `FOStruct` (`evalClause_herbrandOfModel`).
3. **Ground Propositional Resolution Refutation Completeness (`ground_resolution_complete`):**
   - Ground resolution derivation `GroundResDerives`, soundness (`groundResDerives_sound`),
     and a constructive proof (by induction on the cardinality of distinct ground atoms via
     literal-splitting un-restriction) that every finite unsatisfiable ground clause list derives `[]`.
4. **Countable Herbrand Base & Herbrand's Theorem (`robinson65_herbrand_theorem`):**
   - Explicit injective Cantor-pairing encoding of `GroundTerm` and `GroundAtom` into `Nat`
     (`encodeGroundAtom_injective`), yielding an enumeration `enumAtom : Nat → GroundAtom`.
   - Binary semantic-tree / Kőnig compactness (`herbrand_compactness`), establishing
     **Herbrand's Theorem (`robinson65_herbrand_theorem`)**: a set `S` of first-order clauses is
     first-order unsatisfiable iff there exists a finite unsatisfiable list `S₀` of ground
     instances of clauses in `S`.
-/

namespace PNP.Robinson65HerbrandCompletenessCore

open PNP.Robinson65UnificationLiftingCore

/-! ## Section 1: First-Order Semantics & Soundness of Factoring and Resolution -/

/-- A first-order structure interpreting function and predicate symbols over a non-empty domain. -/
structure FOStruct where
  Domain : Type
  nonempty : Nonempty Domain
  evalFn : Nat → List Domain → Domain
  evalPred : Nat → List Domain → Prop

/-- Evaluate a first-order term in structure `M` under variable assignment `ρ`. -/
def evalTerm (M : FOStruct) (ρ : Nat → M.Domain) : FOTerm → M.Domain
  | .var v => ρ v
  | .app f args => M.evalFn f (evalTermList M ρ args)
where
  evalTermList (M : FOStruct) (ρ : Nat → M.Domain) : List FOTerm → List M.Domain
    | [] => []
    | t :: ts => evalTerm M ρ t :: evalTermList M ρ ts

/-- `evalTermList` agrees with `List.map (evalTerm M ρ)`. -/
theorem evalTermList_eq_map (M : FOStruct) (ρ : Nat → M.Domain) (args : List FOTerm) :
    evalTerm.evalTermList M ρ args = args.map (evalTerm M ρ) := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp [evalTerm.evalTermList, ih]

/-- Evaluate a first-order atomic formula in `M` under `ρ`. -/
def evalAtom (M : FOStruct) (ρ : Nat → M.Domain) (a : FOAtom) : Prop :=
  M.evalPred a.pred (a.args.map (evalTerm M ρ))

/-- Evaluate a signed first-order literal in `M` under `ρ`. -/
def evalLit (M : FOStruct) (ρ : Nat → M.Domain) (l : FOLit) : Prop :=
  if l.pos then evalAtom M ρ l.atom else ¬ evalAtom M ρ l.atom

/-- Evaluate a first-order clause (disjunction of literals) in `M` under `ρ`. -/
def evalClause (M : FOStruct) (ρ : Nat → M.Domain) (C : FOClause) : Prop :=
  ∃ l ∈ C, evalLit M ρ l

/-- Universal-closure satisfaction of a clause `C` in structure `M`. -/
def SatisfiesClause (M : FOStruct) (C : FOClause) : Prop :=
  ∀ ρ : Nat → M.Domain, evalClause M ρ C

/-- Satisfaction of a clause set `S` in structure `M`. -/
def SatisfiesSet (M : FOStruct) (S : CNFSet) : Prop :=
  ∀ C : FOClause, S C → SatisfiesClause M C

/-- First-order satisfiability of a clause set `S`. -/
def SatClauseSet (S : CNFSet) : Prop :=
  ∃ M : FOStruct, SatisfiesSet M S

/-- First-order unsatisfiability of a clause set `S`. -/
def UnsatClauseSet (S : CNFSet) : Prop :=
  ¬ SatClauseSet S

/-- No first-order structure satisfies the empty clause `[]`. -/
theorem not_satisfiesClause_nil (M : FOStruct) : ¬ SatisfiesClause M [] := by
  intro h
  rcases M.nonempty with ⟨d₀⟩
  rcases h (fun _ => d₀) with ⟨l, hl, _⟩
  cases hl

/-- Substitution evaluation lemma for terms. -/
theorem evalTerm_applySubst (M : FOStruct) (ρ : Nat → M.Domain) (σ : FOSubst) :
    ∀ t : FOTerm, evalTerm M ρ (applySubst σ t) = evalTerm M (fun v => evalTerm M ρ (σ v)) t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      evalTerm.evalTermList M ρ (applySubst.applySubstList σ args) =
        evalTerm.evalTermList M (fun v => evalTerm M ρ (σ v)) args) with
  | var v => rfl
  | app f args ih => simp only [applySubst, evalTerm, ih]
  | nil => rfl
  | cons hd tl ihHd ihTl => simp only [applySubst.applySubstList, evalTerm.evalTermList, ihHd, ihTl]

/-- Substitution evaluation lemma for atoms. -/
theorem evalAtom_applySubst (M : FOStruct) (ρ : Nat → M.Domain) (σ : FOSubst) (a : FOAtom) :
    evalAtom M ρ (applySubstAtom σ a) ↔ evalAtom M (fun v => evalTerm M ρ (σ v)) a := by
  cases a with
  | mk p args =>
    simp only [evalAtom, applySubstAtom, List.map_map]
    have hmap : args.map (evalTerm M ρ ∘ applySubst σ) =
        args.map (evalTerm M (fun v => evalTerm M ρ (σ v))) := by
      apply List.map_congr_left
      intro t _
      exact evalTerm_applySubst M ρ σ t
    rw [hmap]

/-- Substitution evaluation lemma for literals. -/
theorem evalLit_applySubst (M : FOStruct) (ρ : Nat → M.Domain) (σ : FOSubst) (l : FOLit) :
    evalLit M ρ (applySubstLit σ l) ↔ evalLit M (fun v => evalTerm M ρ (σ v)) l := by
  cases l with
  | mk pos a =>
    cases pos <;> simp [evalLit, applySubstLit, evalAtom_applySubst]

/-- Substitution evaluation lemma for clauses. -/
theorem evalClause_applySubst (M : FOStruct) (ρ : Nat → M.Domain) (σ : FOSubst) (C : FOClause) :
    evalClause M ρ (applySubstClause σ C) ↔ evalClause M (fun v => evalTerm M ρ (σ v)) C := by
  simp only [evalClause, applySubstClause, List.mem_map]
  constructor
  · rintro ⟨l, ⟨l₀, hl₀, rfl⟩, hsat⟩
    exact ⟨l₀, hl₀, (evalLit_applySubst M ρ σ l₀).mp hsat⟩
  · rintro ⟨l₀, hl₀, hsat⟩
    exact ⟨applySubstLit σ l₀, ⟨l₀, hl₀, rfl⟩, (evalLit_applySubst M ρ σ l₀).mpr hsat⟩

/-- Instantiation soundness: if `M` satisfies `C`, then `M` satisfies `applySubstClause σ C`. -/
theorem satisfiesClause_applySubst {M : FOStruct} {C : FOClause} (h : SatisfiesClause M C)
    (σ : FOSubst) : SatisfiesClause M (applySubstClause σ C) := by
  intro ρ
  exact (evalClause_applySubst M ρ σ C).mpr (h (fun v => evalTerm M ρ (σ v)))

/-- Soundness of one-step binary factoring `FOFactor`. -/
theorem foFactor_sound {M : FOStruct} {C C' : FOClause}
    (hC : SatisfiesClause M C) (hf : FOFactor C C') : SatisfiesClause M C' := by
  rcases hf with ⟨i, j, hi, hj, hlt, σ, hpos, hunif, rfl⟩
  have hσatom : applySubstAtom σ.toFn C[i].atom = applySubstAtom σ.toFn C[j].atom :=
    ((foUnifyAtom_spec C[i].atom C[j].atom).2 σ hunif).1
  have hσlit : applySubstLit σ.toFn C[i] = applySubstLit σ.toFn C[j] := by
    cases hci : C[i] with | mk p₁ a₁ =>
    cases hcj : C[j] with | mk p₂ a₂ =>
    simp only [hci, hcj] at hpos hσatom
    simp [applySubstLit, hpos, hσatom]
  have hequiv : ListEquiv (applySubstClause σ.toFn (C.eraseIdx j)) (applySubstClause σ.toFn C) :=
    listEquiv_applySubst_eraseIdx hi hj hlt hσlit
  intro ρ
  rcases satisfiesClause_applySubst hC σ.toFn ρ with ⟨l, hl, hsat⟩
  exact ⟨l, (hequiv l).mpr hl, hsat⟩

/-- Soundness of multi-step factoring `FOFactorStar`. -/
theorem foFactorStar_sound {M : FOStruct} {C F : FOClause}
    (hC : SatisfiesClause M C) (hstar : FOFactorStar C F) : SatisfiesClause M F := by
  induction hstar with
  | refl _ => exact hC
  | step h₁ _ ih => exact ih (foFactor_sound hC h₁)

/-- Soundness of standardized-apart binary resolution `FOBinaryResolvent`. -/
theorem foBinaryResolvent_sound {M : FOStruct} {C₁ C₂ R : FOClause}
    (hC₁ : SatisfiesClause M C₁) (hC₂ : SatisfiesClause M C₂)
    (hres : FOBinaryResolvent C₁ C₂ R) : SatisfiesClause M R := by
  rcases hres with ⟨i, j, hi, hj, σ, hcompl, hunif, rfl⟩
  have hσatom : applySubstAtom σ.toFn (renameLeft C₁)[i].atom =
      applySubstAtom σ.toFn (renameRight C₂)[j].atom :=
    ((foUnifyAtom_spec _ _).2 σ hunif).1
  intro ρ
  let ρ' : Nat → M.Domain := fun v => evalTerm M ρ (σ.toFn v)
  have h1 : evalClause M ρ (applySubstClause σ.toFn (renameLeft C₁)) :=
    satisfiesClause_applySubst (satisfiesClause_applySubst hC₁ _) σ.toFn ρ
  have h2 : evalClause M ρ (applySubstClause σ.toFn (renameRight C₂)) :=
    satisfiesClause_applySubst (satisfiesClause_applySubst hC₂ _) σ.toFn ρ
  rcases h1 with ⟨l₁, hl₁, hsat₁⟩
  rcases List.mem_map.mp hl₁ with ⟨l₁₀, hl₁₀, rfl⟩
  rcases List.getElem_of_mem hl₁₀ with ⟨k₁, hk₁, rfl⟩
  by_cases hk₁i : k₁ = i
  · subst hk₁i
    rcases h2 with ⟨l₂, hl₂, hsat₂⟩
    rcases List.mem_map.mp hl₂ with ⟨l₂₀, hl₂₀, rfl⟩
    rcases List.getElem_of_mem hl₂₀ with ⟨k₂, hk₂, rfl⟩
    by_cases hk₂j : k₂ = j
    · subst hk₂j
      exfalso
      -- Both `applySubstLit σ (renameLeft C₁)[k₁]` and `applySubstLit σ (renameRight C₂)[k₂]`
      -- evaluate to true, yet they have the same atom and opposite polarities!
      cases hp : (renameRight C₂)[k₂].pos
      · have hp₁ : (renameLeft C₁)[k₁].pos = true := by rw [hcompl, hp]; rfl
        have ha₁ : evalAtom M ρ (applySubstAtom σ.toFn (renameLeft C₁)[k₁].atom) := by
          simpa [evalLit, applySubstLit, hp₁] using hsat₁
        have ha₂ : ¬ evalAtom M ρ (applySubstAtom σ.toFn (renameRight C₂)[k₂].atom) := by
          simpa [evalLit, applySubstLit, hp] using hsat₂
        exact ha₂ (hσatom ▸ ha₁)
      · have hp₁ : (renameLeft C₁)[k₁].pos = false := by rw [hcompl, hp]; rfl
        have ha₁ : ¬ evalAtom M ρ (applySubstAtom σ.toFn (renameLeft C₁)[k₁].atom) := by
          simpa [evalLit, applySubstLit, hp₁] using hsat₁
        have ha₂ : evalAtom M ρ (applySubstAtom σ.toFn (renameRight C₂)[k₂].atom) := by
          simpa [evalLit, applySubstLit, hp] using hsat₂
        exact ha₁ (hσatom.symm ▸ ha₂)
    · refine ⟨applySubstLit σ.toFn (renameRight C₂)[k₂], ?_, hsat₂⟩
      rw [applySubstClause, List.mem_map]
      refine ⟨(renameRight C₂)[k₂], List.mem_append_right _ ?_, rfl⟩
      exact (mem_eraseIdx_iff (renameRight C₂) j hj _).mpr ⟨k₂, hk₂, hk₂j, rfl⟩
  · refine ⟨applySubstLit σ.toFn (renameLeft C₁)[k₁], ?_, hsat₁⟩
    rw [applySubstClause, List.mem_map]
    refine ⟨(renameLeft C₁)[k₁], List.mem_append_left _ ?_, rfl⟩
    exact (mem_eraseIdx_iff (renameLeft C₁) i hi _).mpr ⟨k₁, hk₁, hk₁i, rfl⟩

/-! ## Section 2: Ground Terms, Ground Clauses, & Herbrand Interpretations -/

/-- A variable-free (ground) first-order term in the Herbrand universe. -/
inductive GroundTerm : Type where
  | app (f : Nat) (args : List GroundTerm)
deriving Repr

/-- Structural decidable equality on ground terms. -/
def GroundTerm.decEq : (s t : GroundTerm) → Decidable (s = t)
  | .app f xs, .app g ys =>
    if hf : f = g then
      match decEqList xs ys with
      | isTrue hxy => isTrue (by rw [hf, hxy])
      | isFalse hxy => isFalse (fun h => hxy (GroundTerm.app.inj h).2)
    else isFalse (fun h => hf (GroundTerm.app.inj h).1)
where
  decEqList : (xs ys : List GroundTerm) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
      match GroundTerm.decEq x y, decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hx, _ => isFalse (fun h => hx (List.cons.inj h).1)
      | _, isFalse hxs => isFalse (fun h => hxs (List.cons.inj h).2)

instance : DecidableEq GroundTerm := GroundTerm.decEq

/-- Embed a ground term into `FOTerm`. -/
def GroundTerm.toFOTerm : GroundTerm → FOTerm
  | .app f args => .app f (toFOTermList args)
where
  toFOTermList : List GroundTerm → List FOTerm
    | [] => []
    | t :: ts => t.toFOTerm :: toFOTermList ts

/-- `toFOTermList` agrees with `List.map GroundTerm.toFOTerm`. -/
theorem GroundTerm.toFOTermList_eq_map (args : List GroundTerm) :
    GroundTerm.toFOTerm.toFOTermList args = args.map GroundTerm.toFOTerm := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp [GroundTerm.toFOTerm.toFOTermList, ih]

/-- `GroundTerm.toFOTerm` is injective. -/
theorem GroundTerm.toFOTerm_injective : Function.Injective GroundTerm.toFOTerm := by
  intro s
  induction s using GroundTerm.rec (motive_2 := fun xs =>
      ∀ ys : List GroundTerm,
        GroundTerm.toFOTerm.toFOTermList xs = GroundTerm.toFOTerm.toFOTermList ys → xs = ys) with
  | app f xs ih =>
    intro t ht
    cases t with
    | app g ys =>
      simp only [GroundTerm.toFOTerm, FOTerm.app.injEq] at ht
      rw [ht.1, ih ys ht.2]
  | nil =>
    rename_i ys h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [GroundTerm.toFOTerm.toFOTermList] at h
  | cons hd tl ihHd ihTl =>
    rename_i ys h
    cases ys with
    | nil => simp [GroundTerm.toFOTerm.toFOTermList] at h
    | cons y ys' =>
      simp only [GroundTerm.toFOTerm.toFOTermList, List.cons.injEq] at h
      rw [ihHd h.1, ihTl ys' h.2]

/-- A ground atomic formula `P(g₁, ..., gₖ)` in the Herbrand base. -/
structure GroundAtom where
  pred : Nat
  args : List GroundTerm
deriving DecidableEq, Repr

/-- Embed a ground atom into `FOAtom`. -/
def GroundAtom.toFOAtom (a : GroundAtom) : FOAtom :=
  ⟨a.pred, a.args.map GroundTerm.toFOTerm⟩

/-- `GroundAtom.toFOAtom` is injective. -/
theorem GroundAtom.toFOAtom_injective : Function.Injective GroundAtom.toFOAtom := by
  rintro ⟨p₁, xs⟩ ⟨p₂, ys⟩ h
  simp only [GroundAtom.toFOAtom, FOAtom.mk.injEq] at h
  have hxy : xs = ys := List.map_injective_iff.mpr GroundTerm.toFOTerm_injective h.2
  rw [h.1, hxy]

/-- A signed ground literal. -/
structure GroundLit where
  pos : Bool
  atom : GroundAtom
deriving DecidableEq, Repr

/-- Embed a ground literal into `FOLit`. -/
def GroundLit.toFOLit (l : GroundLit) : FOLit :=
  ⟨l.pos, l.atom.toFOAtom⟩

/-- `GroundLit.toFOLit` is injective. -/
theorem GroundLit.toFOLit_injective : Function.Injective GroundLit.toFOLit := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  simp only [GroundLit.toFOLit, FOLit.mk.injEq] at h
  rw [h.1, GroundAtom.toFOAtom_injective h.2]

/-- A finite ground clause. -/
abbrev GroundClause := List GroundLit

/-- Embed a ground clause into `FOClause`. -/
def GroundClause.toFOClause (C : GroundClause) : FOClause :=
  C.map GroundLit.toFOLit

/-- A ground substitution mapping every variable to a ground term in the Herbrand universe. -/
abbrev GroundSubst := Nat → GroundTerm

/-- Convert a `GroundSubst` into a general `FOSubst`. -/
def GroundSubst.toFOSubst (gσ : GroundSubst) : FOSubst :=
  fun v => (gσ v).toFOTerm

/-- Apply a ground substitution to a first-order term, yielding a `GroundTerm`. -/
def groundTerm (gσ : GroundSubst) : FOTerm → GroundTerm
  | .var v => gσ v
  | .app f args => .app f (groundTermList gσ args)
where
  groundTermList (gσ : GroundSubst) : List FOTerm → List GroundTerm
    | [] => []
    | t :: ts => groundTerm gσ t :: groundTermList gσ ts

/-- `groundTermList` agrees with `List.map (groundTerm gσ)`. -/
theorem groundTermList_eq_map (gσ : GroundSubst) (args : List FOTerm) :
    groundTerm.groundTermList gσ args = args.map (groundTerm gσ) := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp [groundTerm.groundTermList, ih]

/-- Grounding commutes with `toFOTerm` and `applySubst`. -/
theorem groundTerm_toFOTerm (gσ : GroundSubst) :
    ∀ t : FOTerm, (groundTerm gσ t).toFOTerm = applySubst (GroundSubst.toFOSubst gσ) t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      GroundTerm.toFOTerm.toFOTermList (groundTerm.groundTermList gσ args) =
        applySubst.applySubstList (GroundSubst.toFOSubst gσ) args) with
  | var v => rfl
  | app f args ih => simp only [groundTerm, GroundTerm.toFOTerm, applySubst, ih]
  | nil => rfl
  | cons hd tl ihHd ihTl =>
    simp only [groundTerm.groundTermList, GroundTerm.toFOTerm.toFOTermList,
      applySubst.applySubstList, ihHd, ihTl]

/-- Apply a ground substitution to an atom. -/
def groundAtom (gσ : GroundSubst) (a : FOAtom) : GroundAtom :=
  ⟨a.pred, a.args.map (groundTerm gσ)⟩

/-- Grounding an atom commutes with `toFOAtom` and `applySubstAtom`. -/
theorem groundAtom_toFOAtom (gσ : GroundSubst) (a : FOAtom) :
    (groundAtom gσ a).toFOAtom = applySubstAtom (GroundSubst.toFOSubst gσ) a := by
  cases a with
  | mk p args =>
    simp only [groundAtom, GroundAtom.toFOAtom, applySubstAtom, List.map_map, FOAtom.mk.injEq,
      true_and]
    apply List.map_congr_left
    intro t _
    exact groundTerm_toFOTerm gσ t

/-- Apply a ground substitution to a literal. -/
def groundLit (gσ : GroundSubst) (l : FOLit) : GroundLit :=
  ⟨l.pos, groundAtom gσ l.atom⟩

/-- Grounding a literal commutes with `toFOLit` and `applySubstLit`. -/
theorem groundLit_toFOLit (gσ : GroundSubst) (l : FOLit) :
    (groundLit gσ l).toFOLit = applySubstLit (GroundSubst.toFOSubst gσ) l := by
  cases l with
  | mk pos a => simp [groundLit, GroundLit.toFOLit, applySubstLit, groundAtom_toFOAtom]

/-- Apply a ground substitution to a clause. -/
def groundClause (gσ : GroundSubst) (C : FOClause) : GroundClause :=
  C.map (groundLit gσ)

/-- Grounding a clause commutes with `toFOClause` and `applySubstClause`. -/
theorem groundClause_toFOClause (gσ : GroundSubst) (C : FOClause) :
    GroundClause.toFOClause (groundClause gσ C) = applySubstClause (GroundSubst.toFOSubst gσ) C := by
  simp only [GroundClause.toFOClause, groundClause, applySubstClause, List.map_map]
  apply List.map_congr_left
  intro l _
  exact groundLit_toFOLit gσ l

/-- Predicate asserting that `C'` is a ground instance of some clause in `S`. -/
def IsGroundInstanceOfSet (S : CNFSet) (C' : GroundClause) : Prop :=
  ∃ C : FOClause, S C ∧ ∃ gσ : GroundSubst, C' = groundClause gσ C

/-- A Herbrand interpretation assigns a Boolean truth value to every ground atom. -/
abbrev HerbrandInterp := GroundAtom → Bool

/-- Evaluate a ground literal under a Herbrand interpretation. -/
def GroundLit.eval (H : HerbrandInterp) (l : GroundLit) : Bool :=
  H l.atom == l.pos

/-- Evaluate a ground clause under a Herbrand interpretation. -/
def GroundClause.eval (H : HerbrandInterp) (C : GroundClause) : Bool :=
  C.any (fun l => l.eval H)

/-- Evaluate a finite list of ground clauses under a Herbrand interpretation. -/
def GroundCNF.eval (H : HerbrandInterp) (S₀ : List GroundClause) : Bool :=
  S₀.all (fun C => GroundClause.eval H C)

/-- Unsatisfiability of a finite ground clause list across all Herbrand interpretations. -/
def GroundUnsat (S₀ : List GroundClause) : Prop :=
  ∀ H : HerbrandInterp, GroundCNF.eval H S₀ = false

/-- Herbrand model constructed from a Herbrand interpretation `H`: domain is `GroundTerm`,
function symbols act syntactically, and predicates are evaluated by `H`. -/
def herbrandModel (H : HerbrandInterp) : FOStruct where
  Domain := GroundTerm
  nonempty := ⟨GroundTerm.app 0 []⟩
  evalFn := GroundTerm.app
  evalPred := fun p ds => H ⟨p, ds⟩ = true

/-- Evaluating a term in `herbrandModel H` under `gσ` produces `groundTerm gσ t`. -/
theorem evalTerm_herbrandModel (H : HerbrandInterp) (gσ : GroundSubst) :
    ∀ t : FOTerm, evalTerm (herbrandModel H) gσ t = groundTerm gσ t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      evalTerm.evalTermList (herbrandModel H) gσ args = groundTerm.groundTermList gσ args) with
  | var v => rfl
  | app f args ih =>
    change GroundTerm.app f (evalTerm.evalTermList (herbrandModel H) gσ args) =
      GroundTerm.app f (groundTerm.groundTermList gσ args)
    exact congrArg (GroundTerm.app f) ih
  | nil => rfl
  | cons hd tl ihHd ihTl =>
    change evalTerm (herbrandModel H) gσ hd :: evalTerm.evalTermList (herbrandModel H) gσ tl =
      groundTerm gσ hd :: groundTerm.groundTermList gσ tl
    exact congrArg₂ List.cons ihHd ihTl

/-- Evaluating a literal in `herbrandModel H` under `gσ` matches `(groundLit gσ l).eval H = true`. -/
theorem evalLit_herbrandModel (H : HerbrandInterp) (gσ : GroundSubst) (l : FOLit) :
    evalLit (herbrandModel H) gσ l ↔ (groundLit gσ l).eval H = true := by
  cases l with
  | mk pos a =>
    cases a with
    | mk p args =>
      have hmap : args.map (evalTerm (herbrandModel H) gσ) = args.map (groundTerm gσ) :=
        List.map_congr_left (fun t _ => evalTerm_herbrandModel H gσ t)
      cases pos
      · simp only [evalLit, evalAtom, Bool.false_eq_true, ↓reduceIte]
        rw [hmap]
        simp [herbrandModel, groundLit, groundAtom, GroundLit.eval]
      · simp only [evalLit, evalAtom, ↓reduceIte]
        rw [hmap]
        simp [herbrandModel, groundLit, groundAtom, GroundLit.eval]

/-- Evaluating a clause in `herbrandModel H` under `gσ` matches `(groundClause gσ C).eval H = true`. -/
theorem evalClause_herbrandModel (H : HerbrandInterp) (gσ : GroundSubst) (C : FOClause) :
    evalClause (herbrandModel H) gσ C ↔ GroundClause.eval H (groundClause gσ C) = true := by
  simp only [evalClause, GroundClause.eval, groundClause, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨l, hl, hsat⟩
    exact ⟨groundLit gσ l, ⟨l, hl, rfl⟩, (evalLit_herbrandModel H gσ l).mp hsat⟩
  · rintro ⟨gl, ⟨l, hl, rfl⟩, hsat⟩
    exact ⟨l, hl, (evalLit_herbrandModel H gσ l).mpr hsat⟩

/-- Evaluate a ground term inside an arbitrary first-order structure `M`. -/
def evalGroundTerm (M : FOStruct) : GroundTerm → M.Domain
  | .app f args => M.evalFn f (evalGroundTermList M args)
where
  evalGroundTermList (M : FOStruct) : List GroundTerm → List M.Domain
    | [] => []
    | t :: ts => evalGroundTerm M t :: evalGroundTermList M ts

/-- `evalGroundTermList` agrees with `List.map (evalGroundTerm M)`. -/
theorem evalGroundTermList_eq_map (M : FOStruct) (args : List GroundTerm) :
    evalGroundTerm.evalGroundTermList M args = args.map (evalGroundTerm M) := by
  induction args with
  | nil => rfl
  | cons hd tl ih => simp [evalGroundTerm.evalGroundTermList, ih]

/-- Evaluating `groundTerm gσ t` in `M` agrees with `evalTerm M (evalGroundTerm M ∘ gσ) t`. -/
theorem evalGroundTerm_groundTerm (M : FOStruct) (gσ : GroundSubst) :
    ∀ t : FOTerm, evalGroundTerm M (groundTerm gσ t) = evalTerm M (fun v => evalGroundTerm M (gσ v)) t := by
  intro t
  induction t using FOTerm.rec (motive_2 := fun args =>
      evalGroundTerm.evalGroundTermList M (groundTerm.groundTermList gσ args) =
        evalTerm.evalTermList M (fun v => evalGroundTerm M (gσ v)) args) with
  | var v => rfl
  | app f args ih => simp only [groundTerm, evalGroundTerm, evalTerm, ih]
  | nil => rfl
  | cons hd tl ihHd ihTl =>
    simp only [groundTerm.groundTermList, evalGroundTerm.evalGroundTermList,
      evalTerm.evalTermList, ihHd, ihTl]

/-- Extract the induced Herbrand interpretation from any first-order structure `M`. -/
noncomputable def herbrandOfModel (M : FOStruct) : HerbrandInterp :=
  fun a => @decide (M.evalPred a.pred (a.args.map (evalGroundTerm M))) (Classical.propDecidable _)

/-- Characterization of `herbrandOfModel M a = true`. -/
theorem herbrandOfModel_eq_true (M : FOStruct) (a : GroundAtom) :
    herbrandOfModel M a = true ↔ M.evalPred a.pred (a.args.map (evalGroundTerm M)) :=
  Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Characterization of `herbrandOfModel M a = false`. -/
theorem herbrandOfModel_eq_false (M : FOStruct) (a : GroundAtom) :
    herbrandOfModel M a = false ↔ ¬ M.evalPred a.pred (a.args.map (evalGroundTerm M)) :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- Every ground instance of a clause satisfied by `M` evaluates to `true` under `herbrandOfModel M`. -/
theorem evalClause_herbrandOfModel (M : FOStruct) (gσ : GroundSubst) (C : FOClause) :
    evalClause M (fun v => evalGroundTerm M (gσ v)) C ↔
      GroundClause.eval (herbrandOfModel M) (groundClause gσ C) = true := by
  have hlit : ∀ l : FOLit,
      evalLit M (fun v => evalGroundTerm M (gσ v)) l ↔
        (groundLit gσ l).eval (herbrandOfModel M) = true := by
    intro l
    cases l with
    | mk pos a =>
      cases a with
      | mk p args =>
        have hmap : (args.map (groundTerm gσ)).map (evalGroundTerm M) =
            args.map (evalTerm M (fun v => evalGroundTerm M (gσ v))) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro t _
          exact evalGroundTerm_groundTerm M gσ t
        cases pos
        · simp only [evalLit, evalAtom, groundLit, groundAtom, GroundLit.eval,
            Bool.false_eq_true, ↓reduceIte, beq_false, Bool.not_eq_true',
            herbrandOfModel_eq_false, hmap]
        · simp only [evalLit, evalAtom, groundLit, groundAtom, GroundLit.eval,
            ↓reduceIte, beq_true, herbrandOfModel_eq_true, hmap]
  simp only [evalClause, GroundClause.eval, groundClause, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨l, hl, hsat⟩
    exact ⟨groundLit gσ l, ⟨l, hl, rfl⟩, (hlit l).mp hsat⟩
  · rintro ⟨gl, ⟨l, hl, rfl⟩, hsat⟩
    exact ⟨l, hl, (hlit l).mpr hsat⟩

/-! ## Section 3: Ground Propositional Resolution & Refutation Completeness -/

/-- Ground propositional resolution derivation from a finite list of ground clauses `S₀`. -/
inductive GroundResDerives (S₀ : List GroundClause) : GroundClause → Prop where
  | axiom_ (C : GroundClause) (h : C ∈ S₀) : GroundResDerives S₀ C
  | resolve (C₁ C₂ : GroundClause) (A : GroundAtom)
      (h₁ : GroundResDerives S₀ C₁) (h₂ : GroundResDerives S₀ C₂)
      (hpos : ⟨true, A⟩ ∈ C₁) (hneg : ⟨false, A⟩ ∈ C₂) :
      GroundResDerives S₀
        (C₁.filter (fun l => l != ⟨true, A⟩) ++ C₂.filter (fun l => l != ⟨false, A⟩))

/-- Soundness of ground resolution: any derived ground clause holds in every Herbrand model of `S₀`. -/
theorem groundResDerives_sound {S₀ : List GroundClause} {C : GroundClause}
    (h : GroundResDerives S₀ C) :
    ∀ H : HerbrandInterp, GroundCNF.eval H S₀ = true → GroundClause.eval H C = true := by
  induction h with
  | axiom_ C hmem =>
    intro H hH
    exact List.all_eq_true.mp hH C hmem
  | resolve C₁ C₂ A _ _ _ _ ih₁ ih₂ =>
    intro H hH
    have hc₁ := ih₁ H hH
    have hc₂ := ih₂ H hH
    simp only [GroundClause.eval, List.any_eq_true, List.mem_append, List.mem_filter,
      bne_iff_ne, ne_eq] at hc₁ hc₂ ⊢
    cases hA : H A
    · rcases hc₁ with ⟨l, hl, hsat⟩
      have hne : l ≠ ⟨true, A⟩ := by
        intro heq; subst heq; simp [GroundLit.eval, hA] at hsat
      exact ⟨l, Or.inl ⟨hl, hne⟩, hsat⟩
    · rcases hc₂ with ⟨l, hl, hsat⟩
      have hne : l ≠ ⟨false, A⟩ := by
        intro heq; subst heq; simp [GroundLit.eval, hA] at hsat
      exact ⟨l, Or.inr ⟨hl, hne⟩, hsat⟩

/-- Finite set of ground atoms occurring in a ground clause. -/
def groundClauseAtoms : GroundClause → Finset GroundAtom
  | [] => ∅
  | l :: ls => insert l.atom (groundClauseAtoms ls)

/-- Membership in `groundClauseAtoms`. -/
theorem mem_groundClauseAtoms_iff (A : GroundAtom) (C : GroundClause) :
    A ∈ groundClauseAtoms C ↔ ∃ l ∈ C, l.atom = A := by
  induction C with
  | nil => simp [groundClauseAtoms]
  | cons l ls ih =>
    simp only [groundClauseAtoms, Finset.mem_insert, List.mem_cons, exists_eq_or_imp, ih]
    exact ⟨fun h => h.elim (fun he => Or.inl he.symm) Or.inr,
           fun h => h.elim (fun he => Or.inl he.symm) Or.inr⟩

/-- Finite set of ground atoms occurring in a list of ground clauses. -/
def groundCNFAtoms : List GroundClause → Finset GroundAtom
  | [] => ∅
  | C :: Cs => groundClauseAtoms C ∪ groundCNFAtoms Cs

/-- Membership in `groundCNFAtoms`. -/
theorem mem_groundCNFAtoms_iff (A : GroundAtom) (S₀ : List GroundClause) :
    A ∈ groundCNFAtoms S₀ ↔ ∃ C ∈ S₀, ∃ l ∈ C, l.atom = A := by
  induction S₀ with
  | nil => simp [groundCNFAtoms]
  | cons C Cs ih =>
    simp only [groundCNFAtoms, Finset.mem_union, mem_groundClauseAtoms_iff, List.mem_cons,
      exists_eq_or_imp, ih]

/-- Restrict a ground CNF by setting atom `A := b`: drop clauses satisfied by `A = b` (containing
`⟨b, A⟩`), and remove the falsified literal `⟨!b, A⟩` from every remaining clause. -/
def restrictGroundCNF (A : GroundAtom) (b : Bool) (S₀ : List GroundClause) : List GroundClause :=
  (S₀.filter (fun C => !decide (⟨b, A⟩ ∈ C))).map (fun C => C.filter (fun l => l != ⟨!b, A⟩))

/-- `A` does not occur anywhere in `restrictGroundCNF A b S₀`. -/
theorem not_mem_atoms_restrictGroundCNF (A : GroundAtom) (b : Bool) (S₀ : List GroundClause) :
    ∀ C ∈ restrictGroundCNF A b S₀, ∀ l ∈ C, l.atom ≠ A := by
  intro C hC l hl heq
  simp only [restrictGroundCNF, List.mem_map, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not] at hC
  rcases hC with ⟨C₀, ⟨_, hnot⟩, rfl⟩
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hl
  cases l with
  | mk pos a =>
    simp only at heq
    subst heq
    by_cases hpb : pos = b
    · subst hpb; exact hnot hl.1
    · have hpn : pos = !b := by cases pos <;> cases b <;> first | rfl | exact absurd rfl hpb
      subst hpn; exact hl.2 rfl

/-- Atoms of `restrictGroundCNF A b S₀` are a subset of `(groundCNFAtoms S₀).erase A`. -/
theorem atoms_restrictGroundCNF_subset (A : GroundAtom) (b : Bool) (S₀ : List GroundClause) :
    groundCNFAtoms (restrictGroundCNF A b S₀) ⊆ (groundCNFAtoms S₀).erase A := by
  intro B hB
  rw [mem_groundCNFAtoms_iff] at hB
  rcases hB with ⟨C, hC, l, hl, rfl⟩
  have hne : l.atom ≠ A := not_mem_atoms_restrictGroundCNF A b S₀ C hC l hl
  refine Finset.mem_erase.mpr ⟨hne, ?_⟩
  simp only [restrictGroundCNF, List.mem_map, List.mem_filter] at hC
  rcases hC with ⟨C₀, ⟨hC₀, _⟩, rfl⟩
  exact (mem_groundCNFAtoms_iff l.atom S₀).mpr ⟨C₀, hC₀, l, (List.mem_filter.mp hl).1, rfl⟩

/-- Restricting an unsatisfiable ground CNF preserves unsatisfiability. -/
theorem groundUnsat_restrictGroundCNF {S₀ : List GroundClause} (hunsat : GroundUnsat S₀)
    (A : GroundAtom) (b : Bool) :
    GroundUnsat (restrictGroundCNF A b S₀) := by
  intro H
  cases hev : GroundCNF.eval H (restrictGroundCNF A b S₀)
  · rfl
  · exfalso
    let H' : HerbrandInterp := fun X => if X = A then b else H X
    have hsat : GroundCNF.eval H' S₀ = true := by
      rw [GroundCNF.eval, List.all_eq_true]
      intro C hC
      by_cases hmem : ⟨b, A⟩ ∈ C
      · rw [GroundClause.eval, List.any_eq_true]
        exact ⟨⟨b, A⟩, hmem, by simp [GroundLit.eval, H']⟩
      · have hC' : C.filter (fun l => l != ⟨!b, A⟩) ∈ restrictGroundCNF A b S₀ := by
          simp only [restrictGroundCNF, List.mem_map, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact ⟨C, ⟨hC, hmem⟩, rfl⟩
        have hevC := List.all_eq_true.mp hev _ hC'
        rw [GroundClause.eval, List.any_eq_true] at hevC ⊢
        rcases hevC with ⟨l, hl, hlsat⟩
        rcases List.mem_filter.mp hl with ⟨hlC, hlne⟩
        have hneA : l.atom ≠ A := by
          intro heq
          cases l with
          | mk pos a =>
            simp only at heq; subst heq
            by_cases hpb : pos = b
            · subst hpb; exact hmem hlC
            · have hpn : pos = !b := by
                cases pos <;> cases b <;> first | rfl | exact absurd rfl hpb
              subst hpn
              simp at hlne
        refine ⟨l, hlC, ?_⟩
        simpa [GroundLit.eval, H', hneA] using hlsat
    have hfalse := hunsat H'
    rw [hsat] at hfalse
    cases hfalse

/-- Atom-absence invariant: if `A` never occurs in `S₀`, then `A` never occurs in any clause
derived from `S₀` by `GroundResDerives`. -/
theorem groundResDerives_atom_absent {S₀ : List GroundClause} {A : GroundAtom}
    (habs : ∀ C ∈ S₀, ∀ l ∈ C, l.atom ≠ A) {D : GroundClause}
    (hd : GroundResDerives S₀ D) : ∀ l ∈ D, l.atom ≠ A := by
  induction hd with
  | axiom_ C hC => exact habs C hC
  | resolve C₁ C₂ B _ _ _ _ ih₁ ih₂ =>
    intro l hl
    rcases List.mem_append.mp hl with h₁ | h₂
    · exact ih₁ l (List.mem_filter.mp h₁).1
    · exact ih₂ l (List.mem_filter.mp h₂).1

/-- Helper: two list filters commute. -/
theorem list_filter_comm {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

/-- Helper: `xs.filter p = xs` when `p` holds on every element of `xs`. -/
theorem list_filter_eq_self_of_forall {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simp [hx, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **Un-Restriction Lifting Lemma (`lift_restrictGroundCNF`):**
Every ground resolution derivation of `D` from `restrictGroundCNF A b S₀` lifts to either a
derivation of `D` itself from `S₀`, or a derivation of some `D'` from `S₀` containing `⟨!b, A⟩`
with `D'.filter (· != ⟨!b, A⟩) = D`. -/
theorem lift_restrictGroundCNF {S₀ : List GroundClause} {A : GroundAtom} {b : Bool} {D : GroundClause}
    (hd : GroundResDerives (restrictGroundCNF A b S₀) D) :
    GroundResDerives S₀ D ∨
      ∃ D' : GroundClause,
        GroundResDerives S₀ D' ∧ ⟨!b, A⟩ ∈ D' ∧ D'.filter (fun l => l != ⟨!b, A⟩) = D := by
  have habs := not_mem_atoms_restrictGroundCNF A b S₀
  induction hd with
  | axiom_ C hC =>
    simp only [restrictGroundCNF, List.mem_map, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not] at hC
    rcases hC with ⟨C₀, ⟨hC₀, _⟩, rfl⟩
    by_cases hneg : ⟨!b, A⟩ ∈ C₀
    · exact Or.inr ⟨C₀, GroundResDerives.axiom_ C₀ hC₀, hneg, rfl⟩
    · left
      have hfilt : C₀.filter (fun l => l != ⟨!b, A⟩) = C₀ :=
        list_filter_eq_self_of_forall (fun l hl => bne_iff_ne.mpr (fun heq => hneg (heq ▸ hl)))
      rw [hfilt]
      exact GroundResDerives.axiom_ C₀ hC₀
  | resolve D₁ D₂ B h₁ h₂ hpos hneg ih₁ ih₂ =>
    have hBA : B ≠ A := groundResDerives_atom_absent habs h₁ ⟨true, B⟩ hpos
    have hnot₁ : ∀ l ∈ D₁, l ≠ ⟨!b, A⟩ := fun l hl heq =>
      groundResDerives_atom_absent habs h₁ l hl (congrArg GroundLit.atom heq)
    have hnot₂ : ∀ l ∈ D₂, l ≠ ⟨!b, A⟩ := fun l hl heq =>
      groundResDerives_atom_absent habs h₂ l hl (congrArg GroundLit.atom heq)
    have hfiltD₁ : D₁.filter (fun l => l != ⟨!b, A⟩) = D₁ :=
      list_filter_eq_self_of_forall (fun l hl => bne_iff_ne.mpr (hnot₁ l hl))
    have hfiltD₂ : D₂.filter (fun l => l != ⟨!b, A⟩) = D₂ :=
      list_filter_eq_self_of_forall (fun l hl => bne_iff_ne.mpr (hnot₂ l hl))
    have hnePos : (⟨!b, A⟩ : GroundLit) ≠ ⟨true, B⟩ := fun heq =>
      hBA (congrArg GroundLit.atom heq).symm
    have hneNeg : (⟨!b, A⟩ : GroundLit) ≠ ⟨false, B⟩ := fun heq =>
      hBA (congrArg GroundLit.atom heq).symm
    rcases ih₁ with hD₁ | ⟨D₁', hD₁', hmem₁, hfilt₁⟩ <;>
    rcases ih₂ with hD₂ | ⟨D₂', hD₂', hmem₂, hfilt₂⟩
    · exact Or.inl (GroundResDerives.resolve D₁ D₂ B hD₁ hD₂ hpos hneg)
    · right
      have hneg' : ⟨false, B⟩ ∈ D₂' := by
        rw [← hfilt₂] at hneg
        exact (List.mem_filter.mp hneg).1
      refine ⟨D₁.filter (fun l => l != ⟨true, B⟩) ++ D₂'.filter (fun l => l != ⟨false, B⟩),
              GroundResDerives.resolve D₁ D₂' B hD₁ hD₂' hpos hneg', ?_, ?_⟩
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hmem₂, bne_iff_ne.mpr hneNeg⟩)
      · rw [List.filter_append]
        congr 1
        · rw [list_filter_comm, hfiltD₁]
        · rw [list_filter_comm, hfilt₂]
    · right
      have hpos' : ⟨true, B⟩ ∈ D₁' := by
        rw [← hfilt₁] at hpos
        exact (List.mem_filter.mp hpos).1
      refine ⟨D₁'.filter (fun l => l != ⟨true, B⟩) ++ D₂.filter (fun l => l != ⟨false, B⟩),
              GroundResDerives.resolve D₁' D₂ B hD₁' hD₂ hpos' hneg, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem₁, bne_iff_ne.mpr hnePos⟩)
      · rw [List.filter_append]
        congr 1
        · rw [list_filter_comm, hfilt₁]
        · rw [list_filter_comm, hfiltD₂]
    · right
      have hpos' : ⟨true, B⟩ ∈ D₁' := by
        rw [← hfilt₁] at hpos
        exact (List.mem_filter.mp hpos).1
      have hneg' : ⟨false, B⟩ ∈ D₂' := by
        rw [← hfilt₂] at hneg
        exact (List.mem_filter.mp hneg).1
      refine ⟨D₁'.filter (fun l => l != ⟨true, B⟩) ++ D₂'.filter (fun l => l != ⟨false, B⟩),
              GroundResDerives.resolve D₁' D₂' B hD₁' hD₂' hpos' hneg', ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem₁, bne_iff_ne.mpr hnePos⟩)
      · rw [List.filter_append]
        congr 1
        · rw [list_filter_comm, hfilt₁]
        · rw [list_filter_comm, hfilt₂]

/-- **Ground Propositional Resolution Refutation Completeness (`ground_resolution_complete`):**
Every finite unsatisfiable list `S₀` of ground clauses derives the empty clause `[]` by ground
resolution (constructive proof by induction on `(groundCNFAtoms S₀).card`). -/
theorem ground_resolution_complete (S₀ : List GroundClause) (hunsat : GroundUnsat S₀) :
    GroundResDerives S₀ [] := by
  induction hn : (groundCNFAtoms S₀).card using Nat.strong_induction_on generalizing S₀ with
  | h n ih =>
    by_cases hemp : groundCNFAtoms S₀ = ∅
    · -- No ground atoms occur, so every clause in `S₀` is `[]`, and `S₀` must be non-empty.
      have hne : S₀ ≠ [] := by
        intro hnil
        have hfalse := hunsat (fun _ => false)
        simp [hnil, GroundCNF.eval] at hfalse
      rcases List.exists_mem_of_ne_nil S₀ hne with ⟨C, hC⟩
      have hCnil : C = [] := by
        cases C with
        | nil => rfl
        | cons l ls =>
          exfalso
          have hmem : l.atom ∈ groundCNFAtoms S₀ :=
            (mem_groundCNFAtoms_iff l.atom S₀).mpr ⟨l :: ls, hC, l, List.mem_cons_self, rfl⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty _ hmem
      subst hCnil
      exact GroundResDerives.axiom_ [] hC
    · -- Pick an atom `A ∈ groundCNFAtoms S₀` and branch on `A = true` and `A = false`.
      rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨A, hA⟩
      have hcardT : (groundCNFAtoms (restrictGroundCNF A true S₀)).card < n := by
        rw [← hn]
        calc
          (groundCNFAtoms (restrictGroundCNF A true S₀)).card
              ≤ ((groundCNFAtoms S₀).erase A).card :=
                Finset.card_le_card (atoms_restrictGroundCNF_subset A true S₀)
          _ < (groundCNFAtoms S₀).card := Finset.card_erase_lt_of_mem hA
      have hcardF : (groundCNFAtoms (restrictGroundCNF A false S₀)).card < n := by
        rw [← hn]
        calc
          (groundCNFAtoms (restrictGroundCNF A false S₀)).card
              ≤ ((groundCNFAtoms S₀).erase A).card :=
                Finset.card_le_card (atoms_restrictGroundCNF_subset A false S₀)
          _ < (groundCNFAtoms S₀).card := Finset.card_erase_lt_of_mem hA
      have hT : GroundResDerives (restrictGroundCNF A true S₀) [] :=
        ih _ hcardT _ (groundUnsat_restrictGroundCNF hunsat A true) rfl
      have hF : GroundResDerives (restrictGroundCNF A false S₀) [] :=
        ih _ hcardF _ (groundUnsat_restrictGroundCNF hunsat A false) rfl
      rcases lift_restrictGroundCNF hT with hnil | ⟨D₁, hD₁, hneg₁, hfilt₁⟩
      · exact hnil
      · rcases lift_restrictGroundCNF hF with hnil | ⟨D₂, hD₂, hpos₂, hfilt₂⟩
        · exact hnil
        · simp only [Bool.not_false, Bool.not_true] at hneg₁ hfilt₁ hpos₂ hfilt₂
          have hres := GroundResDerives.resolve D₂ D₁ A hD₂ hD₁ hpos₂ hneg₁
          rw [hfilt₁, hfilt₂, List.append_nil] at hres
          exact hres

/-! ## Section 4: Countable Herbrand Base & Herbrand's Theorem (Kőnig Semantic Tree) -/

/-- Explicit Cantor-pairing encoding of `GroundTerm` into `Nat`. -/
def encodeGroundTerm : GroundTerm → Nat
  | .app f args => Nat.pair f (encodeGroundTermList args)
where
  encodeGroundTermList : List GroundTerm → Nat
    | [] => 0
    | t :: ts => Nat.pair (encodeGroundTerm t) (encodeGroundTermList ts) + 1

/-- `encodeGroundTerm` is injective. -/
theorem encodeGroundTerm_injective : Function.Injective encodeGroundTerm := by
  intro s
  induction s using GroundTerm.rec (motive_2 := fun xs =>
      ∀ ys : List GroundTerm,
        encodeGroundTerm.encodeGroundTermList xs = encodeGroundTerm.encodeGroundTermList ys →
          xs = ys) with
  | app f xs ih =>
    intro t ht
    cases t with
    | app g ys =>
      simp only [encodeGroundTerm] at ht
      have hp := Nat.pair_eq_pair.mp ht
      rw [hp.1, ih ys hp.2]
  | nil =>
    rename_i ys h
    cases ys with
    | nil => rfl
    | cons _ _ =>
      simp only [encodeGroundTerm.encodeGroundTermList] at h
      exact absurd h (Nat.succ_ne_zero _).symm
  | cons hd tl ihHd ihTl =>
    rename_i ys h
    cases ys with
    | nil =>
      simp only [encodeGroundTerm.encodeGroundTermList] at h
      exact absurd h (Nat.succ_ne_zero _)
    | cons y ys' =>
      simp only [encodeGroundTerm.encodeGroundTermList, Nat.succ.injEq] at h
      have hp := Nat.pair_eq_pair.mp h
      rw [ihHd hp.1, ihTl ys' hp.2]

/-- Explicit injective encoding of `GroundAtom` (the Herbrand base) into `Nat`. -/
def encodeGroundAtom (a : GroundAtom) : Nat :=
  Nat.pair a.pred (encodeGroundTerm.encodeGroundTermList a.args)

/-- `encodeGroundAtom` is injective. -/
theorem encodeGroundAtom_injective : Function.Injective encodeGroundAtom := by
  rintro ⟨p₁, xs⟩ ⟨p₂, ys⟩ h
  simp only [encodeGroundAtom] at h
  have hp := Nat.pair_eq_pair.mp h
  have hterm : GroundTerm.app 0 xs = GroundTerm.app 0 ys := by
    apply encodeGroundTerm_injective
    simp [encodeGroundTerm, hp.2]
  rw [hp.1, (GroundTerm.app.inj hterm).2]

/-- Enumeration `Nat → GroundAtom` inverting `encodeGroundAtom` on the Herbrand base. -/
noncomputable def enumAtom (n : Nat) : GroundAtom :=
  open Classical in
  if h : ∃ a : GroundAtom, encodeGroundAtom a = n then
    Classical.choose h
  else
    ⟨0, []⟩

/-- `enumAtom` is a left inverse to `encodeGroundAtom`. -/
theorem enumAtom_encode (a : GroundAtom) : enumAtom (encodeGroundAtom a) = a := by
  classical
  have hex : ∃ b : GroundAtom, encodeGroundAtom b = encodeGroundAtom a := ⟨a, rfl⟩
  simp only [enumAtom, hex, ↓reduceDIte]
  exact encodeGroundAtom_injective (Classical.choose_spec hex)

/-- A Herbrand interpretation `H` agrees with a finite Boolean prefix `p` on atoms `enumAtom 0 .. p.length - 1`. -/
def AgreesWithPrefix (p : List Bool) (H : HerbrandInterp) : Prop :=
  ∀ (i : Nat) (hi : i < p.length), H (enumAtom i) = p[i]

/-- A finite Boolean prefix `p` is *extendable* for `S` iff every finite list `S₀` of ground
instances of `S` admits a Herbrand model agreeing with `p`. -/
def Extendable (S : CNFSet) (p : List Bool) : Prop :=
  ∀ S₀ : List GroundClause,
    (∀ C' ∈ S₀, IsGroundInstanceOfSet S C') →
    ∃ H : HerbrandInterp, AgreesWithPrefix p H ∧ GroundCNF.eval H S₀ = true

/-- **Binary Semantic-Tree Splitting Lemma (`extendable_split`):**
If prefix `p` is extendable for `S`, then at least one of `p ++ [false]` or `p ++ [true]` is
extendable for `S`. -/
theorem extendable_split {S : CNFSet} {p : List Bool} (hext : Extendable S p) :
    Extendable S (p ++ [false]) ∨ Extendable S (p ++ [true]) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hF, hT⟩
  simp only [Extendable] at hF hT
  push Not at hF hT
  rcases hF with ⟨S₁, hS₁inst, hS₁bad⟩
  rcases hT with ⟨S₂, hS₂inst, hS₂bad⟩
  have hall : ∀ C' ∈ S₁ ++ S₂, IsGroundInstanceOfSet S C' := fun C' hC' =>
    (List.mem_append.mp hC').elim (hS₁inst C') (hS₂inst C')
  rcases hext (S₁ ++ S₂) hall with ⟨H, hagree, hsat⟩
  have hsat₁ : GroundCNF.eval H S₁ = true := by
    rw [GroundCNF.eval, List.all_eq_true]
    intro C hC
    exact List.all_eq_true.mp hsat C (List.mem_append_left S₂ hC)
  have hsat₂ : GroundCNF.eval H S₂ = true := by
    rw [GroundCNF.eval, List.all_eq_true]
    intro C hC
    exact List.all_eq_true.mp hsat C (List.mem_append_right S₁ hC)
  cases hval : H (enumAtom p.length)
  · have hagF : AgreesWithPrefix (p ++ [false]) H := by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < p.length
      · rw [List.getElem_append_left hlt]
        exact hagree i hlt
      · have heq : i = p.length := by omega
        subst heq
        simp [hval]
    exact (hS₁bad H hagF) hsat₁
  · have hagT : AgreesWithPrefix (p ++ [true]) H := by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < p.length
      · rw [List.getElem_append_left hlt]
        exact hagree i hlt
      · have heq : i = p.length := by omega
        subst heq
        simp [hval]
    exact (hS₂bad H hagT) hsat₂

/-- Infinite extendable Kőnig branch in the binary Herbrand semantic tree for `S`. -/
noncomputable def konigBranch (S : CNFSet) : Nat → List Bool
  | 0 => []
  | k + 1 =>
    open Classical in
    let p := konigBranch S k
    if Extendable S (p ++ [false]) then
      p ++ [false]
    else
      p ++ [true]

/-- Length of `konigBranch S k` is `k`. -/
theorem konigBranch_length (S : CNFSet) : ∀ k : Nat, (konigBranch S k).length = k
  | 0 => rfl
  | k + 1 => by
    simp only [konigBranch]
    split_ifs <;> simp [konigBranch_length S k]

/-- Every prefix along `konigBranch S` remains extendable when `Extendable S []`. -/
theorem konigBranch_extendable {S : CNFSet} (h0 : Extendable S []) :
    ∀ k : Nat, Extendable S (konigBranch S k)
  | 0 => h0
  | k + 1 => by
    have ih := konigBranch_extendable h0 k
    simp only [konigBranch]
    split_ifs with h
    · exact h
    · exact (extendable_split ih).resolve_left h

/-- Prefix coherence along `konigBranch S`: entry `i` stabilizes for all `k > i`. -/
theorem konigBranch_getElem_eq (S : CNFSet) (i : Nat) :
    ∀ k : Nat, (hi : i < (konigBranch S k).length) →
      (konigBranch S k)[i] = (konigBranch S (i + 1))[i]'(by rw [konigBranch_length]; omega) := by
  intro k
  induction k with
  | zero => intro hi; simp [konigBranch] at hi
  | succ k ih =>
    intro hi
    rw [konigBranch_length] at hi
    by_cases hik : i = k
    · subst hik; rfl
    · have hlt : i < (konigBranch S k).length := by rw [konigBranch_length]; omega
      have hstep : (konigBranch S (k + 1))[i]'(by rw [konigBranch_length]; omega) =
          (konigBranch S k)[i]'hlt := by
        simp only [konigBranch]
        split_ifs <;> rw [List.getElem_append_left hlt]
      exact hstep.trans (ih hlt)

/-- Upper bound strictly exceeding `encodeGroundAtom l.atom` for every literal `l ∈ C`. -/
def maxAtomBound : GroundClause → Nat
  | [] => 0
  | l :: ls => max (encodeGroundAtom l.atom + 1) (maxAtomBound ls)

/-- Every literal in `C` has atom code strictly less than `maxAtomBound C`. -/
theorem encodeGroundAtom_lt_maxAtomBound (C : GroundClause) :
    ∀ l ∈ C, encodeGroundAtom l.atom < maxAtomBound C := by
  induction C with
  | nil => intro l hl; cases hl
  | cons hd tl ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | htl
    · simp only [maxAtomBound]; omega
    · have h := ih l htl
      simp only [maxAtomBound]; omega

/-- **Herbrand Compactness (`herbrand_compactness`):**
If every finite list of ground instances of `S` has a Herbrand model, then there exists a single
Herbrand interpretation `H*` satisfying every ground instance of `S`. -/
theorem herbrand_compactness {S : CNFSet}
    (hfin : ∀ S₀ : List GroundClause,
      (∀ C' ∈ S₀, IsGroundInstanceOfSet S C') → ∃ H : HerbrandInterp, GroundCNF.eval H S₀ = true) :
    ∃ H : HerbrandInterp, ∀ C' : GroundClause,
      IsGroundInstanceOfSet S C' → GroundClause.eval H C' = true := by
  have h0 : Extendable S [] := by
    intro S₀ hinst
    rcases hfin S₀ hinst with ⟨H, hsat⟩
    exact ⟨H, (fun i hi => by cases hi), hsat⟩
  let Hstar : HerbrandInterp := fun a =>
    (konigBranch S (encodeGroundAtom a + 1))[encodeGroundAtom a]'(by
      rw [konigBranch_length]; omega)
  refine ⟨Hstar, fun C' hC' => ?_⟩
  let N := maxAtomBound C'
  have hExtN : Extendable S (konigBranch S N) := konigBranch_extendable h0 N
  rcases hExtN [C'] (fun D hD => by rcases List.mem_singleton.mp hD with rfl; exact hC') with
    ⟨H, hagree, hsat⟩
  have hC'sat : GroundClause.eval H C' = true := by
    simpa [GroundCNF.eval] using hsat
  rw [GroundClause.eval, List.any_eq_true] at hC'sat ⊢
  rcases hC'sat with ⟨l, hl, hlsat⟩
  have hlt : encodeGroundAtom l.atom < (konigBranch S N).length := by
    rw [konigBranch_length]
    exact encodeGroundAtom_lt_maxAtomBound C' l hl
  have hEqH : H l.atom = Hstar l.atom := by
    have h1 := hagree (encodeGroundAtom l.atom) hlt
    rw [enumAtom_encode] at h1
    rw [h1]
    exact konigBranch_getElem_eq S (encodeGroundAtom l.atom) N hlt
  exact ⟨l, hl, by simpa [GroundLit.eval, hEqH] using hlsat⟩

/-- **Flagship Theorem — Herbrand's Theorem for Clausal FOL (`robinson65_herbrand_theorem`):**
A (possibly infinite) set `S` of first-order clauses is first-order unsatisfiable IF AND ONLY IF
there exists a finite unsatisfiable list `S₀` of ground instances of clauses in `S`. -/
theorem robinson65_herbrand_theorem (S : CNFSet) :
    UnsatClauseSet S ↔
      ∃ S₀ : List GroundClause,
        (∀ C' ∈ S₀, IsGroundInstanceOfSet S C') ∧ GroundUnsat S₀ := by
  constructor
  · -- (→) Contrapositive via Herbrand compactness + Herbrand model construction.
    intro hunsat
    by_contra hno
    push Not at hno
    have hfin : ∀ S₀ : List GroundClause,
        (∀ C' ∈ S₀, IsGroundInstanceOfSet S C') →
        ∃ H : HerbrandInterp, GroundCNF.eval H S₀ = true := by
      intro S₀ hinst
      have hnot := hno S₀ hinst
      simp only [GroundUnsat] at hnot
      push Not at hnot
      rcases hnot with ⟨H, hne⟩
      exact ⟨H, Bool.eq_true_of_not_eq_false hne⟩
    rcases herbrand_compactness hfin with ⟨Hstar, hall⟩
    apply hunsat
    refine ⟨herbrandModel Hstar, fun C hSC gσ => ?_⟩
    exact (evalClause_herbrandModel Hstar gσ C).mpr (hall (groundClause gσ C) ⟨C, hSC, gσ, rfl⟩)
  · -- (←) Any model `M` of `S` induces a Herbrand model `herbrandOfModel M` of `S₀`.
    rintro ⟨S₀, hinst, hgunsat⟩ ⟨M, hM⟩
    have hsat : GroundCNF.eval (herbrandOfModel M) S₀ = true := by
      rw [GroundCNF.eval, List.all_eq_true]
      intro C' hC'
      rcases hinst C' hC' with ⟨C, hSC, gσ, rfl⟩
      exact (evalClause_herbrandOfModel M gσ C).mp (hM C hSC (fun v => evalGroundTerm M (gσ v)))
    have hfalse := hgunsat (herbrandOfModel M)
    rw [hsat] at hfalse
    cases hfalse

end PNP.Robinson65HerbrandCompletenessCore
