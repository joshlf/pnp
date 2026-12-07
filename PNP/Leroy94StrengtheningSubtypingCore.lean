/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Leroy94ModuleSignatureCore

/-!
# Signature Strengthening (`S / p`) and Dependent Signature Subtyping (Leroy 1994 Core)

This module formalizes Leroy's **signature strengthening** operator `S / p` and **dependent
signature subtyping / matching** (`Γ ⊢ S₁ <: S₂`) from Xavier Leroy, *"Manifest types, modules,
and separate compilation"*, *Proceedings of the 21st ACM SIGPLAN-SIGACT Symposium on Principles of
Programming Languages (POPL '94)*, pp. 109–122 (January 1994), `doi:10.1145/174675.176926`.

## Contents

1. **Signature Strengthening (`strengthenSig`, `strengthenSpecs`) & Concrete Signatures
   (`IsConcreteSig`):**
   - Replaces every abstract type specification `type t` in a structure signature (and recursively
     inside nested submodule specifications `module m : S'` along `p.m`) with the self-manifest
     equation `type t = p.t`, while preserving already-manifest type equations, value
     specifications, and generative functor signatures.
   - Proves exact **Idempotence** (`strengthenSig_idemp`: `(S / p) / p = S / p`), **Substitution
     Commutation** (`strengthenSig_subst`), **Acyclicity Preservation** (`noSelfManSig_strengthen`),
     and exact `findTypeSpec` / `findValSpec` / `findModSpec` lookup laws.
   - Defines **Concrete Signatures** (`IsConcreteSig`: signatures containing no abstract type
     specifications outside functor domains), proving `isConcreteSig_strengthen` and
     `strengthenSig_of_concrete` (`IsConcreteSig S → S / p = S`).
2. **Dependent Signature Subtyping / Matching (`SubSig Γ S₁ S₂`):**
   - Captures all five components of Leroy (1994) signature matching: width subtyping (forgetting
     fields), permutation, abstraction (`type t = τ <: type t`), manifest type equivalence
     (`τ₁ ≡ τ₂ → type t = τ₁ <: type t = τ₂`), value-type equivalence (`τ₁ ≡ τ₂ → val x : τ₁ <:
     val x : τ₂`), covariant submodule subtyping, and contravariant-domain / covariant-codomain
     functor signature subtyping.
   - Proves **Reflexivity** (`subSig_refl`) and **Exact-Path Substitution Stability**
     (`subSig_subst`, `subSig_shift1`, `subSig_subst0`).
3. **Context Subtyping (`CtxSub`), Narrowing, and Transitivity (`subSig_trans`):**
   - Pointwise context subtyping `CtxSub Γ₁ Γ₂` (`Γ₁ <: Γ₂`) with lookup refinement theorems
     (`lookupSig_sub_of_ctxSub`, `lookupManifest_of_ctxSub`, `lookupVal_of_ctxSub`).
   - **Type-Equivalence Narrowing** (`tyEquiv_narrow`) and **Signature-Subtyping Narrowing**
     (`subSig_narrow`), proved cleanly without circularity.
   - **Signature Subtyping Transitivity** (`subSig_trans`) and **Context Subtyping Transitivity**
     (`ctxSub_trans`).
4. **Strengthening Subtyping & Alias-Sharing Laws:**
   - **Strengthening Subtyping** (`strengthenSig_sub`: `Γ ⊢ (S / p) <: S`) for every context `Γ`,
     signature `S`, and path `p`.
   - **Alias-Sharing Manifest Equation** (`strengthenSig_alias_sharing`): binding `module Y = X`
     with strengthened signature `S / X` exposes the manifest sharing equation `Y.t ≡ X.t`.
   - Explicit width-dropping and abstraction-forgetting subtyping lemmas.

## Prior Art Credit

Signature strengthening (`S / p`) and manifest-type signature subtyping were introduced by Xavier
Leroy (1994, `doi:10.1145/174675.176926`) and generalized to applicative functors in Leroy (1995),
alongside Harper and Lillibridge's translucent sums (1994), Dreyer–Crary–Harper (2003), and
Rossberg–Russo–Dreyer (*F-ing Modules*, 2014). Dependent signature subtyping and narrowing also
appear in POPLmark-style Coq, Agda, and Lean mechanizations.
-/

namespace PNP.Leroy94StrengtheningSubtypingCore

open PNP.Leroy94ModuleSignatureCore

/-! ## Section 1: Signature Strengthening (`S / p`) and Concrete Signatures -/

mutual
/-- Leroy's signature strengthening operator `S / p`: converts every abstract type component
`type t` in `S` (and recursively in nested submodules `m` along `p.m`) into a manifest type
equation `type t = p.t`, leaving already-manifest types, value specs, and functor signatures
unchanged. -/
def strengthenSig : Sig → ModPath → Sig
  | .structSig specs, p => .structSig (strengthenSpecs specs (shiftPath 1 p))
  | .functorSig dom cod, _ => .functorSig dom cod

/-- Companion strengthening operator over `SpecList` inside the `self`-binder scope of a
structure signature, where `q = shiftPath 1 p`. -/
def strengthenSpecs : SpecList → ModPath → SpecList
  | .nil, _ => .nil
  | .absType t rest, q => .manType t (.proj q t) (strengthenSpecs rest q)
  | .manType t τ rest, q => .manType t τ (strengthenSpecs rest q)
  | .valSpec x τ rest, q => .valSpec x τ (strengthenSpecs rest q)
  | .modSpec m S rest, q => .modSpec m (strengthenSig S (.dot q m)) (strengthenSpecs rest q)
end

mutual
/-- **Idempotence of Signature Strengthening:** `(S / p) / p = S / p`. -/
theorem strengthenSig_idemp : ∀ (S : Sig) (p : ModPath),
    strengthenSig (strengthenSig S p) p = strengthenSig S p
  | .structSig specs, p => by
    simp only [strengthenSig]
    congr 1
    exact strengthenSpecs_idemp specs (shiftPath 1 p)
  | .functorSig _ _, _ => rfl

/-- Companion idempotence law for `strengthenSpecs`. -/
theorem strengthenSpecs_idemp : ∀ (specs : SpecList) (q : ModPath),
    strengthenSpecs (strengthenSpecs specs q) q = strengthenSpecs specs q
  | .nil, _ => rfl
  | .absType t rest, q => by
    simp [strengthenSpecs, strengthenSpecs_idemp rest q]
  | .manType t τ rest, q => by
    simp [strengthenSpecs, strengthenSpecs_idemp rest q]
  | .valSpec x τ rest, q => by
    simp [strengthenSpecs, strengthenSpecs_idemp rest q]
  | .modSpec m S rest, q => by
    simp [strengthenSpecs, strengthenSig_idemp S (.dot q m), strengthenSpecs_idemp rest q]
end

/-- Helper: `substPath (liftModSubst σ) (shiftPath 1 p) = shiftPath 1 (substPath σ p)`. -/
theorem substPath_lift_shift1 (σ : ModSubst) (p : ModPath) :
    substPath (liftModSubst σ) (shiftPath 1 p) = shiftPath 1 (substPath σ p) := by
  unfold shiftPath
  rw [substPath_comp, substPath_comp]
  exact substPath_congr (fun _ => rfl) p

mutual
/-- Signature strengthening commutes with parallel module-path substitution. -/
theorem strengthenSig_subst (σ : ModSubst) : ∀ (S : Sig) (p : ModPath),
    substSig σ (strengthenSig S p) = strengthenSig (substSig σ S) (substPath σ p)
  | .structSig specs, p => by
    simp only [strengthenSig, substSig]
    congr 1
    rw [strengthenSpecs_subst (liftModSubst σ) specs (shiftPath 1 p), substPath_lift_shift1]
  | .functorSig _ _, _ => rfl

/-- Companion substitution-commutation lemma for `strengthenSpecs`. -/
theorem strengthenSpecs_subst (σ : ModSubst) : ∀ (specs : SpecList) (q : ModPath),
    substSpecList σ (strengthenSpecs specs q) =
      strengthenSpecs (substSpecList σ specs) (substPath σ q)
  | .nil, _ => rfl
  | .absType t rest, q => by
    simp [strengthenSpecs, substSpecList, substCTy, strengthenSpecs_subst σ rest q]
  | .manType t τ rest, q => by
    simp [strengthenSpecs, substSpecList, strengthenSpecs_subst σ rest q]
  | .valSpec x τ rest, q => by
    simp [strengthenSpecs, substSpecList, strengthenSpecs_subst σ rest q]
  | .modSpec m S rest, q => by
    simp [strengthenSpecs, substSpecList, strengthenSig_subst σ S (.dot q m), substPath,
      strengthenSpecs_subst σ rest q]
end

/-- `findTypeSpec` on a strengthened `SpecList`: abstract `absType t` becomes manifest
`manType t (proj q t)`, while already-manifest types and absent types are preserved. -/
theorem findTypeSpec_strengthen : ∀ (specs : SpecList) (q : ModPath) (t : TyName),
    findTypeSpec (strengthenSpecs specs q) t =
      match findTypeSpec specs t with
      | none => none
      | some none => some (some (.proj q t))
      | some (some τ) => some (some τ)
  | .nil, _, _ => rfl
  | .absType t' rest, q, t => by
    simp only [strengthenSpecs, findTypeSpec]
    by_cases h : (t' == t) = true
    · simp [h]
      have heq : t' = t := beq_iff_eq.mp h
      subst heq
      rfl
    · simp [h, findTypeSpec_strengthen rest q t]
  | .manType t' τ rest, q, t => by
    simp only [strengthenSpecs, findTypeSpec]
    by_cases h : (t' == t) = true
    · simp [h]
    · simp [h, findTypeSpec_strengthen rest q t]
  | .valSpec _ _ rest, q, t => findTypeSpec_strengthen rest q t
  | .modSpec _ _ rest, q, t => findTypeSpec_strengthen rest q t

/-- `findValSpec` is invariant under signature strengthening. -/
theorem findValSpec_strengthen : ∀ (specs : SpecList) (q : ModPath) (x : ValName),
    findValSpec (strengthenSpecs specs q) x = findValSpec specs x
  | .nil, _, _ => rfl
  | .absType _ rest, q, x => findValSpec_strengthen rest q x
  | .manType _ _ rest, q, x => findValSpec_strengthen rest q x
  | .valSpec x' τ rest, q, x => by
    simp only [strengthenSpecs, findValSpec]
    by_cases h : (x' == x) = true
    · simp [h]
    · simp [h, findValSpec_strengthen rest q x]
  | .modSpec _ _ rest, q, x => findValSpec_strengthen rest q x

/-- `findModSpec` on a strengthened `SpecList` strengthens the matched submodule along `q.m`. -/
theorem findModSpec_strengthen : ∀ (specs : SpecList) (q : ModPath) (m : ModName),
    findModSpec (strengthenSpecs specs q) m =
      (findModSpec specs m).map (fun S => strengthenSig S (.dot q m))
  | .nil, _, _ => rfl
  | .absType _ rest, q, m => findModSpec_strengthen rest q m
  | .manType _ _ rest, q, m => findModSpec_strengthen rest q m
  | .valSpec _ _ rest, q, m => findModSpec_strengthen rest q m
  | .modSpec m' S rest, q, m => by
    simp only [strengthenSpecs, findModSpec]
    by_cases h : (m' == m) = true
    · simp [h]
      have heq : m' = m := beq_iff_eq.mp h
      subst heq
      rfl
    · simp [h, findModSpec_strengthen rest q m]

mutual
/-- Acyclicity preservation: strengthening preserves `NoSelfManSigBelow d` whenever `PathFreeBelow d p`. -/
theorem noSelfManSigBelow_strengthen :
    ∀ (S : Sig) {d : Nat} {p : ModPath},
      PathFreeBelow d p → NoSelfManSigBelow d S → NoSelfManSigBelow d (strengthenSig S p)
  | .structSig specs, d, p, hp, h => by
    apply noSelfManSpecsBelow_strengthen specs (d := d + 1) (q := shiftPath 1 p)
    · simp only [PathFreeBelow, root_shiftPath]
      simp only [PathFreeBelow] at hp
      omega
    · exact h
  | .functorSig _ _, _, _, _, h => h

/-- Companion acyclicity-preservation lemma for `strengthenSpecs`. -/
theorem noSelfManSpecsBelow_strengthen :
    ∀ (specs : SpecList) {d : Nat} {q : ModPath},
      PathFreeBelow d q → NoSelfManSpecsBelow d specs →
        NoSelfManSpecsBelow d (strengthenSpecs specs q)
  | .nil, _, _, _, _ => trivial
  | .absType _ rest, _, _, hq, h =>
    ⟨hq, noSelfManSpecsBelow_strengthen rest hq h⟩
  | .manType _ _ rest, _, _, hq, ⟨hτ, hrest⟩ =>
    ⟨hτ, noSelfManSpecsBelow_strengthen rest hq hrest⟩
  | .valSpec _ _ rest, _, _, hq, h =>
    noSelfManSpecsBelow_strengthen rest hq h
  | .modSpec _ S rest, _, _, hq, ⟨hS, hrest⟩ =>
    ⟨noSelfManSigBelow_strengthen S hq hS, noSelfManSpecsBelow_strengthen rest hq hrest⟩
end

/-- Top-level acyclicity preservation for signature strengthening. -/
theorem noSelfManSig_strengthen {S : Sig} (hS : NoSelfManSig S) (p : ModPath) :
    NoSelfManSig (strengthenSig S p) :=
  noSelfManSigBelow_strengthen S (Nat.zero_le _) hS

mutual
/-- Concrete signature predicate: a signature contains no abstract type declarations (`absType`)
outside functor parameter domains (every exported structure type is already manifest). -/
def IsConcreteSig : Sig → Prop
  | .structSig specs => IsConcreteSpecs specs
  | .functorSig _ _ => True

/-- Companion concrete predicate over `SpecList`. -/
def IsConcreteSpecs : SpecList → Prop
  | .nil => True
  | .absType _ _ => False
  | .manType _ _ rest => IsConcreteSpecs rest
  | .valSpec _ _ rest => IsConcreteSpecs rest
  | .modSpec _ S rest => IsConcreteSig S ∧ IsConcreteSpecs rest
end

mutual
/-- Every strengthened signature `strengthenSig S p` is concrete. -/
theorem isConcreteSig_strengthen : ∀ (S : Sig) (p : ModPath),
    IsConcreteSig (strengthenSig S p)
  | .structSig specs, p => isConcreteSpecs_strengthen specs (shiftPath 1 p)
  | .functorSig _ _, _ => trivial

/-- Companion concreteness lemma for `strengthenSpecs`. -/
theorem isConcreteSpecs_strengthen : ∀ (specs : SpecList) (q : ModPath),
    IsConcreteSpecs (strengthenSpecs specs q)
  | .nil, _ => trivial
  | .absType _ rest, q => isConcreteSpecs_strengthen rest q
  | .manType _ _ rest, q => isConcreteSpecs_strengthen rest q
  | .valSpec _ _ rest, q => isConcreteSpecs_strengthen rest q
  | .modSpec m S rest, q =>
    ⟨isConcreteSig_strengthen S (.dot q m), isConcreteSpecs_strengthen rest q⟩
end

mutual
/-- Strengthening is a no-op on concrete signatures: `IsConcreteSig S → S / p = S`. -/
theorem strengthenSig_of_concrete : ∀ (S : Sig) (p : ModPath),
    IsConcreteSig S → strengthenSig S p = S
  | .structSig specs, p, h => by
    simp only [strengthenSig]
    congr 1
    exact strengthenSpecs_of_concrete specs (shiftPath 1 p) h
  | .functorSig _ _, _, _ => rfl

/-- Companion no-op lemma for concrete `SpecList`. -/
theorem strengthenSpecs_of_concrete : ∀ (specs : SpecList) (q : ModPath),
    IsConcreteSpecs specs → strengthenSpecs specs q = specs
  | .nil, _, _ => rfl
  | .absType _ _, _, h => False.elim h
  | .manType _ _ rest, q, h => by
    simp [strengthenSpecs, strengthenSpecs_of_concrete rest q h]
  | .valSpec _ _ rest, q, h => by
    simp [strengthenSpecs, strengthenSpecs_of_concrete rest q h]
  | .modSpec m S rest, q, ⟨hS, hrest⟩ => by
    simp [strengthenSpecs, strengthenSig_of_concrete S (.dot q m) hS,
      strengthenSpecs_of_concrete rest q hrest]
end

mutual
/-- Parallel module-path substitution preserves `IsConcreteSig`. -/
theorem isConcreteSig_subst (σ : ModSubst) : ∀ (S : Sig),
    IsConcreteSig S → IsConcreteSig (substSig σ S)
  | .structSig specs, h => isConcreteSpecs_subst (liftModSubst σ) specs h
  | .functorSig _ _, _ => trivial

/-- Companion substitution lemma for `IsConcreteSpecs`. -/
theorem isConcreteSpecs_subst (σ : ModSubst) : ∀ (specs : SpecList),
    IsConcreteSpecs specs → IsConcreteSpecs (substSpecList σ specs)
  | .nil, _ => trivial
  | .absType _ _, h => False.elim h
  | .manType _ _ rest, h => isConcreteSpecs_subst σ rest h
  | .valSpec _ _ rest, h => isConcreteSpecs_subst σ rest h
  | .modSpec _ S rest, ⟨hS, hrest⟩ =>
    ⟨isConcreteSig_subst σ S hS, isConcreteSpecs_subst σ rest hrest⟩
end

/-- Finding a submodule inside a concrete `SpecList` yields a concrete submodule signature. -/
theorem findModSpec_concrete : ∀ (specs : SpecList), IsConcreteSpecs specs →
    ∀ {m : ModName} {S : Sig}, findModSpec specs m = some S → IsConcreteSig S
  | .nil, _, _, _, hf => by simp [findModSpec] at hf
  | .absType _ _, h, _, _, _ => False.elim h
  | .manType _ _ rest, h, _, _, hf => findModSpec_concrete rest h hf
  | .valSpec _ _ rest, h, _, _, hf => findModSpec_concrete rest h hf
  | .modSpec m' S' rest, ⟨hS, hrest⟩, m, S, hf => by
    simp only [findModSpec] at hf
    by_cases heq : (m' == m) = true
    · simp [heq] at hf
      subst hf
      exact hS
    · simp [heq] at hf
      exact findModSpec_concrete rest hrest hf

/-! ## Section 2: Dependent Signature Subtyping / Matching (`Γ ⊢ S₁ <: S₂`) -/

/-- Dependent signature subtyping / matching `SubSig Γ S₁ S₂` (written `Γ ⊢ S₁ <: S₂`):
- `structSub`: width/permutation subtyping, abstraction (`type t = τ <: type t`), manifest type
  equivalence (`τ₁ ≡ τ₂`), value-type equivalence (`τ₁ ≡ τ₂`), and covariant submodule subtyping,
  all checked inside the extended `self` context `.structSig specs₁ :: Γ`.
- `functorSub`: contravariant in domain (`Γ ⊢ S₂ <: S₁`) and covariant in codomain under the
  more specific domain (`S₂ :: Γ ⊢ T₁ <: T₂`). -/
inductive SubSig : ModCtx → Sig → Sig → Prop where
  -- Structure signature matching.
  | structSub {Γ : ModCtx} {specs₁ specs₂ : SpecList} :
      (∀ t, findTypeSpec specs₂ t = some none →
        ∃ o, findTypeSpec specs₁ t = some o) →
      (∀ t τ₂, findTypeSpec specs₂ t = some (some τ₂) →
        ∃ τ₁, findTypeSpec specs₁ t = some (some τ₁) ∧
          TyEquiv (.structSig specs₁ :: Γ) τ₁ τ₂) →
      (∀ x τ₂, findValSpec specs₂ x = some τ₂ →
        ∃ τ₁, findValSpec specs₁ x = some τ₁ ∧
          TyEquiv (.structSig specs₁ :: Γ) τ₁ τ₂) →
      (∀ m S₂, findModSpec specs₂ m = some S₂ → (findModSpec specs₁ m).isSome) →
      (∀ m S₁ S₂, findModSpec specs₂ m = some S₂ → findModSpec specs₁ m = some S₁ →
        SubSig (.structSig specs₁ :: Γ) S₁ S₂) →
      SubSig Γ (.structSig specs₁) (.structSig specs₂)
  -- Contravariant/covariant dependent functor signature matching.
  | functorSub {Γ : ModCtx} {S₁ S₂ T₁ T₂ : Sig} :
      SubSig Γ S₂ S₁ →
      SubSig (S₂ :: Γ) T₁ T₂ →
      SubSig Γ (.functorSig S₁ T₁) (.functorSig S₂ T₂)

-- Structural reflexivity over signatures and their nested submodules.
mutual
/-- **Reflexivity of Signature Subtyping:** `Γ ⊢ S <: S` for every context `Γ` and signature `S`. -/
theorem subSig_refl : ∀ (S : Sig) (Γ : ModCtx), SubSig Γ S S
  | .structSig specs, Γ =>
    .structSub
      (fun _ h => ⟨none, h⟩)
      (fun _ τ h => ⟨τ, h, .refl τ⟩)
      (fun _ τ h => ⟨τ, h, .refl τ⟩)
      (fun _ _ h => by simp [h])
      (fun m S₁ Sm h h₁ => by
        rw [h] at h₁
        cases h₁
        exact subSig_refl_in_specs specs (.structSig specs :: Γ) m S₁ h)
  | .functorSig S₁ T₁, Γ =>
    .functorSub (subSig_refl S₁ Γ) (subSig_refl T₁ (S₁ :: Γ))

/-- Companion helper proving `SubSig Γ Sm Sm` for any submodule `Sm` found in `specs`. -/
theorem subSig_refl_in_specs : ∀ (specs : SpecList) (Γ : ModCtx) (m : ModName) (Sm : Sig),
    findModSpec specs m = some Sm → SubSig Γ Sm Sm
  | .nil, _, _, _, h => by simp [findModSpec] at h
  | .absType _ rest, Γ, m, Sm, h => subSig_refl_in_specs rest Γ m Sm h
  | .manType _ _ rest, Γ, m, Sm, h => subSig_refl_in_specs rest Γ m Sm h
  | .valSpec _ _ rest, Γ, m, Sm, h => subSig_refl_in_specs rest Γ m Sm h
  | .modSpec m' S' rest, Γ, m, Sm, h => by
    simp only [findModSpec] at h
    by_cases heq : (m' == m) = true
    · simp [heq] at h
      subst h
      exact subSig_refl S' Γ
    · simp [heq] at h
      exact subSig_refl_in_specs rest Γ m Sm h
end

/-- Extract a submodule subtyping witness from the `structSub` submodule clauses. -/
theorem structSub_mod_exists {Γ : ModCtx} {specs₁ specs₂ : SpecList}
    (hmodEx : ∀ m S₂, findModSpec specs₂ m = some S₂ → (findModSpec specs₁ m).isSome)
    (hmodSub : ∀ m S₁ S₂, findModSpec specs₂ m = some S₂ → findModSpec specs₁ m = some S₁ →
      SubSig (.structSig specs₁ :: Γ) S₁ S₂)
    {m : ModName} {S₂ : Sig} (hm : findModSpec specs₂ m = some S₂) :
    ∃ S₁, findModSpec specs₁ m = some S₁ ∧ SubSig (.structSig specs₁ :: Γ) S₁ S₂ := by
  have his := hmodEx m S₂ hm
  cases hf : findModSpec specs₁ m with
  | none => simp [hf] at his
  | some S₁ => exact ⟨S₁, rfl, hmodSub m S₁ S₂ hm hf⟩

/-- **Substitution Stability of Signature Subtyping:**
Any exact-valid parallel module-path substitution `PathSubstValid Γ₁ Γ₂ σ` preserves `SubSig`. -/
theorem subSig_subst {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} {S₁ S₂ : Sig}
    (hsub : SubSig Γ₁ S₁ S₂) (hσ : PathSubstValid Γ₁ Γ₂ σ) :
    SubSig Γ₂ (substSig σ S₁) (substSig σ S₂) := by
  induction hsub generalizing Γ₂ σ with
  | @structSub Γ specs₁ specs₂ habs hman hval hmodEx hmodSub ihmod =>
    simp only [substSig]
    have hσ' : PathSubstValid (.structSig specs₁ :: Γ)
        (.structSig (substSpecList (liftModSubst σ) specs₁) :: Γ₂) (liftModSubst σ) :=
      pathSubstValid_lift hσ (.structSig specs₁)
    apply SubSig.structSub
    · intro t ht
      rw [findTypeSpec_subst] at ht
      cases hf : findTypeSpec specs₂ t with
      | none => simp [hf] at ht
      | some o =>
        rw [hf] at ht
        cases o with
        | some _ => simp at ht
        | none =>
          obtain ⟨o₁, h₁⟩ := habs t hf
          exact ⟨o₁.map (substCTy (liftModSubst σ)), by rw [findTypeSpec_subst, h₁]; rfl⟩
    · intro t τ₂ ht
      rw [findTypeSpec_subst] at ht
      cases hf : findTypeSpec specs₂ t with
      | none => simp [hf] at ht
      | some o =>
        rw [hf] at ht
        cases o with
        | none => simp at ht
        | some τ₂₀ =>
          simp only [Option.map_some, Option.some.injEq] at ht
          subst ht
          obtain ⟨τ₁₀, h₁, heq⟩ := hman t τ₂₀ hf
          refine ⟨substCTy (liftModSubst σ) τ₁₀, ?_, tyEquiv_subst hσ' heq⟩
          rw [findTypeSpec_subst, h₁]
          rfl
    · intro x τ₂ hx
      rw [findValSpec_subst] at hx
      cases hf : findValSpec specs₂ x with
      | none => simp [hf] at hx
      | some τ₂₀ =>
        rw [hf] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        obtain ⟨τ₁₀, h₁, heq⟩ := hval x τ₂₀ hf
        refine ⟨substCTy (liftModSubst σ) τ₁₀, ?_, tyEquiv_subst hσ' heq⟩
        rw [findValSpec_subst, h₁]
        rfl
    · intro m S₂ hm
      rw [findModSpec_subst] at hm
      cases hf : findModSpec specs₂ m with
      | none => simp [hf] at hm
      | some S₂₀ =>
        have his := hmodEx m S₂₀ hf
        rw [findModSpec_subst]
        cases hf₁ : findModSpec specs₁ m with
        | none => simp [hf₁] at his
        | some _ => rfl
    · intro m S₁ S₂ hm h₁
      rw [findModSpec_subst] at hm h₁
      cases hf : findModSpec specs₂ m with
      | none => simp [hf] at hm
      | some S₂₀ =>
        rw [hf] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        subst hm
        cases hf₁ : findModSpec specs₁ m with
        | none => simp [hf₁] at h₁
        | some S₁₀ =>
          rw [hf₁] at h₁
          simp only [Option.map_some, Option.some.injEq] at h₁
          subst h₁
          exact ihmod m S₁₀ S₂₀ hf hf₁ hσ'
  | @functorSub Γ A₁ A₂ B₁ B₂ hdom hcod ihdom ihcod =>
    simp only [substSig]
    exact .functorSub (ihdom hσ) (ihcod (pathSubstValid_lift hσ A₂))

/-- Weakening stability of `SubSig` under pushing a new module binding `T :: Γ`. -/
theorem subSig_shift1 {Γ : ModCtx} (T : Sig) {S₁ S₂ : Sig} (h : SubSig Γ S₁ S₂) :
    SubSig (T :: Γ) (shiftSig 1 S₁) (shiftSig 1 S₂) :=
  subSig_subst h (pathSubstValid_shift1 Γ T)

/-- Weakening stability of `SubSig` under prepending a prefix context `Δ ++ Γ`. -/
theorem subSig_shift_append (Δ : ModCtx) {Γ : ModCtx} {S₁ S₂ : Sig} (h : SubSig Γ S₁ S₂) :
    SubSig (Δ ++ Γ) (shiftSig Δ.length S₁) (shiftSig Δ.length S₂) :=
  subSig_subst h (pathSubstValid_shift_append Δ Γ)

/-- Exact-path substitution stability of `SubSig` for `0 ↦ p`. -/
theorem subSig_subst0 {Γ : ModCtx} {p : ModPath} {S₀ : Sig}
    (hp : lookupSig Γ p = some S₀) {S₁ S₂ : Sig} (h : SubSig (S₀ :: Γ) S₁ S₂) :
    SubSig Γ (substSig0 p S₁) (substSig0 p S₂) :=
  subSig_subst h (pathSubstValid_subst0 hp)

/-! ## Section 3: Context Subtyping, Narrowing, and Transitivity -/

/-- Pointwise context subtyping `CtxSub Γ₁ Γ₂` (`Γ₁ <: Γ₂`): `Γ₁` and `Γ₂` have the same length
and each binding `Γ₁[k]` is a subtype of `Γ₂[k]` in the narrower tail context `Γ₁.drop (k + 1)`. -/
inductive CtxSub : ModCtx → ModCtx → Prop where
  -- Empty contexts are related.
  | nil : CtxSub [] []
  -- Extending related contexts by a signature subtype `Γ₁ ⊢ S₁ <: S₂`.
  | cons {Γ₁ Γ₂ : ModCtx} {S₁ S₂ : Sig} :
      CtxSub Γ₁ Γ₂ → SubSig Γ₁ S₁ S₂ → CtxSub (S₁ :: Γ₁) (S₂ :: Γ₂)

/-- Reflexivity of context subtyping. -/
theorem ctxSub_refl : ∀ Γ : ModCtx, CtxSub Γ Γ
  | [] => .nil
  | S :: Γ' => .cons (ctxSub_refl Γ') (subSig_refl S Γ')

/-- Looking up a module variable `var k` in related contexts `CtxSub Γ₁ Γ₂` yields related
signatures under `Γ₁`. -/
theorem lookupSig_var_of_ctxSub {Γ₁ Γ₂ : ModCtx} (hctx : CtxSub Γ₁ Γ₂) :
    ∀ k S₂, lookupSig Γ₂ (.var k) = some S₂ →
      ∃ S₁, lookupSig Γ₁ (.var k) = some S₁ ∧ SubSig Γ₁ S₁ S₂ := by
  induction hctx with
  | nil =>
    intro k S₂ h
    simp [lookupSig] at h
  | @cons Γ₁' Γ₂' T₁ T₂ hctx' hsub ih =>
    intro k S₂ h
    cases k with
    | zero =>
      simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨shiftSig 1 T₁, rfl, subSig_shift1 T₁ hsub⟩
    | succ j =>
      simp only [lookupSig, List.getElem?_cons_succ, Option.map_eq_some_iff] at h
      rcases h with ⟨Sj, hget, rfl⟩
      have hj : lookupSig Γ₂' (.var j) = some (shiftSig (j + 1) Sj) := by
        simp [lookupSig, hget]
      obtain ⟨S₁j, hl1, hsub1⟩ := ih j (shiftSig (j + 1) Sj) hj
      have hsub' := subSig_shift1 T₁ hsub1
      have hshift : shiftSig 1 (shiftSig (j + 1) Sj) = shiftSig (j + 1 + 1) Sj :=
        shiftSig_shiftSig 1 (j + 1) Sj
      rw [hshift] at hsub'
      refine ⟨shiftSig 1 S₁j, ?_, hsub'⟩
      have hl1' := lookupSig_shift1 Γ₁' T₁ (.var j)
      rw [hl1] at hl1'
      simpa [shiftPath, shiftModSubst, substPath] using hl1'

/-- **Path Lookup Refinement:** If `CtxSub Γ₁ Γ₂` and `lookupSig Γ₂ p = some S₂`, then
`lookupSig Γ₁ p = some S₁` for some `S₁` with `SubSig Γ₁ S₁ S₂`. -/
theorem lookupSig_sub_of_ctxSub {Γ₁ Γ₂ : ModCtx} (hctx : CtxSub Γ₁ Γ₂) (p : ModPath) :
    ∀ {S₂ : Sig}, lookupSig Γ₂ p = some S₂ →
      ∃ S₁, lookupSig Γ₁ p = some S₁ ∧ SubSig Γ₁ S₁ S₂ := by
  induction p with
  | var k =>
    intro S₂ h
    exact lookupSig_var_of_ctxSub hctx k S₂ h
  | dot p' m ih =>
    intro S₂ h
    simp only [lookupSig] at h
    cases hp' : lookupSig Γ₂ p' with
    | none => simp [hp'] at h
    | some Sp₂ =>
      rw [hp'] at h
      cases Sp₂ with
      | functorSig _ _ => simp at h
      | structSig specs₂ =>
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨Sm₂, hfind₂, rfl⟩
        obtain ⟨Sp₁, hp'₁, hsubp⟩ := ih hp'
        cases hsubp with
        | structSub _ _ _ hmodEx hmodSub =>
          rename_i specs₁
          obtain ⟨Sm₁, hfind₁, hsubm⟩ := structSub_mod_exists hmodEx hmodSub hfind₂
          refine ⟨substSig0 p' Sm₁, ?_, subSig_subst0 hp'₁ hsubm⟩
          simp [lookupSig, hp'₁, hfind₁]

/-- **Manifest Lookup Narrowing:** If `CtxSub Γ₁ Γ₂` and `lookupManifest Γ₂ p t = some τ₂`, then
`lookupManifest Γ₁ p t = some τ₁` with `TyEquiv Γ₁ τ₁ τ₂`. -/
theorem lookupManifest_of_ctxSub {Γ₁ Γ₂ : ModCtx} (hctx : CtxSub Γ₁ Γ₂)
    {p : ModPath} {t : TyName} {τ₂ : CTy} (hm : lookupManifest Γ₂ p t = some τ₂) :
    ∃ τ₁, lookupManifest Γ₁ p t = some τ₁ ∧ TyEquiv Γ₁ τ₁ τ₂ := by
  unfold lookupManifest at hm ⊢
  cases hp : lookupSig Γ₂ p with
  | none => simp [hp] at hm
  | some Sp₂ =>
    rw [hp] at hm
    cases Sp₂ with
    | functorSig _ _ => simp at hm
    | structSig specs₂ =>
      dsimp only at hm
      cases hf : findTypeSpec specs₂ t with
      | none => simp [hf] at hm
      | some o =>
        rw [hf] at hm
        cases o with
        | none => simp at hm
        | some τ₂₀ =>
          simp only [Option.some.injEq] at hm
          subst hm
          obtain ⟨Sp₁, hp₁, hsubp⟩ := lookupSig_sub_of_ctxSub hctx p hp
          cases hsubp with
          | structSub _ hman _ _ _ =>
            rename_i specs₁
            obtain ⟨τ₁₀, hfind₁, heq⟩ := hman t τ₂₀ hf
            refine ⟨substCTy0 p τ₁₀, ?_, tyEquiv_subst0 hp₁ heq⟩
            simp [hp₁, hfind₁]

/-- **Value Lookup Narrowing:** If `CtxSub Γ₁ Γ₂` and `lookupVal Γ₂ p x = some τ₂`, then
`lookupVal Γ₁ p x = some τ₁` with `TyEquiv Γ₁ τ₁ τ₂`. -/
theorem lookupVal_of_ctxSub {Γ₁ Γ₂ : ModCtx} (hctx : CtxSub Γ₁ Γ₂)
    {p : ModPath} {x : ValName} {τ₂ : CTy} (hv : lookupVal Γ₂ p x = some τ₂) :
    ∃ τ₁, lookupVal Γ₁ p x = some τ₁ ∧ TyEquiv Γ₁ τ₁ τ₂ := by
  unfold lookupVal at hv ⊢
  cases hp : lookupSig Γ₂ p with
  | none => simp [hp] at hv
  | some Sp₂ =>
    rw [hp] at hv
    cases Sp₂ with
    | functorSig _ _ => simp at hv
    | structSig specs₂ =>
      dsimp only at hv
      cases hf : findValSpec specs₂ x with
      | none => simp [hf] at hv
      | some τ₂₀ =>
        rw [hf] at hv
        simp only [Option.some.injEq] at hv
        subst hv
        obtain ⟨Sp₁, hp₁, hsubp⟩ := lookupSig_sub_of_ctxSub hctx p hp
        cases hsubp with
        | structSub _ _ hval _ _ =>
          rename_i specs₁
          obtain ⟨τ₁₀, hfind₁, heq⟩ := hval x τ₂₀ hf
          refine ⟨substCTy0 p τ₁₀, ?_, tyEquiv_subst0 hp₁ heq⟩
          simp [hp₁, hfind₁]

/-- **Type-Equivalence Narrowing:** Narrowing the module context `Γ₁ <: Γ₂` preserves every
manifest type equivalence `Γ₂ ⊢ τ₁ ≡ τ₂`. -/
theorem tyEquiv_narrow {Γ₁ Γ₂ : ModCtx} (hctx : CtxSub Γ₁ Γ₂) {τ₁ τ₂ : CTy}
    (h : TyEquiv Γ₂ τ₁ τ₂) : TyEquiv Γ₁ τ₁ τ₂ := by
  induction h with
  | refl τ => exact .refl τ
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | arrCong _ _ ih₁ ih₂ => exact .arrCong ih₁ ih₂
  | prodCong _ _ ih₁ ih₂ => exact .prodCong ih₁ ih₂
  | @manifest p t τ hm =>
    obtain ⟨τ', hm', heq⟩ := lookupManifest_of_ctxSub hctx hm
    exact .trans (.manifest hm') heq

/-- **Signature-Subtyping Narrowing:** Narrowing the module context `Γ₁ <: Γ₂` preserves every
signature subtyping derivation `Γ₂ ⊢ S₁ <: S₂`. -/
theorem subSig_narrow {Γ₁ Γ₂ : ModCtx} {S₁ S₂ : Sig}
    (hsub : SubSig Γ₂ S₁ S₂) (hctx : CtxSub Γ₁ Γ₂) : SubSig Γ₁ S₁ S₂ := by
  induction hsub generalizing Γ₁ with
  | @structSub Γ specs₁ specs₂ habs hman hval hmodEx hmodSub ihmod =>
    have hctx' : CtxSub (.structSig specs₁ :: Γ₁) (.structSig specs₁ :: Γ) :=
      .cons hctx (subSig_refl (.structSig specs₁) Γ₁)
    apply SubSig.structSub
    · exact habs
    · intro t τ₂ ht
      obtain ⟨τ₁, h₁, heq⟩ := hman t τ₂ ht
      exact ⟨τ₁, h₁, tyEquiv_narrow hctx' heq⟩
    · intro x τ₂ hx
      obtain ⟨τ₁, h₁, heq⟩ := hval x τ₂ hx
      exact ⟨τ₁, h₁, tyEquiv_narrow hctx' heq⟩
    · exact hmodEx
    · intro m S₁ S₂ hm h₁
      exact ihmod m S₁ S₂ hm h₁ hctx'
  | @functorSub Γ A₁ A₂ B₁ B₂ _ _ ihdom ihcod =>
    have hctx' : CtxSub (A₂ :: Γ₁) (A₂ :: Γ) :=
      .cons hctx (subSig_refl A₂ Γ₁)
    exact .functorSub (ihdom hctx) (ihcod hctx')

mutual
/-- **Transitivity of Dependent Signature Subtyping (by structural recursion on the middle
signature `S₂`):** `Γ ⊢ S₁ <: S₂` and `Γ ⊢ S₂ <: S₃` imply `Γ ⊢ S₁ <: S₃`. -/
theorem subSig_trans_aux : ∀ (S₂ : Sig) {Γ : ModCtx} {S₁ S₃ : Sig},
    SubSig Γ S₁ S₂ → SubSig Γ S₂ S₃ → SubSig Γ S₁ S₃
  | .structSig specs₂, Γ, S₁, S₃, h₁₂, h₂₃ => by
    cases h₁₂ with
    | @structSub _ specs₁ _ habs₁₂ hman₁₂ hval₁₂ hmodEx₁₂ hmodSub₁₂ =>
      cases h₂₃ with
      | @structSub _ _ specs₃ habs₂₃ hman₂₃ hval₂₃ hmodEx₂₃ hmodSub₂₃ =>
        have hctx12 : CtxSub (.structSig specs₁ :: Γ) (.structSig specs₂ :: Γ) :=
          .cons (ctxSub_refl Γ) (.structSub habs₁₂ hman₁₂ hval₁₂ hmodEx₁₂ hmodSub₁₂)
        apply SubSig.structSub
        · intro t ht₃
          obtain ⟨o₂, ht₂⟩ := habs₂₃ t ht₃
          cases o₂ with
          | none => exact habs₁₂ t ht₂
          | some τ₂ =>
            obtain ⟨τ₁, ht₁, _⟩ := hman₁₂ t τ₂ ht₂
            exact ⟨some τ₁, ht₁⟩
        · intro t τ₃ ht₃
          obtain ⟨τ₂, ht₂, heq₂₃⟩ := hman₂₃ t τ₃ ht₃
          obtain ⟨τ₁, ht₁, heq₁₂⟩ := hman₁₂ t τ₂ ht₂
          exact ⟨τ₁, ht₁, .trans heq₁₂ (tyEquiv_narrow hctx12 heq₂₃)⟩
        · intro x τ₃ hx₃
          obtain ⟨τ₂, hx₂, heq₂₃⟩ := hval₂₃ x τ₃ hx₃
          obtain ⟨τ₁, hx₁, heq₁₂⟩ := hval₁₂ x τ₂ hx₂
          exact ⟨τ₁, hx₁, .trans heq₁₂ (tyEquiv_narrow hctx12 heq₂₃)⟩
        · intro m Sm₃ hm₃
          obtain ⟨Sm₂, hm₂, _⟩ := structSub_mod_exists hmodEx₂₃ hmodSub₂₃ hm₃
          exact hmodEx₁₂ m Sm₂ hm₂
        · intro m Sm₁ Sm₃ hm₃ hm₁
          obtain ⟨Sm₂, hm₂, hsub₂₃⟩ := structSub_mod_exists hmodEx₂₃ hmodSub₂₃ hm₃
          have hsub₁₂ := hmodSub₁₂ m Sm₁ Sm₂ hm₂ hm₁
          exact subSig_trans_in_specs specs₂ m Sm₂ hm₂ hsub₁₂ (subSig_narrow hsub₂₃ hctx12)
  | .functorSig A₂ B₂, Γ, S₁, S₃, h₁₂, h₂₃ => by
    cases h₁₂ with
    | @functorSub _ A₁ _ B₁ _ hdom₁₂ hcod₁₂ =>
      cases h₂₃ with
      | @functorSub _ _ A₃ _ B₃ hdom₂₃ hcod₂₃ =>
        have hdom₁₃ : SubSig Γ A₃ A₁ := subSig_trans_aux A₂ hdom₂₃ hdom₁₂
        have hctx32 : CtxSub (A₃ :: Γ) (A₂ :: Γ) := .cons (ctxSub_refl Γ) hdom₂₃
        have hcod₁₂' : SubSig (A₃ :: Γ) B₁ B₂ := subSig_narrow hcod₁₂ hctx32
        exact .functorSub hdom₁₃ (subSig_trans_aux B₂ hcod₁₂' hcod₂₃)

/-- Companion helper proving transitivity through any submodule `Sm₂` occurring in `specs₂`. -/
theorem subSig_trans_in_specs : ∀ (specs₂ : SpecList) (m : ModName) (Sm₂ : Sig),
    findModSpec specs₂ m = some Sm₂ →
    ∀ {Γ : ModCtx} {Sm₁ Sm₃ : Sig},
      SubSig Γ Sm₁ Sm₂ → SubSig Γ Sm₂ Sm₃ → SubSig Γ Sm₁ Sm₃
  | .nil, _, _, h, _, _, _, _, _ => by simp [findModSpec] at h
  | .absType _ rest, m, Sm₂, h, _, _, _, h₁₂, h₂₃ =>
    subSig_trans_in_specs rest m Sm₂ h h₁₂ h₂₃
  | .manType _ _ rest, m, Sm₂, h, _, _, _, h₁₂, h₂₃ =>
    subSig_trans_in_specs rest m Sm₂ h h₁₂ h₂₃
  | .valSpec _ _ rest, m, Sm₂, h, _, _, _, h₁₂, h₂₃ =>
    subSig_trans_in_specs rest m Sm₂ h h₁₂ h₂₃
  | .modSpec m' S' rest, m, Sm₂, h, _, _, _, h₁₂, h₂₃ => by
    simp only [findModSpec] at h
    by_cases heq : (m' == m) = true
    · simp [heq] at h
      subst h
      exact subSig_trans_aux S' h₁₂ h₂₃
    · simp [heq] at h
      exact subSig_trans_in_specs rest m Sm₂ h h₁₂ h₂₃
end

/-- **Transitivity of Dependent Signature Subtyping:**
`Γ ⊢ S₁ <: S₂` and `Γ ⊢ S₂ <: S₃` imply `Γ ⊢ S₁ <: S₃`. -/
theorem subSig_trans {Γ : ModCtx} {S₁ S₂ S₃ : Sig}
    (h₁₂ : SubSig Γ S₁ S₂) (h₂₃ : SubSig Γ S₂ S₃) : SubSig Γ S₁ S₃ :=
  subSig_trans_aux S₂ h₁₂ h₂₃

/-- **Transitivity of Pointwise Context Subtyping:** `Γ₁ <: Γ₂` and `Γ₂ <: Γ₃` imply `Γ₁ <: Γ₃`. -/
theorem ctxSub_trans {Γ₁ Γ₂ Γ₃ : ModCtx} (h₁₂ : CtxSub Γ₁ Γ₂) (h₂₃ : CtxSub Γ₂ Γ₃) :
    CtxSub Γ₁ Γ₃ := by
  induction h₁₂ generalizing Γ₃ with
  | nil => exact h₂₃
  | @cons Γ₁' Γ₂' S₁ S₂ hctx₁₂ hsub₁₂ ih =>
    cases h₂₃ with
    | @cons _ Γ₃' _ S₃ hctx₂₃ hsub₂₃ =>
      exact .cons (ih hctx₂₃) (subSig_trans hsub₁₂ (subSig_narrow hsub₂₃ hctx₁₂))

/-! ## Section 4: Strengthening Subtyping, Alias Sharing & Concrete-Context Invariants -/

mutual
/-- **Strengthening Subtyping Law (Leroy 1994, Sec. 2.5):**
Strengthening a signature `S` at any path `p` yields a subtype `Γ ⊢ (S / p) <: S`. -/
theorem strengthenSig_sub : ∀ (S : Sig) (Γ : ModCtx) (p : ModPath),
    SubSig Γ (strengthenSig S p) S
  | .structSig specs, Γ, p => by
    simp only [strengthenSig]
    apply SubSig.structSub
    · intro t ht
      rw [findTypeSpec_strengthen, ht]
      exact ⟨some (.proj (shiftPath 1 p) t), rfl⟩
    · intro t τ₂ ht
      rw [findTypeSpec_strengthen, ht]
      exact ⟨τ₂, rfl, .refl τ₂⟩
    · intro x τ₂ hx
      rw [findValSpec_strengthen]
      exact ⟨τ₂, hx, .refl τ₂⟩
    · intro m Sm hm
      rw [findModSpec_strengthen, hm]
      rfl
    · intro m S₁ Sm hm h₁
      rw [findModSpec_strengthen, hm] at h₁
      simp only [Option.map_some, Option.some.injEq] at h₁
      subst h₁
      exact strengthenSig_sub_in_specs specs (.structSig (strengthenSpecs specs (shiftPath 1 p)) :: Γ)
        (shiftPath 1 p) m Sm hm
  | .functorSig dom cod, Γ, _ =>
    subSig_refl (.functorSig dom cod) Γ

/-- Companion helper proving `SubSig Γ (strengthenSig Sm (.dot q m)) Sm` for submodules in `specs`. -/
theorem strengthenSig_sub_in_specs : ∀ (specs : SpecList) (Γ : ModCtx) (q : ModPath)
    (m : ModName) (Sm : Sig),
    findModSpec specs m = some Sm → SubSig Γ (strengthenSig Sm (.dot q m)) Sm
  | .nil, _, _, _, _, h => by simp [findModSpec] at h
  | .absType _ rest, Γ, q, m, Sm, h => strengthenSig_sub_in_specs rest Γ q m Sm h
  | .manType _ _ rest, Γ, q, m, Sm, h => strengthenSig_sub_in_specs rest Γ q m Sm h
  | .valSpec _ _ rest, Γ, q, m, Sm, h => strengthenSig_sub_in_specs rest Γ q m Sm h
  | .modSpec m' S' rest, Γ, q, m, Sm, h => by
    simp only [findModSpec] at h
    by_cases heq : (m' == m) = true
    · simp [heq] at h
      subst h
      exact strengthenSig_sub S' Γ (.dot q m)
    · simp [heq] at h
      exact strengthenSig_sub_in_specs rest Γ q m Sm h
end

/-- **Strengthening Alias-Sharing Equation (Leroy 1994, Sec. 2.5):**
When binding a module alias `module Y = p` under the strengthened signature `S / p` where
`S = sig specs end` declares an abstract type `type t`, the extended context `(S / p) :: Γ`
exposes the manifest sharing equation `Y.t ≡ p.t` (with `Y = var 0` and `p` shifted by `1`). -/
theorem strengthenSig_alias_sharing {Γ : ModCtx} {specs : SpecList} {p : ModPath} {t : TyName}
    (ht : findTypeSpec specs t = some none) :
    TyEquiv (strengthenSig (.structSig specs) p :: Γ)
      (.proj (.var 0) t) (.proj (shiftPath 1 p) t) := by
  apply TyEquiv.manifest
  unfold lookupManifest
  simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, strengthenSig, shiftSig, substSig]
  rw [findTypeSpec_subst, findTypeSpec_strengthen, ht]
  simp only [Option.map_some, substCTy, substCTy0]
  congr 1
  simp only [CTy.proj.injEq, and_true]
  unfold shiftPath
  rw [substPath_comp, substPath_comp]
  exact substPath_congr (fun k => by rfl) p

/-- **Width Subtyping (Dropping Head Value Spec):**
A structure signature with an additional value field `val x : τ` at the head is a subtype of the
signature with that field forgotten, provided `x` does not shadow a field in `rest`. -/
theorem subSig_width_drop_val (Γ : ModCtx) (x : ValName) (τ : CTy) (specs : SpecList)
    (hfresh : findValSpec specs x = none) :
    SubSig Γ (.structSig (.valSpec x τ specs)) (.structSig specs) := by
  apply SubSig.structSub
  · intro t ht
    exact ⟨none, ht⟩
  · intro t τ₂ ht
    exact ⟨τ₂, ht, .refl τ₂⟩
  · intro y τ₂ hy
    have hne : (x == y) = false := by
      cases hxy : (x == y) with
      | false => rfl
      | true =>
        have heq : x = y := beq_iff_eq.mp hxy
        subst heq
        rw [hfresh] at hy
        cases hy
    exact ⟨τ₂, by simp [findValSpec, hne, hy], .refl τ₂⟩
  · intro m Sm hm
    simp only [findModSpec] at hm ⊢
    simp [hm]
  · intro m S₁ Sm hm h₁
    simp only [findModSpec] at hm h₁
    rw [hm] at h₁
    cases h₁
    exact subSig_refl_in_specs specs _ m S₁ hm

/-- **Abstraction Subtyping (Forgetting a Manifest Type Equation):**
Replacing a manifest type equation `type t = τ` at the head of a structure signature with an
abstract type declaration `type t` yields a valid supertype. -/
theorem subSig_abstract_head (Γ : ModCtx) (t : TyName) (τ : CTy) (specs : SpecList) :
    SubSig Γ (.structSig (.manType t τ specs)) (.structSig (.absType t specs)) := by
  apply SubSig.structSub
  · intro t' ht'
    simp only [findTypeSpec] at ht' ⊢
    by_cases heq : (t == t') = true
    · simp [heq]
    · simp [heq] at ht' ⊢
      exact ⟨none, ht'⟩
  · intro t' τ₂ ht'
    simp only [findTypeSpec] at ht' ⊢
    by_cases heq : (t == t') = true
    · simp [heq] at ht'
    · simp [heq] at ht' ⊢
      exact ⟨τ₂, ht', .refl τ₂⟩
  · intro x τ₂ hx
    exact ⟨τ₂, hx, .refl τ₂⟩
  · intro m Sm hm
    simp only [findModSpec] at hm ⊢
    simp [hm]
  · intro m S₁ Sm hm h₁
    simp only [findModSpec] at hm h₁
    rw [hm] at h₁
    cases h₁
    exact subSig_refl_in_specs specs _ m S₁ hm

/-- **Concrete Module Context:** Every signature bound in `Γ` is concrete (`IsConcreteSig`). -/
def ConcreteCtx : ModCtx → Prop
  | [] => True
  | S :: Γ' => IsConcreteSig S ∧ ConcreteCtx Γ'

/-- Looking up any path in a `ConcreteCtx` returns a concrete signature. -/
theorem lookupSig_concrete {Γ : ModCtx} (hc : ConcreteCtx Γ) (p : ModPath) {S : Sig}
    (hl : lookupSig Γ p = some S) : IsConcreteSig S := by
  induction p generalizing S with
  | var k =>
    induction Γ generalizing k S with
    | nil => simp [lookupSig] at hl
    | cons T Γ' ihΓ =>
      rcases hc with ⟨hT, hΓ'⟩
      cases k with
      | zero =>
        simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact isConcreteSig_subst (shiftModSubst 1) T hT
      | succ j =>
        simp only [lookupSig, List.getElem?_cons_succ, Option.map_eq_some_iff] at hl
        rcases hl with ⟨Sj, hget, rfl⟩
        have hSj : IsConcreteSig (shiftSig (j + 1) Sj) :=
          ihΓ hΓ' j (by simp [lookupSig, hget])
        have hshift : shiftSig (j + 1 + 1) Sj = shiftSig 1 (shiftSig (j + 1) Sj) :=
          (shiftSig_shiftSig 1 (j + 1) Sj).symm
        rw [hshift]
        exact isConcreteSig_subst (shiftModSubst 1) _ hSj
  | dot p' m ih =>
    simp only [lookupSig] at hl
    cases hp' : lookupSig Γ p' with
    | none => simp [hp'] at hl
    | some Sp =>
      rw [hp'] at hl
      cases Sp with
      | functorSig _ _ => simp at hl
      | structSig specs =>
        simp only [Option.map_eq_some_iff] at hl
        rcases hl with ⟨Sm, hfind, rfl⟩
        have hSp : IsConcreteSpecs specs := ih hp'
        have hSm : IsConcreteSig Sm := findModSpec_concrete specs hSp hfind
        exact isConcreteSig_subst (subst0ModSubst p') Sm hSm

end PNP.Leroy94StrengtheningSubtypingCore
