/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE

/-!
# Rogers (`1958`) Acceptable Programming Systems — Core Axioms & Characterization

Formalizes the foundational framework of Hartley Rogers Jr., *"Gödel numberings of partial
recursive functions"*, *Journal of Symbolic Logic* 23(3):331–341 (1958)
(`doi:10.2307/2964292`).

## Main Definitions

- `Numbering`: an indexing `φ : ℕ → ℕ →. ℕ` of unary partial functions on `ℕ`.
- `HasUniversalEval φ`: the binary evaluation map `(e, x) ↦ φ e x` is partial recursive.
- `CoversPartrec φ`: every unary partial recursive function appears in the range of `φ`.
- `HasSmn φ`: `φ` admits a total computable `s-m-n` (parameterization) function
  `s : ℕ → ℕ → ℕ` satisfying `φ (s e a) x = φ e (Nat.pair a x)`.
- `Translatable φ ψ`, `InjTranslatable φ ψ`, `BiTranslatable φ ψ`, `InjBiTranslatable φ ψ`,
  and `NumIso φ ψ`: computable translation, one-one computable translation, mutual
  translatability, and recursive isomorphism of numberings.
- `AcceptableNumbering φ`: Rogers' axiomatization of an acceptable programming system (Gödel
  numbering), combining `HasUniversalEval`, `CoversPartrec`, and `HasSmn`.
- `stdNum`: the canonical acceptable numbering induced by Mathlib's `Nat.Partrec.Code`
  (Carneiro, 2019).

## Main Results

- `computable_inv_of_bijective` and `numIso_iff_computable_bijective`: every computable
  bijection on `ℕ` has an automatically computable inverse via unbounded search (`Nat.rfind`).
- `stdNum_acceptable`: `stdNum` is an acceptable programming system.
- `rogers58_acceptable_iff_biTranslatable_std`: a numbering `φ` is acceptable if and only if
  `φ` is mutually computably translatable with `stdNum`.
- `rogers58_acceptable_iff_universal_computable`: Rogers' universal characterization — `φ` is
  acceptable if and only if `φ` is a computable numbering into which every computable numbering
  translates.
- `acceptable_biTranslatable_of_acceptable`, `acceptable_of_biTranslatable`, and
  `acceptable_effective_comp`: closure properties and effective composition in every acceptable
  numbering.
-/

namespace PNP.Rogers58

open Denumerable Encodable

/-! ## Section 1: Numberings, Translatability, and Recursive Isomorphism -/

/-- A numbering of unary partial functions on `ℕ` assigns to each natural-number index `e` a
partial function `φ e : ℕ →. ℕ`. -/
abbrev Numbering : Type := ℕ → ℕ →. ℕ

/-- A numbering `φ` has a universal partial computable evaluator when the two-argument map
`(e, x) ↦ φ e x` is partial recursive (`Partrec₂ φ`). -/
def HasUniversalEval (φ : Numbering) : Prop :=
  Partrec₂ φ

/-- A numbering `φ` covers all unary partial computable functions when every `Partrec` function
`f : ℕ →. ℕ` has at least one index `e` with `φ e = f`. -/
def CoversPartrec (φ : Numbering) : Prop :=
  ∀ f : ℕ →. ℕ, Partrec f → ∃ e : ℕ, φ e = f

/-- A numbering `φ` satisfies the `s-m-n` (parameterization) theorem when there is a total
computable binary function `s : ℕ → ℕ → ℕ` specializing the first coordinate of a paired input:
`φ (s e a) x = φ e (Nat.pair a x)`. -/
def HasSmn (φ : Numbering) : Prop :=
  ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧ ∀ e a x : ℕ, φ (s e a) x = φ e (Nat.pair a x)

/-- Computable translatability (`φ ≤ ψ`): there exists a total computable compiler `t : ℕ → ℕ`
preserving semantics `φ e = ψ (t e)` for all `e`. -/
def Translatable (φ ψ : Numbering) : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ e : ℕ, φ e = ψ (t e)

/-- One-one (injective) computable translatability (`φ ≤_1 ψ`): there exists an injective total
computable compiler `t : ℕ → ℕ` with `φ e = ψ (t e)` for all `e`. -/
def InjTranslatable (φ ψ : Numbering) : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ Function.Injective t ∧ ∀ e : ℕ, φ e = ψ (t e)

/-- Mutual computable translatability (`φ ≡ ψ`): `φ` and `ψ` translate computably into each
other. -/
def BiTranslatable (φ ψ : Numbering) : Prop :=
  Translatable φ ψ ∧ Translatable ψ φ

/-- Mutual one-one computable translatability (`φ ≡_1 ψ`): `φ` and `ψ` translate injectively and
computably into each other. -/
def InjBiTranslatable (φ ψ : Numbering) : Prop :=
  InjTranslatable φ ψ ∧ InjTranslatable ψ φ

/-- Recursive isomorphism of numberings (`φ ≅ ψ`): there exists a bijection `h : ℕ ≃ ℕ` whose
forward and inverse maps are both computable and which satisfies `φ e = ψ (h e)` for all `e`. -/
def NumIso (φ ψ : Numbering) : Prop :=
  ∃ h : ℕ ≃ ℕ, Computable h ∧ Computable h.symm ∧ ∀ e : ℕ, φ e = ψ (h e)

/-- `Translatable` is reflexive via the identity compiler. -/
theorem Translatable.refl (φ : Numbering) : Translatable φ φ :=
  ⟨id, Computable.id, fun _ => rfl⟩

/-- `Translatable` is transitive by composing computable compilers. -/
theorem Translatable.trans {φ ψ χ : Numbering}
    (h₁ : Translatable φ ψ) (h₂ : Translatable ψ χ) : Translatable φ χ := by
  rcases h₁ with ⟨t₁, ht₁, hφψ⟩
  rcases h₂ with ⟨t₂, ht₂, hψχ⟩
  exact ⟨t₂ ∘ t₁, ht₂.comp ht₁, fun e => (hφψ e).trans (hψχ (t₁ e))⟩

/-- Every injective computable translation forgets injectivity to a computable translation. -/
theorem InjTranslatable.toTranslatable {φ ψ : Numbering} (h : InjTranslatable φ ψ) :
    Translatable φ ψ := by
  rcases h with ⟨t, ht, _, heq⟩
  exact ⟨t, ht, heq⟩

/-- `InjTranslatable` is reflexive via the identity function. -/
theorem InjTranslatable.refl (φ : Numbering) : InjTranslatable φ φ :=
  ⟨id, Computable.id, Function.injective_id, fun _ => rfl⟩

/-- `InjTranslatable` is transitive by composing injective computable compilers. -/
theorem InjTranslatable.trans {φ ψ χ : Numbering}
    (h₁ : InjTranslatable φ ψ) (h₂ : InjTranslatable ψ χ) : InjTranslatable φ χ := by
  rcases h₁ with ⟨t₁, ht₁, hinj₁, hφψ⟩
  rcases h₂ with ⟨t₂, ht₂, hinj₂, hψχ⟩
  exact ⟨t₂ ∘ t₁, ht₂.comp ht₁, hinj₂.comp hinj₁, fun e => (hφψ e).trans (hψχ (t₁ e))⟩

/-- `BiTranslatable` is reflexive. -/
theorem BiTranslatable.refl (φ : Numbering) : BiTranslatable φ φ :=
  ⟨Translatable.refl φ, Translatable.refl φ⟩

/-- `BiTranslatable` is symmetric. -/
theorem BiTranslatable.symm {φ ψ : Numbering} (h : BiTranslatable φ ψ) : BiTranslatable ψ φ :=
  ⟨h.2, h.1⟩

/-- `BiTranslatable` is transitive. -/
theorem BiTranslatable.trans {φ ψ χ : Numbering}
    (h₁ : BiTranslatable φ ψ) (h₂ : BiTranslatable ψ χ) : BiTranslatable φ χ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Every mutual injective translation forgets injectivity to mutual translatability. -/
theorem InjBiTranslatable.toBiTranslatable {φ ψ : Numbering} (h : InjBiTranslatable φ ψ) :
    BiTranslatable φ ψ :=
  ⟨h.1.toTranslatable, h.2.toTranslatable⟩

/-- `InjBiTranslatable` is reflexive. -/
theorem InjBiTranslatable.refl (φ : Numbering) : InjBiTranslatable φ φ :=
  ⟨InjTranslatable.refl φ, InjTranslatable.refl φ⟩

/-- `InjBiTranslatable` is symmetric. -/
theorem InjBiTranslatable.symm {φ ψ : Numbering} (h : InjBiTranslatable φ ψ) :
    InjBiTranslatable ψ φ :=
  ⟨h.2, h.1⟩

/-- `InjBiTranslatable` is transitive. -/
theorem InjBiTranslatable.trans {φ ψ χ : Numbering}
    (h₁ : InjBiTranslatable φ ψ) (h₂ : InjBiTranslatable ψ χ) : InjBiTranslatable φ χ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- The inverse of any computable bijection on `ℕ` is automatically computable via unbounded
search (`Nat.rfind`). -/
theorem computable_inv_of_bijective (h : ℕ ≃ ℕ) (hh : Computable h) : Computable h.symm := by
  have heq_pred : ComputablePred (fun p : ℕ × ℕ => h p.2 = p.1) := by
    have hc : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
      (Primrec.eq (α := ℕ)).computablePred.decide
    exact (hc.comp ((hh.comp Computable.snd).pair Computable.fst)).computablePred
  have hex : ∀ y : ℕ, ∃ x : ℕ, h x = y := fun y => ⟨h.symm y, h.apply_symm_apply y⟩
  have hfind : Computable (fun y : ℕ => Nat.find (hex y)) :=
    Computable.find heq_pred hex
  refine hfind.of_eq fun y => ?_
  exact h.injective ((Nat.find_spec (hex y)).trans (h.apply_symm_apply y).symm)

/-- Recursive isomorphism `NumIso φ ψ` is equivalent to the existence of a computable bijection
`h : ℕ → ℕ` satisfying `∀ e, φ e = ψ (h e)`. -/
theorem numIso_iff_computable_bijective {φ ψ : Numbering} :
    NumIso φ ψ ↔ ∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧ ∀ e : ℕ, φ e = ψ (h e) := by
  constructor
  · rintro ⟨h, hh, _, heq⟩
    exact ⟨h, hh, h.bijective, heq⟩
  · rintro ⟨h, hh, hbij, heq⟩
    let e : ℕ ≃ ℕ := Equiv.ofBijective h hbij
    have he : Computable e := hh.of_eq fun _ => rfl
    exact ⟨e, he, computable_inv_of_bijective e he, heq⟩

/-- `NumIso` is reflexive via `Equiv.refl`. -/
theorem NumIso.refl (φ : Numbering) : NumIso φ φ :=
  ⟨Equiv.refl ℕ, Computable.id, Computable.id, fun _ => rfl⟩

/-- `NumIso` is symmetric via `Equiv.symm`. -/
theorem NumIso.symm {φ ψ : Numbering} (h : NumIso φ ψ) : NumIso ψ φ := by
  rcases h with ⟨e, he, heinv, hφψ⟩
  refine ⟨e.symm, heinv, he, fun y => ?_⟩
  have h1 := hφψ (e.symm y)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

/-- `NumIso` is transitive via `Equiv.trans`. -/
theorem NumIso.trans {φ ψ χ : Numbering} (h₁ : NumIso φ ψ) (h₂ : NumIso ψ χ) : NumIso φ χ := by
  rcases h₁ with ⟨e₁, he₁, he₁inv, hφψ⟩
  rcases h₂ with ⟨e₂, he₂, he₂inv, hψχ⟩
  exact ⟨e₁.trans e₂, he₂.comp he₁, he₁inv.comp he₂inv, fun x => (hφψ x).trans (hψχ (e₁ x))⟩

/-- Every recursive isomorphism gives mutual one-one computable translatability. -/
theorem NumIso.toInjBiTranslatable {φ ψ : Numbering} (h : NumIso φ ψ) :
    InjBiTranslatable φ ψ := by
  rcases h with ⟨e, he, heinv, hφψ⟩
  refine ⟨⟨e, he, e.injective, hφψ⟩, ⟨e.symm, heinv, e.symm.injective, fun y => ?_⟩⟩
  have h1 := hφψ (e.symm y)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

/-- Every recursive isomorphism gives mutual computable translatability. -/
theorem NumIso.toBiTranslatable {φ ψ : Numbering} (h : NumIso φ ψ) : BiTranslatable φ ψ :=
  h.toInjBiTranslatable.toBiTranslatable

/-! ## Section 2: Acceptable Programming Systems & Canonical `Nat.Partrec.Code` Numbering -/

/-- **Acceptable Programming System (Gödel Numbering, Rogers 1958):**
A numbering `φ : ℕ → ℕ →. ℕ` that has (1) a universal partial computable evaluator,
(2) surjectivity onto all unary partial computable functions, and (3) a total computable
`s-m-n` parameterization function. -/
structure AcceptableNumbering (φ : Numbering) : Prop where
  -- The binary evaluator `(e, x) ↦ φ e x` is partial computable.
  universal_eval : HasUniversalEval φ
  -- Every unary partial computable function has an index in `φ`.
  covers_partrec : CoversPartrec φ
  -- There is a total computable `s-m-n` specialization function for `φ`.
  has_smn : HasSmn φ

/-- The canonical numbering `stdNum` induced by Mathlib's `Nat.Partrec.Code` via its
denumerable encoding `ofNat Nat.Partrec.Code`. -/
def stdNum : Numbering :=
  fun e x => Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code e) x

/-- `stdNum` has a universal partial computable evaluator. -/
theorem stdNum_hasUniversalEval : HasUniversalEval stdNum :=
  Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst) Computable.snd

/-- `stdNum` covers every unary partial computable function via `Nat.Partrec.Code.exists_code`. -/
theorem stdNum_coversPartrec : CoversPartrec stdNum := by
  intro f hf
  rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf) with ⟨c, rfl⟩
  refine ⟨encode c, ?_⟩
  funext x
  simp [stdNum]

/-- `stdNum` satisfies the `s-m-n` theorem via `Nat.Partrec.Code.curry`. -/
theorem stdNum_hasSmn : HasSmn stdNum := by
  refine ⟨fun e a => encode (Nat.Partrec.Code.curry (ofNat Nat.Partrec.Code e) a), ?_, ?_⟩
  · have hcurry : Computable₂ (fun e a : ℕ => Nat.Partrec.Code.curry (ofNat Nat.Partrec.Code e) a) :=
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp
        ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst) Computable.snd).to₂
    exact Computable.encode.comp₂ hcurry
  · intro e a x
    simp [stdNum]

/-- Mathlib's canonical `Nat.Partrec.Code` numbering `stdNum` is an acceptable programming
system. -/
theorem stdNum_acceptable : AcceptableNumbering stdNum :=
  ⟨stdNum_hasUniversalEval, stdNum_coversPartrec, stdNum_hasSmn⟩

/-! ## Section 3: Rogers' Universal Translation Characterization -/

/-- Any numbering translatable into a numbering with a universal partial computable evaluator
also has a universal partial computable evaluator. -/
theorem hasUniversalEval_of_translatable {φ ψ : Numbering}
    (ht : Translatable φ ψ) (hψ : HasUniversalEval ψ) : HasUniversalEval φ := by
  rcases ht with ⟨t, ht, hφψ⟩
  refine (hψ.comp (ht.comp Computable.fst) Computable.snd).of_eq fun p => ?_
  exact (congrFun (hφψ p.1) p.2).symm

/-- Every computable numbering `φ` (`HasUniversalEval φ`) translates computably into `stdNum`. -/
theorem translatable_to_stdNum_of_universalEval {φ : Numbering} (hφ : HasUniversalEval φ) :
    Translatable φ stdNum := by
  have hunp : Nat.Partrec (Nat.unpaired φ) := Partrec₂.unpaired'.mpr hφ
  rcases Nat.Partrec.Code.exists_code.mp hunp with ⟨c, hc⟩
  refine ⟨fun e => encode (Nat.Partrec.Code.curry c e), ?_, ?_⟩
  · exact Computable.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  · intro e
    funext x
    have hcx : Nat.Partrec.Code.eval c (Nat.pair e x) = φ e x := by
      rw [hc]
      simp [Nat.unpaired]
    simp [stdNum, hcx]

/-- Any numbering covering all partial recursive functions with `s-m-n` receives a computable
translation from `stdNum`. -/
theorem translatable_stdNum_of_coversPartrec_hasSmn {φ : Numbering}
    (hcov : CoversPartrec φ) (hsmn : HasSmn φ) : Translatable stdNum φ := by
  rcases hsmn with ⟨s, hs, hseq⟩
  have hu_part : Partrec (Nat.unpaired stdNum) := Partrec₂.unpaired.mpr stdNum_hasUniversalEval
  rcases hcov (Nat.unpaired stdNum) hu_part with ⟨u, hu⟩
  refine ⟨fun e => s u e, hs.comp (Computable.const u) Computable.id, ?_⟩
  intro e
  funext x
  have h1 : φ (s u e) x = φ u (Nat.pair e x) := hseq u e x
  rw [h1, hu]
  simp [Nat.unpaired]

/-- Any numbering receiving a translation from `stdNum` covers all partial computable
functions. -/
theorem coversPartrec_of_translatable_from_stdNum {φ : Numbering}
    (ht : Translatable stdNum φ) : CoversPartrec φ := by
  intro f hf
  rcases stdNum_coversPartrec f hf with ⟨e, he⟩
  rcases ht with ⟨t, _, hst⟩
  exact ⟨t e, (hst e).symm.trans he⟩

/-- Any computable numbering receiving a computable translation from `stdNum` inherits an
effective `s-m-n` function by pulling back `Nat.Partrec.Code.curry`. -/
theorem hasSmn_of_universalEval_translatable {φ : Numbering}
    (heval : HasUniversalEval φ) (ht : Translatable stdNum φ) : HasSmn φ := by
  rcases ht with ⟨t, ht, hst⟩
  let F : ℕ →. ℕ := fun p => φ p.unpair.1.unpair.1 (Nat.pair p.unpair.1.unpair.2 p.unpair.2)
  have hF : Nat.Partrec F := by
    refine Partrec.nat_iff.mp ?_
    have he_arg : Computable (fun p : ℕ => p.unpair.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
    have hx_arg : Computable (fun p : ℕ => Nat.pair p.unpair.1.unpair.2 p.unpair.2) :=
      Primrec₂.natPair.to_comp.comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
        (Computable.snd.comp Computable.unpair)
    exact heval.comp he_arg hx_arg
  rcases Nat.Partrec.Code.exists_code.mp hF with ⟨cF, hcF⟩
  refine ⟨fun e a => t (encode (Nat.Partrec.Code.curry cF (Nat.pair e a))), ?_, ?_⟩
  · have hpair : Computable₂ (fun e a : ℕ => Nat.pair e a) := Primrec₂.natPair.to_comp
    have hcurry : Computable₂ (fun e a : ℕ => Nat.Partrec.Code.curry cF (Nat.pair e a)) :=
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp
        (Computable.const cF) hpair).to₂
    exact ht.comp₂ (Computable.encode.comp₂ hcurry)
  · intro e a x
    have h1 := congrFun (hst (encode (Nat.Partrec.Code.curry cF (Nat.pair e a)))) x
    rw [← h1]
    simp only [stdNum, ofNat_encode, Nat.Partrec.Code.eval_curry]
    rw [hcF]
    simp [F]

/-- **Rogers' Universal Translation Characterization (`rogers58_acceptable_iff_biTranslatable_std`):**
A numbering `φ` is an acceptable programming system if and only if `φ` is mutually computably
translatable with Mathlib's canonical numbering `stdNum`. -/
theorem rogers58_acceptable_iff_biTranslatable_std (φ : Numbering) :
    AcceptableNumbering φ ↔ BiTranslatable φ stdNum := by
  constructor
  · intro hφ
    exact ⟨translatable_to_stdNum_of_universalEval hφ.universal_eval,
      translatable_stdNum_of_coversPartrec_hasSmn hφ.covers_partrec hφ.has_smn⟩
  · rintro ⟨h_to, h_from⟩
    have heval : HasUniversalEval φ := hasUniversalEval_of_translatable h_to stdNum_hasUniversalEval
    exact ⟨heval,
      coversPartrec_of_translatable_from_stdNum h_from,
      hasSmn_of_universalEval_translatable heval h_from⟩

/-- **Rogers' Universal Property (`rogers58_acceptable_iff_universal_computable`):**
A numbering `φ` is acceptable if and only if `φ` has a universal partial computable evaluator
and every numbering with a universal partial computable evaluator translates computably into
`φ`. -/
theorem rogers58_acceptable_iff_universal_computable (φ : Numbering) :
    AcceptableNumbering φ ↔
      HasUniversalEval φ ∧ ∀ ψ : Numbering, HasUniversalEval ψ → Translatable ψ φ := by
  constructor
  · intro hφ
    refine ⟨hφ.universal_eval, fun ψ hψ => ?_⟩
    have hψ_std : Translatable ψ stdNum := translatable_to_stdNum_of_universalEval hψ
    have hstd_φ : Translatable stdNum φ :=
      (rogers58_acceptable_iff_biTranslatable_std φ).mp hφ |>.2
    exact hψ_std.trans hstd_φ
  · rintro ⟨hφ, huniv⟩
    exact (rogers58_acceptable_iff_biTranslatable_std φ).mpr
      ⟨translatable_to_stdNum_of_universalEval hφ, huniv stdNum stdNum_hasUniversalEval⟩

/-- Any two acceptable programming systems are mutually computably translatable. -/
theorem acceptable_biTranslatable_of_acceptable {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hψ : AcceptableNumbering ψ) : BiTranslatable φ ψ :=
  ((rogers58_acceptable_iff_biTranslatable_std φ).mp hφ).trans
    ((rogers58_acceptable_iff_biTranslatable_std ψ).mp hψ).symm

/-- Acceptability is invariant under mutual computable translatability. -/
theorem acceptable_of_biTranslatable {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hb : BiTranslatable φ ψ) : AcceptableNumbering ψ :=
  (rogers58_acceptable_iff_biTranslatable_std ψ).mpr
    (hb.symm.trans ((rogers58_acceptable_iff_biTranslatable_std φ).mp hφ))

/-- Acceptability is invariant under recursive isomorphism. -/
theorem acceptable_of_numIso {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hiso : NumIso φ ψ) : AcceptableNumbering ψ :=
  acceptable_of_biTranslatable hφ hiso.toBiTranslatable

/-! ## Section 4: Derived Effective Combinators in Any Acceptable Numbering -/

/-- Every acceptable programming system admits an effective composition combinator `compFn`:
`φ (compFn e₁ e₂) x = (φ e₂ x).bind (φ e₁)`. -/
theorem acceptable_effective_comp {φ : Numbering} (hφ : AcceptableNumbering φ) :
    ∃ compFn : ℕ → ℕ → ℕ, Computable₂ compFn ∧
      ∀ e₁ e₂ x : ℕ, φ (compFn e₁ e₂) x = (φ e₂ x).bind (φ e₁) := by
  rcases hφ.has_smn with ⟨s, hs, hseq⟩
  let G : ℕ →. ℕ := fun p => (φ p.unpair.1.unpair.2 p.unpair.2).bind (φ p.unpair.1.unpair.1)
  have hG : Partrec G := by
    have he₁ : Computable (fun p : ℕ => p.unpair.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
    have he₂ : Computable (fun p : ℕ => p.unpair.1.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
    have hx : Computable (fun p : ℕ => p.unpair.2) :=
      Computable.snd.comp Computable.unpair
    exact (hφ.universal_eval.comp he₂ hx).bind
      (hφ.universal_eval.comp (he₁.comp Computable.fst) Computable.snd).to₂
  rcases hφ.covers_partrec G hG with ⟨u, hu⟩
  refine ⟨fun e₁ e₂ => s u (Nat.pair e₁ e₂), ?_, ?_⟩
  · exact (hs.comp (Computable.const u) Primrec₂.natPair.to_comp).to₂
  · intro e₁ e₂ x
    rw [hseq, hu]
    simp [G]

/-- Every acceptable programming system admits an effective two-parameter `s-m-n` combinator
specializing two paired parameters at once. -/
theorem acceptable_hasSmn₂ {φ : Numbering} (hφ : AcceptableNumbering φ) :
    ∃ s₂ : ℕ → ℕ → ℕ → ℕ,
      Computable (fun p : (ℕ × ℕ) × ℕ => s₂ p.1.1 p.1.2 p.2) ∧
      ∀ e a b x : ℕ, φ (s₂ e a b) x = φ e (Nat.pair (Nat.pair a b) x) := by
  rcases hφ.has_smn with ⟨s, hs, hseq⟩
  refine ⟨fun e a b => s e (Nat.pair a b), ?_, ?_⟩
  · exact hs.comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  · intro e a b x
    exact hseq e (Nat.pair a b) x

end PNP.Rogers58
