/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Equiv.Basic
import PNP.SP82OmegaCPOAndEPPairCore
import PNP.SP82BilinearLimitColimitCore

/-!
# Recursive Domain Equations, Minimal Invariants, `D_∞`, and Cantor's Obstruction (Smyth & Plotkin 1982)

This module formalizes **Flagship Theorem 2** and **Flagship Theorem 3** of M. B. Smyth and
G. D. Plotkin's landmark paper *The Category-Theoretic Solution of Recursive Domain Equations*,
SIAM Journal on Computing **11**(4):761–783 (November 1982), `doi:10.1137/0211062`:

1. **Locally Continuous Endofunctors (`LocContEndo`), Mixed-Variance Bifunctors
   (`LocContBifunctor`), & Bilimit Preservation (`sp82_locCont_preserves_bilimit`):**
   - `LocContEndo` captures locally continuous endofunctors on `CPO_EP` preserving `epId`,
     `epComp`, and the Smyth–Plotkin bilimit criterion `IsBilimitCocone`.
   - `LocContBifunctor` captures locally continuous mixed-variance bifunctors
     `B : PCPOᵒᵖ × PCPO → PCPO` (`B.map : ContMap A₂ A₁ → ContMap B₁ B₂ → ContMap (B A₁ B₁) (B A₂ B₂)`),
     automatically yielding a diagonal `LocContEndo` (`B.diag`) that preserves all bilimits via
     `B.map_lub`.
   - `LocContCovFunctor` specializes to covariant locally continuous endofunctors.
2. **Flagship Theorem 2 (Recursive Domain Solution & Minimal Invariant — SP82 Theorem 3):**
   - For any `LocContEndo F` and initial seed `ep₀ : EPPair D₀ (F.obj D₀)`, defines
     `FixDomainFrom F D₀ ep₀ := Bilimit (iterChainFrom F D₀ ep₀)` and proves
     **`sp82_recursive_domain_iso_from`**: `F.obj (FixDomainFrom F D₀ ep₀) ≅_CPO FixDomainFrom F D₀ ep₀`.
   - Specializing to `D₀ = OneCPO` and `ep₀ = initEP (F.obj OneCPO)` gives `FixDomain F` and
     **`sp82_recursive_domain_iso`**: `F.obj (FixDomain F) ≅_CPO FixDomain F`.
   - **Minimal Invariant (`sp82_minimal_invariant`):** For any mixed-variance `LocContBifunctor B`,
     `ContMap.id (FixDomain B.diag)` is the **least fixed point** of
     `h ↦ fold ∘ B.map h h ∘ unfold` (Freyd–Pitts minimal invariant / Scott induction).
   - **Initial-Algebra / Final-Coalgebra Coincidence (Freyd algebraic compactness):**
     For any covariant `LocContCovFunctor F`, `FixDomain F.toEndo` is simultaneously a **final
     `F`-coalgebra in `PCPO`** (`sp82_final_coalgebra`) and (when `F` preserves strict maps) an
     **initial `F`-algebra in `CPO_⊥`** (`sp82_initial_algebra`).
3. **Flagship Theorem 3 (Canonical Applications, Sharpness Contrasts & Concrete Witnesses):**
   - **Application 1 (Scott's Extensional `D_∞ ≅ [D_∞ → D_∞]`):** Instantiates `funBifunctor`
     from `Flat Bool` with `e d = const d`, `p f = f ⊥` to build a non-trivial extensional
     reflexive domain `DInf ≅_CPO FunCPO DInf DInf` (`sp82_dInf_iso`, `sp82_dInf_nontrivial`,
     `sp82_dInf_extensional_lambda_model`, with `β`-reduction, `η`-extensionality, and internal
     fixed-point combinator `dInfY`), plus the minimal-invariant lifted reflexive domain
     `DInfLifted ≅_CPO LiftCPO (FunCPO DInfLifted DInfLifted)` starting from `OneCPO`.
   - **Application 2 (Lazy Natural Numbers `LNat ≅ SumCPO (Flat Unit) (LiftCPO LNat)`):**
     Constructs `LNat` with injective finite numerals `lnatOfNat n`, strictly ascending partial
     approximations `lnatApprox n = succ^[n] ⊥`, and maximal infinite limit `lnatOmega`
     satisfying `lnatSucc lnatOmega = lnatOmega` and `lnatOmega ≠ lnatOfNat n`.
   - **Sharpness Contrast 1 (Cantor's `Set` Obstruction vs. Continuous `D_∞` Bypass):**
     Proves `¬ Nonempty (α ≃ (α → Bool))` and `¬ Nonempty (α ≃ (α → α))` for any non-trivial
     type `α` (`cantor_no_equiv_self_fun`), directly juxtaposed with `CPOIso DInf (FunCPO DInf DInf)`
     (`sp82_cantor_contrast`).
   - **Sharpness Contrast 2 (Failure Without Continuity):** Exhibits an explicit monotone,
     non-Scott-continuous map `LNat → Flat Bool` agreeing with `const ⊥` on every finite
     approximation `D_n` yet differing at `lnatOmega` (`noncontinuous_monotone_fails_bilimit`).
   - **Kernel-Verified Concrete Witnesses:** `rfl`/`decide`-verified evaluations on finite
     `FlatVal Bool` and `LiftVal` `EPPair`s.

## Prior Art Credit

This development mechanizes core results of Dana Scott (1972 `D_∞`), Smyth & Plotkin (1982,
`doi:10.1137/0211062`), Peter Freyd (1990/1991 algebraic compactness), and Andrew Pitts (1996
minimal invariants), alongside the lineage of Isabelle/HOLCF (Müller–Nipkow–von Oheimb–Slotosch)
and Coq/Lean domain-theory libraries.
-/

namespace PNP.SP82RecursiveDomainEqTheorem

open PNP.SP82OmegaCPOAndEPPairCore
open PNP.SP82BilinearLimitColimitCore

/-! ### Section 1: Locally Continuous Endofunctors, Mixed-Variance Bifunctors, & Bilimit Preservation -/

/-- A locally continuous endofunctor on `CPO_EP` (Smyth & Plotkin 1982 §3): maps objects and
`EPPair`s functorially and preserves the bilimit approximation criterion `IsBilimitCocone`. -/
structure LocContEndo where
  -- Action on pointed `ω`-CPOs.
  obj : PCPO → PCPO
  -- Action on embedding–projection pairs.
  mapEP : ∀ {A B : PCPO}, EPPair A B → EPPair (obj A) (obj B)
  -- Preservation of identity `EPPair`s.
  mapEP_id : ∀ A : PCPO, mapEP (epId A) = epId (obj A)
  -- Preservation of composition in `CPO_EP`.
  mapEP_comp : ∀ {A B C : PCPO} (g : EPPair B C) (f : EPPair A B),
    mapEP (epComp g f) = epComp (mapEP g) (mapEP f)
  -- Preservation of directed suprema of `e ∘ p` approximations on bilimit cocones.
  preserves_bilimit : ∀ {D : EPChain} {L : PCPO} (μ : EPCocone D L),
    IsBilimitCocone μ →
    IsBilimitCocone
      ({ ep := fun n => mapEP (μ.ep n)
         compat := fun n => by rw [← mapEP_comp, μ.compat n] } :
        EPCocone { obj := fun n => obj (D.obj n), ep := fun n => mapEP (D.ep n) } (obj L))

/-- Image of an `EPChain` under a `LocContEndo`. -/
abbrev LocContEndo.mapChain (F : LocContEndo) (D : EPChain) : EPChain where
  obj n := F.obj (D.obj n)
  ep n := F.mapEP (D.ep n)

/-- Image of an `EPCocone` under a `LocContEndo`. -/
def LocContEndo.mapCocone (F : LocContEndo) {D : EPChain} {L : PCPO} (μ : EPCocone D L) :
    EPCocone (F.mapChain D) (F.obj L) where
  ep n := F.mapEP (μ.ep n)
  compat n := by
    change epComp (F.mapEP (μ.ep (n + 1))) (F.mapEP (D.ep n)) = F.mapEP (μ.ep n)
    rw [← F.mapEP_comp, μ.compat n]

/-- **Locally Continuous Functors Preserve Bilimits (`sp82_locCont_preserves_bilimit`):**
For any `LocContEndo F` and any `EPChain D`, `F.mapCocone (bilimitCocone D)` is a bilimit
cocone for `F.mapChain D`, yielding a canonical isomorphism
`CPOIso (Bilimit (F.mapChain D)) (F.obj (Bilimit D))`. -/
theorem sp82_locCont_preserves_bilimit (F : LocContEndo) (D : EPChain) :
    IsBilimitCocone (F.mapCocone (bilimitCocone D)) :=
  F.preserves_bilimit (bilimitCocone D) (sp82_bilimit_lub_id D)

/-- Canonical isomorphism `Bilimit (F.mapChain D) ≅_CPO F.obj (Bilimit D)` witnessing
bilimit preservation. -/
def bilimitPreserveIso (F : LocContEndo) (D : EPChain) :
    CPOIso (Bilimit (F.mapChain D)) (F.obj (Bilimit D)) :=
  bilimitIsoOfLubId (F.mapCocone (bilimitCocone D)) (sp82_locCont_preserves_bilimit F D)

/-- A **locally continuous mixed-variance bifunctor** `B : PCPOᵒᵖ × PCPO → PCPO` (contravariant
in its first argument, covariant in its second argument). -/
structure LocContBifunctor where
  -- Action on pairs of pointed `ω`-CPOs.
  obj : PCPO → PCPO → PCPO
  -- Mixed-variance action on Scott-continuous maps.
  map : ∀ {A₁ A₂ B₁ B₂ : PCPO},
    ContMap A₂ A₁ → ContMap B₁ B₂ → ContMap (obj A₁ B₁) (obj A₂ B₂)
  -- Identity preservation.
  map_id : ∀ (A B : PCPO), map (ContMap.id A) (ContMap.id B) = ContMap.id (obj A B)
  -- Mixed-variance composition law.
  map_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : PCPO}
    (f₁ : ContMap A₂ A₁) (f₂ : ContMap A₃ A₂) (g₁ : ContMap B₁ B₂) (g₂ : ContMap B₂ B₃),
    map (f₁.comp f₂) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁)
  -- Local monotonicity in both map arguments.
  map_mono : ∀ {A₁ A₂ B₁ B₂ : PCPO}
    {f₁ f₂ : ContMap A₂ A₁} {g₁ g₂ : ContMap B₁ B₂},
    f₁ ≤ f₂ → g₁ ≤ g₂ → map f₁ g₁ ≤ map f₂ g₂
  -- Local Scott-continuity in both map arguments simultaneously.
  map_lub : ∀ {A₁ A₂ B₁ B₂ : PCPO}
    (cf : OmegaChain (FunCPO A₂ A₁)) (cg : OmegaChain (FunCPO B₁ B₂)),
    map ((FunCPO A₂ A₁).lub cf) ((FunCPO B₁ B₂).lub cg) =
      (FunCPO (obj A₁ B₁) (obj A₂ B₂)).lub
        ⟨fun n => map (cf n) (cg n),
          fun _ _ h => map_mono (cf.mono h) (cg.mono h)⟩

/-- Action of a `LocContBifunctor` on pairs of `EPPair`s. -/
def LocContBifunctor.mapEP (B : LocContBifunctor) {A₁ A₂ B₁ B₂ : PCPO}
    (ep₁ : EPPair A₁ A₂) (ep₂ : EPPair B₁ B₂) :
    EPPair (B.obj A₁ B₁) (B.obj A₂ B₂) where
  e := B.map ep₁.p ep₂.e
  p := B.map ep₁.e ep₂.p
  pe_eq := by rw [← B.map_comp, ep₁.pe_eq, ep₂.pe_eq, B.map_id]
  ep_le := by
    rw [← B.map_comp]
    calc
      B.map (ep₁.e.comp ep₁.p) (ep₂.e.comp ep₂.p) ≤ B.map (ContMap.id A₂) (ContMap.id B₂) :=
        B.map_mono ep₁.ep_le ep₂.ep_le
      _ = ContMap.id (B.obj A₂ B₂) := B.map_id A₂ B₂

/-- Diagonal `LocContEndo` `X ↦ B.obj X X` induced by any locally continuous mixed-variance
bifunctor `B`. -/
abbrev LocContBifunctor.diag (B : LocContBifunctor) : LocContEndo where
  obj X := B.obj X X
  mapEP ep := B.mapEP ep ep
  mapEP_id A := EPPair.ext (B.map_id A A) (B.map_id A A)
  mapEP_comp g f :=
    EPPair.ext (B.map_comp f.p g.p f.e g.e) (B.map_comp g.e f.e g.p f.p)
  preserves_bilimit {D L} μ hμ := by
    unfold IsBilimitCocone at hμ ⊢
    let μ' : EPCocone { obj := fun n => B.obj (D.obj n) (D.obj n),
                        ep := fun n => B.mapEP (D.ep n) (D.ep n) } (B.obj L L) :=
      { ep := fun n => B.mapEP (μ.ep n) (μ.ep n)
        compat := fun n =>
          (EPPair.ext (B.map_comp (D.ep n).p (μ.ep (n + 1)).p (D.ep n).e (μ.ep (n + 1)).e)
            (B.map_comp (μ.ep (n + 1)).e (D.ep n).e (μ.ep (n + 1)).p (D.ep n).p)).symm.trans
            (congrArg (fun ep => B.mapEP ep ep) (μ.compat n)) }
    have hstep : epCoconeApproxChain μ' =
        ⟨fun n => B.map ((epCoconeApproxChain μ) n) ((epCoconeApproxChain μ) n),
          fun _ _ h => B.map_mono ((epCoconeApproxChain μ).mono h)
            ((epCoconeApproxChain μ).mono h)⟩ := by
      apply OmegaChain.ext
      intro n
      exact (B.map_comp (μ.ep n).e (μ.ep n).p (μ.ep n).p (μ.ep n).e).symm
    change (FunCPO (B.obj L L) (B.obj L L)).lub (epCoconeApproxChain μ') = ContMap.id (B.obj L L)
    rw [hstep, ← B.map_lub (epCoconeApproxChain μ) (epCoconeApproxChain μ), hμ, B.map_id]

/-- A covariant locally continuous endofunctor on `PCPO`. -/
structure LocContCovFunctor where
  -- Action on pointed `ω`-CPOs.
  obj : PCPO → PCPO
  -- Covariant action on Scott-continuous maps.
  map : ∀ {A B : PCPO}, ContMap A B → ContMap (obj A) (obj B)
  -- Identity preservation.
  map_id : ∀ A : PCPO, map (ContMap.id A) = ContMap.id (obj A)
  -- Composition preservation.
  map_comp : ∀ {A B C : PCPO} (g : ContMap B C) (f : ContMap A B),
    map (g.comp f) = (map g).comp (map f)
  -- Local monotonicity.
  map_mono : ∀ {A B : PCPO} {f₁ f₂ : ContMap A B}, f₁ ≤ f₂ → map f₁ ≤ map f₂
  -- Local Scott-continuity.
  map_lub : ∀ {A B : PCPO} (cf : OmegaChain (FunCPO A B)),
    map ((FunCPO A B).lub cf) =
      (FunCPO (obj A) (obj B)).lub
        ⟨fun n => map (cf n), fun _ _ h => map_mono (cf.mono h)⟩

/-- View a covariant locally continuous functor as a `LocContBifunctor` ignoring its
contravariant slot. -/
abbrev LocContCovFunctor.toBifunctor (F : LocContCovFunctor) : LocContBifunctor where
  obj _ B := F.obj B
  map _ g := F.map g
  map_id _ B := F.map_id B
  map_comp _ _ g₁ g₂ := F.map_comp g₂ g₁
  map_mono _ hg := F.map_mono hg
  map_lub _ cg := F.map_lub cg

/-- View a covariant locally continuous functor as a `LocContEndo`. -/
abbrev LocContCovFunctor.toEndo (F : LocContCovFunctor) : LocContEndo :=
  F.toBifunctor.diag

/-! ### Section 2: Flagship Theorem 2 — Recursive Domain Solution & Minimal Invariant (SP82 Theorem 3) -/

/-- The `n`-th approximating object `F^[n] D₀` of the Smyth–Plotkin `ω`-chain starting at `D₀`. -/
abbrev iterObj (F : LocContEndo) (D₀ : PCPO) : ℕ → PCPO
  | 0 => D₀
  | n + 1 => F.obj (iterObj F D₀ n)

/-- The `n`-th connecting `EPPair` `F^[n] ep₀ : F^[n] D₀ →_EP F^[n+1] D₀`. -/
def iterEP (F : LocContEndo) (D₀ : PCPO) (ep₀ : EPPair D₀ (F.obj D₀)) :
    ∀ n : ℕ, EPPair (iterObj F D₀ n) (iterObj F D₀ (n + 1))
  | 0 => ep₀
  | n + 1 => F.mapEP (iterEP F D₀ ep₀ n)

/-- The Smyth–Plotkin `ω`-chain `D₀ → F(D₀) → F²(D₀) → ...` generated from `(D₀, ep₀)`. -/
abbrev iterChainFrom (F : LocContEndo) (D₀ : PCPO) (ep₀ : EPPair D₀ (F.obj D₀)) : EPChain where
  obj := iterObj F D₀
  ep := iterEP F D₀ ep₀

/-- Exact chain identity: `F.mapChain (iterChainFrom F D₀ ep₀)` is definitionally
`shiftChain (iterChainFrom F D₀ ep₀)`. -/
theorem mapChain_iterChainFrom (F : LocContEndo) (D₀ : PCPO) (ep₀ : EPPair D₀ (F.obj D₀)) :
    F.mapChain (iterChainFrom F D₀ ep₀) = shiftChain (iterChainFrom F D₀ ep₀) := rfl

/-- The recursive domain `FixDomainFrom F D₀ ep₀ := Bilimit (iterChainFrom F D₀ ep₀)`. -/
abbrev FixDomainFrom (F : LocContEndo) (D₀ : PCPO) (ep₀ : EPPair D₀ (F.obj D₀)) : PCPO :=
  Bilimit (iterChainFrom F D₀ ep₀)

/-- **Flagship Theorem 2a (General Seed Recursive Domain Isomorphism — SP82 Theorem 3):**
For any locally continuous endofunctor `F` and seed `ep₀ : EPPair D₀ (F.obj D₀)`,
`FixDomainFrom F D₀ ep₀` solves the recursive domain equation `X ≅_CPO F(X)`. -/
def sp82_recursive_domain_iso_from (F : LocContEndo) (D₀ : PCPO)
    (ep₀ : EPPair D₀ (F.obj D₀)) :
    CPOIso (F.obj (FixDomainFrom F D₀ ep₀)) (FixDomainFrom F D₀ ep₀) :=
  (bilimitPreserveIso F (iterChainFrom F D₀ ep₀)).symm.trans
    (bilimitShiftIso (iterChainFrom F D₀ ep₀))

/-- The base domain `D₀` embeds into `FixDomainFrom F D₀ ep₀` via `coneEP _ 0`. -/
def sp82_fixDomainFrom_embeds_base (F : LocContEndo) (D₀ : PCPO)
    (ep₀ : EPPair D₀ (F.obj D₀)) :
    EPPair D₀ (FixDomainFrom F D₀ ep₀) :=
  coneEP (iterChainFrom F D₀ ep₀) 0

/-- Canonical `ω`-chain starting from the initial object `OneCPO`:
`OneCPO → F(OneCPO) → F²(OneCPO) → ...`. -/
abbrev iterChain (F : LocContEndo) : EPChain :=
  iterChainFrom F OneCPO (initEP (F.obj OneCPO))

/-- The canonical Smyth–Plotkin recursive domain `FixDomain F := Bilimit (iterChain F)`. -/
abbrev FixDomain (F : LocContEndo) : PCPO :=
  Bilimit (iterChain F)

/-- **Flagship Theorem 2b (Canonical Recursive Domain Isomorphism — SP82 Theorem 3):**
`F.obj (FixDomain F) ≅_CPO FixDomain F` via explicit continuous inverses `fixFold F` and
`fixUnfold F`. -/
def sp82_recursive_domain_iso (F : LocContEndo) :
    CPOIso (F.obj (FixDomain F)) (FixDomain F) :=
  sp82_recursive_domain_iso_from F OneCPO (initEP (F.obj OneCPO))

/-- Canonical folding map `F.obj (FixDomain F) → FixDomain F`. -/
def fixFold (F : LocContEndo) : ContMap (F.obj (FixDomain F)) (FixDomain F) :=
  (sp82_recursive_domain_iso F).toFun

/-- Canonical unfolding map `FixDomain F → F.obj (FixDomain F)`. -/
def fixUnfold (F : LocContEndo) : ContMap (FixDomain F) (F.obj (FixDomain F)) :=
  (sp82_recursive_domain_iso F).invFun

/-- `fixFold` and `fixUnfold` are mutual continuous inverses. -/
@[simp]
theorem fixFold_unfold (F : LocContEndo) (x : FixDomain F) :
    fixFold F (fixUnfold F x) = x :=
  (sp82_recursive_domain_iso F).to_inv x

/-- `fixUnfold` and `fixFold` are mutual continuous inverses. -/
@[simp]
theorem fixUnfold_fold (F : LocContEndo) (y : F.obj (FixDomain F)) :
    fixUnfold F (fixFold F y) = y :=
  (sp82_recursive_domain_iso F).inv_to y

/-- `fixFold` is strict (`fixFold F ⊥ = ⊥`). -/
@[simp]
theorem fixFold_strict (F : LocContEndo) :
    fixFold F (F.obj (FixDomain F)).bot = (FixDomain F).bot :=
  ep_strict_e (epOfIso (sp82_recursive_domain_iso F))

/-- `fixUnfold` is strict (`fixUnfold F ⊥ = ⊥`). -/
@[simp]
theorem fixUnfold_strict (F : LocContEndo) :
    fixUnfold F (FixDomain F).bot = (F.obj (FixDomain F)).bot :=
  ep_strict_p (epOfIso (sp82_recursive_domain_iso F))

/-- Commutativity of `fixFold` with canonical embeddings:
`fixFold F ∘ (F.mapEP (coneEP (iterChain F) n)).e = (coneEP (iterChain F) (n + 1)).e`. -/
theorem fixFold_comp_mapEP_e (F : LocContEndo) (n : ℕ) :
    (fixFold F).comp (F.mapEP (coneEP (iterChain F) n)).e =
      (coneEP (iterChain F) (n + 1)).e := by
  let D := iterChain F
  let isoP := bilimitPreserveIso F D
  let isoS := bilimitShiftIso D
  have h1 : isoP.toFun.comp (coneEP (F.mapChain D) n).e = (F.mapEP (coneEP D n)).e :=
    bilimitIsoOfLubId_toFun_coneE (F.mapCocone (bilimitCocone D))
      (sp82_locCont_preserves_bilimit F D) n
  have h2 : isoS.toFun.comp (coneEP (shiftChain D) n).e = (coneEP D (n + 1)).e :=
    bilimitShiftIso_toFun_coneE D n
  apply ContMap.ext
  intro a
  have h1a : isoP.toFun ((coneEP (F.mapChain D) n).e a) = (F.mapEP (coneEP D n)).e a :=
    congrArg (fun f => f a) h1
  have h2a : isoS.toFun ((coneEP (shiftChain D) n).e a) = (coneEP D (n + 1)).e a :=
    congrArg (fun f => f a) h2
  change isoS.toFun (isoP.invFun ((F.mapEP (coneEP D n)).e a)) = (coneEP D (n + 1)).e a
  rw [← h1a, isoP.inv_to]
  exact h2a

/-- Commutativity of `fixUnfold` with canonical projections:
`(F.mapEP (coneEP (iterChain F) n)).p ∘ fixUnfold F = (coneEP (iterChain F) (n + 1)).p`. -/
theorem mapEP_p_comp_fixUnfold (F : LocContEndo) (n : ℕ) :
    (F.mapEP (coneEP (iterChain F) n)).p.comp (fixUnfold F) =
      (coneEP (iterChain F) (n + 1)).p := by
  let D := iterChain F
  let isoP := bilimitPreserveIso F D
  let isoS := bilimitShiftIso D
  have h1 : (coneEP (F.mapChain D) n).p.comp isoP.invFun = (F.mapEP (coneEP D n)).p :=
    bilimitIsoOfLubId_coneP_invFun (F.mapCocone (bilimitCocone D))
      (sp82_locCont_preserves_bilimit F D) n
  have h2 : (coneEP (shiftChain D) n).p.comp isoS.invFun = (coneEP D (n + 1)).p :=
    bilimitShiftIso_coneP_invFun D n
  apply ContMap.ext
  intro x
  have h1x : (coneEP (F.mapChain D) n).p (isoP.invFun (isoP.toFun (isoS.invFun x))) =
      (F.mapEP (coneEP D n)).p (isoP.toFun (isoS.invFun x)) :=
    congrArg (fun f => f (isoP.toFun (isoS.invFun x))) h1
  have h2x : (coneEP (shiftChain D) n).p (isoS.invFun x) = (coneEP D (n + 1)).p x :=
    congrArg (fun f => f x) h2
  change (F.mapEP (coneEP D n)).p (isoP.toFun (isoS.invFun x)) = (coneEP D (n + 1)).p x
  rw [← h1x, isoP.inv_to (isoS.invFun x)]
  exact h2x

/-- The minimal-invariant step endomap `δ(h) = fold ∘ B.map h h ∘ unfold` on
`FunCPO (FixDomain B.diag) (FixDomain B.diag)` for any mixed-variance `LocContBifunctor B`. -/
def fixStepMap (B : LocContBifunctor) :
    ContMap (FunCPO (FixDomain B.diag) (FixDomain B.diag))
            (FunCPO (FixDomain B.diag) (FixDomain B.diag)) where
  toFun h := (fixFold B.diag).comp ((B.map h h).comp (fixUnfold B.diag))
  mono _ _ hh :=
    ContMap.comp_mono le_rfl (ContMap.comp_mono (B.map_mono hh hh) le_rfl)
  map_lub ch := by
    rw [B.map_lub ch ch, ContMap.comp_lub_left _ (fixUnfold B.diag),
      ContMap.comp_lub_right (fixFold B.diag)]
    rfl

/-- Exact iterate identification:
`(fixStepMap B)^[n] ⊥ = (coneEP (iterChain B.diag) n).e ∘ (coneEP (iterChain B.diag) n).p`. -/
theorem fixStepMap_iterate (B : LocContBifunctor) (n : ℕ) :
    (fixStepMap B)^[n] (FunCPO (FixDomain B.diag) (FixDomain B.diag)).bot =
      (coneEP (iterChain B.diag) n).e.comp (coneEP (iterChain B.diag) n).p := by
  induction n with
  | zero =>
      apply ContMap.ext
      intro x
      have hbot : (coneEP (iterChain B.diag) 0).e ((coneEP (iterChain B.diag) 0).p x) =
          (FixDomain B.diag).bot := by
        have hu : (coneEP (iterChain B.diag) 0).p x = OneVal.bot := by
          cases ((coneEP (iterChain B.diag) 0).p x); rfl
        rw [hu]
        exact ep_strict_e (coneEP (iterChain B.diag) 0)
      exact hbot.symm
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (fixFold B.diag).comp
        ((B.map ((coneEP (iterChain B.diag) k).e.comp (coneEP (iterChain B.diag) k).p)
                ((coneEP (iterChain B.diag) k).e.comp (coneEP (iterChain B.diag) k).p)).comp
          (fixUnfold B.diag)) =
        (coneEP (iterChain B.diag) (k + 1)).e.comp (coneEP (iterChain B.diag) (k + 1)).p
      rw [B.map_comp (coneEP (iterChain B.diag) k).e (coneEP (iterChain B.diag) k).p
                     (coneEP (iterChain B.diag) k).p (coneEP (iterChain B.diag) k).e]
      calc
        (fixFold B.diag).comp
            (((B.map (coneEP (iterChain B.diag) k).p (coneEP (iterChain B.diag) k).e).comp
              (B.map (coneEP (iterChain B.diag) k).e (coneEP (iterChain B.diag) k).p)).comp
              (fixUnfold B.diag))
            = ((fixFold B.diag).comp (B.diag.mapEP (coneEP (iterChain B.diag) k)).e).comp
              ((B.diag.mapEP (coneEP (iterChain B.diag) k)).p.comp (fixUnfold B.diag)) := by
                simp only [ContMap.comp_assoc]; rfl
        _ = (coneEP (iterChain B.diag) (k + 1)).e.comp (coneEP (iterChain B.diag) (k + 1)).p := by
              rw [fixFold_comp_mapEP_e B.diag k, mapEP_p_comp_fixUnfold B.diag k]

/-- **Flagship Theorem 2c (Freyd–Pitts Minimal Invariant Theorem for Mixed-Variance Bifunctors):**
The identity map `id_{FixDomain B.diag}` is the **least fixed point** of
`h ↦ fold ∘ B.map h h ∘ unfold`. -/
theorem sp82_minimal_invariant (B : LocContBifunctor) :
    kleeneFix (fixStepMap B) = ContMap.id (FixDomain B.diag) := by
  have hchain : kleeneChain (fixStepMap B) =
      epCoconeApproxChain (bilimitCocone (iterChain B.diag)) := by
    apply OmegaChain.ext
    intro n
    exact fixStepMap_iterate B n
  unfold kleeneFix
  rw [hchain]
  exact sp82_bilimit_lub_id (iterChain B.diag)

/-- **Flagship Theorem 2d (Final `F`-Coalgebra in `PCPO` — Algebraic Compactness):**
For any covariant locally continuous functor `F` and any continuous coalgebra
`β : ContMap A (F.obj A)`, there exists a **unique** continuous coalgebra homomorphism
`h : ContMap A (FixDomain F.toEndo)` satisfying `fixUnfold F.toEndo ∘ h = F.map h ∘ β`. -/
theorem sp82_final_coalgebra (F : LocContCovFunctor) (A : PCPO)
    (β : ContMap A (F.obj A)) :
    ∃! h : ContMap A (FixDomain F.toEndo),
      (fixUnfold F.toEndo).comp h = (F.map h).comp β := by
  let Φ : ContMap (FunCPO A (FixDomain F.toEndo)) (FunCPO A (FixDomain F.toEndo)) :=
    { toFun := fun g => (fixFold F.toEndo).comp ((F.map g).comp β)
      mono := fun _ _ hg => ContMap.comp_mono le_rfl (ContMap.comp_mono (F.map_mono hg) le_rfl)
      map_lub := fun ch => by
        rw [F.map_lub ch, ContMap.comp_lub_left _ β, ContMap.comp_lub_right (fixFold F.toEndo)]
        rfl }
  refine ⟨kleeneFix Φ, ?_, ?_⟩
  · have hfix : (fixFold F.toEndo).comp ((F.map (kleeneFix Φ)).comp β) = kleeneFix Φ :=
      kleeneFix_eq Φ
    calc
      (fixUnfold F.toEndo).comp (kleeneFix Φ)
          = (fixUnfold F.toEndo).comp ((fixFold F.toEndo).comp ((F.map (kleeneFix Φ)).comp β)) := by
              rw [hfix]
      _ = ((fixUnfold F.toEndo).comp (fixFold F.toEndo)).comp ((F.map (kleeneFix Φ)).comp β) :=
            (ContMap.comp_assoc _ _ _).symm
      _ = (F.map (kleeneFix Φ)).comp β := by
            have hlinv : (fixUnfold F.toEndo).comp (fixFold F.toEndo) = ContMap.id _ :=
              (sp82_recursive_domain_iso F.toEndo).left_inv
            rw [hlinv, ContMap.id_comp]
  · intro k hk
    have hiter : ∀ n, ((fixStepMap F.toBifunctor)^[n]
        (FunCPO (FixDomain F.toEndo) (FixDomain F.toEndo)).bot).comp k =
        Φ^[n] (FunCPO A (FixDomain F.toEndo)).bot := by
      intro n
      induction n with
      | zero => apply ContMap.ext; intro _; rfl
      | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change ((fixFold F.toEndo).comp
              ((F.map ((fixStepMap F.toBifunctor)^[m] _)).comp (fixUnfold F.toEndo))).comp k =
            (fixFold F.toEndo).comp ((F.map (Φ^[m] _)).comp β)
          rw [ContMap.comp_assoc, ContMap.comp_assoc, hk, ← ContMap.comp_assoc (F.map _),
            ← F.map_comp, ih]
    calc
      k = (ContMap.id (FixDomain F.toEndo)).comp k := (ContMap.id_comp k).symm
      _ = (kleeneFix (fixStepMap F.toBifunctor)).comp k := by
            rw [sp82_minimal_invariant F.toBifunctor]
      _ = (FunCPO A (FixDomain F.toEndo)).lub
            ((kleeneChain (fixStepMap F.toBifunctor)).map (fun g => g.comp k)
              (fun _ _ hg => ContMap.comp_mono hg le_rfl)) :=
            ContMap.comp_lub_left _ k
      _ = kleeneFix Φ := by
            unfold kleeneFix
            congr 1
            apply OmegaChain.ext
            intro n
            exact hiter n

/-- **Flagship Theorem 2e (Initial `F`-Algebra in `CPO_⊥` — Algebraic Compactness):**
For any strictness-preserving covariant locally continuous functor `F` and any strict
algebra `α : StrictMap (F.obj A) A`, there exists a **unique** strict algebra homomorphism
`h : StrictMap (FixDomain F.toEndo) A` satisfying
`h.toContMap ∘ fixFold F.toEndo = α.toContMap ∘ F.map h.toContMap`. -/
theorem sp82_initial_algebra (F : LocContCovFunctor)
    (hstrict : ∀ {X Y : PCPO} (g : ContMap X Y), g X.bot = Y.bot →
      (F.map g) (F.obj X).bot = (F.obj Y).bot)
    (A : PCPO) (α : StrictMap (F.obj A) A) :
    ∃! h : StrictMap (FixDomain F.toEndo) A,
      h.toContMap.comp (fixFold F.toEndo) = α.toContMap.comp (F.map h.toContMap) := by
  let Ψ : ContMap (FunCPO (FixDomain F.toEndo) A) (FunCPO (FixDomain F.toEndo) A) :=
    { toFun := fun g => α.toContMap.comp ((F.map g).comp (fixUnfold F.toEndo))
      mono := fun _ _ hg => ContMap.comp_mono le_rfl (ContMap.comp_mono (F.map_mono hg) le_rfl)
      map_lub := fun ch => by
        rw [F.map_lub ch, ContMap.comp_lub_left _ (fixUnfold F.toEndo),
          ContMap.comp_lub_right α.toContMap]
        rfl }
  have hbot_Ψ : (kleeneFix Ψ) (FixDomain F.toEndo).bot = A.bot := by
    apply kleeneFix_admissible_ind Ψ (fun g => g (FixDomain F.toEndo).bot = A.bot)
    · rfl
    · intro c hc
      change A.lub (c.map (fun g => g (FixDomain F.toEndo).bot) _) = A.bot
      apply le_antisymm (A.lub_le _ A.bot (fun n => le_of_eq (hc n))) (A.bot_le _)
    · intro g hg
      change α ((F.map g) (fixUnfold F.toEndo (FixDomain F.toEndo).bot)) = A.bot
      rw [fixUnfold_strict F.toEndo, hstrict g hg, α.map_bot]
  let hStar : StrictMap (FixDomain F.toEndo) A := ⟨kleeneFix Ψ, hbot_Ψ⟩
  refine ⟨hStar, ?_, ?_⟩
  · have hfix : α.toContMap.comp ((F.map (kleeneFix Ψ)).comp (fixUnfold F.toEndo)) = kleeneFix Ψ :=
      kleeneFix_eq Ψ
    calc
      hStar.toContMap.comp (fixFold F.toEndo)
          = (α.toContMap.comp ((F.map (kleeneFix Ψ)).comp (fixUnfold F.toEndo))).comp
              (fixFold F.toEndo) := by rw [hfix]
      _ = α.toContMap.comp ((F.map (kleeneFix Ψ)).comp
            ((fixUnfold F.toEndo).comp (fixFold F.toEndo))) := by
            simp only [ContMap.comp_assoc]
      _ = α.toContMap.comp (F.map hStar.toContMap) := by
            have hlinv : (fixUnfold F.toEndo).comp (fixFold F.toEndo) = ContMap.id _ :=
              (sp82_recursive_domain_iso F.toEndo).left_inv
            rw [hlinv, ContMap.comp_id]
  · intro k hk
    have hiter : ∀ n, k.toContMap.comp ((fixStepMap F.toBifunctor)^[n]
        (FunCPO (FixDomain F.toEndo) (FixDomain F.toEndo)).bot) =
        Ψ^[n] (FunCPO (FixDomain F.toEndo) A).bot := by
      intro n
      induction n with
      | zero =>
          apply ContMap.ext
          intro _
          exact k.map_bot
      | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change k.toContMap.comp ((fixFold F.toEndo).comp
              ((F.map ((fixStepMap F.toBifunctor)^[m] _)).comp (fixUnfold F.toEndo))) =
            α.toContMap.comp ((F.map (Ψ^[m] _)).comp (fixUnfold F.toEndo))
          rw [← ContMap.comp_assoc k.toContMap, hk, ContMap.comp_assoc α.toContMap,
            ← ContMap.comp_assoc (F.map k.toContMap), ← F.map_comp, ih]
    apply StrictMap.ext
    intro x
    have hcont : k.toContMap = kleeneFix Ψ := by
      calc
        k.toContMap = k.toContMap.comp (ContMap.id (FixDomain F.toEndo)) := (ContMap.comp_id _).symm
        _ = k.toContMap.comp (kleeneFix (fixStepMap F.toBifunctor)) := by
              rw [sp82_minimal_invariant F.toBifunctor]
        _ = (FunCPO (FixDomain F.toEndo) A).lub
              ((kleeneChain (fixStepMap F.toBifunctor)).map (fun g => k.toContMap.comp g)
                (fun _ _ hg => ContMap.comp_mono le_rfl hg)) :=
              ContMap.comp_lub_right k.toContMap _
        _ = kleeneFix Ψ := by
              unfold kleeneFix
              congr 1
              apply OmegaChain.ext
              intro n
              exact hiter n
    exact congrArg (fun f => f x) hcont

/-! ### Section 3: Flagship Theorem 3 — Scott's `D_∞ ≅ [D_∞ → D_∞]` & Minimal-Invariant `DInfLifted` -/

/-- The mixed-variance locally continuous function-space bifunctor `(A, B) ↦ FunCPO A B`. -/
def funBifunctor : LocContBifunctor where
  obj := FunCPO
  map := ContMap.funMap
  map_id _ _ := ContMap.ext (fun _ => ContMap.ext (fun _ => rfl))
  map_comp _ _ _ _ := ContMap.ext (fun _ => ContMap.ext (fun _ => rfl))
  map_mono hf hg := ContMap.funMap_mono hf hg
  map_lub := ContMap.funMap_lub

/-- Canonical `EPPair` embedding any `PCPO` `D₀` into its own continuous function space
`FunCPO D₀ D₀` via `e d = const d` and `p f = f ⊥` (Dana Scott 1972). -/
def scottInitEP (D₀ : PCPO) : EPPair D₀ (FunCPO D₀ D₀) where
  e :=
    { toFun := fun d => ContMap.const D₀ d
      mono := fun _ _ h _ => h
      map_lub := fun _ => ContMap.ext (fun _ => rfl) }
  p :=
    { toFun := fun f => f D₀.bot
      mono := fun _ _ h => h D₀.bot
      map_lub := fun _ => rfl }
  pe_eq := ContMap.ext (fun _ => rfl)
  ep_le f x := f.mono (D₀.bot_le x)

/-- **Dana Scott's Extensional Reflexive Domain `D_∞`** constructed via Smyth–Plotkin's
`FixDomainFrom` on `funBifunctor.diag` starting from the 3-element flat domain `Flat Bool`. -/
noncomputable abbrev DInf : PCPO :=
  FixDomainFrom funBifunctor.diag (Flat Bool) (scottInitEP (Flat Bool))

/-- **Flagship Theorem 3a (Scott's Extensional Reflexive Domain Isomorphism):**
`DInf ≅_CPO [DInf → DInf]` (`FunCPO DInf DInf`). -/
noncomputable def sp82_dInf_iso : CPOIso (FunCPO DInf DInf) DInf :=
  sp82_recursive_domain_iso_from funBifunctor.diag (Flat Bool) (scottInitEP (Flat Bool))

/-- Lambda abstraction `lam : [D_∞ → D_∞] → D_∞`. -/
noncomputable def dInfLam (f : ContMap DInf DInf) : DInf :=
  sp82_dInf_iso.toFun f

/-- Application `app : D_∞ → D_∞ → D_∞`. -/
noncomputable def dInfApp (d x : DInf) : DInf :=
  (sp82_dInf_iso.invFun d) x

/-- Internal Curry–Scott fixed-point combinator `Y ∈ D_∞` defined by
`Y = lam (fun d => kleeneFix (unfold d))`. -/
noncomputable def dInfY : DInf :=
  dInfLam ((kleeneFixMap DInf).comp sp82_dInf_iso.invFun)

/-- **Non-Triviality of `D_∞`:** `DInf` contains three pairwise distinct elements
(`⊥`, embedded `false`, embedded `true`) with `⊥ < embed true`. -/
theorem sp82_dInf_nontrivial :
    ∃ x y z : DInf, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x < z := by
  let emb := sp82_fixDomainFrom_embeds_base funBifunctor.diag (Flat Bool) (scottInitEP (Flat Bool))
  let x := emb.e FlatVal.bot
  let y := emb.e (FlatVal.val false)
  let z := emb.e (FlatVal.val true)
  have hxy : x ≠ y := fun h => by
    have := ep_e_injective emb h
    cases this
  have hyz : y ≠ z := fun h => by
    have := ep_e_injective emb h
    cases this
  have hxz : x ≠ z := fun h => by
    have := ep_e_injective emb h
    cases this
  have hlt : x < z := lt_of_le_of_ne (emb.e.mono (FlatLe.bot _)) hxz
  exact ⟨x, y, z, hxy, hyz, hxz, hlt⟩

/-- **Extensional Untyped Lambda-Calculus Model in `D_∞`:**
1. **`β`-law:** `dInfApp (dInfLam f) x = f x` for all continuous `f : ContMap DInf DInf`,
2. **`η`-extensionality:** `(∀ x, dInfApp d₁ x = dInfApp d₂ x) → d₁ = d₂`,
3. **Fixed-Point Combinator `Y`:** `∀ d : DInf, dInfApp dInfY d = dInfApp d (dInfApp dInfY d)`. -/
theorem sp82_dInf_extensional_lambda_model :
    (∀ (f : ContMap DInf DInf) (x : DInf), dInfApp (dInfLam f) x = f x) ∧
    (∀ d₁ d₂ : DInf, (∀ x : DInf, dInfApp d₁ x = dInfApp d₂ x) → d₁ = d₂) ∧
    (∀ d : DInf, dInfApp dInfY d = dInfApp d (dInfApp dInfY d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f x
    unfold dInfApp dInfLam
    rw [sp82_dInf_iso.inv_to f]
  · intro d₁ d₂ h
    have hfun : sp82_dInf_iso.invFun d₁ = sp82_dInf_iso.invFun d₂ := ContMap.ext h
    calc
      d₁ = sp82_dInf_iso.toFun (sp82_dInf_iso.invFun d₁) := (sp82_dInf_iso.to_inv d₁).symm
      _ = sp82_dInf_iso.toFun (sp82_dInf_iso.invFun d₂) := by rw [hfun]
      _ = d₂ := sp82_dInf_iso.to_inv d₂
  · intro d
    unfold dInfY dInfApp dInfLam
    rw [sp82_dInf_iso.inv_to]
    exact (kleeneFix_eq (sp82_dInf_iso.invFun d)).symm

/-- Lifted function-space bifunctor `(A, B) ↦ LiftCPO (FunCPO A B)`. -/
noncomputable def liftFunBifunctor : LocContBifunctor where
  obj A B := LiftCPO (FunCPO A B)
  map f g := ContMap.liftMap (ContMap.funMap f g)
  map_id A B := by
    have h1 : ContMap.funMap (ContMap.id A) (ContMap.id B) = ContMap.id (FunCPO A B) :=
      ContMap.ext (fun _ => ContMap.ext (fun _ => rfl))
    rw [h1, ContMap.liftMap_id]
  map_comp f₁ f₂ g₁ g₂ := by
    have h1 : ContMap.funMap (f₁.comp f₂) (g₂.comp g₁) =
        (ContMap.funMap f₂ g₂).comp (ContMap.funMap f₁ g₁) :=
      ContMap.ext (fun _ => ContMap.ext (fun _ => rfl))
    rw [h1, ContMap.liftMap_comp]
  map_mono hf hg := ContMap.liftMap_mono (ContMap.funMap_mono hf hg)
  map_lub cf cg := by
    rw [ContMap.funMap_lub cf cg, ContMap.liftMap_lub]

/-- Canonical minimal-invariant lifted reflexive domain `DInfLifted ≅ LiftCPO [DInfLifted → DInfLifted]`
constructed starting purely from `OneCPO`. -/
noncomputable abbrev DInfLifted : PCPO := FixDomain liftFunBifunctor.diag

/-- `DInfLifted` is non-trivial (`⊥ ≠ fold (up (const ⊥))`) and satisfies both the recursive
isomorphism and the Freyd–Pitts minimal invariant. -/
theorem sp82_dInfLifted_nontrivial_and_minimal :
    (DInfLifted.bot ≠ fixFold liftFunBifunctor.diag (LiftVal.up (FunCPO DInfLifted DInfLifted).bot)) ∧
    kleeneFix (fixStepMap liftFunBifunctor) = ContMap.id DInfLifted := by
  constructor
  · intro h
    have hu := congrArg (fixUnfold liftFunBifunctor.diag) h
    have huf : fixUnfold liftFunBifunctor.diag
        (fixFold liftFunBifunctor.diag (LiftVal.up (FunCPO DInfLifted DInfLifted).bot)) =
        LiftVal.up (FunCPO DInfLifted DInfLifted).bot :=
      fixUnfold_fold liftFunBifunctor.diag (LiftVal.up (FunCPO DInfLifted DInfLifted).bot)
    rw [fixUnfold_strict, huf] at hu
    cases hu
  · exact sp82_minimal_invariant liftFunBifunctor

/-! ### Section 4: Application 2 — Lazy Natural Numbers `LNat ≅ SumCPO (Flat Unit) (LiftCPO LNat)` -/

/-- Covariant locally continuous functor `F(X) = SumCPO (Flat Unit) (LiftCPO X)` for lazy
natural numbers (`⊥`, finite numerals `0, 1, 2, ...`, partial numerals `succ^n ⊥`, and `ω`). -/
noncomputable def lnatFunctor : LocContCovFunctor where
  obj X := SumCPO (Flat Unit) (LiftCPO X)
  map f := ContMap.sumMap (ContMap.id (Flat Unit)) (ContMap.liftMap f)
  map_id A := by rw [ContMap.liftMap_id, ContMap.sumMap_id]
  map_comp g f := by
    rw [ContMap.liftMap_comp]
    exact ContMap.sumMap_comp_strict (ContMap.id (Flat Unit)) (ContMap.id (Flat Unit))
      (ContMap.liftMap g) (ContMap.liftMap f) rfl rfl
  map_mono hf := ContMap.sumMap_mono le_rfl (ContMap.liftMap_mono hf)
  map_lub cf := by
    have hconst : ContMap.id (Flat Unit) =
        (FunCPO (Flat Unit) (Flat Unit)).lub (OmegaChain.const (ContMap.id (Flat Unit))) :=
      ((FunCPO (Flat Unit) (Flat Unit)).lub_const _).symm
    conv_lhs => rw [hconst, ContMap.liftMap_lub cf, ContMap.sumMap_lub]
    rfl

/-- `lnatFunctor` preserves strictness of continuous maps (so `LNat` is an initial algebra in
`CPO_⊥` as well as a final coalgebra in `PCPO`). -/
theorem lnatFunctor_preserves_strict {X Y : PCPO} (g : ContMap X Y) (_ : g X.bot = Y.bot) :
    (lnatFunctor.map g) (lnatFunctor.obj X).bot = (lnatFunctor.obj Y).bot := rfl

/-- Lazy natural numbers `LNat := FixDomain lnatFunctor.toEndo`. -/
noncomputable abbrev LNat : PCPO := FixDomain lnatFunctor.toEndo

/-- Canonical recursive isomorphism `SumCPO (Flat Unit) (LiftCPO LNat) ≅_CPO LNat`. -/
noncomputable def lnatIso : CPOIso (SumCPO (Flat Unit) (LiftCPO LNat)) LNat :=
  sp82_recursive_domain_iso lnatFunctor.toEndo

/-- Zero numeral `0 : LNat`. -/
noncomputable def lnatZero : LNat :=
  fixFold lnatFunctor.toEndo (CoalSum.inl (FlatVal.val ()) (by intro h; cases h))

/-- Successor as a Scott-continuous map `LNat → LNat`. -/
noncomputable def lnatSucc : ContMap LNat LNat :=
  (fixFold lnatFunctor.toEndo).comp ((coalInrMap (Flat Unit) (LiftCPO LNat)).toContMap.comp (upMap LNat))

/-- Unfolding `lnatZero` gives the left tag `CoalSum.inl (FlatVal.val ())`. -/
theorem unfold_lnatZero :
    fixUnfold lnatFunctor.toEndo lnatZero =
      CoalSum.inl (FlatVal.val ()) (by intro h; cases h) :=
  fixUnfold_fold lnatFunctor.toEndo _

/-- Unfolding `lnatSucc x` gives the right tag `CoalSum.inr (LiftVal.up x)`. -/
theorem unfold_lnatSucc (x : LNat) :
    fixUnfold lnatFunctor.toEndo (lnatSucc x) =
      CoalSum.inr (LiftVal.up x) (by intro h; cases h) := by
  unfold lnatSucc
  change fixUnfold lnatFunctor.toEndo
    (fixFold lnatFunctor.toEndo (coalInr (LiftVal.up x))) = _
  have huf : fixUnfold lnatFunctor.toEndo
      (fixFold lnatFunctor.toEndo (@coalInr (Flat Unit) (LiftCPO LNat) (LiftVal.up x))) =
      @coalInr (Flat Unit) (LiftCPO LNat) (LiftVal.up x) :=
    fixUnfold_fold lnatFunctor.toEndo (@coalInr (Flat Unit) (LiftCPO LNat) (LiftVal.up x))
  rw [huf]
  unfold coalInr
  have hne : LiftVal.up x ≠ (LiftCPO LNat).bot := by intro h; cases h
  simp only [hne, ↓reduceDIte]
  rfl

/-- `lnatSucc` is injective. -/
theorem lnatSucc_injective : Function.Injective lnatSucc := by
  intro x y h
  have hu := congrArg (fixUnfold lnatFunctor.toEndo) h
  rw [unfold_lnatSucc x, unfold_lnatSucc y] at hu
  cases hu
  rfl

/-- `lnatZero ≠ lnatSucc x` for all `x : LNat`. -/
theorem lnatZero_ne_succ (x : LNat) : lnatZero ≠ lnatSucc x := by
  intro h
  have hu := congrArg (fixUnfold lnatFunctor.toEndo) h
  rw [unfold_lnatZero, unfold_lnatSucc x] at hu
  cases hu

/-- `LNat.bot ≠ lnatSucc x` for all `x : LNat`. -/
theorem lnatBot_ne_succ (x : LNat) : LNat.bot ≠ lnatSucc x := by
  intro h
  have hu := congrArg (fixUnfold lnatFunctor.toEndo) h
  rw [fixUnfold_strict, unfold_lnatSucc x] at hu
  cases hu

/-- Finite total numeral `ofNat n = succ^[n] zero`. -/
noncomputable def lnatOfNat (n : ℕ) : LNat :=
  lnatSucc^[n] lnatZero

/-- Finite numerals are pairwise distinct (`Function.Injective lnatOfNat`). -/
theorem lnatOfNat_injective : Function.Injective lnatOfNat := by
  intro m
  induction m with
  | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ k =>
          exfalso
          simp only [lnatOfNat, Function.iterate_zero, id_eq,
            Function.iterate_succ_apply'] at h
          exact lnatZero_ne_succ _ h
  | succ m ih =>
      intro n h
      cases n with
      | zero =>
          exfalso
          simp only [lnatOfNat, Function.iterate_zero, id_eq,
            Function.iterate_succ_apply'] at h
          exact (lnatZero_ne_succ _ h.symm)
      | succ k =>
          simp only [lnatOfNat, Function.iterate_succ_apply'] at h
          exact congrArg Nat.succ (ih (lnatSucc_injective h))

/-- Partial numeral `lnatApprox n = succ^[n] ⊥`. -/
noncomputable def lnatApprox (n : ℕ) : LNat :=
  kleeneChain lnatSucc n

/-- The infinite lazy natural number `ω = ⨆ n, succ^[n] ⊥ = kleeneFix lnatSucc`. -/
noncomputable def lnatOmega : LNat :=
  kleeneFix lnatSucc

/-- `lnatSucc lnatOmega = lnatOmega`. -/
theorem lnatSucc_omega : lnatSucc lnatOmega = lnatOmega :=
  kleeneFix_eq lnatSucc

/-- Every step of `lnatApprox` is strictly increasing: `lnatApprox n < lnatApprox (n + 1)`. -/
theorem lnatApprox_lt_succ (n : ℕ) : lnatApprox n < lnatApprox (n + 1) := by
  apply lt_of_le_of_ne ((kleeneChain lnatSucc).mono (Nat.le_succ n))
  induction n with
  | zero => exact lnatBot_ne_succ LNat.bot
  | succ k ih =>
      intro h
      simp only [kleeneChain_apply, Function.iterate_succ_apply'] at h ih ⊢
      exact ih (lnatSucc_injective h)

/-- `lnatApprox` is strictly monotone (`⊥ < succ ⊥ < succ² ⊥ < ...`). -/
theorem lnatApprox_strictMono : StrictMono lnatApprox :=
  strictMono_nat_of_lt_succ lnatApprox_lt_succ

/-- Every partial numeral lies strictly below `lnatOmega`. -/
theorem lnatApprox_lt_omega (n : ℕ) : lnatApprox n < lnatOmega :=
  lt_of_lt_of_le (lnatApprox_lt_succ n) (LNat.le_lub (kleeneChain lnatSucc) (n + 1))

/-- `lnatOmega` is distinct from every finite numeral `lnatOfNat n`. -/
theorem lnatOmega_ne_ofNat (n : ℕ) : lnatOmega ≠ lnatOfNat n := by
  induction n with
  | zero =>
      intro h
      rw [← lnatSucc_omega] at h
      exact (lnatZero_ne_succ lnatOmega) h.symm
  | succ k ih =>
      intro h
      rw [← lnatSucc_omega] at h
      simp only [lnatOfNat, Function.iterate_succ_apply'] at h
      exact ih (lnatSucc_injective h)

/-- Coordinate recursion for `lnatOmega`: its `(k + 1)`-st projection is
`CoalSum.inr (LiftVal.up (lnatOmega.val k))`. -/
theorem lnatOmega_val_succ (k : ℕ) :
    lnatOmega.val (k + 1) =
      @CoalSum.inr (Flat Unit) (LiftCPO ((iterChain lnatFunctor.toEndo).obj k))
        (LiftVal.up (lnatOmega.val k)) (by intro hc; cases hc) := by
  have hproj : lnatOmega.val (k + 1) =
      (lnatFunctor.toEndo.mapEP (coneEP (iterChain lnatFunctor.toEndo) k)).p
        (fixUnfold lnatFunctor.toEndo lnatOmega) :=
    (congrArg (fun f => f lnatOmega) (mapEP_p_comp_fixUnfold lnatFunctor.toEndo k)).symm
  have hunf : fixUnfold lnatFunctor.toEndo lnatOmega =
      CoalSum.inr (LiftVal.up lnatOmega) (by intro hc; cases hc) := by
    conv_lhs => rw [← lnatSucc_omega]
    exact unfold_lnatSucc lnatOmega
  rw [hunf] at hproj
  rw [hproj]
  change @coalInr (Flat Unit) (LiftCPO ((iterChain lnatFunctor.toEndo).obj k))
    (LiftVal.up (lnatOmega.val k)) = _
  unfold coalInr
  have hne : LiftVal.up (lnatOmega.val k) ≠
      (LiftCPO ((iterChain lnatFunctor.toEndo).obj k)).bot := by
    intro hc; cases hc
  simp only [hne, ↓reduceDIte]

/-- Helper: in the `n`-th approximant `D_n = (iterChain lnatFunctor.toEndo).obj n`, the
`n`-th projection of `lnatOmega` is maximal. -/
theorem lnatOmega_coord_maximal (n : ℕ) :
    ∀ z : (iterChain lnatFunctor.toEndo).obj n,
      lnatOmega.val n ≤ z → z = lnatOmega.val n := by
  induction n with
  | zero =>
      intro z _
      cases z
      cases (lnatOmega.val 0)
      rfl
  | succ k ih =>
      intro z hz
      rw [lnatOmega_val_succ k] at hz ⊢
      cases z with
      | bot => cases hz
      | inl _ _ => cases hz
      | inr b hb =>
          cases hz with
          | inr hb_le =>
              cases b with
              | bot => cases hb_le
              | up b' =>
                  cases hb_le with
                  | up hle =>
                      have heq := ih b' hle
                      subst heq
                      rfl

/-- `lnatOmega` is a **maximal element** of `LNat`: `lnatOmega ≤ y → y = lnatOmega`. -/
theorem lnatOmega_maximal {y : LNat} (h : lnatOmega ≤ y) : y = lnatOmega :=
  BilimitElem.ext (fun n => lnatOmega_coord_maximal n (y.val n) (h n))

/-- No element embedded from a finite stage `D_n` equals `lnatOmega` (every finite-stage
element terminates in `⊥` at depth `n + 1`, whereas `lnatOmega` unfolds infinitely). -/
theorem lnat_coneE_ne_omega (n : ℕ) (a : (iterChain lnatFunctor.toEndo).obj n) :
    (coneEP (iterChain lnatFunctor.toEndo) n).e a ≠ lnatOmega := by
  have hval : ∀ k (x : (iterChain lnatFunctor.toEndo).obj k),
      ((iterChain lnatFunctor.toEndo).ep k).e x ≠ lnatOmega.val (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro x heq
        have hbot : ((iterChain lnatFunctor.toEndo).ep 0).e x =
            ((iterChain lnatFunctor.toEndo).obj 1).bot := by
          cases x
          exact ep_strict_e ((iterChain lnatFunctor.toEndo).ep 0)
        rw [hbot, lnatOmega_val_succ 0] at heq
        cases heq
    | succ m ih =>
        intro x heq
        rw [lnatOmega_val_succ (m + 1)] at heq
        cases x with
        | bot => cases heq
        | inl u hu =>
            change coalInl u = _ at heq
            unfold coalInl at heq
            simp only [hu, ↓reduceDIte] at heq
            cases heq
        | inr v hv =>
            change coalInr (ContMap.liftMap ((iterChain lnatFunctor.toEndo).ep m).e v) = _ at heq
            cases v with
            | bot => exact hv rfl
            | up v' =>
                unfold coalInr at heq
                have hne : LiftVal.up (((iterChain lnatFunctor.toEndo).ep m).e v') ≠
                    (LiftCPO ((iterChain lnatFunctor.toEndo).obj (m + 1))).bot := by
                  intro hc; cases hc
                simp only [ContMap.liftMap_up, hne, ↓reduceDIte] at heq
                have hup : LiftVal.up (((iterChain lnatFunctor.toEndo).ep m).e v') =
                    LiftVal.up (lnatOmega.val (m + 1)) := by
                  injection heq
                have hinner : ((iterChain lnatFunctor.toEndo).ep m).e v' = lnatOmega.val (m + 1) := by
                  injection hup
                exact ih v' hinner
  intro h
  have h1 : ((coneEP (iterChain lnatFunctor.toEndo) n).e a).val (n + 1) = lnatOmega.val (n + 1) :=
    congrArg (fun x => x.val (n + 1)) h
  have hstep : ((coneEP (iterChain lnatFunctor.toEndo) n).e a).val (n + 1) =
      ((iterChain lnatFunctor.toEndo).ep n).e a := by
    change transMap (iterChain lnatFunctor.toEndo) n (n + 1) a = _
    rw [transMap_le _ (Nat.le_succ n), transEP_step]
  rw [hstep] at h1
  exact hval n a h1

/-! ### Section 5: Sharpness Contrasts & Kernel-Verified Concrete Witnesses -/

/-- **Cantor's Theorem in `Set` (Boolean form):** No type `α` is in bijection with `α → Bool`. -/
theorem cantor_no_equiv_fun_bool (α : Type) : ¬ Nonempty (α ≃ (α → Bool)) := by
  rintro ⟨e⟩
  let diag : α → Bool := fun a => !(e a a)
  let a₀ : α := e.symm diag
  have h : e a₀ a₀ = !(e a₀ a₀) := by
    have h1 : e a₀ = diag := e.apply_symm_apply diag
    exact congrArg (fun f => f a₀) h1
  cases hval : e a₀ a₀ <;> simp [hval] at h

/-- **Cantor's Obstruction in `Set` (Self-Function-Space form):**
No type `α` with at least two distinct elements is in bijection with `α → α`. -/
theorem cantor_no_equiv_self_fun (α : Type) (hnt : ∃ a b : α, a ≠ b) :
    ¬ Nonempty (α ≃ (α → α)) := by
  classical
  rintro ⟨e⟩
  rcases hnt with ⟨a, b, hab⟩
  let diag : α → α := fun x => if e x x = a then b else a
  let x₀ : α := e.symm diag
  have hx : e x₀ x₀ = diag x₀ := congrArg (fun f => f x₀) (e.apply_symm_apply diag)
  by_cases h : e x₀ x₀ = a
  · rw [h] at hx
    simp only [diag, h, ↓reduceIte] at hx
    exact hab hx
  · simp only [diag, h, ↓reduceIte] at hx

/-- **Flagship Theorem 3b (Cantor's `Set` Obstruction vs. Smyth–Plotkin's `PCPO` Bypass):**
On the very same carrier type `DInf`:
1. In `Set`, there is **NO** bijection `DInf ≃ (DInf → DInf)` (Cantor's diagonal obstruction),
2. In `PCPO`, there **IS** an order-isomorphism `DInf ≅_CPO FunCPO DInf DInf` (restricting to
   Scott-continuous maps bypasses Cantor's obstruction). -/
theorem sp82_cantor_contrast :
    ¬ Nonempty (DInf ≃ (DInf → DInf)) ∧
    Nonempty (CPOIso DInf (FunCPO DInf DInf)) := by
  rcases sp82_dInf_nontrivial with ⟨x, y, _, hxy, _, _, _⟩
  exact ⟨cantor_no_equiv_self_fun DInf ⟨x, y, hxy⟩, ⟨sp82_dInf_iso.symm⟩⟩

/-- **Flagship Theorem 3c (Failure Without Continuity on `Bilimit`):**
There exists a **monotone** map `f : LNat → Flat Bool` that agrees with the constant-`⊥`
cocone on EVERY finite approximation `D_n` (`∀ n a, f ((coneEP D n).e a) = FlatVal.bot`),
yet `f ≠ ContMap.const LNat FlatVal.bot` (because `f lnatOmega = FlatVal.val true`), showing
that Scott continuity is strictly necessary for the uniqueness half of Smyth–Plotkin Theorem 2. -/
theorem noncontinuous_monotone_fails_bilimit :
    ∃ (f : LNat → Flat Bool) (hmono : Monotone f),
      (∀ n (a : (iterChain lnatFunctor.toEndo).obj n),
        f ((coneEP (iterChain lnatFunctor.toEndo) n).e a) = FlatVal.bot) ∧
      f lnatOmega = FlatVal.val true ∧
      f (LNat.lub (kleeneChain lnatSucc)) ≠
        (Flat Bool).lub ((kleeneChain lnatSucc).map f hmono) := by
  -- Use explicit existential with the monotone proof in scope
  open Classical in
  let f : LNat → Flat Bool := fun x => if x = lnatOmega then FlatVal.val true else FlatVal.bot
  have hmono : Monotone f := by
    intro x y hxy
    unfold f
    by_cases hx : x = lnatOmega
    · have hy : y = lnatOmega := lnatOmega_maximal (hx ▸ hxy)
      simp only [hx, hy, ↓reduceIte]
      exact FlatLe.refl true
    · simp only [hx, ↓reduceIte]
      exact FlatLe.bot _
  have hfin : ∀ n (a : (iterChain lnatFunctor.toEndo).obj n),
      f ((coneEP (iterChain lnatFunctor.toEndo) n).e a) = FlatVal.bot := by
    intro n a
    unfold f
    have hne := lnat_coneE_ne_omega n a
    simp only [hne, ↓reduceIte]
  have hom : f lnatOmega = FlatVal.val true := by
    unfold f
    simp only [↓reduceIte]
  have hnotcont : f (LNat.lub (kleeneChain lnatSucc)) ≠
      (Flat Bool).lub ((kleeneChain lnatSucc).map f hmono) := by
    have hlub_bot : (Flat Bool).lub ((kleeneChain lnatSucc).map f hmono) = FlatVal.bot := by
      apply le_antisymm
      · apply (Flat Bool).lub_le _ FlatVal.bot
        intro n
        change f (lnatApprox n) ≤ FlatVal.bot
        have hne : lnatApprox n ≠ lnatOmega := ne_of_lt (lnatApprox_lt_omega n)
        unfold f
        simp only [hne, ↓reduceIte]
        exact FlatLe.bot _
      · exact FlatLe.bot _
    change f lnatOmega ≠ (Flat Bool).lub ((kleeneChain lnatSucc).map f hmono)
    rw [hom, hlub_bot]
    intro hc
    cases hc
  exact ⟨f, hmono, hfin, hom, hnotcont⟩

/-! ### Section 6: Kernel-Verified Concrete Witnesses on Finite `Flat Bool` / `LiftVal` -/

/-- Concrete decidable embedding from `OneVal` into `FlatVal Bool` (mapping `bot ↦ bot`). -/
def concreteOneToFlatBoolE : OneVal → FlatVal Bool
  | OneVal.bot => FlatVal.bot

/-- Concrete decidable projection from `FlatVal Bool` to `OneVal`. -/
def concreteOneToFlatBoolP : FlatVal Bool → OneVal
  | _ => OneVal.bot

/-- Concrete decidable embedding `FlatVal Bool → LiftVal (Flat Bool)`. -/
def concreteFlatToLiftE : FlatVal Bool → LiftVal (Flat Bool)
  | FlatVal.bot => LiftVal.bot
  | FlatVal.val b => LiftVal.up (FlatVal.val b)

/-- Concrete decidable projection `LiftVal (Flat Bool) → FlatVal Bool`. -/
def concreteFlatToLiftP : LiftVal (Flat Bool) → FlatVal Bool
  | LiftVal.bot => FlatVal.bot
  | LiftVal.up x => x

/-- **Kernel-Verified Concrete Witness (`rfl` / `decide`):**
Verifies exact round-trip retraction `p (e x) = x`, strictness `e ⊥ = ⊥`, `p ⊥ = ⊥`, and
nested lifting projection chains on concrete `FlatVal Bool` and `LiftVal (Flat Bool)` values. -/
theorem sp82_concrete_finite_ep_witness :
    (concreteOneToFlatBoolP (concreteOneToFlatBoolE OneVal.bot) = OneVal.bot) ∧
    (concreteFlatToLiftP (concreteFlatToLiftE FlatVal.bot) = FlatVal.bot) ∧
    (concreteFlatToLiftP (concreteFlatToLiftE (FlatVal.val false)) = FlatVal.val false) ∧
    (concreteFlatToLiftP (concreteFlatToLiftE (FlatVal.val true)) = FlatVal.val true) ∧
    (concreteFlatToLiftE (concreteFlatToLiftP (LiftVal.up FlatVal.bot)) = LiftVal.bot) ∧
    (FlatVal.val false ≠ FlatVal.val true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

end PNP.SP82RecursiveDomainEqTheorem
