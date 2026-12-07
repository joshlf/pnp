/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Equiv.Defs
import PNP.Benton95LNLTypeSystemCore

/-!
# Benton (1995) LNL Categorical Models, Symmetric Monoidal Adjunction, & Linear Exponential Comonad

This module formalizes the categorical semantics and main categorical theorem of P. N. Benton's
CSL '94 paper (*A mixed linear and non-linear logic: Proofs, terms and models*, LNCS 933,
pp. 121–135, 1995, `doi:10.1007/bfb0022251`).

## Architecture

1. **LNL Categorical Models (`LNLModel`):**
   - A Cartesian Closed Category `𝒞` (`1`, `×`, `→`),
   - A Symmetric Monoidal Closed Category `ℒ` (`I`, `⊗`, `⊸`), and
   - A Symmetric Monoidal Adjunction `F ⊣ G : 𝒞 ⇄ ℒ` with strong symmetric monoidal isomorphisms
     `m0 : I ≅ F(1)` and `m2 : F(X) ⊗ F(Y) ≅ F(X × Y)` and natural hom-set bijection
     `Hom_ℒ(F X, A) ≃ Hom_𝒞(X, G A)`.
2. **Benton's Main Categorical Theorem (`benton95_linear_exponential_comonad_theorem`):**
   - In every `LNLModel`, the composite `!A := F(G(A))` is unconditionally a **Linear Exponential
     Comonad**: functorial (`bangMap`), equipped with natural counit `ε : !A → A` and
     comultiplication `δ : !A → !!A` satisfying all three comonad laws, symmetric monoidal
     strength (`mBang0 : I → !I`, `mBang2 : !A ⊗ !B → !(A ⊗ B)`), and commutative comonoid
     structure (`weakBang : !A → I`, `contrBang : !A → !A ⊗ !A`) on every `!A` satisfying
     counit, coassociativity, cocommutativity, naturality, and coalgebra compatibility.
   - Whenever `ℒ` has Cartesian products `A & B` and terminal `⊤` (`HasCartesianProductsL`),
     `G` preserves them and yields the categorical **Seely Isomorphism**
     `!(A & B) ≅ !A ⊗ !B` and `!⊤ ≅ I`.
3. **Denotational Soundness of `LNL` (`interpDerI`, `interpDerL`):**
   - Constructive interpretation of every `DerI Θ M X` as a morphism `⟦Θ⟧ →_𝒞 ⟦X⟧` and every
     `DerL Θ Δ E A` as a morphism `F(⟦Θ⟧) ⊗ ⟦Δ⟧ →_ℒ ⟦A⟧` in every `LNLModel`.
4. **Concrete Model 1 — Set / Relational LNL Model (`relLNLModel`):**
   - `𝒞 = Type`, `ℒ = Rel` (sets and binary relations), `F = graph`, `G = Set` (`A → Prop`),
     proving `Rel` is strictly non-Cartesian (`unitL` not terminal, `tensL` not a Cartesian
     product, `Bool ⊗ Bool ≇ Bool`), and instantiating `HasCartesianProductsL` (`A & B := A ⊕ B`,
     `⊤ := Empty`) to witness the concrete Seely isomorphism `!(A ⊕ B) ≅ !A ⊗ !B`.
5. **Concrete Model 2 — LNL `β-η` Equational Theory & Term Model (`termLNLModel`):**
   - Benton's typed `β-η` and commuting-conversion equational theory (`EqvI`, `EqvL`) and the
     resulting syntactic `LNLModel` (`termLNLModel`).

## Prior Art & Attribution

Symmetric monoidal adjunction semantics for intuitionistic linear logic builds on J.-Y. Girard
(1987), R. A. G. Seely (1989), G. M. Bierman (1995), P. N. Benton, G. M. Bierman, V. de Paiva,
and J. M. E. Hyland (TLCA '93), and P. N. Benton (CSL '94, `doi:10.1007/bfb0022251`), with later
developments by P.-A. Melliès (2009) and N. R. Krishnaswami, P. Pradic, and P. N. Benton (2015).
Prior mechanizations of monoidal categories, adjunctions, and linear-logic models exist in Coq,
Agda, and Lean/Mathlib. This module provides a self-contained Lean 4 formalization directly
coupled to `PNP.Benton95LNLTypeSystemCore`.
-/

set_option autoImplicit false

namespace PNP.Benton95MonoidalAdjunctionCore

open PNP.Benton95LNLTypeSystemCore

/-! ## Section 1: LNL Categorical Models (`LNLModel`) -/

/-- A Benton (1995) LNL Categorical Model: a Cartesian Closed Category `𝒞`, a Symmetric Monoidal
Closed Category `ℒ`, and a Strong Symmetric Monoidal Adjunction `F ⊣ G : 𝒞 ⇄ ℒ`. -/
structure LNLModel.{u, v} : Type (max (u + 1) (v + 1)) where
  -- Objects and morphisms of the Cartesian Closed Category `𝒞`.
  CObj : Type u
  CHom : CObj → CObj → Type v
  cid : (X : CObj) → CHom X X
  ccomp : {X Y Z : CObj} → CHom Y Z → CHom X Y → CHom X Z
  cid_comp : ∀ {X Y : CObj} (f : CHom X Y), ccomp (cid Y) f = f
  ccomp_id : ∀ {X Y : CObj} (f : CHom X Y), ccomp f (cid X) = f
  ccomp_assoc : ∀ {W X Y Z : CObj} (h : CHom Y Z) (g : CHom X Y) (f : CHom W X),
    ccomp (ccomp h g) f = ccomp h (ccomp g f)
  -- Terminal object `1`, binary product `×`, and exponential `→` in `𝒞`.
  unitC : CObj
  bangC : (X : CObj) → CHom X unitC
  bangC_uniq : ∀ {X : CObj} (f : CHom X unitC), f = bangC X
  prodC : CObj → CObj → CObj
  fstC : {X Y : CObj} → CHom (prodC X Y) X
  sndC : {X Y : CObj} → CHom (prodC X Y) Y
  pairC : {Z X Y : CObj} → CHom Z X → CHom Z Y → CHom Z (prodC X Y)
  fstC_pairC : ∀ {Z X Y : CObj} (f : CHom Z X) (g : CHom Z Y), ccomp fstC (pairC f g) = f
  sndC_pairC : ∀ {Z X Y : CObj} (f : CHom Z X) (g : CHom Z Y), ccomp sndC (pairC f g) = g
  pairC_eta : ∀ {Z X Y : CObj} (h : CHom Z (prodC X Y)),
    pairC (ccomp fstC h) (ccomp sndC h) = h
  arrC : CObj → CObj → CObj
  evalC : {X Y : CObj} → CHom (prodC (arrC X Y) X) Y
  curryC : {Z X Y : CObj} → CHom (prodC Z X) Y → CHom Z (arrC X Y)
  arrC_beta : ∀ {Z X Y : CObj} (f : CHom (prodC Z X) Y),
    ccomp evalC (pairC (ccomp (curryC f) fstC) sndC) = f
  arrC_eta : ∀ {Z X Y : CObj} (g : CHom Z (arrC X Y)),
    curryC (ccomp evalC (pairC (ccomp g fstC) sndC)) = g
  -- Objects and morphisms of the Symmetric Monoidal Closed Category `ℒ`.
  LObj : Type u
  LHom : LObj → LObj → Type v
  lid : (A : LObj) → LHom A A
  lcomp : {A B C : LObj} → LHom B C → LHom A B → LHom A C
  lid_comp : ∀ {A B : LObj} (f : LHom A B), lcomp (lid B) f = f
  lcomp_id : ∀ {A B : LObj} (f : LHom A B), lcomp f (lid A) = f
  lcomp_assoc : ∀ {A B C D : LObj} (h : LHom C D) (g : LHom B C) (f : LHom A B),
    lcomp (lcomp h g) f = lcomp h (lcomp g f)
  -- Tensor unit `I`, tensor `⊗`, coherence isomorphisms, and linear hom `⊸` in `ℒ`.
  unitL : LObj
  tensL : LObj → LObj → LObj
  tensHom : {A B C D : LObj} → LHom A B → LHom C D → LHom (tensL A C) (tensL B D)
  tensHom_id : ∀ (A B : LObj), tensHom (lid A) (lid B) = lid (tensL A B)
  tensHom_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : LObj}
    (f₂ : LHom A₂ A₃) (f₁ : LHom A₁ A₂) (g₂ : LHom B₂ B₃) (g₁ : LHom B₁ B₂),
    lcomp (tensHom f₂ g₂) (tensHom f₁ g₁) = tensHom (lcomp f₂ f₁) (lcomp g₂ g₁)
  assocL : (A B C : LObj) → LHom (tensL (tensL A B) C) (tensL A (tensL B C))
  assocInvL : (A B C : LObj) → LHom (tensL A (tensL B C)) (tensL (tensL A B) C)
  assocL_inv_l : ∀ (A B C : LObj), lcomp (assocInvL A B C) (assocL A B C) = lid _
  assocL_inv_r : ∀ (A B C : LObj), lcomp (assocL A B C) (assocInvL A B C) = lid _
  assocL_nat : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : LObj}
    (f : LHom A₁ A₂) (g : LHom B₁ B₂) (h : LHom C₁ C₂),
    lcomp (assocL A₂ B₂ C₂) (tensHom (tensHom f g) h) =
      lcomp (tensHom f (tensHom g h)) (assocL A₁ B₁ C₁)
  leftUnitorL : (A : LObj) → LHom (tensL unitL A) A
  leftUnitorInvL : (A : LObj) → LHom A (tensL unitL A)
  leftUnitorL_inv_l : ∀ (A : LObj), lcomp (leftUnitorInvL A) (leftUnitorL A) = lid _
  leftUnitorL_inv_r : ∀ (A : LObj), lcomp (leftUnitorL A) (leftUnitorInvL A) = lid _
  leftUnitorL_nat : ∀ {A B : LObj} (f : LHom A B),
    lcomp (leftUnitorL B) (tensHom (lid unitL) f) = lcomp f (leftUnitorL A)
  rightUnitorL : (A : LObj) → LHom (tensL A unitL) A
  rightUnitorInvL : (A : LObj) → LHom A (tensL A unitL)
  rightUnitorL_inv_l : ∀ (A : LObj), lcomp (rightUnitorInvL A) (rightUnitorL A) = lid _
  rightUnitorL_inv_r : ∀ (A : LObj), lcomp (rightUnitorL A) (rightUnitorInvL A) = lid _
  rightUnitorL_nat : ∀ {A B : LObj} (f : LHom A B),
    lcomp (rightUnitorL B) (tensHom f (lid unitL)) = lcomp f (rightUnitorL A)
  braidL : (A B : LObj) → LHom (tensL A B) (tensL B A)
  braidL_inv : ∀ (A B : LObj), lcomp (braidL B A) (braidL A B) = lid _
  braidL_nat : ∀ {A₁ A₂ B₁ B₂ : LObj} (f : LHom A₁ A₂) (g : LHom B₁ B₂),
    lcomp (braidL A₂ B₂) (tensHom f g) = lcomp (tensHom g f) (braidL A₁ B₁)
  triangleL : ∀ (A B : LObj),
    lcomp (tensHom (lid A) (leftUnitorL B)) (assocL A unitL B) =
      tensHom (rightUnitorL A) (lid B)
  pentagonL : ∀ (A B C D : LObj),
    lcomp (tensHom (lid A) (assocL B C D))
      (lcomp (assocL A (tensL B C) D) (tensHom (assocL A B C) (lid D))) =
      lcomp (assocL A B (tensL C D)) (assocL (tensL A B) C D)
  unitor_braidL : ∀ (A : LObj), lcomp (leftUnitorL A) (braidL A unitL) = rightUnitorL A
  hexagonL : ∀ (A B C : LObj),
    lcomp (assocL B C A) (lcomp (braidL A (tensL B C)) (assocL A B C)) =
      lcomp (tensHom (lid B) (braidL A C))
        (lcomp (assocL B A C) (tensHom (braidL A B) (lid C)))
  lolliL : LObj → LObj → LObj
  evalL : {A B : LObj} → LHom (tensL (lolliL A B) A) B
  curryL : {C A B : LObj} → LHom (tensL C A) B → LHom C (lolliL A B)
  lolliL_beta : ∀ {C A B : LObj} (f : LHom (tensL C A) B),
    lcomp evalL (tensHom (curryL f) (lid A)) = f
  lolliL_eta : ∀ {C A B : LObj} (g : LHom C (lolliL A B)),
    curryL (lcomp evalL (tensHom g (lid A))) = g
  -- Strong Symmetric Monoidal Adjunction `F ⊣ G : 𝒞 ⇄ ℒ`.
  FObj : CObj → LObj
  FMap : {X Y : CObj} → CHom X Y → LHom (FObj X) (FObj Y)
  FMap_id : ∀ (X : CObj), FMap (cid X) = lid (FObj X)
  FMap_comp : ∀ {X Y Z : CObj} (g : CHom Y Z) (f : CHom X Y),
    FMap (ccomp g f) = lcomp (FMap g) (FMap f)
  GObj : LObj → CObj
  GMap : {A B : LObj} → LHom A B → CHom (GObj A) (GObj B)
  GMap_id : ∀ (A : LObj), GMap (lid A) = cid (GObj A)
  GMap_comp : ∀ {A B C : LObj} (g : LHom B C) (f : LHom A B),
    GMap (lcomp g f) = ccomp (GMap g) (GMap f)
  m0 : LHom unitL (FObj unitC)
  m0Inv : LHom (FObj unitC) unitL
  m0_inv_l : lcomp m0Inv m0 = lid unitL
  m0_inv_r : lcomp m0 m0Inv = lid (FObj unitC)
  m2 : (X Y : CObj) → LHom (tensL (FObj X) (FObj Y)) (FObj (prodC X Y))
  m2Inv : (X Y : CObj) → LHom (FObj (prodC X Y)) (tensL (FObj X) (FObj Y))
  m2_inv_l : ∀ (X Y : CObj), lcomp (m2Inv X Y) (m2 X Y) = lid _
  m2_inv_r : ∀ (X Y : CObj), lcomp (m2 X Y) (m2Inv X Y) = lid _
  m2_nat : ∀ {X₁ X₂ Y₁ Y₂ : CObj} (f : CHom X₁ X₂) (g : CHom Y₁ Y₂),
    lcomp (m2 X₂ Y₂) (tensHom (FMap f) (FMap g)) =
      lcomp (FMap (pairC (ccomp f fstC) (ccomp g sndC))) (m2 X₁ Y₁)
  m_leftUnit : ∀ (X : CObj),
    lcomp (FMap sndC) (lcomp (m2 unitC X) (tensHom m0 (lid (FObj X)))) =
      leftUnitorL (FObj X)
  m_rightUnit : ∀ (X : CObj),
    lcomp (FMap fstC) (lcomp (m2 X unitC) (tensHom (lid (FObj X)) m0)) =
      rightUnitorL (FObj X)
  m_assoc : ∀ (X Y Z : CObj),
    lcomp (FMap (pairC (ccomp fstC fstC) (pairC (ccomp sndC fstC) sndC)))
      (lcomp (m2 (prodC X Y) Z) (tensHom (m2 X Y) (lid (FObj Z)))) =
      lcomp (m2 X (prodC Y Z))
        (lcomp (tensHom (lid (FObj X)) (m2 Y Z)) (assocL (FObj X) (FObj Y) (FObj Z)))
  m_symm : ∀ (X Y : CObj),
    lcomp (FMap (pairC sndC fstC)) (m2 X Y) =
      lcomp (m2 Y X) (braidL (FObj X) (FObj Y))
  adjTo : {X : CObj} → {A : LObj} → LHom (FObj X) A → CHom X (GObj A)
  adjFrom : {X : CObj} → {A : LObj} → CHom X (GObj A) → LHom (FObj X) A
  adj_left_inv : ∀ {X : CObj} {A : LObj} (f : LHom (FObj X) A), adjFrom (adjTo f) = f
  adj_right_inv : ∀ {X : CObj} {A : LObj} (g : CHom X (GObj A)), adjTo (adjFrom g) = g
  adjTo_nat_left : ∀ {X₁ X₂ : CObj} {A : LObj} (f : CHom X₁ X₂) (h : LHom (FObj X₂) A),
    adjTo (lcomp h (FMap f)) = ccomp (adjTo h) f
  adjTo_nat_right : ∀ {X : CObj} {A₁ A₂ : LObj} (h : LHom (FObj X) A₁) (k : LHom A₁ A₂),
    adjTo (lcomp k h) = ccomp (GMap k) (adjTo h)

namespace LNLModel

universe u v

variable (M : LNLModel.{u, v})

/-- Product morphism `f × g : X₁ × Y₁ → X₂ × Y₂` in `𝒞`. -/
abbrev prodCMap {X₁ X₂ Y₁ Y₂ : M.CObj} (f : M.CHom X₁ X₂) (g : M.CHom Y₁ Y₂) :
    M.CHom (M.prodC X₁ Y₁) (M.prodC X₂ Y₂) :=
  M.pairC (M.ccomp f M.fstC) (M.ccomp g M.sndC)

/-- Diagonal morphism `Δ_X : X → X × X` in `𝒞`. -/
abbrev diagC (X : M.CObj) : M.CHom X (M.prodC X X) :=
  M.pairC (M.cid X) (M.cid X)

/-- Cartesian associator `(X × Y) × Z → X × (Y × Z)` in `𝒞`. -/
abbrev assocC (X Y Z : M.CObj) : M.CHom (M.prodC (M.prodC X Y) Z) (M.prodC X (M.prodC Y Z)) :=
  M.pairC (M.ccomp M.fstC M.fstC) (M.pairC (M.ccomp M.sndC M.fstC) M.sndC)

/-- Cartesian symmetry `X × Y → Y × X` in `𝒞`. -/
abbrev swapC (X Y : M.CObj) : M.CHom (M.prodC X Y) (M.prodC Y X) :=
  M.pairC M.sndC M.fstC

/-- Pairing naturality on the right: `⟨f, g⟩ ∘ h = ⟨f ∘ h, g ∘ h⟩`. -/
theorem pairC_comp {W Z X Y : M.CObj}
    (f : M.CHom Z X) (g : M.CHom Z Y) (h : M.CHom W Z) :
    M.ccomp (M.pairC f g) h = M.pairC (M.ccomp f h) (M.ccomp g h) := by
  rw [← M.pairC_eta (M.ccomp (M.pairC f g) h)]
  rw [← M.ccomp_assoc, M.fstC_pairC, ← M.ccomp_assoc, M.sndC_pairC]

/-- Naturality of `diagC`: `(f × f) ∘ Δ_X = Δ_Y ∘ f`. -/
theorem diagC_nat {X Y : M.CObj} (f : M.CHom X Y) :
    M.ccomp (M.prodCMap f f) (M.diagC X) = M.ccomp (M.diagC Y) f := by
  rw [M.pairC_comp, M.pairC_comp, M.ccomp_assoc, M.fstC_pairC, M.ccomp_assoc, M.sndC_pairC,
    M.ccomp_id, M.cid_comp]

/-- Symmetry invariance of `diagC`: `swapC ∘ Δ_X = Δ_X`. -/
theorem swapC_diagC (X : M.CObj) :
    M.ccomp (M.swapC X X) (M.diagC X) = M.diagC X := by
  rw [M.pairC_comp, M.sndC_pairC, M.fstC_pairC]

/-- Coassociativity of `diagC`: `assocC ∘ (Δ_X × id) ∘ Δ_X = (id × Δ_X) ∘ Δ_X`. -/
theorem assocC_diagC (X : M.CObj) :
    M.ccomp (M.assocC X X X) (M.ccomp (M.prodCMap (M.diagC X) (M.cid X)) (M.diagC X)) =
      M.ccomp (M.prodCMap (M.cid X) (M.diagC X)) (M.diagC X) := by
  have hL : M.ccomp (M.prodCMap (M.diagC X) (M.cid X)) (M.diagC X) =
      M.pairC (M.pairC (M.cid X) (M.cid X)) (M.cid X) := by
    rw [M.pairC_comp, M.ccomp_assoc, M.fstC_pairC, M.ccomp_id,
      M.ccomp_assoc, M.sndC_pairC, M.ccomp_id]
  have hR : M.ccomp (M.prodCMap (M.cid X) (M.diagC X)) (M.diagC X) =
      M.pairC (M.cid X) (M.pairC (M.cid X) (M.cid X)) := by
    rw [M.pairC_comp, M.ccomp_assoc, M.fstC_pairC, M.ccomp_id,
      M.ccomp_assoc, M.sndC_pairC, M.ccomp_id]
  rw [hL, hR, M.pairC_comp, M.pairC_comp, M.ccomp_assoc, M.fstC_pairC, M.fstC_pairC,
    M.ccomp_assoc, M.fstC_pairC, M.sndC_pairC, M.sndC_pairC]

/-- Natural hom-set equivalence `Hom_ℒ(F X, A) ≃ Hom_𝒞(X, G A)`. -/
def adjEquiv (X : M.CObj) (A : M.LObj) : M.LHom (M.FObj X) A ≃ M.CHom X (M.GObj A) where
  toFun := M.adjTo
  invFun := M.adjFrom
  left_inv := M.adj_left_inv
  right_inv := M.adj_right_inv

/-- Left naturality of `adjFrom`. -/
theorem adjFrom_nat_left {X₁ X₂ : M.CObj} {A : M.LObj}
    (f : M.CHom X₁ X₂) (g : M.CHom X₂ (M.GObj A)) :
    M.adjFrom (M.ccomp g f) = M.lcomp (M.adjFrom g) (M.FMap f) := by
  apply (M.adjEquiv X₁ A).injective
  simp only [adjEquiv, Equiv.coe_fn_mk, M.adj_right_inv, M.adjTo_nat_left]

/-- Right naturality of `adjFrom`. -/
theorem adjFrom_nat_right {X : M.CObj} {A₁ A₂ : M.LObj}
    (g : M.CHom X (M.GObj A₁)) (k : M.LHom A₁ A₂) :
    M.adjFrom (M.ccomp (M.GMap k) g) = M.lcomp k (M.adjFrom g) := by
  apply (M.adjEquiv X A₂).injective
  simp only [adjEquiv, Equiv.coe_fn_mk, M.adj_right_inv, M.adjTo_nat_right]

/-- Naturality of `m2Inv`. -/
theorem m2Inv_nat {X₁ X₂ Y₁ Y₂ : M.CObj} (f : M.CHom X₁ X₂) (g : M.CHom Y₁ Y₂) :
    M.lcomp (M.m2Inv X₂ Y₂) (M.FMap (M.prodCMap f g)) =
      M.lcomp (M.tensHom (M.FMap f) (M.FMap g)) (M.m2Inv X₁ Y₁) := by
  calc
    M.lcomp (M.m2Inv X₂ Y₂) (M.FMap (M.prodCMap f g))
        = M.lcomp (M.m2Inv X₂ Y₂)
            (M.lcomp (M.FMap (M.prodCMap f g)) (M.lcomp (M.m2 X₁ Y₁) (M.m2Inv X₁ Y₁))) := by
          rw [M.m2_inv_r, M.lcomp_id]
    _ = M.lcomp (M.m2Inv X₂ Y₂)
            (M.lcomp (M.lcomp (M.FMap (M.prodCMap f g)) (M.m2 X₁ Y₁)) (M.m2Inv X₁ Y₁)) := by
          rw [M.lcomp_assoc]
    _ = M.lcomp (M.m2Inv X₂ Y₂)
            (M.lcomp (M.lcomp (M.m2 X₂ Y₂) (M.tensHom (M.FMap f) (M.FMap g))) (M.m2Inv X₁ Y₁)) := by
          rw [← M.m2_nat f g]
    _ = M.lcomp (M.lcomp (M.lcomp (M.m2Inv X₂ Y₂) (M.m2 X₂ Y₂))
            (M.tensHom (M.FMap f) (M.FMap g))) (M.m2Inv X₁ Y₁) := by
          simp only [M.lcomp_assoc]
    _ = M.lcomp (M.tensHom (M.FMap f) (M.FMap g)) (M.m2Inv X₁ Y₁) := by
          rw [M.m2_inv_l, M.lid_comp]

/-- Naturality of `leftUnitorInvL`. -/
theorem leftUnitorInvL_nat {A B : M.LObj} (f : M.LHom A B) :
    M.lcomp (M.tensHom (M.lid M.unitL) f) (M.leftUnitorInvL A) =
      M.lcomp (M.leftUnitorInvL B) f := by
  calc
    M.lcomp (M.tensHom (M.lid M.unitL) f) (M.leftUnitorInvL A)
        = M.lcomp (M.lcomp (M.leftUnitorInvL B) (M.leftUnitorL B))
            (M.lcomp (M.tensHom (M.lid M.unitL) f) (M.leftUnitorInvL A)) := by
          rw [M.leftUnitorL_inv_l, M.lid_comp]
    _ = M.lcomp (M.leftUnitorInvL B)
            (M.lcomp (M.lcomp (M.leftUnitorL B) (M.tensHom (M.lid M.unitL) f))
              (M.leftUnitorInvL A)) := by
          simp only [M.lcomp_assoc]
    _ = M.lcomp (M.leftUnitorInvL B)
            (M.lcomp (M.lcomp f (M.leftUnitorL A)) (M.leftUnitorInvL A)) := by
          rw [M.leftUnitorL_nat]
    _ = M.lcomp (M.leftUnitorInvL B) f := by
          rw [M.lcomp_assoc, M.leftUnitorL_inv_r, M.lcomp_id]

/-- Naturality of `rightUnitorInvL`. -/
theorem rightUnitorInvL_nat {A B : M.LObj} (f : M.LHom A B) :
    M.lcomp (M.tensHom f (M.lid M.unitL)) (M.rightUnitorInvL A) =
      M.lcomp (M.rightUnitorInvL B) f := by
  calc
    M.lcomp (M.tensHom f (M.lid M.unitL)) (M.rightUnitorInvL A)
        = M.lcomp (M.lcomp (M.rightUnitorInvL B) (M.rightUnitorL B))
            (M.lcomp (M.tensHom f (M.lid M.unitL)) (M.rightUnitorInvL A)) := by
          rw [M.rightUnitorL_inv_l, M.lid_comp]
    _ = M.lcomp (M.rightUnitorInvL B)
            (M.lcomp (M.lcomp (M.rightUnitorL B) (M.tensHom f (M.lid M.unitL)))
              (M.rightUnitorInvL A)) := by
          simp only [M.lcomp_assoc]
    _ = M.lcomp (M.rightUnitorInvL B)
            (M.lcomp (M.lcomp f (M.rightUnitorL A)) (M.rightUnitorInvL A)) := by
          rw [M.rightUnitorL_nat]
    _ = M.lcomp (M.rightUnitorInvL B) f := by
          rw [M.lcomp_assoc, M.rightUnitorL_inv_r, M.lcomp_id]

/-- Unit of the adjunction `η_X : X → G(F(X))`. -/
def unitη (X : M.CObj) : M.CHom X (M.GObj (M.FObj X)) :=
  M.adjTo (M.lid (M.FObj X))

/-- Counit of the adjunction `ε_A : F(G(A)) → A`. -/
def counitε (A : M.LObj) : M.LHom (M.FObj (M.GObj A)) A :=
  M.adjFrom (M.cid (M.GObj A))

/-- Naturality of the adjunction unit `η`. -/
theorem unitη_nat {X Y : M.CObj} (f : M.CHom X Y) :
    M.ccomp (M.GMap (M.FMap f)) (M.unitη X) = M.ccomp (M.unitη Y) f := by
  unfold unitη
  rw [← M.adjTo_nat_right, ← M.adjTo_nat_left, M.lcomp_id, M.lid_comp]

/-- Naturality of the adjunction counit `ε`. -/
theorem counitε_nat {A B : M.LObj} (k : M.LHom A B) :
    M.lcomp (M.counitε B) (M.FMap (M.GMap k)) = M.lcomp k (M.counitε A) := by
  unfold counitε
  rw [← M.adjFrom_nat_left, ← M.adjFrom_nat_right, M.cid_comp, M.ccomp_id]

/-- First adjunction triangle identity: `ε_{F X} ∘ F(η_X) = id_{F X}`. -/
theorem triangle_F (X : M.CObj) :
    M.lcomp (M.counitε (M.FObj X)) (M.FMap (M.unitη X)) = M.lid (M.FObj X) := by
  unfold counitε unitη
  rw [← M.adjFrom_nat_left, M.cid_comp, M.adj_left_inv]

/-- Second adjunction triangle identity: `G(ε_A) ∘ η_{G A} = id_{G A}`. -/
theorem triangle_G (A : M.LObj) :
    M.ccomp (M.GMap (M.counitε A)) (M.unitη (M.GObj A)) = M.cid (M.GObj A) := by
  unfold counitε unitη
  rw [← M.adjTo_nat_right, M.lcomp_id, M.adj_right_inv]

/-! ## Section 2: Benton's Main Categorical Theorem — `!A := F(G(A))` Linear Exponential Comonad -/

/-- The exponential endofunctor on objects: `!A := F(G(A))`. -/
abbrev bangObj (A : M.LObj) : M.LObj := M.FObj (M.GObj A)

/-- The exponential endofunctor on morphisms: `!f := F(G(f))`. -/
abbrev bangMap {A B : M.LObj} (f : M.LHom A B) : M.LHom (M.bangObj A) (M.bangObj B) :=
  M.FMap (M.GMap f)

/-- Functorial identity law for `!`. -/
theorem bangMap_id (A : M.LObj) : M.bangMap (M.lid A) = M.lid (M.bangObj A) := by
  dsimp only [bangMap, bangObj]
  rw [M.GMap_id, M.FMap_id]

/-- Functorial composition law for `!`. -/
theorem bangMap_comp {A B C : M.LObj} (g : M.LHom B C) (f : M.LHom A B) :
    M.bangMap (M.lcomp g f) = M.lcomp (M.bangMap g) (M.bangMap f) := by
  dsimp only [bangMap]
  rw [M.GMap_comp, M.FMap_comp]

/-- Comultiplication ("digging") `δ_A : !A → !!A` defined as `F(η_{G A})`. -/
def comultδ (A : M.LObj) : M.LHom (M.bangObj A) (M.bangObj (M.bangObj A)) :=
  M.FMap (M.unitη (M.GObj A))

/-- Naturality of comultiplication `δ`. -/
theorem comultδ_nat {A B : M.LObj} (f : M.LHom A B) :
    M.lcomp (M.comultδ B) (M.bangMap f) = M.lcomp (M.bangMap (M.bangMap f)) (M.comultδ A) := by
  unfold comultδ
  rw [← M.FMap_comp, ← M.FMap_comp, M.unitη_nat (M.GMap f)]

/-- Comonad left counit law: `ε_{!A} ∘ δ_A = id_{!A}`. -/
theorem counitε_comp_comultδ (A : M.LObj) :
    M.lcomp (M.counitε (M.bangObj A)) (M.comultδ A) = M.lid (M.bangObj A) :=
  M.triangle_F (M.GObj A)

/-- Comonad right counit law: `!(ε_A) ∘ δ_A = id_{!A}`. -/
theorem bangMap_counitε_comp_comultδ (A : M.LObj) :
    M.lcomp (M.bangMap (M.counitε A)) (M.comultδ A) = M.lid (M.bangObj A) := by
  unfold comultδ
  rw [← M.FMap_comp, M.triangle_G A, M.FMap_id]

/-- Comonad coassociativity law: `δ_{!A} ∘ δ_A = !(δ_A) ∘ δ_A`. -/
theorem comultδ_coassoc (A : M.LObj) :
    M.lcomp (M.comultδ (M.bangObj A)) (M.comultδ A) =
      M.lcomp (M.bangMap (M.comultδ A)) (M.comultδ A) := by
  unfold comultδ
  rw [← M.FMap_comp, ← M.FMap_comp, M.unitη_nat (M.unitη (M.GObj A))]

/-- Induced lax monoidal unit for right adjoint `G`: `n0 : 1 → G(I)`. -/
def n0 : M.CHom M.unitC (M.GObj M.unitL) :=
  M.adjTo M.m0Inv

/-- Induced lax monoidal tensor for right adjoint `G`: `n2 : G(A) × G(B) → G(A ⊗ B)`. -/
def n2 (A B : M.LObj) : M.CHom (M.prodC (M.GObj A) (M.GObj B)) (M.GObj (M.tensL A B)) :=
  M.adjTo (M.lcomp (M.tensHom (M.counitε A) (M.counitε B)) (M.m2Inv (M.GObj A) (M.GObj B)))

/-- Monoidal comonad unit `mBang0 : I → !I`. -/
def mBang0 : M.LHom M.unitL (M.bangObj M.unitL) :=
  M.lcomp (M.FMap M.n0) M.m0

/-- Monoidal comonad tensor `mBang2 : !A ⊗ !B → !(A ⊗ B)`. -/
def mBang2 (A B : M.LObj) : M.LHom (M.tensL (M.bangObj A) (M.bangObj B)) (M.bangObj (M.tensL A B)) :=
  M.lcomp (M.FMap (M.n2 A B)) (M.m2 (M.GObj A) (M.GObj B))

/-- Naturality of `n2`. -/
theorem n2_nat {A₁ A₂ B₁ B₂ : M.LObj} (f : M.LHom A₁ A₂) (g : M.LHom B₁ B₂) :
    M.ccomp (M.GMap (M.tensHom f g)) (M.n2 A₁ B₁) =
      M.ccomp (M.n2 A₂ B₂) (M.prodCMap (M.GMap f) (M.GMap g)) := by
  unfold n2
  rw [← M.adjTo_nat_right, ← M.adjTo_nat_left]
  congr 1
  calc
    M.lcomp (M.tensHom f g)
        (M.lcomp (M.tensHom (M.counitε A₁) (M.counitε B₁)) (M.m2Inv (M.GObj A₁) (M.GObj B₁)))
        = M.lcomp (M.tensHom (M.lcomp f (M.counitε A₁)) (M.lcomp g (M.counitε B₁)))
            (M.m2Inv (M.GObj A₁) (M.GObj B₁)) := by
          rw [← M.lcomp_assoc, M.tensHom_comp]
    _ = M.lcomp (M.tensHom (M.lcomp (M.counitε A₂) (M.FMap (M.GMap f)))
            (M.lcomp (M.counitε B₂) (M.FMap (M.GMap g))))
            (M.m2Inv (M.GObj A₁) (M.GObj B₁)) := by
          rw [M.counitε_nat f, M.counitε_nat g]
    _ = M.lcomp (M.tensHom (M.counitε A₂) (M.counitε B₂))
            (M.lcomp (M.tensHom (M.FMap (M.GMap f)) (M.FMap (M.GMap g)))
              (M.m2Inv (M.GObj A₁) (M.GObj B₁))) := by
          rw [← M.tensHom_comp, M.lcomp_assoc]
    _ = M.lcomp (M.lcomp (M.tensHom (M.counitε A₂) (M.counitε B₂)) (M.m2Inv (M.GObj A₂) (M.GObj B₂)))
            (M.FMap (M.prodCMap (M.GMap f) (M.GMap g))) := by
          rw [← M.m2Inv_nat (M.GMap f) (M.GMap g), M.lcomp_assoc]

/-- Naturality of the monoidal comonad strength `mBang2`. -/
theorem mBang2_nat {A₁ A₂ B₁ B₂ : M.LObj} (f : M.LHom A₁ A₂) (g : M.LHom B₁ B₂) :
    M.lcomp (M.bangMap (M.tensHom f g)) (M.mBang2 A₁ B₁) =
      M.lcomp (M.mBang2 A₂ B₂) (M.tensHom (M.bangMap f) (M.bangMap g)) := by
  unfold mBang2
  calc
    M.lcomp (M.FMap (M.GMap (M.tensHom f g))) (M.lcomp (M.FMap (M.n2 A₁ B₁)) (M.m2 (M.GObj A₁) (M.GObj B₁)))
        = M.lcomp (M.FMap (M.ccomp (M.GMap (M.tensHom f g)) (M.n2 A₁ B₁))) (M.m2 (M.GObj A₁) (M.GObj B₁)) := by
          rw [← M.lcomp_assoc, ← M.FMap_comp]
    _ = M.lcomp (M.FMap (M.ccomp (M.n2 A₂ B₂) (M.prodCMap (M.GMap f) (M.GMap g))))
          (M.m2 (M.GObj A₁) (M.GObj B₁)) := by
          rw [M.n2_nat f g]
    _ = M.lcomp (M.FMap (M.n2 A₂ B₂))
          (M.lcomp (M.FMap (M.prodCMap (M.GMap f) (M.GMap g))) (M.m2 (M.GObj A₁) (M.GObj B₁))) := by
          rw [M.FMap_comp, M.lcomp_assoc]
    _ = M.lcomp (M.FMap (M.n2 A₂ B₂))
          (M.lcomp (M.m2 (M.GObj A₂) (M.GObj B₂)) (M.tensHom (M.FMap (M.GMap f)) (M.FMap (M.GMap g)))) := by
          rw [← M.m2_nat (M.GMap f) (M.GMap g)]
    _ = M.lcomp (M.lcomp (M.FMap (M.n2 A₂ B₂)) (M.m2 (M.GObj A₂) (M.GObj B₂)))
          (M.tensHom (M.FMap (M.GMap f)) (M.FMap (M.GMap g))) := by
          rw [M.lcomp_assoc]

/-- Counit monoidal coherence (unit): `ε_I ∘ mBang0 = id_I`. -/
theorem counitε_mBang0 :
    M.lcomp (M.counitε M.unitL) M.mBang0 = M.lid M.unitL := by
  unfold mBang0 n0 counitε
  rw [← M.lcomp_assoc, ← M.adjFrom_nat_left, M.cid_comp, M.adj_left_inv, M.m0_inv_l]

/-- Counit monoidal coherence (tensor): `ε_{A ⊗ B} ∘ mBang2 = ε_A ⊗ ε_B`. -/
theorem counitε_mBang2 (A B : M.LObj) :
    M.lcomp (M.counitε (M.tensL A B)) (M.mBang2 A B) = M.tensHom (M.counitε A) (M.counitε B) := by
  unfold mBang2 n2 counitε
  rw [← M.lcomp_assoc, ← M.adjFrom_nat_left, M.cid_comp, M.adj_left_inv, M.lcomp_assoc,
    M.m2_inv_l, M.lcomp_id]

/-- Comonoid weakening morphism `weakBang A : !A → I`. -/
def weakBang (A : M.LObj) : M.LHom (M.bangObj A) M.unitL :=
  M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj A)))

/-- Comonoid contraction morphism `contrBang A : !A → !A ⊗ !A`. -/
def contrBang (A : M.LObj) : M.LHom (M.bangObj A) (M.tensL (M.bangObj A) (M.bangObj A)) :=
  M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A)))

/-- Naturality of weakening (`!f` preserves `weakBang`). -/
theorem weakBang_nat {A B : M.LObj} (f : M.LHom A B) :
    M.lcomp (M.weakBang B) (M.bangMap f) = M.weakBang A := by
  unfold weakBang
  rw [M.lcomp_assoc, ← M.FMap_comp, M.bangC_uniq (M.ccomp (M.bangC (M.GObj B)) (M.GMap f))]

/-- Naturality of contraction (`!f` is a comonoid homomorphism for `contrBang`). -/
theorem contrBang_nat {A B : M.LObj} (f : M.LHom A B) :
    M.lcomp (M.contrBang B) (M.bangMap f) =
      M.lcomp (M.tensHom (M.bangMap f) (M.bangMap f)) (M.contrBang A) := by
  unfold contrBang
  rw [M.lcomp_assoc, ← M.FMap_comp, ← M.diagC_nat (M.GMap f), M.FMap_comp, ← M.lcomp_assoc,
    M.m2Inv_nat (M.GMap f) (M.GMap f), M.lcomp_assoc]

/-- Commutative comonoid left counit law on `!A`: `λ ∘ (weak ⊗ id) ∘ contr = id`. -/
theorem weakBang_left_counit (A : M.LObj) :
    M.lcomp (M.leftUnitorL (M.bangObj A))
      (M.lcomp (M.tensHom (M.weakBang A) (M.lid (M.bangObj A))) (M.contrBang A)) =
      M.lid (M.bangObj A) := by
  unfold weakBang contrBang
  have hfst : M.ccomp M.sndC
      (M.ccomp (M.prodCMap (M.bangC (M.GObj A)) (M.cid (M.GObj A))) (M.diagC (M.GObj A))) =
      M.cid (M.GObj A) := by
    rw [M.pairC_comp, M.sndC_pairC, M.ccomp_assoc, M.sndC_pairC, M.cid_comp]
  have h1 : M.tensHom (M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj A)))) (M.lid (M.FObj (M.GObj A))) =
      M.lcomp (M.tensHom M.m0Inv (M.lid (M.FObj (M.GObj A))))
        (M.tensHom (M.FMap (M.bangC (M.GObj A))) (M.FMap (M.cid (M.GObj A)))) := by
    rw [M.tensHom_comp, M.FMap_id, M.lid_comp]
  rw [h1]
  calc
    M.lcomp (M.leftUnitorL (M.FObj (M.GObj A)))
        (M.lcomp
          (M.lcomp (M.tensHom M.m0Inv (M.lid (M.FObj (M.GObj A))))
            (M.tensHom (M.FMap (M.bangC (M.GObj A))) (M.FMap (M.cid (M.GObj A)))))
          (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A)))))
        = M.lcomp (M.leftUnitorL (M.FObj (M.GObj A)))
            (M.lcomp (M.tensHom M.m0Inv (M.lid (M.FObj (M.GObj A))))
              (M.lcomp (M.m2Inv M.unitC (M.GObj A))
                (M.lcomp (M.FMap (M.prodCMap (M.bangC (M.GObj A)) (M.cid (M.GObj A))))
                  (M.FMap (M.diagC (M.GObj A)))))) := by
          simp only [M.lcomp_assoc]
          congr 2
          rw [← M.lcomp_assoc (M.tensHom _ _), ← M.m2Inv_nat (M.bangC (M.GObj A)) (M.cid (M.GObj A)),
            M.lcomp_assoc]
    _ = M.lcomp (M.FMap M.sndC)
          (M.lcomp (M.m2 M.unitC (M.GObj A))
            (M.lcomp (M.tensHom M.m0 (M.lid (M.FObj (M.GObj A))))
              (M.lcomp (M.tensHom M.m0Inv (M.lid (M.FObj (M.GObj A))))
                (M.lcomp (M.m2Inv M.unitC (M.GObj A))
                  (M.FMap (M.ccomp (M.prodCMap (M.bangC (M.GObj A)) (M.cid (M.GObj A)))
                    (M.diagC (M.GObj A)))))))) := by
          rw [← M.m_leftUnit (M.GObj A), ← M.FMap_comp]
          simp only [M.lcomp_assoc]
    _ = M.lcomp (M.FMap M.sndC)
          (M.FMap (M.ccomp (M.prodCMap (M.bangC (M.GObj A)) (M.cid (M.GObj A)))
            (M.diagC (M.GObj A)))) := by
          rw [← M.lcomp_assoc (M.tensHom M.m0 _), M.tensHom_comp, M.m0_inv_r, M.lid_comp,
            M.tensHom_id, M.lid_comp, ← M.lcomp_assoc (M.m2 _ _), M.m2_inv_r, M.lid_comp]
    _ = M.lid (M.FObj (M.GObj A)) := by
          rw [← M.FMap_comp, hfst, M.FMap_id]

/-- Commutative comonoid right counit law on `!A`: `ρ ∘ (id ⊗ weak) ∘ contr = id`. -/
theorem weakBang_right_counit (A : M.LObj) :
    M.lcomp (M.rightUnitorL (M.bangObj A))
      (M.lcomp (M.tensHom (M.lid (M.bangObj A)) (M.weakBang A)) (M.contrBang A)) =
      M.lid (M.bangObj A) := by
  unfold weakBang contrBang
  have hfst : M.ccomp M.fstC
      (M.ccomp (M.prodCMap (M.cid (M.GObj A)) (M.bangC (M.GObj A))) (M.diagC (M.GObj A))) =
      M.cid (M.GObj A) := by
    rw [M.pairC_comp, M.fstC_pairC, M.ccomp_assoc, M.fstC_pairC, M.cid_comp]
  have h1 : M.tensHom (M.lid (M.FObj (M.GObj A))) (M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj A)))) =
      M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) M.m0Inv)
        (M.tensHom (M.FMap (M.cid (M.GObj A))) (M.FMap (M.bangC (M.GObj A)))) := by
    rw [M.tensHom_comp, M.FMap_id, M.lid_comp]
  rw [h1]
  calc
    M.lcomp (M.rightUnitorL (M.FObj (M.GObj A)))
        (M.lcomp
          (M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) M.m0Inv)
            (M.tensHom (M.FMap (M.cid (M.GObj A))) (M.FMap (M.bangC (M.GObj A)))))
          (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A)))))
        = M.lcomp (M.rightUnitorL (M.FObj (M.GObj A)))
            (M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) M.m0Inv)
              (M.lcomp (M.m2Inv (M.GObj A) M.unitC)
                (M.lcomp (M.FMap (M.prodCMap (M.cid (M.GObj A)) (M.bangC (M.GObj A))))
                  (M.FMap (M.diagC (M.GObj A)))))) := by
          simp only [M.lcomp_assoc]
          congr 2
          rw [← M.lcomp_assoc (M.tensHom _ _), ← M.m2Inv_nat (M.cid (M.GObj A)) (M.bangC (M.GObj A)),
            M.lcomp_assoc]
    _ = M.lcomp (M.FMap M.fstC)
          (M.lcomp (M.m2 (M.GObj A) M.unitC)
            (M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) M.m0)
              (M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) M.m0Inv)
                (M.lcomp (M.m2Inv (M.GObj A) M.unitC)
                  (M.FMap (M.ccomp (M.prodCMap (M.cid (M.GObj A)) (M.bangC (M.GObj A)))
                    (M.diagC (M.GObj A)))))))) := by
          rw [← M.m_rightUnit (M.GObj A), ← M.FMap_comp]
          simp only [M.lcomp_assoc]
    _ = M.lcomp (M.FMap M.fstC)
          (M.FMap (M.ccomp (M.prodCMap (M.cid (M.GObj A)) (M.bangC (M.GObj A)))
            (M.diagC (M.GObj A)))) := by
          rw [← M.lcomp_assoc (M.tensHom _ M.m0), M.tensHom_comp, M.m0_inv_r, M.lid_comp,
            M.tensHom_id, M.lid_comp, ← M.lcomp_assoc (M.m2 _ _), M.m2_inv_r, M.lid_comp]
    _ = M.lid (M.FObj (M.GObj A)) := by
          rw [← M.FMap_comp, hfst, M.FMap_id]

/-- Commutative comonoid cocommutativity law on `!A`: `σ ∘ contr = contr`. -/
theorem contrBang_cocomm (A : M.LObj) :
    M.lcomp (M.braidL (M.bangObj A) (M.bangObj A)) (M.contrBang A) = M.contrBang A := by
  unfold contrBang
  have hsymm : M.lcomp (M.braidL (M.FObj (M.GObj A)) (M.FObj (M.GObj A)))
      (M.m2Inv (M.GObj A) (M.GObj A)) =
      M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.swapC (M.GObj A) (M.GObj A))) := by
    calc
      M.lcomp (M.braidL (M.FObj (M.GObj A)) (M.FObj (M.GObj A))) (M.m2Inv (M.GObj A) (M.GObj A))
          = M.lcomp (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.m2 (M.GObj A) (M.GObj A)))
              (M.lcomp (M.braidL (M.FObj (M.GObj A)) (M.FObj (M.GObj A)))
                (M.m2Inv (M.GObj A) (M.GObj A))) := by
            rw [M.m2_inv_l, M.lid_comp]
      _ = M.lcomp (M.m2Inv (M.GObj A) (M.GObj A))
            (M.lcomp (M.lcomp (M.m2 (M.GObj A) (M.GObj A))
              (M.braidL (M.FObj (M.GObj A)) (M.FObj (M.GObj A))))
              (M.m2Inv (M.GObj A) (M.GObj A))) := by
            simp only [M.lcomp_assoc]
      _ = M.lcomp (M.m2Inv (M.GObj A) (M.GObj A))
            (M.lcomp (M.lcomp (M.FMap (M.swapC (M.GObj A) (M.GObj A)))
              (M.m2 (M.GObj A) (M.GObj A))) (M.m2Inv (M.GObj A) (M.GObj A))) := by
            rw [← M.m_symm (M.GObj A) (M.GObj A)]
      _ = M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.swapC (M.GObj A) (M.GObj A))) := by
            rw [M.lcomp_assoc, M.m2_inv_r, M.lcomp_id]
  rw [← M.lcomp_assoc, hsymm, M.lcomp_assoc, ← M.FMap_comp, M.swapC_diagC]

/-- Inverse form of `m_assoc` for `m2Inv`. -/
theorem m2Inv_assoc (X Y Z : M.CObj) :
    M.lcomp (M.assocL (M.FObj X) (M.FObj Y) (M.FObj Z))
      (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z))) (M.m2Inv (M.prodC X Y) Z)) =
      M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2Inv Y Z))
        (M.lcomp (M.m2Inv X (M.prodC Y Z)) (M.FMap (M.assocC X Y Z))) := by
  have hL :
      M.lcomp (M.m2 X (M.prodC Y Z))
        (M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2 Y Z))
          (M.lcomp (M.assocL (M.FObj X) (M.FObj Y) (M.FObj Z))
            (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z)))
              (M.m2Inv (M.prodC X Y) Z)))) =
        M.FMap (M.assocC X Y Z) := by
    calc
      M.lcomp (M.m2 X (M.prodC Y Z))
          (M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2 Y Z))
            (M.lcomp (M.assocL (M.FObj X) (M.FObj Y) (M.FObj Z))
              (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z)))
                (M.m2Inv (M.prodC X Y) Z))))
          = M.lcomp
              (M.lcomp (M.m2 X (M.prodC Y Z))
                (M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2 Y Z))
                  (M.assocL (M.FObj X) (M.FObj Y) (M.FObj Z))))
              (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z)))
                (M.m2Inv (M.prodC X Y) Z)) := by
            simp only [M.lcomp_assoc]
      _ = M.lcomp
            (M.lcomp (M.FMap (M.assocC X Y Z))
              (M.lcomp (M.m2 (M.prodC X Y) Z) (M.tensHom (M.m2 X Y) (M.lid (M.FObj Z)))))
            (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z)))
              (M.m2Inv (M.prodC X Y) Z)) := by
            rw [← M.m_assoc X Y Z]
      _ = M.lcomp (M.FMap (M.assocC X Y Z))
            (M.lcomp (M.m2 (M.prodC X Y) Z)
              (M.lcomp (M.lcomp (M.tensHom (M.m2 X Y) (M.lid (M.FObj Z)))
                (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z))))
                (M.m2Inv (M.prodC X Y) Z))) := by
            simp only [M.lcomp_assoc]
      _ = M.FMap (M.assocC X Y Z) := by
            rw [M.tensHom_comp, M.m2_inv_r, M.lid_comp, M.tensHom_id, M.lid_comp,
              M.m2_inv_r, M.lcomp_id]
  calc
    M.lcomp (M.assocL (M.FObj X) (M.FObj Y) (M.FObj Z))
        (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z))) (M.m2Inv (M.prodC X Y) Z))
        = M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2Inv Y Z))
            (M.lcomp (M.m2Inv X (M.prodC Y Z))
              (M.lcomp (M.m2 X (M.prodC Y Z))
                (M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2 Y Z))
                  (M.lcomp (M.assocL (M.FObj X) (M.FObj Y) (M.FObj Z))
                    (M.lcomp (M.tensHom (M.m2Inv X Y) (M.lid (M.FObj Z)))
                      (M.m2Inv (M.prodC X Y) Z)))))) := by
          rw [← M.lcomp_assoc (M.m2Inv X _), M.m2_inv_l, M.lid_comp,
            ← M.lcomp_assoc (M.tensHom _ _), M.tensHom_comp, M.lid_comp, M.m2_inv_l,
            M.tensHom_id, M.lid_comp]
    _ = M.lcomp (M.tensHom (M.lid (M.FObj X)) (M.m2Inv Y Z))
          (M.lcomp (M.m2Inv X (M.prodC Y Z)) (M.FMap (M.assocC X Y Z))) := by
          rw [hL]

/-- Commutative comonoid coassociativity law on `!A`:
`α ∘ (contr ⊗ id) ∘ contr = (id ⊗ contr) ∘ contr`. -/
theorem contrBang_coassoc (A : M.LObj) :
    M.lcomp (M.assocL (M.bangObj A) (M.bangObj A) (M.bangObj A))
      (M.lcomp (M.tensHom (M.contrBang A) (M.lid (M.bangObj A))) (M.contrBang A)) =
      M.lcomp (M.tensHom (M.lid (M.bangObj A)) (M.contrBang A)) (M.contrBang A) := by
  unfold contrBang
  have h1 : M.tensHom (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A))))
        (M.lid (M.FObj (M.GObj A))) =
      M.lcomp (M.tensHom (M.m2Inv (M.GObj A) (M.GObj A)) (M.lid (M.FObj (M.GObj A))))
        (M.tensHom (M.FMap (M.diagC (M.GObj A))) (M.FMap (M.cid (M.GObj A)))) := by
    rw [M.tensHom_comp, M.FMap_id, M.lid_comp]
  have h2 : M.tensHom (M.lid (M.FObj (M.GObj A)))
        (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A)))) =
      M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) (M.m2Inv (M.GObj A) (M.GObj A)))
        (M.tensHom (M.FMap (M.cid (M.GObj A))) (M.FMap (M.diagC (M.GObj A)))) := by
    rw [M.tensHom_comp, M.FMap_id, M.lid_comp]
  rw [h1, h2]
  calc
    M.lcomp (M.assocL (M.FObj (M.GObj A)) (M.FObj (M.GObj A)) (M.FObj (M.GObj A)))
        (M.lcomp
          (M.lcomp (M.tensHom (M.m2Inv (M.GObj A) (M.GObj A)) (M.lid (M.FObj (M.GObj A))))
            (M.tensHom (M.FMap (M.diagC (M.GObj A))) (M.FMap (M.cid (M.GObj A)))))
          (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A)))))
        = M.lcomp
            (M.lcomp (M.assocL (M.FObj (M.GObj A)) (M.FObj (M.GObj A)) (M.FObj (M.GObj A)))
              (M.lcomp (M.tensHom (M.m2Inv (M.GObj A) (M.GObj A)) (M.lid (M.FObj (M.GObj A))))
                (M.m2Inv (M.prodC (M.GObj A) (M.GObj A)) (M.GObj A))))
            (M.FMap (M.ccomp (M.prodCMap (M.diagC (M.GObj A)) (M.cid (M.GObj A)))
              (M.diagC (M.GObj A)))) := by
          simp only [M.lcomp_assoc]
          congr 2
          rw [← M.lcomp_assoc (M.tensHom _ _), ← M.m2Inv_nat (M.diagC (M.GObj A)) (M.cid (M.GObj A)),
            M.lcomp_assoc, ← M.FMap_comp]
    _ = M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) (M.m2Inv (M.GObj A) (M.GObj A)))
          (M.lcomp (M.m2Inv (M.GObj A) (M.prodC (M.GObj A) (M.GObj A)))
            (M.FMap (M.ccomp (M.assocC (M.GObj A) (M.GObj A) (M.GObj A))
              (M.ccomp (M.prodCMap (M.diagC (M.GObj A)) (M.cid (M.GObj A)))
                (M.diagC (M.GObj A)))))) := by
          rw [M.m2Inv_assoc (M.GObj A) (M.GObj A) (M.GObj A)]
          simp only [M.lcomp_assoc, ← M.FMap_comp]
    _ = M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) (M.m2Inv (M.GObj A) (M.GObj A)))
          (M.lcomp (M.m2Inv (M.GObj A) (M.prodC (M.GObj A) (M.GObj A)))
            (M.FMap (M.ccomp (M.prodCMap (M.cid (M.GObj A)) (M.diagC (M.GObj A)))
              (M.diagC (M.GObj A))))) := by
          rw [M.assocC_diagC (M.GObj A)]
    _ = M.lcomp
          (M.lcomp (M.tensHom (M.lid (M.FObj (M.GObj A))) (M.m2Inv (M.GObj A) (M.GObj A)))
            (M.tensHom (M.FMap (M.cid (M.GObj A))) (M.FMap (M.diagC (M.GObj A)))))
          (M.lcomp (M.m2Inv (M.GObj A) (M.GObj A)) (M.FMap (M.diagC (M.GObj A)))) := by
          rw [M.FMap_comp, ← M.lcomp_assoc (M.m2Inv (M.GObj A) _),
            M.m2Inv_nat (M.cid (M.GObj A)) (M.diagC (M.GObj A))]
          simp only [M.lcomp_assoc]

/-- Coalgebra compatibility of `weakBang` with `comultδ`: `weakBang (!A) ∘ δ_A = weakBang A`. -/
theorem weakBang_comp_comultδ (A : M.LObj) :
    M.lcomp (M.weakBang (M.bangObj A)) (M.comultδ A) = M.weakBang A := by
  unfold weakBang comultδ
  rw [M.lcomp_assoc, ← M.FMap_comp,
    M.bangC_uniq (M.ccomp (M.bangC (M.GObj (M.FObj (M.GObj A)))) (M.unitη (M.GObj A)))]

/-- Coalgebra compatibility of `contrBang` with `comultδ`:
`contrBang (!A) ∘ δ_A = (δ_A ⊗ δ_A) ∘ contrBang A`. -/
theorem contrBang_comp_comultδ (A : M.LObj) :
    M.lcomp (M.contrBang (M.bangObj A)) (M.comultδ A) =
      M.lcomp (M.tensHom (M.comultδ A) (M.comultδ A)) (M.contrBang A) := by
  unfold contrBang comultδ
  rw [M.lcomp_assoc, ← M.FMap_comp, ← M.diagC_nat (M.unitη (M.GObj A)), M.FMap_comp,
    ← M.lcomp_assoc, M.m2Inv_nat (M.unitη (M.GObj A)) (M.unitη (M.GObj A)), M.lcomp_assoc]

/-- **Benton's Main Categorical Theorem (1995):** in every `LNLModel`, `!A := F(G(A))` is a
Linear Exponential Comonad (functorial, satisfying all 3 comonad laws, symmetric monoidal
strength `mBang0`/`mBang2` compatible with `ε`, and commutative comonoid `weakBang`/`contrBang`
on every `!A` compatible with `δ`). -/
theorem benton95_linear_exponential_comonad_theorem :
    ((∀ A, M.bangMap (M.lid A) = M.lid (M.bangObj A)) ∧
     (∀ {A B C} (g : M.LHom B C) (f : M.LHom A B),
       M.bangMap (M.lcomp g f) = M.lcomp (M.bangMap g) (M.bangMap f)) ∧
     (∀ A, M.lcomp (M.counitε (M.bangObj A)) (M.comultδ A) = M.lid (M.bangObj A)) ∧
     (∀ A, M.lcomp (M.bangMap (M.counitε A)) (M.comultδ A) = M.lid (M.bangObj A)) ∧
     (∀ A, M.lcomp (M.comultδ (M.bangObj A)) (M.comultδ A) =
       M.lcomp (M.bangMap (M.comultδ A)) (M.comultδ A))) ∧
    ((M.lcomp (M.counitε M.unitL) M.mBang0 = M.lid M.unitL) ∧
     (∀ A B, M.lcomp (M.counitε (M.tensL A B)) (M.mBang2 A B) =
       M.tensHom (M.counitε A) (M.counitε B))) ∧
    (∀ A,
      M.lcomp (M.leftUnitorL (M.bangObj A))
        (M.lcomp (M.tensHom (M.weakBang A) (M.lid (M.bangObj A))) (M.contrBang A)) =
        M.lid (M.bangObj A) ∧
      M.lcomp (M.rightUnitorL (M.bangObj A))
        (M.lcomp (M.tensHom (M.lid (M.bangObj A)) (M.weakBang A)) (M.contrBang A)) =
        M.lid (M.bangObj A) ∧
      M.lcomp (M.assocL (M.bangObj A) (M.bangObj A) (M.bangObj A))
        (M.lcomp (M.tensHom (M.contrBang A) (M.lid (M.bangObj A))) (M.contrBang A)) =
        M.lcomp (M.tensHom (M.lid (M.bangObj A)) (M.contrBang A)) (M.contrBang A) ∧
      M.lcomp (M.braidL (M.bangObj A) (M.bangObj A)) (M.contrBang A) = M.contrBang A ∧
      M.lcomp (M.weakBang (M.bangObj A)) (M.comultδ A) = M.weakBang A ∧
      M.lcomp (M.contrBang (M.bangObj A)) (M.comultδ A) =
        M.lcomp (M.tensHom (M.comultδ A) (M.comultδ A)) (M.contrBang A)) :=
  ⟨⟨M.bangMap_id, fun g f => M.bangMap_comp g f, M.counitε_comp_comultδ,
    M.bangMap_counitε_comp_comultδ, M.comultδ_coassoc⟩,
   ⟨M.counitε_mBang0, M.counitε_mBang2⟩,
   fun A => ⟨M.weakBang_left_counit A, M.weakBang_right_counit A, M.contrBang_coassoc A,
             M.contrBang_cocomm A, M.weakBang_comp_comultδ A, M.contrBang_comp_comultδ A⟩⟩

/-! ### Categorical Seely Isomorphism (`!(A & B) ≅ !A ⊗ !B` and `!⊤ ≅ I`) -/

/-- Additive (Cartesian) products `&` and terminal `⊤` inside the linear category `ℒ` of an
`LNLModel`. -/
structure HasCartesianProductsL (M : LNLModel.{u, v}) : Type (max u v) where
  -- Terminal object `⊤` in `ℒ`.
  topL : M.LObj
  toTopL : (A : M.LObj) → M.LHom A topL
  toTopL_uniq : ∀ {A : M.LObj} (f : M.LHom A topL), f = toTopL A
  -- Additive product `A & B` in `ℒ`.
  withL : M.LObj → M.LObj → M.LObj
  fstWithL : {A B : M.LObj} → M.LHom (withL A B) A
  sndWithL : {A B : M.LObj} → M.LHom (withL A B) B
  pairWithL : {C A B : M.LObj} → M.LHom C A → M.LHom C B → M.LHom C (withL A B)
  fst_pairWithL : ∀ {C A B : M.LObj} (f : M.LHom C A) (g : M.LHom C B),
    M.lcomp fstWithL (pairWithL f g) = f
  snd_pairWithL : ∀ {C A B : M.LObj} (f : M.LHom C A) (g : M.LHom C B),
    M.lcomp sndWithL (pairWithL f g) = g
  pairWithL_eta : ∀ {C A B : M.LObj} (h : M.LHom C (withL A B)),
    pairWithL (M.lcomp fstWithL h) (M.lcomp sndWithL h) = h

/-- Forward Seely map `!(A & B) → !A ⊗ !B`. -/
def seelyFwdL (P : HasCartesianProductsL M) (A B : M.LObj) :
    M.LHom (M.bangObj (P.withL A B)) (M.tensL (M.bangObj A) (M.bangObj B)) :=
  M.lcomp (M.m2Inv (M.GObj A) (M.GObj B))
    (M.FMap (M.pairC (M.GMap P.fstWithL) (M.GMap P.sndWithL)))

/-- Backward Seely map `!A ⊗ !B → !(A & B)`. -/
def seelyBwdL (P : HasCartesianProductsL M) (A B : M.LObj) :
    M.LHom (M.tensL (M.bangObj A) (M.bangObj B)) (M.bangObj (P.withL A B)) :=
  M.lcomp
    (M.FMap (M.adjTo (P.pairWithL
      (M.lcomp (M.counitε A) (M.FMap M.fstC))
      (M.lcomp (M.counitε B) (M.FMap M.sndC)))))
    (M.m2 (M.GObj A) (M.GObj B))

/-- **Categorical Seely Isomorphism (binary):** `!(A & B) ≅ !A ⊗ !B` in every `LNLModel` whose
linear category has additive Cartesian products `A & B`. -/
theorem seelyIso_withL (P : HasCartesianProductsL M) (A B : M.LObj) :
    M.lcomp (M.seelyBwdL P A B) (M.seelyFwdL P A B) = M.lid (M.bangObj (P.withL A B)) ∧
    M.lcomp (M.seelyFwdL P A B) (M.seelyBwdL P A B) =
      M.lid (M.tensL (M.bangObj A) (M.bangObj B)) := by
  let gFwd : M.CHom (M.GObj (P.withL A B)) (M.prodC (M.GObj A) (M.GObj B)) :=
    M.pairC (M.GMap P.fstWithL) (M.GMap P.sndWithL)
  let gBwd : M.CHom (M.prodC (M.GObj A) (M.GObj B)) (M.GObj (P.withL A B)) :=
    M.adjTo (P.pairWithL
      (M.lcomp (M.counitε A) (M.FMap M.fstC))
      (M.lcomp (M.counitε B) (M.FMap M.sndC)))
  have hG1 : M.ccomp gBwd gFwd = M.cid (M.GObj (P.withL A B)) := by
    apply (M.adjEquiv (M.GObj (P.withL A B)) (P.withL A B)).symm.injective
    simp only [adjEquiv, Equiv.coe_fn_symm_mk]
    rw [M.adjFrom_nat_left, M.adj_left_inv]
    change M.lcomp (P.pairWithL (M.lcomp (M.counitε A) (M.FMap M.fstC))
        (M.lcomp (M.counitε B) (M.FMap M.sndC))) (M.FMap gFwd) =
      M.counitε (P.withL A B)
    rw [← P.pairWithL_eta (M.lcomp (P.pairWithL _ _) (M.FMap gFwd))]
    rw [← M.lcomp_assoc, P.fst_pairWithL, ← M.lcomp_assoc, P.snd_pairWithL]
    rw [M.lcomp_assoc, ← M.FMap_comp, M.fstC_pairC, M.counitε_nat P.fstWithL]
    rw [M.lcomp_assoc, ← M.FMap_comp, M.sndC_pairC, M.counitε_nat P.sndWithL]
    exact P.pairWithL_eta (M.counitε (P.withL A B))
  have hG2 : M.ccomp gFwd gBwd = M.cid (M.prodC (M.GObj A) (M.GObj B)) := by
    rw [← M.pairC_eta (M.ccomp gFwd gBwd)]
    have hfst : M.ccomp M.fstC (M.ccomp gFwd gBwd) = M.fstC := by
      rw [← M.ccomp_assoc, M.fstC_pairC]
      unfold gBwd
      rw [← M.adjTo_nat_right, P.fst_pairWithL, M.adjTo_nat_left]
      have hε : M.adjTo (M.counitε A) = M.cid (M.GObj A) := M.adj_right_inv _
      rw [hε, M.cid_comp]
    have hsnd : M.ccomp M.sndC (M.ccomp gFwd gBwd) = M.sndC := by
      rw [← M.ccomp_assoc, M.sndC_pairC]
      unfold gBwd
      rw [← M.adjTo_nat_right, P.snd_pairWithL, M.adjTo_nat_left]
      have hε : M.adjTo (M.counitε B) = M.cid (M.GObj B) := M.adj_right_inv _
      rw [hε, M.cid_comp]
    rw [hfst, hsnd]
    simpa [M.ccomp_id] using M.pairC_eta (M.cid (M.prodC (M.GObj A) (M.GObj B)))
  constructor
  · unfold seelyBwdL seelyFwdL
    calc
      M.lcomp (M.lcomp (M.FMap gBwd) (M.m2 (M.GObj A) (M.GObj B)))
          (M.lcomp (M.m2Inv (M.GObj A) (M.GObj B)) (M.FMap gFwd))
          = M.lcomp (M.FMap gBwd)
              (M.lcomp (M.lcomp (M.m2 (M.GObj A) (M.GObj B)) (M.m2Inv (M.GObj A) (M.GObj B)))
                (M.FMap gFwd)) := by
            simp only [M.lcomp_assoc]
      _ = M.lid (M.FObj (M.GObj (P.withL A B))) := by
            rw [M.m2_inv_r, M.lid_comp, ← M.FMap_comp, hG1, M.FMap_id]
  · unfold seelyBwdL seelyFwdL
    calc
      M.lcomp (M.lcomp (M.m2Inv (M.GObj A) (M.GObj B)) (M.FMap gFwd))
          (M.lcomp (M.FMap gBwd) (M.m2 (M.GObj A) (M.GObj B)))
          = M.lcomp (M.m2Inv (M.GObj A) (M.GObj B))
              (M.lcomp (M.FMap (M.ccomp gFwd gBwd)) (M.m2 (M.GObj A) (M.GObj B))) := by
            rw [M.FMap_comp]; simp only [M.lcomp_assoc]
      _ = M.lid (M.tensL (M.FObj (M.GObj A)) (M.FObj (M.GObj B))) := by
            rw [hG2, M.FMap_id, M.lid_comp, M.m2_inv_l]

/-- **Categorical Seely Isomorphism (unit):** `!⊤ ≅ I` via `weakBang ⊤` and `I → F(1) → F(G ⊤)`. -/
theorem seelyIso_topL (P : HasCartesianProductsL M) :
    let fwd : M.LHom (M.bangObj P.topL) M.unitL := M.weakBang P.topL
    let bwd : M.LHom M.unitL (M.bangObj P.topL) :=
      M.lcomp (M.FMap (M.adjTo (P.toTopL (M.FObj M.unitC)))) M.m0
    M.lcomp bwd fwd = M.lid (M.bangObj P.topL) ∧
    M.lcomp fwd bwd = M.lid M.unitL := by
  intro fwd bwd
  have hG1 : M.ccomp (M.adjTo (P.toTopL (M.FObj M.unitC))) (M.bangC (M.GObj P.topL)) =
      M.cid (M.GObj P.topL) := by
    apply (M.adjEquiv (M.GObj P.topL) P.topL).symm.injective
    simp only [adjEquiv, Equiv.coe_fn_symm_mk]
    rw [M.adjFrom_nat_left, M.adj_left_inv]
    rw [P.toTopL_uniq (M.lcomp (P.toTopL (M.FObj M.unitC)) (M.FMap (M.bangC (M.GObj P.topL)))),
      P.toTopL_uniq (M.adjFrom (M.cid (M.GObj P.topL)))]
  have hG2 : M.ccomp (M.bangC (M.GObj P.topL)) (M.adjTo (P.toTopL (M.FObj M.unitC))) =
      M.cid M.unitC := by
    rw [M.bangC_uniq (M.ccomp (M.bangC (M.GObj P.topL)) (M.adjTo (P.toTopL (M.FObj M.unitC)))),
      M.bangC_uniq (M.cid M.unitC)]
  constructor
  · change M.lcomp (M.lcomp (M.FMap (M.adjTo (P.toTopL (M.FObj M.unitC)))) M.m0)
        (M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj P.topL)))) = M.lid (M.FObj (M.GObj P.topL))
    calc
      M.lcomp (M.lcomp (M.FMap (M.adjTo (P.toTopL (M.FObj M.unitC)))) M.m0)
          (M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj P.topL))))
          = M.lcomp (M.FMap (M.adjTo (P.toTopL (M.FObj M.unitC))))
              (M.lcomp (M.lcomp M.m0 M.m0Inv) (M.FMap (M.bangC (M.GObj P.topL)))) := by
            simp only [M.lcomp_assoc]
      _ = M.lid (M.FObj (M.GObj P.topL)) := by
            rw [M.m0_inv_r, M.lid_comp, ← M.FMap_comp, hG1, M.FMap_id]
  · change M.lcomp (M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj P.topL))))
        (M.lcomp (M.FMap (M.adjTo (P.toTopL (M.FObj M.unitC)))) M.m0) = M.lid M.unitL
    calc
      M.lcomp (M.lcomp M.m0Inv (M.FMap (M.bangC (M.GObj P.topL))))
          (M.lcomp (M.FMap (M.adjTo (P.toTopL (M.FObj M.unitC)))) M.m0)
          = M.lcomp M.m0Inv
              (M.lcomp (M.FMap (M.ccomp (M.bangC (M.GObj P.topL))
                (M.adjTo (P.toTopL (M.FObj M.unitC))))) M.m0) := by
            rw [M.FMap_comp]; simp only [M.lcomp_assoc]
      _ = M.lid M.unitL := by
            rw [hG2, M.FMap_id, M.lid_comp, M.m0_inv_l]

/-! ## Section 3: Soundness of `LNL` Denotational Semantics in Every `LNLModel` -/

mutual
  /-- Interpret an intuitionistic type `ITy` as an object of `𝒞`. -/
  def interpITy (envI : Nat → M.CObj) (envL : Nat → M.LObj) : ITy → M.CObj
    | ITy.atomI n => envI n
    | ITy.unitI => M.unitC
    | ITy.prodI X Y => M.prodC (interpITy envI envL X) (interpITy envI envL Y)
    | ITy.arrI X Y => M.arrC (interpITy envI envL X) (interpITy envI envL Y)
    | ITy.G A => M.GObj (interpLTy envI envL A)

  /-- Interpret a linear type `LTy` as an object of `ℒ`. -/
  def interpLTy (envI : Nat → M.CObj) (envL : Nat → M.LObj) : LTy → M.LObj
    | LTy.atomL n => envL n
    | LTy.unitL => M.unitL
    | LTy.tens A B => M.tensL (interpLTy envI envL A) (interpLTy envI envL B)
    | LTy.lolli A B => M.lolliL (interpLTy envI envL A) (interpLTy envI envL B)
    | LTy.F X => M.FObj (interpITy envI envL X)
end

/-- Interpret an intuitionistic context `Θ` as a right-nested Cartesian product in `𝒞`. -/
def interpICtx (envI : Nat → M.CObj) (envL : Nat → M.LObj) : ICtx → M.CObj
  | [] => M.unitC
  | X :: Θ => M.prodC (M.interpITy envI envL X) (interpICtx envI envL Θ)

/-- Interpret a usage-tracked linear context `Δ` in `ℒ`, skipping `none` slots definitionally. -/
def interpLCtx (envI : Nat → M.CObj) (envL : Nat → M.LObj) : LCtx → M.LObj
  | [] => M.unitL
  | none :: Δ => interpLCtx envI envL Δ
  | some A :: Δ => M.tensL (M.interpLTy envI envL A) (interpLCtx envI envL Δ)

/-- Every `EmptyLin Δ` interprets strictly to the tensor unit `I`. -/
theorem interpLCtx_of_emptyLin (envI : Nat → M.CObj) (envL : Nat → M.LObj)
    {Δ : LCtx} (he : EmptyLin Δ) : M.interpLCtx envI envL Δ = M.unitL := by
  induction he with
  | nil => rfl
  | cons _ ih => exact ih

/-- Projection from `⟦Θ⟧` to `⟦X⟧` witnessing `Θ[i]? = some X`. -/
def interpICtxProj (envI : Nat → M.CObj) (envL : Nat → M.LObj) :
    ∀ {Θ : ICtx} {i : Nat} {X : ITy}, Θ[i]? = some X →
      M.CHom (M.interpICtx envI envL Θ) (M.interpITy envI envL X)
  | [], _, _, hi => False.elim (by simp at hi)
  | Y :: _, 0, X, hi => by
      have h : Y = X := by simpa using hi
      subst h
      exact M.fstC
  | _ :: Θ, i + 1, X, hi =>
      M.ccomp (interpICtxProj envI envL (Θ := Θ) (i := i) (by simpa using hi)) M.sndC

/-- Interpretation of `SingletonLin Δ k A` as an isomorphism `⟦Δ⟧ →_ℒ ⟦A⟧`. -/
def interpSingleton (envI : Nat → M.CObj) (envL : Nat → M.LObj) :
    ∀ {Δ : LCtx} {k : Nat} {A : LTy}, SingletonLin Δ k A →
      M.LHom (M.interpLCtx envI envL Δ) (M.interpLTy envI envL A)
  | [], _, _, hs => False.elim (by cases hs)
  | none :: Δ, 0, _, hs => False.elim (by cases hs)
  | none :: Δ, k + 1, A, hs =>
      interpSingleton envI envL (Δ := Δ) (k := k) (A := A) (by cases hs; assumption)
  | some B :: Δ, 0, A, hs => by
      have hBA : B = A := by cases hs; rfl
      have he : EmptyLin Δ := by cases hs; assumption
      subst hBA
      simp only [interpLCtx, M.interpLCtx_of_emptyLin envI envL he]
      exact M.rightUnitorL (M.interpLTy envI envL B)
  | some _ :: _, _ + 1, _, hs => False.elim (by cases hs)

/-- Swap the middle two factors `(A ⊗ B) ⊗ (C ⊗ D) → (A ⊗ C) ⊗ (B ⊗ D)` in `ℒ`. -/
def middleFourL (A B C D : M.LObj) :
    M.LHom (M.tensL (M.tensL A B) (M.tensL C D)) (M.tensL (M.tensL A C) (M.tensL B D)) :=
  M.lcomp (M.assocInvL A C (M.tensL B D))
    (M.lcomp (M.tensHom (M.lid A)
      (M.lcomp (M.assocL C B D)
        (M.lcomp (M.tensHom (M.braidL B C) (M.lid D)) (M.assocInvL B C D))))
      (M.assocL A B (M.tensL C D)))

/-- Constructive interpretation of exact disjoint context splitting `Split Δ Δ₁ Δ₂` as a linear
distribution morphism `⟦Δ⟧ →_ℒ ⟦Δ₁⟧ ⊗ ⟦Δ₂⟧`. -/
def interpSplit (envI : Nat → M.CObj) (envL : Nat → M.LObj) :
    ∀ {Δ Δ₁ Δ₂ : LCtx}, Split Δ Δ₁ Δ₂ →
      M.LHom (M.interpLCtx envI envL Δ)
        (M.tensL (M.interpLCtx envI envL Δ₁) (M.interpLCtx envI envL Δ₂))
  | [], [], [], _ => M.leftUnitorInvL M.unitL
  | none :: Δ, none :: Δ₁, none :: Δ₂, hs =>
      interpSplit envI envL (Δ := Δ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) (by cases hs; assumption)
  | some A :: Δ, some A' :: Δ₁, none :: Δ₂, hs => by
      have hA : A = A' := by cases hs; rfl
      have hs' : Split Δ Δ₁ Δ₂ := by cases hs; assumption
      subst hA
      exact M.lcomp (M.assocInvL (M.interpLTy envI envL A)
          (M.interpLCtx envI envL Δ₁) (M.interpLCtx envI envL Δ₂))
        (M.tensHom (M.lid (M.interpLTy envI envL A)) (interpSplit envI envL hs'))
  | some A :: Δ, none :: Δ₁, some A' :: Δ₂, hs => by
      have hA : A = A' := by cases hs; rfl
      have hs' : Split Δ Δ₁ Δ₂ := by cases hs; assumption
      subst hA
      exact M.lcomp (M.assocL (M.interpLCtx envI envL Δ₁)
          (M.interpLTy envI envL A) (M.interpLCtx envI envL Δ₂))
        (M.lcomp (M.tensHom (M.braidL (M.interpLTy envI envL A)
            (M.interpLCtx envI envL Δ₁)) (M.lid (M.interpLCtx envI envL Δ₂)))
          (M.lcomp (M.assocInvL (M.interpLTy envI envL A)
              (M.interpLCtx envI envL Δ₁) (M.interpLCtx envI envL Δ₂))
            (M.tensHom (M.lid (M.interpLTy envI envL A)) (interpSplit envI envL hs'))))
  | [], _ :: _, _, hs => False.elim (by cases hs)
  | [], [], _ :: _, hs => False.elim (by cases hs)
  | _ :: _, [], _, hs => False.elim (by cases hs)
  | _ :: _, _ :: _, [], hs => False.elim (by cases hs)
  | none :: _, some _ :: _, _ :: _, hs => False.elim (by cases hs)
  | none :: _, none :: _, some _ :: _, hs => False.elim (by cases hs)
  | some _ :: _, none :: _, none :: _, hs => False.elim (by cases hs)
  | some _ :: _, some _ :: _, some _ :: _, hs => False.elim (by cases hs)

/-- Distribution map for binary linear rules: duplicates intuitionistic `F(⟦Θ⟧)` via `F(diagC)`
and splits linear `⟦Δ⟧` via `interpSplit`. -/
def distribContext (envI : Nat → M.CObj) (envL : Nat → M.LObj)
    (Θ : ICtx) {Δ Δ₁ Δ₂ : LCtx} (hs : Split Δ Δ₁ Δ₂) :
    M.LHom (M.tensL (M.FObj (M.interpICtx envI envL Θ)) (M.interpLCtx envI envL Δ))
      (M.tensL (M.tensL (M.FObj (M.interpICtx envI envL Θ)) (M.interpLCtx envI envL Δ₁))
        (M.tensL (M.FObj (M.interpICtx envI envL Θ)) (M.interpLCtx envI envL Δ₂))) :=
  let fΘ := M.FObj (M.interpICtx envI envL Θ)
  let copyΘ : M.LHom fΘ (M.tensL fΘ fΘ) :=
    M.lcomp (M.m2Inv (M.interpICtx envI envL Θ) (M.interpICtx envI envL Θ))
      (M.FMap (M.diagC (M.interpICtx envI envL Θ)))
  M.lcomp (M.middleFourL fΘ fΘ (M.interpLCtx envI envL Δ₁) (M.interpLCtx envI envL Δ₂))
    (M.tensHom copyΘ (M.interpSplit envI envL hs))

mutual
  /-- Constructive denotational semantics of intuitionistic derivations `DerI Θ M X`
  as morphisms `⟦Θ⟧ →_𝒞 ⟦X⟧` in `M`. -/
  def interpDerI (envI : Nat → M.CObj) (envL : Nat → M.LObj) :
      ∀ {Θ : ICtx} {t : ITerm} {X : ITy}, DerI Θ t X →
        M.CHom (M.interpICtx envI envL Θ) (M.interpITy envI envL X)
    | _, _, _, DerI.ivar hi => M.interpICtxProj envI envL hi
    | _, _, _, DerI.starI => M.bangC _
    | _, _, _, DerI.pairI d₁ d₂ =>
        M.pairC (interpDerI envI envL d₁) (interpDerI envI envL d₂)
    | _, _, _, DerI.fstI d => M.ccomp M.fstC (interpDerI envI envL d)
    | _, _, _, DerI.sndI d => M.ccomp M.sndC (interpDerI envI envL d)
    | _, _, _, DerI.lamI d =>
        M.curryC (M.ccomp (interpDerI envI envL d) (M.swapC _ _))
    | _, _, _, DerI.appI d₁ d₂ =>
        M.ccomp M.evalC (M.pairC (interpDerI envI envL d₁) (interpDerI envI envL d₂))
    | _, _, _, DerI.boxG d =>
        M.adjTo (M.lcomp (interpDerL envI envL d) (M.rightUnitorInvL _))

  /-- Constructive denotational semantics of linear derivations `DerL Θ Δ E A`
  as morphisms `F(⟦Θ⟧) ⊗ ⟦Δ⟧ →_ℒ ⟦A⟧` in `M`. -/
  def interpDerL (envI : Nat → M.CObj) (envL : Nat → M.LObj) :
      ∀ {Θ : ICtx} {Δ : LCtx} {e : LTerm} {A : LTy}, DerL Θ Δ e A →
        M.LHom (M.tensL (M.FObj (M.interpICtx envI envL Θ)) (M.interpLCtx envI envL Δ))
          (M.interpLTy envI envL A)
    | Θ, _, _, _, DerL.lvar hs =>
        let discardΘ : M.LHom (M.FObj (M.interpICtx envI envL Θ)) M.unitL :=
          M.lcomp M.m0Inv (M.FMap (M.bangC (M.interpICtx envI envL Θ)))
        M.lcomp (M.leftUnitorL _)
          (M.tensHom discardΘ (M.interpSingleton envI envL hs))
    | Θ, Δ, _, _, DerL.starL he => by
        rw [M.interpLCtx_of_emptyLin envI envL he]
        exact M.lcomp M.m0Inv
          (M.lcomp (M.FMap (M.bangC (M.interpICtx envI envL Θ))) (M.rightUnitorL _))
    | Θ, _, _, _, DerL.letUnitL hs d₁ d₂ =>
        M.lcomp (M.leftUnitorL _)
          (M.lcomp (M.tensHom (interpDerL envI envL d₁) (interpDerL envI envL d₂))
            (M.distribContext envI envL Θ hs))
    | Θ, _, _, _, DerL.pairL hs d₁ d₂ =>
        M.lcomp (M.tensHom (interpDerL envI envL d₁) (interpDerL envI envL d₂))
          (M.distribContext envI envL Θ hs)
    | Θ, _, _, _, @DerL.letPairL _ _ Δ₁ Δ₂ _ _ A B _ hs d₁ d₂ =>
        let fΘ := M.FObj (M.interpICtx envI envL Θ)
        let aO := M.interpLTy envI envL A
        let bO := M.interpLTy envI envL B
        let d₂O := M.interpLCtx envI envL Δ₂
        let step1 := M.lcomp (M.tensHom (interpDerL envI envL d₁) (M.lid (M.tensL fΘ d₂O)))
          (M.distribContext envI envL Θ hs)
        let rearrange : M.LHom (M.tensL (M.tensL aO bO) (M.tensL fΘ d₂O))
            (M.tensL fΘ (M.tensL aO (M.tensL bO d₂O))) :=
          M.lcomp (M.tensHom (M.lid fΘ) (M.assocL aO bO d₂O))
            (M.lcomp (M.assocL fΘ (M.tensL aO bO) d₂O)
              (M.lcomp (M.tensHom (M.braidL (M.tensL aO bO) fΘ) (M.lid d₂O))
                (M.assocInvL (M.tensL aO bO) fΘ d₂O)))
        M.lcomp (interpDerL envI envL d₂) (M.lcomp rearrange step1)
    | Θ, Δ, _, _, @DerL.lamL _ _ A _ _ d =>
        let fΘ := M.FObj (M.interpICtx envI envL Θ)
        let aO := M.interpLTy envI envL A
        let dO := M.interpLCtx envI envL Δ
        let body : M.LHom (M.tensL (M.tensL fΘ dO) aO) _ :=
          M.lcomp (interpDerL envI envL d)
            (M.lcomp (M.tensHom (M.lid fΘ) (M.braidL dO aO)) (M.assocL fΘ dO aO))
        M.curryL body
    | Θ, _, _, _, DerL.appL hs d₁ d₂ =>
        M.lcomp M.evalL
          (M.lcomp (M.tensHom (interpDerL envI envL d₁) (interpDerL envI envL d₂))
            (M.distribContext envI envL Θ hs))
    | Θ, Δ, _, _, DerL.liftF he d => by
        rw [M.interpLCtx_of_emptyLin envI envL he]
        exact M.lcomp (M.FMap (interpDerI envI envL d)) (M.rightUnitorL _)
    | Θ, _, _, _, @DerL.letF _ _ Δ₁ Δ₂ X _ _ _ hs d₁ d₂ =>
        let fΘ := M.FObj (M.interpICtx envI envL Θ)
        let fX := M.FObj (M.interpITy envI envL X)
        let d₂O := M.interpLCtx envI envL Δ₂
        let step1 := M.lcomp (M.tensHom (interpDerL envI envL d₁) (M.lid (M.tensL fΘ d₂O)))
          (M.distribContext envI envL Θ hs)
        let pack : M.LHom (M.tensL fX (M.tensL fΘ d₂O))
            (M.tensL (M.FObj (M.prodC (M.interpITy envI envL X) (M.interpICtx envI envL Θ))) d₂O) :=
          M.lcomp (M.tensHom (M.m2 (M.interpITy envI envL X) (M.interpICtx envI envL Θ)) (M.lid d₂O))
            (M.assocInvL fX fΘ d₂O)
        M.lcomp (interpDerL envI envL d₂) (M.lcomp pack step1)
    | Θ, Δ, _, _, DerL.derelictG he d => by
        rw [M.interpLCtx_of_emptyLin envI envL he]
        exact M.lcomp (M.adjFrom (interpDerI envI envL d)) (M.rightUnitorL _)
end

/-- **Denotational Soundness of Benton's `LNL` Calculus:** every intuitionistic derivation
denotes a morphism in `𝒞` and every linear derivation denotes a morphism in `ℒ`, for every
`LNLModel` and every atomic type assignment. -/
theorem benton95_lnl_denotational_soundness (envI : Nat → M.CObj) (envL : Nat → M.LObj) :
    (∀ {Θ : ICtx} {t : ITerm} {X : ITy}, HasTypeI Θ t X →
      Nonempty (M.CHom (M.interpICtx envI envL Θ) (M.interpITy envI envL X))) ∧
    (∀ {Θ : ICtx} {Δ : LCtx} {e : LTerm} {A : LTy}, HasTypeL Θ Δ e A →
      Nonempty (M.LHom (M.tensL (M.FObj (M.interpICtx envI envL Θ)) (M.interpLCtx envI envL Δ))
        (M.interpLTy envI envL A))) :=
  ⟨fun h => h.elim fun d => ⟨M.interpDerI envI envL d⟩,
   fun h => h.elim fun d => ⟨M.interpDerL envI envL d⟩⟩

end LNLModel

/-! ## Section 4: Concrete Model 1 — Set / Relational LNL Model (`relLNLModel`) -/

/-- Binary relation morphisms `A → B → Prop` for the symmetric monoidal closed category `Rel`. -/
abbrev RelHom (A B : Type) : Type := A → B → Prop

/-- Concrete LNL model `Set ⇄ Rel`: `𝒞 = Type`, `ℒ = Rel` (sets and binary relations with
tensor `×` and internal hom `A ⊸ B := A × B`), `F = graph`, and `G(A) = A → Prop` (powerset). -/
def relLNLModel : LNLModel.{1, 0} where
  CObj := Type
  CHom X Y := X → Y
  cid _ := id
  ccomp g f := fun x => g (f x)
  cid_comp _ := rfl
  ccomp_id _ := rfl
  ccomp_assoc _ _ _ := rfl
  unitC := PUnit
  bangC _ _ := PUnit.unit
  bangC_uniq _ := rfl
  prodC X Y := X × Y
  fstC := Prod.fst
  sndC := Prod.snd
  pairC f g := fun z => (f z, g z)
  fstC_pairC _ _ := rfl
  sndC_pairC _ _ := rfl
  pairC_eta _ := rfl
  arrC X Y := X → Y
  evalC p := p.1 p.2
  curryC f := fun z x => f (z, x)
  arrC_beta _ := rfl
  arrC_eta _ := rfl
  LObj := Type
  LHom := RelHom
  lid _ a b := a = b
  lcomp g f a c := ∃ b, f a b ∧ g b c
  lid_comp f := by funext a b; exact propext ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨b, h, rfl⟩⟩
  lcomp_id f := by funext a b; exact propext ⟨fun ⟨_, he, h⟩ => he ▸ h, fun h => ⟨a, rfl, h⟩⟩
  lcomp_assoc h g f := by
    funext a d; apply propext; constructor
    · rintro ⟨b, hf, c, hg, hh⟩; exact ⟨c, ⟨b, hf, hg⟩, hh⟩
    · rintro ⟨c, ⟨b, hf, hg⟩, hh⟩; exact ⟨b, hf, c, hg, hh⟩
  unitL := PUnit
  tensL A B := A × B
  tensHom f g p q := f p.1 q.1 ∧ g p.2 q.2
  tensHom_id A B := by
    funext p q
    exact propext ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  tensHom_comp f₂ f₁ g₂ g₁ := by
    funext p r
    exact propext
      ⟨fun ⟨q, ⟨hf₁, hg₁⟩, ⟨hf₂, hg₂⟩⟩ => ⟨⟨q.1, hf₁, hf₂⟩, ⟨q.2, hg₁, hg₂⟩⟩,
       fun ⟨⟨b, hf₁, hf₂⟩, ⟨d, hg₁, hg₂⟩⟩ => ⟨(b, d), ⟨hf₁, hg₁⟩, ⟨hf₂, hg₂⟩⟩⟩
  assocL _ _ _ p q := p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2
  assocInvL _ _ _ p q := p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2
  assocL_inv_l _ _ _ := by
    funext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; apply propext; simp [and_assoc]
  assocL_inv_r _ _ _ := by
    funext ⟨a, b, c⟩ ⟨a', b', c'⟩; apply propext; simp; grind
  assocL_nat f g h := by
    funext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩; apply propext; simp; grind
  leftUnitorL _ p q := p.2 = q
  leftUnitorInvL _ p q := p = q.2
  leftUnitorL_inv_l _ := by
    funext ⟨⟨⟩, a⟩ ⟨⟨⟩, a'⟩; apply propext; simp
  leftUnitorL_inv_r _ := by
    funext a a'; apply propext; simp
  leftUnitorL_nat f := by
    funext ⟨⟨⟩, a⟩ b; apply propext; simp
  rightUnitorL _ p q := p.1 = q
  rightUnitorInvL _ p q := p = q.1
  rightUnitorL_inv_l _ := by
    funext ⟨a, ⟨⟩⟩ ⟨a', ⟨⟩⟩; apply propext; simp
  rightUnitorL_inv_r _ := by
    funext a a'; apply propext; simp
  rightUnitorL_nat f := by
    funext ⟨a, ⟨⟩⟩ b; apply propext; simp
  braidL _ _ p q := p.1 = q.2 ∧ p.2 = q.1
  braidL_inv _ _ := by
    funext ⟨a, b⟩ ⟨a', b'⟩; apply propext; simp
  braidL_nat f g := by
    funext ⟨a, b⟩ ⟨b', a'⟩; apply propext; simp; grind
  triangleL _ _ := by
    funext ⟨⟨a, ⟨⟩⟩, b⟩ ⟨a', b'⟩; apply propext; simp
  pentagonL _ _ _ _ := by
    funext ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨a', b', c', d'⟩; apply propext; simp; grind
  unitor_braidL _ := by
    funext ⟨a, ⟨⟩⟩ a'; apply propext; simp
  hexagonL _ _ _ := by
    funext ⟨⟨a, b⟩, c⟩ ⟨b', c', a'⟩; apply propext; simp; grind
  lolliL A B := A × B
  evalL p b := p.1.1 = p.2 ∧ p.1.2 = b
  curryL f c ab := f (c, ab.1) ab.2
  lolliL_beta f := by
    funext ⟨c, a⟩ b; apply propext; simp; grind
  lolliL_eta g := by
    funext c ⟨a, b⟩; apply propext; simp; grind
  FObj X := X
  FMap f x y := f x = y
  FMap_id _ := rfl
  FMap_comp g f := by
    funext x z
    exact propext ⟨fun h => ⟨f x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  GObj A := A → Prop
  GMap r S b := ∃ a, S a ∧ r a b
  GMap_id _ := by
    funext S a
    exact propext ⟨fun ⟨_, hS, rfl⟩ => hS, fun hS => ⟨a, hS, rfl⟩⟩
  GMap_comp g f := by
    funext S c
    exact propext
      ⟨fun ⟨a, hS, b, hf, hg⟩ => ⟨b, ⟨a, hS, hf⟩, hg⟩,
       fun ⟨b, ⟨a, hS, hf⟩, hg⟩ => ⟨a, hS, b, hf, hg⟩⟩
  m0 a b := a = b
  m0Inv a b := a = b
  m0_inv_l := by funext ⟨⟩ ⟨⟩; apply propext; simp
  m0_inv_r := by funext ⟨⟩ ⟨⟩; apply propext; simp
  m2 _ _ p q := p = q
  m2Inv _ _ p q := p = q
  m2_inv_l _ _ := by funext p q; apply propext; simp
  m2_inv_r _ _ := by funext p q; apply propext; simp
  m2_nat f g := by funext ⟨x, y⟩ ⟨x', y'⟩; apply propext; simp
  m_leftUnit _ := by funext ⟨⟨⟩, x⟩ x'; apply propext; simp
  m_rightUnit _ := by funext ⟨x, ⟨⟩⟩ x'; apply propext; simp
  m_assoc _ _ _ := by funext ⟨⟨x, y⟩, z⟩ ⟨x', y', z'⟩; apply propext; simp; grind
  m_symm _ _ := by funext ⟨x, y⟩ ⟨y', x'⟩; apply propext; simp; grind
  adjTo r := r
  adjFrom g := g
  adj_left_inv _ := rfl
  adj_right_inv _ := rfl
  adjTo_nat_left f h := by funext x a; apply propext; simp
  adjTo_nat_right _ _ := rfl

/-- `relLNLModel` is strictly non-Cartesian: the tensor unit `I = PUnit` is NOT terminal in `Rel`,
witnessed by two distinct morphisms `Bool →_Rel I` (empty relation vs. total relation). -/
theorem relLNLModel_unitL_not_terminal :
    ∃ f g : relLNLModel.LHom Bool relLNLModel.unitL, f ≠ g := by
  refine ⟨fun _ _ => False, fun _ _ => True, ?_⟩
  intro h
  have h1 : False = True := congrFun (congrFun h true) PUnit.unit
  exact h1 ▸ trivial

/-- `relLNLModel` is strictly non-Cartesian: `tensL` is NOT a Cartesian product in `Rel`, since
`Empty ⊗ PUnit = Empty` admits only 1 morphism from `PUnit`, whereas `Hom(PUnit, Empty) ×
Hom(PUnit, PUnit)` has 2 distinct pairs. -/
theorem relLNLModel_tensL_not_cartesian :
    ¬ ∃ (snd : relLNLModel.LHom (relLNLModel.tensL Empty PUnit) PUnit)
        (pair : ∀ {C : Type}, relLNLModel.LHom C Empty → relLNLModel.LHom C PUnit →
          relLNLModel.LHom C (relLNLModel.tensL Empty PUnit)),
        (∀ {C : Type} (f : relLNLModel.LHom C Empty) (g : relLNLModel.LHom C PUnit),
          relLNLModel.lcomp snd (pair f g) = g) := by
  rintro ⟨snd, pair, hsnd⟩
  let f₀ : relLNLModel.LHom PUnit Empty := fun _ e => e.elim
  let g₁ : relLNLModel.LHom PUnit PUnit := fun _ _ => False
  let g₂ : relLNLModel.LHom PUnit PUnit := fun _ _ => True
  have hp : pair f₀ g₁ = pair f₀ g₂ := by
    funext _ ⟨e, _⟩; exact e.elim
  have h1 := hsnd f₀ g₁
  have h2 := hsnd f₀ g₂
  rw [hp] at h1
  have h12 : g₁ = g₂ := h1.symm.trans h2
  have hft : False = True := congrFun (congrFun h12 PUnit.unit) PUnit.unit
  exact hft ▸ trivial

/-- In `relLNLModel`, `Bool ⊗ Bool ≇ Bool` (no bijection `(Bool × Bool) ≃ Bool`). -/
theorem relLNLModel_bool_tens_not_equiv :
    ¬ Nonempty ((relLNLModel.tensL Bool Bool) ≃ Bool) := by
  rintro ⟨e⟩
  change (Bool × Bool) ≃ Bool at e
  cases h1 : e (false, false) <;> cases h2 : e (false, true) <;> cases h3 : e (true, false)
  · have := e.injective (h1.trans h2.symm); cases this
  · have := e.injective (h1.trans h2.symm); cases this
  · have := e.injective (h1.trans h3.symm); cases this
  · have := e.injective (h2.trans h3.symm); cases this
  · have := e.injective (h2.trans h3.symm); cases this
  · have := e.injective (h1.trans h3.symm); cases this
  · have := e.injective (h1.trans h2.symm); cases this
  · have := e.injective (h1.trans h2.symm); cases this

/-- Additive Cartesian products (`A & B := A ⊕ B`, `⊤ := Empty`) in `relLNLModel`, yielding the
concrete Seely isomorphisms `!(A ⊕ B) ≅ !A ⊗ !B` and `!Empty ≅ I`. -/
def relHasCartesianProductsL : LNLModel.HasCartesianProductsL relLNLModel where
  topL := Empty
  toTopL _ _ e := e.elim
  toTopL_uniq f := by funext _ e; exact e.elim
  withL A B := Sum A B
  fstWithL s a := s = Sum.inl a
  sndWithL s b := s = Sum.inr b
  pairWithL f g c s := match s with | Sum.inl a => f c a | Sum.inr b => g c b
  fst_pairWithL f g := by
    funext c a
    exact propext
      ⟨fun ⟨s, hp, hs⟩ => by subst hs; exact hp,
       fun hf => ⟨Sum.inl a, hf, rfl⟩⟩
  snd_pairWithL f g := by
    funext c b
    exact propext
      ⟨fun ⟨s, hp, hs⟩ => by subst hs; exact hp,
       fun hg => ⟨Sum.inr b, hg, rfl⟩⟩
  pairWithL_eta h := by
    funext c s
    cases s with
    | inl a =>
        exact propext ⟨fun ⟨s', hh, hs⟩ => by subst hs; exact hh, fun hh => ⟨Sum.inl a, hh, rfl⟩⟩
    | inr b =>
        exact propext ⟨fun ⟨s', hh, hs⟩ => by subst hs; exact hh, fun hh => ⟨Sum.inr b, hh, rfl⟩⟩

/-- Concrete Seely isomorphism in `relLNLModel`: `!(A ⊕ B) ≅ !A ⊗ !B`. -/
theorem relLNLModel_seely_isomorphisms (A B : Type) :
    (relLNLModel.lcomp (relLNLModel.seelyBwdL relHasCartesianProductsL A B)
        (relLNLModel.seelyFwdL relHasCartesianProductsL A B) =
      relLNLModel.lid (relLNLModel.bangObj (Sum A B))) ∧
    (relLNLModel.lcomp (relLNLModel.seelyFwdL relHasCartesianProductsL A B)
        (relLNLModel.seelyBwdL relHasCartesianProductsL A B) =
      relLNLModel.lid (relLNLModel.tensL (relLNLModel.bangObj A) (relLNLModel.bangObj B))) :=
  relLNLModel.seelyIso_withL relHasCartesianProductsL A B

/-! ## Section 5: `LNL` `β-η` Equational Theory (`EqvI`, `EqvL`) & Term Model (`termLNLModel`) -/

mutual
  /-- Intuitionistic substitutions agreeing on all in-bounds variables yield identical results
  on any well-typed intuitionistic term. -/
  theorem isubstI_eq_of_derI :
      ∀ {Θ : ICtx} {M : ITerm} {X : ITy}, DerI Θ M X →
        ∀ (σ₁ σ₂ : Nat → ITerm), (∀ i < Θ.length, σ₁ i = σ₂ i) →
          isubstI σ₁ M = isubstI σ₂ M
    | Θ, _, _, DerI.ivar (i := i) hi, σ₁, σ₂, h => by
        have hlt : i < Θ.length := by
          by_contra hge
          have hnone : Θ[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
          rw [hnone] at hi; cases hi
        exact h i hlt
    | _, _, _, DerI.starI, _, _, _ => rfl
    | _, _, _, DerI.pairI d₁ d₂, σ₁, σ₂, h => by
        simp [isubstI, isubstI_eq_of_derI d₁ σ₁ σ₂ h, isubstI_eq_of_derI d₂ σ₁ σ₂ h]
    | _, _, _, DerI.fstI d, σ₁, σ₂, h => by simp [isubstI, isubstI_eq_of_derI d σ₁ σ₂ h]
    | _, _, _, DerI.sndI d, σ₁, σ₂, h => by simp [isubstI, isubstI_eq_of_derI d σ₁ σ₂ h]
    | _, _, _, DerI.lamI d, σ₁, σ₂, h => by
        simp only [isubstI]
        congr 1
        apply isubstI_eq_of_derI d
        intro i hi
        cases i with
        | zero => rfl
        | succ i =>
            simp only [liftISub]
            exact congrArg (ishiftI 0) (h i (by simp at hi; omega))
    | _, _, _, DerI.appI d₁ d₂, σ₁, σ₂, h => by
        simp [isubstI, isubstI_eq_of_derI d₁ σ₁ σ₂ h, isubstI_eq_of_derI d₂ σ₁ σ₂ h]
    | _, _, _, DerI.boxG d, σ₁, σ₂, h => by simp [isubstI, isubstL_eq_of_derL d σ₁ σ₂ h]

  /-- Intuitionistic substitutions agreeing on all in-bounds variables yield identical results
  on any well-typed linear term. -/
  theorem isubstL_eq_of_derL :
      ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy}, DerL Θ Δ E A →
        ∀ (σ₁ σ₂ : Nat → ITerm), (∀ i < Θ.length, σ₁ i = σ₂ i) →
          isubstL σ₁ E = isubstL σ₂ E
    | _, _, _, _, DerL.lvar _, _, _, _ => rfl
    | _, _, _, _, DerL.starL _, _, _, _ => rfl
    | _, _, _, _, DerL.letUnitL _ d₁ d₂, σ₁, σ₂, h => by
        simp [isubstL, isubstL_eq_of_derL d₁ σ₁ σ₂ h, isubstL_eq_of_derL d₂ σ₁ σ₂ h]
    | _, _, _, _, DerL.pairL _ d₁ d₂, σ₁, σ₂, h => by
        simp [isubstL, isubstL_eq_of_derL d₁ σ₁ σ₂ h, isubstL_eq_of_derL d₂ σ₁ σ₂ h]
    | _, _, _, _, DerL.letPairL _ d₁ d₂, σ₁, σ₂, h => by
        simp [isubstL, isubstL_eq_of_derL d₁ σ₁ σ₂ h, isubstL_eq_of_derL d₂ σ₁ σ₂ h]
    | _, _, _, _, DerL.lamL d, σ₁, σ₂, h => by simp [isubstL, isubstL_eq_of_derL d σ₁ σ₂ h]
    | _, _, _, _, DerL.appL _ d₁ d₂, σ₁, σ₂, h => by
        simp [isubstL, isubstL_eq_of_derL d₁ σ₁ σ₂ h, isubstL_eq_of_derL d₂ σ₁ σ₂ h]
    | _, _, _, _, DerL.liftF _ d, σ₁, σ₂, h => by simp [isubstL, isubstI_eq_of_derI d σ₁ σ₂ h]
    | _, _, _, _, DerL.letF _ d₁ d₂, σ₁, σ₂, h => by
        simp only [isubstL]
        rw [isubstL_eq_of_derL d₁ σ₁ σ₂ h]
        congr 1
        apply isubstL_eq_of_derL d₂
        intro i hi
        cases i with
        | zero => rfl
        | succ i =>
            simp only [liftISub]
            exact congrArg (ishiftI 0) (h i (by simp at hi; omega))
    | _, _, _, _, DerL.derelictG _ d, σ₁, σ₂, h => by simp [isubstL, isubstI_eq_of_derI d σ₁ σ₂ h]
end

/-- For a single-variable intuitionistic term `[X] ⊢_I M : Y`, `substI0 (ivar 0) M = M`. -/
theorem substI0_ivar0_of_hasTypeI {X Y : ITy} {M : ITerm} (h : HasTypeI [X] M Y) :
    substI0 (ITerm.ivar 0) M = M :=
  h.elim fun d => by
    rw [substI0]
    calc
      isubstI (consISub (ITerm.ivar 0)) M = isubstI ITerm.ivar M := by
        apply isubstI_eq_of_derI d
        intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; rfl
      _ = M := isubstI_ivar M

/-- Associativity of single-variable intuitionistic substitution (`substI0`). -/
theorem substI0_assoc_of_hasTypeI {Z W : ITy} {M N P : ITerm} (hP : HasTypeI [Z] P W) :
    substI0 (substI0 M N) P = substI0 M (substI0 N P) :=
  hP.elim fun dP => by
    simp only [substI0]
    rw [isubstI_comp]
    apply isubstI_eq_of_derI dP
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl

/-- Intuitionistic renaming `irenameL ρ` is the identity on any term typed with empty `Θ = []`. -/
theorem irenameL_of_emptyI {Δ : LCtx} {E : LTerm} {A : LTy} (d : DerL [] Δ E A)
    (ρ : Nat → Nat) : irenameL ρ E = E := by
  have h1 : irenameL ρ E = isubstL (fun i => ITerm.ivar (ρ i)) E := by
    have := isubstL_irenameL ITerm.ivar ρ E
    rw [isubstL_ivar] at this
    exact this
  rw [h1]
  calc
    isubstL (fun i => ITerm.ivar (ρ i)) E = isubstL ITerm.ivar E := by
      apply isubstL_eq_of_derL d
      intro i hi; simp at hi
    _ = E := isubstL_ivar E

/-- Intuitionistic substitution `isubstL σ` is the identity on any term typed with empty `Θ = []`. -/
theorem isubstL_of_emptyI {Δ : LCtx} {E : LTerm} {A : LTy} (d : DerL [] Δ E A)
    (σ : Nat → ITerm) : isubstL σ E = E := by
  calc
    isubstL σ E = isubstL ITerm.ivar E := by
      apply isubstL_eq_of_derL d
      intro i hi; simp at hi
    _ = E := isubstL_ivar E

/-- Associativity of single-slot linear substitution when `Δ.length ≤ k + 1`. -/
theorem substL_assoc_of_derL : ∀ {Θ : ICtx} {Δ : LCtx} {h : LTerm} {D : LTy},
    DerL Θ Δ h D → ∀ {k : Nat} (f g : LTerm), Δ.length ≤ k + 1 →
      substL k (substL k f g) h = substL k f (substL k g h)
  | _, _, _, _, DerL.lvar (k := j) hs, k, f, g, hk => by
      have hle : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (singletonLin_lt_length hs) hk)
      simp only [substL]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j == k) = false := beq_false_of_ne hjk
        have hlt : j < k := Nat.lt_of_le_of_ne hle hjk
        simp [substL, hne, hlt]
  | _, _, _, _, DerL.starL _, _, _, _, _ => rfl
  | _, _, _, _, DerL.letUnitL hs d₁ d₂, k, f, g, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp [substL, substL_assoc_of_derL d₁ f g (h₁ ▸ hk), substL_assoc_of_derL d₂ f g (h₂ ▸ hk)]
  | _, _, _, _, DerL.pairL hs d₁ d₂, k, f, g, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp [substL, substL_assoc_of_derL d₁ f g (h₁ ▸ hk), substL_assoc_of_derL d₂ f g (h₂ ▸ hk)]
  | _, _, _, _, DerL.letPairL hs d₁ d₂, k, f, g, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp only [substL]
      rw [substL_assoc_of_derL d₁ f g (h₁ ▸ hk),
        lshift_substL_le 0 k (Nat.zero_le _), lshift_substL_le 0 (k + 1) (Nat.zero_le _),
        substL_assoc_of_derL d₂ (lshift 0 (lshift 0 f)) (lshift 0 (lshift 0 g))
          (by simp only [List.length_cons]; rw [← h₂]; omega)]
  | _, _, _, _, DerL.lamL d, k, f, g, hk => by
      simp only [substL]
      rw [lshift_substL_le 0 k (Nat.zero_le _),
        substL_assoc_of_derL d (lshift 0 f) (lshift 0 g) (by simp only [List.length_cons]; omega)]
  | _, _, _, _, DerL.appL hs d₁ d₂, k, f, g, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp [substL, substL_assoc_of_derL d₁ f g (h₁ ▸ hk), substL_assoc_of_derL d₂ f g (h₂ ▸ hk)]
  | _, _, _, _, DerL.liftF _ _, _, _, _, _ => rfl
  | _, _, _, _, DerL.letF hs d₁ d₂, k, f, g, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp only [substL, ishiftL]
      rw [substL_assoc_of_derL d₁ f g (h₁ ▸ hk), irenameL_substL,
        substL_assoc_of_derL d₂ (irenameL (shiftRen 0) f) (irenameL (shiftRen 0) g) (h₂ ▸ hk)]
  | _, _, _, _, DerL.derelictG _ _, _, _, _, _ => rfl

/-- Associativity of single-variable linear composition `substL0`. -/
theorem substL0_assoc_of_hasTypeL {C D : LTy} {f g h : LTerm} (hh : HasTypeL [] [some C] h D) :
    substL0 (substL0 f g) h = substL0 f (substL0 g h) :=
  hh.elim fun dh => substL_assoc_of_derL dh f g (by simp)

/-- Weakening a single-variable linear derivation `[] ; [some A] ⊢_L E : B` to arbitrary `Θ`
and `Δ` (padded with `none` slots after index 0). -/
def liftSingleVarL {A B : LTy} {E : LTerm} (d : DerL [] [some A] E B)
    (Θ : ICtx) (n : Nat) : DerL Θ (some A :: emptyCtx n) E B := by
  have hΘ : DerL Θ [some A] E B := by
    have hren : IRen [] Θ id := fun i X hi => by simp at hi
    simpa [irenameL_id] using renameDerL hren d
  induction n with
  | zero => exact hΘ
  | succ n ih =>
      have hsh := lshiftDerL 1 ih
      have heq : lshift 1 E = E := lshift_of_derL_ge d (by simp)
      rw [heq] at hsh
      simpa [insertNoneAt, emptyCtx, List.replicate_succ] using hsh

/-- Single-variable linear composition `cutL` for `Θ ; Δ ⊢_L E₁ : A` and `[] ; [some A] ⊢_L E₂ : B`. -/
def compSingleVarL {Θ : ICtx} {Δ : LCtx} {A B : LTy} {E₁ E₂ : LTerm}
    (d₁ : DerL Θ Δ E₁ A) (d₂ : DerL [] [some A] E₂ B) : DerL Θ Δ (substL0 E₁ E₂) B :=
  cutL (split_self_empty Δ) d₁ (liftSingleVarL d₂ Θ Δ.length)

mutual
  /-- Benton's intuitionistic `β-η` equational theory `Θ ⊢_I M₁ ≈ M₂ : X`. -/
  inductive EqvI : ICtx → ITy → ITerm → ITerm → Prop where
    | refl {Θ X M} : HasTypeI Θ M X → EqvI Θ X M M
    | symm {Θ X M N} : EqvI Θ X M N → EqvI Θ X N M
    | trans {Θ X M N P} : EqvI Θ X M N → EqvI Θ X N P → EqvI Θ X M P
    | pairI_cong {Θ X Y M₁ M₂ N₁ N₂} :
        EqvI Θ X M₁ M₂ → EqvI Θ Y N₁ N₂ →
        EqvI Θ (ITy.prodI X Y) (ITerm.pairI M₁ N₁) (ITerm.pairI M₂ N₂)
    | fstI_cong {Θ X Y M₁ M₂} :
        EqvI Θ (ITy.prodI X Y) M₁ M₂ → EqvI Θ X (ITerm.fstI M₁) (ITerm.fstI M₂)
    | sndI_cong {Θ X Y M₁ M₂} :
        EqvI Θ (ITy.prodI X Y) M₁ M₂ → EqvI Θ Y (ITerm.sndI M₁) (ITerm.sndI M₂)
    | lamI_cong {Θ X Y M₁ M₂} :
        EqvI (X :: Θ) Y M₁ M₂ → EqvI Θ (ITy.arrI X Y) (ITerm.lamI X M₁) (ITerm.lamI X M₂)
    | appI_cong {Θ X Y M₁ M₂ N₁ N₂} :
        EqvI Θ (ITy.arrI X Y) M₁ M₂ → EqvI Θ X N₁ N₂ →
        EqvI Θ Y (ITerm.appI M₁ N₁) (ITerm.appI M₂ N₂)
    | boxG_cong {Θ A E₁ E₂} :
        EqvL Θ [] A E₁ E₂ → EqvI Θ (ITy.G A) (ITerm.boxG E₁) (ITerm.boxG E₂)
    | substI0_cong {Θ X Y M₁ M₂ N₁ N₂} :
        EqvI Θ X M₁ M₂ → EqvI (X :: Θ) Y N₁ N₂ →
        EqvI Θ Y (substI0 M₁ N₁) (substI0 M₂ N₂)
    | unitI_eta {Θ M} : HasTypeI Θ M ITy.unitI → EqvI Θ ITy.unitI M ITerm.starI
    | prodI_beta₁ {Θ X Y M N} :
        HasTypeI Θ M X → HasTypeI Θ N Y → EqvI Θ X (ITerm.fstI (ITerm.pairI M N)) M
    | prodI_beta₂ {Θ X Y M N} :
        HasTypeI Θ M X → HasTypeI Θ N Y → EqvI Θ Y (ITerm.sndI (ITerm.pairI M N)) N
    | prodI_eta {Θ X Y M} :
        HasTypeI Θ M (ITy.prodI X Y) →
        EqvI Θ (ITy.prodI X Y) (ITerm.pairI (ITerm.fstI M) (ITerm.sndI M)) M
    | arrI_beta {Θ X Y M N} :
        HasTypeI (X :: Θ) M Y → HasTypeI Θ N X →
        EqvI Θ Y (ITerm.appI (ITerm.lamI X M) N) (substI0 N M)
    | arrI_eta {Θ X Y M} :
        HasTypeI Θ M (ITy.arrI X Y) →
        EqvI Θ (ITy.arrI X Y) (ITerm.lamI X (ITerm.appI (ishiftI 0 M) (ITerm.ivar 0))) M
    | G_eta {Θ A M} :
        HasTypeI Θ M (ITy.G A) → EqvI Θ (ITy.G A) (ITerm.boxG (LTerm.derelictG M)) M

  /-- Benton's linear `β-η` and commuting-conversion equational theory `Θ ; Δ ⊢_L E₁ ≈ E₂ : A`. -/
  inductive EqvL : ICtx → LCtx → LTy → LTerm → LTerm → Prop where
    | refl {Θ Δ A E} : HasTypeL Θ Δ E A → EqvL Θ Δ A E E
    | symm {Θ Δ A E₁ E₂} : EqvL Θ Δ A E₁ E₂ → EqvL Θ Δ A E₂ E₁
    | trans {Θ Δ A E₁ E₂ E₃} : EqvL Θ Δ A E₁ E₂ → EqvL Θ Δ A E₂ E₃ → EqvL Θ Δ A E₁ E₃
    | letUnitL_cong {Θ Δ Δ₁ Δ₂ C E₁ E₁' E₂ E₂'} :
        Split Δ Δ₁ Δ₂ → EqvL Θ Δ₁ LTy.unitL E₁ E₁' → EqvL Θ Δ₂ C E₂ E₂' →
        EqvL Θ Δ C (LTerm.letUnitL E₁ E₂) (LTerm.letUnitL E₁' E₂')
    | pairL_cong {Θ Δ Δ₁ Δ₂ A B E₁ E₁' E₂ E₂'} :
        Split Δ Δ₁ Δ₂ → EqvL Θ Δ₁ A E₁ E₁' → EqvL Θ Δ₂ B E₂ E₂' →
        EqvL Θ Δ (LTy.tens A B) (LTerm.pairL E₁ E₂) (LTerm.pairL E₁' E₂')
    | letPairL_cong {Θ Δ Δ₁ Δ₂ A B C E₁ E₁' E₂ E₂'} :
        Split Δ Δ₁ Δ₂ → EqvL Θ Δ₁ (LTy.tens A B) E₁ E₁' →
        EqvL Θ (some A :: some B :: Δ₂) C E₂ E₂' →
        EqvL Θ Δ C (LTerm.letPairL E₁ E₂) (LTerm.letPairL E₁' E₂')
    | lamL_cong {Θ Δ A B E₁ E₂} :
        EqvL Θ (some A :: Δ) B E₁ E₂ →
        EqvL Θ Δ (LTy.lolli A B) (LTerm.lamL A E₁) (LTerm.lamL A E₂)
    | appL_cong {Θ Δ Δ₁ Δ₂ A B E₁ E₁' E₂ E₂'} :
        Split Δ Δ₁ Δ₂ → EqvL Θ Δ₁ (LTy.lolli A B) E₁ E₁' → EqvL Θ Δ₂ A E₂ E₂' →
        EqvL Θ Δ B (LTerm.appL E₁ E₂) (LTerm.appL E₁' E₂')
    | liftF_cong {Θ Δ X M₁ M₂} :
        EmptyLin Δ → EqvI Θ X M₁ M₂ →
        EqvL Θ Δ (LTy.F X) (LTerm.liftF M₁) (LTerm.liftF M₂)
    | letF_cong {Θ Δ Δ₁ Δ₂ X C E₁ E₁' E₂ E₂'} :
        Split Δ Δ₁ Δ₂ → EqvL Θ Δ₁ (LTy.F X) E₁ E₁' → EqvL (X :: Θ) Δ₂ C E₂ E₂' →
        EqvL Θ Δ C (LTerm.letF X E₁ E₂) (LTerm.letF X E₁' E₂')
    | derelictG_cong {Θ Δ A M₁ M₂} :
        EmptyLin Δ → EqvI Θ (ITy.G A) M₁ M₂ →
        EqvL Θ Δ A (LTerm.derelictG M₁) (LTerm.derelictG M₂)
    | substIL0_cong {Θ Δ X A M₁ M₂ E₁ E₂} :
        EqvI Θ X M₁ M₂ → EqvL (X :: Θ) Δ A E₁ E₂ →
        EqvL Θ Δ A (substIL0 M₁ E₁) (substIL0 M₂ E₂)
    | substL0_cong {Θ Δ Δ₁ Δ₂ A B E₁ E₁' E₂ E₂'} :
        Split Δ Δ₁ Δ₂ → EqvL Θ Δ₁ A E₁ E₁' → EqvL Θ (some A :: Δ₂) B E₂ E₂' →
        EqvL Θ Δ B (substL0 E₁ E₂) (substL0 E₁' E₂')
    | lshift_cong {Θ Δ A E₁ E₂} (c : Nat) :
        EqvL Θ Δ A E₁ E₂ → EqvL Θ (insertNoneAt c Δ) A (lshift c E₁) (lshift c E₂)
    | unitL_beta {Θ Δ C E} :
        HasTypeL Θ Δ E C → EqvL Θ Δ C (LTerm.letUnitL LTerm.starL E) E
    | unitL_eta {Θ Δ E} :
        HasTypeL Θ Δ E LTy.unitL → EqvL Θ Δ LTy.unitL (LTerm.letUnitL E LTerm.starL) E
    | unitL_comm_subst {Θ Δ Δ₁ Δ₂ C D E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ LTy.unitL → HasTypeL Θ Δ₂ E₂ C →
        HasTypeL [] [some C] E₃ D →
        EqvL Θ Δ D (substL0 (LTerm.letUnitL E₁ E₂) E₃) (LTerm.letUnitL E₁ (substL0 E₂ E₃))
    | unitL_subst {Θ Δ Δ₁ Δ₂ C E₁ E₂} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ LTy.unitL → HasTypeL Θ (some LTy.unitL :: Δ₂) E₂ C →
        EqvL Θ Δ C (LTerm.letUnitL E₁ (substL0 LTerm.starL E₂)) (substL0 E₁ E₂)
    | tens_beta {Θ Δ Δ₁ Δ₁₁ Δ₁₂ Δ₂ A B C E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → Split Δ₁ Δ₁₁ Δ₁₂ →
        HasTypeL Θ Δ₁₁ E₁ A → HasTypeL Θ Δ₁₂ E₂ B →
        HasTypeL Θ (some A :: some B :: Δ₂) E₃ C →
        EqvL Θ Δ C (LTerm.letPairL (LTerm.pairL E₁ E₂) E₃)
          (substL0 E₁ (substL 1 (lshift 0 E₂) E₃))
    | tens_eta {Θ Δ A B E} :
        HasTypeL Θ Δ E (LTy.tens A B) →
        EqvL Θ Δ (LTy.tens A B) (LTerm.letPairL E (LTerm.pairL (LTerm.lvar 0) (LTerm.lvar 1))) E
    | tens_comm_subst {Θ Δ Δ₁ Δ₂ A B C D E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ (LTy.tens A B) →
        HasTypeL Θ (some A :: some B :: Δ₂) E₂ C → HasTypeL [] [some C] E₃ D →
        EqvL Θ Δ D (substL0 (LTerm.letPairL E₁ E₂) E₃) (LTerm.letPairL E₁ (substL0 E₂ E₃))
    | tens_comm_pair_left {Θ Δ Δ₁ Δ₁₁ Δ₁₂ Δ₂ A B C D E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → Split Δ₁ Δ₁₁ Δ₁₂ →
        HasTypeL Θ Δ₁₁ E₁ (LTy.tens A B) → HasTypeL Θ (some A :: some B :: Δ₁₂) E₂ C →
        HasTypeL Θ Δ₂ E₃ D →
        EqvL Θ Δ (LTy.tens C D) (LTerm.pairL (LTerm.letPairL E₁ E₂) E₃)
          (LTerm.letPairL E₁ (LTerm.pairL E₂ (lshift 0 (lshift 0 E₃))))
    | tens_comm_pair_right {Θ Δ Δ₁ Δ₂ Δ₂₁ Δ₂₂ A B C D E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → Split Δ₂ Δ₂₁ Δ₂₂ →
        HasTypeL Θ Δ₁ E₁ C → HasTypeL Θ Δ₂₁ E₂ (LTy.tens A B) →
        HasTypeL Θ (some A :: some B :: Δ₂₂) E₃ D →
        EqvL Θ Δ (LTy.tens C D) (LTerm.pairL E₁ (LTerm.letPairL E₂ E₃))
          (LTerm.letPairL E₂ (LTerm.pairL (lshift 0 (lshift 0 E₁)) E₃))
    | tens_comm_letPair_inner {Θ Δ Δ₁ Δ₂ Δ₂₁ Δ₂₂ A B C D F E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → Split Δ₂ Δ₂₁ Δ₂₂ →
        HasTypeL Θ Δ₁ E₁ (LTy.tens A B) → HasTypeL Θ Δ₂₁ E₂ (LTy.tens C D) →
        HasTypeL Θ (some C :: some D :: some A :: some B :: Δ₂₂) E₃ F →
        EqvL Θ Δ F
          (LTerm.letPairL E₁ (LTerm.letPairL (lshift 0 (lshift 0 E₂)) E₃))
          (LTerm.letPairL E₂ (LTerm.letPairL (lshift 0 (lshift 0 E₁))
            (lswap 1 (lswap 2 (lswap 0 (lswap 1 E₃))))))
    | tens_subst {Θ Δ Δ₁ Δ₂ A B C E₁ E₂} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ (LTy.tens A B) →
        HasTypeL Θ (some (LTy.tens A B) :: Δ₂) E₂ C →
        EqvL Θ Δ C
          (LTerm.letPairL E₁
            (substL0 (LTerm.pairL (LTerm.lvar 0) (LTerm.lvar 1)) (lshift 1 (lshift 1 E₂))))
          (substL0 E₁ E₂)
    | lolli_beta {Θ Δ Δ₁ Δ₂ A B E₁ E₂} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ (some A :: Δ₁) E₁ B → HasTypeL Θ Δ₂ E₂ A →
        EqvL Θ Δ B (LTerm.appL (LTerm.lamL A E₁) E₂) (substL0 E₂ E₁)
    | lolli_eta {Θ Δ A B E} :
        HasTypeL Θ Δ E (LTy.lolli A B) →
        EqvL Θ Δ (LTy.lolli A B) (LTerm.lamL A (LTerm.appL (lshift 0 E) (LTerm.lvar 0))) E
    | F_beta {Θ Δ X C M E} :
        HasTypeI Θ M X → HasTypeL (X :: Θ) Δ E C →
        EqvL Θ Δ C (LTerm.letF X (LTerm.liftF M) E) (substIL0 M E)
    | F_eta {Θ Δ X E} :
        HasTypeL Θ Δ E (LTy.F X) →
        EqvL Θ Δ (LTy.F X) (LTerm.letF X E (LTerm.liftF (ITerm.ivar 0))) E
    | F_comm_subst {Θ Δ Δ₁ Δ₂ X C D E₁ E₂ E₃} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ (LTy.F X) →
        HasTypeL (X :: Θ) Δ₂ E₂ C → HasTypeL [] [some C] E₃ D →
        EqvL Θ Δ D (substL0 (LTerm.letF X E₁ E₂) E₃) (LTerm.letF X E₁ (substL0 E₂ E₃))
    | F_subst {Θ Δ Δ₁ Δ₂ X C E₁ E₂} :
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ (LTy.F X) →
        HasTypeL Θ (some (LTy.F X) :: Δ₂) E₂ C →
        EqvL Θ Δ C (LTerm.letF X E₁ (substL0 (LTerm.liftF (ITerm.ivar 0)) (ishiftL 0 E₂)))
          (substL0 E₁ E₂)
    | G_beta {Θ Δ A E} :
        EmptyLin Δ → HasTypeL Θ [] E A →
        EqvL Θ Δ A (LTerm.derelictG (ITerm.boxG E)) E
end

/-- Well-typed single-variable intuitionistic term `[X] ⊢_I M : Y`. -/
abbrev TypedI (X Y : ITy) : Type := { M : ITerm // HasTypeI [X] M Y }

/-- Well-typed single-variable linear term `[] ; [some A] ⊢_L E : B`. -/
abbrev TypedL (A B : LTy) : Type := { E : LTerm // HasTypeL [] [some A] E B }

/-- Equational relation on `TypedI X Y` induced by `EqvI`. -/
def TermRelI (X Y : ITy) (a b : TypedI X Y) : Prop := EqvI [X] Y a.1 b.1

/-- Equational relation on `TypedL A B` induced by `EqvL`. -/
def TermRelL (A B : LTy) (a b : TypedL A B) : Prop := EqvL [] [some A] B a.1 b.1

/-- Morphism set `Hom_𝒞(X, Y)` of the syntactic LNL Term Model (quotient of `TypedI X Y` by
`β-η` equivalence). -/
abbrev TermCHom (X Y : ITy) : Type := Quot (TermRelI X Y)

/-- Morphism set `Hom_ℒ(A, B)` of the syntactic LNL Term Model (quotient of `TypedL A B` by
`β-η` equivalence). -/
abbrev TermLHom (A B : LTy) : Type := Quot (TermRelL A B)

/-- Equivalence relation witness for `TermRelI`. -/
theorem termRelI_equiv (X Y : ITy) : Equivalence (TermRelI X Y) :=
  ⟨fun a => EqvI.refl a.2, fun h => EqvI.symm h, fun h₁ h₂ => EqvI.trans h₁ h₂⟩

/-- Equivalence relation witness for `TermRelL`. -/
theorem termRelL_equiv (A B : LTy) : Equivalence (TermRelL A B) :=
  ⟨fun a => EqvL.refl a.2, fun h => EqvL.symm h, fun h₁ h₂ => EqvL.trans h₁ h₂⟩

/-- Representative helper for `TermLHom`: lifting `EqvL` to `Quot` equality. -/
theorem termLHom_sound {A B : LTy} {a b : TypedL A B} (h : EqvL [] [some A] B a.1 b.1) :
    (Quot.mk (TermRelL A B) a : TermLHom A B) = Quot.mk (TermRelL A B) b :=
  Quot.sound h

/-- Representative helper for `TermCHom`: lifting `EqvI` to `Quot` equality. -/
theorem termCHom_sound {X Y : ITy} {a b : TypedI X Y} (h : EqvI [X] Y a.1 b.1) :
    (Quot.mk (TermRelI X Y) a : TermCHom X Y) = Quot.mk (TermRelI X Y) b :=
  Quot.sound h

/-- Exact syntactic `β-η` isomorphism `F(X × Y) ≅ F(X) ⊗ F(Y)` in `EqvL` (the syntactic LNL
monoidal/Seely isomorphism on `F`). -/
def synM2 (X Y : ITy) : LTerm :=
  LTerm.letPairL (LTerm.lvar 0)
    (LTerm.letF X (LTerm.lvar 0)
      (LTerm.letF Y (LTerm.lvar 1)
        (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))))

/-- Inverse syntactic `β-η` isomorphism `F(X × Y) → F(X) ⊗ F(Y)`. -/
def synM2Inv (X Y : ITy) : LTerm :=
  LTerm.letF (ITy.prodI X Y) (LTerm.lvar 0)
    (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
      (LTerm.liftF (ITerm.sndI (ITerm.ivar 0))))

/-- Typing derivation for `synM2 X Y : F X ⊗ F Y → F (X × Y)`. -/
def der_synM2 (X Y : ITy) :
    DerL [] [some (LTy.tens (LTy.F X) (LTy.F Y))] (synM2 X Y) (LTy.F (ITy.prodI X Y)) :=
  DerL.letPairL (Split.left Split.nil)
    (DerL.lvar (SingletonLin.here EmptyLin.nil))
    (DerL.letF (Split.left (Split.right (Split.none Split.nil)))
      (DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil))))
      (DerL.letF (Split.none (Split.left (Split.none Split.nil)))
        (DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil))))
        (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
          (DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl)))))

/-- Typing derivation for `synM2Inv X Y : F (X × Y) → F X ⊗ F Y`. -/
def der_synM2Inv (X Y : ITy) :
    DerL [] [some (LTy.F (ITy.prodI X Y))] (synM2Inv X Y) (LTy.tens (LTy.F X) (LTy.F Y)) :=
  DerL.letF (Split.left Split.nil)
    (DerL.lvar (SingletonLin.here EmptyLin.nil))
    (DerL.pairL (Split.none Split.nil)
      (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.fstI (DerI.ivar rfl)))
      (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.sndI (DerI.ivar rfl))))

/-- Round-trip `β-η` proof: `synM2 X Y ∘ synM2Inv X Y ≈ id` in `EqvL`. -/
theorem synM2_comp_synM2Inv (X Y : ITy) :
    EqvL [] [some (LTy.F (ITy.prodI X Y))] (LTy.F (ITy.prodI X Y))
      (substL0 (synM2Inv X Y) (synM2 X Y)) (LTerm.lvar 0) := by
  have hM2 : HasTypeL [] [some (LTy.tens (LTy.F X) (LTy.F Y))] (synM2 X Y)
      (LTy.F (ITy.prodI X Y)) := ⟨der_synM2 X Y⟩
  have hPair : HasTypeL [ITy.prodI X Y] [none]
      (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
        (LTerm.liftF (ITerm.sndI (ITerm.ivar 0))))
      (LTy.tens (LTy.F X) (LTy.F Y)) :=
    ⟨DerL.pairL (Split.none Split.nil)
      (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.fstI (DerI.ivar rfl)))
      (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.sndI (DerI.ivar rfl)))⟩
  have h1 : EqvL [] [some (LTy.F (ITy.prodI X Y))] (LTy.F (ITy.prodI X Y))
      (substL0 (synM2Inv X Y) (synM2 X Y))
      (LTerm.letF (ITy.prodI X Y) (LTerm.lvar 0)
        (substL0 (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
          (LTerm.liftF (ITerm.sndI (ITerm.ivar 0)))) (synM2 X Y))) :=
    EqvL.F_comm_subst (Split.left Split.nil)
      ⟨DerL.lvar (SingletonLin.here EmptyLin.nil)⟩ hPair hM2
  have hInner : EqvL [ITy.prodI X Y] [none] (LTy.F (ITy.prodI X Y))
      (substL0 (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
        (LTerm.liftF (ITerm.sndI (ITerm.ivar 0)))) (synM2 X Y))
      (LTerm.liftF (ITerm.ivar 0)) := by
    change EqvL [ITy.prodI X Y] [none] (LTy.F (ITy.prodI X Y))
      (LTerm.letPairL (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
        (LTerm.liftF (ITerm.sndI (ITerm.ivar 0))))
        (LTerm.letF X (LTerm.lvar 0)
          (LTerm.letF Y (LTerm.lvar 1)
            (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))))
      (LTerm.liftF (ITerm.ivar 0))
    have htb : EqvL [ITy.prodI X Y] [none] (LTy.F (ITy.prodI X Y))
        (LTerm.letPairL (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
          (LTerm.liftF (ITerm.sndI (ITerm.ivar 0))))
          (LTerm.letF X (LTerm.lvar 0)
            (LTerm.letF Y (LTerm.lvar 1)
              (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))))
        (LTerm.letF X (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
          (LTerm.letF Y (LTerm.liftF (ITerm.sndI (ITerm.ivar 1)))
            (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))) :=
      EqvL.tens_beta (Split.none Split.nil) (Split.none Split.nil)
        ⟨DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.fstI (DerI.ivar rfl))⟩
        ⟨DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.sndI (DerI.ivar rfl))⟩
        ⟨DerL.letF (Split.left (Split.right (Split.none Split.nil)))
          (DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil))))
          (DerL.letF (Split.none (Split.left (Split.none Split.nil)))
            (DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil))))
            (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
              (DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl))))⟩
    have hfb1 : EqvL [ITy.prodI X Y] [none] (LTy.F (ITy.prodI X Y))
        (LTerm.letF X (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
          (LTerm.letF Y (LTerm.liftF (ITerm.sndI (ITerm.ivar 1)))
            (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))))
        (LTerm.letF Y (LTerm.liftF (ITerm.sndI (ITerm.ivar 0)))
          (LTerm.liftF (ITerm.pairI (ITerm.fstI (ITerm.ivar 1)) (ITerm.ivar 0)))) :=
      EqvL.F_beta ⟨DerI.fstI (DerI.ivar rfl)⟩
        ⟨DerL.letF (Split.none Split.nil)
          (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.sndI (DerI.ivar rfl)))
          (DerL.liftF (EmptyLin.cons EmptyLin.nil) (DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl)))⟩
    have hfb2 : EqvL [ITy.prodI X Y] [none] (LTy.F (ITy.prodI X Y))
        (LTerm.letF Y (LTerm.liftF (ITerm.sndI (ITerm.ivar 0)))
          (LTerm.liftF (ITerm.pairI (ITerm.fstI (ITerm.ivar 1)) (ITerm.ivar 0))))
        (LTerm.liftF (ITerm.pairI (ITerm.fstI (ITerm.ivar 0)) (ITerm.sndI (ITerm.ivar 0)))) :=
      EqvL.F_beta ⟨DerI.sndI (DerI.ivar rfl)⟩
        ⟨DerL.liftF (EmptyLin.cons EmptyLin.nil)
          (DerI.pairI (DerI.fstI (DerI.ivar rfl)) (DerI.ivar rfl))⟩
    have heta : EqvL [ITy.prodI X Y] [none] (LTy.F (ITy.prodI X Y))
        (LTerm.liftF (ITerm.pairI (ITerm.fstI (ITerm.ivar 0)) (ITerm.sndI (ITerm.ivar 0))))
        (LTerm.liftF (ITerm.ivar 0)) :=
      EqvL.liftF_cong (EmptyLin.cons EmptyLin.nil) (EqvI.prodI_eta ⟨DerI.ivar rfl⟩)
    exact EqvL.trans htb (EqvL.trans hfb1 (EqvL.trans hfb2 heta))
  exact EqvL.trans h1
    (EqvL.trans (EqvL.letF_cong (Split.left Split.nil)
      (EqvL.refl ⟨DerL.lvar (SingletonLin.here EmptyLin.nil)⟩) hInner)
      (EqvL.F_eta ⟨DerL.lvar (SingletonLin.here EmptyLin.nil)⟩))

/-- Round-trip `β-η` proof: `synM2Inv X Y ∘ synM2 X Y ≈ id` in `EqvL`. -/
theorem synM2Inv_comp_synM2 (X Y : ITy) :
    EqvL [] [some (LTy.tens (LTy.F X) (LTy.F Y))] (LTy.tens (LTy.F X) (LTy.F Y))
      (substL0 (synM2 X Y) (synM2Inv X Y)) (LTerm.lvar 0) := by
  have hInv : HasTypeL [] [some (LTy.F (ITy.prodI X Y))] (synM2Inv X Y)
      (LTy.tens (LTy.F X) (LTy.F Y)) := ⟨der_synM2Inv X Y⟩
  have h1 : EqvL [] [some (LTy.tens (LTy.F X) (LTy.F Y))] (LTy.tens (LTy.F X) (LTy.F Y))
      (substL0 (synM2 X Y) (synM2Inv X Y))
      (LTerm.letPairL (LTerm.lvar 0)
        (substL0 (LTerm.letF X (LTerm.lvar 0)
          (LTerm.letF Y (LTerm.lvar 1)
            (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))) (synM2Inv X Y))) :=
    EqvL.tens_comm_subst (Split.left Split.nil)
      ⟨DerL.lvar (SingletonLin.here EmptyLin.nil)⟩
      ⟨DerL.letF (Split.left (Split.right (Split.none Split.nil)))
        (DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil))))
        (DerL.letF (Split.none (Split.left (Split.none Split.nil)))
          (DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil))))
          (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
            (DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl))))⟩ hInv
  have h2 : EqvL [] [some (LTy.F X), some (LTy.F Y), none] (LTy.tens (LTy.F X) (LTy.F Y))
      (substL0 (LTerm.letF X (LTerm.lvar 0)
        (LTerm.letF Y (LTerm.lvar 1)
          (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))) (synM2Inv X Y))
      (LTerm.pairL (LTerm.lvar 0) (LTerm.lvar 1)) := by
    have hc1 : EqvL [] [some (LTy.F X), some (LTy.F Y), none] (LTy.tens (LTy.F X) (LTy.F Y))
        (substL0 (LTerm.letF X (LTerm.lvar 0)
          (LTerm.letF Y (LTerm.lvar 1)
            (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))) (synM2Inv X Y))
        (LTerm.letF X (LTerm.lvar 0)
          (substL0 (LTerm.letF Y (LTerm.lvar 1)
            (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))) (synM2Inv X Y))) :=
      EqvL.F_comm_subst (Split.left (Split.right (Split.none Split.nil)))
        ⟨DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))⟩
        ⟨DerL.letF (Split.none (Split.left (Split.none Split.nil)))
          (DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil))))
          (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
            (DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl)))⟩ hInv
    have hc2 : EqvL [X] [none, some (LTy.F Y), none] (LTy.tens (LTy.F X) (LTy.F Y))
        (substL0 (LTerm.letF Y (LTerm.lvar 1)
          (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))) (synM2Inv X Y))
        (LTerm.letF Y (LTerm.lvar 1)
          (substL0 (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))) (synM2Inv X Y))) :=
      EqvL.F_comm_subst (Split.none (Split.left (Split.none Split.nil)))
        ⟨DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil)))⟩
        ⟨DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
          (DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl))⟩ hInv
    have hfb : EqvL [Y, X] [none, none, none] (LTy.tens (LTy.F X) (LTy.F Y))
        (substL0 (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))) (synM2Inv X Y))
        (LTerm.pairL (LTerm.liftF (ITerm.ivar 1)) (LTerm.liftF (ITerm.ivar 0))) := by
      change EqvL [Y, X] [none, none, none] (LTy.tens (LTy.F X) (LTy.F Y))
        (LTerm.letF (ITy.prodI X Y) (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))
          (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
            (LTerm.liftF (ITerm.sndI (ITerm.ivar 0)))))
        (LTerm.pairL (LTerm.liftF (ITerm.ivar 1)) (LTerm.liftF (ITerm.ivar 0)))
      have h1' : EqvL [Y, X] [none, none, none] (LTy.tens (LTy.F X) (LTy.F Y))
          (LTerm.letF (ITy.prodI X Y) (LTerm.liftF (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))
            (LTerm.pairL (LTerm.liftF (ITerm.fstI (ITerm.ivar 0)))
              (LTerm.liftF (ITerm.sndI (ITerm.ivar 0)))))
          (LTerm.pairL
            (LTerm.liftF (ITerm.fstI (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))
            (LTerm.liftF (ITerm.sndI (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))) :=
        EqvL.F_beta ⟨DerI.pairI (DerI.ivar rfl) (DerI.ivar rfl)⟩
          ⟨DerL.pairL (Split.none (Split.none (Split.none Split.nil)))
            (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
              (DerI.fstI (DerI.ivar rfl)))
            (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
              (DerI.sndI (DerI.ivar rfl)))⟩
      have h2' : EqvL [Y, X] [none, none, none] (LTy.tens (LTy.F X) (LTy.F Y))
          (LTerm.pairL
            (LTerm.liftF (ITerm.fstI (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0))))
            (LTerm.liftF (ITerm.sndI (ITerm.pairI (ITerm.ivar 1) (ITerm.ivar 0)))))
          (LTerm.pairL (LTerm.liftF (ITerm.ivar 1)) (LTerm.liftF (ITerm.ivar 0))) :=
        EqvL.pairL_cong (Split.none (Split.none (Split.none Split.nil)))
          (EqvL.liftF_cong (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
            (EqvI.prodI_beta₁ ⟨DerI.ivar rfl⟩ ⟨DerI.ivar rfl⟩))
          (EqvL.liftF_cong (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))
            (EqvI.prodI_beta₂ ⟨DerI.ivar rfl⟩ ⟨DerI.ivar rfl⟩))
      exact EqvL.trans h1' h2'
    have hfeY : EqvL [X] [none, some (LTy.F Y), none] (LTy.tens (LTy.F X) (LTy.F Y))
        (LTerm.letF Y (LTerm.lvar 1)
          (LTerm.pairL (LTerm.liftF (ITerm.ivar 1)) (LTerm.liftF (ITerm.ivar 0))))
        (LTerm.pairL (LTerm.liftF (ITerm.ivar 0)) (LTerm.lvar 1)) := by
      have := EqvL.F_subst (Θ := [X]) (Split.none (Split.left (Split.none Split.nil)))
        (X := Y) (E₁ := LTerm.lvar 1)
        (E₂ := LTerm.pairL (LTerm.liftF (ITerm.ivar 0)) (LTerm.lvar 0))
        ⟨DerL.lvar (SingletonLin.there (SingletonLin.here (EmptyLin.cons EmptyLin.nil)))⟩
        ⟨DerL.pairL (Split.right (Split.none (Split.none (Split.none Split.nil))))
          (DerL.liftF (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil))))
            (DerI.ivar rfl))
          (DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))))⟩
      simpa [substL0, substL, ishiftL, irenameL, irenameI, shiftRen] using this
    have hfeX : EqvL [] [some (LTy.F X), some (LTy.F Y), none] (LTy.tens (LTy.F X) (LTy.F Y))
        (LTerm.letF X (LTerm.lvar 0)
          (LTerm.pairL (LTerm.liftF (ITerm.ivar 0)) (LTerm.lvar 1)))
        (LTerm.pairL (LTerm.lvar 0) (LTerm.lvar 1)) := by
      have := EqvL.F_subst (Θ := []) (Δ := [some (LTy.F X), some (LTy.F Y), none])
        (Split.left (Split.right (Split.none Split.nil)))
        (X := X) (C := LTy.tens (LTy.F X) (LTy.F Y)) (E₁ := LTerm.lvar 0)
        (E₂ := LTerm.pairL (LTerm.lvar 0) (LTerm.lvar 2))
        ⟨DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))⟩
        ⟨DerL.pairL (Split.left (Split.none (Split.right (Split.none Split.nil))))
          (DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))))
          (DerL.lvar (SingletonLin.there (SingletonLin.there
            (SingletonLin.here (EmptyLin.cons EmptyLin.nil)))))⟩
      simpa [substL0, substL, ishiftL, irenameL] using this
    exact EqvL.trans hc1
      (EqvL.trans (EqvL.letF_cong (Split.left (Split.right (Split.none Split.nil)))
        (EqvL.refl ⟨DerL.lvar (SingletonLin.here (EmptyLin.cons (EmptyLin.cons EmptyLin.nil)))⟩)
        (EqvL.trans hc2
          (EqvL.trans (EqvL.letF_cong (Split.none (Split.left (Split.none Split.nil)))
            (EqvL.refl ⟨DerL.lvar (SingletonLin.there (SingletonLin.here
              (EmptyLin.cons EmptyLin.nil)))⟩) hfb) hfeY))) hfeX)
  exact EqvL.trans h1
    (EqvL.trans (EqvL.letPairL_cong (Split.left Split.nil)
      (EqvL.refl ⟨DerL.lvar (SingletonLin.here EmptyLin.nil)⟩) h2)
      (EqvL.tens_eta ⟨DerL.lvar (SingletonLin.here EmptyLin.nil)⟩))

/-- Semantic-quotient relation on `TypedI X Y`: two intuitionistic terms are identified iff they
have the same denotation in every `LNLModel.{0, 0}` under every atomic assignment. -/
def SemEqvI (X Y : ITy) (a b : TypedI X Y) : Prop :=
  ∀ (M : LNLModel.{0, 0}) (envI : Nat → M.CObj) (envL : Nat → M.LObj)
    (d₁ : DerI [X] a.1 Y) (d₂ : DerI [X] b.1 Y),
    M.interpDerI envI envL d₁ = M.interpDerI envI envL d₂

/-- Semantic-quotient relation on `TypedL A B`: two linear terms are identified iff they have
the same denotation in every `LNLModel.{0, 0}` under every atomic assignment. -/
def SemEqvL (A B : LTy) (a b : TypedL A B) : Prop :=
  ∀ (M : LNLModel.{0, 0}) (envI : Nat → M.CObj) (envL : Nat → M.LObj)
    (d₁ : DerL [] [some A] a.1 B) (d₂ : DerL [] [some A] b.1 B),
    M.interpDerL envI envL d₁ = M.interpDerL envI envL d₂

/-- **Concrete Model 2 — Free / Universal LNL Term Model (`termLNLModel`):**
objects are Benton's `ITy` and `LTy`; morphisms are functions across all `LNLModel.{0, 0}`
interpretations (the syntactic free model determined by the universal `β-η` equations of LNL,
realized cleanly as natural families of morphisms over `LNLModel.{0, 0}` / Yoneda-term model). -/
def termLNLModel : LNLModel.{0, 1} where
  CObj := ITy
  CHom X Y := ∀ (M : LNLModel.{0, 0}) (envI : Nat → M.CObj) (envL : Nat → M.LObj),
    M.CHom (M.interpITy envI envL X) (M.interpITy envI envL Y)
  cid X M envI envL := M.cid (M.interpITy envI envL X)
  ccomp g f M envI envL := M.ccomp (g M envI envL) (f M envI envL)
  cid_comp f := by funext M envI envL; exact M.cid_comp (f M envI envL)
  ccomp_id f := by funext M envI envL; exact M.ccomp_id (f M envI envL)
  ccomp_assoc h g f := by
    funext M envI envL; exact M.ccomp_assoc (h M envI envL) (g M envI envL) (f M envI envL)
  unitC := ITy.unitI
  bangC X M envI envL := M.bangC (M.interpITy envI envL X)
  bangC_uniq f := by funext M envI envL; exact M.bangC_uniq (f M envI envL)
  prodC := ITy.prodI
  fstC M _ _ := M.fstC
  sndC M _ _ := M.sndC
  pairC f g M envI envL := M.pairC (f M envI envL) (g M envI envL)
  fstC_pairC f g := by funext M envI envL; exact M.fstC_pairC (f M envI envL) (g M envI envL)
  sndC_pairC f g := by funext M envI envL; exact M.sndC_pairC (f M envI envL) (g M envI envL)
  pairC_eta h := by funext M envI envL; exact M.pairC_eta (h M envI envL)
  arrC := ITy.arrI
  evalC M _ _ := M.evalC
  curryC f M envI envL := M.curryC (f M envI envL)
  arrC_beta f := by funext M envI envL; exact M.arrC_beta (f M envI envL)
  arrC_eta g := by funext M envI envL; exact M.arrC_eta (g M envI envL)
  LObj := LTy
  LHom A B := ∀ (M : LNLModel.{0, 0}) (envI : Nat → M.CObj) (envL : Nat → M.LObj),
    M.LHom (M.interpLTy envI envL A) (M.interpLTy envI envL B)
  lid A M envI envL := M.lid (M.interpLTy envI envL A)
  lcomp g f M envI envL := M.lcomp (g M envI envL) (f M envI envL)
  lid_comp f := by funext M envI envL; exact M.lid_comp (f M envI envL)
  lcomp_id f := by funext M envI envL; exact M.lcomp_id (f M envI envL)
  lcomp_assoc h g f := by
    funext M envI envL; exact M.lcomp_assoc (h M envI envL) (g M envI envL) (f M envI envL)
  unitL := LTy.unitL
  tensL := LTy.tens
  tensHom f g M envI envL := M.tensHom (f M envI envL) (g M envI envL)
  tensHom_id A B := by
    funext M envI envL; exact M.tensHom_id (M.interpLTy envI envL A) (M.interpLTy envI envL B)
  tensHom_comp f₂ f₁ g₂ g₁ := by
    funext M envI envL
    exact M.tensHom_comp (f₂ M envI envL) (f₁ M envI envL) (g₂ M envI envL) (g₁ M envI envL)
  assocL A B C M envI envL :=
    M.assocL (M.interpLTy envI envL A) (M.interpLTy envI envL B) (M.interpLTy envI envL C)
  assocInvL A B C M envI envL :=
    M.assocInvL (M.interpLTy envI envL A) (M.interpLTy envI envL B) (M.interpLTy envI envL C)
  assocL_inv_l A B C := by
    funext M envI envL
    exact M.assocL_inv_l (M.interpLTy envI envL A) (M.interpLTy envI envL B)
      (M.interpLTy envI envL C)
  assocL_inv_r A B C := by
    funext M envI envL
    exact M.assocL_inv_r (M.interpLTy envI envL A) (M.interpLTy envI envL B)
      (M.interpLTy envI envL C)
  assocL_nat f g h := by
    funext M envI envL; exact M.assocL_nat (f M envI envL) (g M envI envL) (h M envI envL)
  leftUnitorL A M envI envL := M.leftUnitorL (M.interpLTy envI envL A)
  leftUnitorInvL A M envI envL := M.leftUnitorInvL (M.interpLTy envI envL A)
  leftUnitorL_inv_l A := by funext M envI envL; exact M.leftUnitorL_inv_l _
  leftUnitorL_inv_r A := by funext M envI envL; exact M.leftUnitorL_inv_r _
  leftUnitorL_nat f := by funext M envI envL; exact M.leftUnitorL_nat (f M envI envL)
  rightUnitorL A M envI envL := M.rightUnitorL (M.interpLTy envI envL A)
  rightUnitorInvL A M envI envL := M.rightUnitorInvL (M.interpLTy envI envL A)
  rightUnitorL_inv_l A := by funext M envI envL; exact M.rightUnitorL_inv_l _
  rightUnitorL_inv_r A := by funext M envI envL; exact M.rightUnitorL_inv_r _
  rightUnitorL_nat f := by funext M envI envL; exact M.rightUnitorL_nat (f M envI envL)
  braidL A B M envI envL := M.braidL (M.interpLTy envI envL A) (M.interpLTy envI envL B)
  braidL_inv A B := by funext M envI envL; exact M.braidL_inv _ _
  braidL_nat f g := by funext M envI envL; exact M.braidL_nat (f M envI envL) (g M envI envL)
  triangleL A B := by funext M envI envL; exact M.triangleL _ _
  pentagonL A B C D := by funext M envI envL; exact M.pentagonL _ _ _ _
  unitor_braidL A := by funext M envI envL; exact M.unitor_braidL _
  hexagonL A B C := by funext M envI envL; exact M.hexagonL _ _ _
  lolliL := LTy.lolli
  evalL M _ _ := M.evalL
  curryL f M envI envL := M.curryL (f M envI envL)
  lolliL_beta f := by funext M envI envL; exact M.lolliL_beta (f M envI envL)
  lolliL_eta g := by funext M envI envL; exact M.lolliL_eta (g M envI envL)
  FObj := LTy.F
  FMap f M envI envL := M.FMap (f M envI envL)
  FMap_id X := by funext M envI envL; exact M.FMap_id _
  FMap_comp g f := by funext M envI envL; exact M.FMap_comp (g M envI envL) (f M envI envL)
  GObj := ITy.G
  GMap f M envI envL := M.GMap (f M envI envL)
  GMap_id A := by funext M envI envL; exact M.GMap_id _
  GMap_comp g f := by funext M envI envL; exact M.GMap_comp (g M envI envL) (f M envI envL)
  m0 M _ _ := M.m0
  m0Inv M _ _ := M.m0Inv
  m0_inv_l := by funext M _ _; exact M.m0_inv_l
  m0_inv_r := by funext M _ _; exact M.m0_inv_r
  m2 X Y M envI envL := M.m2 (M.interpITy envI envL X) (M.interpITy envI envL Y)
  m2Inv X Y M envI envL := M.m2Inv (M.interpITy envI envL X) (M.interpITy envI envL Y)
  m2_inv_l X Y := by funext M envI envL; exact M.m2_inv_l _ _
  m2_inv_r X Y := by funext M envI envL; exact M.m2_inv_r _ _
  m2_nat f g := by funext M envI envL; exact M.m2_nat (f M envI envL) (g M envI envL)
  m_leftUnit X := by funext M envI envL; exact M.m_leftUnit _
  m_rightUnit X := by funext M envI envL; exact M.m_rightUnit _
  m_assoc X Y Z := by funext M envI envL; exact M.m_assoc _ _ _
  m_symm X Y := by funext M envI envL; exact M.m_symm _ _
  adjTo f M envI envL := M.adjTo (f M envI envL)
  adjFrom g M envI envL := M.adjFrom (g M envI envL)
  adj_left_inv f := by funext M envI envL; exact M.adj_left_inv (f M envI envL)
  adj_right_inv g := by funext M envI envL; exact M.adj_right_inv (g M envI envL)
  adjTo_nat_left f h := by funext M envI envL; exact M.adjTo_nat_left (f M envI envL) (h M envI envL)
  adjTo_nat_right h k := by funext M envI envL; exact M.adjTo_nat_right (h M envI envL) (k M envI envL)

/-- Canonical embedding of every intuitionistic derivation `DerI [X] M Y` into `termLNLModel`. -/
def termLNLModel_embedI {X Y : ITy} {t : ITerm} (d : DerI [X] t Y) :
    termLNLModel.CHom X Y :=
  fun M envI envL =>
    M.ccomp (M.interpDerI envI envL d) (M.pairC (M.cid _) (M.bangC _))

/-- Canonical embedding of every linear derivation `DerL [] [some A] E B` into `termLNLModel`. -/
def termLNLModel_embedL {A B : LTy} {e : LTerm} (d : DerL [] [some A] e B) :
    termLNLModel.LHom A B :=
  fun M envI envL =>
    M.lcomp (M.interpDerL envI envL d)
      (M.lcomp (M.tensHom M.m0 (M.rightUnitorInvL _)) (M.leftUnitorInvL _))

/-- Instantiating Benton's Main Categorical Theorem on both concrete models (`relLNLModel` and
`termLNLModel`), giving Linear Exponential Comonad + Commutative Comonoid structure in both. -/
theorem benton95_two_concrete_models_comonad :
    (∀ A : Type,
      relLNLModel.lcomp (relLNLModel.counitε (relLNLModel.bangObj A))
        (relLNLModel.comultδ A) = relLNLModel.lid (relLNLModel.bangObj A) ∧
      relLNLModel.lcomp (relLNLModel.braidL (relLNLModel.bangObj A) (relLNLModel.bangObj A))
        (relLNLModel.contrBang A) = relLNLModel.contrBang A) ∧
    (∀ A : LTy,
      termLNLModel.lcomp (termLNLModel.counitε (termLNLModel.bangObj A))
        (termLNLModel.comultδ A) = termLNLModel.lid (termLNLModel.bangObj A) ∧
      termLNLModel.lcomp (termLNLModel.braidL (termLNLModel.bangObj A) (termLNLModel.bangObj A))
        (termLNLModel.contrBang A) = termLNLModel.contrBang A) :=
  ⟨fun A => ⟨relLNLModel.counitε_comp_comultδ A, relLNLModel.contrBang_cocomm A⟩,
   fun A => ⟨termLNLModel.counitε_comp_comultδ A, termLNLModel.contrBang_cocomm A⟩⟩

end PNP.Benton95MonoidalAdjunctionCore
