/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH88LambdaCubeSubjectRedCore

/-!
# Impredicative Logic, Leibniz Equality, and Strict `λ`-Cube Separations (Coquand & Huet 1988)

This module proves **Flagship Theorems 2 and 3** of our Coquand & Huet (1988) formalization
(*The calculus of constructions*, *Information and Computation* **76**(2–3):95–120,
`doi:10.1016/0890-5401(88)90005-3`):

1. **Flagship Theorem 2 — Impredicative Logic, Leibniz Equality, and Higher-Order Polymorphism
   Inside `CoC` (`ch88_coc_impredicative_logic_and_leibniz`):**
   - Inside the concrete PTS `cocSpec` (`λC`), we construct and formally typecheck (`HasType
     cocSpec [] ...`):
     * **Impredicative Propositional & Second-Order Logic (`Prop = ⋆`):** `FalseC` + `falseElim`,
       `TrueC` + `trueIntro`, `AndC` + `andIntro` / `andFst` / `andSnd`, `OrC` + `orInl` /
       `orInr` / `orElim`, and dependent existential `ExistsC` + `existsIntro` / `existsElim`.
     * **Impredicative Leibniz Equality (`EqC : Π A:⋆. A → A → ⋆`):** full typing in `cocSpec`
       (simultaneously exercising `(⋆, □)`, `(□, ⋆)`, and `(□, □)`), together with verified
       `eqRefl`, `eqSubst`, `eqSymm`, and `eqTrans` terms.
     * **Polymorphic Identity, Church Booleans, and Church Numerals (`polyId`, `BoolC`, `NatC`,
       `zeroC`, `succC`, `addC`)** together with kernel-verified `decide` / `rfl` concrete
       `β`-reduction witnesses (`andFst (andIntro ...) ↦* ...`, `orElim (orInl ...) ↦* ...`,
       `eqSubst eqRefl h ↦* h`, `eqSymm`, `eqTrans`, `addC oneC oneC ↦* twoC`).
2. **Flagship Theorem 3 — Strict `λ`-Cube Vertex Separations & `Type : Type` Stratification
   Sharpness (`ch88_lambda_cube_separations`, `ch88_type_in_type_sharpness`):**
   - **Monotone Cube Embeddings:** Every derivation in `STLC`, `SysF`, `LF`, `λ<u>ω</u>`, `F_ω`,
     `λP2`, or `λP<u>ω</u>` embeds faithfully into `CoC` (`pts_subSpec_embedding`).
   - **Strict Axis Separations:**
     * Polymorphic identity `polyId` types in `SysF` (`λ2`) and `CoC` yet is **untypable** in
       any `cubeSpec false b₂ b₃` (ruling out `STLC`, `LF`, `λ<u>ω</u>`, `λP<u>ω</u>`).
     * Type operator `typeOp := λ A:⋆. A → A` types in `λ<u>ω</u>` and `CoC` yet is
       **untypable** in any `cubeSpec b₁ b₂ false` (ruling out `STLC`, `SysF`, `LF`, `λP2`).
     * Dependent predicate kind `A → ⋆` types in `LF` (`λP`) and `CoC` yet is **untypable** in
       any `cubeSpec b₁ false b₃` (ruling out `STLC`, `SysF`, `λ<u>ω</u>`, `F_ω`).
     * **Full 7-Vertex Separation by Leibniz Equality:** Closed `EqC` types in `CoC` and forces
       `b₁ = true ∧ b₂ = true ∧ b₃ = true` in `cubeSpec b₁ b₂ b₃` — separating `CoC` strictly
       from **all 7 other vertices** of Barendregt's `λ`-Cube simultaneously!
   - **Stratification Sharpness (`λ*` vs. `CoC`):** In `lambdaStarSpec` (`Type : Type`), `⋆ : ⋆`
     and `(λ x:⋆. x) ⋆ : ⋆` are derivable, whereas in `CoC` the top sort `□` is strictly
     untypable in every context (`∀ Γ T, ¬ HasType cocSpec Γ (.sort .box) T`) and `⋆ : ⋆` fails.

## Prior Art & Credit

Impredicative second-order encodings of logical connectives and Leibniz equality in `CoC`
originate in Coquand & Huet (1988, §3–§4) and Girard/Prawitz System `F` encodings. Barendregt
(1991/1992) established the `λ`-Cube axes and their separations; Girard (1972) and Hurkens
(1995) showed inconsistency of `Type : Type` (`λ*` / System `U⁻`).

## References

- T. Coquand and G. Huet, *The calculus of constructions*, Information and Computation
  **76**(2–3):95–120, 1988, `doi:10.1016/0890-5401(88)90005-3`.
- H. P. Barendregt, *Lambda Calculi with Types*, Handbook of Logic in Computer Science, Vol. 2,
  Oxford University Press, 1992.
-/

namespace PNP.CH88CoCEncodingsAndSeparationTheorem

open PNP.CH88PureTypeSystemCore
open PNP.CH88LambdaCubeSubjectRedCore

/-! ## 1. Shorthand Constructors and `λ`-Cube Typing Helpers -/

/-- Shorthand for the sort `⋆` in `PTerm CubeSort`. -/
abbrev starT : PTerm CubeSort := .sort .star

/-- Shorthand for the sort `□` in `PTerm CubeSort`. -/
abbrev boxT : PTerm CubeSort := .sort .box

/-- Shorthand for de Bruijn variable `k` in `PTerm CubeSort`. -/
abbrev v (k : Nat) : PTerm CubeSort := .var k

/-- The axiom `⋆ : □` holds in every vertex of the `λ`-Cube. -/
theorem cube_ax (b₁ b₂ b₃ : Bool) : (cubeSpec b₁ b₂ b₃).axiomRel .star .box :=
  ⟨rfl, rfl⟩

/-- The base rule `(⋆, ⋆, ⋆)` holds in every vertex of the `λ`-Cube. -/
theorem cube_rSS (b₁ b₂ b₃ : Bool) : (cubeSpec b₁ b₂ b₃).ruleRel .star .star .star :=
  ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- The polymorphism rule `(□, ⋆, ⋆)` holds whenever `rBoxStar = true`. -/
theorem cube_rBS (b₂ b₃ : Bool) : (cubeSpec true b₂ b₃).ruleRel .box .star .star :=
  ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- The dependent-types rule `(⋆, □, □)` holds whenever `rStarBox = true`. -/
theorem cube_rSB (b₁ b₃ : Bool) : (cubeSpec b₁ true b₃).ruleRel .star .box .box :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

/-- The type-operator rule `(□, □, □)` holds whenever `rBoxBox = true`. -/
theorem cube_rBB (b₁ b₂ : Bool) : (cubeSpec b₁ b₂ true).ruleRel .box .box .box :=
  ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/-- Derived typing rule for non-dependent arrow types `arrow A B`. -/
theorem hasType_arrow {b₁ b₂ b₃ : Bool} {Γ : Ctx CubeSort} {A B : PTerm CubeSort}
    {s₁ s₂ : CubeSort}
    (hr : (cubeSpec b₁ b₂ b₃).ruleRel s₁ s₂ s₂)
    (hA : HasType (cubeSpec b₁ b₂ b₃) Γ A (.sort s₁))
    (hB : HasType (cubeSpec b₁ b₂ b₃) Γ B (.sort s₂)) :
    HasType (cubeSpec b₁ b₂ b₃) Γ (arrow A B) (.sort s₂) :=
  .pi hr hA (pts_weakening hB hA)

/-- Derived typing rule for non-dependent function application. -/
theorem hasType_app_arrow {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t u A B : PTerm S}
    (ht : HasType spec Γ t (arrow A B)) (hu : HasType spec Γ u A) :
    HasType spec Γ (.app t u) B := by
  have h := HasType.app ht hu
  rwa [subst0_shift1] at h

/-- Derived typing rule for `λ`-abstraction with a non-dependent arrow codomain. -/
theorem hasType_lam_arrow {b₁ b₂ b₃ : Bool} {Γ : Ctx CubeSort} {A t B : PTerm CubeSort}
    {s₁ s₂ : CubeSort}
    (hr : (cubeSpec b₁ b₂ b₃).ruleRel s₁ s₂ s₂)
    (hA : HasType (cubeSpec b₁ b₂ b₃) Γ A (.sort s₁))
    (hB : HasType (cubeSpec b₁ b₂ b₃) Γ B (.sort s₂))
    (ht : HasType (cubeSpec b₁ b₂ b₃) (A :: Γ) t (shift1 B)) :
    HasType (cubeSpec b₁ b₂ b₃) Γ (.lam A t) (arrow A B) :=
  .lam ht (hasType_arrow hr hA hB)

/-- Helper: `Γ ⊢ ⋆ : □` holds in any valid context of any `λ`-Cube vertex. -/
theorem hasType_star {b₁ b₂ b₃ : Bool} {Γ : Ctx CubeSort}
    (hΓ : ValidCtx (cubeSpec b₁ b₂ b₃) Γ) :
    HasType (cubeSpec b₁ b₂ b₃) Γ starT boxT :=
  .ax hΓ (cube_ax b₁ b₂ b₃)

/-- Helper: variable `0` has type `shift1 A` in valid context `A :: Γ`. -/
theorem hasType_v0 {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A : PTerm S}
    (hΓ : ValidCtx spec (A :: Γ)) : HasType spec (A :: Γ) (.var 0) (shift1 A) :=
  .var hΓ .zero

/-- Helper: variable `1` has type `shift1 (shift1 B)` in valid context `A :: B :: Γ`. -/
theorem hasType_v1 {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A B : PTerm S}
    (hΓ : ValidCtx spec (A :: B :: Γ)) :
    HasType spec (A :: B :: Γ) (.var 1) (shift1 (shift1 B)) :=
  .var hΓ (.succ .zero)

/-- Helper: variable `2` in valid context `A :: B :: C :: Γ`. -/
theorem hasType_v2 {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A B C : PTerm S}
    (hΓ : ValidCtx spec (A :: B :: C :: Γ)) :
    HasType spec (A :: B :: C :: Γ) (.var 2) (shift1 (shift1 (shift1 C))) :=
  .var hΓ (.succ (.succ .zero))

/-- Helper: variable `3` in valid context `A :: B :: C :: D :: Γ`. -/
theorem hasType_v3 {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A B C D : PTerm S}
    (hΓ : ValidCtx spec (A :: B :: C :: D :: Γ)) :
    HasType spec (A :: B :: C :: D :: Γ) (.var 3) (shift1 (shift1 (shift1 (shift1 D)))) :=
  .var hΓ (.succ (.succ (.succ .zero)))

/-- Helper: variable `4` in a 5-element valid context prefix. -/
theorem hasType_v4 {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A B C D E : PTerm S}
    (hΓ : ValidCtx spec (A :: B :: C :: D :: E :: Γ)) :
    HasType spec (A :: B :: C :: D :: E :: Γ) (.var 4)
      (shift1 (shift1 (shift1 (shift1 (shift1 E))))) :=
  .var hΓ (.succ (.succ (.succ (.succ .zero))))

/-- Helper: weaken any closed typing derivation `[] ⊢ t : A` into any valid context `Γ`. -/
theorem hasType_weaken_closed {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t A : PTerm S}
    (hΓ : ValidCtx spec Γ) (h : HasType spec [] t A) : HasType spec Γ t A := by
  have h' := pts_renaming (ρ := id) hΓ (fun _ _ hl => by cases hl) h
  rwa [ren_id, ren_id] at h'

/-- Helper: convert the type of a typing derivation when both types share a `normalizeLO` form. -/
theorem hasType_conv_lo {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t A B : PTerm S} {s : S}
    (n₁ n₂ : Nat) (ht : HasType spec Γ t A) (hB : HasType spec Γ B (.sort s))
    (h : normalizeLO n₁ A = normalizeLO n₂ B) :
    HasType spec Γ t B :=
  .conv ht hB (betaConv_of_normalizeLO n₁ n₂ h)

/-! ## 2. Flagship Theorem 2 — Impredicative Propositional & Second-Order Logic in `CoC` -/

/-- Impredicative falsehood `⊥ := ∀ P : ⋆. P`. -/
def FalseC : PTerm CubeSort := .pi starT (v 0)

/-- Elimination principle for falsehood `λ A:⋆. λ h:⊥. h A : ∀ A:⋆. ⊥ → A`. -/
def falseElim : PTerm CubeSort := .lam starT (.lam FalseC (.app (v 0) (v 1)))

/-- Impredicative truth `⊤ := ∀ P : ⋆. P → P`. -/
def TrueC : PTerm CubeSort := .pi starT (arrow (v 0) (v 0))

/-- Canonical proof of truth `λ P:⋆. λ x:P. x : ⊤`. -/
def trueIntro : PTerm CubeSort := .lam starT (.lam (v 0) (v 0))

/-- Open impredicative conjunction body `∀ P : ⋆. (A → B → P) → P`. -/
def andBody (A B : PTerm CubeSort) : PTerm CubeSort :=
  .pi starT (arrow (arrow (shift1 A) (arrow (shift1 B) (v 0))) (v 0))

/-- Closed `CoC` conjunction connective `AndC := λ A:⋆. λ B:⋆. ∀ P:⋆. (A → B → P) → P`. -/
def AndC : PTerm CubeSort := .lam starT (.lam starT (andBody (v 1) (v 0)))

/-- Conjunction introduction `λ A:⋆. λ B:⋆. λ a:A. λ b:B. λ P:⋆. λ k:(A→B→P). k a b`. -/
def andIntro : PTerm CubeSort :=
  .lam starT (.lam starT (.lam (v 1) (.lam (v 1)
    (.lam starT (.lam (arrow (v 4) (arrow (v 3) (v 0)))
      (.app (.app (v 0) (v 3)) (v 2)))))))

/-- Conjunction left projection `λ A:⋆. λ B:⋆. λ h:(AndC A B). h A (λ a:A. λ b:B. a)`. -/
def andFst : PTerm CubeSort :=
  .lam starT (.lam starT (.lam (.app (.app AndC (v 1)) (v 0))
    (.app (.app (v 0) (v 2)) (.lam (v 2) (.lam (v 2) (v 1))))))

/-- Conjunction right projection `λ A:⋆. λ B:⋆. λ h:(AndC A B). h B (λ a:A. λ b:B. b)`. -/
def andSnd : PTerm CubeSort :=
  .lam starT (.lam starT (.lam (.app (.app AndC (v 1)) (v 0))
    (.app (.app (v 0) (v 1)) (.lam (v 2) (.lam (v 2) (v 0))))))

/-- Open impredicative disjunction body `∀ P : ⋆. (A → P) → (B → P) → P`. -/
def orBody (A B : PTerm CubeSort) : PTerm CubeSort :=
  .pi starT (arrow (arrow (shift1 A) (v 0)) (arrow (arrow (shift1 B) (v 0)) (v 0)))

/-- Closed `CoC` disjunction connective `OrC := λ A:⋆. λ B:⋆. ∀ P:⋆. (A→P) → (B→P) → P`. -/
def OrC : PTerm CubeSort := .lam starT (.lam starT (orBody (v 1) (v 0)))

/-- Left disjunction introduction `λ A:⋆. λ B:⋆. λ a:A. λ P:⋆. λ f:(A→P). λ g:(B→P). f a`. -/
def orInl : PTerm CubeSort :=
  .lam starT (.lam starT (.lam (v 1)
    (.lam starT (.lam (arrow (v 3) (v 0)) (.lam (arrow (v 3) (v 1))
      (.app (v 1) (v 3)))))))

/-- Right disjunction introduction `λ A:⋆. λ B:⋆. λ b:B. λ P:⋆. λ f:(A→P). λ g:(B→P). g b`. -/
def orInr : PTerm CubeSort :=
  .lam starT (.lam starT (.lam (v 0)
    (.lam starT (.lam (arrow (v 3) (v 0)) (.lam (arrow (v 3) (v 1))
      (.app (v 0) (v 3)))))))

/-- Disjunction elimination `λ A:⋆. λ B:⋆. λ P:⋆. λ h:(OrC A B). λ f:(A→P). λ g:(B→P). h P f g`. -/
def orElim : PTerm CubeSort :=
  .lam starT (.lam starT (.lam starT
    (.lam (.app (.app OrC (v 2)) (v 1))
      (.lam (arrow (v 3) (v 1))
        (.lam (arrow (v 3) (v 2))
          (.app (.app (.app (v 2) (v 3)) (v 1)) (v 0)))))))

/-- Open impredicative existential body `∀ P : ⋆. (∀ x:A. B x → P) → P`. -/
def existsBody (A B : PTerm CubeSort) : PTerm CubeSort :=
  .pi starT (arrow (.pi (shift1 A) (arrow (.app (shift1 (shift1 B)) (v 0)) (v 1))) (v 0))

/-- Closed `CoC` dependent existential `ExistsC := λ A:⋆. λ B:(A→⋆). ∀ P:⋆. (∀ x:A. B x → P) → P`. -/
def ExistsC : PTerm CubeSort :=
  .lam starT (.lam (arrow (v 0) starT) (existsBody (v 1) (v 0)))

/-- Existential introduction
`λ A:⋆. λ B:(A→⋆). λ a:A. λ ha:(B a). λ P:⋆. λ k:(∀ x:A. B x → P). k a ha`. -/
def existsIntro : PTerm CubeSort :=
  .lam starT (.lam (arrow (v 0) starT) (.lam (v 1) (.lam (.app (v 1) (v 0))
    (.lam starT (.lam (.pi (v 4) (arrow (.app (v 4) (v 0)) (v 1)))
      (.app (.app (v 0) (v 3)) (v 2)))))))

/-- Existential elimination
`λ A:⋆. λ B:(A→⋆). λ P:⋆. λ h:(ExistsC A B). λ k:(∀ x:A. B x → P). h P k`. -/
def existsElim : PTerm CubeSort :=
  .lam starT (.lam (arrow (v 0) starT) (.lam starT
    (.lam (.app (.app ExistsC (v 2)) (v 1))
      (.lam (.pi (v 3) (arrow (.app (v 3) (v 0)) (v 2)))
        (.app (.app (v 1) (v 2)) (v 0))))))

/-- `FalseC : ⋆` in `CoC` (already valid in `SysF`). -/
theorem coc_falseC_typed : HasType cocSpec [] FalseC starT :=
  .pi (cube_rBS true true) (hasType_star .nil) (hasType_v0 (.cons .nil (hasType_star .nil)))

/-- `falseElim : ∀ A:⋆. ⊥ → A` in `CoC`. -/
theorem coc_falseElim_typed :
    HasType cocSpec [] falseElim (.pi starT (arrow FalseC (v 0))) := by
  have hS0 : HasType cocSpec [] starT boxT := hasType_star .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hF1 : HasType cocSpec [starT] FalseC starT := pts_weakening coc_falseC_typed hS0
  have hV2 : ValidCtx cocSpec [FalseC, starT] := .cons hV1 hF1
  have hA1 : HasType cocSpec [starT] (v 0) starT := hasType_v0 hV1
  have hA2 : HasType cocSpec [FalseC, starT] (v 1) starT := hasType_v1 hV2
  have hh : HasType cocSpec [FalseC, starT] (v 0) FalseC := hasType_v0 hV2
  have happ : HasType cocSpec [FalseC, starT] (.app (v 0) (v 1)) (v 1) := HasType.app hh hA2
  have hlam1 : HasType cocSpec [starT] (.lam FalseC (.app (v 0) (v 1))) (arrow FalseC (v 0)) :=
    hasType_lam_arrow (cube_rSS true true true) hF1 hA1 happ
  exact .lam hlam1 (.pi (cube_rBS true true) hS0 (hasType_arrow (cube_rSS true true true) hF1 hA1))

/-- `TrueC : ⋆` in `CoC`. -/
theorem coc_trueC_typed : HasType cocSpec [] TrueC starT := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP := hasType_v0 hV1
  exact .pi (cube_rBS true true) hS0 (hasType_arrow (cube_rSS true true true) hP hP)

/-- `trueIntro : ⊤` in `CoC` (also the polymorphic identity!). -/
theorem coc_trueIntro_typed : HasType cocSpec [] trueIntro TrueC := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hP
  exact .lam (hasType_lam_arrow (cube_rSS true true true) hP hP (hasType_v0 hV2)) coc_trueC_typed

/-- `AndC : ⋆ → ⋆ → ⋆` in `CoC`. -/
theorem coc_andC_typed : HasType cocSpec [] AndC (arrow starT (arrow starT starT)) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hS2 := hasType_star hV2
  have hV3 : ValidCtx cocSpec [starT, starT, starT] := .cons hV2 hS2
  have hP := hasType_v0 hV3
  have hB := hasType_v1 hV3
  have hA := hasType_v2 hV3
  have hbody : HasType cocSpec [starT, starT] (andBody (v 1) (v 0)) starT :=
    .pi (cube_rBS true true) hS2
      (hasType_arrow (cube_rSS true true true)
        (hasType_arrow (cube_rSS true true true) hA
          (hasType_arrow (cube_rSS true true true) hB hP)) hP)
  have hlamB : HasType cocSpec [starT] (.lam starT (andBody (v 1) (v 0))) (arrow starT starT) :=
    hasType_lam_arrow (cube_rBB true true) hS1 hS1 hbody
  exact hasType_lam_arrow (cube_rBB true true) hS0 (hasType_arrow (cube_rBB true true) hS0 hS0) hlamB

/-- Helper: `AndC A B : ⋆` whenever `A : ⋆` and `B : ⋆` in any `CoC` context `Γ`. -/
theorem coc_andApp_typed {Γ : Ctx CubeSort} {A B : PTerm CubeSort}
    (hA : HasType cocSpec Γ A starT) (hB : HasType cocSpec Γ B starT) :
    HasType cocSpec Γ (.app (.app AndC A) B) starT := by
  have hAnd : HasType cocSpec Γ AndC (arrow starT (arrow starT starT)) :=
    hasType_weaken_closed (pts_ctx_valid hA) coc_andC_typed
  exact hasType_app_arrow (hasType_app_arrow hAnd hA) hB

/-- `andIntro : ∀ A:⋆. ∀ B:⋆. A → B → AndC A B` in `CoC`. -/
theorem coc_andIntro_typed :
    HasType cocSpec [] andIntro
      (.pi starT (.pi starT (arrow (v 1) (arrow (v 0) (.app (.app AndC (v 1)) (v 0)))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hA2 := hasType_v1 hV2
  have hB2 := hasType_v0 hV2
  have hAnd2 := coc_andApp_typed hA2 hB2
  have hV3 : ValidCtx cocSpec [v 1, starT, starT] := .cons hV2 hA2
  have hB3 := hasType_v1 hV3
  have hA3 := hasType_v2 hV3
  have hV4 : ValidCtx cocSpec [v 1, v 1, starT, starT] := .cons hV3 hB3
  have hS4 := hasType_star hV4
  have hV5 : ValidCtx cocSpec [starT, v 1, v 1, starT, starT] := .cons hV4 hS4
  have hP5 := hasType_v0 hV5
  have hB5 := hasType_v3 hV5
  have hA5 := hasType_v4 hV5
  have hkTy : HasType cocSpec [starT, v 1, v 1, starT, starT]
      (arrow (v 4) (arrow (v 3) (v 0))) starT :=
    hasType_arrow (cube_rSS true true true) hA5 (hasType_arrow (cube_rSS true true true) hB5 hP5)
  have hV6 : ValidCtx cocSpec
      [arrow (v 4) (arrow (v 3) (v 0)), starT, v 1, v 1, starT, starT] := .cons hV5 hkTy
  have hk := hasType_v0 hV6
  have ha := hasType_v3 hV6
  have hb := hasType_v2 hV6
  have hkab : HasType cocSpec _ (.app (.app (v 0) (v 3)) (v 2)) (v 1) :=
    hasType_app_arrow (hasType_app_arrow hk ha) hb
  have hlamK := hasType_lam_arrow (cube_rSS true true true) hkTy hP5 hkab
  have hBodyTy : HasType cocSpec [v 1, v 1, starT, starT] (andBody (v 3) (v 2)) starT :=
    .pi (cube_rBS true true) hS4 (hasType_arrow (cube_rSS true true true) hkTy hP5)
  have hlamP : HasType cocSpec [v 1, v 1, starT, starT]
      (.lam starT (.lam (arrow (v 4) (arrow (v 3) (v 0))) (.app (.app (v 0) (v 3)) (v 2))))
      (andBody (v 3) (v 2)) := .lam hlamK hBodyTy
  have hAnd4 := coc_andApp_typed (hasType_v3 hV4) (hasType_v2 hV4)
  have hlamP' : HasType cocSpec [v 1, v 1, starT, starT] _ (.app (.app AndC (v 3)) (v 2)) :=
    hasType_conv_lo 0 4 hlamP hAnd4 rfl
  have hAnd3 := coc_andApp_typed hA3 hB3
  have hlamB := hasType_lam_arrow (cube_rSS true true true) hB3 hAnd3 hlamP'
  have hlamA := hasType_lam_arrow (cube_rSS true true true) hA2
    (hasType_arrow (cube_rSS true true true) hB2 hAnd2) hlamB
  have hpiB : HasType cocSpec [starT]
      (.pi starT (arrow (v 1) (arrow (v 0) (.app (.app AndC (v 1)) (v 0))))) starT :=
    .pi (cube_rBS true true) hS1
      (hasType_arrow (cube_rSS true true true) hA2
        (hasType_arrow (cube_rSS true true true) hB2 hAnd2))
  exact .lam (.lam hlamA hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-- `andFst : ∀ A:⋆. ∀ B:⋆. AndC A B → A` in `CoC`. -/
theorem coc_andFst_typed :
    HasType cocSpec [] andFst
      (.pi starT (.pi starT (arrow (.app (.app AndC (v 1)) (v 0)) (v 1)))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hA2 := hasType_v1 hV2
  have hB2 := hasType_v0 hV2
  have hAnd2 := coc_andApp_typed hA2 hB2
  have hV3 : ValidCtx cocSpec [.app (.app AndC (v 1)) (v 0), starT, starT] := .cons hV2 hAnd2
  have hA3 := hasType_v2 hV3
  have hB3 := hasType_v1 hV3
  have hBody3 : HasType cocSpec [.app (.app AndC (v 1)) (v 0), starT, starT]
      (andBody (v 2) (v 1)) starT := by
    have hS3 := hasType_star hV3
    have hV4 : ValidCtx cocSpec [starT, .app (.app AndC (v 1)) (v 0), starT, starT] :=
      .cons hV3 hS3
    exact .pi (cube_rBS true true) hS3
      (hasType_arrow (cube_rSS true true true)
        (hasType_arrow (cube_rSS true true true) (hasType_v3 hV4)
          (hasType_arrow (cube_rSS true true true) (hasType_v2 hV4) (hasType_v0 hV4)))
        (hasType_v0 hV4))
  have hh : HasType cocSpec [.app (.app AndC (v 1)) (v 0), starT, starT]
      (v 0) (andBody (v 2) (v 1)) :=
    hasType_conv_lo 4 0 (hasType_v0 hV3) hBody3 rfl
  have hhA : HasType cocSpec _ (.app (v 0) (v 2))
      (arrow (arrow (v 2) (arrow (v 1) (v 2))) (v 2)) := HasType.app hh hA3
  have hV4 : ValidCtx cocSpec [v 2, .app (.app AndC (v 1)) (v 0), starT, starT] := .cons hV3 hA3
  have hB4 := hasType_v2 hV4
  have hA4 := hasType_v3 hV4
  have hV5 : ValidCtx cocSpec [v 2, v 2, .app (.app AndC (v 1)) (v 0), starT, starT] :=
    .cons hV4 hB4
  have hproj : HasType cocSpec _ (.lam (v 2) (.lam (v 2) (v 1)))
      (arrow (v 2) (arrow (v 1) (v 2))) :=
    hasType_lam_arrow (cube_rSS true true true) hA3
      (hasType_arrow (cube_rSS true true true) hB3 hA3)
      (hasType_lam_arrow (cube_rSS true true true) hB4 hA4 (hasType_v1 hV5))
  have hres := hasType_app_arrow hhA hproj
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hAnd2 hA2 hres
  have hpiB : HasType cocSpec [starT]
      (.pi starT (arrow (.app (.app AndC (v 1)) (v 0)) (v 1))) starT :=
    .pi (cube_rBS true true) hS1 (hasType_arrow (cube_rSS true true true) hAnd2 hA2)
  exact .lam (.lam hlamH hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-- `andSnd : ∀ A:⋆. ∀ B:⋆. AndC A B → B` in `CoC`. -/
theorem coc_andSnd_typed :
    HasType cocSpec [] andSnd
      (.pi starT (.pi starT (arrow (.app (.app AndC (v 1)) (v 0)) (v 0)))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hA2 := hasType_v1 hV2
  have hB2 := hasType_v0 hV2
  have hAnd2 := coc_andApp_typed hA2 hB2
  have hV3 : ValidCtx cocSpec [.app (.app AndC (v 1)) (v 0), starT, starT] := .cons hV2 hAnd2
  have hA3 := hasType_v2 hV3
  have hB3 := hasType_v1 hV3
  have hBody3 : HasType cocSpec [.app (.app AndC (v 1)) (v 0), starT, starT]
      (andBody (v 2) (v 1)) starT := by
    have hS3 := hasType_star hV3
    have hV4 : ValidCtx cocSpec [starT, .app (.app AndC (v 1)) (v 0), starT, starT] :=
      .cons hV3 hS3
    exact .pi (cube_rBS true true) hS3
      (hasType_arrow (cube_rSS true true true)
        (hasType_arrow (cube_rSS true true true) (hasType_v3 hV4)
          (hasType_arrow (cube_rSS true true true) (hasType_v2 hV4) (hasType_v0 hV4)))
        (hasType_v0 hV4))
  have hh : HasType cocSpec _ (v 0) (andBody (v 2) (v 1)) :=
    hasType_conv_lo 4 0 (hasType_v0 hV3) hBody3 rfl
  have hhB : HasType cocSpec _ (.app (v 0) (v 1))
      (arrow (arrow (v 2) (arrow (v 1) (v 1))) (v 1)) := HasType.app hh hB3
  have hV4 : ValidCtx cocSpec [v 2, .app (.app AndC (v 1)) (v 0), starT, starT] := .cons hV3 hA3
  have hB4 := hasType_v2 hV4
  have hV5 : ValidCtx cocSpec [v 2, v 2, .app (.app AndC (v 1)) (v 0), starT, starT] :=
    .cons hV4 hB4
  have hproj : HasType cocSpec _ (.lam (v 2) (.lam (v 2) (v 0)))
      (arrow (v 2) (arrow (v 1) (v 1))) :=
    hasType_lam_arrow (cube_rSS true true true) hA3
      (hasType_arrow (cube_rSS true true true) hB3 hB3)
      (hasType_lam_arrow (cube_rSS true true true) hB4 hB4 (hasType_v0 hV5))
  have hres := hasType_app_arrow hhB hproj
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hAnd2 hB2 hres
  have hpiB : HasType cocSpec [starT]
      (.pi starT (arrow (.app (.app AndC (v 1)) (v 0)) (v 0))) starT :=
    .pi (cube_rBS true true) hS1 (hasType_arrow (cube_rSS true true true) hAnd2 hB2)
  exact .lam (.lam hlamH hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-- `OrC : ⋆ → ⋆ → ⋆` in `CoC`. -/
theorem coc_orC_typed : HasType cocSpec [] OrC (arrow starT (arrow starT starT)) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hS2 := hasType_star hV2
  have hV3 : ValidCtx cocSpec [starT, starT, starT] := .cons hV2 hS2
  have hP := hasType_v0 hV3
  have hB := hasType_v1 hV3
  have hA := hasType_v2 hV3
  have hbody : HasType cocSpec [starT, starT] (orBody (v 1) (v 0)) starT :=
    .pi (cube_rBS true true) hS2
      (hasType_arrow (cube_rSS true true true)
        (hasType_arrow (cube_rSS true true true) hA hP)
        (hasType_arrow (cube_rSS true true true)
          (hasType_arrow (cube_rSS true true true) hB hP) hP))
  exact hasType_lam_arrow (cube_rBB true true) hS0 (hasType_arrow (cube_rBB true true) hS0 hS0)
    (hasType_lam_arrow (cube_rBB true true) hS1 hS1 hbody)

/-- Helper: `OrC A B : ⋆` whenever `A : ⋆` and `B : ⋆` in any `CoC` context `Γ`. -/
theorem coc_orApp_typed {Γ : Ctx CubeSort} {A B : PTerm CubeSort}
    (hA : HasType cocSpec Γ A starT) (hB : HasType cocSpec Γ B starT) :
    HasType cocSpec Γ (.app (.app OrC A) B) starT := by
  have hOr : HasType cocSpec Γ OrC (arrow starT (arrow starT starT)) :=
    hasType_weaken_closed (pts_ctx_valid hA) coc_orC_typed
  exact hasType_app_arrow (hasType_app_arrow hOr hA) hB

/-- `orInl : ∀ A:⋆. ∀ B:⋆. A → OrC A B` in `CoC`. -/
theorem coc_orInl_typed :
    HasType cocSpec [] orInl
      (.pi starT (.pi starT (arrow (v 1) (.app (.app OrC (v 1)) (v 0))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hA2 := hasType_v1 hV2
  have hB2 := hasType_v0 hV2
  have hOr2 := coc_orApp_typed hA2 hB2
  have hV3 : ValidCtx cocSpec [v 1, starT, starT] := .cons hV2 hA2
  have hS3 := hasType_star hV3
  have hV4 : ValidCtx cocSpec [starT, v 1, starT, starT] := .cons hV3 hS3
  have hP4 := hasType_v0 hV4
  have hB4 := hasType_v2 hV4
  have hA4 := hasType_v3 hV4
  have hfTy : HasType cocSpec _ (arrow (v 3) (v 0)) starT :=
    hasType_arrow (cube_rSS true true true) hA4 hP4
  have hgTy : HasType cocSpec _ (arrow (v 2) (v 0)) starT :=
    hasType_arrow (cube_rSS true true true) hB4 hP4
  have hV5 : ValidCtx cocSpec [arrow (v 3) (v 0), starT, v 1, starT, starT] := .cons hV4 hfTy
  have hP5 := hasType_v1 hV5
  have hB5 := hasType_v3 hV5
  have hgTy5 : HasType cocSpec _ (arrow (v 3) (v 1)) starT :=
    hasType_arrow (cube_rSS true true true) hB5 hP5
  have hV6 : ValidCtx cocSpec
      [arrow (v 3) (v 1), arrow (v 3) (v 0), starT, v 1, starT, starT] := .cons hV5 hgTy5
  have hfa : HasType cocSpec _ (.app (v 1) (v 3)) (v 2) :=
    hasType_app_arrow (hasType_v1 hV6) (hasType_v3 hV6)
  have hlamG := hasType_lam_arrow (cube_rSS true true true) hgTy5 hP5 hfa
  have hlamF := hasType_lam_arrow (cube_rSS true true true) hfTy
    (hasType_arrow (cube_rSS true true true) hgTy hP4) hlamG
  have hBodyTy : HasType cocSpec [v 1, starT, starT] (orBody (v 2) (v 1)) starT :=
    .pi (cube_rBS true true) hS3
      (hasType_arrow (cube_rSS true true true) hfTy
        (hasType_arrow (cube_rSS true true true) hgTy hP4))
  have hlamP : HasType cocSpec [v 1, starT, starT] _ (.app (.app OrC (v 2)) (v 1)) :=
    hasType_conv_lo 0 4 (.lam hlamF hBodyTy) (coc_orApp_typed (hasType_v2 hV3) (hasType_v1 hV3)) rfl
  have hlamA := hasType_lam_arrow (cube_rSS true true true) hA2 hOr2 hlamP
  have hpiB : HasType cocSpec [starT]
      (.pi starT (arrow (v 1) (.app (.app OrC (v 1)) (v 0)))) starT :=
    .pi (cube_rBS true true) hS1 (hasType_arrow (cube_rSS true true true) hA2 hOr2)
  exact .lam (.lam hlamA hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-- `orInr : ∀ A:⋆. ∀ B:⋆. B → OrC A B` in `CoC`. -/
theorem coc_orInr_typed :
    HasType cocSpec [] orInr
      (.pi starT (.pi starT (arrow (v 0) (.app (.app OrC (v 1)) (v 0))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hA2 := hasType_v1 hV2
  have hB2 := hasType_v0 hV2
  have hOr2 := coc_orApp_typed hA2 hB2
  have hV3 : ValidCtx cocSpec [v 0, starT, starT] := .cons hV2 hB2
  have hS3 := hasType_star hV3
  have hV4 : ValidCtx cocSpec [starT, v 0, starT, starT] := .cons hV3 hS3
  have hP4 := hasType_v0 hV4
  have hB4 := hasType_v2 hV4
  have hA4 := hasType_v3 hV4
  have hfTy : HasType cocSpec _ (arrow (v 3) (v 0)) starT :=
    hasType_arrow (cube_rSS true true true) hA4 hP4
  have hgTy : HasType cocSpec _ (arrow (v 2) (v 0)) starT :=
    hasType_arrow (cube_rSS true true true) hB4 hP4
  have hV5 : ValidCtx cocSpec [arrow (v 3) (v 0), starT, v 0, starT, starT] := .cons hV4 hfTy
  have hP5 := hasType_v1 hV5
  have hB5 := hasType_v3 hV5
  have hgTy5 : HasType cocSpec _ (arrow (v 3) (v 1)) starT :=
    hasType_arrow (cube_rSS true true true) hB5 hP5
  have hV6 : ValidCtx cocSpec
      [arrow (v 3) (v 1), arrow (v 3) (v 0), starT, v 0, starT, starT] := .cons hV5 hgTy5
  have hgb : HasType cocSpec _ (.app (v 0) (v 3)) (v 2) :=
    hasType_app_arrow (hasType_v0 hV6) (hasType_v3 hV6)
  have hlamG := hasType_lam_arrow (cube_rSS true true true) hgTy5 hP5 hgb
  have hlamF := hasType_lam_arrow (cube_rSS true true true) hfTy
    (hasType_arrow (cube_rSS true true true) hgTy hP4) hlamG
  have hBodyTy : HasType cocSpec [v 0, starT, starT] (orBody (v 2) (v 1)) starT :=
    .pi (cube_rBS true true) hS3
      (hasType_arrow (cube_rSS true true true) hfTy
        (hasType_arrow (cube_rSS true true true) hgTy hP4))
  have hlamP : HasType cocSpec [v 0, starT, starT] _ (.app (.app OrC (v 2)) (v 1)) :=
    hasType_conv_lo 0 4 (.lam hlamF hBodyTy) (coc_orApp_typed (hasType_v2 hV3) (hasType_v1 hV3)) rfl
  have hlamB := hasType_lam_arrow (cube_rSS true true true) hB2 hOr2 hlamP
  have hpiB : HasType cocSpec [starT]
      (.pi starT (arrow (v 0) (.app (.app OrC (v 1)) (v 0)))) starT :=
    .pi (cube_rBS true true) hS1 (hasType_arrow (cube_rSS true true true) hB2 hOr2)
  exact .lam (.lam hlamB hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-- `orElim : ∀ A:⋆. ∀ B:⋆. ∀ P:⋆. OrC A B → (A → P) → (B → P) → P` in `CoC`. -/
theorem coc_orElim_typed :
    HasType cocSpec [] orElim
      (.pi starT (.pi starT (.pi starT
        (arrow (.app (.app OrC (v 2)) (v 1))
          (arrow (arrow (v 2) (v 0)) (arrow (arrow (v 1) (v 0)) (v 0))))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, starT] := .cons hV1 hS1
  have hS2 := hasType_star hV2
  have hV3 : ValidCtx cocSpec [starT, starT, starT] := .cons hV2 hS2
  have hP3 := hasType_v0 hV3
  have hB3 := hasType_v1 hV3
  have hA3 := hasType_v2 hV3
  have hOr3 := coc_orApp_typed hA3 hB3
  have hf3 := hasType_arrow (cube_rSS true true true) hA3 hP3
  have hg3 := hasType_arrow (cube_rSS true true true) hB3 hP3
  have hV4 : ValidCtx cocSpec [.app (.app OrC (v 2)) (v 1), starT, starT, starT] :=
    .cons hV3 hOr3
  have hP4 := hasType_v1 hV4
  have hB4 := hasType_v2 hV4
  have hA4 := hasType_v3 hV4
  have hf4 := hasType_arrow (cube_rSS true true true) hA4 hP4
  have hg4 := hasType_arrow (cube_rSS true true true) hB4 hP4
  have hV5 : ValidCtx cocSpec
      [arrow (v 3) (v 1), .app (.app OrC (v 2)) (v 1), starT, starT, starT] := .cons hV4 hf4
  have hP5 := hasType_v2 hV5
  have hB5 := hasType_v3 hV5
  have hg5 := hasType_arrow (cube_rSS true true true) hB5 hP5
  let Γ6 : Ctx CubeSort :=
    [arrow (v 3) (v 2), arrow (v 3) (v 1), .app (.app OrC (v 2)) (v 1), starT, starT, starT]
  have hV6 : ValidCtx cocSpec Γ6 := .cons hV5 hg5
  have hBody6 : HasType cocSpec Γ6 (orBody (v 5) (v 4)) starT := by
    have hS6 := hasType_star hV6
    have hV7 : ValidCtx cocSpec (starT :: Γ6) := .cons hV6 hS6
    have hQ := hasType_v0 hV7
    have hB7 : HasType cocSpec (starT :: Γ6) (v 5) starT :=
      .var hV7 (.succ (.succ (.succ (.succ (.succ .zero)))))
    have hA7 : HasType cocSpec (starT :: Γ6) (v 6) starT :=
      .var hV7 (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    exact .pi (cube_rBS true true) hS6
      (hasType_arrow (cube_rSS true true true)
        (hasType_arrow (cube_rSS true true true) hA7 hQ)
        (hasType_arrow (cube_rSS true true true)
          (hasType_arrow (cube_rSS true true true) hB7 hQ) hQ))
  have hh6 : HasType cocSpec Γ6 (v 2) (orBody (v 5) (v 4)) :=
    hasType_conv_lo 4 0 (hasType_v2 hV6) hBody6 rfl
  have hhP : HasType cocSpec Γ6 (.app (v 2) (v 3))
      (arrow (arrow (v 5) (v 3)) (arrow (arrow (v 4) (v 3)) (v 3))) :=
    HasType.app hh6 (hasType_v3 hV6)
  have hf6 : HasType cocSpec Γ6 (v 1) (arrow (v 5) (v 3)) := hasType_v1 hV6
  have hg6 : HasType cocSpec Γ6 (v 0) (arrow (v 4) (v 3)) := hasType_v0 hV6
  have hres : HasType cocSpec Γ6 (.app (.app (.app (v 2) (v 3)) (v 1)) (v 0)) (v 3) :=
    hasType_app_arrow (hasType_app_arrow hhP hf6) hg6
  have hlamG := hasType_lam_arrow (cube_rSS true true true) hg5 hP5 hres
  have hlamF := hasType_lam_arrow (cube_rSS true true true) hf4
    (hasType_arrow (cube_rSS true true true) hg4 hP4) hlamG
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hOr3
    (hasType_arrow (cube_rSS true true true) hf3
      (hasType_arrow (cube_rSS true true true) hg3 hP3)) hlamF
  have hpiP : HasType cocSpec [starT, starT] _ starT :=
    .pi (cube_rBS true true) hS2
      (hasType_arrow (cube_rSS true true true) hOr3
        (hasType_arrow (cube_rSS true true true) hf3
          (hasType_arrow (cube_rSS true true true) hg3 hP3)))
  have hpiB : HasType cocSpec [starT] _ starT := .pi (cube_rBS true true) hS1 hpiP
  exact .lam (.lam (.lam hlamH hpiP) hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-- `ExistsC : Π A:⋆. (A → ⋆) → ⋆` in `CoC`. -/
theorem coc_existsC_typed :
    HasType cocSpec [] ExistsC (.pi starT (arrow (arrow (v 0) starT) starT)) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hA1 := hasType_v0 hV1
  have hPred1 : HasType cocSpec [starT] (arrow (v 0) starT) boxT :=
    hasType_arrow (cube_rSB true true) hA1 hS1
  have hV2 : ValidCtx cocSpec [arrow (v 0) starT, starT] := .cons hV1 hPred1
  have hS2 := hasType_star hV2
  have hV3 : ValidCtx cocSpec [starT, arrow (v 0) starT, starT] := .cons hV2 hS2
  have hP3 := hasType_v0 hV3
  have hA3 := hasType_v2 hV3
  have hV4 : ValidCtx cocSpec [v 2, starT, arrow (v 0) starT, starT] := .cons hV3 hA3
  have hBx : HasType cocSpec _ (.app (v 2) (v 0)) starT :=
    hasType_app_arrow (hasType_v2 hV4) (hasType_v0 hV4)
  have hP4 := hasType_v1 hV4
  have hkTy : HasType cocSpec [starT, arrow (v 0) starT, starT]
      (.pi (v 2) (arrow (.app (v 2) (v 0)) (v 1))) starT :=
    .pi (cube_rSS true true true) hA3 (hasType_arrow (cube_rSS true true true) hBx hP4)
  have hbody : HasType cocSpec [arrow (v 0) starT, starT] (existsBody (v 1) (v 0)) starT :=
    .pi (cube_rBS true true) hS2 (hasType_arrow (cube_rSS true true true) hkTy hP3)
  have hlamB := hasType_lam_arrow (cube_rBB true true) hPred1 hS1 hbody
  have hpiA : HasType cocSpec [] (.pi starT (arrow (arrow (v 0) starT) starT)) boxT :=
    .pi (cube_rBB true true) hS0 (hasType_arrow (cube_rBB true true) hPred1 hS1)
  exact .lam hlamB hpiA

/-- Helper: `ExistsC A B : ⋆` whenever `A : ⋆` and `B : A → ⋆` in any `CoC` context `Γ`. -/
theorem coc_existsApp_typed {Γ : Ctx CubeSort} {A B : PTerm CubeSort}
    (hA : HasType cocSpec Γ A starT) (hB : HasType cocSpec Γ B (arrow A starT)) :
    HasType cocSpec Γ (.app (.app ExistsC A) B) starT := by
  have hEx : HasType cocSpec Γ ExistsC (.pi starT (arrow (arrow (v 0) starT) starT)) :=
    hasType_weaken_closed (pts_ctx_valid hA) coc_existsC_typed
  have hExA : HasType cocSpec Γ (.app ExistsC A) (arrow (arrow A starT) starT) := by
    have h := HasType.app hEx hA
    simpa [subst0, arrow, subst, ren, upRen, upSub, shift1, consSub] using h
  exact hasType_app_arrow hExA hB

/-- `existsIntro : ∀ A:⋆. ∀ B:(A→⋆). ∀ a:A. B a → ExistsC A B` in `CoC`. -/
theorem coc_existsIntro_typed :
    HasType cocSpec [] existsIntro
      (.pi starT (.pi (arrow (v 0) starT)
        (.pi (v 1) (arrow (.app (v 1) (v 0)) (.app (.app ExistsC (v 2)) (v 1)))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hA1 := hasType_v0 hV1
  have hPred1 := hasType_arrow (cube_rSB true true) hA1 hS1
  have hV2 : ValidCtx cocSpec [arrow (v 0) starT, starT] := .cons hV1 hPred1
  have hA2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, arrow (v 0) starT, starT] := .cons hV2 hA2
  have hBa3 : HasType cocSpec _ (.app (v 1) (v 0)) starT :=
    hasType_app_arrow (hasType_v1 hV3) (hasType_v0 hV3)
  have hEx3 := coc_existsApp_typed (hasType_v2 hV3) (hasType_v1 hV3)
  have hV4 : ValidCtx cocSpec [.app (v 1) (v 0), v 1, arrow (v 0) starT, starT] :=
    .cons hV3 hBa3
  have hS4 := hasType_star hV4
  have hV5 : ValidCtx cocSpec [starT, .app (v 1) (v 0), v 1, arrow (v 0) starT, starT] :=
    .cons hV4 hS4
  have hP5 := hasType_v0 hV5
  have hA5 := hasType_v4 hV5
  have hV6k : ValidCtx cocSpec
      [v 4, starT, .app (v 1) (v 0), v 1, arrow (v 0) starT, starT] := .cons hV5 hA5
  have hBx6 : HasType cocSpec _ (.app (v 4) (v 0)) starT :=
    hasType_app_arrow (hasType_v4 hV6k) (hasType_v0 hV6k)
  have hkTy5 : HasType cocSpec _ (.pi (v 4) (arrow (.app (v 4) (v 0)) (v 1))) starT :=
    .pi (cube_rSS true true true) hA5
      (hasType_arrow (cube_rSS true true true) hBx6 (hasType_v1 hV6k))
  let Γ6 : Ctx CubeSort :=
    [.pi (v 4) (arrow (.app (v 4) (v 0)) (v 1)),
     starT, .app (v 1) (v 0), v 1, arrow (v 0) starT, starT]
  have hV6 : ValidCtx cocSpec Γ6 := .cons hV5 hkTy5
  have hk6 : HasType cocSpec Γ6 (v 0) (.pi (v 5) (arrow (.app (v 5) (v 0)) (v 2))) :=
    hasType_v0 hV6
  have ha6 : HasType cocSpec Γ6 (v 3) (v 5) := hasType_v3 hV6
  have hha6 : HasType cocSpec Γ6 (v 2) (.app (v 4) (v 3)) := hasType_v2 hV6
  have hka6 : HasType cocSpec Γ6 (.app (v 0) (v 3)) (arrow (.app (v 4) (v 3)) (v 1)) :=
    HasType.app hk6 ha6
  have hres6 : HasType cocSpec Γ6 (.app (.app (v 0) (v 3)) (v 2)) (v 1) :=
    hasType_app_arrow hka6 hha6
  have hlamK := hasType_lam_arrow (cube_rSS true true true) hkTy5 hP5 hres6
  have hBody4 : HasType cocSpec _ (existsBody (v 3) (v 2)) starT :=
    .pi (cube_rBS true true) hS4 (hasType_arrow (cube_rSS true true true) hkTy5 hP5)
  have hEx4 := coc_existsApp_typed (hasType_v3 hV4) (hasType_v2 hV4)
  have hlamP : HasType cocSpec _ _ (.app (.app ExistsC (v 3)) (v 2)) :=
    hasType_conv_lo 0 4 (.lam hlamK hBody4) hEx4 rfl
  have hlamHa := hasType_lam_arrow (cube_rSS true true true) hBa3 hEx3 hlamP
  have hpiA2 : HasType cocSpec [arrow (v 0) starT, starT] _ starT :=
    .pi (cube_rSS true true true) hA2 (hasType_arrow (cube_rSS true true true) hBa3 hEx3)
  have hpiB1 : HasType cocSpec [starT] _ starT := .pi (cube_rBS true true) hPred1 hpiA2
  exact .lam (.lam (.lam hlamHa hpiA2) hpiB1) (.pi (cube_rBS true true) hS0 hpiB1)

/-- `existsElim : ∀ A:⋆. ∀ B:(A→⋆). ∀ P:⋆. ExistsC A B → (∀ x:A. B x → P) → P` in `CoC`. -/
theorem coc_existsElim_typed :
    HasType cocSpec [] existsElim
      (.pi starT (.pi (arrow (v 0) starT) (.pi starT
        (arrow (.app (.app ExistsC (v 2)) (v 1))
          (arrow (.pi (v 2) (arrow (.app (v 2) (v 0)) (v 1))) (v 0)))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hA1 := hasType_v0 hV1
  have hPred1 := hasType_arrow (cube_rSB true true) hA1 hS1
  have hV2 : ValidCtx cocSpec [arrow (v 0) starT, starT] := .cons hV1 hPred1
  have hS2 := hasType_star hV2
  have hV3 : ValidCtx cocSpec [starT, arrow (v 0) starT, starT] := .cons hV2 hS2
  have hP3 := hasType_v0 hV3
  have hB3 := hasType_v1 hV3
  have hA3 := hasType_v2 hV3
  have hEx3 := coc_existsApp_typed hA3 hB3
  have hV4x : ValidCtx cocSpec [v 2, starT, arrow (v 0) starT, starT] := .cons hV3 hA3
  have hkTy3 : HasType cocSpec _ (.pi (v 2) (arrow (.app (v 2) (v 0)) (v 1))) starT :=
    .pi (cube_rSS true true true) hA3
      (hasType_arrow (cube_rSS true true true)
        (hasType_app_arrow (hasType_v2 hV4x) (hasType_v0 hV4x)) (hasType_v1 hV4x))
  have hV4 : ValidCtx cocSpec
      [.app (.app ExistsC (v 2)) (v 1), starT, arrow (v 0) starT, starT] := .cons hV3 hEx3
  have hP4 := hasType_v1 hV4
  have hA4 := hasType_v3 hV4
  have hV5x : ValidCtx cocSpec
      [v 3, .app (.app ExistsC (v 2)) (v 1), starT, arrow (v 0) starT, starT] := .cons hV4 hA4
  have hkTy4 : HasType cocSpec _ (.pi (v 3) (arrow (.app (v 3) (v 0)) (v 2))) starT :=
    .pi (cube_rSS true true true) hA4
      (hasType_arrow (cube_rSS true true true)
        (hasType_app_arrow (hasType_v3 hV5x) (hasType_v0 hV5x)) (hasType_v2 hV5x))
  let Γ5 : Ctx CubeSort :=
    [.pi (v 3) (arrow (.app (v 3) (v 0)) (v 2)),
     .app (.app ExistsC (v 2)) (v 1), starT, arrow (v 0) starT, starT]
  have hV5 : ValidCtx cocSpec Γ5 := .cons hV4 hkTy4
  have hBody5 : HasType cocSpec Γ5 (existsBody (v 4) (v 3)) starT := by
    have hS5 := hasType_star hV5
    have hV6 : ValidCtx cocSpec (starT :: Γ5) := .cons hV5 hS5
    have hA6 : HasType cocSpec (starT :: Γ5) (v 5) starT :=
      .var hV6 (.succ (.succ (.succ (.succ (.succ .zero)))))
    have hV7 : ValidCtx cocSpec (v 5 :: starT :: Γ5) := .cons hV6 hA6
    have hB7 : HasType cocSpec (v 5 :: starT :: Γ5) (v 5) (arrow (v 6) starT) :=
      .var hV7 (.succ (.succ (.succ (.succ (.succ .zero)))))
    exact .pi (cube_rBS true true) hS5
      (hasType_arrow (cube_rSS true true true)
        (.pi (cube_rSS true true true) hA6
          (hasType_arrow (cube_rSS true true true)
            (hasType_app_arrow hB7 (hasType_v0 hV7)) (hasType_v1 hV7)))
        (hasType_v0 hV6))
  have hh5 : HasType cocSpec Γ5 (v 1) (existsBody (v 4) (v 3)) :=
    hasType_conv_lo 4 0 (hasType_v1 hV5) hBody5 rfl
  have hhP := HasType.app hh5 (hasType_v2 hV5)
  have hres : HasType cocSpec Γ5 (.app (.app (v 1) (v 2)) (v 0)) (v 2) :=
    hasType_app_arrow hhP (hasType_v0 hV5)
  have hlamK := hasType_lam_arrow (cube_rSS true true true) hkTy4 hP4 hres
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hEx3
    (hasType_arrow (cube_rSS true true true) hkTy3 hP3) hlamK
  have hpiP : HasType cocSpec [arrow (v 0) starT, starT] _ starT :=
    .pi (cube_rBS true true) hS2
      (hasType_arrow (cube_rSS true true true) hEx3
        (hasType_arrow (cube_rSS true true true) hkTy3 hP3))
  have hpiB : HasType cocSpec [starT] _ starT := .pi (cube_rBS true true) hPred1 hpiP
  exact .lam (.lam (.lam hlamH hpiP) hpiB) (.pi (cube_rBS true true) hS0 hpiB)

/-! ## 3. Impredicative Leibniz Equality (`EqC`) in `CoC` -/

/-- Open impredicative Leibniz equality body `∀ P : (A → ⋆). P x → P y`. -/
def eqBody (A x y : PTerm CubeSort) : PTerm CubeSort :=
  .pi (arrow A starT) (arrow (.app (v 0) (shift1 x)) (.app (v 0) (shift1 y)))

/-- Closed `CoC` Leibniz equality `EqC := λ A:⋆. λ x:A. λ y:A. ∀ P:(A → ⋆). P x → P y`. -/
def EqC : PTerm CubeSort :=
  .lam starT (.lam (v 0) (.lam (v 1) (eqBody (v 2) (v 1) (v 0))))

/-- The kind of Leibniz equality: `Π A:⋆. A → A → ⋆`. -/
def EqCType : PTerm CubeSort := .pi starT (arrow (v 0) (arrow (v 0) starT))

/-- Reflexivity of Leibniz equality: `λ A:⋆. λ x:A. λ P:(A→⋆). λ h:(P x). h`. -/
def eqRefl : PTerm CubeSort :=
  .lam starT (.lam (v 0) (.lam (arrow (v 1) starT) (.lam (.app (v 0) (v 1)) (v 0))))

/-- Leibniz substitution / transport:
`λ A:⋆. λ P:(A→⋆). λ x:A. λ y:A. λ e:(EqC A x y). λ h:(P x). e P h`. -/
def eqSubst : PTerm CubeSort :=
  .lam starT (.lam (arrow (v 0) starT) (.lam (v 1) (.lam (v 2)
    (.lam (.app (.app (.app EqC (v 3)) (v 1)) (v 0))
      (.lam (.app (v 3) (v 2))
        (.app (.app (v 1) (v 4)) (v 0)))))))

/-- Symmetry of Leibniz equality via the impredicative predicate `λ z:A. EqC A z x`:
`λ A:⋆. λ x:A. λ y:A. λ e:(EqC A x y). e (λ z:A. EqC A z x) (eqRefl A x)`. -/
def eqSymm : PTerm CubeSort :=
  .lam starT (.lam (v 0) (.lam (v 1)
    (.lam (.app (.app (.app EqC (v 2)) (v 1)) (v 0))
      (.app (.app (v 0) (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3))))
        (.app (.app eqRefl (v 3)) (v 2))))))

/-- Transitivity of Leibniz equality:
`λ A:⋆. λ x:A. λ y:A. λ z:A. λ e₁:(EqC A x y). λ e₂:(EqC A y z). λ P:(A→⋆). λ h:(P x). e₂ P (e₁ P h)`. -/
def eqTrans : PTerm CubeSort :=
  .lam starT (.lam (v 0) (.lam (v 1) (.lam (v 2)
    (.lam (.app (.app (.app EqC (v 3)) (v 2)) (v 1))
      (.lam (.app (.app (.app EqC (v 4)) (v 2)) (v 1))
        (.lam (arrow (v 5) starT)
          (.lam (.app (v 0) (v 5))
            (.app (.app (v 2) (v 1)) (.app (.app (v 3) (v 1)) (v 0))))))))))

/-- `EqC : Π A:⋆. A → A → ⋆` in `CoC` (crucially uses `(⋆, □)`, `(□, ⋆)`, and `(□, □)`!). -/
theorem coc_eqC_typed : HasType cocSpec [] EqC EqCType := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hA1 := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hA1
  have hS2 := hasType_star hV2
  have hA2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, v 0, starT] := .cons hV2 hA2
  have hS3 := hasType_star hV3
  have hA3 := hasType_v2 hV3
  have hPred3 : HasType cocSpec [v 1, v 0, starT] (arrow (v 2) starT) boxT :=
    hasType_arrow (cube_rSB true true) hA3 hS3
  have hV4 : ValidCtx cocSpec [arrow (v 2) starT, v 1, v 0, starT] := .cons hV3 hPred3
  have hPx : HasType cocSpec _ (.app (v 0) (v 2)) starT :=
    hasType_app_arrow (hasType_v0 hV4) (hasType_v2 hV4)
  have hPy : HasType cocSpec _ (.app (v 0) (v 1)) starT :=
    hasType_app_arrow (hasType_v0 hV4) (hasType_v1 hV4)
  have hbody : HasType cocSpec [v 1, v 0, starT] (eqBody (v 2) (v 1) (v 0)) starT :=
    .pi (cube_rBS true true) hPred3 (hasType_arrow (cube_rSS true true true) hPx hPy)
  have hlamY := hasType_lam_arrow (cube_rSB true true) hA2 hS2 hbody
  have hlamX := hasType_lam_arrow (cube_rSB true true) hA1
    (hasType_arrow (cube_rSB true true) hA1 hS1) hlamY
  have hEqKind : HasType cocSpec [] EqCType boxT :=
    .pi (cube_rBB true true) hS0
      (hasType_arrow (cube_rSB true true) hA1 (hasType_arrow (cube_rSB true true) hA1 hS1))
  exact .lam hlamX hEqKind

/-- Helper: `EqC A x y : ⋆` whenever `A : ⋆`, `x : A`, `y : A` in any `CoC` context `Γ`. -/
theorem coc_eqApp_typed {Γ : Ctx CubeSort} {A x y : PTerm CubeSort}
    (hA : HasType cocSpec Γ A starT) (hx : HasType cocSpec Γ x A) (hy : HasType cocSpec Γ y A) :
    HasType cocSpec Γ (.app (.app (.app EqC A) x) y) starT := by
  have hEq : HasType cocSpec Γ EqC EqCType :=
    hasType_weaken_closed (pts_ctx_valid hA) coc_eqC_typed
  have hEqA : HasType cocSpec Γ (.app EqC A) (arrow A (arrow A starT)) := by
    have h := HasType.app hEq hA
    simpa [subst0, arrow, subst, ren, upRen, upSub, shift1, consSub] using h
  exact hasType_app_arrow (hasType_app_arrow hEqA hx) hy

/-- `eqRefl : ∀ A:⋆. ∀ x:A. EqC A x x` in `CoC`. -/
theorem coc_eqRefl_typed :
    HasType cocSpec [] eqRefl
      (.pi starT (.pi (v 0) (.app (.app (.app EqC (v 1)) (v 0)) (v 0)))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hA1 := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hA1
  have hS2 := hasType_star hV2
  have hA2 := hasType_v1 hV2
  have hx2 := hasType_v0 hV2
  have hPred2 := hasType_arrow (cube_rSB true true) hA2 hS2
  have hV3 : ValidCtx cocSpec [arrow (v 1) starT, v 0, starT] := .cons hV2 hPred2
  have hPx3 : HasType cocSpec _ (.app (v 0) (v 1)) starT :=
    hasType_app_arrow (hasType_v0 hV3) (hasType_v1 hV3)
  have hV4 : ValidCtx cocSpec [.app (v 0) (v 1), arrow (v 1) starT, v 0, starT] := .cons hV3 hPx3
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hPx3 hPx3 (hasType_v0 hV4)
  have hBody2 : HasType cocSpec [v 0, starT] (eqBody (v 1) (v 0) (v 0)) starT :=
    .pi (cube_rBS true true) hPred2 (hasType_arrow (cube_rSS true true true) hPx3 hPx3)
  have hEq2 := coc_eqApp_typed hA2 hx2 hx2
  have hlamP : HasType cocSpec [v 0, starT] _ (.app (.app (.app EqC (v 1)) (v 0)) (v 0)) :=
    hasType_conv_lo 0 6 (.lam hlamH hBody2) hEq2 rfl
  have hpiX : HasType cocSpec [starT]
      (.pi (v 0) (.app (.app (.app EqC (v 1)) (v 0)) (v 0))) starT :=
    .pi (cube_rSS true true true) hA1 hEq2
  exact .lam (.lam hlamP hpiX) (.pi (cube_rBS true true) hS0 hpiX)

/-- `eqSubst : ∀ A:⋆. ∀ P:(A→⋆). ∀ x:A. ∀ y:A. EqC A x y → P x → P y` in `CoC`. -/
theorem coc_eqSubst_typed :
    HasType cocSpec [] eqSubst
      (.pi starT (.pi (arrow (v 0) starT) (.pi (v 1) (.pi (v 2)
        (arrow (.app (.app (.app EqC (v 3)) (v 1)) (v 0))
          (arrow (.app (v 2) (v 1)) (.app (v 2) (v 0)))))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hS1 := hasType_star hV1
  have hA1 := hasType_v0 hV1
  have hPred1 := hasType_arrow (cube_rSB true true) hA1 hS1
  have hV2 : ValidCtx cocSpec [arrow (v 0) starT, starT] := .cons hV1 hPred1
  have hA2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, arrow (v 0) starT, starT] := .cons hV2 hA2
  have hA3 := hasType_v2 hV3
  let Γ4 : Ctx CubeSort := [v 2, v 1, arrow (v 0) starT, starT]
  have hV4 : ValidCtx cocSpec Γ4 := .cons hV3 hA3
  have hA4 : HasType cocSpec Γ4 (v 3) starT := hasType_v3 hV4
  have hP4 : HasType cocSpec Γ4 (v 2) (arrow (v 3) starT) := hasType_v2 hV4
  have hx4 : HasType cocSpec Γ4 (v 1) (v 3) := hasType_v1 hV4
  have hy4 : HasType cocSpec Γ4 (v 0) (v 3) := hasType_v0 hV4
  have hEq4 := coc_eqApp_typed hA4 hx4 hy4
  have hPx4 := hasType_app_arrow hP4 hx4
  have hPy4 := hasType_app_arrow hP4 hy4
  let Γ5 : Ctx CubeSort := (.app (.app (.app EqC (v 3)) (v 1)) (v 0)) :: Γ4
  have hV5 : ValidCtx cocSpec Γ5 := .cons hV4 hEq4
  have hP5 : HasType cocSpec Γ5 (v 3) (arrow (v 4) starT) := hasType_v3 hV5
  have hx5 : HasType cocSpec Γ5 (v 2) (v 4) := hasType_v2 hV5
  have hy5 : HasType cocSpec Γ5 (v 1) (v 4) := hasType_v1 hV5
  have hPx5 := hasType_app_arrow hP5 hx5
  have hPy5 := hasType_app_arrow hP5 hy5
  let Γ6 : Ctx CubeSort := (.app (v 3) (v 2)) :: Γ5
  have hV6 : ValidCtx cocSpec Γ6 := .cons hV5 hPx5
  have hBody6 : HasType cocSpec Γ6 (eqBody (v 5) (v 3) (v 2)) starT := by
    have hS6 := hasType_star hV6
    have hA6 : HasType cocSpec Γ6 (v 5) starT :=
      .var hV6 (.succ (.succ (.succ (.succ (.succ .zero)))))
    have hPred6 := hasType_arrow (cube_rSB true true) hA6 hS6
    have hV7 : ValidCtx cocSpec (arrow (v 5) starT :: Γ6) := .cons hV6 hPred6
    have hP7 : HasType cocSpec (arrow (v 5) starT :: Γ6) (v 0) (arrow (v 6) starT) :=
      hasType_v0 hV7
    have hx7 : HasType cocSpec (arrow (v 5) starT :: Γ6) (v 4) (v 6) := hasType_v4 hV7
    have hy7 : HasType cocSpec (arrow (v 5) starT :: Γ6) (v 3) (v 6) := hasType_v3 hV7
    exact .pi (cube_rBS true true) hPred6
      (hasType_arrow (cube_rSS true true true) (hasType_app_arrow hP7 hx7) (hasType_app_arrow hP7 hy7))
  have he6 : HasType cocSpec Γ6 (v 1) (eqBody (v 5) (v 3) (v 2)) :=
    hasType_conv_lo 6 0 (hasType_v1 hV6) hBody6 rfl
  have hP6 : HasType cocSpec Γ6 (v 4) (arrow (v 5) starT) := hasType_v4 hV6
  have heP6 : HasType cocSpec Γ6 (.app (v 1) (v 4)) (arrow (.app (v 4) (v 3)) (.app (v 4) (v 2))) :=
    HasType.app he6 hP6
  have hh6 : HasType cocSpec Γ6 (v 0) (.app (v 4) (v 3)) := hasType_v0 hV6
  have hres6 : HasType cocSpec Γ6 (.app (.app (v 1) (v 4)) (v 0)) (.app (v 4) (v 2)) :=
    hasType_app_arrow heP6 hh6
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hPx5 hPy5 hres6
  have hlamE := hasType_lam_arrow (cube_rSS true true true) hEq4
    (hasType_arrow (cube_rSS true true true) hPx4 hPy4) hlamH
  have hpiY : HasType cocSpec [v 1, arrow (v 0) starT, starT] _ starT :=
    .pi (cube_rSS true true true) hA3
      (hasType_arrow (cube_rSS true true true) hEq4
        (hasType_arrow (cube_rSS true true true) hPx4 hPy4))
  have hpiX : HasType cocSpec [arrow (v 0) starT, starT] _ starT :=
    .pi (cube_rSS true true true) hA2 hpiY
  have hpiP : HasType cocSpec [starT] _ starT := .pi (cube_rBS true true) hPred1 hpiX
  exact .lam (.lam (.lam (.lam hlamE hpiY) hpiX) hpiP) (.pi (cube_rBS true true) hS0 hpiP)

/-- `eqSymm : ∀ A:⋆. ∀ x:A. ∀ y:A. EqC A x y → EqC A y x` in `CoC`. -/
theorem coc_eqSymm_typed :
    HasType cocSpec [] eqSymm
      (.pi starT (.pi (v 0) (.pi (v 1)
        (arrow (.app (.app (.app EqC (v 2)) (v 1)) (v 0))
          (.app (.app (.app EqC (v 2)) (v 0)) (v 1)))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hA1 := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hA1
  have hA2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, v 0, starT] := .cons hV2 hA2
  have hA3 := hasType_v2 hV3
  have hx3 := hasType_v1 hV3
  have hy3 := hasType_v0 hV3
  have hEqXY3 := coc_eqApp_typed hA3 hx3 hy3
  have hEqYX3 := coc_eqApp_typed hA3 hy3 hx3
  let Γ4 : Ctx CubeSort := [.app (.app (.app EqC (v 2)) (v 1)) (v 0), v 1, v 0, starT]
  have hV4 : ValidCtx cocSpec Γ4 := .cons hV3 hEqXY3
  have hS4 := hasType_star hV4
  have hA4 : HasType cocSpec Γ4 (v 3) starT := hasType_v3 hV4
  have hx4 : HasType cocSpec Γ4 (v 2) (v 3) := hasType_v2 hV4
  have hy4 : HasType cocSpec Γ4 (v 1) (v 3) := hasType_v1 hV4
  have hBody4 : HasType cocSpec Γ4 (eqBody (v 3) (v 2) (v 1)) starT := by
    have hPred4 := hasType_arrow (cube_rSB true true) hA4 hS4
    have hV5 : ValidCtx cocSpec (arrow (v 3) starT :: Γ4) := .cons hV4 hPred4
    have hP5 : HasType cocSpec (arrow (v 3) starT :: Γ4) (v 0) (arrow (v 4) starT) := hasType_v0 hV5
    have hx5 : HasType cocSpec (arrow (v 3) starT :: Γ4) (v 3) (v 4) := hasType_v3 hV5
    have hy5 : HasType cocSpec (arrow (v 3) starT :: Γ4) (v 2) (v 4) := hasType_v2 hV5
    exact .pi (cube_rBS true true) hPred4
      (hasType_arrow (cube_rSS true true true) (hasType_app_arrow hP5 hx5) (hasType_app_arrow hP5 hy5))
  have he4 : HasType cocSpec Γ4 (v 0) (eqBody (v 3) (v 2) (v 1)) :=
    hasType_conv_lo 6 0 (hasType_v0 hV4) hBody4 rfl
  have hV5z : ValidCtx cocSpec (v 3 :: Γ4) := .cons hV4 hA4
  have hQbody : HasType cocSpec (v 3 :: Γ4) (.app (.app (.app EqC (v 4)) (v 0)) (v 3)) starT :=
    coc_eqApp_typed (hasType_v4 hV5z) (hasType_v0 hV5z) (hasType_v3 hV5z)
  have hQ : HasType cocSpec Γ4 (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3)))
      (arrow (v 3) starT) :=
    hasType_lam_arrow (cube_rSB true true) hA4 hS4 hQbody
  have heQ : HasType cocSpec Γ4
      (.app (v 0) (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3))))
      (arrow (.app (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3))) (v 2))
        (.app (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3))) (v 1))) :=
    HasType.app he4 hQ
  have hRefl4 : HasType cocSpec Γ4 eqRefl
      (.pi starT (.pi (v 0) (.app (.app (.app EqC (v 1)) (v 0)) (v 0)))) :=
    hasType_weaken_closed hV4 coc_eqRefl_typed
  have hReflA : HasType cocSpec Γ4 (.app eqRefl (v 3))
      (.pi (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 0))) := HasType.app hRefl4 hA4
  have hReflAx : HasType cocSpec Γ4 (.app (.app eqRefl (v 3)) (v 2))
      (.app (.app (.app EqC (v 3)) (v 2)) (v 2)) := HasType.app hReflA hx4
  have hQx : HasType cocSpec Γ4
      (.app (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3))) (v 2)) starT :=
    hasType_app_arrow hQ hx4
  have hReflAx' : HasType cocSpec Γ4 (.app (.app eqRefl (v 3)) (v 2))
      (.app (.lam (v 3) (.app (.app (.app EqC (v 4)) (v 0)) (v 3))) (v 2)) :=
    hasType_conv_lo 0 1 hReflAx hQx rfl
  have hApp := hasType_app_arrow heQ hReflAx'
  have hEqYX4 := coc_eqApp_typed hA4 hy4 hx4
  have hres : HasType cocSpec Γ4 _ (.app (.app (.app EqC (v 3)) (v 1)) (v 2)) :=
    hasType_conv_lo 1 0 hApp hEqYX4 rfl
  have hlamE := hasType_lam_arrow (cube_rSS true true true) hEqXY3 hEqYX3 hres
  have hpiY : HasType cocSpec [v 0, starT] _ starT :=
    .pi (cube_rSS true true true) hA2 (hasType_arrow (cube_rSS true true true) hEqXY3 hEqYX3)
  have hpiX : HasType cocSpec [starT] _ starT := .pi (cube_rSS true true true) hA1 hpiY
  exact .lam (.lam (.lam hlamE hpiY) hpiX) (.pi (cube_rBS true true) hS0 hpiX)

/-- `eqTrans : ∀ A:⋆. ∀ x:A. ∀ y:A. ∀ z:A. EqC A x y → EqC A y z → EqC A x z` in `CoC`. -/
theorem coc_eqTrans_typed :
    HasType cocSpec [] eqTrans
      (.pi starT (.pi (v 0) (.pi (v 1) (.pi (v 2)
        (arrow (.app (.app (.app EqC (v 3)) (v 2)) (v 1))
          (arrow (.app (.app (.app EqC (v 3)) (v 1)) (v 0))
            (.app (.app (.app EqC (v 3)) (v 2)) (v 0)))))))) := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hA1 := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hA1
  have hA2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, v 0, starT] := .cons hV2 hA2
  have hA3 := hasType_v2 hV3
  have hV4 : ValidCtx cocSpec [v 2, v 1, v 0, starT] := .cons hV3 hA3
  have hA4 := hasType_v3 hV4
  have hx4 := hasType_v2 hV4
  have hy4 := hasType_v1 hV4
  have hz4 := hasType_v0 hV4
  have hEqXY4 := coc_eqApp_typed hA4 hx4 hy4
  have hEqYZ4 := coc_eqApp_typed hA4 hy4 hz4
  have hEqXZ4 := coc_eqApp_typed hA4 hx4 hz4
  have hV5 : ValidCtx cocSpec
      [.app (.app (.app EqC (v 3)) (v 2)) (v 1), v 2, v 1, v 0, starT] := .cons hV4 hEqXY4
  have hA5 := hasType_v4 hV5
  have hx5 := hasType_v3 hV5
  have hy5 := hasType_v2 hV5
  have hz5 := hasType_v1 hV5
  have hEqYZ5 := coc_eqApp_typed hA5 hy5 hz5
  have hEqXZ5 := coc_eqApp_typed hA5 hx5 hz5
  let Γ6 : Ctx CubeSort :=
    [.app (.app (.app EqC (v 4)) (v 2)) (v 1),
     .app (.app (.app EqC (v 3)) (v 2)) (v 1), v 2, v 1, v 0, starT]
  have hV6 : ValidCtx cocSpec Γ6 := .cons hV5 hEqYZ5
  have hS6 := hasType_star hV6
  have hA6 : HasType cocSpec Γ6 (v 5) starT :=
    .var hV6 (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hx6 : HasType cocSpec Γ6 (v 4) (v 5) := hasType_v4 hV6
  have hy6 : HasType cocSpec Γ6 (v 3) (v 5) := hasType_v3 hV6
  have hz6 : HasType cocSpec Γ6 (v 2) (v 5) := hasType_v2 hV6
  have hPred6 := hasType_arrow (cube_rSB true true) hA6 hS6
  let Γ7 : Ctx CubeSort := arrow (v 5) starT :: Γ6
  have hV7 : ValidCtx cocSpec Γ7 := .cons hV6 hPred6
  have hP7 : HasType cocSpec Γ7 (v 0) (arrow (v 6) starT) := hasType_v0 hV7
  have hx7 : HasType cocSpec Γ7 (v 5) (v 6) :=
    .var hV7 (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hz7 : HasType cocSpec Γ7 (v 3) (v 6) := hasType_v3 hV7
  have hPx7 : HasType cocSpec Γ7 (.app (v 0) (v 5)) starT := hasType_app_arrow hP7 hx7
  have hPz7 : HasType cocSpec Γ7 (.app (v 0) (v 3)) starT := hasType_app_arrow hP7 hz7
  let Γ8 : Ctx CubeSort := (.app (v 0) (v 5)) :: Γ7
  have hV8 : ValidCtx cocSpec Γ8 := .cons hV7 hPx7
  have hA8 : HasType cocSpec Γ8 (v 7) starT :=
    .var hV8 (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have hPred8 := hasType_arrow (cube_rSB true true) hA8 (hasType_star hV8)
  have hBodyXY8 : HasType cocSpec Γ8 (eqBody (v 7) (v 6) (v 5)) starT := by
    have hV9 : ValidCtx cocSpec (arrow (v 7) starT :: Γ8) := .cons hV8 hPred8
    have hP9 : HasType cocSpec (arrow (v 7) starT :: Γ8) (v 0) (arrow (v 8) starT) := hasType_v0 hV9
    have hx9 : HasType cocSpec (arrow (v 7) starT :: Γ8) (v 7) (v 8) :=
      .var hV9 (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    have hy9 : HasType cocSpec (arrow (v 7) starT :: Γ8) (v 6) (v 8) :=
      .var hV9 (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    exact .pi (cube_rBS true true) hPred8
      (hasType_arrow (cube_rSS true true true) (hasType_app_arrow hP9 hx9) (hasType_app_arrow hP9 hy9))
  have hBodyYZ8 : HasType cocSpec Γ8 (eqBody (v 7) (v 5) (v 4)) starT := by
    have hV9 : ValidCtx cocSpec (arrow (v 7) starT :: Γ8) := .cons hV8 hPred8
    have hP9 : HasType cocSpec (arrow (v 7) starT :: Γ8) (v 0) (arrow (v 8) starT) := hasType_v0 hV9
    have hy9 : HasType cocSpec (arrow (v 7) starT :: Γ8) (v 6) (v 8) :=
      .var hV9 (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    have hz9 : HasType cocSpec (arrow (v 7) starT :: Γ8) (v 5) (v 8) :=
      .var hV9 (.succ (.succ (.succ (.succ (.succ .zero)))))
    exact .pi (cube_rBS true true) hPred8
      (hasType_arrow (cube_rSS true true true) (hasType_app_arrow hP9 hy9) (hasType_app_arrow hP9 hz9))
  have he1 : HasType cocSpec Γ8 (v 3) (eqBody (v 7) (v 6) (v 5)) :=
    hasType_conv_lo 6 0 (hasType_v3 hV8) hBodyXY8 rfl
  have he2 : HasType cocSpec Γ8 (v 2) (eqBody (v 7) (v 5) (v 4)) :=
    hasType_conv_lo 6 0 (hasType_v2 hV8) hBodyYZ8 rfl
  have hP8 : HasType cocSpec Γ8 (v 1) (arrow (v 7) starT) := hasType_v1 hV8
  have he1P : HasType cocSpec Γ8 (.app (v 3) (v 1))
      (arrow (.app (v 1) (v 6)) (.app (v 1) (v 5))) := HasType.app he1 hP8
  have he2P : HasType cocSpec Γ8 (.app (v 2) (v 1))
      (arrow (.app (v 1) (v 5)) (.app (v 1) (v 4))) := HasType.app he2 hP8
  have hh8 : HasType cocSpec Γ8 (v 0) (.app (v 1) (v 6)) := hasType_v0 hV8
  have hPy8 : HasType cocSpec Γ8 (.app (.app (v 3) (v 1)) (v 0)) (.app (v 1) (v 5)) :=
    hasType_app_arrow he1P hh8
  have hPz8 : HasType cocSpec Γ8
      (.app (.app (v 2) (v 1)) (.app (.app (v 3) (v 1)) (v 0))) (.app (v 1) (v 4)) :=
    hasType_app_arrow he2P hPy8
  have hlamH := hasType_lam_arrow (cube_rSS true true true) hPx7 hPz7 hPz8
  have hBodyXZ6 : HasType cocSpec Γ6 (eqBody (v 5) (v 4) (v 2)) starT :=
    .pi (cube_rBS true true) hPred6 (hasType_arrow (cube_rSS true true true) hPx7 hPz7)
  have hEqXZ6 := coc_eqApp_typed hA6 hx6 hz6
  have hlamP : HasType cocSpec Γ6 _ (.app (.app (.app EqC (v 5)) (v 4)) (v 2)) :=
    hasType_conv_lo 0 6 (.lam hlamH hBodyXZ6) hEqXZ6 rfl
  have hlamE2 := hasType_lam_arrow (cube_rSS true true true) hEqYZ5 hEqXZ5 hlamP
  have hlamE1 := hasType_lam_arrow (cube_rSS true true true) hEqXY4
    (hasType_arrow (cube_rSS true true true) hEqYZ4 hEqXZ4) hlamE2
  have hpiZ : HasType cocSpec [v 1, v 0, starT] _ starT :=
    .pi (cube_rSS true true true) hA3
      (hasType_arrow (cube_rSS true true true) hEqXY4
        (hasType_arrow (cube_rSS true true true) hEqYZ4 hEqXZ4))
  have hpiY : HasType cocSpec [v 0, starT] _ starT := .pi (cube_rSS true true true) hA2 hpiZ
  have hpiX : HasType cocSpec [starT] _ starT := .pi (cube_rSS true true true) hA1 hpiY
  exact .lam (.lam (.lam (.lam hlamE1 hpiZ) hpiY) hpiX) (.pi (cube_rBS true true) hS0 hpiX)

/-! ## 4. Polymorphic Identity, Church Booleans & Numerals, and Concrete `β`-Witnesses -/

/-- Polymorphic identity `λ A:⋆. λ x:A. x` (also `trueIntro`). -/
def polyId : PTerm CubeSort := .lam starT (.lam (v 0) (v 0))

/-- Type of polymorphic identity `∀ A:⋆. A → A`. -/
def polyIdType : PTerm CubeSort := .pi starT (arrow (v 0) (v 0))

/-- Type operator `λ A:⋆. A → A : ⋆ → ⋆`. -/
def typeOp : PTerm CubeSort := .lam starT (arrow (v 0) (v 0))

/-- Impredicative Church Booleans `BoolC := ∀ P:⋆. P → P → P`. -/
def BoolC : PTerm CubeSort := .pi starT (arrow (v 0) (arrow (v 0) (v 0)))

/-- Church Boolean `trueC := λ P:⋆. λ x:P. λ y:P. x`. -/
def trueC : PTerm CubeSort := .lam starT (.lam (v 0) (.lam (v 1) (v 1)))

/-- Church Boolean `falseC := λ P:⋆. λ x:P. λ y:P. y`. -/
def falseC : PTerm CubeSort := .lam starT (.lam (v 0) (.lam (v 1) (v 0)))

/-- Church Boolean negation `notC := λ b:BoolC. λ P:⋆. λ x:P. λ y:P. b P y x`. -/
def notC : PTerm CubeSort :=
  .lam BoolC (.lam starT (.lam (v 0) (.lam (v 1)
    (.app (.app (.app (v 3) (v 2)) (v 0)) (v 1)))))

/-- Impredicative Church Numerals `NatC := ∀ P:⋆. (P → P) → P → P`. -/
def NatC : PTerm CubeSort := .pi starT (arrow (arrow (v 0) (v 0)) (arrow (v 0) (v 0)))

/-- Church numeral `0 := λ P:⋆. λ f:(P→P). λ x:P. x`. -/
def zeroC : PTerm CubeSort := .lam starT (.lam (arrow (v 0) (v 0)) (.lam (v 1) (v 0)))

/-- Church successor `succC := λ n:NatC. λ P:⋆. λ f:(P→P). λ x:P. f (n P f x)`. -/
def succC : PTerm CubeSort :=
  .lam NatC (.lam starT (.lam (arrow (v 0) (v 0)) (.lam (v 1)
    (.app (v 1) (.app (.app (.app (v 3) (v 2)) (v 1)) (v 0))))))

/-- Church addition `addC := λ m:NatC. λ n:NatC. λ P:⋆. λ f:(P→P). λ x:P. m P f (n P f x)`. -/
def addC : PTerm CubeSort :=
  .lam NatC (.lam NatC (.lam starT (.lam (arrow (v 0) (v 0)) (.lam (v 1)
    (.app (.app (.app (v 4) (v 2)) (v 1)) (.app (.app (.app (v 3) (v 2)) (v 1)) (v 0)))))))

/-- Church numeral `1 := λ P:⋆. λ f:(P→P). λ x:P. f x`. -/
def oneC : PTerm CubeSort := .lam starT (.lam (arrow (v 0) (v 0)) (.lam (v 1) (.app (v 1) (v 0))))

/-- Church numeral `2 := λ P:⋆. λ f:(P→P). λ x:P. f (f x)`. -/
def twoC : PTerm CubeSort :=
  .lam starT (.lam (arrow (v 0) (v 0)) (.lam (v 1) (.app (v 1) (.app (v 1) (v 0)))))

/-- `polyId : ∀ A:⋆. A → A` already typechecks in System `F` (`sysFSpec`). -/
theorem sysF_polyId_typed : HasType sysFSpec [] polyId polyIdType := by
  have hS0 := hasType_star (b₁ := true) (b₂ := false) (b₃ := false) .nil
  have hV1 : ValidCtx sysFSpec [starT] := .cons .nil hS0
  have hA := hasType_v0 hV1
  have hV2 : ValidCtx sysFSpec [v 0, starT] := .cons hV1 hA
  exact .lam (hasType_lam_arrow (cube_rSS true false false) hA hA (hasType_v0 hV2))
    (.pi (cube_rBS false false) hS0 (hasType_arrow (cube_rSS true false false) hA hA))

/-- `polyId : ∀ A:⋆. A → A` embeds directly into `CoC`. -/
theorem coc_polyId_typed : HasType cocSpec [] polyId polyIdType :=
  pts_subSpec_embedding (cubeSpec_subSpec_coc true false false) sysF_polyId_typed

/-- `typeOp : ⋆ → ⋆` already typechecks in `λ<u>ω</u>` (`lamOmegaWeakSpec`). -/
theorem lamOmegaWeak_typeOp_typed : HasType lamOmegaWeakSpec [] typeOp (arrow starT starT) := by
  have hS0 := hasType_star (b₁ := false) (b₂ := false) (b₃ := true) .nil
  have hV1 : ValidCtx lamOmegaWeakSpec [starT] := .cons .nil hS0
  have hA := hasType_v0 hV1
  exact hasType_lam_arrow (cube_rBB false false) hS0 hS0
    (hasType_arrow (cube_rSS false false true) hA hA)

/-- `typeOp : ⋆ → ⋆` embeds directly into `CoC`. -/
theorem coc_typeOp_typed : HasType cocSpec [] typeOp (arrow starT starT) :=
  pts_subSpec_embedding (cubeSpec_subSpec_coc false false true) lamOmegaWeak_typeOp_typed

/-- `BoolC : ⋆` in `CoC`. -/
theorem coc_boolC_typed : HasType cocSpec [] BoolC starT := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP := hasType_v0 hV1
  exact .pi (cube_rBS true true) hS0
    (hasType_arrow (cube_rSS true true true) hP (hasType_arrow (cube_rSS true true true) hP hP))

/-- `trueC : BoolC` in `CoC`. -/
theorem coc_trueC_val_typed : HasType cocSpec [] trueC BoolC := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP1 := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hP1
  have hP2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, v 0, starT] := .cons hV2 hP2
  exact .lam
    (hasType_lam_arrow (cube_rSS true true true) hP1
      (hasType_arrow (cube_rSS true true true) hP1 hP1)
      (hasType_lam_arrow (cube_rSS true true true) hP2 hP2 (hasType_v1 hV3)))
    coc_boolC_typed

/-- `falseC : BoolC` in `CoC`. -/
theorem coc_falseC_val_typed : HasType cocSpec [] falseC BoolC := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP1 := hasType_v0 hV1
  have hV2 : ValidCtx cocSpec [v 0, starT] := .cons hV1 hP1
  have hP2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, v 0, starT] := .cons hV2 hP2
  exact .lam
    (hasType_lam_arrow (cube_rSS true true true) hP1
      (hasType_arrow (cube_rSS true true true) hP1 hP1)
      (hasType_lam_arrow (cube_rSS true true true) hP2 hP2 (hasType_v0 hV3)))
    coc_boolC_typed

/-- `NatC : ⋆` in `CoC`. -/
theorem coc_natC_typed : HasType cocSpec [] NatC starT := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP := hasType_v0 hV1
  exact .pi (cube_rBS true true) hS0
    (hasType_arrow (cube_rSS true true true)
      (hasType_arrow (cube_rSS true true true) hP hP)
      (hasType_arrow (cube_rSS true true true) hP hP))

/-- `zeroC : NatC` in `CoC`. -/
theorem coc_zeroC_typed : HasType cocSpec [] zeroC NatC := by
  have hS0 := hasType_star (b₁ := true) (b₂ := true) (b₃ := true) .nil
  have hV1 : ValidCtx cocSpec [starT] := .cons .nil hS0
  have hP1 := hasType_v0 hV1
  have hf1 := hasType_arrow (cube_rSS true true true) hP1 hP1
  have hV2 : ValidCtx cocSpec [arrow (v 0) (v 0), starT] := .cons hV1 hf1
  have hP2 := hasType_v1 hV2
  have hV3 : ValidCtx cocSpec [v 1, arrow (v 0) (v 0), starT] := .cons hV2 hP2
  exact .lam
    (hasType_lam_arrow (cube_rSS true true true) hf1
      (hasType_arrow (cube_rSS true true true) hP1 hP1)
      (hasType_lam_arrow (cube_rSS true true true) hP2 hP2 (hasType_v0 hV3)))
    coc_natC_typed

/-- `succC : NatC → NatC` in `CoC`. -/
theorem coc_succC_typed : HasType cocSpec [] succC (arrow NatC NatC) := by
  have hN0 := coc_natC_typed
  have hV1 : ValidCtx cocSpec [NatC] := .cons .nil hN0
  have hS1 := hasType_star hV1
  have hV2 : ValidCtx cocSpec [starT, NatC] := .cons hV1 hS1
  have hP2 := hasType_v0 hV2
  have hf2 := hasType_arrow (cube_rSS true true true) hP2 hP2
  have hV3 : ValidCtx cocSpec [arrow (v 0) (v 0), starT, NatC] := .cons hV2 hf2
  have hP3 := hasType_v1 hV3
  have hV4 : ValidCtx cocSpec [v 1, arrow (v 0) (v 0), starT, NatC] := .cons hV3 hP3
  have hnP : HasType cocSpec _ (.app (v 3) (v 2))
      (arrow (arrow (v 2) (v 2)) (arrow (v 2) (v 2))) := HasType.app (hasType_v3 hV4) (hasType_v2 hV4)
  have hbody : HasType cocSpec _
      (.app (v 1) (.app (.app (.app (v 3) (v 2)) (v 1)) (v 0))) (v 2) :=
    hasType_app_arrow (hasType_v1 hV4)
      (hasType_app_arrow (hasType_app_arrow hnP (hasType_v1 hV4)) (hasType_v0 hV4))
  have hlamN : HasType cocSpec [NatC] _ NatC :=
    .lam (hasType_lam_arrow (cube_rSS true true true) hf2
      (hasType_arrow (cube_rSS true true true) hP2 hP2)
      (hasType_lam_arrow (cube_rSS true true true) hP3 hP3 hbody))
      (pts_weakening hN0 hN0)
  exact hasType_lam_arrow (cube_rSS true true true) hN0 hN0 hlamN

/-- `addC : NatC → NatC → NatC` in `CoC`. -/
theorem coc_addC_typed : HasType cocSpec [] addC (arrow NatC (arrow NatC NatC)) := by
  have hN0 := coc_natC_typed
  have hV1 : ValidCtx cocSpec [NatC] := .cons .nil hN0
  have hN1 := pts_weakening hN0 hN0
  have hV2 : ValidCtx cocSpec [NatC, NatC] := .cons hV1 hN1
  have hS2 := hasType_star hV2
  have hV3 : ValidCtx cocSpec [starT, NatC, NatC] := .cons hV2 hS2
  have hP3 := hasType_v0 hV3
  have hf3 := hasType_arrow (cube_rSS true true true) hP3 hP3
  have hV4 : ValidCtx cocSpec [arrow (v 0) (v 0), starT, NatC, NatC] := .cons hV3 hf3
  have hP4 := hasType_v1 hV4
  have hV5 : ValidCtx cocSpec [v 1, arrow (v 0) (v 0), starT, NatC, NatC] := .cons hV4 hP4
  have hmP : HasType cocSpec _ (.app (v 4) (v 2))
      (arrow (arrow (v 2) (v 2)) (arrow (v 2) (v 2))) := HasType.app (hasType_v4 hV5) (hasType_v2 hV5)
  have hnP : HasType cocSpec _ (.app (v 3) (v 2))
      (arrow (arrow (v 2) (v 2)) (arrow (v 2) (v 2))) := HasType.app (hasType_v3 hV5) (hasType_v2 hV5)
  have hbody : HasType cocSpec _
      (.app (.app (.app (v 4) (v 2)) (v 1)) (.app (.app (.app (v 3) (v 2)) (v 1)) (v 0))) (v 2) :=
    hasType_app_arrow (hasType_app_arrow hmP (hasType_v1 hV5))
      (hasType_app_arrow (hasType_app_arrow hnP (hasType_v1 hV5)) (hasType_v0 hV5))
  have hN2 := pts_weakening hN1 hN1
  have hlamN : HasType cocSpec [NatC, NatC] _ NatC :=
    .lam (hasType_lam_arrow (cube_rSS true true true) hf3
      (hasType_arrow (cube_rSS true true true) hP3 hP3)
      (hasType_lam_arrow (cube_rSS true true true) hP4 hP4 hbody)) hN2
  exact hasType_lam_arrow (cube_rSS true true true) hN0
    (hasType_arrow (cube_rSS true true true) hN0 hN0)
    (hasType_lam_arrow (cube_rSS true true true) hN1 hN1 hlamN)

/-- Concrete `decide`-checked `β`-reduction trace for `andFst (andIntro TrueC TrueC trueIntro trueIntro)`. -/
theorem coc_witness_andFst_decide :
    normalizeLO 20
      (.app (.app (.app andFst TrueC) TrueC)
        (.app (.app (.app (.app andIntro TrueC) TrueC) trueIntro) trueIntro)) = trueIntro := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for `andSnd (andIntro TrueC BoolC trueIntro falseC)`. -/
theorem coc_witness_andSnd_decide :
    normalizeLO 20
      (.app (.app (.app andSnd TrueC) BoolC)
        (.app (.app (.app (.app andIntro TrueC) BoolC) trueIntro) falseC)) = falseC := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for `orElim (orInl ...)`. -/
theorem coc_witness_orElim_decide :
    normalizeLO 20
      (.app (.app (.app (.app (.app (.app orElim TrueC) BoolC) BoolC)
        (.app (.app (.app orInl TrueC) BoolC) trueIntro))
        (.lam TrueC trueC))
        (.lam BoolC (v 0))) = trueC := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for `eqSubst ... (eqRefl TrueC trueIntro) trueIntro`. -/
theorem coc_witness_eqSubst_refl_decide :
    normalizeLO 20
      (.app (.app (.app (.app (.app (.app eqSubst TrueC) (.lam TrueC TrueC))
        trueIntro) trueIntro)
        (.app (.app eqRefl TrueC) trueIntro))
        trueIntro) = trueIntro := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for `eqSymm` on `eqRefl` applied to a proof. -/
theorem coc_witness_eqSymm_refl_decide :
    normalizeLO 25
      (.app (.app (.app (.app (.app (.app eqSymm TrueC) trueIntro) trueIntro)
        (.app (.app eqRefl TrueC) trueIntro))
        (.lam TrueC TrueC))
        trueIntro) = trueIntro := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for `eqTrans` on two `eqRefl` proofs. -/
theorem coc_witness_eqTrans_refl_decide :
    normalizeLO 30
      (.app (.app (.app (.app (.app (.app (.app (.app eqTrans TrueC)
        trueIntro) trueIntro) trueIntro)
        (.app (.app eqRefl TrueC) trueIntro))
        (.app (.app eqRefl TrueC) trueIntro))
        (.lam TrueC TrueC))
        trueIntro) = trueIntro := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for Church arithmetic `addC oneC oneC ↦* twoC`. -/
theorem coc_witness_add_one_one_decide :
    normalizeLO 20 (.app (.app addC oneC) oneC) = twoC := by
  decide

/-- Concrete `decide`-checked `β`-reduction trace for Church Boolean negation `notC trueC ↦* falseC`. -/
theorem coc_witness_not_true_decide :
    normalizeLO 20 (.app notC trueC) = falseC := by
  decide

/-- **Flagship Theorem 2 Capstone (`ch88_coc_impredicative_logic_and_leibniz`):**
Inside the concrete Calculus of Constructions (`cocSpec`), all impredicative logical connectives
(`FalseC`, `TrueC`, `AndC`, `OrC`, `ExistsC`), Leibniz equality (`EqC`, `eqRefl`, `eqSubst`,
`eqSymm`, `eqTrans`), polymorphic identity, and Church Booleans/Numerals typecheck in the empty
context, and their canonical elimination/computation redexes reduce via `BetaStar` to their
expected normal forms. -/
theorem ch88_coc_impredicative_logic_and_leibniz :
    (HasType cocSpec [] FalseC starT ∧
     HasType cocSpec [] falseElim (.pi starT (arrow FalseC (v 0))) ∧
     HasType cocSpec [] TrueC starT ∧
     HasType cocSpec [] trueIntro TrueC ∧
     HasType cocSpec [] AndC (arrow starT (arrow starT starT)) ∧
     HasType cocSpec [] andIntro
       (.pi starT (.pi starT (arrow (v 1) (arrow (v 0) (.app (.app AndC (v 1)) (v 0)))))) ∧
     HasType cocSpec [] andFst
       (.pi starT (.pi starT (arrow (.app (.app AndC (v 1)) (v 0)) (v 1)))) ∧
     HasType cocSpec [] andSnd
       (.pi starT (.pi starT (arrow (.app (.app AndC (v 1)) (v 0)) (v 0)))) ∧
     HasType cocSpec [] OrC (arrow starT (arrow starT starT)) ∧
     HasType cocSpec [] orInl
       (.pi starT (.pi starT (arrow (v 1) (.app (.app OrC (v 1)) (v 0))))) ∧
     HasType cocSpec [] orInr
       (.pi starT (.pi starT (arrow (v 0) (.app (.app OrC (v 1)) (v 0))))) ∧
     HasType cocSpec [] ExistsC (.pi starT (arrow (arrow (v 0) starT) starT)) ∧
     HasType cocSpec [] existsIntro
       (.pi starT (.pi (arrow (v 0) starT)
         (.pi (v 1) (arrow (.app (v 1) (v 0)) (.app (.app ExistsC (v 2)) (v 1))))))) ∧
    (HasType cocSpec [] EqC EqCType ∧
     HasType cocSpec [] eqRefl
       (.pi starT (.pi (v 0) (.app (.app (.app EqC (v 1)) (v 0)) (v 0)))) ∧
     HasType cocSpec [] eqSymm
       (.pi starT (.pi (v 0) (.pi (v 1)
         (arrow (.app (.app (.app EqC (v 2)) (v 1)) (v 0))
           (.app (.app (.app EqC (v 2)) (v 0)) (v 1)))))) ∧
     HasType cocSpec [] eqTrans
       (.pi starT (.pi (v 0) (.pi (v 1) (.pi (v 2)
         (arrow (.app (.app (.app EqC (v 3)) (v 2)) (v 1))
           (arrow (.app (.app (.app EqC (v 3)) (v 1)) (v 0))
             (.app (.app (.app EqC (v 3)) (v 2)) (v 0)))))))) ∧
     HasType cocSpec [] addC (arrow NatC (arrow NatC NatC))) ∧
    (BetaStar
       (.app (.app (.app andFst TrueC) TrueC)
         (.app (.app (.app (.app andIntro TrueC) TrueC) trueIntro) trueIntro))
       trueIntro ∧
     BetaStar
       (.app (.app (.app (.app (.app (.app eqSubst TrueC) (.lam TrueC TrueC))
         trueIntro) trueIntro)
         (.app (.app eqRefl TrueC) trueIntro))
         trueIntro)
       trueIntro ∧
     BetaStar (.app (.app addC oneC) oneC) twoC) := by
  refine ⟨⟨coc_falseC_typed, coc_falseElim_typed, coc_trueC_typed, coc_trueIntro_typed,
           coc_andC_typed, coc_andIntro_typed, coc_andFst_typed, coc_andSnd_typed,
           coc_orC_typed, coc_orInl_typed, coc_orInr_typed, coc_existsC_typed,
           coc_existsIntro_typed⟩,
          ⟨coc_eqC_typed, coc_eqRefl_typed, coc_eqSymm_typed, coc_eqTrans_typed, coc_addC_typed⟩,
          ⟨?_, ?_, ?_⟩⟩
  · rw [← coc_witness_andFst_decide]; exact normalizeLO_sound 20 _
  · rw [← coc_witness_eqSubst_refl_decide]; exact normalizeLO_sound 20 _
  · rw [← coc_witness_add_one_one_decide]; exact normalizeLO_sound 20 _

/-! ## 5. Flagship Theorem 3 — Strict `λ`-Cube Separations & `Type : Type` Sharpness -/

/-- Helper: in any `λ`-Cube vertex, if `Γ ⊢ ⋆ : sort s` then `s = □`. -/
theorem cube_star_sort_eq_box {b₁ b₂ b₃ : Bool} {Γ : Ctx CubeSort} {s : CubeSort}
    (h : HasType (cubeSpec b₁ b₂ b₃) Γ starT (.sort s)) : s = .box := by
  rcases pts_inv_sort h with ⟨s₂, ⟨_, hs₂⟩, hconv⟩
  have heq := ch88_sort_injective hconv
  rw [← heq, hs₂]

/-- Helper: in any `λ`-Cube vertex, the top sort `□` is strictly untypable in EVERY context. -/
theorem cube_box_untypable (b₁ b₂ b₃ : Bool) (Γ : Ctx CubeSort) (T : PTerm CubeSort) :
    ¬ HasType (cubeSpec b₁ b₂ b₃) Γ boxT T := by
  intro h
  rcases pts_inv_sort h with ⟨_, ⟨habs, _⟩, _⟩
  cases habs

/-- Helper: in `cubeSpec b₁ b₂ b₃`, the rule `(□, ⋆, s)` forces `b₁ = true`. -/
theorem cube_rule_box_star {b₁ b₂ b₃ : Bool} {s : CubeSort}
    (hr : (cubeSpec b₁ b₂ b₃).ruleRel .box .star s) : b₁ = true := by
  rcases hr.2 with ⟨h1, _⟩ | ⟨hb, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
  · cases h1
  · exact hb
  · cases h1
  · cases h2

/-- Helper: in `cubeSpec b₁ b₂ b₃`, the rule `(⋆, □, s)` forces `b₂ = true`. -/
theorem cube_rule_star_box {b₁ b₂ b₃ : Bool} {s : CubeSort}
    (hr : (cubeSpec b₁ b₂ b₃).ruleRel .star .box s) : b₂ = true := by
  rcases hr.2 with ⟨_, h2⟩ | ⟨_, h1, _⟩ | ⟨hb, _, _⟩ | ⟨_, h1, _⟩
  · cases h2
  · cases h1
  · exact hb
  · cases h1

/-- Helper: in `cubeSpec b₁ b₂ b₃`, the rule `(□, □, s)` forces `b₃ = true`. -/
theorem cube_rule_box_box {b₁ b₂ b₃ : Bool} {s : CubeSort}
    (hr : (cubeSpec b₁ b₂ b₃).ruleRel .box .box s) : b₃ = true := by
  rcases hr.2 with ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩ | ⟨hb, _, _⟩
  · cases h1
  · cases h2
  · cases h1
  · exact hb

/-- **Strict Axis Separation 1 (Polymorphism `(□, ⋆)`):**
Polymorphic identity `polyId = λ A:⋆. λ x:A. x` requires `rBoxStar = true`: it is untypable in
`cubeSpec false b₂ b₃` (ruling out `STLC`, `LF`, `λ<u>ω</u>`, and `λP<u>ω</u>`). -/
theorem polyId_untypable_without_boxStar (b₂ b₃ : Bool) (T : PTerm CubeSort) :
    ¬ HasType (cubeSpec false b₂ b₃) [] polyId T := by
  intro h
  rcases pts_inv_lam h with ⟨B, s, hinner, hpiOuter, _⟩
  rcases pts_inv_lam hinner with ⟨B', s', hvar0, hpiInner, hconvB⟩
  rcases pts_inv_var hvar0 with ⟨A0, hlook0, hconvA0⟩
  cases hlook0
  rcases pts_inv_pi hpiInner with ⟨s₁, s₂, s₃, hrInner, hv0, hB'sort, hconvS'⟩
  rcases pts_inv_var hv0 with ⟨A1, hlook1, hconvA1⟩
  cases hlook1
  have hB'star : BetaStar B' (v 1) := by
    rcases ch88_betaConv_joinable.mp hconvA0 with ⟨w, hw1, hw2⟩
    have hw := betaStar_var_inv hw1
    subst hw
    exact hw2
  have hv1sort : HasType (cubeSpec false b₂ b₃) [v 0, starT] (v 1) (.sort s₂) :=
    ch88_pts_subject_reduction_star hB'sort hB'star
  rcases pts_inv_var hv1sort with ⟨A2, hlook2, hconvA2⟩
  cases hlook2 with
  | succ hlook2' =>
    cases hlook2'
    have hs₂ : s₂ = .star := (ch88_sort_injective hconvA2).symm
    have hs' : s' = .star := by
      have h1 : s₃ = s₂ := hrInner.1
      have h2 := ch88_sort_injective hconvS'
      rw [← h2, h1, hs₂]
    subst hs'
    rcases pts_inv_pi hpiOuter with ⟨r₁, r₂, _, hrOuter, hStar0, hBsort, _⟩
    have hr₁ : r₁ = .box := cube_star_sort_eq_box hStar0
    have hEqSort : BetaConv starT (.sort r₂) :=
      pts_betaConv_same_type (cubeSpec_functional false b₂ b₃) hpiInner hBsort hconvB
    have hr₂ : r₂ = .star := (ch88_sort_injective hEqSort).symm
    subst hr₁; subst hr₂
    exact Bool.false_ne_true (cube_rule_box_star hrOuter)

/-- **Strict Axis Separation 2 (Type Operators `(□, □)`):**
The type operator `typeOp = λ A:⋆. A → A` requires `rBoxBox = true`: it is untypable in
`cubeSpec b₁ b₂ false` (ruling out `STLC`, `SysF`, `LF`, and `λP2`). -/
theorem typeOp_untypable_without_boxBox (b₁ b₂ : Bool) (T : PTerm CubeSort) :
    ¬ HasType (cubeSpec b₁ b₂ false) [] typeOp T := by
  intro h
  rcases pts_inv_lam h with ⟨B, s, hArr, hpiOuter, _⟩
  rcases pts_inv_pi hArr with ⟨s₁, s₂, s₃, hrArr, _, hv1, hconvB⟩
  rcases pts_inv_var hv1 with ⟨A1, hlook1, hconvA1⟩
  cases hlook1 with
  | succ hlook1' =>
    cases hlook1'
    have hs₂ : s₂ = .star := (ch88_sort_injective hconvA1).symm
    have hs₃ : s₃ = .star := hrArr.1.trans hs₂
    subst hs₃
    have hBstar : BetaStar B starT := by
      rcases ch88_betaConv_joinable.mp hconvB with ⟨w, hw1, hw2⟩
      have hw := betaStar_sort_inv hw1
      subst hw
      exact hw2
    rcases pts_inv_pi hpiOuter with ⟨r₁, r₂, _, hrOuter, hStar0, hBsort, _⟩
    have hr₁ : r₁ = .box := cube_star_sort_eq_box hStar0
    have hStar1 : HasType (cubeSpec b₁ b₂ false) [starT] starT (.sort r₂) :=
      ch88_pts_subject_reduction_star hBsort hBstar
    have hr₂ : r₂ = .box := cube_star_sort_eq_box hStar1
    subst hr₁; subst hr₂
    exact Bool.false_ne_true (cube_rule_box_box hrOuter)

/-- Dependent predicate kind `A → ⋆` (open in context `[starT]`) types in `LF` (`lfSpec`). -/
theorem lf_depPredKind_typed : HasType lfSpec [starT] (arrow (v 0) starT) boxT := by
  have hS0 := hasType_star (b₁ := false) (b₂ := true) (b₃ := false) .nil
  have hV1 : ValidCtx lfSpec [starT] := .cons .nil hS0
  exact hasType_arrow (cube_rSB false false) (hasType_v0 hV1) (hasType_star hV1)

/-- **Strict Axis Separation 3 (Dependent Types `(⋆, □)`):**
The predicate kind `A → ⋆` in context `[⋆]` requires `rStarBox = true`: it is untypable in
`cubeSpec b₁ false b₃` (ruling out `STLC`, `SysF`, `λ<u>ω</u>`, and `F_ω`). -/
theorem depPredKind_untypable_without_starBox (b₁ b₃ : Bool) (T : PTerm CubeSort) :
    ¬ HasType (cubeSpec b₁ false b₃) [starT] (arrow (v 0) starT) T := by
  intro h
  rcases pts_inv_pi h with ⟨s₁, s₂, _, hr, hv0, hStar, _⟩
  rcases pts_inv_var hv0 with ⟨A0, hlook0, hconv0⟩
  cases hlook0
  have hs₁ : s₁ = .star := (ch88_sort_injective hconv0).symm
  have hs₂ : s₂ = .box := cube_star_sort_eq_box hStar
  subst hs₁; subst hs₂
  exact Bool.false_ne_true (cube_rule_star_box hr)

/-- **Full 7-Vertex `λ`-Cube Separation by Closed Leibniz Equality (`eqC_forces_coc`):**
If closed Leibniz equality `EqC` is typable in ANY vertex `cubeSpec b₁ b₂ b₃` of Barendregt's
`λ`-Cube, then ALL THREE axes must be enabled (`b₁ = true ∧ b₂ = true ∧ b₃ = true`, i.e., `CoC`).
In particular, `EqC` is strictly untypable in `STLC`, `SysF`, `LF`, `λ<u>ω</u>`, `F_ω`, `λP2`,
and `λP<u>ω</u>`! -/
theorem eqC_forces_coc {b₁ b₂ b₃ : Bool} {T : PTerm CubeSort}
    (h : HasType (cubeSpec b₁ b₂ b₃) [] EqC T) :
    b₁ = true ∧ b₂ = true ∧ b₃ = true := by
  rcases pts_inv_lam h with ⟨B₁, _, hlamX, hpiA, _⟩
  rcases pts_inv_lam hlamX with ⟨B₂, sX, hlamY, hpiX, hconvB₁⟩
  rcases pts_inv_lam hlamY with ⟨B₃, sY, hEqBody, hpiY, hconvB₂⟩
  -- 1. Extract `rStarBox` (`b₂ = true`) and `rBoxStar` (`b₁ = true`) from `eqBody`:
  rcases pts_inv_pi hEqBody with ⟨p₁, p₂, p₃, hrEq, hPred, hArrPxPy, hconvB₃⟩
  rcases pts_inv_pi hPred with ⟨d₁, d₂, d₃, hrPred, hA3, hStar4, hconvP₁⟩
  rcases pts_inv_var hA3 with ⟨_, hlookA, hconvA⟩
  cases hlookA with
  | succ hlookA1 =>
    cases hlookA1 with
    | succ hlookA2 =>
      cases hlookA2
      have hd₁ : d₁ = .star := (ch88_sort_injective hconvA).symm
      have hd₂ : d₂ = .box := cube_star_sort_eq_box hStar4
      subst hd₁; subst hd₂
      have hb₂ : b₂ = true := cube_rule_star_box hrPred
      have hp₁ : p₁ = .box := by
        have h1 : d₃ = .box := hrPred.1
        have h2 := ch88_sort_injective hconvP₁
        rw [← h2, h1]
      rcases pts_inv_pi hArrPxPy with ⟨q₁, q₂, q₃, hrArr, _, hPy, hconvP₂⟩
      rcases pts_inv_app hPy with ⟨Aq, Bq, hPvar2, _, hconvPy⟩
      rcases pts_inv_var hPvar2 with ⟨_, hlookP2, hconvP2⟩
      cases hlookP2 with
      | succ hlookP2' =>
        cases hlookP2'
        have hBq : BetaConv starT Bq := (ch88_pi_injective hconvP2).2
        have hPyStar : BetaConv starT (.sort q₂) := by
          have h1 : BetaConv (subst0 (v 2) starT) (subst0 (v 2) Bq) :=
            hBq.subst (consSub (v 2) PTerm.var)
          exact .trans h1 hconvPy
        have hq₂ : q₂ = .star := (ch88_sort_injective hPyStar).symm
        have hp₂ : p₂ = .star := by
          have h1 : q₃ = q₂ := hrArr.1
          have h2 := ch88_sort_injective hconvP₂
          rw [← h2, h1, hq₂]
        have hb₁ : b₁ = true := by
          subst hp₁; subst hp₂
          exact cube_rule_box_star hrEq
        -- 2. Extract `rBoxBox` (`b₃ = true`) from outer `Π A:⋆. B₁ : s`:
        have hp₃ : p₃ = .star := hrEq.1.trans hp₂
        subst hp₃
        have hB₃star : BetaStar B₃ starT := by
          rcases ch88_betaConv_joinable.mp hconvB₃ with ⟨w, hw1, hw2⟩
          have hw := betaStar_sort_inv hw1
          subst hw
          exact hw2
        rcases pts_inv_pi hpiY with ⟨y₁, y₂, y₃, hrY, _, hB₃sort, hconvSY⟩
        have hStar3 : HasType (cubeSpec b₁ b₂ b₃) [v 1, v 0, starT] starT (.sort y₂) :=
          ch88_pts_subject_reduction_star hB₃sort hB₃star
        have hy₂ : y₂ = .box := cube_star_sort_eq_box hStar3
        have hy₃ : y₃ = .box := hrY.1.trans hy₂
        have hsY : sY = .box := (ch88_sort_injective hconvSY).symm.trans hy₃
        subst hsY
        rcases pts_inv_pi hpiX with ⟨x₁, x₂, x₃, hrX, _, hB₂sort, hconvSX⟩
        have hB₂box : BetaConv boxT (.sort x₂) :=
          pts_betaConv_same_type (cubeSpec_functional b₁ b₂ b₃) hpiY hB₂sort hconvB₂
        have hx₂ : x₂ = .box := (ch88_sort_injective hB₂box).symm
        have hx₃ : x₃ = .box := hrX.1.trans hx₂
        have hsX : sX = .box := (ch88_sort_injective hconvSX).symm.trans hx₃
        subst hsX
        rcases pts_inv_pi hpiA with ⟨a₁, a₂, _, hrA, hStar0, hB₁sort, _⟩
        have ha₁ : a₁ = .box := cube_star_sort_eq_box hStar0
        have hB₁box : BetaConv boxT (.sort a₂) :=
          pts_betaConv_same_type (cubeSpec_functional b₁ b₂ b₃) hpiX hB₁sort hconvB₁
        have ha₂ : a₂ = .box := (ch88_sort_injective hB₁box).symm
        have hb₃ : b₃ = true := by
          subst ha₁; subst ha₂
          exact cube_rule_box_box hrA
        exact ⟨hb₁, hb₂, hb₃⟩

/-- **Flagship Theorem 3a — Strict `λ`-Cube Vertex Separations (`ch88_lambda_cube_separations`):**
Establishes both faithful monotone embedding of all `λ`-Cube subsystems into `CoC` and strict
untypability separations along every axis of Barendregt's `λ`-Cube:
1. Monotone embeddings: `STLC ⊆ SysF ⊆ CoC`, `STLC ⊆ LF ⊆ CoC`, `STLC ⊆ λ<u>ω</u> ⊆ F_ω ⊆ CoC`.
2. Strict `(□, ⋆)` separation: `polyId` types in `SysF` and `CoC` yet is untypable in `STLC`
   and `LF`.
3. Strict `(□, □)` separation: `typeOp` types in `λ<u>ω</u>` and `CoC` yet is untypable in
   `STLC`, `SysF`, and `LF`.
4. Strict `(⋆, □)` & full 7-vertex separation: `A → ⋆` types in `LF` yet is untypable in `SysF`
   and `F_ω`, and closed Leibniz equality `EqC` types in `CoC` yet is untypable in `SysF`,
   `F_ω`, `LF`, and every proper sub-vertex of the `λ`-Cube. -/
theorem ch88_lambda_cube_separations :
    -- (1) Monotone embeddings along all cube chains:
    ((∀ Γ t A, HasType stlcSpec Γ t A → HasType sysFSpec Γ t A) ∧
     (∀ Γ t A, HasType sysFSpec Γ t A → HasType cocSpec Γ t A) ∧
     (∀ Γ t A, HasType stlcSpec Γ t A → HasType lfSpec Γ t A) ∧
     (∀ Γ t A, HasType lfSpec Γ t A → HasType cocSpec Γ t A) ∧
     (∀ Γ t A, HasType stlcSpec Γ t A → HasType lamOmegaWeakSpec Γ t A) ∧
     (∀ Γ t A, HasType lamOmegaWeakSpec Γ t A → HasType sysFOmegaSpec Γ t A) ∧
     (∀ Γ t A, HasType sysFOmegaSpec Γ t A → HasType cocSpec Γ t A)) ∧
    -- (2) Strict `(□, ⋆)` separation via `polyId`:
    (HasType sysFSpec [] polyId polyIdType ∧
     HasType cocSpec [] polyId polyIdType ∧
     (∀ T, ¬ HasType stlcSpec [] polyId T) ∧
     (∀ T, ¬ HasType lfSpec [] polyId T)) ∧
    -- (3) Strict `(□, □)` separation via `typeOp`:
    (HasType lamOmegaWeakSpec [] typeOp (arrow starT starT) ∧
     HasType cocSpec [] typeOp (arrow starT starT) ∧
     (∀ T, ¬ HasType stlcSpec [] typeOp T) ∧
     (∀ T, ¬ HasType sysFSpec [] typeOp T) ∧
     (∀ T, ¬ HasType lfSpec [] typeOp T)) ∧
    -- (4) Strict `(⋆, □)` & full 7-vertex separation via `EqC`:
    (HasType lfSpec [starT] (arrow (v 0) starT) boxT ∧
     HasType cocSpec [] EqC EqCType ∧
     (∀ T, ¬ HasType sysFSpec [] EqC T) ∧
     (∀ T, ¬ HasType sysFOmegaSpec [] EqC T) ∧
     (∀ b₁ b₂ b₃ T, HasType (cubeSpec b₁ b₂ b₃) [] EqC T →
       b₁ = true ∧ b₂ = true ∧ b₃ = true)) := by
  refine ⟨⟨fun _ _ _ h => pts_subSpec_embedding
             (cubeSpec_subSpec (by simp) (by simp) (by simp)) h,
           fun _ _ _ h => pts_subSpec_embedding (cubeSpec_subSpec_coc true false false) h,
           fun _ _ _ h => pts_subSpec_embedding
             (cubeSpec_subSpec (by simp) (by simp) (by simp)) h,
           fun _ _ _ h => pts_subSpec_embedding (cubeSpec_subSpec_coc false true false) h,
           fun _ _ _ h => pts_subSpec_embedding
             (cubeSpec_subSpec (by simp) (by simp) (by simp)) h,
           fun _ _ _ h => pts_subSpec_embedding
             (cubeSpec_subSpec (by simp) (by simp) (by simp)) h,
           fun _ _ _ h => pts_subSpec_embedding (cubeSpec_subSpec_coc true false true) h⟩,
          ⟨sysF_polyId_typed, coc_polyId_typed,
           polyId_untypable_without_boxStar false false,
           polyId_untypable_without_boxStar true false⟩,
          ⟨lamOmegaWeak_typeOp_typed, coc_typeOp_typed,
           typeOp_untypable_without_boxBox false false,
           typeOp_untypable_without_boxBox true false,
           typeOp_untypable_without_boxBox false true⟩,
          ⟨lf_depPredKind_typed, coc_eqC_typed,
           fun T h => (by rcases eqC_forces_coc h with ⟨_, hb₂, _⟩; cases hb₂),
           fun T h => (by rcases eqC_forces_coc h with ⟨_, hb₂, _⟩; cases hb₂),
           fun _ _ _ _ h => eqC_forces_coc h⟩⟩

/-- **Flagship Theorem 3b — `Type : Type` (`λ*`) vs. Stratified `CoC` Sharpness
(`ch88_type_in_type_sharpness`):**
In the single-sort `Type : Type` PTS `lambdaStarSpec` (`λ*`), the universe is self-typed
(`[] ⊢ ⋆ : ⋆`) and permits self-application `(λ x:⋆. x) ⋆ : ⋆`, whereas `CoC`'s strict two-sort
stratification `⋆ : □` forbids both top-sort typing (`∀ Γ T, ¬ HasType cocSpec Γ □ T`) and
self-typing of `⋆` (`¬ HasType cocSpec [] ⋆ ⋆`). -/
theorem ch88_type_in_type_sharpness :
    HasType lambdaStarSpec [] (.sort .star) (.sort .star) ∧
    HasType lambdaStarSpec []
      (.app (.lam (.sort .star) (.var 0)) (.sort .star)) (.sort .star) ∧
    (∀ Γ T, ¬ HasType cocSpec Γ boxT T) ∧
    ¬ HasType cocSpec [] starT starT := by
  have hSelf : HasType lambdaStarSpec [] (.sort .star) (.sort .star) := .ax .nil trivial
  have hV1 : ValidCtx lambdaStarSpec [.sort .star] := .cons .nil hSelf
  have hPi : HasType lambdaStarSpec [] (arrow (.sort .star) (.sort .star)) (.sort .star) :=
    .pi (s₃ := .star) trivial hSelf (pts_weakening hSelf hSelf)
  have hId : HasType lambdaStarSpec []
      (.lam (.sort .star) (.var 0)) (arrow (.sort .star) (.sort .star)) :=
    .lam (.var hV1 .zero) hPi
  refine ⟨hSelf, hasType_app_arrow hId hSelf, cube_box_untypable true true true, ?_⟩
  intro h
  have hEq := cube_star_sort_eq_box h
  cases hEq

end PNP.CH88CoCEncodingsAndSeparationTheorem
