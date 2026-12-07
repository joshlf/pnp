/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Curien86LambdaCompilationCore

/-!
# `STLC_βη ≃ CCL_βη` Equivalence, Categorical Abstract Machine (`CAM`), and Sharpness (Curien 1986)

This module proves the three flagship theorems of our formalization of Pierre-Louis Curien's
1986 landmark (*"Categorical combinators"*, *Information and Control* **69**(1–3):188–254, 1986,
`doi:10.1016/s0019-9958(86)80047-x`) and the Cousineau–Curien–Mauny (1987) Categorical Abstract
Machine (`CAM`):

1. **Flagship Theorem 1 (`stlc_ccl_equational_equiv`):**
   - Full bidirectional equational equivalence between Simply Typed λ-Calculus with products and
     unit (`STLC_βη`, `LamEq`) and strong Categorical Combinatory Logic (`CCL_βη`, `CCLEq`):
     * `LamEq t u ↔ CCLEq (compile t) (compile u)`
     * `CCLEq c d ↔ LamEq (decompile c) (decompile d)`
     * Round-trip `LamEq (decompileInCtx (compile t)) t`
     * Round-trip `CCLEq (compileFromSingle (decompile c)) c`
2. **Flagship Theorem 2 (Categorical Abstract Machine `CAM` Soundness & Adequacy):**
   - Concrete four-component `CAM` state `(termCode, codeStack, valueEnv, dumpStack)`,
     deterministic single-step semantics (`Cur`, `Push`, `Swap`, `Cons`, `Car`, `Cdr`, `App`,
     `Quote`, plus continuation return `Ret`), executable stepper `camStepOpt` and fuel-bounded
     evaluator `camRun`, and compilation `toCAM : CCL A B → List CAMInstr`.
   - Exact bidirectional operational soundness and completeness against big-step call-by-value
     `STLC` evaluation (`cam_eval_iff_cbv`, `cam_eval_nat_iff_cbv`), plus determinism
     (`camSteps_det`) and computable fuel completeness (`camRun_iff_camSteps`).
3. **Flagship Theorem 3 (Sharpness Counterexamples & Kernel-Checked `rfl` Traces):**
   - **(a) Strict separation `CCL_β ⊊ CCL_βη` (`cclBeta_strictly_weaker_than_cclEta`):**
     A concrete non-extensional tagged-set model (`TaggedModel`, `evalTagged`) validating every
     equation of `CCL_β` (`cclBetaEq_sound_tagged`) while simultaneously refuting `SPair`
     (`⟨Fst, Snd⟩ ≠ Id`), `SA` (`Λ(App) ≠ Id`), and `UnitEta` (`Id ≠ Term`).
   - **(b) Kernel-checked `rfl` CAM execution witnesses:**
     Concrete higher-order closure application `(λx. λy. x) 42 7 ↦ 42`, pairing and projections,
     nested closures, and Church numerals `c_2`, `c_3` applied to pair-swapping closures.

## References

- P.-L. Curien, *Categorical combinators*, Information and Control 69(1–3):188–254, 1986,
  `doi:10.1016/s0019-9958(86)80047-x`.
- G. Cousineau, P.-L. Curien, and M. Mauny, *The Categorical Abstract Machine*, Science of
  Computer Programming 8(2):173–202, 1987.
-/

namespace PNP.Curien86CCLEquivAndCAMTheorem

open PNP.Curien86CatCombinatorCore
open PNP.Curien86LambdaCompilationCore

/-! ## 1. Flagship Theorem 1: Full Equational Equivalence `STLC_βη ≃ CCL_βη` -/

/-- Forward equational translation: every `STLC_βη` equation compiles to a `CCL_βη` equation. -/
theorem compile_respects_lamEq {Γ : Ctx} {A : Ty} {t u : STLC Γ A}
    (h : LamEq t u) : CCLEq (compile t) (compile u) := by
  induction h with
  | refl t => exact .refl (compile t)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | fstCong _ ih => exact .compCong (.refl .fst) ih
  | sndCong _ ih => exact .compCong (.refl .snd) ih
  | pairCong _ _ ih1 ih2 => exact .pairCong ih1 ih2
  | lamCong _ ih => exact .lamCong ih
  | appCong _ _ ih1 ih2 => exact .compCong (.refl .app) (.pairCong ih1 ih2)
  | beta t u =>
      exact .trans (.beta (compile t) (compile u)) (.symm (compile_subst1 t u))
  | @eta _ A' _ t =>
      have hwk : CCLEq (compile (weaken (B := A') t)) (.comp (compile t) (.fst (B := A'))) :=
        cclBetaEq_to_cclEq (compile_weaken (B := A') t)
      have h1 : CCLEq (compile (.lam (.app (weaken (B := A') t) (.var .zero))))
          (.lam (.comp .app (.pair (.comp (compile t) (.fst (B := A'))) .snd))) :=
        .lamCong (.compCong (.refl .app) (.pairCong hwk (.refl .snd)))
      exact .trans h1 (cclEq_eta (compile t))
  | fstPair t u => exact .fstPair (compile t) (compile u)
  | sndPair t u => exact .sndPair (compile t) (compile u)
  | pairEta t => exact cclEq_pair_eta (compile t)
  | unitEta t => exact .unitEta (compile t)

/-- Helper: composing two singleton substitutions `singleSubst u` after `singleSubst v`. -/
private theorem subst_singleSubst_singleSubst {Δ : Ctx} {A B C : Ty}
    (u : STLC Δ A) (v : STLC [A] B) (t : STLC [B] C) :
    subst (singleSubst u) (subst (singleSubst v) t) =
      subst (singleSubst (subst (singleSubst u) v)) t := by
  rw [subst_subst]
  apply subst_ext
  intro D w
  cases w with
  | zero => rfl
  | succ w' => cases w'

/-- Helper: substituting `u` under `singleSubst` preserves `LamEq` in the substituted term. -/
private theorem lamEq_singleSubst_right {Δ : Ctx} {A B : Ty} {u1 u2 : STLC Δ A}
    (hu : LamEq u1 u2) (t : STLC [A] B) :
    LamEq (subst (singleSubst u1) t) (subst (singleSubst u2) t) := by
  apply lamEq_subst_right
  intro C v
  cases v with
  | zero => exact hu
  | succ v' => cases v'

/-- Helper: substituting `singleSubst (.var (.succ .zero))` into a single-variable term `t : STLC [A] B`
equals `weaken (B := C) t`. -/
private theorem subst_singleSubst_var1 {A B C : Ty} (t : STLC [A] B) :
    subst (Δ := [C, A]) (singleSubst (.var (.succ .zero))) t = weaken (B := C) t := by
  unfold weaken
  have h1 : ren (Δ := [C, A]) (fun v => Member.succ v) t =
      subst (Δ := [C, A]) (fun v => .var (.succ v)) t := by
    have h2 := subst_ren (Δ := [C, A]) (idSubst (Γ := [C, A])) (fun v => Member.succ v) t
    rw [subst_id] at h2
    exact h2.trans (subst_ext (fun _ => rfl) t)
  rw [h1]
  apply subst_ext
  intro D v
  cases v with
  | zero => rfl
  | succ v' => cases v'

/-- Backward equational translation: every `CCL_βη` equation decompiles to an `STLC_βη` equation. -/
theorem decompile_respects_cclEq {A B : Ty} {c d : CCL A B}
    (h : CCLEq c d) : LamEq (decompile c) (decompile d) := by
  induction h with
  | refl f => exact .refl (decompile f)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | compCong _ _ ih1 ih2 =>
      exact .trans (lamEq_subst (singleSubst _) ih1) (lamEq_singleSubst_right ih2 _)
  | pairCong _ _ ih1 ih2 => exact .pairCong ih1 ih2
  | lamCong _ ih => exact .lamCong (lamEq_subst (singleSubst _) ih)
  | ass h g f =>
      simp only [decompile]
      rw [subst_singleSubst_singleSubst]
      exact .refl _
  | idL f =>
      simp only [decompile, subst, singleSubst]
      exact .refl _
  | idR f =>
      simp only [decompile]
      have hsub : subst (singleSubst (.var .zero)) (decompile f) = decompile f := by
        have hEq : subst (singleSubst (.var .zero)) (decompile f) = subst idSubst (decompile f) := by
          apply subst_ext
          intro C v
          cases v with
          | zero => rfl
          | succ v' => cases v'
        rw [hEq, subst_id]
      rw [hsub]
      exact .refl _
  | fstPair f g =>
      simp only [decompile, subst, singleSubst]
      exact .fstPair (decompile f) (decompile g)
  | sndPair f g =>
      simp only [decompile, subst, singleSubst]
      exact .sndPair (decompile f) (decompile g)
  | dpair f g h =>
      simp only [decompile, subst]
      exact .refl _
  | spair =>
      simp only [decompile]
      exact .pairEta (.var .zero)
  | beta f g =>
      simp only [decompile, subst, singleSubst]
      have h1 : LamEq
          (.app
            (.fst (.pair (.lam (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero)))
              (decompile f))) (decompile g)))
            (.snd (.pair (.lam (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero)))
              (decompile f))) (decompile g))))
          (.app (.lam (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f)))
            (decompile g)) :=
        .appCong (.fstPair _ _) (.sndPair _ _)
      have h2 : LamEq
          (.app (.lam (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f)))
            (decompile g))
          (subst1 (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f))
            (decompile g)) :=
        .beta _ _
      have h3 :
          subst1 (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f))
            (decompile g) =
          subst (singleSubst (.pair (.var .zero) (decompile g))) (decompile f) := by
        unfold subst1
        rw [subst_subst]
        apply subst_ext
        intro C v
        cases v with
        | zero => rfl
        | succ v' => cases v'
      rw [h3] at h2
      exact .trans h1 h2
  | @da A' B' C' D' f g =>
      simp only [decompile, subst]
      apply LamEq.lamCong
      have hL :
          subst (liftSubst (B := C') (singleSubst (decompile g)))
            (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile f)) =
          subst (singleSubst (.pair (weaken (B := C') (decompile g)) (.var .zero))) (decompile f) := by
        rw [subst_subst]
        apply subst_ext
        intro E v
        cases v with
        | zero => rfl
        | succ v' => cases v'
      have hR :
          subst (Δ := [C', A']) (singleSubst (.pair (.var (.succ .zero)) (.var .zero)))
            (subst (singleSubst (.pair (subst (singleSubst (.fst (.var .zero))) (decompile g))
              (.snd (.var .zero)))) (decompile f)) =
          subst (Δ := [C', A']) (singleSubst (.pair
            (subst (Δ := [C', A']) (singleSubst (.fst (.pair (.var (.succ .zero)) (.var .zero)))) (decompile g))
            (.snd (.pair (.var (.succ .zero)) (.var .zero))))) (decompile f) := by
        rw [subst_subst]
        apply subst_ext
        intro E v
        cases v with
        | zero =>
            simp only [singleSubst, subst]
            rw [subst_singleSubst_singleSubst]
            rfl
        | succ v' => cases v'
      rw [hL, hR]
      apply lamEq_singleSubst_right
      apply LamEq.pairCong
      · have hfst : LamEq (Γ := [C', A'])
            (subst (Δ := [C', A']) (singleSubst (.fst (.pair (.var (.succ .zero)) (.var .zero)))) (decompile g))
            (subst (Δ := [C', A']) (singleSubst (.var (.succ .zero))) (decompile g)) :=
          lamEq_singleSubst_right (Δ := [C', A']) (.fstPair (.var (.succ .zero)) (.var .zero)) (decompile g)
        rw [subst_singleSubst_var1 (C := C') (decompile g)] at hfst
        exact .symm hfst
      · exact .symm (.sndPair (.var (.succ .zero)) (.var .zero))
  | @sa A' B' =>
      simp only [decompile, subst, singleSubst]
      have heta : LamEq (Γ := [A'.arr B'])
          (.lam (.app (.var (.succ .zero)) (.var .zero))) (.var .zero) :=
        LamEq.eta (Γ := [A'.arr B']) (A := A') (B := B') (.var .zero)
      exact .trans (.lamCong (.appCong (.fstPair _ _) (.sndPair _ _))) heta
  | unitEta f => exact .unitEta (decompile f)
  | quoteComp _ _ => exact .refl _

/-- Round-trip helper for de Bruijn variables: decompiling `proj v` in `envTuple Γ` recovers
`STLC.var v` in `STLC_βη`. -/
theorem decompileInCtx_proj :
    ∀ {Γ : Ctx} {A : Ty} (v : Member A Γ),
      LamEq (decompileInCtx (proj v)) (.var v)
  | _ :: _, _, .zero => by
      simp only [decompileInCtx, proj, decompile, envTuple, subst, singleSubst]
      exact .sndPair _ _
  | B :: Γ', _, .succ v' => by
      have h0 :
          decompileInCtx (proj (.succ v' : Member _ (B :: Γ'))) =
          subst (singleSubst (.fst (.pair (weaken (B := B) (envTuple Γ')) (.var .zero))))
            (decompile (proj v')) := by
        unfold decompileInCtx
        change subst (Δ := B :: Γ') (singleSubst (.pair (weaken (B := B) (envTuple Γ')) (.var .zero)))
          (subst (Γ := [ctxTy Γ']) (Δ := [.prod (ctxTy Γ') B])
            (singleSubst (.fst (.var .zero))) (decompile (proj v'))) = _
        rw [subst_subst]
        apply subst_ext
        intro C w
        cases w with
        | zero => rfl
        | succ w' => cases w'
      rw [h0]
      have h1 : LamEq
          (subst (singleSubst (.fst (.pair (weaken (B := B) (envTuple Γ')) (.var .zero))))
            (decompile (proj v')))
          (subst (singleSubst (weaken (B := B) (envTuple Γ'))) (decompile (proj v'))) :=
        lamEq_singleSubst_right (.fstPair _ _) (decompile (proj v'))
      have h2 :
          subst (singleSubst (weaken (B := B) (envTuple Γ'))) (decompile (proj v')) =
          weaken (B := B) (decompileInCtx (proj v')) := by
        unfold weaken decompileInCtx
        rw [ren_subst]
        apply subst_ext
        intro C w
        cases w with
        | zero => rfl
        | succ w' => cases w'
      rw [h2] at h1
      exact .trans h1 (lamEq_ren (fun w => .succ w) (decompileInCtx_proj v'))

/-- **Round-Trip 1 (`STLC → CCL → STLC`):**
For every typed λ-term `t : STLC Γ A`, compiling to `CCL` and decompiling back into context `Γ`
recovers `t` up to `LamEq`. -/
theorem decompileInCtx_compile_lamEq {Γ : Ctx} :
    ∀ {A : Ty} (t : STLC Γ A), LamEq (decompileInCtx (compile t)) t
  | _, .var v => decompileInCtx_proj v
  | _, .unit => .refl .unit
  | _, .natLit n => .refl (.natLit n)
  | _, .fst t => by
      simp only [decompileInCtx, compile, decompile]
      rw [subst_singleSubst_singleSubst]
      exact .fstCong (decompileInCtx_compile_lamEq t)
  | _, .snd t => by
      simp only [decompileInCtx, compile, decompile]
      rw [subst_singleSubst_singleSubst]
      exact .sndCong (decompileInCtx_compile_lamEq t)
  | _, .pair t u => by
      simp only [decompileInCtx, compile, decompile, subst]
      exact .pairCong (decompileInCtx_compile_lamEq t) (decompileInCtx_compile_lamEq u)
  | _, .lam (A := B) t => by
      simp only [decompileInCtx, compile, decompile, subst]
      apply LamEq.lamCong
      have hEq :
          subst (liftSubst (B := B) (singleSubst (envTuple Γ)))
            (subst (singleSubst (.pair (.var (.succ .zero)) (.var .zero))) (decompile (compile t))) =
          decompileInCtx (compile t) := by
        unfold decompileInCtx
        rw [subst_subst]
        apply subst_ext
        intro C w
        cases w with
        | zero => rfl
        | succ w' => cases w'
      rw [hEq]
      exact decompileInCtx_compile_lamEq t
  | _, .app t u => by
      simp only [decompileInCtx, compile, decompile]
      rw [subst_singleSubst_singleSubst]
      simp only [subst, singleSubst]
      exact .trans (.appCong (.fstPair _ _) (.sndPair _ _))
        (.appCong (decompileInCtx_compile_lamEq t) (decompileInCtx_compile_lamEq u))

/-- Compiling a decompiled combinator `decompile c : STLC [A] B` equals `c ∘ Snd` in `CCL_βη`. -/
theorem compile_decompile_cclEq_snd :
    ∀ {A B : Ty} (c : CCL A B), CCLEq (compile (decompile c)) (.comp c .snd)
  | _, _, .id => .symm (.idL .snd)
  | _, _, .comp g f => by
      refine .trans (cclBetaEq_to_cclEq (compile_singleSubst (decompile g) (decompile f))) ?_
      refine .trans (.compCong (compile_decompile_cclEq_snd g)
        (.pairCong (.refl .term) (compile_decompile_cclEq_snd f))) ?_
      refine .trans (.ass g .snd _) ?_
      refine .trans (.compCong (.refl g) (.sndPair .term _)) ?_
      exact .symm (.ass g f .snd)
  | _, _, .term => .symm (.unitEta (.comp .term .snd))
  | _, _, .fst => .refl _
  | _, _, .snd => .refl _
  | _, _, .pair f g =>
      .trans (.pairCong (compile_decompile_cclEq_snd f) (compile_decompile_cclEq_snd g))
        (.symm (.dpair f g .snd))
  | _, _, .app =>
      .trans
        (.compCong (.refl .app)
          (.trans (.symm (.dpair .fst .snd .snd))
            (.trans (.compCong .spair (.refl .snd)) (.idL .snd))))
        (.refl _)
  | A, .arr B _, .lam f => by
      refine .trans (.lamCong ?_) (.symm (.da f .snd))
      refine .trans (cclBetaEq_to_cclEq (compile_singleSubst (Δ := [B, A])
        (decompile f) (.pair (.var (.succ .zero)) (.var .zero)))) ?_
      refine .trans (.compCong (compile_decompile_cclEq_snd f) (.refl _)) ?_
      exact .trans (.ass f .snd _) (.compCong (.refl f) (.sndPair .term _))
  | _, _, .quote n => .symm (.quoteComp n .snd)

/-- Compile a single-variable `STLC [A] B` term directly into `CCL A B` by pairing with `.term`. -/
def compileFromSingle {A B : Ty} (t : STLC [A] B) : CCL A B :=
  .comp (compile t) (.pair .term .id)

/-- **Round-Trip 2 (`CCL → STLC → CCL`):**
For every combinator `c : CCL A B`, decompiling and recompiling via `compileFromSingle` recovers
`c` up to `CCLEq`. -/
theorem compileFromSingle_decompile_cclEq {A B : Ty} (c : CCL A B) :
    CCLEq (compileFromSingle (decompile c)) c := by
  unfold compileFromSingle
  exact .trans (.compCong (compile_decompile_cclEq_snd c) (.refl _))
    (.trans (.ass c .snd (.pair .term .id))
      (.trans (.compCong (.refl c) (.sndPair .term .id)) (.idR c)))

/-- **Flagship Theorem 1 (`stlc_ccl_equational_equiv`, Curien 1986):**
Full bidirectional equational equivalence between `STLC_βη` (`LamEq`) and `CCL_βη` (`CCLEq`),
together with both round-trip isomorphism laws. -/
theorem stlc_ccl_equational_equiv :
    (∀ {Γ : Ctx} {A : Ty} (t u : STLC Γ A), LamEq t u ↔ CCLEq (compile t) (compile u)) ∧
    (∀ {A B : Ty} (c d : CCL A B), CCLEq c d ↔ LamEq (decompile c) (decompile d)) ∧
    (∀ {Γ : Ctx} {A : Ty} (t : STLC Γ A), LamEq (decompileInCtx (compile t)) t) ∧
    (∀ {A B : Ty} (c : CCL A B), CCLEq (compileFromSingle (decompile c)) c) := by
  refine ⟨?_, ?_, fun t => decompileInCtx_compile_lamEq t, fun c => compileFromSingle_decompile_cclEq c⟩
  · intro Γ A t u
    constructor
    · exact compile_respects_lamEq
    · intro h
      have hd : LamEq (decompile (compile t)) (decompile (compile u)) :=
        decompile_respects_cclEq h
      have hi : LamEq (decompileInCtx (compile t)) (decompileInCtx (compile u)) :=
        lamEq_subst (singleSubst (envTuple Γ)) hd
      exact .trans (.symm (decompileInCtx_compile_lamEq t))
        (.trans hi (decompileInCtx_compile_lamEq u))
  · intro A B c d
    constructor
    · exact decompile_respects_cclEq
    · intro h
      have hc : CCLEq (compileFromSingle (decompile c)) (compileFromSingle (decompile d)) :=
        .compCong (compile_respects_lamEq h) (.refl _)
      exact .trans (.symm (compileFromSingle_decompile_cclEq c))
        (.trans hc (compileFromSingle_decompile_cclEq d))

/-! ## 2. Flagship Theorem 2: Categorical Abstract Machine (`CAM`) Soundness & Adequacy -/

/-- Immediate constant payload for the `CAM` `Quote` instruction (`()` or a natural number). -/
inductive CAMConst : Type where
  | unit : CAMConst
  | nat : Nat → CAMConst
  deriving DecidableEq, Repr

/-- Instruction set of the Cousineau–Curien–Mauny Categorical Abstract Machine (`CAM`):
`Quote`, `Car`, `Cdr`, `Push`, `Swap`, `Cons`, `Cur`, and `App`. -/
inductive CAMInstr : Type where
  | quote : CAMConst → CAMInstr
  | car : CAMInstr
  | cdr : CAMInstr
  | push : CAMInstr
  | swap : CAMInstr
  | cons : CAMInstr
  | cur : List CAMInstr → CAMInstr
  | app : CAMInstr

/-- Runtime values manipulated in the `CAM` term/environment register and dump stack. -/
inductive CAMVal : Type where
  | vUnit : CAMVal
  | vNat : Nat → CAMVal
  | vPair : CAMVal → CAMVal → CAMVal
  | vClos : List CAMInstr → CAMVal → CAMVal

/-- Concrete four-component `CAM` machine state:
- `termCode`: current instruction stream,
- `codeStack`: return-continuation code stack (for closure calls via `App`),
- `valueEnv`: current value / environment register,
- `dumpStack`: operand stack manipulated by `Push`, `Swap`, `Cons`. -/
structure CAMState : Type where
  -- Active instruction stream.
  termCode : List CAMInstr
  -- Saved return-continuation instruction streams.
  codeStack : List (List CAMInstr)
  -- Current value / environment register.
  valueEnv : CAMVal
  -- Dump stack for saving and restoring environments and pair components.
  dumpStack : List CAMVal

/-- Construct initial `CAM` state for instruction stream `code` and initial environment `env`. -/
def camInit (code : List CAMInstr) (env : CAMVal) : CAMState :=
  ⟨code, [], env, []⟩

/-- Constructive compilation from `CCL` combinators to `CAM` instruction streams
(Cousineau–Curien–Mauny 1987). -/
def toCAM {A B : Ty} : CCL A B → List CAMInstr
  | .id => []
  | .comp g f => toCAM f ++ toCAM g
  | .term => [.quote .unit]
  | .fst => [.car]
  | .snd => [.cdr]
  | .pair f g => [.push] ++ toCAM f ++ [.swap] ++ toCAM g ++ [.cons]
  | .app => [.app]
  | .lam f => [.cur (toCAM f)]
  | .quote n => [.quote (.nat n)]

/-- Deterministic single-step transition relation `CAMStep` for the Categorical Abstract Machine. -/
inductive CAMStep : CAMState → CAMState → Prop where
  | quoteUnit (rest : List CAMInstr) (ks : List (List CAMInstr)) (v : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.quote .unit :: rest, ks, v, d⟩ ⟨rest, ks, .vUnit, d⟩
  | quoteNat (n : Nat) (rest : List CAMInstr) (ks : List (List CAMInstr))
      (v : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.quote (.nat n) :: rest, ks, v, d⟩ ⟨rest, ks, .vNat n, d⟩
  | car (rest : List CAMInstr) (ks : List (List CAMInstr))
      (v1 v2 : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.car :: rest, ks, .vPair v1 v2, d⟩ ⟨rest, ks, v1, d⟩
  | cdr (rest : List CAMInstr) (ks : List (List CAMInstr))
      (v1 v2 : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.cdr :: rest, ks, .vPair v1 v2, d⟩ ⟨rest, ks, v2, d⟩
  | push (rest : List CAMInstr) (ks : List (List CAMInstr)) (v : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.push :: rest, ks, v, d⟩ ⟨rest, ks, v, v :: d⟩
  | swap (rest : List CAMInstr) (ks : List (List CAMInstr))
      (v1 v2 : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.swap :: rest, ks, v1, v2 :: d⟩ ⟨rest, ks, v2, v1 :: d⟩
  | cons (rest : List CAMInstr) (ks : List (List CAMInstr))
      (v2 v1 : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.cons :: rest, ks, v2, v1 :: d⟩ ⟨rest, ks, .vPair v1 v2, d⟩
  | cur (c rest : List CAMInstr) (ks : List (List CAMInstr)) (v : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.cur c :: rest, ks, v, d⟩ ⟨rest, ks, .vClos c v, d⟩
  | app (c rest : List CAMInstr) (ks : List (List CAMInstr))
      (env arg : CAMVal) (d : List CAMVal) :
      CAMStep ⟨.app :: rest, ks, .vPair (.vClos c env) arg, d⟩
        ⟨c, rest :: ks, .vPair env arg, d⟩
  | ret (k : List CAMInstr) (ks : List (List CAMInstr)) (v : CAMVal) (d : List CAMVal) :
      CAMStep ⟨[], k :: ks, v, d⟩ ⟨k, ks, v, d⟩

/-- Exact `n`-step `CAM` transition relation `CAMStepN n s1 s2`. -/
inductive CAMStepN : Nat → CAMState → CAMState → Prop where
  | zero (s : CAMState) : CAMStepN 0 s s
  | succ {n : Nat} {s1 s2 s3 : CAMState} :
      CAMStep s1 s2 → CAMStepN n s2 s3 → CAMStepN (n + 1) s1 s3

/-- Reflexive-transitive `CAM` multi-step execution `CAMSteps s1 s2`. -/
def CAMSteps (s1 s2 : CAMState) : Prop :=
  ∃ n : Nat, CAMStepN n s1 s2

/-- Executable deterministic single-step `CAM` transition function. -/
def camStepOpt : CAMState → Option CAMState
  | ⟨.quote .unit :: rest, ks, _, d⟩ => some ⟨rest, ks, .vUnit, d⟩
  | ⟨.quote (.nat n) :: rest, ks, _, d⟩ => some ⟨rest, ks, .vNat n, d⟩
  | ⟨.car :: rest, ks, .vPair v1 _, d⟩ => some ⟨rest, ks, v1, d⟩
  | ⟨.cdr :: rest, ks, .vPair _ v2, d⟩ => some ⟨rest, ks, v2, d⟩
  | ⟨.push :: rest, ks, v, d⟩ => some ⟨rest, ks, v, v :: d⟩
  | ⟨.swap :: rest, ks, v1, v2 :: d⟩ => some ⟨rest, ks, v2, v1 :: d⟩
  | ⟨.cons :: rest, ks, v2, v1 :: d⟩ => some ⟨rest, ks, .vPair v1 v2, d⟩
  | ⟨.cur c :: rest, ks, v, d⟩ => some ⟨rest, ks, .vClos c v, d⟩
  | ⟨.app :: rest, ks, .vPair (.vClos c env) arg, d⟩ => some ⟨c, rest :: ks, .vPair env arg, d⟩
  | ⟨[], k :: ks, v, d⟩ => some ⟨k, ks, v, d⟩
  | _ => none

/-- Exact equivalence between the executable stepper `camStepOpt` and `CAMStep`. -/
theorem camStepOpt_eq_some_iff (s1 s2 : CAMState) :
    camStepOpt s1 = some s2 ↔ CAMStep s1 s2 := by
  constructor
  · rcases s1 with ⟨code, ks, v, d⟩
    cases code with
    | nil =>
        cases ks with
        | nil => simp [camStepOpt]
        | cons k ks' =>
            simp only [camStepOpt, Option.some.injEq]
            rintro rfl; exact .ret k ks' v d
    | cons instr rest =>
        cases instr with
        | quote c =>
            cases c with
            | unit =>
                simp only [camStepOpt, Option.some.injEq]
                rintro rfl; exact .quoteUnit rest ks v d
            | nat n =>
                simp only [camStepOpt, Option.some.injEq]
                rintro rfl; exact .quoteNat n rest ks v d
        | car =>
            cases v with
            | vPair v1 v2 =>
                simp only [camStepOpt, Option.some.injEq]
                rintro rfl; exact .car rest ks v1 v2 d
            | _ => simp [camStepOpt]
        | cdr =>
            cases v with
            | vPair v1 v2 =>
                simp only [camStepOpt, Option.some.injEq]
                rintro rfl; exact .cdr rest ks v1 v2 d
            | _ => simp [camStepOpt]
        | push =>
            simp only [camStepOpt, Option.some.injEq]
            rintro rfl; exact .push rest ks v d
        | swap =>
            cases d with
            | nil => simp [camStepOpt]
            | cons v2 d' =>
                simp only [camStepOpt, Option.some.injEq]
                rintro rfl; exact .swap rest ks v v2 d'
        | cons =>
            cases d with
            | nil => simp [camStepOpt]
            | cons v1 d' =>
                simp only [camStepOpt, Option.some.injEq]
                rintro rfl; exact .cons rest ks v v1 d'
        | cur c =>
            simp only [camStepOpt, Option.some.injEq]
            rintro rfl; exact .cur c rest ks v d
        | app =>
            cases v with
            | vPair vf arg =>
                cases vf with
                | vClos c env =>
                    simp only [camStepOpt, Option.some.injEq]
                    rintro rfl; exact .app c rest ks env arg d
                | _ => simp [camStepOpt]
            | _ => simp [camStepOpt]
  · intro h
    cases h <;> rfl

/-- Single-step determinism of `CAMStep`. -/
theorem camStep_det {s s1 s2 : CAMState} (h1 : CAMStep s s1) (h2 : CAMStep s s2) : s1 = s2 := by
  have e1 := (camStepOpt_eq_some_iff s s1).mpr h1
  have e2 := (camStepOpt_eq_some_iff s s2).mpr h2
  rw [e1] at e2
  exact Option.some.inj e2

/-- A halted `CAM` state `⟨[], [], w, d⟩` has no outgoing transitions. -/
theorem camStep_not_halted {w : CAMVal} {d : List CAMVal} {s' : CAMState}
    (h : CAMStep ⟨[], [], w, d⟩ s') : False := by
  cases h

/-- Transitivity of `CAMStepN` (adding step counts). -/
theorem camStepN_trans {m n : Nat} {s1 s2 s3 : CAMState}
    (h1 : CAMStepN m s1 s2) (h2 : CAMStepN n s2 s3) :
    CAMStepN (m + n) s1 s3 := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hs _ ih =>
      have h := CAMStepN.succ hs (ih h2)
      rwa [Nat.succ_add]

/-- Transitivity of `CAMSteps`. -/
theorem camSteps_trans {s1 s2 s3 : CAMState} (h1 : CAMSteps s1 s2) (h2 : CAMSteps s2 s3) :
    CAMSteps s1 s3 := by
  rcases h1 with ⟨m, hm⟩
  rcases h2 with ⟨n, hn⟩
  exact ⟨m + n, camStepN_trans hm hn⟩

/-- Determinism of `CAMStepN` to halted states: equal initial states reach identical halted values. -/
theorem camSteps_det {s : CAMState} {w1 w2 : CAMVal} {d1 d2 : List CAMVal}
    (h1 : CAMSteps s ⟨[], [], w1, d1⟩) (h2 : CAMSteps s ⟨[], [], w2, d2⟩) :
    w1 = w2 ∧ d1 = d2 := by
  rcases h1 with ⟨m, hm⟩
  rcases h2 with ⟨n, hn⟩
  induction m generalizing s n with
  | zero =>
      cases hm with
      | zero _ =>
          cases hn with
          | zero _ => exact ⟨rfl, rfl⟩
          | succ hs _ => exact False.elim (camStep_not_halted hs)
  | succ m ih =>
      cases hm with
      | succ hs hm' =>
          cases hn with
          | zero _ => exact False.elim (camStep_not_halted hs)
          | succ hs' hn' =>
              have heq := camStep_det hs hs'
              subst heq
              exact ih hm' hn' (n := _)

/-- Fuel-bounded computable `CAM` interpreter returning the halted `valueEnv` when `code = []`
and `codeStack = []`. -/
def camRun : Nat → CAMState → Option CAMVal
  | 0, ⟨[], [], v, []⟩ => some v
  | 0, _ => none
  | fuel + 1, s =>
      match s with
      | ⟨[], [], v, []⟩ => some v
      | _ =>
          match camStepOpt s with
          | some s' => camRun fuel s'
          | none => none

/-- Soundness of `camRun`: returning `some v` witnesses a `CAMSteps` execution to `⟨[], [], v, []⟩`. -/
theorem camRun_sound :
    ∀ (fuel : Nat) (s : CAMState) (v : CAMVal),
      camRun fuel s = some v → CAMSteps s ⟨[], [], v, []⟩
  | 0, ⟨[], [], v, []⟩, w, h => by
      simp only [camRun, Option.some.injEq] at h
      subst h
      exact ⟨0, .zero _⟩
  | 0, ⟨[], _ :: _, _, _⟩, _, h => by simp [camRun] at h
  | 0, ⟨_ :: _, _, _, _⟩, _, h => by simp [camRun] at h
  | 0, ⟨[], [], _, _ :: _⟩, _, h => by simp [camRun] at h
  | fuel + 1, s, w, h => by
      rcases s with ⟨code, ks, v, d⟩
      cases code with
      | nil =>
          cases ks with
          | nil =>
              cases d with
              | nil =>
                  simp only [camRun, Option.some.injEq] at h
                  subst h
                  exact ⟨0, .zero _⟩
              | cons _ _ =>
                  simp [camRun, camStepOpt] at h
          | cons k ks' =>
              simp only [camRun, camStepOpt] at h
              obtain ⟨n, hn⟩ := camRun_sound fuel ⟨k, ks', v, d⟩ w h
              exact ⟨n + 1, .succ (.ret k ks' v d) hn⟩
      | cons instr rest =>
          simp only [camRun] at h
          cases hs : camStepOpt ⟨instr :: rest, ks, v, d⟩ with
          | none => simp [hs] at h
          | some s' =>
              simp only [hs] at h
              obtain ⟨n, hn⟩ := camRun_sound fuel s' w h
              exact ⟨n + 1, .succ ((camStepOpt_eq_some_iff _ _).mp hs) hn⟩

/-- Completeness of `camRun`: any `n`-step `CAM` run to `⟨[], [], w, []⟩` succeeds with fuel `n`. -/
theorem camRun_complete {n : Nat} {s : CAMState} {w : CAMVal}
    (h : CAMStepN n s ⟨[], [], w, []⟩) :
    camRun n s = some w := by
  induction n generalizing s with
  | zero =>
      cases h with
      | zero _ => rfl
  | succ k ih =>
      cases h with
      | succ hs h' =>
          have hopt : camStepOpt s = some _ := (camStepOpt_eq_some_iff s _).mpr hs
          cases hs <;> simp [camRun, hopt, ih h']

/-- Exact equivalence between fuel-bounded `camRun` and `CAMSteps`. -/
theorem camRun_iff_camSteps (s : CAMState) (w : CAMVal) :
    (∃ fuel, camRun fuel s = some w) ↔ CAMSteps s ⟨[], [], w, []⟩ :=
  ⟨fun ⟨f, hf⟩ => camRun_sound f s w hf, fun ⟨n, hn⟩ => ⟨n, camRun_complete hn⟩⟩

/-- Inversion helper: if `s1` steps to `s1'` and reaches a halted state in `k` steps, then `k = k' + 1`
and `s1'` reaches the same halted state in `k'` steps. -/
theorem camStepN_inv_step {k : Nat} {s1 s1' : CAMState} {w : CAMVal}
    (hn : CAMStepN k s1 ⟨[], [], w, []⟩) (hs : CAMStep s1 s1') :
    ∃ k', k = k' + 1 ∧ CAMStepN k' s1' ⟨[], [], w, []⟩ := by
  cases hn with
  | zero _ => exact False.elim (camStep_not_halted hs)
  | succ hs' hn' =>
      have heq := camStep_det hs hs'
      subst heq
      exact ⟨_, rfl, hn'⟩

/-! ### Call-by-Value `STLC` Operational Semantics & Exact `CAM` Adequacy -/

mutual
/-- Intrinsically typed call-by-value `STLC` values (with lexical closures). -/
inductive CBVVal : Ty → Type where
  | vUnit : CBVVal .unit
  | vNat : Nat → CBVVal .nat
  | vPair {A B : Ty} : CBVVal A → CBVVal B → CBVVal (.prod A B)
  | vClos {Γ : Ctx} {A B : Ty} : STLC (A :: Γ) B → CBVEnv Γ → CBVVal (.arr A B)

/-- Intrinsically typed call-by-value environments matching a context `Γ`. -/
inductive CBVEnv : Ctx → Type where
  | nil : CBVEnv []
  | cons {Γ : Ctx} {A : Ty} : CBVEnv Γ → CBVVal A → CBVEnv (A :: Γ)
end

/-- Typed de Bruijn variable lookup in a call-by-value environment `CBVEnv Γ`. -/
def cbvLookup {Γ : Ctx} {A : Ty} : Member A Γ → CBVEnv Γ → CBVVal A
  | .zero, .cons _ v => v
  | .succ x, .cons ρ _ => cbvLookup x ρ

/-- Big-step call-by-value operational semantics `CBVEval ρ t v` for `STLC`. -/
inductive CBVEval : {Γ : Ctx} → {A : Ty} → CBVEnv Γ → STLC Γ A → CBVVal A → Prop where
  | var {Γ : Ctx} {A : Ty} (ρ : CBVEnv Γ) (x : Member A Γ) :
      CBVEval ρ (.var x) (cbvLookup x ρ)
  | unit {Γ : Ctx} (ρ : CBVEnv Γ) :
      CBVEval ρ .unit .vUnit
  | natLit {Γ : Ctx} (ρ : CBVEnv Γ) (n : Nat) :
      CBVEval ρ (.natLit n) (.vNat n)
  | fst {Γ : Ctx} {A B : Ty} {ρ : CBVEnv Γ} {t : STLC Γ (.prod A B)}
      {v1 : CBVVal A} {v2 : CBVVal B} :
      CBVEval ρ t (.vPair v1 v2) → CBVEval ρ (.fst t) v1
  | snd {Γ : Ctx} {A B : Ty} {ρ : CBVEnv Γ} {t : STLC Γ (.prod A B)}
      {v1 : CBVVal A} {v2 : CBVVal B} :
      CBVEval ρ t (.vPair v1 v2) → CBVEval ρ (.snd t) v2
  | pair {Γ : Ctx} {A B : Ty} {ρ : CBVEnv Γ} {t : STLC Γ A} {u : STLC Γ B}
      {v1 : CBVVal A} {v2 : CBVVal B} :
      CBVEval ρ t v1 → CBVEval ρ u v2 → CBVEval ρ (.pair t u) (.vPair v1 v2)
  | lam {Γ : Ctx} {A B : Ty} (ρ : CBVEnv Γ) (t : STLC (A :: Γ) B) :
      CBVEval ρ (.lam t) (.vClos t ρ)
  | app {Γ Δ : Ctx} {A B : Ty} {ρ : CBVEnv Γ} {ρ' : CBVEnv Δ}
      {t : STLC Γ (.arr A B)} {u : STLC Γ A} {body : STLC (A :: Δ) B}
      {va : CBVVal A} {vr : CBVVal B} :
      CBVEval ρ t (.vClos body ρ') →
      CBVEval ρ u va →
      CBVEval (.cons ρ' va) body vr →
      CBVEval ρ (.app t u) vr

mutual
/-- Compile a call-by-value `STLC` value into its `CAM` runtime value representation. -/
def valToCAM {A : Ty} : CBVVal A → CAMVal
  | .vUnit => .vUnit
  | .vNat n => .vNat n
  | .vPair v1 v2 => .vPair (valToCAM v1) (valToCAM v2)
  | .vClos body ρ => .vClos (toCAM (compile body)) (envToCAM ρ)

/-- Compile a call-by-value environment into its left-nested `CAM` pair value. -/
def envToCAM {Γ : Ctx} : CBVEnv Γ → CAMVal
  | .nil => .vUnit
  | .cons ρ v => .vPair (envToCAM ρ) (valToCAM v)
end

/-- `CAM` completeness for de Bruijn variable lookup `proj x` under arbitrary continuation frames. -/
theorem cam_complete_proj :
    ∀ {Γ : Ctx} {A : Ty} (x : Member A Γ) (ρ : CBVEnv Γ)
      (rest : List CAMInstr) (ks : List (List CAMInstr)) (d : List CAMVal),
      CAMSteps ⟨toCAM (proj x) ++ rest, ks, envToCAM ρ, d⟩
        ⟨rest, ks, valToCAM (cbvLookup x ρ), d⟩
  | _ :: _, _, .zero, .cons _ _, rest, ks, d =>
      ⟨1, .succ (.cdr rest ks _ _ d) (.zero _)⟩
  | _ :: _, _, .succ x', .cons ρ' v, rest, ks, d => by
      simp only [proj, toCAM, List.cons_append, List.nil_append, envToCAM, cbvLookup]
      exact camSteps_trans
        ⟨1, .succ (.car (toCAM (proj x') ++ rest) ks (envToCAM ρ') (valToCAM v) d) (.zero _)⟩
        (cam_complete_proj x' ρ' rest ks d)

/-- **Completeness of `CAM` w.r.t. CBV `STLC` (framed):**
Every big-step CBV derivation `CBVEval ρ t v` is faithfully simulated by the compiled `CAM` code
under any continuation `rest`, code stack `ks`, and dump stack `d`. -/
theorem cam_complete_gen {Γ : Ctx} {A : Ty} {ρ : CBVEnv Γ} {t : STLC Γ A} {v : CBVVal A}
    (h : CBVEval ρ t v) :
    ∀ (rest : List CAMInstr) (ks : List (List CAMInstr)) (d : List CAMVal),
      CAMSteps ⟨toCAM (compile t) ++ rest, ks, envToCAM ρ, d⟩
        ⟨rest, ks, valToCAM v, d⟩ := by
  induction h with
  | var ρ x =>
      intro rest ks d
      exact cam_complete_proj x ρ rest ks d
  | unit ρ =>
      intro rest ks d
      exact ⟨1, .succ (.quoteUnit rest ks (envToCAM ρ) d) (.zero _)⟩
  | natLit ρ n =>
      intro rest ks d
      exact ⟨1, .succ (.quoteNat n rest ks (envToCAM ρ) d) (.zero _)⟩
  | fst _ ih =>
      intro rest ks d
      simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append]
      exact camSteps_trans (ih (.car :: rest) ks d)
        ⟨1, .succ (.car rest ks _ _ d) (.zero _)⟩
  | snd _ ih =>
      intro rest ks d
      simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append]
      exact camSteps_trans (ih (.cdr :: rest) ks d)
        ⟨1, .succ (.cdr rest ks _ _ d) (.zero _)⟩
  | pair _ _ ih1 ih2 =>
      intro rest ks d
      simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append]
      refine camSteps_trans ⟨1, .succ (.push _ ks _ d) (.zero _)⟩ ?_
      refine camSteps_trans (ih1 (.swap :: (toCAM (compile _) ++ (.cons :: rest))) ks _) ?_
      refine camSteps_trans ⟨1, .succ (.swap _ ks _ _ d) (.zero _)⟩ ?_
      refine camSteps_trans (ih2 (.cons :: rest) ks _) ?_
      exact ⟨1, .succ (.cons rest ks _ _ d) (.zero _)⟩
  | lam ρ t =>
      intro rest ks d
      exact ⟨1, .succ (.cur (toCAM (compile t)) rest ks (envToCAM ρ) d) (.zero _)⟩
  | app _ _ _ ihf iha ihb =>
      intro rest ks d
      simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append]
      refine camSteps_trans ⟨1, .succ (.push _ ks _ d) (.zero _)⟩ ?_
      refine camSteps_trans (ihf (.swap :: (toCAM (compile _) ++ (.cons :: .app :: rest))) ks _) ?_
      refine camSteps_trans ⟨1, .succ (.swap _ ks _ _ d) (.zero _)⟩ ?_
      refine camSteps_trans (iha (.cons :: .app :: rest) ks _) ?_
      refine camSteps_trans ⟨1, .succ (.cons (.app :: rest) ks _ _ d) (.zero _)⟩ ?_
      refine camSteps_trans ⟨1, .succ (.app _ rest ks _ _ d) (.zero _)⟩ ?_
      have hb := ihb [] (rest :: ks) d
      simp only [List.append_nil] at hb
      refine camSteps_trans hb ?_
      exact ⟨1, .succ (.ret rest ks _ d) (.zero _)⟩

/-- Soundness helper for de Bruijn variable lookup `proj x` in `CAMStepN`. -/
theorem cam_sound_proj :
    ∀ {Γ : Ctx} {A : Ty} (x : Member A Γ) (ρ : CBVEnv Γ)
      (k : Nat) (rest : List CAMInstr) (ks : List (List CAMInstr))
      (d : List CAMVal) (w : CAMVal),
      CAMStepN k ⟨toCAM (proj x) ++ rest, ks, envToCAM ρ, d⟩ ⟨[], [], w, []⟩ →
      ∃ k', k' < k ∧ CAMStepN k' ⟨rest, ks, valToCAM (cbvLookup x ρ), d⟩ ⟨[], [], w, []⟩
  | _ :: _, _, .zero, .cons ρ' v, k, rest, ks, d, w, hn => by
      simp only [proj, toCAM, List.cons_append, List.nil_append, envToCAM, cbvLookup] at hn ⊢
      obtain ⟨k', rfl, hk'⟩ := camStepN_inv_step hn (.cdr rest ks (envToCAM ρ') (valToCAM v) d)
      exact ⟨k', Nat.lt_succ_self k', hk'⟩
  | _ :: _, _, .succ x', .cons ρ' v, k, rest, ks, d, w, hn => by
      simp only [proj, toCAM, List.cons_append, List.nil_append, envToCAM, cbvLookup] at hn ⊢
      obtain ⟨k1, rfl, hk1⟩ :=
        camStepN_inv_step hn (.car (toCAM (proj x') ++ rest) ks (envToCAM ρ') (valToCAM v) d)
      obtain ⟨k2, hlt, hk2⟩ := cam_sound_proj x' ρ' k1 rest ks d w hk1
      exact ⟨k2, Nat.lt_trans hlt (Nat.lt_succ_self k1), hk2⟩

/-- **Soundness of `CAM` w.r.t. CBV `STLC` (by strong induction on step count `k` and term `t`):**
If `toCAM (compile t) ++ rest` reaches halted value `w` in `k` steps, then `t` evaluates in CBV to
a well-typed value `v` and the remaining continuation `rest` reaches `w` in strictly fewer steps. -/
theorem cam_sound_gen :
    ∀ (k : Nat) {Γ : Ctx} {A : Ty} (t : STLC Γ A) (ρ : CBVEnv Γ)
      (rest : List CAMInstr) (ks : List (List CAMInstr)) (d : List CAMVal) (w : CAMVal),
      CAMStepN k ⟨toCAM (compile t) ++ rest, ks, envToCAM ρ, d⟩ ⟨[], [], w, []⟩ →
      ∃ (v : CBVVal A) (k' : Nat),
        k' < k ∧ CBVEval ρ t v ∧
        CAMStepN k' ⟨rest, ks, valToCAM v, d⟩ ⟨[], [], w, []⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
      intro Γ A t
      induction t with
      | var x =>
          intro ρ rest ks d w hn
          obtain ⟨k', hlt, hk'⟩ := cam_sound_proj x ρ k rest ks d w hn
          exact ⟨cbvLookup x ρ, k', hlt, .var ρ x, hk'⟩
      | unit =>
          intro ρ rest ks d w hn
          obtain ⟨k', rfl, hk'⟩ := camStepN_inv_step hn (.quoteUnit rest ks (envToCAM ρ) d)
          exact ⟨.vUnit, k', Nat.lt_succ_self k', .unit ρ, hk'⟩
      | natLit n =>
          intro ρ rest ks d w hn
          obtain ⟨k', rfl, hk'⟩ := camStepN_inv_step hn (.quoteNat n rest ks (envToCAM ρ) d)
          exact ⟨.vNat n, k', Nat.lt_succ_self k', .natLit ρ n, hk'⟩
      | fst u ihu =>
          intro ρ rest ks d w hn
          simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append] at hn
          obtain ⟨vp, k1, hlt1, hvp, hk1⟩ := ihu ρ (.car :: rest) ks d w hn
          cases vp with
          | vPair v1 v2 =>
              obtain ⟨k2, rfl, hk2⟩ :=
                camStepN_inv_step hk1 (.car rest ks (valToCAM v1) (valToCAM v2) d)
              exact ⟨v1, k2, Nat.lt_trans (Nat.lt_succ_self k2) hlt1, .fst hvp, hk2⟩
      | snd u ihu =>
          intro ρ rest ks d w hn
          simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append] at hn
          obtain ⟨vp, k1, hlt1, hvp, hk1⟩ := ihu ρ (.cdr :: rest) ks d w hn
          cases vp with
          | vPair v1 v2 =>
              obtain ⟨k2, rfl, hk2⟩ :=
                camStepN_inv_step hk1 (.cdr rest ks (valToCAM v1) (valToCAM v2) d)
              exact ⟨v2, k2, Nat.lt_trans (Nat.lt_succ_self k2) hlt1, .snd hvp, hk2⟩
      | pair u1 u2 _ _ =>
          intro ρ rest ks d w hn
          simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append] at hn
          obtain ⟨k1, rfl, hk1⟩ := camStepN_inv_step hn (.push _ ks (envToCAM ρ) d)
          obtain ⟨v1, k2, hlt2, hv1, hk2⟩ :=
            ihk k1 (Nat.lt_succ_self k1) u1 ρ
              (.swap :: (toCAM (compile u2) ++ (.cons :: rest))) ks (envToCAM ρ :: d) w hk1
          obtain ⟨k3, rfl, hk3⟩ :=
            camStepN_inv_step hk2 (.swap _ ks (valToCAM v1) (envToCAM ρ) d)
          obtain ⟨v2, k4, hlt4, hv2, hk4⟩ :=
            ihk k3 (Nat.lt_trans (Nat.lt_succ_self k3) (Nat.lt_trans hlt2 (Nat.lt_succ_self k1)))
              u2 ρ (.cons :: rest) ks (valToCAM v1 :: d) w hk3
          obtain ⟨k5, rfl, hk5⟩ :=
            camStepN_inv_step hk4 (.cons rest ks (valToCAM v2) (valToCAM v1) d)
          have hlt : k5 < k1 + 1 :=
            Nat.lt_trans (Nat.lt_succ_self k5)
              (Nat.lt_trans hlt4 (Nat.lt_trans (Nat.lt_succ_self k3)
                (Nat.lt_trans hlt2 (Nat.lt_succ_self k1))))
          exact ⟨.vPair v1 v2, k5, hlt, .pair hv1 hv2, hk5⟩
      | lam body _ =>
          intro ρ rest ks d w hn
          obtain ⟨k', rfl, hk'⟩ :=
            camStepN_inv_step hn (.cur (toCAM (compile body)) rest ks (envToCAM ρ) d)
          exact ⟨.vClos body ρ, k', Nat.lt_succ_self k', .lam ρ body, hk'⟩
      | app u1 u2 _ _ =>
          intro ρ rest ks d w hn
          simp only [compile, toCAM, List.append_assoc, List.cons_append, List.nil_append] at hn
          obtain ⟨k1, rfl, hk1⟩ := camStepN_inv_step hn (.push _ ks (envToCAM ρ) d)
          obtain ⟨vf, k2, hlt2, hvf, hk2⟩ :=
            ihk k1 (Nat.lt_succ_self k1) u1 ρ
              (.swap :: (toCAM (compile u2) ++ (.cons :: .app :: rest))) ks (envToCAM ρ :: d) w hk1
          cases vf with
          | vClos body ρ' =>
              obtain ⟨k3, rfl, hk3⟩ :=
                camStepN_inv_step hk2 (.swap _ ks _ (envToCAM ρ) d)
              have hk3_lt : k3 < k1 + 1 :=
                Nat.lt_trans (Nat.lt_succ_self k3) (Nat.lt_trans hlt2 (Nat.lt_succ_self k1))
              obtain ⟨va, k4, hlt4, hva, hk4⟩ :=
                ihk k3 hk3_lt u2 ρ (.cons :: .app :: rest) ks
                  (valToCAM (.vClos body ρ') :: d) w hk3
              obtain ⟨k5, rfl, hk5⟩ :=
                camStepN_inv_step hk4 (.cons (.app :: rest) ks (valToCAM va) _ d)
              obtain ⟨k6, rfl, hk6⟩ :=
                camStepN_inv_step hk5 (.app (toCAM (compile body)) rest ks (envToCAM ρ') (valToCAM va) d)
              have hk6_lt : k6 < k1 + 1 :=
                Nat.lt_trans (Nat.lt_succ_self k6)
                  (Nat.lt_trans (Nat.lt_succ_self (k6 + 1)) (Nat.lt_trans hlt4 hk3_lt))
              have hk6' : CAMStepN k6
                  ⟨toCAM (compile body) ++ [], rest :: ks, envToCAM (.cons ρ' va), d⟩
                  ⟨[], [], w, []⟩ := by
                simpa [envToCAM] using hk6
              obtain ⟨vr, k7, hlt7, hvr, hk7⟩ :=
                ihk k6 hk6_lt body (.cons ρ' va) [] (rest :: ks) d w hk6'
              obtain ⟨k8, rfl, hk8⟩ := camStepN_inv_step hk7 (.ret rest ks (valToCAM vr) d)
              have hlt : k8 < k1 + 1 :=
                Nat.lt_trans (Nat.lt_succ_self k8) (Nat.lt_trans hlt7 hk6_lt)
              exact ⟨vr, k8, hlt, .app hvf hva hvr, hk8⟩

/-- **Flagship Theorem 2 (`cam_eval_iff_cbv`, Cousineau–Curien–Mauny 1987):**
The Categorical Abstract Machine executes `toCAM (compile t)` from initial environment `envToCAM ρ`
to halted value `w` if and only if `t` evaluates under big-step call-by-value `STLC` to a typed
value `v` with `w = valToCAM v`. -/
theorem cam_eval_iff_cbv {Γ : Ctx} {A : Ty} (ρ : CBVEnv Γ) (t : STLC Γ A) (w : CAMVal) :
    CAMSteps (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], w, []⟩ ↔
      ∃ v : CBVVal A, CBVEval ρ t v ∧ w = valToCAM v := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : CAMStepN k ⟨toCAM (compile t) ++ [], [], envToCAM ρ, []⟩ ⟨[], [], w, []⟩ := by
      simpa [camInit] using hk
    obtain ⟨v, k', _, hv, hk'⟩ := cam_sound_gen k t ρ [] [] [] w hk'
    cases hk' with
    | zero _ => exact ⟨v, hv, rfl⟩
    | succ hs _ => exact False.elim (camStep_not_halted hs)
  · rintro ⟨v, hv, rfl⟩
    have h := cam_complete_gen hv [] [] []
    simpa [camInit] using h

/-- Concrete observable natural-number corollary of `cam_eval_iff_cbv`:
`CAM` evaluates a `Ty.nat`-typed `STLC` term to `.vNat n` iff CBV evaluates it to `.vNat n`. -/
theorem cam_eval_nat_iff_cbv {Γ : Ctx} (ρ : CBVEnv Γ) (t : STLC Γ .nat) (n : Nat) :
    CAMSteps (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], .vNat n, []⟩ ↔
      CBVEval ρ t (.vNat n) := by
  rw [cam_eval_iff_cbv]
  constructor
  · rintro ⟨v, hv, hEq⟩
    cases v with
    | vNat m =>
        injection hEq with hm
        subst hm
        exact hv
  · intro hv
    exact ⟨.vNat n, hv, rfl⟩

/-! ## 3. Flagship Theorem 3: Sharpness Separation `CCL_β ⊊ CCL_βη` & `rfl` CAM Traces -/

/-- Non-extensional tagged-set type interpretation separating weak `CCL_β` from strong `CCL_βη`:
- `unit` has 2 elements (`Bool`), so `Id ≠ Term` (refuting `UnitEta`),
- `prod A B` carries a Boolean tag (`Bool × (M A × M B)`), with `pair` always emitting `true`,
  so `⟨Fst, Snd⟩ ≠ Id` on `false`-tagged pairs (refuting `SPair`),
- `arr A B` carries a Boolean tag (`Bool × (M A → M B)`), with `lam` always emitting `true`,
  so `Λ(App) ≠ Id` on `false`-tagged functions (refuting `SA`). -/
def taggedTy : Ty → Type
  | .unit => Bool
  | .base _ => Nat
  | .prod A B => Bool × (taggedTy A × taggedTy B)
  | .arr A B => Bool × (taggedTy A → taggedTy B)

/-- Non-extensional `CCL_β` combinator interpretation into `taggedTy`. -/
def evalTagged : {A B : Ty} → CCL A B → taggedTy A → taggedTy B
  | _, _, .id => fun x => x
  | _, _, .comp g f => fun x => evalTagged g (evalTagged f x)
  | _, _, .term => fun _ => false
  | _, _, .fst => fun p => p.2.1
  | _, _, .snd => fun p => p.2.2
  | _, _, .pair f g => fun x => (true, (evalTagged f x, evalTagged g x))
  | _, _, .app => fun p => p.2.1.2 p.2.2
  | _, _, .lam f => fun a => (true, fun b => evalTagged f (true, (a, b)))
  | _, _, .quote n => fun _ => n

/-- Every equation of weak `CCL_β` is sound in the non-extensional `evalTagged` model. -/
theorem cclBetaEq_sound_tagged {A B : Ty} {f g : CCL A B} (h : CCLBetaEq f g) :
    evalTagged f = evalTagged g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | compCong _ _ ih1 ih2 => rw [evalTagged, evalTagged, ih1, ih2]
  | pairCong _ _ ih1 ih2 => rw [evalTagged, evalTagged, ih1, ih2]
  | lamCong _ ih => rw [evalTagged, evalTagged, ih]
  | ass _ _ _ => rfl
  | idL _ => rfl
  | idR _ => rfl
  | fstPair _ _ => rfl
  | sndPair _ _ => rfl
  | dpair _ _ _ => rfl
  | beta _ _ => rfl
  | da _ _ => rfl
  | termComp _ => rfl
  | quoteComp _ _ => rfl

/-- `SPair` (`⟨Fst, Snd⟩ = Id`) is unprovable in weak `CCL_β`. -/
theorem spair_not_provable_in_cclBeta :
    ¬ CCLBetaEq (.pair (.fst : CCL (.prod .nat .nat) .nat) .snd) .id := by
  intro h
  have hs := congrFun (cclBetaEq_sound_tagged h) (false, ((0 : Nat), (0 : Nat)))
  have htag : true = false := congrArg Prod.fst hs
  exact Bool.noConfusion htag

/-- `SA` (`Λ(App) = Id`) is unprovable in weak `CCL_β`. -/
theorem sa_not_provable_in_cclBeta :
    ¬ CCLBetaEq (.lam (.app : CCL (.prod (.arr .nat .nat) .nat) .nat)) .id := by
  intro h
  have hs := congrFun (cclBetaEq_sound_tagged h) (false, fun (n : Nat) => n)
  have htag : true = false := congrArg Prod.fst hs
  exact Bool.noConfusion htag

/-- `UnitEta` (`Id = Term` at `unit → unit`) is unprovable in weak `CCL_β`. -/
theorem unitEta_not_provable_in_cclBeta :
    ¬ CCLBetaEq (.id : CCL .unit .unit) .term := by
  intro h
  have hs := congrFun (cclBetaEq_sound_tagged h) true
  simp [evalTagged] at hs

/-- **Flagship Theorem 3a (`cclBeta_strictly_weaker_than_cclEta`):**
`CCL_β ⊊ CCL_βη`: every `CCL_β` equation holds in `CCL_βη`, while `SPair`, `SA`, and `UnitEta`
are all provable in `CCL_βη` yet unprovable in `CCL_β`. -/
theorem cclBeta_strictly_weaker_than_cclEta :
    (∀ {A B : Ty} (f g : CCL A B), CCLBetaEq f g → CCLEq f g) ∧
    (CCLEq (.pair (.fst : CCL (.prod .nat .nat) .nat) .snd) .id ∧
     ¬ CCLBetaEq (.pair (.fst : CCL (.prod .nat .nat) .nat) .snd) .id) ∧
    (CCLEq (.lam (.app : CCL (.prod (.arr .nat .nat) .nat) .nat)) .id ∧
     ¬ CCLBetaEq (.lam (.app : CCL (.prod (.arr .nat .nat) .nat) .nat)) .id) ∧
    (CCLEq (.id : CCL .unit .unit) .term ∧
     ¬ CCLBetaEq (.id : CCL .unit .unit) .term) :=
  ⟨fun _ _ h => cclBetaEq_to_cclEq h,
   ⟨.spair, spair_not_provable_in_cclBeta⟩,
   ⟨.sa, sa_not_provable_in_cclBeta⟩,
   ⟨.unitEta .id, unitEta_not_provable_in_cclBeta⟩⟩

/-! ### Concrete Kernel-Checked `rfl` CAM Execution Witnesses -/

/-- Closed `STLC` K-combinator application `(λx. λy. x) 42 7 : STLC [] .nat`. -/
def kAppWitness : STLC [] .nat :=
  .app (.app (.lam (.lam (.var (.succ .zero)))) (.natLit 42)) (.natLit 7)

/-- Closed `STLC` pairing and projection witness `snd (pair ((λx. x) 10) (fst (pair 99 0)))`. -/
def pairProjWitness : STLC [] .nat :=
  .snd (.pair (.app (.lam (.var .zero)) (.natLit 10)) (.fst (.pair (.natLit 99) (.natLit 0))))

/-- Church numeral type `(A → A) → A → A`. -/
abbrev churchNatTy (A : Ty) : Ty := .arr (.arr A A) (.arr A A)

/-- Closed `STLC` Church numeral `c_n = λf. λx. f^n x : STLC [] (churchNatTy A)`. -/
def churchNat (A : Ty) (n : Nat) : STLC [] (churchNatTy A) :=
  .lam (.lam (iter n))
where
  -- Helper building `f^n x` inside context `[A, A → A]`.
  iter : Nat → STLC [A, .arr A A] A
    | 0 => .var .zero
    | k + 1 => .app (.var (.succ .zero)) (iter k)

/-- Closed pair-swapping closure `λp. (snd p, fst p) : STLC [] ((nat × nat) → (nat × nat))`. -/
def swapPairTerm : STLC [] (.arr (.prod .nat .nat) (.prod .nat .nat)) :=
  .lam (.pair (.snd (.var .zero)) (.fst (.var .zero)))

/-- Church numeral `c_2` applied to `swapPairTerm` and `(1, 2)` (even flips → `(1, 2)`). -/
def church2SwapWitness : STLC [] (.prod .nat .nat) :=
  .app (.app (churchNat (.prod .nat .nat) 2) swapPairTerm) (.pair (.natLit 1) (.natLit 2))

/-- Church numeral `c_3` applied to `swapPairTerm` and `(1, 2)` (odd flips → `(2, 1)`). -/
def church3SwapWitness : STLC [] (.prod .nat .nat) :=
  .app (.app (churchNat (.prod .nat .nat) 3) swapPairTerm) (.pair (.natLit 1) (.natLit 2))

/-- Nested closure application `(λx. (λy. (λz. (x, (y, z)))) 20 30) 10` returning `(10, (20, 30))`. -/
def nestedClosureWitness : STLC [] (.prod .nat (.prod .nat .nat)) :=
  .app
    (.lam (.app (.app (.lam (.lam (.pair (.var (.succ (.succ .zero)))
      (.pair (.var (.succ .zero)) (.var .zero))))) (.natLit 20)) (.natLit 30)))
    (.natLit 10)

/-- **Flagship Theorem 3b (`cam_kernel_checked_traces`):**
Kernel-checked `rfl` `CAM` execution traces for higher-order K-combinator closure application,
pairing projections, Church numerals `c_2`/`c_3` over pair-swapping closures, and nested closures,
paired with `CBVEval` soundness via `cam_eval_iff_cbv`. -/
theorem cam_kernel_checked_traces :
    camRun 30 (camInit (toCAM (compile kAppWitness)) .vUnit) = some (.vNat 42) ∧
    camRun 30 (camInit (toCAM (compile pairProjWitness)) .vUnit) = some (.vNat 99) ∧
    camRun 80 (camInit (toCAM (compile church2SwapWitness)) .vUnit) =
      some (.vPair (.vNat 1) (.vNat 2)) ∧
    camRun 100 (camInit (toCAM (compile church3SwapWitness)) .vUnit) =
      some (.vPair (.vNat 2) (.vNat 1)) ∧
    camRun 60 (camInit (toCAM (compile nestedClosureWitness)) .vUnit) =
      some (.vPair (.vNat 10) (.vPair (.vNat 20) (.vNat 30))) ∧
    CBVEval .nil kAppWitness (.vNat 42) ∧
    CBVEval .nil pairProjWitness (.vNat 99) := by
  have hk : camRun 30 (camInit (toCAM (compile kAppWitness)) .vUnit) = some (.vNat 42) := rfl
  have hp : camRun 30 (camInit (toCAM (compile pairProjWitness)) .vUnit) = some (.vNat 99) := rfl
  have hcbvk : CBVEval .nil kAppWitness (.vNat 42) :=
    (cam_eval_nat_iff_cbv .nil kAppWitness 42).mp (camRun_sound 30 _ _ hk)
  have hcbvp : CBVEval .nil pairProjWitness (.vNat 99) :=
    (cam_eval_nat_iff_cbv .nil pairProjWitness 99).mp (camRun_sound 30 _ _ hp)
  exact ⟨hk, hp, rfl, rfl, rfl, hcbvk, hcbvp⟩

end PNP.Curien86CCLEquivAndCAMTheorem
