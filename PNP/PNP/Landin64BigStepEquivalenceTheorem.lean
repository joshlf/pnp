/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Landin64SECDMachineCore
import PNP.Landin64EnvironmentClosureCore

/-!
# Landin (1964) SECD Compiler Soundness, Completeness, Tail-Call Bounds, & Scope Sharpness

This module proves **Flagship Theorem 2 (SECD Compiler Soundness & Completeness — Landin 1964
Main Theorem)** and **Flagship Theorem 3 (Tail-Call Optimization Dump Bound & Static-vs.-Dynamic
Scope Sharpness)** for P. J. Landin's SECD abstract machine (*"The Mechanical Evaluation of
Expressions"*, *The Computer Journal* **6**(4):308–320, January 1964,
`doi:10.1093/comjnl/6.4.308`).

## Contents

1. **Semantic-to-SECD Value Compilation (`compileVal`, `compileEnv`, `compileTailVal`):**
   - Structural homomorphisms lifting source-level lexical closures `SVal` to SECD runtime values
     `Val` for both the standard compiler `compile` and the tail-call optimizing compiler
     `compileTailSub` / `compileTail`.
2. **Flagship Theorem 2 — Standard SECD Compiler Soundness & Completeness:**
   - **Generalized Completeness (`landin64_secd_complete_gen`):**
     `EvalEnv E e sv → ⟨S, compileEnv E, compile e ++ C, D⟩ ↦*_SECD ⟨compileVal sv :: S, ...⟩`.
   - **Generalized Soundness (`landin64_secd_sound_gen`):**
     proved via step-indexed strong induction on `SECDStepN n` (no decompiler assumptions or
     extra axioms!).
   - **Exact Bidirectional Equivalence (`landin64_secd_iff_evalEnv`,
     `landin64_secd_iff_evalEnv_nat`, `landin64_secd_iff_evalSubst_nat`):**
     uniting SECD bytecode execution, lexical-environment CBV semantics, and Plotkin's
     substitution-based CBV semantics `λ_v`.
3. **Tail-Call Optimizing Compiler Equivalence (`secd_tail_iff_evalEnv`, `secd_tail_equiv`):**
   - Full completeness and strong-induction soundness for `compileTailSub` / `compileTail`,
     proving exact semantic preservation (`secd_tail_equiv`, `secd_tail_iff_evalEnv_nat`) between
     standard `APPLY` and tail-call optimized `TAILAPPLY`.
4. **Flagship Theorem 3 — Dump-Depth Sharpness (`O(1)` vs. `Ω(k)`), Scope Separation, & Traces:**
   - **Dump-Depth Sharpness (`landin64_dump_depth_sharpness`):** on the `k`-step tail-recursive
     countdown `countdownProg k`, tail-call optimization executes in **constant Dump depth `≤ 1`**
     (`SECDStepMaxDump 1`) for every `k : Nat`, whereas standard non-tail `APPLY` reaches Dump
     depth `≥ k + 1` (`SECDReachesDumpDepth (k + 1)`) and violates every Dump bound `≤ k`!
   - **Static vs. Dynamic Scope Separation (`landin64_static_vs_dynamic_scope_separation`):**
     on `let x = 1 in let f = λ y. x + y in let x = 10 in f 5`, both SECD machines and CBV
     substitution produce `6` while dynamic scoping produces `15` (`6 ≠ 15`).
   - **Kernel-Verified Concrete SECD Traces (`landin64_concrete_secd_traces`):**
     certified purely by kernel `decide` and inductive evaluation: closure capture
     `(λ x. λ y. x) 3 4 = 3`, higher-order application `applyTwice (+3) 10 = 16`, recursive
     `sumTo 5 = 15`, general recursive factorial `evalEnv_fact n` (`fact 4 = 24`), lexical scope
     `scopeSepAE = 6`, and concrete Dump-depth contrast (`5` vs. `1`) on `countdownProg 4`.
-/

namespace PNP.Landin64BigStepEquivalenceTheorem

open PNP.Landin64SECDMachineCore
open PNP.Landin64EnvironmentClosureCore

/-! ## Section 1: Semantic-to-SECD Value Compilation Homomorphisms -/

mutual
  /-- Compile a source-level lexical value `SVal` into its standard SECD runtime value `Val`. -/
  def compileVal : SVal → Val
    | .sNat n => .vNat n
    | .sClos body env => .vClos (compile body ++ [.RETURN]) (compileEnv env)
    | .sRecClos body env => .vRecClos (compile body ++ [.RETURN]) (compileEnv env)

  /-- Compile a source-level lexical environment `SEnv` into an SECD runtime environment `Env`. -/
  def compileEnv : SEnv → Env
    | [] => []
    | v :: vs => compileVal v :: compileEnv vs
end

/-- `compileEnv` agrees extensionally with `List.map compileVal`. -/
theorem compileEnv_eq_map (E : SEnv) : compileEnv E = E.map compileVal := by
  induction E with
  | nil => rfl
  | cons v vs ih => simp [compileEnv, ih]

/-- Indexing into `compileEnv E` maps `compileVal` over `E[k]?`. -/
theorem compileEnv_getElem? (E : SEnv) (k : Nat) :
    (compileEnv E)[k]? = (E[k]?).map compileVal := by
  rw [compileEnv_eq_map, List.getElem?_map]

mutual
  /-- Compile a source-level lexical value `SVal` into its tail-call optimized SECD value `Val`. -/
  def compileTailVal : SVal → Val
    | .sNat n => .vNat n
    | .sClos body env => .vClos (compileTail body) (compileTailEnv env)
    | .sRecClos body env => .vRecClos (compileTail body) (compileTailEnv env)

  /-- Compile a source-level lexical environment `SEnv` into a tail-optimized SECD `Env`. -/
  def compileTailEnv : SEnv → Env
    | [] => []
    | v :: vs => compileTailVal v :: compileTailEnv vs
end

/-- `compileTailEnv` agrees extensionally with `List.map compileTailVal`. -/
theorem compileTailEnv_eq_map (E : SEnv) : compileTailEnv E = E.map compileTailVal := by
  induction E with
  | nil => rfl
  | cons v vs ih => simp [compileTailEnv, ih]

/-- Indexing into `compileTailEnv E` maps `compileTailVal` over `E[k]?`. -/
theorem compileTailEnv_getElem? (E : SEnv) (k : Nat) :
    (compileTailEnv E)[k]? = (E[k]?).map compileTailVal := by
  rw [compileTailEnv_eq_map, List.getElem?_map]

/-! ## Section 2: Flagship Theorem 2 — Standard SECD Compiler Completeness & Soundness -/

/-- **Generalized SECD Compiler Completeness (`landin64_secd_complete_gen`):**
for arbitrary stack `S`, continuation code `C`, and Dump `D`, any big-step environment evaluation
`EvalEnv E e sv` compiles to a multi-step SECD execution pushing `compileVal sv` onto `S` while
preserving `E`, `C`, and `D`. -/
theorem landin64_secd_complete_gen {E : SEnv} {e : AE} {sv : SVal}
    (heval : EvalEnv E e sv) :
    ∀ (S : Stack) (C : Code) (D : Dump),
      SECDStepStar ⟨S, compileEnv E, compile e ++ C, D⟩
        ⟨compileVal sv :: S, compileEnv E, C, D⟩ := by
  induction heval with
  | @var E k sv hl =>
      intro S C D
      have hget : (compileEnv E)[k]? = some (compileVal sv) := by
        rw [compileEnv_getElem?, hl]; rfl
      exact .single (secdStep_access hget)
  | nat _ n =>
      intro S C D
      exact .single (secdStep_const S (compileEnv _) n C D)
  | add _ _ ih₁ ih₂ =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      exact (ih₁ S _ D).trans
        ((ih₂ _ (.ADD :: C) D).trans (.single (secdStep_add _ _ S _ C D)))
  | sub _ _ ih₁ ih₂ =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      exact (ih₁ S _ D).trans
        ((ih₂ _ (.SUB :: C) D).trans (.single (secdStep_sub _ _ S _ C D)))
  | ifZero_true _ _ ihc iht =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      exact (ihc S _ D).trans
        (.head (secdStep_branch_zero S _ _ _ C D) (iht S C D))
  | ifZero_false _ _ ihc ihf =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      exact (ihc S _ D).trans
        (.head (secdStep_branch_succ _ S _ _ _ C D) (ihf S C D))
  | lam _ body =>
      intro S C D
      exact .single (secdStep_closure S (compileEnv _) (compile body ++ [.RETURN]) C D)
  | fix _ body =>
      intro S C D
      exact .single (secdStep_fixclos S (compileEnv _) (compile body ++ [.RETURN]) C D)
  | app_clos _ _ _ ihf iha ihb =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      refine (ihf S _ D).trans ((iha _ (.APPLY :: C) D).trans ?_)
      refine .head (secdStep_apply_clos _ _ _ S _ C D) ?_
      exact (ihb [] [.RETURN] (⟨S, compileEnv _, C⟩ :: D)).trans
        (.single (secdStep_return _ [] S _ _ [] C D))
  | app_rec _ _ _ ihf iha ihb =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      refine (ihf S _ D).trans ((iha _ (.APPLY :: C) D).trans ?_)
      refine .head (secdStep_apply_rec _ _ _ S _ C D) ?_
      exact (ihb [] [.RETURN] (⟨S, compileEnv _, C⟩ :: D)).trans
        (.single (secdStep_return _ [] S _ _ [] C D))
  | letIn _ _ ihr ihb =>
      intro S C D
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
      refine .head (secdStep_closure S (compileEnv _) _ _ D) ?_
      refine (ihr _ (.APPLY :: C) D).trans ?_
      refine .head (secdStep_apply_clos _ _ _ S _ C D) ?_
      exact (ihb [] [.RETURN] (⟨S, compileEnv _, C⟩ :: D)).trans
        (.single (secdStep_return _ [] S _ _ [] C D))

/-- **Top-Level SECD Compiler Completeness (`landin64_secd_complete`):**
any closed big-step evaluation `EvalEnv [] e sv` executes cleanly on the SECD machine from
`initSECD e` to `⟨[compileVal sv], [], [], []⟩`. -/
theorem landin64_secd_complete {e : AE} {sv : SVal} (heval : EvalEnv [] e sv) :
    SECDStepStar (initSECD e) ⟨[compileVal sv], [], [], []⟩ := by
  have h := landin64_secd_complete_gen heval [] [] []
  simpa [initSECD, compileEnv] using h

/-- Step-indexed soundness invariant `StdSoundProp n` for strong induction on SECD step count `n`. -/
private def StdSoundProp (n : Nat) : Prop :=
  ∀ (e : AE) (E : SEnv) (S : Stack) (C : Code) (D : Dump) (stFinal : SECDState),
    stFinal.code = [] →
    SECDStepN n ⟨S, compileEnv E, compile e ++ C, D⟩ stFinal →
    ∃ (sv : SVal) (n₁ n₂ : Nat),
      EvalEnv E e sv ∧ n₁ + n₂ = n ∧ 0 < n₁ ∧
      SECDStepN n₁ ⟨S, compileEnv E, compile e ++ C, D⟩
        ⟨compileVal sv :: S, compileEnv E, C, D⟩ ∧
      SECDStepN n₂ ⟨compileVal sv :: S, compileEnv E, C, D⟩ stFinal

/-- Strong-induction step establishing `StdSoundProp n` from `∀ m < n, StdSoundProp m`. -/
private theorem stdSoundProp_step (n : Nat) (ihN : ∀ m, m < n → StdSoundProp m) :
    StdSoundProp n := by
  intro e
  induction e with
  | var k =>
      intro E S C D stFinal hfin hsteps
      cases hsteps with
      | zero => simp [compile] at hfin
      | @succ n' _ st₂ _ hstep hrest =>
          simp only [compile, List.cons_append, List.nil_append] at hstep
          unfold SECDStep at hstep
          simp only [secdStep, compileEnv_getElem?] at hstep
          cases hl : E[k]? with
          | none => simp [hl] at hstep
          | some sv =>
              simp only [hl, Option.map_some, Option.some.injEq] at hstep
              subst hstep
              refine ⟨sv, 1, n', .var hl, by omega, by omega, ?_, hrest⟩
              have hget : (compileEnv E)[k]? = some (compileVal sv) := by
                rw [compileEnv_getElem?, hl]; rfl
              exact .succ (secdStep_access hget) (.zero _)
  | nat m =>
      intro E S C D stFinal hfin hsteps
      cases hsteps with
      | zero => simp [compile] at hfin
      | @succ n' _ st₂ _ hstep hrest =>
          simp only [compile, List.cons_append, List.nil_append] at hstep
          unfold SECDStep at hstep
          simp only [secdStep, Option.some.injEq] at hstep
          subst hstep
          exact ⟨.sNat m, 1, n', .nat E m, by omega, by omega,
            .succ (secdStep_const S (compileEnv E) m C D) (.zero _), hrest⟩
  | lam body _ =>
      intro E S C D stFinal hfin hsteps
      cases hsteps with
      | zero => simp [compile] at hfin
      | @succ n' _ st₂ _ hstep hrest =>
          simp only [compile, List.cons_append, List.nil_append] at hstep ⊢
          unfold SECDStep at hstep
          simp only [secdStep, Option.some.injEq] at hstep
          subst hstep
          exact ⟨.sClos body E, 1, n', .lam E body, by omega, by omega,
            .succ (secdStep_closure S (compileEnv E) (compile body ++ [.RETURN]) C D) (.zero _),
            hrest⟩
  | fix body _ =>
      intro E S C D stFinal hfin hsteps
      cases hsteps with
      | zero => simp [compile] at hfin
      | @succ n' _ st₂ _ hstep hrest =>
          simp only [compile, List.cons_append, List.nil_append] at hstep ⊢
          unfold SECDStep at hstep
          simp only [secdStep, Option.some.injEq] at hstep
          subst hstep
          exact ⟨.sRecClos body E, 1, n', .fix E body, by omega, by omega,
            .succ (secdStep_fixclos S (compileEnv E) (compile body ++ [.RETURN]) C D) (.zero _),
            hrest⟩
  | add e₁ e₂ ih₁ _ =>
      intro E S C D stFinal hfin hsteps
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append] at hsteps ⊢
      rcases ih₁ E S (compile e₂ ++ .ADD :: C) D stFinal hfin hsteps with
        ⟨sv₁, n₁, n_rem, hev₁, hsum₁, hpos₁, hpre₁, hrest₁⟩
      rcases ihN n_rem (by omega) e₂ E (compileVal sv₁ :: S) (.ADD :: C) D stFinal hfin hrest₁ with
        ⟨sv₂, n₂, n_rem2, hev₂, hsum₂, hpos₂, hpre₂, hrest₂⟩
      cases hrest₂ with
      | zero => simp at hfin
      | @succ n₃ _ st₃ _ hadd htail =>
          cases sv₁ with
          | sClos _ _ | sRecClos _ _ =>
              unfold SECDStep at hadd
              cases sv₂ <;> simp [compileVal, secdStep] at hadd
          | sNat m₁ =>
              cases sv₂ with
              | sClos _ _ | sRecClos _ _ =>
                  unfold SECDStep at hadd
                  simp [compileVal, secdStep] at hadd
              | sNat m₂ =>
                  unfold SECDStep at hadd
                  simp only [compileVal, secdStep, Option.some.injEq] at hadd
                  subst hadd
                  refine ⟨.sNat (m₁ + m₂), n₁ + (n₂ + 1), n₃, .add hev₁ hev₂,
                    by omega, by omega, ?_, htail⟩
                  exact hpre₁.trans (hpre₂.trans (.succ (secdStep_add m₁ m₂ S _ C D) (.zero _)))
  | sub e₁ e₂ ih₁ _ =>
      intro E S C D stFinal hfin hsteps
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append] at hsteps ⊢
      rcases ih₁ E S (compile e₂ ++ .SUB :: C) D stFinal hfin hsteps with
        ⟨sv₁, n₁, n_rem, hev₁, hsum₁, hpos₁, hpre₁, hrest₁⟩
      rcases ihN n_rem (by omega) e₂ E (compileVal sv₁ :: S) (.SUB :: C) D stFinal hfin hrest₁ with
        ⟨sv₂, n₂, n_rem2, hev₂, hsum₂, hpos₂, hpre₂, hrest₂⟩
      cases hrest₂ with
      | zero => simp at hfin
      | @succ n₃ _ st₃ _ hsub htail =>
          cases sv₁ with
          | sClos _ _ | sRecClos _ _ =>
              unfold SECDStep at hsub
              cases sv₂ <;> simp [compileVal, secdStep] at hsub
          | sNat m₁ =>
              cases sv₂ with
              | sClos _ _ | sRecClos _ _ =>
                  unfold SECDStep at hsub
                  simp [compileVal, secdStep] at hsub
              | sNat m₂ =>
                  unfold SECDStep at hsub
                  simp only [compileVal, secdStep, Option.some.injEq] at hsub
                  subst hsub
                  refine ⟨.sNat (m₁ - m₂), n₁ + (n₂ + 1), n₃, .sub hev₁ hev₂,
                    by omega, by omega, ?_, htail⟩
                  exact hpre₁.trans (hpre₂.trans (.succ (secdStep_sub m₁ m₂ S _ C D) (.zero _)))
  | ifZero c t f ihc _ _ =>
      intro E S C D stFinal hfin hsteps
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append] at hsteps ⊢
      rcases ihc E S (.BRANCH (compile t) (compile f) :: C) D stFinal hfin hsteps with
        ⟨svc, n₁, n_rem, hevc, hsum₁, hpos₁, hpre₁, hrest₁⟩
      cases hrest₁ with
      | zero => simp at hfin
      | @succ n_after _ st₂ _ hbr htail =>
          cases svc with
          | sClos _ _ | sRecClos _ _ =>
              unfold SECDStep at hbr
              simp [compileVal, secdStep] at hbr
          | sNat m =>
              cases m with
              | zero =>
                  unfold SECDStep at hbr
                  simp only [compileVal, secdStep, Option.some.injEq] at hbr
                  subst hbr
                  rcases ihN n_after (by omega) t E S C D stFinal hfin htail with
                    ⟨svt, n₂, n₃, hevt, hsum₂, hpos₂, hpre₂, htail₂⟩
                  refine ⟨svt, n₁ + (n₂ + 1), n₃, .ifZero_true hevc hevt,
                    by omega, by omega, ?_, htail₂⟩
                  exact hpre₁.trans
                    (.succ (secdStep_branch_zero S (compileEnv E) (compile t) (compile f) C D) hpre₂)
              | succ k =>
                  unfold SECDStep at hbr
                  simp only [compileVal, secdStep, Option.some.injEq] at hbr
                  subst hbr
                  rcases ihN n_after (by omega) f E S C D stFinal hfin htail with
                    ⟨svf, n₂, n₃, hevf, hsum₂, hpos₂, hpre₂, htail₂⟩
                  refine ⟨svf, n₁ + (n₂ + 1), n₃, .ifZero_false hevc hevf,
                    by omega, by omega, ?_, htail₂⟩
                  exact hpre₁.trans
                    (.succ (secdStep_branch_succ k S (compileEnv E) (compile t) (compile f) C D)
                      hpre₂)
  | app fn arg ihf _ =>
      intro E S C D stFinal hfin hsteps
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append] at hsteps ⊢
      rcases ihf E S (compile arg ++ .APPLY :: C) D stFinal hfin hsteps with
        ⟨svf, n₁, n_rem, hevf, hsum₁, hpos₁, hpre₁, hrest₁⟩
      rcases ihN n_rem (by omega) arg E (compileVal svf :: S) (.APPLY :: C) D stFinal hfin hrest₁
        with ⟨sva, n₂, n_rem2, heva, hsum₂, hpos₂, hpre₂, hrest₂⟩
      cases hrest₂ with
      | zero => simp at hfin
      | @succ n_b_all _ st_enter _ happ hbody_all =>
          cases svf with
          | sNat _ =>
              unfold SECDStep at happ
              simp [compileVal, secdStep] at happ
          | sClos body E' =>
              unfold SECDStep at happ
              simp only [compileVal, secdStep, Option.some.injEq] at happ
              subst happ
              rcases ihN n_b_all (by omega) body (sva :: E') [] [.RETURN]
                (⟨S, compileEnv E, C⟩ :: D) stFinal hfin hbody_all with
                ⟨svr, n₃, n_ret, hevb, hsum₃, hpos₃, hpre₃, hret⟩
              cases hret with
              | zero => simp at hfin
              | @succ n_tail _ st_ret _ hstepRet htail =>
                  unfold SECDStep at hstepRet
                  simp only [secdStep, Option.some.injEq] at hstepRet
                  subst hstepRet
                  refine ⟨svr, n₁ + (n₂ + ((n₃ + 1) + 1)), n_tail,
                    .app_clos hevf heva hevb, by omega, by omega, ?_, htail⟩
                  exact hpre₁.trans (hpre₂.trans
                    (.succ (secdStep_apply_clos _ _ _ S _ C D)
                      (hpre₃.trans (.succ (secdStep_return _ [] S _ _ [] C D) (.zero _)))))
          | sRecClos body E' =>
              unfold SECDStep at happ
              simp only [compileVal, secdStep, Option.some.injEq] at happ
              subst happ
              rcases ihN n_b_all (by omega) body (sva :: .sRecClos body E' :: E') [] [.RETURN]
                (⟨S, compileEnv E, C⟩ :: D) stFinal hfin hbody_all with
                ⟨svr, n₃, n_ret, hevb, hsum₃, hpos₃, hpre₃, hret⟩
              cases hret with
              | zero => simp at hfin
              | @succ n_tail _ st_ret _ hstepRet htail =>
                  unfold SECDStep at hstepRet
                  simp only [secdStep, Option.some.injEq] at hstepRet
                  subst hstepRet
                  refine ⟨svr, n₁ + (n₂ + ((n₃ + 1) + 1)), n_tail,
                    .app_rec hevf heva hevb, by omega, by omega, ?_, htail⟩
                  exact hpre₁.trans (hpre₂.trans
                    (.succ (secdStep_apply_rec _ _ _ S _ C D)
                      (hpre₃.trans (.succ (secdStep_return _ [] S _ _ [] C D) (.zero _)))))
  | letIn rhs body _ _ =>
      intro E S C D stFinal hfin hsteps
      simp only [compile, List.append_assoc, List.cons_append, List.nil_append] at hsteps ⊢
      cases hsteps with
      | zero => simp at hfin
      | @succ n₀ _ st₁ _ hclos hrest0 =>
          unfold SECDStep at hclos
          simp only [secdStep, Option.some.injEq] at hclos
          subst hclos
          rcases ihN n₀ (by omega) rhs E
            (.vClos (compile body ++ [.RETURN]) (compileEnv E) :: S) (.APPLY :: C) D
            stFinal hfin hrest0 with
            ⟨vrhs, n₁, n_rem, hevr, hsum₁, hpos₁, hpre₁, hrest₁⟩
          cases hrest₁ with
          | zero => simp at hfin
          | @succ n_b_all _ st_enter _ happ hbody_all =>
              unfold SECDStep at happ
              simp only [secdStep, Option.some.injEq] at happ
              subst happ
              rcases ihN n_b_all (by omega) body (vrhs :: E) [] [.RETURN]
                (⟨S, compileEnv E, C⟩ :: D) stFinal hfin hbody_all with
                ⟨vr, n₂, n_ret, hevb, hsum₂, hpos₂, hpre₂, hret⟩
              cases hret with
              | zero => simp at hfin
              | @succ n_tail _ st_ret _ hstepRet htail =>
                  unfold SECDStep at hstepRet
                  simp only [secdStep, Option.some.injEq] at hstepRet
                  subst hstepRet
                  refine ⟨vr, (n₁ + ((n₂ + 1) + 1)) + 1, n_tail,
                    .letIn hevr hevb, by omega, by omega, ?_, htail⟩
                  exact .succ (secdStep_closure S (compileEnv E) _ _ D)
                    (hpre₁.trans (.succ (secdStep_apply_clos _ _ _ S _ C D)
                      (hpre₂.trans (.succ (secdStep_return _ [] S _ _ [] C D) (.zero _)))))

/-- **Generalized SECD Compiler Soundness (`landin64_secd_sound_gen`):**
every multi-step execution starting from `⟨S, compileEnv E, compile e ++ C, D⟩` and reaching
a state with empty control list `C_final = []` decomposes into a valid big-step derivation
`EvalEnv E e sv` followed by execution of the continuation `C`. -/
theorem landin64_secd_sound_gen {e : AE} {E : SEnv} {S : Stack} {C : Code} {D : Dump}
    {stFinal : SECDState} (hfin : stFinal.code = [])
    (hstar : SECDStepStar ⟨S, compileEnv E, compile e ++ C, D⟩ stFinal) :
    ∃ sv : SVal,
      EvalEnv E e sv ∧
      SECDStepStar ⟨S, compileEnv E, compile e ++ C, D⟩
        ⟨compileVal sv :: S, compileEnv E, C, D⟩ ∧
      SECDStepStar ⟨compileVal sv :: S, compileEnv E, C, D⟩ stFinal := by
  rcases hstar.exists_stepN with ⟨n, hn⟩
  have hprop : StdSoundProp n := Nat.strongRecOn n stdSoundProp_step
  rcases hprop e E S C D stFinal hfin hn with ⟨sv, _, _, hev, _, _, hpre, hsuf⟩
  exact ⟨sv, hev, hpre.toStar, hsuf.toStar⟩

/-- **Top-Level SECD Compiler Soundness (`landin64_secd_sound`):**
if the SECD machine terminates from `initSECD e` at `⟨[v], [], [], []⟩`, then `e` evaluates
under `EvalEnv [] e sv` to a semantic value `sv` compiling to `v`. -/
theorem landin64_secd_sound {e : AE} {v : Val}
    (hstar : SECDStepStar (initSECD e) ⟨[v], [], [], []⟩) :
    ∃ sv : SVal, EvalEnv [] e sv ∧ compileVal sv = v := by
  have hstar' : SECDStepStar ⟨[], compileEnv [], compile e ++ [], []⟩ ⟨[v], [], [], []⟩ := by
    simpa [initSECD, compileEnv] using hstar
  rcases landin64_secd_sound_gen (stFinal := ⟨[v], [], [], []⟩) rfl hstar' with
    ⟨sv, hev, _, hsuf⟩
  cases hsuf with
  | refl _ => exact ⟨sv, hev, rfl⟩
  | head hstep _ =>
      unfold SECDStep at hstep
      simp [secdStep] at hstep

/-- **Flagship Theorem 2 (SECD ↔ Environment CBV Exact Equivalence):**
`initSECD e ↦*_SECD ⟨[v], [], [], []⟩` holds if and only if `EvalEnv [] e sv` for a semantic
value `sv` with `compileVal sv = v`. -/
theorem landin64_secd_iff_evalEnv (e : AE) (v : Val) :
    SECDStepStar (initSECD e) ⟨[v], [], [], []⟩ ↔
      ∃ sv : SVal, EvalEnv [] e sv ∧ compileVal sv = v := by
  constructor
  · exact landin64_secd_sound
  · rintro ⟨sv, hev, rfl⟩
    exact landin64_secd_complete hev

/-- **SECD ↔ Environment CBV Equivalence on Natural Numbers:**
`initSECD e ↦*_SECD ⟨[.vNat n], [], [], []⟩ ↔ EvalEnv [] e (.sNat n)`. -/
theorem landin64_secd_iff_evalEnv_nat (e : AE) (n : Nat) :
    SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔ EvalEnv [] e (.sNat n) := by
  rw [landin64_secd_iff_evalEnv]
  constructor
  · rintro ⟨sv, hev, hcv⟩
    cases sv with
    | sNat m =>
        simp only [compileVal, Val.vNat.injEq] at hcv
        subst hcv
        exact hev
    | sClos _ _ | sRecClos _ _ => simp [compileVal] at hcv
  · intro hev
    exact ⟨.sNat n, hev, rfl⟩

/-- **Three-Way Equivalence (SECD Machine ↔ Lexical Environment CBV ↔ Substitution CBV):**
for every closed `AE` expression `e` and natural number `n`, Landin's SECD machine, lexical
environment evaluation, and Plotkin's substitution CBV semantics agree identically. -/
theorem landin64_secd_iff_evalSubst_nat {e : AE} (hc : e.Closed) (n : Nat) :
    SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔ EvalSubst e (.nat n) :=
  (landin64_secd_iff_evalEnv_nat e n).trans (landin64_env_subst_nat_iff hc n)

/-! ## Section 3: Tail-Call Optimizing Compiler Completeness, Soundness, & Equivalence -/

/-- **Generalized TCO Completeness (`secd_tail_complete_gen`):**
every big-step derivation `EvalEnv E e sv` executes correctly under BOTH `compileTailSub`
(non-tail mode) and `compileTail` (tail mode returning directly to the top Dump frame without
pushing a new Dump frame on tail calls). -/
theorem secd_tail_complete_gen {E : SEnv} {e : AE} {sv : SVal}
    (heval : EvalEnv E e sv) :
    (∀ (S : Stack) (C : Code) (D : Dump),
      SECDStepStar ⟨S, compileTailEnv E, compileTailSub e ++ C, D⟩
        ⟨compileTailVal sv :: S, compileTailEnv E, C, D⟩) ∧
    (∀ (S S' : Stack) (E' : Env) (C' : Code) (D : Dump),
      SECDStepStar ⟨S, compileTailEnv E, compileTail e, ⟨S', E', C'⟩ :: D⟩
        ⟨compileTailVal sv :: S', E', C', D⟩) := by
  induction heval with
  | @var E k sv hl =>
      have hget : (compileTailEnv E)[k]? = some (compileTailVal sv) := by
        rw [compileTailEnv_getElem?, hl]; rfl
      refine ⟨fun S C D => .single (secdStep_access hget),
              fun S S' E' C' D =>
                .head (secdStep_access hget)
                  (.single (secdStep_return _ S S' _ E' [] C' D))⟩
  | nat _ n =>
      refine ⟨fun S C D => .single (secdStep_const S (compileTailEnv _) n C D),
              fun S S' E' C' D =>
                .head (secdStep_const S (compileTailEnv _) n [.RETURN] (⟨S', E', C'⟩ :: D))
                  (.single (secdStep_return _ S S' _ E' [] C' D))⟩
  | add _ _ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        exact (ih₁.1 S _ D).trans
          ((ih₂.1 _ (.ADD :: C) D).trans (.single (secdStep_add _ _ S _ C D)))
      · intro S S' E' C' D
        simp only [compileTail, List.append_assoc]
        exact (ih₁.1 S _ _).trans
          ((ih₂.1 _ [.ADD, .RETURN] _).trans
            (.head (secdStep_add _ _ S _ [.RETURN] _)
              (.single (secdStep_return _ S S' _ E' [] C' D))))
  | sub _ _ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        exact (ih₁.1 S _ D).trans
          ((ih₂.1 _ (.SUB :: C) D).trans (.single (secdStep_sub _ _ S _ C D)))
      · intro S S' E' C' D
        simp only [compileTail, List.append_assoc]
        exact (ih₁.1 S _ _).trans
          ((ih₂.1 _ [.SUB, .RETURN] _).trans
            (.head (secdStep_sub _ _ S _ [.RETURN] _)
              (.single (secdStep_return _ S S' _ E' [] C' D))))
  | ifZero_true _ _ ihc iht =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        exact (ihc.1 S _ D).trans
          (.head (secdStep_branch_zero S _ _ _ C D) (iht.1 S C D))
      · intro S S' E' C' D
        simp only [compileTail]
        refine (ihc.1 S _ _).trans ?_
        refine .head (secdStep_branch_zero S _ _ _ [] _) ?_
        simpa using iht.2 S S' E' C' D
  | ifZero_false _ _ ihc ihf =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        exact (ihc.1 S _ D).trans
          (.head (secdStep_branch_succ _ S _ _ _ C D) (ihf.1 S C D))
      · intro S S' E' C' D
        simp only [compileTail]
        refine (ihc.1 S _ _).trans ?_
        refine .head (secdStep_branch_succ _ S _ _ _ [] _) ?_
        simpa using ihf.2 S S' E' C' D
  | lam _ body =>
      refine ⟨fun S C D => .single (secdStep_closure S (compileTailEnv _) (compileTail body) C D),
              fun S S' E' C' D =>
                .head (secdStep_closure S (compileTailEnv _) (compileTail body) [.RETURN] _)
                  (.single (secdStep_return _ S S' _ E' [] C' D))⟩
  | fix _ body =>
      refine ⟨fun S C D => .single (secdStep_fixclos S (compileTailEnv _) (compileTail body) C D),
              fun S S' E' C' D =>
                .head (secdStep_fixclos S (compileTailEnv _) (compileTail body) [.RETURN] _)
                  (.single (secdStep_return _ S S' _ E' [] C' D))⟩
  | app_clos _ _ _ ihf iha ihb =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        refine (ihf.1 S _ D).trans ((iha.1 _ (.APPLY :: C) D).trans ?_)
        refine .head (secdStep_apply_clos _ _ _ S _ C D) ?_
        exact ihb.2 [] S (compileTailEnv _) C D
      · intro S S' E' C' D
        simp only [compileTail, List.append_assoc]
        refine (ihf.1 S _ _).trans ((iha.1 _ [.TAILAPPLY] _).trans ?_)
        refine .head (secdStep_tailapply_clos _ _ _ S _ [] _) ?_
        exact ihb.2 [] S' E' C' D
  | app_rec _ _ _ ihf iha ihb =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        refine (ihf.1 S _ D).trans ((iha.1 _ (.APPLY :: C) D).trans ?_)
        refine .head (secdStep_apply_rec _ _ _ S _ C D) ?_
        exact ihb.2 [] S (compileTailEnv _) C D
      · intro S S' E' C' D
        simp only [compileTail, List.append_assoc]
        refine (ihf.1 S _ _).trans ((iha.1 _ [.TAILAPPLY] _).trans ?_)
        refine .head (secdStep_tailapply_rec _ _ _ S _ [] _) ?_
        exact ihb.2 [] S' E' C' D
  | letIn _ _ ihr ihb =>
      refine ⟨?_, ?_⟩
      · intro S C D
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
        refine .head (secdStep_closure S (compileTailEnv _) _ _ D) ?_
        refine (ihr.1 _ (.APPLY :: C) D).trans ?_
        refine .head (secdStep_apply_clos _ _ _ S _ C D) ?_
        exact ihb.2 [] S (compileTailEnv _) C D
      · intro S S' E' C' D
        simp only [compileTail, List.cons_append, List.nil_append]
        refine .head (secdStep_closure S (compileTailEnv _) _ _ _) ?_
        refine (ihr.1 _ [.TAILAPPLY] _).trans ?_
        refine .head (secdStep_tailapply_clos _ _ _ S _ [] _) ?_
        exact ihb.2 [] S' E' C' D

/-- Step-indexed soundness invariant `TailSoundProp n` covering both non-tail `compileTailSub`
and tail-position `compileTail` executions. -/
private def TailSoundProp (n : Nat) : Prop :=
  (∀ (e : AE) (E : SEnv) (S : Stack) (C : Code) (D : Dump) (stFinal : SECDState),
    stFinal.code = [] →
    SECDStepN n ⟨S, compileTailEnv E, compileTailSub e ++ C, D⟩ stFinal →
    ∃ (sv : SVal) (n₁ n₂ : Nat),
      EvalEnv E e sv ∧ n₁ + n₂ = n ∧ 0 < n₁ ∧
      SECDStepN n₁ ⟨S, compileTailEnv E, compileTailSub e ++ C, D⟩
        ⟨compileTailVal sv :: S, compileTailEnv E, C, D⟩ ∧
      SECDStepN n₂ ⟨compileTailVal sv :: S, compileTailEnv E, C, D⟩ stFinal) ∧
  (∀ (e : AE) (E : SEnv) (S S' : Stack) (E' : Env) (C' : Code) (D : Dump) (stFinal : SECDState),
    stFinal.code = [] →
    SECDStepN n ⟨S, compileTailEnv E, compileTail e, ⟨S', E', C'⟩ :: D⟩ stFinal →
    ∃ (sv : SVal) (n₁ n₂ : Nat),
      EvalEnv E e sv ∧ n₁ + n₂ = n ∧ 0 < n₁ ∧
      SECDStepN n₁ ⟨S, compileTailEnv E, compileTail e, ⟨S', E', C'⟩ :: D⟩
        ⟨compileTailVal sv :: S', E', C', D⟩ ∧
      SECDStepN n₂ ⟨compileTailVal sv :: S', E', C', D⟩ stFinal)

/-- Strong-induction step for TCO soundness: proves non-tail `compileTailSub` first at step
count `n`, then derives tail-position `compileTail` at step count `n` by case analysis on `e`. -/
private theorem tailSoundProp_step (n : Nat) (ihN : ∀ m, m < n → TailSoundProp m) :
    TailSoundProp n := by
  have hSub :
      ∀ (e : AE) (E : SEnv) (S : Stack) (C : Code) (D : Dump) (stFinal : SECDState),
        stFinal.code = [] →
        SECDStepN n ⟨S, compileTailEnv E, compileTailSub e ++ C, D⟩ stFinal →
        ∃ (sv : SVal) (n₁ n₂ : Nat),
          EvalEnv E e sv ∧ n₁ + n₂ = n ∧ 0 < n₁ ∧
          SECDStepN n₁ ⟨S, compileTailEnv E, compileTailSub e ++ C, D⟩
            ⟨compileTailVal sv :: S, compileTailEnv E, C, D⟩ ∧
          SECDStepN n₂ ⟨compileTailVal sv :: S, compileTailEnv E, C, D⟩ stFinal := by
    intro e
    induction e with
    | var k =>
        intro E S C D stFinal hfin hsteps
        cases hsteps with
        | zero => simp [compileTailSub] at hfin
        | @succ n' _ st₂ _ hstep hrest =>
            simp only [compileTailSub, List.cons_append, List.nil_append] at hstep
            unfold SECDStep at hstep
            simp only [secdStep, compileTailEnv_getElem?] at hstep
            cases hl : E[k]? with
            | none => simp [hl] at hstep
            | some sv =>
                simp only [hl, Option.map_some, Option.some.injEq] at hstep
                subst hstep
                refine ⟨sv, 1, n', .var hl, by omega, by omega, ?_, hrest⟩
                have hget : (compileTailEnv E)[k]? = some (compileTailVal sv) := by
                  rw [compileTailEnv_getElem?, hl]; rfl
                exact .succ (secdStep_access hget) (.zero _)
    | nat m =>
        intro E S C D stFinal hfin hsteps
        cases hsteps with
        | zero => simp [compileTailSub] at hfin
        | @succ n' _ st₂ _ hstep hrest =>
            simp only [compileTailSub, List.cons_append, List.nil_append] at hstep
            unfold SECDStep at hstep
            simp only [secdStep, Option.some.injEq] at hstep
            subst hstep
            exact ⟨.sNat m, 1, n', .nat E m, by omega, by omega,
              .succ (secdStep_const S (compileTailEnv E) m C D) (.zero _), hrest⟩
    | lam body _ =>
        intro E S C D stFinal hfin hsteps
        cases hsteps with
        | zero => simp [compileTailSub] at hfin
        | @succ n' _ st₂ _ hstep hrest =>
            simp only [compileTailSub, List.cons_append, List.nil_append] at hstep
            unfold SECDStep at hstep
            simp only [secdStep, Option.some.injEq] at hstep
            subst hstep
            exact ⟨.sClos body E, 1, n', .lam E body, by omega, by omega,
              .succ (secdStep_closure S (compileTailEnv E) (compileTail body) C D) (.zero _),
              hrest⟩
    | fix body _ =>
        intro E S C D stFinal hfin hsteps
        cases hsteps with
        | zero => simp [compileTailSub] at hfin
        | @succ n' _ st₂ _ hstep hrest =>
            simp only [compileTailSub, List.cons_append, List.nil_append] at hstep
            unfold SECDStep at hstep
            simp only [secdStep, Option.some.injEq] at hstep
            subst hstep
            exact ⟨.sRecClos body E, 1, n', .fix E body, by omega, by omega,
              .succ (secdStep_fixclos S (compileTailEnv E) (compileTail body) C D) (.zero _),
              hrest⟩
    | add e₁ e₂ ih₁ _ =>
        intro E S C D stFinal hfin hsteps
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
          at hsteps ⊢
        rcases ih₁ E S (compileTailSub e₂ ++ .ADD :: C) D stFinal hfin hsteps with
          ⟨sv₁, n₁, n_rem, hev₁, hsum₁, hpos₁, hpre₁, hrest₁⟩
        rcases (ihN n_rem (by omega)).1 e₂ E (compileTailVal sv₁ :: S) (.ADD :: C) D
          stFinal hfin hrest₁ with
          ⟨sv₂, n₂, n_rem2, hev₂, hsum₂, hpos₂, hpre₂, hrest₂⟩
        cases hrest₂ with
        | zero => simp at hfin
        | @succ n₃ _ st₃ _ hadd htail =>
            cases sv₁ with
            | sClos _ _ | sRecClos _ _ =>
                unfold SECDStep at hadd
                cases sv₂ <;> simp [compileTailVal, secdStep] at hadd
            | sNat m₁ =>
                cases sv₂ with
                | sClos _ _ | sRecClos _ _ =>
                    unfold SECDStep at hadd
                    simp [compileTailVal, secdStep] at hadd
                | sNat m₂ =>
                    unfold SECDStep at hadd
                    simp only [compileTailVal, secdStep, Option.some.injEq] at hadd
                    subst hadd
                    refine ⟨.sNat (m₁ + m₂), n₁ + (n₂ + 1), n₃, .add hev₁ hev₂,
                      by omega, by omega, ?_, htail⟩
                    exact hpre₁.trans (hpre₂.trans (.succ (secdStep_add m₁ m₂ S _ C D) (.zero _)))
    | sub e₁ e₂ ih₁ _ =>
        intro E S C D stFinal hfin hsteps
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
          at hsteps ⊢
        rcases ih₁ E S (compileTailSub e₂ ++ .SUB :: C) D stFinal hfin hsteps with
          ⟨sv₁, n₁, n_rem, hev₁, hsum₁, hpos₁, hpre₁, hrest₁⟩
        rcases (ihN n_rem (by omega)).1 e₂ E (compileTailVal sv₁ :: S) (.SUB :: C) D
          stFinal hfin hrest₁ with
          ⟨sv₂, n₂, n_rem2, hev₂, hsum₂, hpos₂, hpre₂, hrest₂⟩
        cases hrest₂ with
        | zero => simp at hfin
        | @succ n₃ _ st₃ _ hsub htail =>
            cases sv₁ with
            | sClos _ _ | sRecClos _ _ =>
                unfold SECDStep at hsub
                cases sv₂ <;> simp [compileTailVal, secdStep] at hsub
            | sNat m₁ =>
                cases sv₂ with
                | sClos _ _ | sRecClos _ _ =>
                    unfold SECDStep at hsub
                    simp [compileTailVal, secdStep] at hsub
                | sNat m₂ =>
                    unfold SECDStep at hsub
                    simp only [compileTailVal, secdStep, Option.some.injEq] at hsub
                    subst hsub
                    refine ⟨.sNat (m₁ - m₂), n₁ + (n₂ + 1), n₃, .sub hev₁ hev₂,
                      by omega, by omega, ?_, htail⟩
                    exact hpre₁.trans (hpre₂.trans (.succ (secdStep_sub m₁ m₂ S _ C D) (.zero _)))
    | ifZero c t f ihc _ _ =>
        intro E S C D stFinal hfin hsteps
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
          at hsteps ⊢
        rcases ihc E S (.BRANCH (compileTailSub t) (compileTailSub f) :: C) D
          stFinal hfin hsteps with
          ⟨svc, n₁, n_rem, hevc, hsum₁, hpos₁, hpre₁, hrest₁⟩
        cases hrest₁ with
        | zero => simp at hfin
        | @succ n_after _ st₂ _ hbr htail =>
            cases svc with
            | sClos _ _ | sRecClos _ _ =>
                unfold SECDStep at hbr
                simp [compileTailVal, secdStep] at hbr
            | sNat m =>
                cases m with
                | zero =>
                    unfold SECDStep at hbr
                    simp only [compileTailVal, secdStep, Option.some.injEq] at hbr
                    subst hbr
                    rcases (ihN n_after (by omega)).1 t E S C D stFinal hfin htail with
                      ⟨svt, n₂, n₃, hevt, hsum₂, hpos₂, hpre₂, htail₂⟩
                    refine ⟨svt, n₁ + (n₂ + 1), n₃, .ifZero_true hevc hevt,
                      by omega, by omega, ?_, htail₂⟩
                    exact hpre₁.trans (.succ (secdStep_branch_zero S _ _ _ C D) hpre₂)
                | succ k =>
                    unfold SECDStep at hbr
                    simp only [compileTailVal, secdStep, Option.some.injEq] at hbr
                    subst hbr
                    rcases (ihN n_after (by omega)).1 f E S C D stFinal hfin htail with
                      ⟨svf, n₂, n₃, hevf, hsum₂, hpos₂, hpre₂, htail₂⟩
                    refine ⟨svf, n₁ + (n₂ + 1), n₃, .ifZero_false hevc hevf,
                      by omega, by omega, ?_, htail₂⟩
                    exact hpre₁.trans (.succ (secdStep_branch_succ k S _ _ _ C D) hpre₂)
    | app fn arg ihf _ =>
        intro E S C D stFinal hfin hsteps
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
          at hsteps ⊢
        rcases ihf E S (compileTailSub arg ++ .APPLY :: C) D stFinal hfin hsteps with
          ⟨svf, n₁, n_rem, hevf, hsum₁, hpos₁, hpre₁, hrest₁⟩
        rcases (ihN n_rem (by omega)).1 arg E (compileTailVal svf :: S) (.APPLY :: C) D
          stFinal hfin hrest₁ with
          ⟨sva, n₂, n_rem2, heva, hsum₂, hpos₂, hpre₂, hrest₂⟩
        cases hrest₂ with
        | zero => simp at hfin
        | @succ n_b_all _ st_enter _ happ hbody_all =>
            cases svf with
            | sNat _ =>
                unfold SECDStep at happ
                simp [compileTailVal, secdStep] at happ
            | sClos body E' =>
                unfold SECDStep at happ
                simp only [compileTailVal, secdStep, Option.some.injEq] at happ
                subst happ
                rcases (ihN n_b_all (by omega)).2 body (sva :: E') [] S (compileTailEnv E) C D
                  stFinal hfin hbody_all with
                  ⟨svr, n₃, n_tail, hevb, hsum₃, hpos₃, hpre₃, htail⟩
                refine ⟨svr, n₁ + (n₂ + (n₃ + 1)), n_tail,
                  .app_clos hevf heva hevb, by omega, by omega, ?_, htail⟩
                exact hpre₁.trans (hpre₂.trans (.succ (secdStep_apply_clos _ _ _ S _ C D) hpre₃))
            | sRecClos body E' =>
                unfold SECDStep at happ
                simp only [compileTailVal, secdStep, Option.some.injEq] at happ
                subst happ
                rcases (ihN n_b_all (by omega)).2 body (sva :: .sRecClos body E' :: E') [] S
                  (compileTailEnv E) C D stFinal hfin hbody_all with
                  ⟨svr, n₃, n_tail, hevb, hsum₃, hpos₃, hpre₃, htail⟩
                refine ⟨svr, n₁ + (n₂ + (n₃ + 1)), n_tail,
                  .app_rec hevf heva hevb, by omega, by omega, ?_, htail⟩
                exact hpre₁.trans (hpre₂.trans (.succ (secdStep_apply_rec _ _ _ S _ C D) hpre₃))
    | letIn rhs body _ _ =>
        intro E S C D stFinal hfin hsteps
        simp only [compileTailSub, List.append_assoc, List.cons_append, List.nil_append]
          at hsteps ⊢
        cases hsteps with
        | zero => simp at hfin
        | @succ n₀ _ st₁ _ hclos hrest0 =>
            unfold SECDStep at hclos
            simp only [secdStep, Option.some.injEq] at hclos
            subst hclos
            rcases (ihN n₀ (by omega)).1 rhs E
              (.vClos (compileTail body) (compileTailEnv E) :: S) (.APPLY :: C) D
              stFinal hfin hrest0 with
              ⟨vrhs, n₁, n_rem, hevr, hsum₁, hpos₁, hpre₁, hrest₁⟩
            cases hrest₁ with
            | zero => simp at hfin
            | @succ n_b_all _ st_enter _ happ hbody_all =>
                unfold SECDStep at happ
                simp only [secdStep, Option.some.injEq] at happ
                subst happ
                rcases (ihN n_b_all (by omega)).2 body (vrhs :: E) [] S (compileTailEnv E) C D
                  stFinal hfin hbody_all with
                  ⟨vr, n₂, n_tail, hevb, hsum₂, hpos₂, hpre₂, htail⟩
                refine ⟨vr, (n₁ + (n₂ + 1)) + 1, n_tail,
                  .letIn hevr hevb, by omega, by omega, ?_, htail⟩
                exact .succ (secdStep_closure S (compileTailEnv E) _ _ D)
                  (hpre₁.trans (.succ (secdStep_apply_clos _ _ _ S _ C D) hpre₂))
  refine ⟨hSub, ?_⟩
  intro e E S S' E' C' D stFinal hfin hsteps
  cases e with
  | var k =>
      cases hsteps with
      | zero => simp [compileTail] at hfin
      | @succ n₁ _ st₁ _ hacc hrest₁ =>
          simp only [compileTail] at hacc
          unfold SECDStep at hacc
          simp only [secdStep, compileTailEnv_getElem?] at hacc
          cases hl : E[k]? with
          | none => simp [hl] at hacc
          | some sv =>
              simp only [hl, Option.map_some, Option.some.injEq] at hacc
              subst hacc
              cases hrest₁ with
              | zero => simp at hfin
              | @succ n₂ _ st₂ _ hret htail =>
                  unfold SECDStep at hret
                  simp only [secdStep, Option.some.injEq] at hret
                  subst hret
                  have hget : (compileTailEnv E)[k]? = some (compileTailVal sv) := by
                    rw [compileTailEnv_getElem?, hl]; rfl
                  exact ⟨sv, 2, n₂, .var hl, by omega, by omega,
                    .succ (secdStep_access hget)
                      (.succ (secdStep_return _ S S' _ E' [] C' D) (.zero _)),
                    htail⟩
  | nat m =>
      cases hsteps with
      | zero => simp [compileTail] at hfin
      | @succ n₁ _ st₁ _ hconst hrest₁ =>
          simp only [compileTail] at hconst
          unfold SECDStep at hconst
          simp only [secdStep, Option.some.injEq] at hconst
          subst hconst
          cases hrest₁ with
          | zero => simp at hfin
          | @succ n₂ _ st₂ _ hret htail =>
              unfold SECDStep at hret
              simp only [secdStep, Option.some.injEq] at hret
              subst hret
              exact ⟨.sNat m, 2, n₂, .nat E m, by omega, by omega,
                .succ (secdStep_const S (compileTailEnv E) m [.RETURN] _)
                  (.succ (secdStep_return _ S S' _ E' [] C' D) (.zero _)),
                htail⟩
  | lam body =>
      cases hsteps with
      | zero => simp [compileTail] at hfin
      | @succ n₁ _ st₁ _ hclos hrest₁ =>
          simp only [compileTail] at hclos
          unfold SECDStep at hclos
          simp only [secdStep, Option.some.injEq] at hclos
          subst hclos
          cases hrest₁ with
          | zero => simp at hfin
          | @succ n₂ _ st₂ _ hret htail =>
              unfold SECDStep at hret
              simp only [secdStep, Option.some.injEq] at hret
              subst hret
              exact ⟨.sClos body E, 2, n₂, .lam E body, by omega, by omega,
                .succ (secdStep_closure S (compileTailEnv E) (compileTail body) [.RETURN] _)
                  (.succ (secdStep_return _ S S' _ E' [] C' D) (.zero _)),
                htail⟩
  | fix body =>
      cases hsteps with
      | zero => simp [compileTail] at hfin
      | @succ n₁ _ st₁ _ hclos hrest₁ =>
          simp only [compileTail] at hclos
          unfold SECDStep at hclos
          simp only [secdStep, Option.some.injEq] at hclos
          subst hclos
          cases hrest₁ with
          | zero => simp at hfin
          | @succ n₂ _ st₂ _ hret htail =>
              unfold SECDStep at hret
              simp only [secdStep, Option.some.injEq] at hret
              subst hret
              exact ⟨.sRecClos body E, 2, n₂, .fix E body, by omega, by omega,
                .succ (secdStep_fixclos S (compileTailEnv E) (compileTail body) [.RETURN] _)
                  (.succ (secdStep_return _ S S' _ E' [] C' D) (.zero _)),
                htail⟩
  | add e₁ e₂ =>
      simp only [compileTail, List.append_assoc] at hsteps ⊢
      rcases hSub e₁ E S (compileTailSub e₂ ++ [.ADD, .RETURN]) (⟨S', E', C'⟩ :: D)
        stFinal hfin hsteps with
        ⟨sv₁, n₁, n_rem, hev₁, hsum₁, hpos₁, hpre₁, hrest₁⟩
      rcases (ihN n_rem (by omega)).1 e₂ E (compileTailVal sv₁ :: S) [.ADD, .RETURN]
        (⟨S', E', C'⟩ :: D) stFinal hfin hrest₁ with
        ⟨sv₂, n₂, n_rem2, hev₂, hsum₂, hpos₂, hpre₂, hrest₂⟩
      cases hrest₂ with
      | zero => simp at hfin
      | @succ n₃ _ st₃ _ hadd hrest₃ =>
          cases sv₁ with
          | sClos _ _ | sRecClos _ _ =>
              unfold SECDStep at hadd
              cases sv₂ <;> simp [compileTailVal, secdStep] at hadd
          | sNat m₁ =>
              cases sv₂ with
              | sClos _ _ | sRecClos _ _ =>
                  unfold SECDStep at hadd
                  simp [compileTailVal, secdStep] at hadd
              | sNat m₂ =>
                  unfold SECDStep at hadd
                  simp only [compileTailVal, secdStep, Option.some.injEq] at hadd
                  subst hadd
                  cases hrest₃ with
                  | zero => simp at hfin
                  | @succ n₄ _ st₄ _ hret htail =>
                      unfold SECDStep at hret
                      simp only [secdStep, Option.some.injEq] at hret
                      subst hret
                      refine ⟨.sNat (m₁ + m₂), n₁ + (n₂ + 2), n₄, .add hev₁ hev₂,
                        by omega, by omega, ?_, htail⟩
                      exact hpre₁.trans (hpre₂.trans
                        (.succ (secdStep_add m₁ m₂ S _ [.RETURN] _)
                          (.succ (secdStep_return _ S S' _ E' [] C' D) (.zero _))))
  | sub e₁ e₂ =>
      simp only [compileTail, List.append_assoc] at hsteps ⊢
      rcases hSub e₁ E S (compileTailSub e₂ ++ [.SUB, .RETURN]) (⟨S', E', C'⟩ :: D)
        stFinal hfin hsteps with
        ⟨sv₁, n₁, n_rem, hev₁, hsum₁, hpos₁, hpre₁, hrest₁⟩
      rcases (ihN n_rem (by omega)).1 e₂ E (compileTailVal sv₁ :: S) [.SUB, .RETURN]
        (⟨S', E', C'⟩ :: D) stFinal hfin hrest₁ with
        ⟨sv₂, n₂, n_rem2, hev₂, hsum₂, hpos₂, hpre₂, hrest₂⟩
      cases hrest₂ with
      | zero => simp at hfin
      | @succ n₃ _ st₃ _ hsub hrest₃ =>
          cases sv₁ with
          | sClos _ _ | sRecClos _ _ =>
              unfold SECDStep at hsub
              cases sv₂ <;> simp [compileTailVal, secdStep] at hsub
          | sNat m₁ =>
              cases sv₂ with
              | sClos _ _ | sRecClos _ _ =>
                  unfold SECDStep at hsub
                  simp [compileTailVal, secdStep] at hsub
              | sNat m₂ =>
                  unfold SECDStep at hsub
                  simp only [compileTailVal, secdStep, Option.some.injEq] at hsub
                  subst hsub
                  cases hrest₃ with
                  | zero => simp at hfin
                  | @succ n₄ _ st₄ _ hret htail =>
                      unfold SECDStep at hret
                      simp only [secdStep, Option.some.injEq] at hret
                      subst hret
                      refine ⟨.sNat (m₁ - m₂), n₁ + (n₂ + 2), n₄, .sub hev₁ hev₂,
                        by omega, by omega, ?_, htail⟩
                      exact hpre₁.trans (hpre₂.trans
                        (.succ (secdStep_sub m₁ m₂ S _ [.RETURN] _)
                          (.succ (secdStep_return _ S S' _ E' [] C' D) (.zero _))))
  | ifZero c t f =>
      simp only [compileTail] at hsteps ⊢
      rcases hSub c E S [.BRANCH (compileTail t) (compileTail f)] (⟨S', E', C'⟩ :: D)
        stFinal hfin hsteps with
        ⟨svc, n₁, n_rem, hevc, hsum₁, hpos₁, hpre₁, hrest₁⟩
      cases hrest₁ with
      | zero => simp at hfin
      | @succ n_after _ st₂ _ hbr htail =>
          cases svc with
          | sClos _ _ | sRecClos _ _ =>
              unfold SECDStep at hbr
              simp [compileTailVal, secdStep] at hbr
          | sNat m =>
              cases m with
              | zero =>
                  unfold SECDStep at hbr
                  simp only [compileTailVal, secdStep, List.append_nil, Option.some.injEq] at hbr
                  subst hbr
                  rcases (ihN n_after (by omega)).2 t E S S' E' C' D stFinal hfin htail with
                    ⟨svt, n₂, n₃, hevt, hsum₂, hpos₂, hpre₂, htail₂⟩
                  refine ⟨svt, n₁ + (n₂ + 1), n₃, .ifZero_true hevc hevt,
                    by omega, by omega, ?_, htail₂⟩
                  have hbrZero : SECDStep
                      ⟨.vNat 0 :: S, compileTailEnv E,
                        [.BRANCH (compileTail t) (compileTail f)], ⟨S', E', C'⟩ :: D⟩
                      ⟨S, compileTailEnv E, compileTail t, ⟨S', E', C'⟩ :: D⟩ := by
                    simpa using secdStep_branch_zero S (compileTailEnv E)
                      (compileTail t) (compileTail f) [] (⟨S', E', C'⟩ :: D)
                  exact hpre₁.trans (.succ hbrZero hpre₂)
              | succ k =>
                  unfold SECDStep at hbr
                  simp only [compileTailVal, secdStep, List.append_nil, Option.some.injEq] at hbr
                  subst hbr
                  rcases (ihN n_after (by omega)).2 f E S S' E' C' D stFinal hfin htail with
                    ⟨svf, n₂, n₃, hevf, hsum₂, hpos₂, hpre₂, htail₂⟩
                  refine ⟨svf, n₁ + (n₂ + 1), n₃, .ifZero_false hevc hevf,
                    by omega, by omega, ?_, htail₂⟩
                  have hbrSucc : SECDStep
                      ⟨.vNat (k + 1) :: S, compileTailEnv E,
                        [.BRANCH (compileTail t) (compileTail f)], ⟨S', E', C'⟩ :: D⟩
                      ⟨S, compileTailEnv E, compileTail f, ⟨S', E', C'⟩ :: D⟩ := by
                    simpa using secdStep_branch_succ k S (compileTailEnv E)
                      (compileTail t) (compileTail f) [] (⟨S', E', C'⟩ :: D)
                  exact hpre₁.trans (.succ hbrSucc hpre₂)
  | app fn arg =>
      simp only [compileTail, List.append_assoc] at hsteps ⊢
      rcases hSub fn E S (compileTailSub arg ++ [.TAILAPPLY]) (⟨S', E', C'⟩ :: D)
        stFinal hfin hsteps with
        ⟨svf, n₁, n_rem, hevf, hsum₁, hpos₁, hpre₁, hrest₁⟩
      rcases (ihN n_rem (by omega)).1 arg E (compileTailVal svf :: S) [.TAILAPPLY]
        (⟨S', E', C'⟩ :: D) stFinal hfin hrest₁ with
        ⟨sva, n₂, n_rem2, heva, hsum₂, hpos₂, hpre₂, hrest₂⟩
      cases hrest₂ with
      | zero => simp at hfin
      | @succ n_b_all _ st_enter _ htapp hbody_all =>
          cases svf with
          | sNat _ =>
              unfold SECDStep at htapp
              simp [compileTailVal, secdStep] at htapp
          | sClos body E_c =>
              unfold SECDStep at htapp
              simp only [compileTailVal, secdStep, Option.some.injEq] at htapp
              subst htapp
              rcases (ihN n_b_all (by omega)).2 body (sva :: E_c) [] S' E' C' D
                stFinal hfin hbody_all with
                ⟨svr, n₃, n_tail, hevb, hsum₃, hpos₃, hpre₃, htail⟩
              refine ⟨svr, n₁ + (n₂ + (n₃ + 1)), n_tail,
                .app_clos hevf heva hevb, by omega, by omega, ?_, htail⟩
              exact hpre₁.trans (hpre₂.trans (.succ (secdStep_tailapply_clos _ _ _ S _ [] _) hpre₃))
          | sRecClos body E_c =>
              unfold SECDStep at htapp
              simp only [compileTailVal, secdStep, Option.some.injEq] at htapp
              subst htapp
              rcases (ihN n_b_all (by omega)).2 body (sva :: .sRecClos body E_c :: E_c) [] S' E'
                C' D stFinal hfin hbody_all with
                ⟨svr, n₃, n_tail, hevb, hsum₃, hpos₃, hpre₃, htail⟩
              refine ⟨svr, n₁ + (n₂ + (n₃ + 1)), n_tail,
                .app_rec hevf heva hevb, by omega, by omega, ?_, htail⟩
              exact hpre₁.trans (hpre₂.trans (.succ (secdStep_tailapply_rec _ _ _ S _ [] _) hpre₃))
  | letIn rhs body =>
      simp only [compileTail, List.cons_append, List.nil_append] at hsteps ⊢
      cases hsteps with
      | zero => simp at hfin
      | @succ n₀ _ st₁ _ hclos hrest0 =>
          unfold SECDStep at hclos
          simp only [secdStep, Option.some.injEq] at hclos
          subst hclos
          rcases (ihN n₀ (by omega)).1 rhs E
            (.vClos (compileTail body) (compileTailEnv E) :: S) [.TAILAPPLY]
            (⟨S', E', C'⟩ :: D) stFinal hfin hrest0 with
            ⟨vrhs, n₁, n_rem, hevr, hsum₁, hpos₁, hpre₁, hrest₁⟩
          cases hrest₁ with
          | zero => simp at hfin
          | @succ n_b_all _ st_enter _ htapp hbody_all =>
              unfold SECDStep at htapp
              simp only [secdStep, Option.some.injEq] at htapp
              subst htapp
              rcases (ihN n_b_all (by omega)).2 body (vrhs :: E) [] S' E' C' D
                stFinal hfin hbody_all with
                ⟨vr, n₂, n_tail, hevb, hsum₂, hpos₂, hpre₂, htail⟩
              refine ⟨vr, (n₁ + (n₂ + 1)) + 1, n_tail,
                .letIn hevr hevb, by omega, by omega, ?_, htail⟩
              exact .succ (secdStep_closure S (compileTailEnv E) _ _ _)
                (hpre₁.trans (.succ (secdStep_tailapply_clos _ _ _ S _ [] _) hpre₂))

/-- **Tail-Call Optimized SECD Completeness (`secd_tail_complete`):**
every big-step evaluation `EvalEnv [] e sv` compiles to a valid `initSECDTail` execution. -/
theorem secd_tail_complete {e : AE} {sv : SVal} (heval : EvalEnv [] e sv) :
    SECDStepStar (initSECDTail e) ⟨[compileTailVal sv], [], [], []⟩ := by
  have h := (secd_tail_complete_gen heval).1 [] [] []
  simpa [initSECDTail, compileTailEnv] using h

/-- **Tail-Call Optimized SECD Soundness (`secd_tail_sound`):**
if `initSECDTail e` terminates at `⟨[v], [], [], []⟩`, then `EvalEnv [] e sv` for a semantic
value `sv` with `compileTailVal sv = v`. -/
theorem secd_tail_sound {e : AE} {v : Val}
    (hstar : SECDStepStar (initSECDTail e) ⟨[v], [], [], []⟩) :
    ∃ sv : SVal, EvalEnv [] e sv ∧ compileTailVal sv = v := by
  have hstar' : SECDStepStar ⟨[], compileTailEnv [], compileTailSub e ++ [], []⟩
      ⟨[v], [], [], []⟩ := by
    simpa [initSECDTail, compileTailEnv] using hstar
  rcases hstar'.exists_stepN with ⟨n, hn⟩
  have hprop : TailSoundProp n := Nat.strongRecOn n tailSoundProp_step
  rcases hprop.1 e [] [] [] [] ⟨[v], [], [], []⟩ rfl hn with ⟨sv, _, _, hev, _, _, _, hsuf⟩
  cases hsuf with
  | zero => exact ⟨sv, hev, rfl⟩
  | succ hstep _ =>
      unfold SECDStep at hstep
      simp [secdStep] at hstep

/-- **TCO ↔ Environment CBV Exact Equivalence (`secd_tail_iff_evalEnv`):**
`initSECDTail e ↦*_SECD ⟨[v], [], [], []⟩` iff `∃ sv, EvalEnv [] e sv ∧ compileTailVal sv = v`. -/
theorem secd_tail_iff_evalEnv (e : AE) (v : Val) :
    SECDStepStar (initSECDTail e) ⟨[v], [], [], []⟩ ↔
      ∃ sv : SVal, EvalEnv [] e sv ∧ compileTailVal sv = v := by
  constructor
  · exact secd_tail_sound
  · rintro ⟨sv, hev, rfl⟩
    exact secd_tail_complete hev

/-- **Tail-Call Optimized SECD ↔ Environment CBV Equivalence on Natural Numbers:**
`initSECDTail e ↦*_SECD ⟨[.vNat n], [], [], []⟩ ↔ EvalEnv [] e (.sNat n)`. -/
theorem secd_tail_iff_evalEnv_nat (e : AE) (n : Nat) :
    SECDStepStar (initSECDTail e) ⟨[.vNat n], [], [], []⟩ ↔ EvalEnv [] e (.sNat n) := by
  rw [secd_tail_iff_evalEnv]
  constructor
  · rintro ⟨sv, hev, hcv⟩
    cases sv with
    | sNat m =>
        simp only [compileTailVal, Val.vNat.injEq] at hcv
        subst hcv
        exact hev
    | sClos _ _ | sRecClos _ _ => simp [compileTailVal] at hcv
  · intro hev
    exact ⟨.sNat n, hev, rfl⟩

/-- **Semantic Preservation of Tail-Call Optimization (`secd_tail_equiv`):**
standard `compile` and tail-call optimized `compileTailSub` agree identically on every
natural-number outcome, and on arbitrary values they agree on every semantic value `sv` produced
by `EvalEnv` (both terminating iff `EvalEnv [] e sv` holds, with matching compiled closures). -/
theorem secd_tail_equiv (e : AE) :
    (∀ n : Nat,
      SECDStepStar (initSECD e) ⟨[.vNat n], [], [], []⟩ ↔
        SECDStepStar (initSECDTail e) ⟨[.vNat n], [], [], []⟩) ∧
    (∀ sv : SVal,
      EvalEnv [] e sv →
        SECDStepStar (initSECD e) ⟨[compileVal sv], [], [], []⟩ ∧
        SECDStepStar (initSECDTail e) ⟨[compileTailVal sv], [], [], []⟩) ∧
    ((∃ v, SECDStepStar (initSECD e) ⟨[v], [], [], []⟩) ↔
      (∃ v, SECDStepStar (initSECDTail e) ⟨[v], [], [], []⟩)) := by
  refine ⟨fun n => (landin64_secd_iff_evalEnv_nat e n).trans (secd_tail_iff_evalEnv_nat e n).symm,
    fun sv hev => ⟨landin64_secd_complete hev, secd_tail_complete hev⟩,
    ?_⟩
  constructor
  · rintro ⟨v, hv⟩
    rcases landin64_secd_sound hv with ⟨sv, hev, _⟩
    exact ⟨compileTailVal sv, secd_tail_complete hev⟩
  · rintro ⟨v, hv⟩
    rcases secd_tail_sound hv with ⟨sv, hev, _⟩
    exact ⟨compileVal sv, landin64_secd_complete hev⟩

/-! ## Section 4: Flagship Theorem 3 — Dump-Depth Sharpness (`O(1)` vs. `Ω(k)`) -/

/-- Tail-recursive countdown body `ifZero (var 0) 0 ((var 1) (var 0 - 1))`. -/
def countdownBody : AE :=
  .ifZero (.var 0) (.nat 0) (.app (.var 1) (.sub (.var 0) (.nat 1)))

/-- Tail-recursive countdown function `fix (λ f. λ n. ifZero n then 0 else f (n - 1))`. -/
def countdownFn : AE :=
  .fix countdownBody

/-- Closed `k`-step tail-recursive countdown program `countdownFn k`. -/
def countdownProg (k : Nat) : AE :=
  .app countdownFn (.nat k)

/-- `countdownProg k` is strictly closed for every `k : Nat`. -/
theorem countdownProg_closed (k : Nat) : (countdownProg k).Closed := by
  simp [countdownProg, countdownFn, countdownBody, AE.Closed, AE.WellScoped]

/-- Standard recursive closure value for `countdownFn`. -/
def countdownClosStd : Val :=
  .vRecClos (compile countdownBody ++ [.RETURN]) []

/-- Tail-call optimized recursive closure value for `countdownFn`. -/
def countdownClosTail : Val :=
  .vRecClos (compileTail countdownBody) []

/-- Tail-optimized countdown loop executes from depth-1 Dump `[f]` to return `0` while keeping
Dump depth `≤ 1` at EVERY intermediate configuration. -/
private theorem countdown_tail_loop_maxDump (k : Nat) :
    SECDStepMaxDump 1
      ⟨[], [.vNat k, countdownClosTail], compileTail countdownBody, [⟨[], [], []⟩]⟩
      ⟨[.vNat 0], [], [], []⟩ := by
  induction k with
  | zero =>
      -- `ACCESS 0`, `BRANCH`, `CONST 0`, `RETURN` (all at dumpDepth ≤ 1).
      refine .head (by decide) (secdStep_access (k := 0) rfl) ?_
      refine .head (by decide) (secdStep_branch_zero _ _ _ _ [] _) ?_
      refine .head (by decide) (secdStep_const _ _ 0 [.RETURN] _) ?_
      exact .single (by decide) (by decide) (secdStep_return _ _ [] _ [] [] [] [])
  | succ k ih =>
      -- `ACCESS 0`, `BRANCH`, `ACCESS 1`, `ACCESS 0`, `CONST 1`, `SUB`, `TAILAPPLY` (dumpDepth = 1!).
      refine .head (Nat.le_refl 1) (secdStep_access (k := 0) rfl) ?_
      refine .head (Nat.le_refl 1) (secdStep_branch_succ k _ _ _ _ [] _) ?_
      refine .head (Nat.le_refl 1) (secdStep_access (k := 1) rfl) ?_
      refine .head (Nat.le_refl 1) (secdStep_access (k := 0) rfl) ?_
      refine .head (Nat.le_refl 1) (secdStep_const _ _ 1 _ _) ?_
      refine .head (Nat.le_refl 1) (secdStep_sub (k + 1) 1 _ _ _ _) ?_
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      exact .head (Nat.le_refl 1) (secdStep_tailapply_rec _ _ _ [] _ [] _) ih

/-- **Constant `O(1)` Dump Depth under Tail-Call Optimization (`countdown_tail_const_dump`):**
for EVERY `k : Nat`, `initSECDTail (countdownProg k)` computes `.vNat 0` while never exceeding
Dump depth `1`! -/
theorem countdown_tail_const_dump (k : Nat) :
    SECDStepMaxDump 1 (initSECDTail (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ := by
  unfold initSECDTail countdownProg countdownFn
  simp only [compileTailSub, List.cons_append, List.nil_append]
  refine .head (Nat.zero_le 1) (secdStep_fixclos [] [] _ _ []) ?_
  refine .head (Nat.zero_le 1) (secdStep_const _ [] k [.APPLY] []) ?_
  exact .head (Nat.zero_le 1) (secdStep_apply_rec (.vNat k) _ [] [] [] [] [])
    (countdown_tail_loop_maxDump k)

/-- Standard non-tail countdown loop starting at arbitrary caller Dump `D` returns `.vNat 0` to
the head frame of `D` while reaching Dump depth `≥ D.length + k`. -/
private theorem countdown_nontail_loop_reaches (k : Nat) :
    ∀ (S' : Stack) (E' : Env) (C' : Code) (D : Dump),
      SECDReachesDumpDepth (D.length + 1 + k)
        ⟨[], [.vNat k, countdownClosStd], compile countdownBody ++ [.RETURN],
          ⟨S', E', C'⟩ :: D⟩
        ⟨.vNat 0 :: S', E', C', D⟩ := by
  induction k with
  | zero =>
      intro S' E' C' D
      have hge : D.length + 1 + 0 ≤ (⟨[], [.vNat 0, countdownClosStd],
          compile countdownBody ++ [.RETURN], ⟨S', E', C'⟩ :: D⟩ : SECDState).dumpDepth := by
        simp [SECDState.dumpDepth]
      refine .here hge ?_
      refine .head (secdStep_access (k := 0) rfl) ?_
      refine .head (secdStep_branch_zero _ _ _ _ [.RETURN] _) ?_
      refine .head (secdStep_const _ _ 0 [.RETURN] _) ?_
      exact .single (secdStep_return _ _ S' _ E' [] C' D)
  | succ k ih =>
      intro S' E' C' D
      refine .later (secdStep_access (k := 0) rfl) ?_
      refine .later (secdStep_branch_succ k _ _ _ _ [.RETURN] _) ?_
      refine .later (secdStep_access (k := 1) rfl) ?_
      refine .later (secdStep_access (k := 0) rfl) ?_
      refine .later (secdStep_const _ _ 1 _ _) ?_
      refine .later (secdStep_sub (k + 1) 1 _ _ _ _) ?_
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      refine .later (secdStep_apply_rec (.vNat k) _ [] [] _ [.RETURN] _) ?_
      have hrec := ih [] [.vNat (k + 1), countdownClosStd] [.RETURN] (⟨S', E', C'⟩ :: D)
      have hdepth : (⟨S', E', C'⟩ :: D).length + 1 + k = D.length + 1 + (k + 1) := by
        simp only [List.length_cons]; omega
      rw [hdepth] at hrec
      exact hrec.append (.single (secdStep_return _ [] S' _ E' [] C' D))

/-- **Linear `Ω(k)` Dump Depth without Tail-Call Optimization (`countdown_nontail_linear_dump`):**
for EVERY `k : Nat`, standard `initSECD (countdownProg k)` computes `.vNat 0` while reaching a
configuration with Dump depth `≥ k + 1`. -/
theorem countdown_nontail_linear_dump (k : Nat) :
    SECDReachesDumpDepth (k + 1) (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ := by
  unfold initSECD countdownProg countdownFn
  simp only [compile, List.cons_append, List.nil_append]
  refine .later (secdStep_fixclos [] [] _ _ []) ?_
  refine .later (secdStep_const _ [] k [.APPLY] []) ?_
  refine .later (secdStep_apply_rec (.vNat k) _ [] [] [] [] []) ?_
  have h := countdown_nontail_loop_reaches k [] [] [] []
  simp only [List.length_nil, Nat.zero_add] at h
  rw [Nat.add_comm 1 k] at h
  exact h

/-- **No Sub-Linear Dump Bound for Non-Tail `APPLY` (`countdown_nontail_not_bounded`):**
for EVERY `k : Nat`, standard `initSECD (countdownProg k)` violates `SECDStepMaxDump k`. -/
theorem countdown_nontail_not_bounded (k : Nat) :
    ¬ SECDStepMaxDump k (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ := fun hmax =>
  secdReachesDumpDepth_not_maxDump (Nat.lt_succ_self k)
    (countdown_nontail_linear_dump k) hmax (secdStep_nil_code [.vNat 0] [] [])

/-- **Flagship Theorem 3A (Dump-Depth Sharpness — `O(1)` vs. `Ω(k)`):**
for every `k : Nat`, `countdownProg k` evaluates to `0` under both compilers and both big-step
semantics; tail-call optimization keeps Dump depth `≤ 1` everywhere, whereas standard `APPLY`
pushes `≥ k + 1` Dump frames and cannot execute within any Dump bound `≤ k`. -/
theorem landin64_dump_depth_sharpness (k : Nat) :
    EvalEnv [] (countdownProg k) (.sNat 0) ∧
    EvalSubst (countdownProg k) (.nat 0) ∧
    SECDStepMaxDump 1 (initSECDTail (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
    SECDReachesDumpDepth (k + 1) (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ ∧
    ¬ SECDStepMaxDump k (initSECD (countdownProg k)) ⟨[.vNat 0], [], [], []⟩ := by
  have htail := countdown_tail_const_dump k
  have hlin := countdown_nontail_linear_dump k
  have hev : EvalEnv [] (countdownProg k) (.sNat 0) :=
    (landin64_secd_iff_evalEnv_nat (countdownProg k) 0).mp hlin.toStar
  exact ⟨hev, evalEnv_to_evalSubst (countdownProg_closed k) hev,
    htail, hlin, countdown_nontail_not_bounded k⟩

/-! ## Section 5: Flagship Theorem 3B — Static vs. Dynamic Scope Separation on SECD -/

/-- **Flagship Theorem 3B (Static vs. Dynamic Scope Separation):**
on the closed `AE` term `let x = 1 in let f = λ y. x + y in let x = 10 in f 5` (`scopeSepAE`),
Landin's standard SECD machine, tail-call SECD machine, lexical environment semantics, and
substitution CBV semantics all evaluate to `6`, whereas dynamic scoping (both de Bruijn
`EvalDynEnv` and named-variable `EvalNamedDyn`) evaluates to `15`, with `6 ≠ 15`. -/
theorem landin64_static_vs_dynamic_scope_separation :
    SECDStepStar (initSECD scopeSepAE) ⟨[.vNat 6], [], [], []⟩ ∧
    SECDStepStar (initSECDTail scopeSepAE) ⟨[.vNat 6], [], [], []⟩ ∧
    EvalEnv [] scopeSepAE (.sNat 6) ∧
    EvalSubst scopeSepAE (.nat 6) ∧
    EvalDynEnv [] scopeSepAE (.dNat 15) ∧
    EvalNamedLex [] scopeSepNamed (.nlNat 6) ∧
    EvalNamedDyn [] scopeSepNamed (.ndNat 15) ∧
    (6 : Nat) ≠ 15 :=
  ⟨landin64_secd_complete scopeSepAE_evalEnv,
   secd_tail_complete scopeSepAE_evalEnv,
   scopeSepAE_evalEnv,
   scopeSepAE_evalSubst,
   scopeSepAE_evalDynEnv,
   scopeSepNamed_evalLex,
   scopeSepNamed_evalDyn,
   by decide⟩

/-! ## Section 6: Kernel-Verified Concrete SECD Execution Traces (`rfl` / `decide`) -/

/-- Closure capture test term `((λ x. λ y. x) 3) 4`. -/
def kAppTerm : AE :=
  .app (.app (.lam (.lam (.var 1))) (.nat 3)) (.nat 4)

/-- Higher-order combinator test term
`let applyTwice = λ f. λ x. f (f x) in let add3 = λ y. y + 3 in (applyTwice add3) 10`. -/
def higherOrderTerm : AE :=
  .letIn (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
    (.letIn (.lam (.add (.var 0) (.nat 3)))
      (.app (.app (.var 1) (.var 0)) (.nat 10)))

/-- Recursive summation function `fix (λ f. λ n. ifZero n then 0 else n + f (n - 1))`. -/
def sumToFn : AE :=
  .fix (.ifZero (.var 0) (.nat 0) (.add (.var 0) (.app (.var 1) (.sub (.var 0) (.nat 1)))))

/-- Closed recursive summation program `sumToFn n`. -/
def sumToProg (n : Nat) : AE :=
  .app sumToFn (.nat n)

/-- Body of the curried recursive multiplication function `mulFn`. -/
def mulBody : AE :=
  .lam (.ifZero (.var 1) (.nat 0)
    (.add (.var 0) (.app (.app (.var 2) (.sub (.var 1) (.nat 1))) (.var 0))))

/-- Curried recursive multiplication `fix (λ m. λ a. λ b. ifZero a then 0 else b + m (a - 1) b)`. -/
def mulFn : AE :=
  .fix mulBody

/-- Semantic recursive closure for `mulFn` in the empty lexical environment. -/
def mulClos : SVal :=
  .sRecClos mulBody []

/-- Body of the recursive factorial function inside `factProg`. -/
def factBody : AE :=
  .ifZero (.var 0) (.nat 1)
    (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.sub (.var 0) (.nat 1))))

/-- Semantic recursive closure for `factBody` capturing `mulClos`. -/
def factClos : SVal :=
  .sRecClos factBody [mulClos]

/-- Closed recursive factorial program `fact n` defined using `mulFn` and `fix`. -/
def factProg (n : Nat) : AE :=
  .letIn mulFn (.app (.fix factBody) (.nat n))

/-- Kernel-checked concrete trace: `((λ x. λ y. x) 3) 4 = 3` on standard SECD. -/
theorem trace_kApp :
    secdRun 20 (initSECD kAppTerm) = ⟨[.vNat 3], [], [], []⟩ := by decide

/-- Kernel-checked concrete trace: `applyTwice (+3) 10 = 16` on standard SECD. -/
theorem trace_higherOrder :
    secdRun 50 (initSECD higherOrderTerm) = ⟨[.vNat 16], [], [], []⟩ := by decide

/-- Kernel-checked concrete trace: recursive `sumTo 5 = 15` on standard SECD. -/
theorem trace_sumTo_5 :
    secdRun 120 (initSECD (sumToProg 5)) = ⟨[.vNat 15], [], [], []⟩ := by decide

/-- Inner inductive correctness of the curried recursive multiplier `mulFn`. -/
private theorem evalEnv_mul_inner (a b : Nat) :
    EvalEnv [.sNat b, .sNat a, mulClos]
      (.ifZero (.var 1) (.nat 0)
        (.add (.var 0) (.app (.app (.var 2) (.sub (.var 1) (.nat 1))) (.var 0))))
      (.sNat (a * b)) := by
  induction a with
  | zero =>
      simpa using EvalEnv.ifZero_true (.var (k := 1) rfl) (.nat _ 0)
  | succ k ih =>
      refine .ifZero_false (.var (k := 1) rfl) ?_
      have hrec :
          EvalEnv [.sNat b, .sNat (k + 1), mulClos]
            (.app (.app (.var 2) (.sub (.var 1) (.nat 1))) (.var 0))
            (.sNat (k * b)) := by
        refine .app_clos ?_ (.var (k := 0) rfl) ih
        refine .app_rec (.var (k := 2) rfl)
          (.sub (n₁ := k + 1) (n₂ := 1) (.var (k := 1) rfl) (.nat _ 1)) ?_
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub]
        exact .lam _ _
      have hadd := EvalEnv.add (n₁ := b) (n₂ := k * b) (.var (k := 0) rfl) hrec
      have hcomm : b + k * b = (k + 1) * b := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [hcomm] at hadd
      exact hadd

/-- Applying `mulClos` in any environment where `E[m]? = some mulClos` computes `a * b`. -/
private theorem evalEnv_mul_apply {E : SEnv} {m a b : Nat} {ea eb : AE}
    (hm : E[m]? = some mulClos)
    (ha : EvalEnv E ea (.sNat a)) (hb : EvalEnv E eb (.sNat b)) :
    EvalEnv E (.app (.app (.var m) ea) eb) (.sNat (a * b)) :=
  .app_clos (.app_rec (.var hm) ha (.lam _ _)) hb (evalEnv_mul_inner a b)

/-- Elementary natural-number factorial function `natFact n = n!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

/-- Inductive correctness of `factBody` in environment `[sNat n, factClos, mulClos]`. -/
private theorem evalEnv_fact_inner (n : Nat) :
    EvalEnv [.sNat n, factClos, mulClos] factBody (.sNat (natFact n)) := by
  induction n with
  | zero =>
      exact .ifZero_true (.var (k := 0) rfl) (.nat _ 1)
  | succ k ih =>
      refine .ifZero_false (.var (k := 0) rfl) ?_
      have hrec :
          EvalEnv [.sNat (k + 1), factClos, mulClos]
            (.app (.var 1) (.sub (.var 0) (.nat 1))) (.sNat (natFact k)) := by
        refine .app_rec (.var (k := 1) rfl)
          (.sub (n₁ := k + 1) (n₂ := 1) (.var (k := 0) rfl) (.nat _ 1)) ?_
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub]
        exact ih
      exact evalEnv_mul_apply (m := 2) rfl (.var (k := 0) rfl) hrec

/-- Full correctness of recursive `factProg n = n!` under `EvalEnv` for every `n : Nat`. -/
theorem evalEnv_fact (n : Nat) : EvalEnv [] (factProg n) (.sNat (natFact n)) :=
  .letIn (.fix [] mulBody) (.app_rec (.fix [mulClos] factBody) (.nat _ n) (evalEnv_fact_inner n))

/-- Exact recursive evaluation of `factProg 4 = 24` under `EvalEnv`. -/
theorem evalEnv_fact_4 : EvalEnv [] (factProg 4) (.sNat 24) :=
  evalEnv_fact 4

/-- Exact SECD execution certificate for recursive `fact 4 = 24`. -/
theorem trace_fact_4 :
    SECDStepStar (initSECD (factProg 4)) ⟨[.vNat 24], [], [], []⟩ :=
  landin64_secd_complete evalEnv_fact_4

/-- Kernel-checked concrete trace: lexical scope witness `scopeSepAE = 6` on standard SECD. -/
theorem trace_scopeSep_std :
    secdRun 40 (initSECD scopeSepAE) = ⟨[.vNat 6], [], [], []⟩ := by decide

/-- Kernel-checked concrete trace: lexical scope witness `scopeSepAE = 6` on tail SECD. -/
theorem trace_scopeSep_tail :
    secdRun 40 (initSECDTail scopeSepAE) = ⟨[.vNat 6], [], [], []⟩ := by decide

/-- Kernel-checked concrete peak Dump depth trace: non-tail `countdownProg 4` hits Dump depth `5`. -/
theorem trace_countdown_4_std_dump :
    secdRunWithMaxDump 60 (initSECD (countdownProg 4)) = (⟨[.vNat 0], [], [], []⟩, 5) := by
  decide

/-- Kernel-checked concrete peak Dump depth trace: tail-optimized `countdownProg 4` stays at
Dump depth `1`. -/
theorem trace_countdown_4_tail_dump :
    secdRunWithMaxDump 60 (initSECDTail (countdownProg 4)) = (⟨[.vNat 0], [], [], []⟩, 1) := by
  decide

/-- **Bundled Concrete SECD Witnesses (`landin64_concrete_secd_traces`):**
unites all kernel-verified concrete executions together with their sound `SECDStepStar` and
`EvalEnv` certificates. -/
theorem landin64_concrete_secd_traces :
    EvalEnv [] kAppTerm (.sNat 3) ∧
    EvalEnv [] higherOrderTerm (.sNat 16) ∧
    EvalEnv [] (sumToProg 5) (.sNat 15) ∧
    EvalEnv [] (factProg 4) (.sNat 24) ∧
    (secdRunWithMaxDump 60 (initSECD (countdownProg 4))).2 = 5 ∧
    (secdRunWithMaxDump 60 (initSECDTail (countdownProg 4))).2 = 1 := by
  have hk : SECDStepStar (initSECD kAppTerm) ⟨[.vNat 3], [], [], []⟩ := by
    rw [← trace_kApp]; exact secdRun_sound 20 _
  have hho : SECDStepStar (initSECD higherOrderTerm) ⟨[.vNat 16], [], [], []⟩ := by
    rw [← trace_higherOrder]; exact secdRun_sound 50 _
  have hs5 : SECDStepStar (initSECD (sumToProg 5)) ⟨[.vNat 15], [], [], []⟩ := by
    rw [← trace_sumTo_5]; exact secdRun_sound 120 _
  exact ⟨(landin64_secd_iff_evalEnv_nat kAppTerm 3).mp hk,
    (landin64_secd_iff_evalEnv_nat higherOrderTerm 16).mp hho,
    (landin64_secd_iff_evalEnv_nat (sumToProg 5) 15).mp hs5,
    evalEnv_fact_4,
    congrArg Prod.snd trace_countdown_4_std_dump,
    congrArg Prod.snd trace_countdown_4_tail_dump⟩

end PNP.Landin64BigStepEquivalenceTheorem
