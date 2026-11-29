import PNP.ElementaryLinearLogicCore
import PNP.ElementaryLinearLogicConfluence
import PNP.ElementaryLinearLogicNorm
import PNP.ElementaryLinearLogicCombinators
import PNP.BinaryMachine
import PNP.HeytingFPBinaryBridgeCore

/-!
# `ELL2` Completeness: Physical `BinaryMachine` Simulation (`BMElementaryFn → ELLComputable`)

This module proves **Theorem A (Completeness)** for second-order Elementary Linear Logic
(`ELL2`): every Kalmár elementary-time word transducer `BMElementaryFn f` is computable by a
closed `ELL2` term `t : Word_ELL ⊸ !^{d + 3} Word_ELL` normalizing `t (churchWordELL w)`
to `boxPow (d + 3) (churchWordELL (f w))`.

For comparison with prior mechanizations of standard Linear Logic (without box-depth
stratification or Turing-machine simulation), see Olivier Laurent's Coq `Yalla` library.

## Contents

1. **Initial Configuration Encoding (`initConfigELL`):**
   - Converts `Word_ELL` into `configELLTy n` at box-depth `0` via `fStepBox`, proving
     exact reduction to `encConfigCaps` satisfying `ValidConfigState` for `BinaryMachine.initial w`.
2. **Single-Step Physical Transition (`stepConfigELL`):**
   - Compiles the transition table `BinaryMachine.lookup p` (`lookupTableELL p`) and
     the `6` physical machine opcodes (`opDispatchELL`), updating `encConfigCaps` in-place
     at constant box-depth (`stepConfigELL : configELLTy n ⊸ configELLTy n`) with exact
     preservation of `ValidConfigState` across `(BinaryMachine.step p c).getD c`.
3. **Bounded Execution, Output Extraction, & Completeness (`bmElementaryFn_implies_ellComputable`):**
   - Wires `wordToNatELL`, `addConstNatELL`, `iterExpELL`, `liftWordELL`, `evalStepsELL`,
     and `extractOutputELL` across `d + 3` functorial boxes, proving **`bmElementaryFn_implies_ellComputable`**.
-/

namespace PNP.ElementaryLinearLogic

open PNP.StatmanOrevkovNonelementarySpeedup
open PNP.ClockedSearch
open PNP.BinaryMachine (Word)

/-! ### Part 1: Initial Configuration Construction (`initConfigELL`) -/

/-- Capture list produced by unboxing `fStepBox` into `churchWordELL w`. -/
def initCaps (w : Word) : List Nat :=
  (w.map (fun b => if b then 1 else 0)).flatMap (fun _ => [0, 1, 2])

/-- Right tape index chain produced by `initConfigELL` on `w`. -/
def initRightIdxs (w : Word) : List Nat :=
  tapeTailIdxs (List.range' 0 w.length) (w.map some)

private theorem substLin_applyChain (ρ : Nat → ELLTerm) :
    ∀ (off k : Nat) (base : ELLTerm),
      substLin ρ (applyChain off k base) =
        applyTermChain ((List.range' off k).map ρ) (substLin ρ base)
  | _, 0, _ => rfl
  | off, k + 1, base => by
      simp only [applyChain, substLin, List.range'_succ, List.map_cons, applyTermChain,
        substLin_applyChain ρ (off + 1) k base]

private theorem range'_add_map : ∀ (off k : Nat),
    List.range' off k = (List.range' 0 k).map (· + off)
  | _, 0 => rfl
  | off, k + 1 => by
      simp only [List.range'_succ, List.map_cons, Nat.zero_add, range'_add_map (off + 1) k,
        range'_add_map 1 k]
      have hcomp : (fun x => x + (off + 1)) = (· + off) ∘ (· + 1) :=
        funext (fun x => by simp only [Function.comp_apply]; omega)
      rw [hcomp, ← List.map_map]

/-- Two-box specialization of `expandBangListAux_threeBoxes` for `churchWordELL` (`caps < 2`). -/
theorem expandBangListAux_twoBoxes (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (xs : List Nat) (b0 b1 : ELLTerm)
    (h0 : θ 0 = .inr (xs, b0)) (h1 : θ 1 = .inr (xs, b1)) :
    ∀ (off : Nat) (caps : List Nat), (∀ k ∈ caps, k < 2) →
      let r := expandBangListAux θ off caps
      r.1 = caps.flatMap (fun _ => xs) ∧
        r.2.1.length = caps.length ∧
        (∀ j, (hj : j < caps.length) →
          getElem? r.2.1 j = some (renLin (· + (off + xs.length * j))
            (match caps[j] with | 0 => b0 | _ => b1))) ∧
        r.2.2 = off + xs.length * caps.length := by
  intro off caps hlt
  let θ' : Nat → Sum Nat (List Nat × ELLTerm) := fun k =>
    if k = 2 then .inr (xs, .unit) else θ k
  have h0' : θ' 0 = .inr (xs, b0) := h0
  have h1' : θ' 1 = .inr (xs, b1) := h1
  have h2' : θ' 2 = .inr (xs, .unit) := rfl
  have heq : ∀ (o : Nat) (cs : List Nat), (∀ k ∈ cs, k < 2) →
      expandBangListAux θ o cs = expandBangListAux θ' o cs := by
    intro o cs hcs
    induction cs generalizing o with
    | nil => rfl
    | cons k ks ih =>
        have hk : k < 2 := hcs k List.mem_cons_self
        have hθk : θ k = θ' k := by
          have hne : k ≠ 2 := by omega
          simp [θ', hne]
        simp only [expandBangListAux, hθk]
        cases θ' k with
        | inl _ => dsimp only; rw [ih _ (fun m hm => hcs m (List.mem_cons_of_mem k hm))]
        | inr _ => dsimp only; rw [ih _ (fun m hm => hcs m (List.mem_cons_of_mem k hm))]
  rw [heq off caps hlt]
  have h3 := expandBangListAux_threeBoxes θ' xs b0 b1 .unit h0' h1' h2' off caps
    (fun k hk => Nat.lt_trans (hlt k hk) (by decide))
  refine ⟨h3.1, h3.2.1, ?_, h3.2.2.2⟩
  intro j hj
  have hj3 := h3.2.2.1 j hj
  have hkj : caps[j] < 2 := hlt caps[j] (List.getElem_mem hj)
  rcases hcap : caps[j] with _ | (_ | m)
  · simpa [hcap] using hj3
  · simpa [hcap] using hj3
  · rw [hcap] at hkj; omega

/-- Two-box evaluation on `churchWordELL w` with uniform capture list `xs`. -/
theorem churchWordELL_apply_boxes (w : Word) (xs : List Nat) (b0 b1 : ELLTerm)
    (hb0 : LinScoped xs.length b0 ∧ BoxScoped b0)
    (hb1 : LinScoped xs.length b1 ∧ BoxScoped b1) :
    ELLSteps (.app (.app (.tapp (churchWordELL w)) (.box xs b0)) (.box xs b1))
      (.box ((w.map fun b => if b then 1 else 0).flatMap fun _ => xs)
        (.lam (applyTermChain ((List.range' 0 w.length).map fun j =>
          renLin (· + 1) (renLin (· + xs.length * j) (if w[j]?.getD false then b1 else b0)))
          (.var 0)))) := by
  let box0 := ELLTerm.box xs b0
  let box1 := ELLTerm.box xs b1
  have hbx0 : BoxScoped box0 := ⟨hb0.1, hb0.2⟩
  let caps0 := w.map (fun b => if b then 1 else 0)
  have hc0_lt : ∀ k ∈ caps0, k < 2 := by
    intro k hk
    simp only [caps0, List.mem_map] at hk
    obtain ⟨b, _, rfl⟩ := hk
    cases b <;> decide
  let innerBox := ELLTerm.box caps0 (.lam (applyChain 1 w.length (.var 0)))
  have h_app2 : ELLSteps (.app (.app (.tapp (churchWordELL w)) box0) box1)
      (.letBang box1 (.letBang (renBang (· + 1) box0) innerBox)) := by
    unfold churchWordELL
    refine (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env]
    refine ellSteps_app_lam ?_
    dsimp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin]
    exact Star.refl _
  refine h_app2.trans ?_
  let θ₁ := liftBangSubst (substBang0Env xs b1)
  let θ₂ := substBang0Env xs b0
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0, substBangPar]
  have hid1 : (fun k => substBang0Env xs b1 (k + 1)) = Sum.inl := rfl
  rw [substBangPar_renBang (· + 1) (substBang0Env xs b1) box0, hid1, substBangPar_inl hbx0]
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0]
  have hbsc1 : BangSubstScoped θ₁ := BangSubstScoped.lift (fun k _ _ hk => by
    cases k with | zero => cases hk; exact hb1 | succ _ => cases hk)
  have h_ib : BoxScoped innerBox :=
    (hasType_scoped (churchWordELL_typed w : HasType [] [] (churchWordELL w) _)).2.2.2
  rw [substBangPar_substBangPar hbsc1 h_ib]
  let θ := compBangSubst θ₁ θ₂
  have hθ0 : θ 0 = .inr (xs, b0) := rfl
  have hθ1 : θ 1 = .inr (xs, b1) := by
    dsimp only [θ, compBangSubst, θ₁, liftBangSubst, θ₂, substBang0Env]
    have hm := expandBangListAux_map_eq (substBang0Env xs b0) (· + 1) id (fun _ => rfl) 0 xs
    rcases hr : expandBangListAux (substBang0Env xs b0) 0 (xs.map (· + 1)) with ⟨a, σ, c⟩
    rw [hr] at hm; dsimp only at hm
    simp only [hm.1, List.map_id, hm.2.1]
    rw [substLin_range'_vars_zero hb1.1]
  have hexp := expandBangListAux_twoBoxes θ xs b0 b1 hθ0 hθ1 0 caps0 hc0_lt
  dsimp only [innerBox, substBangPar]
  rcases hr : expandBangListAux θ 0 caps0 with ⟨zs, σ, nxt⟩
  rw [hr] at hexp; dsimp only at hexp
  rw [hexp.1]
  simp only [substLin, liftLinSubst, substLin_applyChain, range'_add_map 1 w.length, List.map_map]
  have hcongr : (List.range' 0 w.length).map (liftLinSubst (listToLinSubst σ) ∘ (· + 1)) =
      (List.range' 0 w.length).map (fun j =>
        renLin (· + 1) (renLin (· + xs.length * j) (if w[j]?.getD false then b1 else b0))) := by
    apply List.map_congr_left
    intro j hj
    have hjlt : j < w.length := by
      have := List.mem_range'.mp hj; omega
    have hcl : j < caps0.length := by simp [caps0, hjlt]
    simp only [Function.comp_apply, liftLinSubst]
    rw [listToLinSubst_getElem? σ j (by omega), hexp.2.2.1 j hcl]
    simp only [Option.getD_some, Nat.zero_add]
    have hget : caps0[j] = if w[j] then 1 else 0 := by simp [caps0]
    rw [hget, List.getElem?_eq_getElem hjlt, Option.getD_some]
    cases w[j] <;> rfl
  rw [hcongr]
  exact Star.refl _

/-- Initial configuration compiler `initConfigELL n : Word_ELL ⊸ configELLTy n`. -/
def initConfigELL (n : Nat) : ELLTerm :=
  .lam (.tlam (.lam (.lam (.lam
    (.letBang (.var 0) (.letBang (.var 1) (.letBang (.var 2)
      (.letBang (.app (.app (.tapp (.var 3)) (fStepBox (some false))) (fStepBox (some true)))
        (.box [0] (.app (.app split3 (.app (.var 0) tapeStepInit))
          (.lam (.lam (.lam
            (tuple4 (finAff n 0) (.var 1) (.lam (.var 0)) (.var 0)))))))))))))))

/-- Typing derivation for `initConfigELL n` when `0 < n`. -/
theorem initConfigELL_typed {n : Nat} (hn : 0 < n) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (initConfigELL n) (.lolli wordELLTy (configELLTy n)) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let T := ELLTy.lolli (.tvar 0) (.tvar 0)
  let TS := tapeStepTy (.tvar 0)
  refine .lam (.tlam (.lam (.lam (.lam
    (.letBang (.left (.right (.right (.right .nil)))) (.var rfl)
      (.letBang (.none (.left (.right (.right .nil)))) (.var rfl)
        (.letBang (.none (.none (.left (.right .nil)))) (.var rfl)
          (.letBang (.none (.none (.none (.left .nil)))) (A := .lolli TS TS) ?_
            (@HasType.box [.lolli TS TS, T, T, T] [none, none, none, none] [0] [.lolli TS TS] _ _
              (.cons rfl .nil) ?_)))))))))
  · refine .app (splitEmptyRight _) (.app (splitEmptyRight _) ?_ (fStepBox_typed (some false) rfl rfl rfl))
      (fStepBox_typed (some true) rfl rfl rfl)
    have hvar : HasType [T, T, T] [none, none, none, some (renTy (· + 1) wordELLTy)]
        (.var 3) wordELLTy := by
      rw [renTy_wordELLTy]; exact .var rfl
    exact .tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0)))))
      (B := TS) hvar
  · refine .app (.left .nil)
      (.app (ctxSplit_emptyLeft _)
        (split3_typed boolAffTy symAffTy T (configBodyTy n (.tvar 0)))
        (.app (splitEmptyRight _) (.var rfl) (tapeStepInit_typed (.tvar 0))))
      (.lam (.lam (.lam ?_)))
    refine tuple4_typed (ctxSplit_emptyLeft _) (.right (.left (.left (.none .nil))))
      (ctxSplit_emptyLeft _) (finAff_typed hn) (.var rfl) (.lam (.var rfl)) (.var rfl)

/-- Exact reduction and `ValidConfigState` soundness for `initConfigELL n (churchWordELL w)`. -/
theorem initConfigELL_reduces {n : Nat} (hn : 0 < n) (w : Word) :
    ∃ (hd : BinaryMachine.Symbol) (caps rIdxs : List Nat),
      ELLSteps (.app (initConfigELL n) (churchWordELL w)) (encConfigCaps n 0 hd caps [] rIdxs) ∧
      ValidConfigState n (BinaryMachine.initial w) 0 hd caps [] rIdxs := by
  let hd := (w.map some).head?.getD none
  let caps := initCaps w
  let rIdxs := initRightIdxs w
  refine ⟨hd, caps, rIdxs, ?_, ?_⟩
  · have hb_body : ∀ s : BinaryMachine.Symbol,
        LinScoped 3 (.app (.app (.app (fStepLam s) (.var 0)) (.var 1)) (.var 2)) ∧
        BoxScoped (.app (.app (.app (fStepLam s) (.var 0)) (.var 1)) (.var 2)) := by
      intro s
      have ht := fStepBox_typed s (Δ := [.lolli (.tvar 0) (.tvar 0), .lolli (.tvar 0) (.tvar 0),
        .lolli (.tvar 0) (.tvar 0)]) (Γ := []) rfl rfl rfl
      exact (hasType_scoped ht).2
    have hcw := churchWordELL_apply_boxes w [0, 1, 2] _ _ (hb_body (some false)) (hb_body (some true))
    unfold initConfigELL
    refine (ellSteps_app_lam (Star.refl _)).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env]
    have hsp : LinScoped 0 split3 :=
      (hasType_scoped (split3_typed boolAffTy symAffTy (.tvar 0) (.tvar 0) :
        HasType [] [] split3 _)).1
    have hti : LinScoped 0 tapeStepInit :=
      (hasType_scoped (tapeStepInit_typed (.tvar 0) : HasType [] [] tapeStepInit _)).1
    have hfa : LinScoped 0 (finAff n 0) :=
      (hasType_scoped (finAff_typed hn : HasType [] [] (finAff n 0) _)).1
    have hfb_sub : ∀ s ρ, substLin ρ (fStepBox s) = fStepBox s := fun _ _ => rfl
    rw [hfb_sub, hfb_sub]
    have hcw_lin : LinScoped 0 (churchWordELL w) :=
      (hasType_scoped (churchWordELL_typed w : HasType [] [] (churchWordELL w) _)).1
    have hcw_ren : renBang (· + 1) (renBang (· + 1) (renBang (· + 1)
        (renLin (· + 1) (renLin (· + 1) (renLin (· + 1) (churchWordELL w)))))) =
        churchWordELL w := by
      rw [renLin_zero hcw_lin, renLin_zero hcw_lin, renLin_zero hcw_lin,
        renBang_churchWordELL, renBang_churchWordELL, renBang_churchWordELL]
    rw [hcw_ren]
    refine ellSteps_tlam (ellSteps_lam (ellSteps_lam (ellSteps_lam
      (ellSteps_letBangR (ellSteps_letBangR (ellSteps_letBangR ?_))))))
    refine (ellSteps_letBangL hcw).trans ?_
    refine ellSteps_letBang_box ?_
    dsimp only [substBang0, substBangPar]
    simp only [expandBangListAux, substBang0Env, Nat.zero_add, List.append_nil]
    have hcaps_eq : List.flatMap (fun _ => [0, 1, 2])
        (List.map (fun b => if b = true then 1 else 0) w) = caps := by
      simp only [caps, initCaps, List.flatMap_map]
    rw [hcaps_eq]
    have hrid : (fun x : Nat => x + 0) = id := funext Nat.add_zero
    rw [hrid, renLin_id]
    refine ellSteps_boxBody ?_
    dsimp only [substLin, liftLinSubst, substLin0Env]
    have htu4 : ∀ ρ, substLin (liftLinSubst (liftLinSubst (liftLinSubst ρ)))
        (tuple4 (finAff n 0) (.var 1) (.lam (.var 0)) (.var 0)) =
        tuple4 (finAff n 0) (.var 1) (.lam (.var 0)) (.var 0) := by
      intro ρ
      simp only [tuple4, substLin, renLin, substLin_zero hfa, liftLinSubst]
    rw [substLin_zero hsp, substLin_zero hti, htu4]
    simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some]
    have hlam := ellSteps_app_lam (t := applyTermChain ((List.range' 0 w.length).map fun j =>
        renLin (· + 1) (renLin (· + 3 * j) (if w[j]?.getD false then
          .app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)
        else .app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)))) (.var 0))
      (u := tapeStepInit) (r := applyTermChain ((List.range' 0 w.length).map fun j =>
        .app (.app (.app (fStepLam (some (w[j]?.getD false))) (.var (3 * j)))
          (.var (3 * j + 1))) (.var (3 * j + 2))) tapeStepInit) ?_
    · have hred := applyTermChain_fStep_reduces (w.map fun b => symCap (some b))
        (List.range' 0 w.length) (w.map some) ?_ ?_ ?_
      · refine (ellSteps_appL (ellSteps_appR hlam)).trans ?_
        have hstep : ELLSteps
            (applyTermChain ((List.range' 0 w.length).map fun j =>
              .app (.app (.app (fStepLam (some (w[j]?.getD false))) (.var (3 * j)))
                (.var (3 * j + 1))) (.var (3 * j + 2))) tapeStepInit)
            (match w with
            | [] => tapeStepInit
            | b :: bs => tuple3 ttAff (encSymELL (some b))
                (.lam (applyIdxChain 1 (initRightIdxs (b :: bs)) (.var 0)))) := by
          let symCaps := w.map fun b => symCap (some b)
          have hchain : (List.range' 0 w.length).map (fun i : Nat =>
              ELLTerm.app (.app (.app (fStepLam (capToSym (symCaps[i]?.getD 0)))
                (.var (3 * i))) (.var (3 * i + 1))) (.var (3 * i + 2))) =
              (List.range' 0 w.length).map (fun j : Nat =>
                ELLTerm.app (.app (.app (fStepLam (some (w[j]?.getD false))) (.var (3 * j)))
                  (.var (3 * j + 1))) (.var (3 * j + 2))) := by
            apply List.map_congr_left
            intro j hj
            obtain ⟨k, hk, hkeq⟩ := List.mem_range'.mp hj
            simp only [Nat.zero_add, Nat.one_mul] at hkeq; subst hkeq
            have hj1 : j < symCaps.length := by simp [symCaps, hk]
            rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hk]
            simp only [symCaps, List.getElem_map, Option.getD_some, capToSym_symCap]
          rw [← hchain]
          refine hred.trans ?_
          cases w <;> exact Star.refl _
        refine (ellSteps_appL (ellSteps_appR hstep)).trans ?_
        rcases w with _ | ⟨b, bs⟩
        · have hsb : LinScoped 0 symBlank :=
            (hasType_scoped (encSymELL_typed none : HasType [] [] symBlank _)).1
          refine (split3_reduces ffAff symBlank (.lam (.var 0)) _).trans ?_
          refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
          dsimp only [substLin0, substLin, liftLinSubst, tuple4]
          rw [substLin_zero hfa]
          refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
          dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin, tuple4]
          rw [substLin_zero hfa, renLin_zero hsb]
          refine ellSteps_app_lam ?_
          dsimp only [substLin0, substLin, substLin0Env, tuple4]
          rw [substLin_zero hfa, substLin_zero hsb]
          exact Star.refl _
        · have hsb : LinScoped 0 (encSymELL (some b)) :=
            (hasType_scoped (encSymELL_typed (some b) : HasType [] [] (encSymELL (some b)) _)).1
          refine (split3_reduces ttAff (encSymELL (some b))
              (.lam (applyIdxChain 1 (initRightIdxs (b :: bs)) (.var 0))) _).trans ?_
          refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
          dsimp only [substLin0, substLin, liftLinSubst, tuple4]
          rw [substLin_zero hfa]
          refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
          dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin, tuple4]
          rw [substLin_zero hfa, renLin_zero hsb]
          refine ellSteps_app_lam ?_
          dsimp only [substLin0, substLin, substLin0Env, tuple4]
          rw [substLin_zero hfa, substLin_zero hsb]
          exact Star.refl _
      · apply List.ext_getElem?
        intro j
        by_cases hj : j < w.length
        · simp [hj, List.getElem_map, capToSym_symCap]
        · simp [hj]
      · intro k hk
        simp only [List.mem_map] at hk
        obtain ⟨b, _, rfl⟩ := hk
        exact symCap_lt (some b)
      · intro i hi
        obtain ⟨k, hk, hkeq⟩ := List.mem_range'.mp hi
        simp only [Nat.zero_add, Nat.one_mul] at hkeq; subst hkeq
        simp [hk]
    · simp only [substLin0]
      induction (List.range' 0 w.length) with
      | nil => exact Star.refl _
      | cons j js ih =>
          simp only [List.map_cons, applyTermChain, substLin] at ih ⊢
          have hfl : ∀ s : BinaryMachine.Symbol, LinScoped 0 (fStepLam s) := fun s =>
            (hasType_scoped (fStepLam_typed s (.tvar 0) : HasType [] [] (fStepLam s) _)).1
          have hs0 : 0 + 3 * j + 1 = (3 * j) + 1 := by omega
          have hs1 : 1 + 3 * j + 1 = (3 * j + 1) + 1 := by omega
          have hs2 : 2 + 3 * j + 1 = (3 * j + 2) + 1 := by omega
          have hb_step : substLin (substLin0Env tapeStepInit)
              (renLin (· + 1) (renLin (· + 3 * j) (if w[j]?.getD false then
                .app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)
              else .app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)))) =
              .app (.app (.app (fStepLam (some (w[j]?.getD false))) (.var (3 * j)))
                (.var (3 * j + 1))) (.var (3 * j + 2)) := by
            cases hwj : w[j]?.getD false
            · have hif : (if false = true then
                  ELLTerm.app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)
                else ELLTerm.app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)) =
                  ELLTerm.app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2) := rfl
              rw [hif]
              simp only [renLin, substLin, substLin0Env, renLin_zero (hfl _),
                substLin_zero (hfl _), hs0, hs1, hs2]
            · have hif : (if true = true then
                  ELLTerm.app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)
                else ELLTerm.app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)) =
                  ELLTerm.app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2) := rfl
              rw [hif]
              simp only [renLin, substLin, substLin0Env, renLin_zero (hfl _),
                substLin_zero (hfl _), hs0, hs1, hs2]
          rw [hb_step]
          exact ellSteps_appR ih
  · refine ⟨rfl, hn, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · intro k hk
      simp only [caps, initCaps, List.mem_flatMap, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hk
      obtain ⟨_, _, rfl | rfl | rfl⟩ := hk <;> decide
    · simp only [List.nil_append]
      exact tapeTailIdxs_nodup (List.range' 0 w.length) (w.map some) List.nodup_range'
    · intro i hi
      simp only [List.nil_append, rIdxs, initRightIdxs] at hi
      obtain ⟨j, hj, c, hc, rfl⟩ := tapeTailIdxs_mem (List.range' 0 w.length) (w.map some) hi
      obtain ⟨k, hk, hkeq⟩ := List.mem_range'.mp hj
      simp only [Nat.zero_add, Nat.one_mul] at hkeq; subst hkeq
      have hcaps_len_all : ∀ l : Word, (initCaps l).length = 3 * l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih =>
            simp only [initCaps, List.map_cons, List.flatMap_cons, List.length_append,
              List.length_cons, List.length_nil] at ih ⊢
            omega
      have hcaps_len : caps.length = 3 * w.length := hcaps_len_all w
      omega
    · have hcaps_eq : caps = (w.map fun b => symCap (some b)).flatMap (fun _ => [0, 1, 2]) := by
        simp only [caps, initCaps, List.flatMap_map]
      rw [hcaps_eq]
      have hmap : (List.range' 0 w.length).map (fun i =>
          capToSym ((getElem? (w.map fun b => symCap (some b)) i).getD 0)) = w.map some := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < w.length
        · simp [hj, List.getElem_map, capToSym_symCap]
        · simp [hj]
      have hlt3 : ∀ k ∈ w.map (fun b => symCap (some b)), k < 3 := by
        intro k hk; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk; exact symCap_lt (some b)
      have hm := tapeTailIdxs_map_caps (w.map fun b => symCap (some b))
        (List.range' 0 w.length) (w.map some) hmap hlt3
        (fun i hi => by
          obtain ⟨k, hk, hkeq⟩ := List.mem_range'.mp hi
          simp only [Nat.zero_add, Nat.one_mul] at hkeq; subst hkeq
          simp; exact hk)
      simpa only [rIdxs, initRightIdxs, BinaryMachine.initial] using hm

/-! ### Part 2: Transition Table, Opcode Dispatch, & Single-Step Combinator (`stepConfigELL`) -/

/-- Decidable finite transition `(nextState, opCode)` with `nextState < max p.length 1` and `opCode < 6`
(`opCode = 0` denotes halting/no-op, `1..5` match `BinaryMachine.action`). -/
def lookupTransDesc (p : BinaryMachine.Program) (q : Nat) (s : BinaryMachine.Symbol) : Nat × Nat :=
  match BinaryMachine.lookup p q s with
  | some ins =>
      if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then (ins.1, ins.2)
      else (q, 0)
  | none => (q, 0)

/-- Bound on next state produced by `lookupTransDesc`. -/
theorem lookupTransDesc_fst_lt {p : BinaryMachine.Program} {q : Nat} (hq : q < max p.length 1)
    (s : BinaryMachine.Symbol) : (lookupTransDesc p q s).1 < max p.length 1 := by
  unfold lookupTransDesc
  cases hl : BinaryMachine.lookup p q s with
  | none => exact hq
  | some ins =>
      dsimp only
      split_ifs with h
      · exact Nat.lt_of_lt_of_le h.1 (Nat.le_max_left _ _)
      · exact hq

/-- Bound on opcode produced by `lookupTransDesc`. -/
theorem lookupTransDesc_snd_lt (p : BinaryMachine.Program) (q : Nat) (s : BinaryMachine.Symbol) :
    (lookupTransDesc p q s).2 < 6 := by
  unfold lookupTransDesc
  cases hl : BinaryMachine.lookup p q s with
  | none => dsimp only; omega
  | some ins =>
      dsimp only
      by_cases h : ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5
      · simp [h]; omega
      · simp [h]

/-- Closed pair `(Fin_aff n q', Fin_aff 6 op)` representing one transition-table entry. -/
def mkTransPair (n q' op : Nat) : ELLTerm :=
  .pair (finAff n q') (finAff 6 op)

/-- Row transition combinator `Sym_aff ⊸ (Fin_aff n ⊗ Fin_aff 6)` for state `q`. -/
def rowLookupTerm (p : BinaryMachine.Program) (q : Nat) : ELLTerm :=
  let n := max p.length 1
  let d0 := lookupTransDesc p q none
  let d1 := lookupTransDesc p q (some false)
  let d2 := lookupTransDesc p q (some true)
  .lam (symCases (.var 0) (mkTransPair n d0.1 d0.2)
    (mkTransPair n d1.1 d1.2) (mkTransPair n d2.1 d2.2))

private theorem mkTransPair_typed {n q' op : Nat} (hq : q' < n) (hop : op < 6)
    {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (mkTransPair n q' op) (.tensor (finAffTy n) (finAffTy 6)) :=
  .pair (splitEmptyRight Γ) (finAff_typed hq) (finAff_typed hop)

private theorem rowLookupTerm_typed {p : BinaryMachine.Program} {q : Nat} (hq : q < max p.length 1)
    {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (rowLookupTerm p q) (.lolli symAffTy (.tensor (finAffTy (max p.length 1)) (finAffTy 6))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam (.app (splitEmptyRight _) (.app (splitEmptyRight _) (.app (splitEmptyRight _)
    (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0))))
      (B := .tensor (finAffTy (max p.length 1)) (finAffTy 6)) (.var rfl))
    (mkTransPair_typed (lookupTransDesc_fst_lt hq none) (lookupTransDesc_snd_lt p q none)))
    (mkTransPair_typed (lookupTransDesc_fst_lt hq (some false))
      (lookupTransDesc_snd_lt p q (some false))))
    (mkTransPair_typed (lookupTransDesc_fst_lt hq (some true))
      (lookupTransDesc_snd_lt p q (some true))))

/-- Complete transition table lookup `Fin_aff (max p.length 1) ⊸ Sym_aff ⊸ (Fin_aff ... ⊗ Fin_aff 6)`. -/
def lookupTableELL (p : BinaryMachine.Program) : ELLTerm :=
  let n := max p.length 1
  .lam (.lam (.app (appList (.tapp (.var 1)) ((List.range' 0 n).map (rowLookupTerm p))) (.var 0)))

/-- Typing derivation for `lookupTableELL p`. -/
theorem lookupTableELL_typed (p : BinaryMachine.Program) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (lookupTableELL p)
      (.lolli (finAffTy (max p.length 1))
        (.lolli symAffTy (.tensor (finAffTy (max p.length 1)) (finAffTy 6)))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let n := max p.length 1
  let T_row := ELLTy.lolli symAffTy (.tensor (finAffTy n) (finAffTy 6))
  refine .lam (.lam (.app (.right (.left .nil)) ?_ (.var rfl)))
  refine hasType_appList_closed (A := T_row) (R := T_row) ?_ ?_
  · have hlen : ((List.range' 0 n).map (rowLookupTerm p)).length = n := by simp
    rw [hlen]
    have ht : HasType [] [none, some (finAffTy n)]
        (.tapp (.var 1)) (substTy0 T_row (arrowRepeat n (.tvar 0) (.tvar 0))) :=
      .tapp (A := arrowRepeat n (.tvar 0) (.tvar 0)) (B := T_row) (.var (A := finAffTy n) rfl)
    have har : substTy0 T_row (arrowRepeat n (.tvar 0) (.tvar 0)) = arrowRepeat n T_row T_row := by
      have hid : ∀ m, substTy (substTy0Env T_row) (arrowRepeat m (.tvar 0) (.tvar 0)) =
          arrowRepeat m T_row T_row := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp only [arrowRepeat, substTy, substTy0Env, ih]
      exact hid n
    rw [har] at ht
    exact ht
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    obtain ⟨k, hk, hkeq⟩ := List.mem_range'.mp hq
    simp only [Nat.zero_add, Nat.one_mul] at hkeq; subst hkeq
    exact rowLookupTerm_typed hk

/-- Operational reduction of `lookupTableELL p` on state `q < max p.length 1` and symbol `s`. -/
theorem lookupTableELL_reduces (p : BinaryMachine.Program) {q : Nat} (hq : q < max p.length 1)
    (s : BinaryMachine.Symbol) :
    ELLSteps (.app (.app (lookupTableELL p) (finAff (max p.length 1) q)) (encSymELL s))
      (mkTransPair (max p.length 1) (lookupTransDesc p q s).1 (lookupTransDesc p q s).2) := by
  let n := max p.length 1
  let rows := (List.range' 0 n).map (rowLookupTerm p)
  have hrows_lin : ∀ r ∈ rows, LinScoped 0 r := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_range'.mp hj with ⟨k, hk, hkeq⟩
    simp only [Nat.zero_add, Nat.one_mul] at hkeq
    rw [hkeq]
    simpa only [List.length_nil] using
      (hasType_scoped (rowLookupTerm_typed hk : HasType [] [] (rowLookupTerm p k) _)).1
  have hlen : rows.length = n := by simp [rows]
  have hq_rows : q < rows.length := hlen ▸ hq
  have hsub1 : ELLSteps (.app (.app (lookupTableELL p) (finAff n q)) (encSymELL s))
      (.app (appList (.tapp (finAff n q)) rows) (encSymELL s)) := by
    unfold lookupTableELL
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin]
    have hap : ∀ (f : ELLTerm) (args : List ELLTerm) (ρ : Nat → ELLTerm),
        (∀ a ∈ args, LinScoped 0 a) →
        substLin ρ (appList f args) = appList (substLin ρ f) args := by
      intro f args ρ hargs
      induction args generalizing f with
      | nil => rfl
      | cons a as ih =>
          simp only [appList]
          rw [ih (.app f a) (fun b hb => hargs b (List.mem_cons_of_mem a hb))]
          simp only [substLin, substLin_zero (hargs a List.mem_cons_self)]
    rw [hap _ rows _ hrows_lin]
    refine ellSteps_app_lam ?_
    dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
    rw [hap _ rows _ hrows_lin]
    simp only [substLin]
    rw [substLin0Env_renLin1]
    exact Star.refl _
  refine hsub1.trans ?_
  have hrow_step : ELLSteps (appList (.tapp (finAff n q)) rows) (rowLookupTerm p q) := by
    have hfa := finAff_reduces rows q hq_rows hrows_lin
    have hget : rows[q]'hq_rows = rowLookupTerm p q := by simp [rows]
    rw [← hget]
    simpa [hlen] using hfa
  refine (ellSteps_appL hrow_step).trans ?_
  unfold rowLookupTerm
  refine (ellSteps_app_lam (Star.refl _)).trans ?_
  dsimp only [substLin0, substLin, substLin0Env]
  have hcl_p : ∀ q' op', q' < n → op' < 6 → LinScoped 0 (mkTransPair n q' op') := fun q' op' h1 h2 =>
    (hasType_scoped (mkTransPair_typed h1 h2 : HasType [] [] (mkTransPair n q' op') _)).1
  rw [substLin_symCases]
  simp only [substLin, substLin0Env]
  rw [substLin_zero (hcl_p _ _ (lookupTransDesc_fst_lt hq none) (lookupTransDesc_snd_lt p q none)),
    substLin_zero (hcl_p _ _ (lookupTransDesc_fst_lt hq (some false))
      (lookupTransDesc_snd_lt p q (some false))),
    substLin_zero (hcl_p _ _ (lookupTransDesc_fst_lt hq (some true))
      (lookupTransDesc_snd_lt p q (some true)))]
  have hsc := symCases_reduces_any s
    (mkTransPair n (lookupTransDesc p q none).1 (lookupTransDesc p q none).2)
    (mkTransPair n (lookupTransDesc p q (some false)).1 (lookupTransDesc p q (some false)).2)
    (mkTransPair n (lookupTransDesc p q (some true)).1 (lookupTransDesc p q (some true)).2)
  refine hsc.trans ?_
  rcases s with _ | (_ | _) <;> exact Star.refl _

/-- Tape-result tuple type `(hd' : Sym_aff, left' : α ⊸ α, right' : α ⊸ α)`. -/
def tapeOutTy (α : ELLTy) : ELLTy :=
  tuple3Ty symAffTy (.lolli α α) (.lolli α α)

/-- 10-argument arrow type shared by every `opBranch i`. -/
def opBranchTy (α : ELLTy) : ELLTy :=
  .lolli boolAffTy (.lolli symAffTy (.lolli (.lolli α α) (.lolli (.lolli α α)
    (.lolli boolAffTy (.lolli symAffTy (.lolli (.lolli α α) (.lolli (.lolli α α)
      (.lolli symAffTy (.lolli (.lolli α α) (tapeOutTy α))))))))))

/-- Shared body of stay/write opcodes (`0, 3, 4, 5`) under 10 linear arguments. -/
def opStayBody (hdTerm : ELLTerm) : ELLTerm :=
  tuple3 hdTerm
    (.app (.app (.app consOptLam (.var 9)) (.var 7)) (.var 6))
    (.app (.app (.app consOptLam (.var 5)) (.var 3)) (.var 2))

/-- Closed opcode branch combinator (`0=halt, 1=left, 2=right, 3=writeBlank, 4=write0, 5=write1`)
taking `(lNE, lTop, lTopFn, lTail, rNE, rTop, rTopFn, rTail, hd, hdFn)`. -/
def opBranch (op : Nat) : ELLTerm :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam
    (match op with
    | 1 => tuple3 (.var 8) (.var 6)
        (.lam (.app (.var 1) (.app (.app (.app (.app consOptLam (.var 6)) (.var 4)) (.var 3)) (.var 0))))
    | 2 => tuple3 (.var 4)
        (.lam (.app (.var 1) (.app (.app (.app (.app consOptLam (.var 10)) (.var 8)) (.var 7)) (.var 0))))
        (.var 2)
    | 3 => opStayBody symBlank
    | 4 => opStayBody symZero
    | 5 => opStayBody symOne
    | _ => opStayBody (.var 1)))))))))))

private theorem opBranch_typed (op : Nat) (α : ELLTy) :
    HasType [] [] (opBranch op) (opBranchTy α) := by
  refine .lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam ?_)))))))))
  have hstay : ∀ {Γ_h : List (Option ELLTy)} {hdT : ELLTerm},
      (CtxSplit
        [some (.lolli α α), some symAffTy, some (.lolli α α), some (.lolli α α), some symAffTy,
          some boolAffTy, some (.lolli α α), some (.lolli α α), some symAffTy, some boolAffTy]
        Γ_h
        [none, none, some (.lolli α α), some (.lolli α α), none,
          some boolAffTy, some (.lolli α α), some (.lolli α α), none, some boolAffTy]) →
      HasType [] Γ_h hdT symAffTy →
      HasType []
        [some (.lolli α α), some symAffTy, some (.lolli α α), some (.lolli α α), some symAffTy,
          some boolAffTy, some (.lolli α α), some (.lolli α α), some symAffTy, some boolAffTy]
        (opStayBody hdT) (tapeOutTy α) := by
    intro Γ_h hdT hsp hhd
    refine tuple3_typed hsp
      (.none (.none (.right (.right (.none (.right (.left (.left (.none (.left .nil))))))))))
      hhd ?_ ?_
    · refine .app (.none (.none (.none (.none (.none (.none (.right (.left (.none (.left .nil))))))))))
        (.app (.none (.none (.none (.none (.none (.none (.none (.right (.none (.left .nil))))))))))
          (.app (ctxSplit_emptyLeft _) (consOptLam_typed α) (.var rfl)) (.var rfl)) (.var rfl)
    · refine .app (.none (.none (.right (.left (.none (.left (.none (.none (.none (.none .nil))))))))))
        (.app (.none (.none (.none (.right (.none (.left (.none (.none (.none (.none .nil))))))))))
          (.app (ctxSplit_emptyLeft _) (consOptLam_typed α) (.var rfl)) (.var rfl)) (.var rfl)
  match op with
  | 0 =>
      exact hstay (.left (.left (.right (.right (.left (.right (.right (.right (.left (.right .nil))))))))))
        (.var rfl)
  | 3 =>
      exact hstay (.left (.left (.right (.right (.left (.right (.right (.right (.left (.right .nil))))))))))
        (encSymELL_typed none)
  | 4 =>
      exact hstay (.left (.left (.right (.right (.left (.right (.right (.right (.left (.right .nil))))))))))
        (encSymELL_typed (some false))
  | 5 =>
      exact hstay (.left (.left (.right (.right (.left (.right (.right (.right (.left (.right .nil))))))))))
        (encSymELL_typed (some true))
  | n + 6 =>
      exact hstay (.left (.left (.right (.right (.left (.right (.right (.right (.left (.right .nil))))))))))
        (.var rfl)
  | 1 =>
      refine tuple3_typed
        (.right (.left (.right (.right (.left (.right (.right (.left (.left (.left .nil))))))))))
        (.right (.none (.right (.right (.none (.right (.left (.none (.none (.none .nil))))))))))
        (.var rfl) (.var rfl) (.lam ?_)
      refine .app (.right (.left (.none (.right (.right (.none (.right (.none (.none (.none (.none .nil)))))))))))
        (.var rfl) ?_
      refine .app (.right (.none (.none (.left (.left (.none (.left (.none (.none (.none (.none .nil))))))))))) ?_
        (.var rfl)
      refine .app (.none (.none (.none (.right (.left (.none (.left (.none (.none (.none (.none .nil)))))))))))
        (.app (.none (.none (.none (.none (.right (.none (.left (.none (.none (.none (.none .nil)))))))))))
          (.app (ctxSplit_emptyLeft _) (consOptLam_typed α) (.var rfl)) (.var rfl)) (.var rfl)
  | 2 =>
      refine tuple3_typed
        (.right (.left (.right (.left (.left (.left (.right (.right (.left (.right .nil))))))))))
        (.left (.none (.right (.none (.none (.none (.left (.left (.none (.left .nil))))))))))
        (.var rfl) (.lam ?_) (.var rfl)
      refine .app (.right (.left (.none (.none (.none (.none (.none (.right (.right (.none (.right .nil)))))))))))
        (.var rfl) ?_
      refine .app (.right (.none (.none (.none (.none (.none (.none (.left (.left (.none (.left .nil))))))))))) ?_
        (.var rfl)
      refine .app (.none (.none (.none (.none (.none (.none (.none (.right (.left (.none (.left .nil)))))))))))
        (.app (.none (.none (.none (.none (.none (.none (.none (.none (.right (.none (.left .nil)))))))))))
          (.app (ctxSplit_emptyLeft _) (consOptLam_typed α) (.var rfl)) (.var rfl)) (.var rfl)

/-- Opcode dispatcher `Fin_aff 6 ⊸ opBranchTy α`. -/
def opDispatchELL : ELLTerm :=
  .lam (appList (.tapp (.var 0))
    [opBranch 0, opBranch 1, opBranch 2, opBranch 3, opBranch 4, opBranch 5])

/-- Typing derivation for `opDispatchELL`. -/
theorem opDispatchELL_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (α : ELLTy) :
    HasType Δ Γ opDispatchELL (.lolli (finAffTy 6) (opBranchTy α)) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam ?_
  refine hasType_appList_closed (A := opBranchTy α) (R := opBranchTy α) ?_ ?_
  · exact .tapp (A := arrowRepeat 6 (.tvar 0) (.tvar 0)) (B := opBranchTy α) (.var rfl)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb; exact hasType_weaken_empty (opBranch_typed 0 α)
    rcases List.mem_cons.mp hb with rfl | hb; exact hasType_weaken_empty (opBranch_typed 1 α)
    rcases List.mem_cons.mp hb with rfl | hb; exact hasType_weaken_empty (opBranch_typed 2 α)
    rcases List.mem_cons.mp hb with rfl | hb; exact hasType_weaken_empty (opBranch_typed 3 α)
    rcases List.mem_cons.mp hb with rfl | hb; exact hasType_weaken_empty (opBranch_typed 4 α)
    rcases List.mem_cons.mp hb with rfl | hb; exact hasType_weaken_empty (opBranch_typed 5 α)
    cases hb

private theorem ctxPickAt_getElem?' {A : ELLTy} :
    ∀ (i : Nat) (Γ : List (Option ELLTy)),
      Γ[i]? = some (some A) → getElem? (ctxPickAt i Γ) i = some (some A)
  | 0, [], h => by simp at h
  | 0, _ :: _, h => by simp only [ctxPickAt, List.getElem?_cons_zero] at h ⊢; exact h
  | _ + 1, [], h => by simp at h
  | i + 1, _ :: Γ, h => ctxPickAt_getElem?' i Γ h

private theorem ctxSplit_pick_erase' {A : ELLTy} :
    ∀ (i : Nat) (Γ : List (Option ELLTy)),
      Γ[i]? = some (some A) → CtxSplit Γ (ctxPickAt i Γ) (ctxEraseAt i Γ)
  | 0, [], h => by cases h
  | 0, none :: _, h => by cases h
  | 0, some _ :: Γ, _ => .left (ctxSplit_emptyLeft Γ)
  | _ + 1, [], h => by cases h
  | i + 1, none :: Γ, h => .none (ctxSplit_pick_erase' i Γ h)
  | i + 1, some _ :: Γ, h => .right (ctxSplit_pick_erase' i Γ h)

private theorem ctxSplit_erase_pick' {A : ELLTy} :
    ∀ (i : Nat) (Γ : List (Option ELLTy)),
      Γ[i]? = some (some A) → CtxSplit Γ (ctxEraseAt i Γ) (ctxPickAt i Γ)
  | 0, [], h => by cases h
  | 0, none :: _, h => by cases h
  | 0, some _ :: Γ, _ => .right (ctxSplit_emptyRight Γ)
  | _ + 1, [], h => by cases h
  | i + 1, none :: Γ, h => .none (ctxSplit_erase_pick' i Γ h)
  | i + 1, some _ :: Γ, h => .left (ctxSplit_erase_pick' i Γ h)

private theorem hasType_app_var_at {Δ : List ELLTy} {A B : ELLTy} {f : ELLTerm}
    (i : Nat) (Γ : List (Option ELLTy)) (hi : Γ[i]? = some (some A))
    (hf : HasType Δ (ctxEraseAt i Γ) f (.lolli A B)) :
    HasType Δ Γ (.app f (.var i)) B :=
  .app (ctxSplit_erase_pick' i Γ hi) hf (.var (ctxPickAt_getElem?' i Γ hi))

private theorem ctxSplit_mask' (p : Nat → Bool) :
    ∀ (Γ : List (Option ELLTy)) (off : Nat),
      CtxSplit Γ (ctxMask p Γ off) (ctxMask (fun i => !p i) Γ off)
  | [], _ => .nil
  | none :: Γ, off => .none (ctxSplit_mask' p Γ (off + 1))
  | some _ :: Γ, off => by
      rcases Bool.dichotomy (p off) with hp | hp
      · simp [ctxMask, hp]; exact .right (ctxSplit_mask' p Γ (off + 1))
      · simp [ctxMask, hp]; exact .left (ctxSplit_mask' p Γ (off + 1))

private theorem ellSteps_lam10 (body a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ELLTerm) :
    ELLSteps (appList (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam body))))))))))
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9])
      (substLin (substLin0Env a9)
        (substLin (liftLinSubst (substLin0Env a8))
          (substLin (liftLinSubst (liftLinSubst (substLin0Env a7)))
            (substLin (liftLinSubst (liftLinSubst (liftLinSubst (substLin0Env a6))))
              (substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst (substLin0Env a5)))))
                (substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst
                    (substLin0Env a4))))))
                  (substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst
                      (liftLinSubst (substLin0Env a3)))))))
                    (substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst
                        (liftLinSubst (liftLinSubst (substLin0Env a2))))))))
                      (substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst
                          (liftLinSubst (liftLinSubst (liftLinSubst (substLin0Env a1)))))))))
                        (substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst
                            (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst
                              (substLin0Env a0)))))))))) body)))))))))) := by
  unfold appList
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))))))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))))))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_appL (ellSteps_app_lam (Star.refl _)))))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_app_lam (Star.refl _))))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_app_lam (Star.refl _)))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  exact ellSteps_app_lam (Star.refl _)

private theorem opBranch_reduces (op : Nat) (lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn : ELLTerm) :
    ELLSteps (appList (opBranch op)
        [lNE, lTop, lTopFn, lTail, rNE, rTop, rTopFn, rTail, hd, hdFn])
      (match op with
      | 1 => tuple3 lTop lTail (.lam (.app (renLin (· + 1) hdFn)
          (.app (.app (.app (.app consOptLam (renLin (· + 1) rNE)) (renLin (· + 1) rTopFn))
            (renLin (· + 1) rTail)) (.var 0))))
      | 2 => tuple3 rTop (.lam (.app (renLin (· + 1) hdFn)
          (.app (.app (.app (.app consOptLam (renLin (· + 1) lNE)) (renLin (· + 1) lTopFn))
            (renLin (· + 1) lTail)) (.var 0)))) rTail
      | 3 => tuple3 symBlank (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)
      | 4 => tuple3 symZero (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)
      | 5 => tuple3 symOne (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)
      | _ => tuple3 hd (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)) := by
  have hco : LinScoped 0 consOptLam := (hasType_scoped (consOptLam_typed (.tvar 0) (Δ := []) (Γ := []))).1
  have hsb : LinScoped 0 symBlank :=
    (hasType_scoped (encSymELL_typed none (Δ := []) (Γ := []) : HasType [] [] symBlank _)).1
  have hsz : LinScoped 0 symZero :=
    (hasType_scoped (encSymELL_typed (some false) (Δ := []) (Γ := []) : HasType [] [] symZero _)).1
  have hso : LinScoped 0 symOne :=
    (hasType_scoped (encSymELL_typed (some true) (Δ := []) (Γ := []) : HasType [] [] symOne _)).1
  match op with
  | 1 =>
      refine (ellSteps_lam10 _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn).trans ?_
      simp only [tuple3, substLin, liftLinSubst, substLin0Env, substLin_zero hco,
        renLin, substLin_lift_ren1, substLin0Env_renLin1]
      exact Star.refl _
  | 2 =>
      refine (ellSteps_lam10 _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn).trans ?_
      simp only [tuple3, substLin, liftLinSubst, substLin0Env, substLin_zero hco,
        renLin, substLin_lift_ren1, substLin0Env_renLin1]
      exact Star.refl _
  | 3 =>
      refine (ellSteps_lam10 _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn).trans ?_
      simp only [opStayBody, tuple3, substLin, liftLinSubst, substLin0Env, substLin_zero hco,
        substLin_zero hsb, renLin, substLin_lift_ren1, substLin0Env_renLin1]
      exact Star.refl _
  | 4 =>
      refine (ellSteps_lam10 _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn).trans ?_
      simp only [opStayBody, tuple3, substLin, liftLinSubst, substLin0Env, substLin_zero hco,
        substLin_zero hsz, renLin, substLin_lift_ren1, substLin0Env_renLin1]
      exact Star.refl _
  | 5 =>
      refine (ellSteps_lam10 _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn).trans ?_
      simp only [opStayBody, tuple3, substLin, liftLinSubst, substLin0Env, substLin_zero hco,
        substLin_zero hso, renLin, substLin_lift_ren1, substLin0Env_renLin1]
      exact Star.refl _
  | 0 | _ + 6 =>
      refine (ellSteps_lam10 _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn).trans ?_
      simp only [opStayBody, tuple3, substLin, liftLinSubst, substLin0Env, substLin_zero hco,
        renLin, substLin_lift_ren1, substLin0Env_renLin1]
      exact Star.refl _

/-- Operational reduction of `opDispatchELL` on `finAff 6 op` with `op < 6`. -/
theorem opDispatchELL_reduces {op : Nat} (hop : op < 6)
    (lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn : ELLTerm) :
    ELLSteps (appList (.app opDispatchELL (finAff 6 op))
        [lNE, lTop, lTopFn, lTail, rNE, rTop, rTopFn, rTail, hd, hdFn])
      (match op with
      | 1 => tuple3 lTop lTail (.lam (.app (renLin (· + 1) hdFn)
          (.app (.app (.app (.app consOptLam (renLin (· + 1) rNE)) (renLin (· + 1) rTopFn))
            (renLin (· + 1) rTail)) (.var 0))))
      | 2 => tuple3 rTop (.lam (.app (renLin (· + 1) hdFn)
          (.app (.app (.app (.app consOptLam (renLin (· + 1) lNE)) (renLin (· + 1) lTopFn))
            (renLin (· + 1) lTail)) (.var 0)))) rTail
      | 3 => tuple3 symBlank (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)
      | 4 => tuple3 symZero (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)
      | 5 => tuple3 symOne (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)
      | _ => tuple3 hd (.app (.app (.app consOptLam lNE) lTopFn) lTail)
          (.app (.app (.app consOptLam rNE) rTopFn) rTail)) := by
  let branches := [opBranch 0, opBranch 1, opBranch 2, opBranch 3, opBranch 4, opBranch 5]
  have hbr_lin : ∀ b ∈ branches, LinScoped 0 b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb; exact (hasType_scoped (opBranch_typed 0 (.tvar 0))).1
    rcases List.mem_cons.mp hb with rfl | hb; exact (hasType_scoped (opBranch_typed 1 (.tvar 0))).1
    rcases List.mem_cons.mp hb with rfl | hb; exact (hasType_scoped (opBranch_typed 2 (.tvar 0))).1
    rcases List.mem_cons.mp hb with rfl | hb; exact (hasType_scoped (opBranch_typed 3 (.tvar 0))).1
    rcases List.mem_cons.mp hb with rfl | hb; exact (hasType_scoped (opBranch_typed 4 (.tvar 0))).1
    rcases List.mem_cons.mp hb with rfl | hb; exact (hasType_scoped (opBranch_typed 5 (.tvar 0))).1
    cases hb
  have happ_lin : ∀ (f : ELLTerm) (args : List ELLTerm) (ρ : Nat → ELLTerm),
      (∀ a ∈ args, LinScoped 0 a) →
      substLin ρ (appList f args) = appList (substLin ρ f) args := by
    intro f args ρ ha
    induction args generalizing f with
    | nil => rfl
    | cons a as ih =>
        simp only [appList]
        rw [ih (.app f a) (fun b hb => ha b (List.mem_cons_of_mem a hb))]
        simp only [substLin, substLin_zero (ha a List.mem_cons_self)]
  have hsub : ELLSteps (.app opDispatchELL (finAff 6 op)) (opBranch op) := by
    unfold opDispatchELL
    refine (ellSteps_app_lam (Star.refl _)).trans ?_
    dsimp only [substLin0]
    rw [happ_lin (.tapp (.var 0)) branches _ hbr_lin]
    simp only [substLin, substLin0Env]
    have hfa := finAff_reduces branches op (by simp [branches, hop]) hbr_lin
    have hget : branches[op]'(by simp [branches, hop]) = opBranch op := by
      match op with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | n + 6 => omega
    rw [← hget]
    exact hfa
  have hwrap : ELLSteps
      (appList (.app opDispatchELL (finAff 6 op))
        [lNE, lTop, lTopFn, lTail, rNE, rTop, rTopFn, rTail, hd, hdFn])
      (appList (opBranch op)
        [lNE, lTop, lTopFn, lTail, rNE, rTop, rTopFn, rTail, hd, hdFn]) := by
    have h1 := ellSteps_appL (t := .app opDispatchELL (finAff 6 op)) (u := lNE) hsub
    exact ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
      (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL h1))))))))
  refine hwrap.trans ?_
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
      exact opBranch_reduces _ lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn
  | _ + 6 => omega

/-- Convert a symbol `s : Sym_aff` into `(s, f_s)` using three linear function slots `(fB, f0, f1)`. -/
def symDupToFn : ELLTerm :=
  .lam (.lam (.lam (.lam
    (symCases (.var 3)
      (.pair symBlank (.var 2))
      (.pair symZero (.var 1))
      (.pair symOne (.var 0))))))

/-- Typing derivation for `symDupToFn`. -/
theorem symDupToFn_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (α : ELLTy) :
    HasType Δ Γ symDupToFn
      (.lolli symAffTy (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli (.lolli α α)
        (.tensor symAffTy (.lolli α α)))))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let T := ELLTy.lolli α α
  refine .lam (.lam (.lam (.lam ?_)))
  refine .app (.right (.left (.left (.left .nil))))
    (.app (.none (.right (.left (.left .nil))))
      (.app (.none (.none (.right (.left .nil))))
        (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0))))
          (B := .tensor symAffTy T) (.var rfl))
        (.pair (ctxSplit_emptyLeft _) (encSymELL_typed none) (.var rfl)))
      (.pair (ctxSplit_emptyLeft _) (encSymELL_typed (some false)) (.var rfl)))
    (.pair (ctxSplit_emptyLeft _) (encSymELL_typed (some true)) (.var rfl))

/-- Operational reduction of `symDupToFn` on `encSymELL s` and three variable slots. -/
theorem symDupToFn_reduces_vars (s : BinaryMachine.Symbol) (i0 i1 i2 : Nat) :
    ELLSteps (.app (.app (.app (.app symDupToFn (encSymELL s)) (.var i0)) (.var i1)) (.var i2))
      (.pair (encSymELL s) (.var (match s with | none => i0 | some false => i1 | some true => i2))) := by
  have hsb : LinScoped 0 symBlank := (hasType_scoped (encSymELL_typed none (Δ := []) (Γ := []))).1
  have hsz : LinScoped 0 symZero := (hasType_scoped (encSymELL_typed (some false) (Δ := []) (Γ := []))).1
  have hso : LinScoped 0 symOne := (hasType_scoped (encSymELL_typed (some true) (Δ := []) (Γ := []))).1
  unfold symDupToFn
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hsb, substLin_zero hsz, substLin_zero hso,
    renLin, liftLinSubst]
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hsb, substLin_zero hsz, substLin_zero hso,
    substLin_lift_ren1, substLin0Env_renLin1, renLin, liftLinSubst]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hsb, substLin_zero hsz, substLin_zero hso,
    substLin_lift_ren1, substLin0Env_renLin1, renLin, liftLinSubst]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hsb, substLin_zero hsz, substLin_zero hso,
    substLin0Env_renLin1, substLin0Env]
  have hsc := symCases_reduces_any s (.pair symBlank (.var i0))
    (.pair symZero (.var i1)) (.pair symOne (.var i2))
  refine hsc.trans ?_
  rcases s with _ | (_ | _) <;> exact Star.refl _

/-- Type of an unpacked tape `(ne, topSym, topFn, tail)` produced by `unpackTapeAndDup`. -/
def unpackedTapeTy (α : ELLTy) : ELLTy :=
  tuple4Ty boolAffTy symAffTy (.lolli α α) (.lolli α α)

/-- Unpack a `tapeStepTy α` transformer on `tapeStepInit` and attach `topFn` via `symDupToFn`. -/
def unpackTapeAndDup : ELLTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app split3 (.app (.var 3) tapeStepInit))
      (.lam (.lam (.lam
        (.letPair (.app (.app (.app (.app symDupToFn (.var 1)) (.var 5)) (.var 4)) (.var 3))
          (tuple4 (.var 4) (.var 0) (.var 1) (.var 2))))))))))

/-- Typing derivation for `unpackTapeAndDup`. -/
theorem unpackTapeAndDup_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (α : ELLTy) :
    HasType Δ Γ unpackTapeAndDup
      (.lolli (.lolli (tapeStepTy α) (tapeStepTy α))
        (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli (.lolli α α) (unpackedTapeTy α))))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let T := ELLTy.lolli α α
  refine .lam (.lam (.lam (.lam ?_)))
  refine .app (.right (.right (.right (.left .nil))))
    (.app (ctxSplit_emptyLeft _) (split3_typed boolAffTy symAffTy T (unpackedTapeTy α))
      (.app (splitEmptyRight _) (.var rfl) (tapeStepInit_typed α)))
    (.lam (.lam (.lam ?_)))
  refine .letPair
    (.right (.left (.right (.left (.left (.left (.none .nil)))))))
    (hasType_app_var_at 3 _ rfl (hasType_app_var_at 4 _ rfl
      (hasType_app_var_at 5 _ rfl (hasType_app_var_at 1 _ rfl (symDupToFn_typed α)))))
    ?_
  exact tuple4_typed
    (.right (.right (.right (.none (.left (.none (.none (.none (.none .nil)))))))))
    (.left (.right (.right (.none (.none (.none (.none (.none (.none .nil)))))))))
    (.none (.left (.right (.none (.none (.none (.none (.none (.none .nil)))))))))
    (.var rfl) (.var rfl) (.var rfl) (.var rfl)

private theorem unpackTapeAndDup_unwrap (fn : ELLTerm) (iB i0 i1 : Nat) :
    ELLSteps (.app (.app (.app (.app unpackTapeAndDup fn) (.var iB)) (.var i0)) (.var i1))
      (.app (.app split3 (.app fn tapeStepInit))
        (.lam (.lam (.lam
          (.letPair (.app (.app (.app (.app symDupToFn (.var 1)) (.var (iB + 3)))
              (.var (i0 + 3))) (.var (i1 + 3)))
            (tuple4 (.var 4) (.var 0) (.var 1) (.var 2))))))) := by
  have hsp : LinScoped 0 split3 :=
    (hasType_scoped (split3_typed boolAffTy symAffTy (.tvar 0) (.tvar 0) : HasType [] [] split3 _)).1
  have hti : LinScoped 0 tapeStepInit := (hasType_scoped (tapeStepInit_typed (.tvar 0) :
    HasType [] [] tapeStepInit _)).1
  have hsd : LinScoped 0 symDupToFn := (hasType_scoped (symDupToFn_typed (.tvar 0) :
    HasType [] [] symDupToFn _)).1
  have h2_split : ∀ (u t : ELLTerm),
      substLin (liftLinSubst (substLin0Env u)) (renLin (· + 2) t) = renLin (· + 1) t := by
    intro u t
    have h1 : (fun x : Nat => x + 2) = (fun x => (x + 1) + 1) := funext fun _ => by omega
    rw [h1, ← renLin_renLin (· + 1) (· + 1), substLin_lift_ren1, substLin0Env_renLin1]
  have h1_split : ∀ (u t : ELLTerm),
      substLin (liftLinSubst (liftLinSubst (substLin0Env u))) (renLin (· + 3) t) = renLin (· + 2) t := by
    intro u t
    have h1 : (fun x : Nat => x + 3) = (fun x => (x + 2) + 1) := funext fun _ => by omega
    have h2 : (fun x : Nat => x + 2) = (fun x => (x + 1) + 1) := funext fun _ => by omega
    rw [h1, ← renLin_renLin (· + 2) (· + 1), substLin_lift_ren1]
    rw [h2, ← renLin_renLin (· + 1) (· + 1), substLin_lift_ren1, substLin0Env_renLin1]
  have hren3 : ∀ t : ELLTerm,
      renLin (· + 1) (renLin (· + 1) (renLin (· + 1) t)) = renLin (· + 3) t := by
    intro t
    rw [renLin_renLin, renLin_renLin]
  unfold unpackTapeAndDup
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env, tuple4]
  simp only [substLin_zero hsp, substLin_zero hti, substLin_zero hsd, renLin]
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env]
  simp only [substLin_zero hsp, substLin_zero hti, substLin_zero hsd, renLin]
  rw [hren3, h1_split]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env]
  simp only [substLin_zero hsp, substLin_zero hti, substLin_zero hsd, renLin]
  rw [h2_split]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env]
  simp only [substLin_zero hsp, substLin_zero hti, substLin_zero hsd, substLin0Env_renLin1]
  have hren3_var : ∀ k : Nat, renLin (· + 1) (renLin (· + 1) (renLin (· + 1) (ELLTerm.var k))) =
      ELLTerm.var (k + 3) := fun _ => rfl
  simp only [hren3_var]
  exact Star.refl _

/-- `unpackTapeAndDup` reduction on an empty tape chain. -/
theorem unpackTapeAndDup_reduces_empty (iB i0 i1 : Nat) :
    ELLSteps (.app (.app (.app (.app unpackTapeAndDup (.lam (.var 0))) (.var iB)) (.var i0)) (.var i1))
      (tuple4 ffAff symBlank (.var iB) (.lam (.var 0))) := by
  have hsd : LinScoped 0 symDupToFn := (hasType_scoped (symDupToFn_typed (.tvar 0) :
    HasType [] [] symDupToFn _)).1
  have hff : LinScoped 0 ffAff := (hasType_scoped (encBoolAff_typed false : HasType [] [] ffAff _)).1
  have hsb : LinScoped 0 symBlank := (hasType_scoped (encSymELL_typed none (Δ := []) (Γ := []))).1
  refine (unpackTapeAndDup_unwrap (.lam (.var 0)) iB i0 i1).trans ?_
  have hid : ELLSteps (.app (.lam (.var 0)) tapeStepInit) tapeStepInit :=
    ellSteps_app_lam (by simp [substLin0, substLin, substLin0Env]; exact Star.refl _)
  refine (ellSteps_appL (ellSteps_appR hid)).trans ?_
  refine (split3_reduces ffAff symBlank (.lam (.var 0)) _).trans ?_
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_zero hsd, renLin, tuple4]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_zero hsd, renLin]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_zero hsd]
  refine (ellSteps_letPairL (symDupToFn_reduces_vars none iB i0 i1)).trans ?_
  refine ellSteps_letPair_pair ?_
  dsimp only [substLin01, substLin, liftLinSubst2, liftLinSubst, substLin01Env, substLin0Env]
  simp only [renLin_zero hff, substLin_zero hff]
  exact Star.refl _

/-- `unpackTapeAndDup` reduction on a non-empty tape chain. -/
theorem unpackTapeAndDup_reduces_nonempty (caps : List Nat) (i0 : Nat) (is : List Nat)
    (s0 : BinaryMachine.Symbol) (tl : List BinaryMachine.Symbol)
    (hmap : (i0 :: is).map (fun i => capToSym (caps[i]?.getD 0)) = s0 :: tl)
    (hlt3 : ∀ k ∈ caps, k < 3) (hlt : ∀ i ∈ i0 :: is, i < caps.length)
    (iB i0_f i1_f : Nat) :
    ELLSteps
      (.app (.app (.app (.app unpackTapeAndDup
          (.lam (applyTermChain ((i0 :: is).map fun i => renLin (· + 1) (renLin (· + 3 * i)
            (match caps[i]?.getD 0 with
            | 0 => .app (.app (.app (fStepLam none) (.var 0)) (.var 1)) (.var 2)
            | 1 => .app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)
            | _ => .app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)))) (.var 0))))
        (.var iB)) (.var i0_f)) (.var i1_f))
      (tuple4 ttAff (encSymELL s0)
        (.var (match s0 with | none => iB | some false => i0_f | some true => i1_f))
        (.lam (applyIdxChain 1 (tapeTailIdxs (i0 :: is) (s0 :: tl)) (.var 0)))) := by
  have hsd : LinScoped 0 symDupToFn := (hasType_scoped (symDupToFn_typed (.tvar 0) :
    HasType [] [] symDupToFn _)).1
  have hfl : ∀ s : BinaryMachine.Symbol, LinScoped 0 (fStepLam s) := fun s =>
    (hasType_scoped (fStepLam_typed s (.tvar 0) : HasType [] [] (fStepLam s) _)).1
  let bodyLam := applyTermChain ((i0 :: is).map fun i => renLin (· + 1) (renLin (· + 3 * i)
    (match caps[i]?.getD 0 with
    | 0 => .app (.app (.app (fStepLam none) (.var 0)) (.var 1)) (.var 2)
    | 1 => .app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)
    | _ => .app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)))) (.var 0)
  have hlam_ren : ELLSteps (.app (.lam bodyLam) tapeStepInit)
      (applyTermChain ((i0 :: is).map fun i =>
        .app (.app (.app (fStepLam (capToSym (caps[i]?.getD 0))) (.var (3 * i)))
          (.var (3 * i + 1))) (.var (3 * i + 2))) tapeStepInit) := by
    refine ellSteps_app_lam ?_
    dsimp only [substLin0, bodyLam]
    induction (i0 :: is) with
    | nil => exact Star.refl _
    | cons j js ih =>
        simp only [List.map_cons, applyTermChain, substLin] at ih ⊢
        have hcell : substLin (substLin0Env tapeStepInit)
            (renLin (· + 1) (renLin (· + 3 * j)
              (match caps[j]?.getD 0 with
              | 0 => .app (.app (.app (fStepLam none) (.var 0)) (.var 1)) (.var 2)
              | 1 => .app (.app (.app (fStepLam (some false)) (.var 0)) (.var 1)) (.var 2)
              | _ => .app (.app (.app (fStepLam (some true)) (.var 0)) (.var 1)) (.var 2)))) =
            .app (.app (.app (fStepLam (capToSym (caps[j]?.getD 0))) (.var (3 * j)))
              (.var (3 * j + 1))) (.var (3 * j + 2)) := by
          have ha0 : 0 + 3 * j + 1 = (3 * j) + 1 := by omega
          have ha1 : 1 + 3 * j + 1 = (3 * j + 1) + 1 := by omega
          have ha2 : 2 + 3 * j + 1 = (3 * j + 2) + 1 := by omega
          match hc : caps[j]?.getD 0 with
          | 0 | 1 | _ + 2 =>
              simp only [capToSym, renLin, substLin, substLin0Env, renLin_zero (hfl _),
                substLin_zero (hfl _), ha0, ha1, ha2]
        rw [hcell]
        exact ellSteps_appR ih
  refine (unpackTapeAndDup_unwrap (.lam bodyLam) iB i0_f i1_f).trans ?_
  have hstep := hlam_ren.trans (applyTermChain_fStep_reduces caps (i0 :: is) (s0 :: tl) hmap hlt3 hlt)
  refine (ellSteps_appL (ellSteps_appR hstep)).trans ?_
  refine (split3_reduces ttAff (encSymELL s0)
    (.lam (applyIdxChain 1 (tapeTailIdxs (i0 :: is) (s0 :: tl)) (.var 0))) _).trans ?_
  have htt : LinScoped 0 ttAff := (hasType_scoped (encBoolAff_typed true : HasType [] [] ttAff _)).1
  have hs0_lin : LinScoped 0 (encSymELL s0) := (hasType_scoped (encSymELL_typed s0 (Δ := []) (Γ := []))).1
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env, renLin, tuple4]
  simp only [substLin_zero hsd]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env, renLin]
  simp only [substLin_zero hsd]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst2, liftLinSubst, substLin0Env, renLin]
  simp only [substLin_zero hsd]
  rw [renLin_zero hs0_lin, substLin_zero hs0_lin]
  refine (ellSteps_letPairL (symDupToFn_reduces_vars s0 iB i0_f i1_f)).trans ?_
  refine ellSteps_letPair_pair ?_
  dsimp only [substLin01, substLin, liftLinSubst2, liftLinSubst, substLin01Env, substLin0Env, renLin]
  simp only [renLin_zero htt, substLin_zero htt]
  have htl_eq : ∀ u v tIdxs,
      substLin (liftLinSubst (substLin01Env u v))
        (renLin (liftRen (· + 1)) (renLin (liftRen (· + 1)) (applyIdxChain 1 tIdxs (.var 0)))) =
      applyIdxChain 1 tIdxs (.var 0) := by
    intro u v tIdxs
    induction tIdxs with
    | nil => rfl
    | cons _ _ ih =>
        simp only [applyIdxChain, renLin, substLin, liftRen, liftLinSubst, substLin01Env, ih]
  rw [htl_eq]
  rcases s0 with _ | (_ | _) <;> exact Star.refl _

/-- Combine unpacked opcode, left/right 4-tuples, head symbol, and head function via `opDispatchELL`. -/
def stepDispatch4 : ELLTerm :=
  .lam (.lam (.lam (.lam (.lam
    (.app (.app split4 (.var 3)) (.lam (.lam (.lam (.lam
      (.app (.app split4 (.var 6)) (.lam (.lam (.lam (.lam
        (appList (.app opDispatchELL (.var 12))
          [.var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
           .var 9, .var 8])))))))))))))))

/-- Typing derivation for `stepDispatch4`. -/
theorem stepDispatch4_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (α : ELLTy) :
    HasType Δ Γ stepDispatch4
      (.lolli (finAffTy 6) (.lolli (unpackedTapeTy α) (.lolli (unpackedTapeTy α)
        (.lolli symAffTy (.lolli (.lolli α α) (tapeOutTy α)))))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let T := ELLTy.lolli α α
  refine .lam (.lam (.lam (.lam (.lam ?_))))
  refine .app (.right (.right (.right (.left (.right .nil)))))
    (.app (ctxSplit_emptyLeft _)
      (split4_typed boolAffTy symAffTy T T (tapeOutTy α)) (.var rfl))
    (.lam (.lam (.lam (.lam ?_))))
  refine .app (.right (.right (.right (.right (.right (.right (.left (.none (.right .nil)))))))))
    (.app (ctxSplit_emptyLeft _)
      (split4_typed boolAffTy symAffTy T T (tapeOutTy α)) (.var rfl))
    (.lam (.lam (.lam (.lam ?_))))
  exact hasType_app_var_at 8 _ rfl (hasType_app_var_at 9 _ rfl
    (hasType_app_var_at 0 _ rfl (hasType_app_var_at 1 _ rfl
      (hasType_app_var_at 2 _ rfl (hasType_app_var_at 3 _ rfl
        (hasType_app_var_at 4 _ rfl (hasType_app_var_at 5 _ rfl
          (hasType_app_var_at 6 _ rfl (hasType_app_var_at 7 _ rfl
            (hasType_app_var_at 12 _ rfl (opDispatchELL_typed α)))))))))))

/-- Apply `stepAssembleFn` to reversed box arguments `[.var 9, ..., .var 0]`. -/
def appRevVars10 (f : ELLTerm) : ELLTerm :=
  ((((((((((f.app (.var 9)).app (.var 8)).app (.var 7)).app (.var 6)).app (.var 5)).app
    (.var 4)).app (.var 3)).app (.var 2)).app (.var 1)).app (.var 0))

/-- Full body transformation inside `stepConfigELL p`: unpacks `cb`, looks up `(q', op)`,
unpacks left and right tapes, dispatches `op`, and reassembles `(q', hd', l', r')`. -/
def stepAssembleFn (p : BinaryMachine.Program) : ELLTerm :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam
    (.app (.app split4 (.var 0)) (.lam (.lam (.lam (.lam
      (.letPair (.app dupSymELL (.var 2))
        (.letPair (.app (.app (lookupTableELL p) (.var 5)) (.var 0))
          (.letPair (.app (.app (.app (.app symDupToFn (.var 3)) (.var 9)) (.var 10)) (.var 11))
            (.app (.app split3
              (.app (.app (.app (.app (.app stepDispatch4 (.var 3))
                (.app (.app (.app (.app unpackTapeAndDup (.var 7)) (.var 14)) (.var 15)) (.var 16)))
                (.app (.app (.app (.app unpackTapeAndDup (.var 6)) (.var 17)) (.var 18)) (.var 19)))
                (.var 0)) (.var 1)))
              (.lam (.lam (.lam (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))

/-- Arrow type of `stepAssembleFn p` over carrier `α`. -/
def stepAssembleFnTy (n : Nat) (α : ELLTy) : ELLTy :=
  let T := ELLTy.lolli α α
  .lolli T (.lolli T (.lolli T
    (.lolli T (.lolli T (.lolli T
      (.lolli T (.lolli T (.lolli T
        (.lolli (configBodyTy n (tapeStepTy α)) (configBodyTy n α))))))))))

/-- Typing derivation for `stepAssembleFn p`. -/
theorem stepAssembleFn_typed (p : BinaryMachine.Program) {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    (α : ELLTy) :
    HasType Δ Γ (stepAssembleFn p) (stepAssembleFnTy (max p.length 1) α) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let n := max p.length 1
  let T := ELLTy.lolli α α
  let TS := tapeStepTy α
  refine .lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam ?_)))))))))
  refine .app (.left (.right (.right (.right (.right (.right (.right (.right (.right (.right .nil))))))))))
    (.app (ctxSplit_emptyLeft _)
      (split4_typed (finAffTy n) symAffTy (.lolli TS TS) (.lolli TS TS) (configBodyTy n α))
      (.var rfl))
    (.lam (.lam (.lam (.lam ?_))))
  refine .letPair
    (.right (.right (.left (.right (.none (.right (.right (.right (.right (.right
      (.right (.right (.right (.right .nil))))))))))))))
    (hasType_app_var_at 2 _ rfl dupSymELL_typed) ?_
  refine .letPair
    (.left (.right (.right (.right (.none (.left (.none (.right (.right (.right
      (.right (.right (.right (.right (.right (.right .nil))))))))))))))))
    (hasType_app_var_at 0 _ rfl (hasType_app_var_at 5 _ rfl (lookupTableELL_typed p))) ?_
  refine .letPair
    (.right (.right (.none (.left (.right (.right (.none (.none (.none
      (.left (.left (.left (.right (.right (.right (.right (.right (.right .nil))))))))))))))))))
    (hasType_app_var_at 11 _ rfl (hasType_app_var_at 10 _ rfl
      (hasType_app_var_at 9 _ rfl (hasType_app_var_at 3 _ rfl (symDupToFn_typed α))))) ?_
  refine .app (ctxSplit_erase_pick' 2 _ rfl)
    (.app (ctxSplit_emptyLeft _)
      (split3_typed symAffTy T T (configBodyTy n α)) ?_)
    (.lam (.lam (.lam ?_)))
  · refine hasType_app_var_at 1 _ rfl (hasType_app_var_at 0 _ rfl ?_)
    refine .app (A := unpackedTapeTy α) (ctxSplit_mask' (fun i => !(i == 6 || 17 <= i)) _ 0) ?_ ?_
    · refine .app (A := unpackedTapeTy α) (ctxSplit_mask' (fun i => !(i == 7 || 14 <= i)) _ 0) ?_ ?_
      · exact hasType_app_var_at 3 _ rfl (stepDispatch4_typed α)
      · exact hasType_app_var_at 16 _ rfl (hasType_app_var_at 15 _ rfl
          (hasType_app_var_at 14 _ rfl (hasType_app_var_at 7 _ rfl (unpackTapeAndDup_typed α))))
    · exact hasType_app_var_at 19 _ rfl (hasType_app_var_at 18 _ rfl
        (hasType_app_var_at 17 _ rfl (hasType_app_var_at 6 _ rfl (unpackTapeAndDup_typed α))))
  · exact tuple4_typed (ctxSplit_pick_erase' 5 _ rfl) (ctxSplit_pick_erase' 2 _ rfl)
      (ctxSplit_pick_erase' 1 _ rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl)

/-- Single-step machine transformer `stepConfigELL p : configELLTy n ⊸ configELLTy n`. -/
def stepConfigELL (p : BinaryMachine.Program) : ELLTerm :=
  .lam (.tlam (.lam (.lam (.lam
    (.letBang (.var 0) (.letBang (.var 1) (.letBang (.var 2)
      (.letBang (.app (.app (.app (.tapp (.var 3))
          (fStepBox none)) (fStepBox (some false))) (fStepBox (some true)))
        (.box [0, 1, 2, 3, 1, 2, 3, 1, 2, 3] (appRevVars10 (stepAssembleFn p)))))))))))

/-- Typing derivation for `stepConfigELL p`. -/
theorem stepConfigELL_typed (p : BinaryMachine.Program) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (stepConfigELL p) (.lolli (configELLTy (max p.length 1)) (configELLTy (max p.length 1))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  let n := max p.length 1
  let T := ELLTy.lolli (.tvar 0) (.tvar 0)
  let TS := tapeStepTy (.tvar 0)
  refine .lam (.tlam (.lam (.lam (.lam ?_))))
  refine .letBang (.left (.right (.right (.right .nil)))) (.var rfl) ?_
  refine .letBang (.none (.left (.right (.right .nil)))) (.var rfl) ?_
  refine .letBang (.none (.none (.left (.right .nil)))) (.var rfl) ?_
  refine .letBang (.none (.none (.none (.left .nil)))) (A := configBodyTy n TS) ?_ ?_
  · have hvar : HasType [T, T, T] [none, none, none, some (renTy (· + 1) (configELLTy n))]
        (.var 3) (configELLTy n) := by
      rw [renTy_configELLTy]; exact .var rfl
    have htapp : HasType [T, T, T] [none, none, none, some (renTy (· + 1) (configELLTy n))]
        (.tapp (.var 3)) (.lolli (.bang (.lolli TS TS)) (.lolli (.bang (.lolli TS TS))
          (.lolli (.bang (.lolli TS TS)) (.bang (configBodyTy n TS))))) := by
      have h := HasType.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (configBodyTy n (.tvar 0))))))
        (B := TS) hvar
      have hcb : substTy (substTy0Env TS) (configBodyTy n (.tvar 0)) = configBodyTy n TS :=
        substTy0_configBodyTy n TS
      simp only [substTy, substTy0] at h
      rw [hcb] at h
      exact h
    exact .app (splitEmptyRight _) (.app (splitEmptyRight _) (.app (splitEmptyRight _) htapp
        (fStepBox_typed (α := .tvar 0) none rfl rfl rfl))
        (fStepBox_typed (α := .tvar 0) (some false) rfl rfl rfl))
      (fStepBox_typed (α := .tvar 0) (some true) rfl rfl rfl)
  · have hct : CaptureTyping [configBodyTy n TS, T, T, T] [0, 1, 2, 3, 1, 2, 3, 1, 2, 3]
        [configBodyTy n TS, T, T, T, T, T, T, T, T, T] :=
      .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
        (.cons rfl (.cons rfl (.cons rfl .nil)))))))))
    refine @HasType.box [configBodyTy n TS, T, T, T] [none, none, none, none]
      [0, 1, 2, 3, 1, 2, 3, 1, 2, 3] [configBodyTy n TS, T, T, T, T, T, T, T, T, T] _ _ hct ?_
    exact hasType_app_var_at 0 _ rfl (hasType_app_var_at 1 _ rfl (hasType_app_var_at 2 _ rfl
      (hasType_app_var_at 3 _ rfl (hasType_app_var_at 4 _ rfl (hasType_app_var_at 5 _ rfl
        (hasType_app_var_at 6 _ rfl (hasType_app_var_at 7 _ rfl (hasType_app_var_at 8 _ rfl
          (hasType_app_var_at 9 _ rfl (stepAssembleFn_typed p (.tvar 0)))))))))))

/-- Iterated lifting of a linear variable substitution across `k` nested linear binders. -/
def liftLinPow : Nat → (Nat → ELLTerm) → (Nat → ELLTerm)
  | 0, σ => σ
  | k + 1, σ => liftLinSubst (liftLinPow k σ)

/-- Iterated lifting of a variable renaming across `k` nested linear binders. -/
def liftVarPow : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, ρ => ρ
  | k + 1, ρ => fun i => match i with | 0 => 0 | j + 1 => liftVarPow k ρ j + 1

private theorem liftVarPow_add (k m : Nat) :
    ∀ i, liftVarPow k (· + m) i = if i < k then i else i + m := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
      intro i
      cases i with
      | zero => simp [liftVarPow]
      | succ j =>
          simp only [liftVarPow, ih j]
          by_cases h : j < k
          · simp [h]
          · simp [h]; omega

private theorem liftVar_eq_liftVarPow (k : Nat) :
    liftRen (liftVarPow k (· + 1)) = liftVarPow (k + 1) (· + 1) := by
  funext i
  cases i <;> rfl

private theorem liftRen2_eq (ρ : Nat → Nat) :
    liftRen2 ρ = liftRen (liftRen ρ) := by
  funext i
  rcases i with _ | _ | j <;> rfl

private theorem liftLinSubst2_eq (σ : Nat → ELLTerm) :
    liftLinSubst2 σ = liftLinSubst (liftLinSubst σ) := by
  funext i
  rcases i with _ | _ | j <;> simp [liftLinSubst2, liftLinSubst, renLin]

private theorem shiftBangLinSubst_substLin0Env (u : ELLTerm) :
    shiftBangLinSubst (substLin0Env u) = substLin0Env (renBang (· + 1) u) := by
  funext i
  cases i <;> rfl

private theorem renBang_renLin (ρb ρl : Nat → Nat) (t : ELLTerm) :
    renBang ρb (renLin ρl t) = renLin ρl (renBang ρb t) := by
  induction t generalizing ρb ρl with
  | var _ => rfl
  | lam _ ih => exact congrArg ELLTerm.lam (ih ρb (liftRen ρl))
  | app _ _ ih1 ih2 => exact congrArg₂ ELLTerm.app (ih1 ρb ρl) (ih2 ρb ρl)
  | tlam _ ih => exact congrArg ELLTerm.tlam (ih ρb ρl)
  | tapp _ ih => exact congrArg ELLTerm.tapp (ih ρb ρl)
  | unit => rfl
  | letUnit _ _ ih1 ih2 => exact congrArg₂ ELLTerm.letUnit (ih1 ρb ρl) (ih2 ρb ρl)
  | pair _ _ ih1 ih2 => exact congrArg₂ ELLTerm.pair (ih1 ρb ρl) (ih2 ρb ρl)
  | letPair _ _ ih1 ih2 => exact congrArg₂ ELLTerm.letPair (ih1 ρb ρl) (ih2 ρb (liftRen2 ρl))
  | box _ _ => rfl
  | letBang _ _ ih1 ih2 => exact congrArg₂ ELLTerm.letBang (ih1 ρb ρl) (ih2 (liftRen ρb) ρl)

private theorem shiftBangLinSubst_liftLinSubst (σ : Nat → ELLTerm) :
    shiftBangLinSubst (liftLinSubst σ) = liftLinSubst (shiftBangLinSubst σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
      simp only [shiftBangLinSubst, liftLinSubst]
      exact renBang_renLin (· + 1) (· + 1) (σ j)

private theorem shiftBangLinSubst_liftLinPow (k : Nat) (σ : Nat → ELLTerm) :
    shiftBangLinSubst (liftLinPow k σ) = liftLinPow k (shiftBangLinSubst σ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [liftLinPow, shiftBangLinSubst_liftLinSubst, ih]

private theorem liftLinPow_substLin0Env_lt (k : Nat) (u : ELLTerm) :
    ∀ i, i < k → liftLinPow k (substLin0Env u) i = .var i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
          simp only [liftLinPow, liftLinSubst, ih j (by omega), renLin]

private theorem liftLinPow_substLin0Env_ge (k : Nat) (u : ELLTerm) :
    ∀ i, k ≤ i → liftLinPow k (substLin0Env u) (i + 1) = .var i := by
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
      intro i hi
      cases i with
      | zero => omega
      | succ j =>
          simp only [liftLinPow, liftLinSubst, ih j (by omega), renLin]

/-- Substituting `u` above `k` inner linear binders cancels `liftVarPow k (· + 1)`. -/
theorem substLin_liftPow_ren_add (k : Nat) (u t : ELLTerm) :
    substLin (liftLinPow k (substLin0Env u)) (renLin (liftVarPow k (· + 1)) t) = t := by
  induction t generalizing k u with
  | var i =>
      rw [renLin, liftVarPow_add]
      by_cases h : i < k
      · simp only [h, ↓reduceIte, substLin]
        exact liftLinPow_substLin0Env_lt k u i h
      · simp only [h, ↓reduceIte, substLin]
        exact liftLinPow_substLin0Env_ge k u i (Nat.le_of_not_lt h)
  | lam body ih =>
      simp only [renLin, substLin]
      rw [liftVar_eq_liftVarPow]
      exact congrArg ELLTerm.lam (ih (k + 1) u)
  | app fn arg ih1 ih2 =>
      simp only [renLin, substLin, ih1 k u, ih2 k u]
  | tlam body ih =>
      simp only [renLin, substLin, ih k u]
  | tapp fn ih =>
      simp only [renLin, substLin, ih k u]
  | unit => rfl
  | letUnit e body ih1 ih2 =>
      simp only [renLin, substLin, ih1 k u, ih2 k u]
  | pair a b ih1 ih2 =>
      simp only [renLin, substLin, ih1 k u, ih2 k u]
  | letPair e body ih1 ih2 =>
      simp only [renLin, substLin]
      rw [liftRen2_eq, liftVar_eq_liftVarPow, liftVar_eq_liftVarPow, liftLinSubst2_eq]
      exact congrArg₂ ELLTerm.letPair (ih1 k u) (ih2 (k + 2) u)
  | box caps body =>
      simp only [renLin, substLin]
  | letBang e body ih1 ih2 =>
      simp only [renLin, substLin]
      rw [shiftBangLinSubst_liftLinPow, shiftBangLinSubst_substLin0Env]
      exact congrArg₂ ELLTerm.letBang (ih1 k u) (ih2 k (renBang (· + 1) u))

/-- Extended tail linear-variable capture indices prepending the head symbol at `idxBase`. -/
def optTailIdxs (idxs : List Nat) (syms : List BinaryMachine.Symbol) (idxBase : Nat) : List Nat :=
  match syms with
  | [] => []
  | s :: _ => (idxBase + symCap s) :: tapeTailIdxs idxs syms

private theorem symCap_lt_three (s : BinaryMachine.Symbol) : symCap s < 3 := by
  rcases s with _ | b <;> [decide; cases b <;> decide]

/-- Every index in `optTailIdxs idxs syms (3 * n)` is strictly below `3 * n + 3`. -/
theorem optTailIdxs_mem {idxs : List Nat} {syms : List BinaryMachine.Symbol}
    {n k : Nat} (hidxs : ∀ i ∈ idxs, i < n)
    (hk : k ∈ optTailIdxs idxs syms (3 * n)) : k < 3 * n + 3 := by
  cases syms with
  | nil => simp [optTailIdxs] at hk
  | cons s tl =>
      simp only [optTailIdxs, List.mem_cons] at hk
      rcases hk with rfl | htl
      · have := symCap_lt_three s; omega
      · obtain ⟨i, hi, c, hc, rfl⟩ := tapeTailIdxs_mem idxs (s :: tl) htl
        have := hidxs i hi
        omega

/-- `optTailIdxs idxs syms (3 * n)` has no duplicate indices when `idxs` has none below `n`. -/
theorem optTailIdxs_nodup {idxs : List Nat} {syms : List BinaryMachine.Symbol}
    {n : Nat} (hnodup : idxs.Nodup) (hidxs : ∀ i ∈ idxs, i < n) :
    (optTailIdxs idxs syms (3 * n)).Nodup := by
  cases syms with
  | nil => simp [optTailIdxs]
  | cons s tl =>
      simp only [optTailIdxs, List.nodup_cons]
      refine ⟨fun hmem => ?_, tapeTailIdxs_nodup idxs (s :: tl) hnodup⟩
      obtain ⟨i, hi, c, hc, heq⟩ := tapeTailIdxs_mem idxs (s :: tl) hmem
      have := hidxs i hi
      omega

private theorem substLin_linScoped_zero {t : ELLTerm} (ht : LinScoped 0 t)
    (σ : Nat → ELLTerm) : substLin σ t = t :=
  substLin_zero ht σ

private theorem substLin_liftPow_ren_add_ge (k m : Nat) (u t : ELLTerm) :
    substLin (liftLinPow k (substLin0Env u)) (renLin (· + (k + m + 1)) t) =
      renLin (· + (k + m)) t := by
  have hren : renLin (· + (k + m + 1)) t =
      renLin (liftVarPow k (· + 1)) (renLin (· + (k + m)) t) := by
    rw [renLin_renLin]
    congr 1
    funext i
    rw [liftVarPow_add]
    have hnot : ¬ (i + (k + m) < k) := by omega
    simp [hnot]
    omega
  rw [hren]
  exact substLin_liftPow_ren_add k u (renLin (· + (k + m)) t)

private theorem ctxSplit_length {Γ Γ1 Γ2 : List (Option ELLTy)} (h : CtxSplit Γ Γ1 Γ2) :
    Γ.length = Γ1.length ∧ Γ.length = Γ2.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | none _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩
  | left _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩
  | right _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-- Every well-typed term is linearly scoped at the length of its linear context. -/
theorem hasType_linScoped {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) : LinScoped Γ.length t := by
  induction h with
  | var hget =>
      rename_i Γ0 i A0
      by_contra hnot
      have hnone : Γ0[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hnot)
      rw [hnone] at hget
      cases hget
  | lam _ ih => exact ih
  | app hsp _ _ ih1 ih2 =>
      have hl := ctxSplit_length hsp
      exact ⟨hl.1 ▸ ih1, hl.2 ▸ ih2⟩
  | tlam _ ih => simpa only [LinScoped, List.length_map] using ih
  | tapp _ ih => simpa only [LinScoped] using ih
  | unit => trivial
  | letUnit hsp _ _ ih1 ih2 =>
      have hl := ctxSplit_length hsp
      exact ⟨hl.1 ▸ ih1, hl.2 ▸ ih2⟩
  | pair hsp _ _ ih1 ih2 =>
      have hl := ctxSplit_length hsp
      exact ⟨hl.1 ▸ ih1, hl.2 ▸ ih2⟩
  | letPair hsp _ _ ih1 ih2 =>
      have hl := ctxSplit_length hsp
      exact ⟨hl.1 ▸ ih1, hl.2 ▸ ih2⟩
  | box _ _ _ => trivial
  | letBang hsp _ _ ih1 ih2 =>
      have hl := ctxSplit_length hsp
      exact ⟨hl.1 ▸ ih1, by simpa only [LinScoped, List.length_cons, hl.2] using ih2⟩



/-- Congruence of `ELLSteps` under `letPair` right body. -/
theorem ellSteps_letPairR {e a b : ELLTerm} (h : ELLSteps a b) :
    ELLSteps (.letPair e a) (.letPair e b) := by
  induction h with
  | refl _ => exact .refl _
  | head h1 _ ih =>
      refine .head ?_ ih
      cases h1 with
      | beta hb => exact .beta (.letPairR hb)
      | comm hc => exact .comm (.letPairR hc)

private theorem consOptLam_empty (f tl : ELLTerm) :
    ELLSteps (((consOptLam.app ffAff).app f).app tl) (.lam (.var 0)) := by
  unfold consOptLam consOptFalse
  refine .trans (.head (.beta (.appL (.appL (.betaLam _ _))))
    (.head (.beta (.appL (.betaLam _ _))) (.head (.beta (.betaLam _ _)) (.refl _)))) ?_
  simp only [substLin, boolCases, liftLinSubst, substLin0Env, renLin]
  refine .trans (ellSteps_appL (ellSteps_appL (boolCases_reduces_any false _ _))) ?_
  simp only [substLin, liftLinSubst, substLin0Env]
  refine .trans (.head (.beta (.appL (.betaLam _ _))) (.head (.beta (.betaLam _ _)) (.refl _))) ?_
  simp only [substLin, liftLinSubst]
  exact .refl _

private theorem consOptLam_nonempty (f tl : ELLTerm) :
    ELLSteps (((consOptLam.app ttAff).app f).app tl)
      (.lam (.app (renLin (· + 1) f) (.app (renLin (· + 1) tl) (.var 0)))) := by
  unfold consOptLam consOptTrue
  refine .trans (.head (.beta (.appL (.appL (.betaLam _ _))))
    (.head (.beta (.appL (.betaLam _ _))) (.head (.beta (.betaLam _ _)) (.refl _)))) ?_
  simp only [substLin, boolCases, liftLinSubst, substLin0Env, renLin]
  refine .trans (ellSteps_appL (ellSteps_appL (boolCases_reduces_any true _ _))) ?_
  simp only [substLin, liftLinSubst, substLin0Env, renLin]
  refine .trans (.head (.beta (.appL (.betaLam _ _))) (.head (.beta (.betaLam _ _)) (.refl _))) ?_
  simp only [substLin0, substLin, liftLinSubst, substLin0Env]
  rw [substLin0Env_renLin1, renLin_renLin]
  have h1 : (fun i => (· + 1) ((· + 1) i)) = (· + 2) := by
    funext i; dsimp only
  rw [h1]
  have h2 := substLin_liftPow_ren_add_ge 1 0 tl f
  simp only [Nat.add_zero] at h2
  change ELLSteps (.lam (.app (substLin (liftLinPow 1 (substLin0Env tl)) (renLin (· + 2) f))
    (.app (renLin (· + 1) tl) (.var 0)))) _
  rw [h2]
  exact .refl _

private theorem applyIdxChain_substLin0_var0 (idxs : List Nat) :
    substLin (substLin0Env (.var 0)) (applyIdxChain 2 idxs (.var 0)) =
      applyIdxChain 1 idxs (.var 0) := by
  induction idxs with
  | nil => rfl
  | cons i is ih =>
      simp only [applyIdxChain, substLin, substLin0Env]
      exact congrArg (ELLTerm.app (.var (i + 1))) ih

/-- Applying `consOptLam` to the unpacked head and tail reconstructs `optTailIdxs`. -/
theorem consOptLam_of_optTailIdxs (idxs : List Nat) (syms : List BinaryMachine.Symbol)
    (idxBase : Nat) (fDummy : ELLTerm) :
    let neTerm := if syms.isEmpty then ffAff else ttAff
    let topFn := match syms with | [] => fDummy | s :: _ => .var (idxBase + symCap s)
    let tailTerm := (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0)).lam
    ELLSteps (((consOptLam.app neTerm).app topFn).app tailTerm)
      (applyIdxChain 1 (optTailIdxs idxs syms idxBase) (.var 0)).lam := by
  cases syms with
  | nil =>
      exact consOptLam_empty fDummy _
  | cons s tl =>
      refine .trans (consOptLam_nonempty (.var (idxBase + symCap s)) _) ?_
      refine ellSteps_lam (ellSteps_appR ?_)
      have hren : renLin (· + 1) (applyIdxChain 1 (tapeTailIdxs idxs (s :: tl)) (.var 0)).lam =
          (applyIdxChain 2 (tapeTailIdxs idxs (s :: tl)) (.var 0)).lam := by
        simp only [renLin]
        congr 1
        refine renLin_applyIdxChain (liftRen (· + 1)) rfl 1 2 (fun i => rfl) _
      rw [hren]
      refine .head (.beta (.betaLam _ _)) ?_
      change ELLSteps (substLin (substLin0Env (.var 0))
        (applyIdxChain 2 (tapeTailIdxs idxs (s :: tl)) (.var 0))) _
      rw [applyIdxChain_substLin0_var0]
      exact .refl _

private theorem caps_flatMap_getElem? (caps : List Nat) (i : Nat) (hi : i < caps.length) :
    ∀ c, c < 3 →
      let xs := caps.flatMap (fun _ => [0, 1, 2]) ++ [0, 1, 2, 0, 1, 2, 0, 1, 2]
      xs[3 * i + c]? = some c := by
  induction caps generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      intro c hc
      cases i with
      | zero =>
          simp only [List.flatMap_cons, List.cons_append, Nat.mul_zero, Nat.zero_add]
          rcases c with _ | _ | _ | c' <;> first | rfl | omega
      | succ j =>
          simp only [List.flatMap_cons, List.cons_append]
          have hj : j < xs.length := by simp at hi; omega
          have hpos : 3 * (j + 1) + c = (3 * j + c) + 3 := by omega
          rw [hpos]
          exact ih j hj c hc

private theorem caps_flatMap_len (caps : List Nat) :
    (caps.flatMap (fun _ => [0, 1, 2])).length = 3 * caps.length := by
  induction caps with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega

private theorem caps_flatMap_tail_getElem? (caps : List Nat) (k : Nat) :
    let xs := caps.flatMap (fun _ => [0, 1, 2]) ++ [0, 1, 2, 0, 1, 2, 0, 1, 2]
    xs[3 * caps.length + k]? = [0, 1, 2, 0, 1, 2, 0, 1, 2][k]? := by
  intro xs
  dsimp only [xs]
  rw [← caps_flatMap_len caps, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

/-- Looking up `tapeTailIdxs idxs syms` in `caps'` recovers `syms.tail`. -/
theorem tapeTailIdxs_map {caps idxs : List Nat} {syms : List BinaryMachine.Symbol}
    (hmap : List.map (fun i => capToSym (caps[i]?.getD 0)) idxs = syms)
    (hidxs : ∀ i ∈ idxs, i < caps.length) :
    let caps' := caps.flatMap (fun _ => [0, 1, 2]) ++ [0, 1, 2, 0, 1, 2, 0, 1, 2]
    List.map (fun i => capToSym (caps'[i]?.getD 0)) (tapeTailIdxs idxs syms) = syms.tail := by
  induction idxs generalizing syms with
  | nil =>
      subst hmap
      rfl
  | cons i0 is ih =>
      cases syms with
      | nil => simp at hmap
      | cons s0 tl =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          cases is with
          | nil =>
              have htl : tl = [] := hmap.2.symm
              subst htl
              rfl
          | cons i1 is' =>
              cases tl with
              | nil => simp at hmap
              | cons s1 ss =>
                  intro caps'
                  unfold tapeTailIdxs
                  simp only [List.map_cons, List.tail_cons]
                  have hmap2 : List.map (fun i => capToSym (caps[i]?.getD 0)) (i1 :: is') = s1 :: ss := hmap.2
                  have hi0 : i0 < caps.length := hidxs i0 (by simp)
                  have hget := caps_flatMap_getElem? caps i0 hi0 (symCap s1) (symCap_lt_three s1)
                  change caps'[3 * i0 + symCap s1]? = some (symCap s1) at hget
                  have hhd : capToSym (caps'[3 * i0 + symCap s1]?.getD 0) = s1 := by
                    rw [hget]
                    exact capToSym_symCap s1
                  refine congrArg₂ List.cons hhd ?_
                  exact ih hmap2 (fun k hk => hidxs k (List.mem_cons_of_mem _ hk))

/-- Extending `caps` by `[0, 1, 2]` per element plus 9 trailing `[0, 1, 2]` slots preserves symbol lookup. -/
theorem optTailIdxs_map {caps idxs : List Nat} {syms : List BinaryMachine.Symbol}
    (hmap : List.map (fun i => capToSym (caps[i]?.getD 0)) idxs = syms)
    (hidxs : ∀ i ∈ idxs, i < caps.length) :
    let caps' := caps.flatMap (fun _ => [0, 1, 2]) ++ [0, 1, 2, 0, 1, 2, 0, 1, 2]
    List.map (fun i => capToSym (caps'[i]?.getD 0))
      (optTailIdxs idxs syms (3 * caps.length)) = syms := by
  cases syms with
  | nil => simp [optTailIdxs]
  | cons s tl =>
      intro caps'
      simp only [optTailIdxs, List.map_cons]
      have hhd : capToSym (caps'[3 * caps.length + symCap s]?.getD 0) = s := by
        have hget := caps_flatMap_tail_getElem? caps (symCap s)
        change caps'[3 * caps.length + symCap s]? = _ at hget
        rw [hget]
        rcases s with _ | b <;> [rfl; cases b <;> rfl]
      exact congrArg₂ List.cons hhd (tapeTailIdxs_map hmap hidxs)

private theorem renLin_add_zero (t : ELLTerm) : renLin (· + 0) t = t := by
  induction t with
  | var _ => rfl
  | lam _ ih =>
      simp only [renLin]
      congr 1
      have h : liftRen (· + 0) = (· + 0) := by funext i; cases i <;> rfl
      rw [h, ih]
  | app _ _ ih1 ih2 => simp only [renLin, ih1, ih2]
  | tlam _ ih => simp only [renLin, ih]
  | tapp _ ih => simp only [renLin, ih]
  | unit => rfl
  | letUnit _ _ ih1 ih2 => simp only [renLin, ih1, ih2]
  | pair _ _ ih1 ih2 => simp only [renLin, ih1, ih2]
  | letPair _ _ ih1 ih2 =>
      simp only [renLin]
      refine congrArg₂ ELLTerm.letPair ih1 ?_
      have h : liftRen2 (· + 0) = (· + 0) := by funext i; rcases i with _ | _ | j <;> rfl
      rw [h, ih2]
  | box _ _ => rfl
  | letBang _ _ ih1 ih2 => simp only [renLin, ih1, ih2]

private theorem liftLinPow_substLin0Env_at (k : Nat) (u : ELLTerm) :
    liftLinPow k (substLin0Env u) k = renLin (· + k) u := by
  induction k with
  | zero =>
      simp only [liftLinPow, substLin0Env]
      exact (renLin_add_zero u).symm
  | succ k ih =>
      simp only [liftLinPow, liftLinSubst, ih, renLin_renLin]
      congr 1

private theorem liftLinPow_substLin0Env_eval (k i : Nat) (u : ELLTerm) :
    liftLinPow k (substLin0Env u) i =
      if i < k then .var i else if i = k then renLin (· + k) u else .var (i - 1) := by
  split_ifs with hlt heq
  · exact liftLinPow_substLin0Env_lt k u i hlt
  · subst heq; exact liftLinPow_substLin0Env_at i u
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact liftLinPow_substLin0Env_ge k u j (by omega)

private theorem substLin_var_eq (σ : Nat → ELLTerm) (i : Nat) :
    substLin σ (.var i) = σ i := rfl

private theorem substLin_app_eq (σ : Nat → ELLTerm) (a b : ELLTerm) :
    substLin σ (.app a b) = .app (substLin σ a) (substLin σ b) := rfl

private theorem substLin_pair_eq (σ : Nat → ELLTerm) (a b : ELLTerm) :
    substLin σ (.pair a b) = .pair (substLin σ a) (substLin σ b) := rfl

private theorem substLin_lam_substLin0Env (u b : ELLTerm) :
    substLin (substLin0Env u) (.lam b) =
      .lam (substLin (liftLinPow 1 (substLin0Env u)) b) := rfl

private theorem substLin_letPair_substLin0Env (u e b : ELLTerm) :
    substLin (substLin0Env u) (.letPair e b) =
      .letPair (substLin (substLin0Env u) e)
        (substLin (liftLinPow 2 (substLin0Env u)) b) := by
  simp only [substLin, liftLinSubst2_eq]
  rfl

private theorem substLin_lam_substLin01Env (u v b : ELLTerm) :
    substLin (substLin01Env u v) (.lam b) =
      .lam (substLin (liftLinPow 1 (substLin01Env u v)) b) := rfl

private theorem substLin_letPair_substLin01Env (u v e b : ELLTerm) :
    substLin (substLin01Env u v) (.letPair e b) =
      .letPair (substLin (substLin01Env u v) e)
        (substLin (liftLinPow 2 (substLin01Env u v)) b) := by
  simp only [substLin, liftLinSubst2_eq]
  rfl

private theorem substLin_lam_liftPow (k : Nat) (σ : Nat → ELLTerm) (b : ELLTerm) :
    substLin (liftLinPow k σ) (.lam b) = .lam (substLin (liftLinPow (k + 1) σ) b) := rfl

private theorem substLin_letPair_liftPow (k : Nat) (σ : Nat → ELLTerm) (e b : ELLTerm) :
    substLin (liftLinPow k σ) (.letPair e b) =
      .letPair (substLin (liftLinPow k σ) e) (substLin (liftLinPow (k + 2) σ) b) := by
  simp only [substLin, liftLinSubst2_eq]
  rfl

private theorem ellSteps_lam4 (body a3 a2 a1 a0 : ELLTerm) :
    ELLSteps ((((body.lam.lam.lam.lam.app a3).app a2).app a1).app a0)
      (substLin (substLin0Env a0)
        (substLin (liftLinPow 1 (substLin0Env a1))
          (substLin (liftLinPow 2 (substLin0Env a2))
            (substLin (liftLinPow 3 (substLin0Env a3)) body)))) := by
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _))))) ?_
  simp only [substLin0]
  refine .trans (ellSteps_appL (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _)))) ?_
  simp only [substLin0, substLin]
  refine .trans (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _))) ?_
  simp only [substLin0, substLin]
  refine .head (.beta (.betaLam _ _)) ?_
  simp only [substLin0, liftLinPow]
  exact .refl _

private theorem ellSteps_lam5 (body a4 a3 a2 a1 a0 : ELLTerm) :
    ELLSteps (((((body.lam.lam.lam.lam.lam.app a4).app a3).app a2).app a1).app a0)
      (substLin (substLin0Env a0)
        (substLin (liftLinPow 1 (substLin0Env a1))
          (substLin (liftLinPow 2 (substLin0Env a2))
            (substLin (liftLinPow 3 (substLin0Env a3))
              (substLin (liftLinPow 4 (substLin0Env a4)) body))))) := by
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (.head (.beta (.betaLam _ _)) (.refl _)))))) ?_
  simp only [substLin0]
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _))))) ?_
  simp only [substLin0, substLin]
  refine .trans (ellSteps_appL (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _)))) ?_
  simp only [substLin0, substLin]
  refine .trans (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _))) ?_
  simp only [substLin0, substLin]
  refine .head (.beta (.betaLam _ _)) ?_
  simp only [substLin0, liftLinPow]
  exact .refl _

private theorem renLin_linScoped_zero {t : ELLTerm} (ht : LinScoped 0 t)
    (ρ : Nat → Nat) : renLin ρ t = t :=
  renLin_zero ht ρ

private theorem split4_linScoped : LinScoped 0 split4 :=
  hasType_linScoped (split4_typed (Δ := []) (Γ := []) .one .one .one .one .one)

private theorem split3_linScoped : LinScoped 0 split3 :=
  hasType_linScoped (split3_typed (Δ := []) (Γ := []) .one .one .one .one)

private theorem dupSymELL_linScoped : LinScoped 0 dupSymELL :=
  hasType_linScoped (dupSymELL_typed (Δ := []) (Γ := []))

private theorem opDispatchELL_linScoped : LinScoped 0 opDispatchELL :=
  hasType_linScoped (opDispatchELL_typed (Δ := []) (Γ := []) .one)

private theorem finAff_linScoped {n i : Nat} (hi : i < n) : LinScoped 0 (finAff n i) :=
  hasType_linScoped (finAff_typed hi (Δ := []) (Γ := []))

private theorem encSymELL_linScoped (s : BinaryMachine.Symbol) : LinScoped 0 (encSymELL s) :=
  hasType_linScoped (encSymELL_typed s (Δ := []) (Γ := []))

private theorem lookupTableELL_linScoped (p : BinaryMachine.Program) :
    LinScoped 0 (lookupTableELL p) :=
  hasType_linScoped (lookupTableELL_typed p (Δ := []) (Γ := []))

private theorem symDupToFn_linScoped : LinScoped 0 symDupToFn :=
  hasType_linScoped (symDupToFn_typed (Δ := []) (Γ := []) .one)

private theorem unpackTapeAndDup_linScoped : LinScoped 0 unpackTapeAndDup :=
  hasType_linScoped (unpackTapeAndDup_typed (Δ := []) (Γ := []) .one)

private theorem stepDispatch4_linScoped : LinScoped 0 stepDispatch4 :=
  hasType_linScoped (stepDispatch4_typed (Δ := []) (Γ := []) .one)

private theorem stepAssembleFn_linScoped (p : BinaryMachine.Program) :
    LinScoped 0 (stepAssembleFn p) :=
  hasType_linScoped (stepAssembleFn_typed p (Δ := []) (Γ := []) .one)

private theorem stepDispatch4_subst_helper (op : Nat) (hop : op < 6)
    (lUnp rUnp hd hdFn : ELLTerm) (hhd : LinScoped 0 hd) :
    let act := finAff 6 op
    substLin (substLin0Env hdFn)
      (substLin (liftLinPow 1 (substLin0Env hd))
        (substLin (liftLinPow 2 (substLin0Env rUnp))
          (substLin (liftLinPow 3 (substLin0Env lUnp))
            (substLin (liftLinPow 4 (substLin0Env act))
              ((split4.app (.var 3)).app
                ((split4.app (.var 6)).app
                  (appList (opDispatchELL.app (.var 12))
                    [.var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
                      .var 9, .var 8]).lam.lam.lam.lam).lam.lam.lam.lam))))) =
      ((split4.app lUnp).app
        ((split4.app (renLin (· + 4) rUnp)).app
          (appList (opDispatchELL.app act)
            [.var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
              hd, renLin (· + 8) hdFn]).lam.lam.lam.lam).lam.lam.lam.lam) := by
  intro act
  have hact : LinScoped 0 act := finAff_linScoped hop
  have hlUnp_id :
      substLin (substLin0Env hdFn) (substLin (liftLinPow 1 (substLin0Env hd))
        (substLin (liftLinPow 2 (substLin0Env rUnp)) (renLin (· + 3) lUnp))) = lUnp := by
    have h1 := substLin_liftPow_ren_add_ge 2 0 rUnp lUnp
    have h2 := substLin_liftPow_ren_add_ge 1 0 hd lUnp
    have h3 : substLin (substLin0Env hdFn) (renLin (· + 1) lUnp) = lUnp := substLin0Env_renLin1 _ _
    simp only [Nat.add_zero] at h1 h2
    rw [h1, h2, h3]
  have hrUnp_id :
      substLin (liftLinPow 4 (substLin0Env hdFn))
        (substLin (liftLinPow 5 (substLin0Env hd))
          (renLin (· + 6) rUnp)) = renLin (· + 4) rUnp := by
    have h1 := substLin_liftPow_ren_add_ge 5 0 hd rUnp
    have h2 := substLin_liftPow_ren_add_ge 4 0 hdFn rUnp
    simp only [Nat.add_zero] at h1 h2
    rw [h1, h2]
  simp only [appList, substLin_app_eq, substLin_var_eq, substLin_lam_substLin0Env, substLin_lam_liftPow,
    substLin_linScoped_zero split4_linScoped, substLin_linScoped_zero opDispatchELL_linScoped,
    Nat.reduceAdd, liftLinPow_substLin0Env_eval, Nat.reduceLT, eq_self, ↓reduceIte]
  simp only [renLin_linScoped_zero hact, substLin_linScoped_zero hact,
    renLin_linScoped_zero hhd, substLin_linScoped_zero hhd]
  rw [hlUnp_id, hrUnp_id]

private theorem substLin4_ren_add (m : Nat) (a b c d t : ELLTerm) :
    substLin (liftLinPow m (substLin0Env d))
      (substLin (liftLinPow (m + 1) (substLin0Env c))
        (substLin (liftLinPow (m + 2) (substLin0Env b))
          (substLin (liftLinPow (m + 3) (substLin0Env a))
            (renLin (· + (m + 4)) t)))) = renLin (· + m) t := by
  have h1 := substLin_liftPow_ren_add_ge (m + 3) 0 a t
  have h2 := substLin_liftPow_ren_add_ge (m + 2) 0 b t
  have h3 := substLin_liftPow_ren_add_ge (m + 1) 0 c t
  have h4 := substLin_liftPow_ren_add_ge m 0 d t
  simp only [Nat.add_zero] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private theorem stepDispatch4_split_lUnp (act lNE lTop lTopFn lTail rUnp hd hdFn : ELLTerm)
    (hact : LinScoped 0 act) (hhd : LinScoped 0 hd)
    (hlNE : LinScoped 0 lNE) (hlTop : LinScoped 0 lTop) :
    let body4 :=
      ((split4.app (renLin (· + 4) rUnp)).app
        (appList (opDispatchELL.app act)
          [.var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
            hd, renLin (· + 8) hdFn]).lam.lam.lam.lam)
    ELLSteps ((split4.app (tuple4 lNE lTop lTopFn lTail)).app body4.lam.lam.lam.lam)
      ((split4.app rUnp).app
        (appList (opDispatchELL.app act)
          [lNE, lTop, renLin (· + 4) lTopFn, renLin (· + 4) lTail,
            .var 3, .var 2, .var 1, .var 0, hd, renLin (· + 4) hdFn]).lam.lam.lam.lam) := by
  intro body4
  refine .trans (split4_reduces lNE lTop lTopFn lTail body4.lam.lam.lam.lam) ?_
  refine .trans (ellSteps_lam4 body4 lNE lTop lTopFn lTail) ?_
  dsimp only [body4]
  simp only [appList, substLin_app_eq, substLin_var_eq, substLin_lam_substLin0Env, substLin_lam_liftPow,
    substLin_linScoped_zero split4_linScoped, substLin_linScoped_zero opDispatchELL_linScoped,
    substLin_linScoped_zero hact, substLin_linScoped_zero hhd, Nat.reduceAdd,
    liftLinPow_substLin0Env_eval, Nat.reduceLT, eq_self, ↓reduceIte]
  simp only [substLin_linScoped_zero hlNE, renLin_linScoped_zero hlNE,
    substLin_linScoped_zero hlTop, renLin_linScoped_zero hlTop]
  have hr := substLin4_ren_add 0 lNE lTop lTopFn lTail rUnp
  have hh := substLin4_ren_add 4 lNE lTop lTopFn lTail hdFn
  have htf := substLin_liftPow_ren_add_ge 4 0 lTail lTopFn
  simp only [Nat.zero_add] at hr
  simp only [Nat.reduceAdd] at hh
  simp only [Nat.add_zero] at htf
  rw [renLin_add_zero] at hr
  change substLin (substLin0Env lTail) (substLin (liftLinPow 1 (substLin0Env lTopFn))
    (substLin (liftLinPow 2 (substLin0Env lTop))
      (substLin (liftLinPow 3 (substLin0Env lNE)) (renLin (· + 4) rUnp)))) = rUnp at hr
  change substLin (liftLinPow 4 (substLin0Env lTail)) (substLin (liftLinPow 5 (substLin0Env lTopFn))
    (substLin (liftLinPow 6 (substLin0Env lTop))
      (substLin (liftLinPow 7 (substLin0Env lNE)) (renLin (· + 8) hdFn)))) =
        renLin (· + 4) hdFn at hh
  rw [hr, hh, htf]
  exact .refl _

private theorem stepDispatch4_split_rUnp
    (act lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn : ELLTerm)
    (hact : LinScoped 0 act) (hhd : LinScoped 0 hd)
    (hlNE : LinScoped 0 lNE) (hlTop : LinScoped 0 lTop)
    (hrNE : LinScoped 0 rNE) (hrTop : LinScoped 0 rTop) :
    let body4 :=
      (appList (opDispatchELL.app act)
        [lNE, lTop, renLin (· + 4) lTopFn, renLin (· + 4) lTail,
          .var 3, .var 2, .var 1, .var 0, hd, renLin (· + 4) hdFn])
    ELLSteps ((split4.app (tuple4 rNE rTop rTopFn rTail)).app body4.lam.lam.lam.lam)
      (appList (opDispatchELL.app act)
        [lNE, lTop, lTopFn, lTail, rNE, rTop, rTopFn, rTail, hd, hdFn]) := by
  intro body4
  refine .trans (split4_reduces rNE rTop rTopFn rTail body4.lam.lam.lam.lam) ?_
  refine .trans (ellSteps_lam4 body4 rNE rTop rTopFn rTail) ?_
  dsimp only [body4]
  have hr0 : substLin0Env rTail 0 = rTail := rfl
  simp only [appList, substLin_app_eq, substLin_var_eq, hr0,
    substLin_linScoped_zero opDispatchELL_linScoped,
    substLin_linScoped_zero hact, substLin_linScoped_zero hhd,
    substLin_linScoped_zero hlNE, substLin_linScoped_zero hlTop,
    liftLinPow_substLin0Env_eval, Nat.reduceLT, eq_self, ↓reduceIte]
  simp only [substLin_linScoped_zero hrNE, renLin_linScoped_zero hrNE,
    substLin_linScoped_zero hrTop, renLin_linScoped_zero hrTop]
  have hlt := substLin4_ren_add 0 rNE rTop rTopFn rTail lTail
  have hltf := substLin4_ren_add 0 rNE rTop rTopFn rTail lTopFn
  have hh := substLin4_ren_add 0 rNE rTop rTopFn rTail hdFn
  have hrtf := substLin0Env_renLin1 rTail rTopFn
  simp only [Nat.zero_add, renLin_add_zero] at hlt hltf hh
  change substLin (substLin0Env rTail) (substLin (liftLinPow 1 (substLin0Env rTopFn))
    (substLin (liftLinPow 2 (substLin0Env rTop))
      (substLin (liftLinPow 3 (substLin0Env rNE)) (renLin (· + 4) lTail)))) = lTail at hlt
  change substLin (substLin0Env rTail) (substLin (liftLinPow 1 (substLin0Env rTopFn))
    (substLin (liftLinPow 2 (substLin0Env rTop))
      (substLin (liftLinPow 3 (substLin0Env rNE)) (renLin (· + 4) lTopFn)))) = lTopFn at hltf
  change substLin (substLin0Env rTail) (substLin (liftLinPow 1 (substLin0Env rTopFn))
    (substLin (liftLinPow 2 (substLin0Env rTop))
      (substLin (liftLinPow 3 (substLin0Env rNE)) (renLin (· + 4) hdFn)))) = hdFn at hh
  rw [hlt, hltf, hh, hrtf]
  exact .refl _

/-- `stepDispatch4` evaluates one machine action on unpacked left/right tapes and head. -/
theorem stepDispatch4_reduces {op : Nat} (hop : op < 6)
    (lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn : ELLTerm)
    (hlNE : LinScoped 0 lNE) (hlTop : LinScoped 0 lTop)
    (hrNE : LinScoped 0 rNE) (hrTop : LinScoped 0 rTop) (hhd : LinScoped 0 hd) :
    ELLSteps
      (((((stepDispatch4.app (finAff 6 op)).app (tuple4 lNE lTop lTopFn lTail)).app
        (tuple4 rNE rTop rTopFn rTail)).app hd).app hdFn)
      (match op, hop with
      | 1, _ =>
          tuple3 lTop lTail
            ((renLin (· + 1) hdFn).app
              ((((consOptLam.app (renLin (· + 1) rNE)).app (renLin (· + 1) rTopFn)).app
                (renLin (· + 1) rTail)).app (.var 0))).lam
      | 2, _ =>
          tuple3 rTop
            ((renLin (· + 1) hdFn).app
              ((((consOptLam.app (renLin (· + 1) lNE)).app (renLin (· + 1) lTopFn)).app
                (renLin (· + 1) lTail)).app (.var 0))).lam
            rTail
      | 3, _ =>
          tuple3 symBlank (((consOptLam.app lNE).app lTopFn).app lTail)
            (((consOptLam.app rNE).app rTopFn).app rTail)
      | 4, _ =>
          tuple3 symZero (((consOptLam.app lNE).app lTopFn).app lTail)
            (((consOptLam.app rNE).app rTopFn).app rTail)
      | 5, _ =>
          tuple3 symOne (((consOptLam.app lNE).app lTopFn).app lTail)
            (((consOptLam.app rNE).app rTopFn).app rTail)
      | _, _ =>
          tuple3 hd (((consOptLam.app lNE).app lTopFn).app lTail)
            (((consOptLam.app rNE).app rTopFn).app rTail)) := by
  unfold stepDispatch4
  refine .trans (ellSteps_lam5 _ _ _ _ _ _) ?_
  rw [stepDispatch4_subst_helper op hop _ _ hd hdFn hhd]
  refine .trans (stepDispatch4_split_lUnp (finAff 6 op) lNE lTop lTopFn lTail
    (tuple4 rNE rTop rTopFn rTail) hd hdFn (finAff_linScoped hop) hhd hlNE hlTop) ?_
  refine .trans (stepDispatch4_split_rUnp (finAff 6 op) lNE lTop lTopFn lTail
    rNE rTop rTopFn rTail hd hdFn (finAff_linScoped hop) hhd hlNE hlTop hrNE hrTop) ?_
  exact opDispatchELL_reduces hop lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn

private theorem boolAff_linScoped (b : Bool) : LinScoped 0 (encBoolAff b) :=
  hasType_linScoped (encBoolAff_typed b (Δ := []) (Γ := []))

private theorem consOptLam_stepPush_reduces (idxs : List Nat) (syms : List BinaryMachine.Symbol)
    (idxBase iHd : Nat) (fDummy : ELLTerm) :
    let neTerm := if syms.isEmpty then ffAff else ttAff
    let topFn := match syms with | [] => fDummy | s :: _ => .var (idxBase + symCap s)
    let tailTerm := (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0)).lam
    ELLSteps
      ((ELLTerm.var (iHd + 1)).app
        ((((consOptLam.app (renLin (· + 1) neTerm)).app (renLin (· + 1) topFn)).app
          (renLin (· + 1) tailTerm)).app (.var 0))).lam
      (applyIdxChain 1 (iHd :: optTailIdxs idxs syms idxBase) (.var 0)).lam := by
  intro neTerm topFn tailTerm
  refine ellSteps_lam (ellSteps_appR ?_)
  cases syms with
  | nil =>
      have hne : renLin (· + 1) ffAff = ffAff := renLin_linScoped_zero (boolAff_linScoped false) _
      dsimp only [neTerm, topFn, tailTerm] at *
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [hne]
      refine .trans (ellSteps_appL (consOptLam_empty (renLin (· + 1) fDummy) _)) ?_
      exact .head (.beta (.betaLam _ _)) (.refl _)
  | cons s tl =>
      have hne : renLin (· + 1) ttAff = ttAff := renLin_linScoped_zero (boolAff_linScoped true) _
      dsimp only [neTerm, topFn, tailTerm] at *
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [hne]
      refine .trans (ellSteps_appL (consOptLam_nonempty (renLin (· + 1) (.var (idxBase + symCap s)))
        (renLin (· + 1) (applyIdxChain 1 (tapeTailIdxs idxs (s :: tl)) (.var 0)).lam))) ?_
      refine .head (.beta (.betaLam _ _)) ?_
      simp only [substLin0, substLin, substLin0Env_renLin1]
      have hren : renLin (· + 1) (applyIdxChain 1 (tapeTailIdxs idxs (s :: tl)) (.var 0)).lam =
          (applyIdxChain 2 (tapeTailIdxs idxs (s :: tl)) (.var 0)).lam := by
        simp only [renLin]
        congr 1
        refine renLin_applyIdxChain (liftRen (· + 1)) rfl 1 2 (fun i => rfl) _
      rw [hren]
      refine ellSteps_appR (.head (.beta (.betaLam _ _)) ?_)
      change ELLSteps (substLin (substLin0Env (.var 0))
        (applyIdxChain 2 (tapeTailIdxs idxs (s :: tl)) (.var 0))) _
      rw [applyIdxChain_substLin0_var0]
      exact .refl _

private theorem expandBang_stepConfigELL (p : BinaryMachine.Program)
    (caps : List Nat) (cfgBody : ELLTerm) :
    substBangPar (substBang0Env (caps.flatMap fun _ => [0, 1, 2]) cfgBody)
      (.box [0, 1, 2, 3, 1, 2, 3, 1, 2, 3] (appRevVars10 (stepAssembleFn p))) =
      .box (caps.flatMap (fun _ => [0, 1, 2]) ++ [0, 1, 2, 0, 1, 2, 0, 1, 2])
        (appList (stepAssembleFn p)
          [.var (3 * caps.length + 8), .var (3 * caps.length + 7),
           .var (3 * caps.length + 6), .var (3 * caps.length + 5),
           .var (3 * caps.length + 4), .var (3 * caps.length + 3),
           .var (3 * caps.length + 2), .var (3 * caps.length + 1),
           .var (3 * caps.length), cfgBody]) := by
  simp only [substBangPar, expandBangListAux, substBang0Env, caps_flatMap_len, appRevVars10,
    appList, substLin, listToLinSubst, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, renLin_add_zero, Nat.zero_add, Nat.add_assoc]
  simp only [substLin_linScoped_zero (stepAssembleFn_linScoped p)]

private theorem lookupTransDesc_spec (p : BinaryMachine.Program) (c : BinaryMachine.Config)
    (hc : c.1 < max p.length 1) :
    let td := lookupTransDesc p c.1 c.2.2.1
    let c' := (BinaryMachine.step p c).getD c
    td.1 = c'.1 ∧ td.1 < max p.length 1 ∧ td.2 < 6 ∧
      match BinaryMachine.step p c with
      | none => td.2 = 0 ∧ c' = c
      | some c1 => 1 ≤ td.2 ∧ td.2 ≤ 5 ∧
          (BinaryMachine.action td.2 c.2).map (td.1, ·) = some c1 := by
  intro td c'
  dsimp only [td, c', lookupTransDesc, BinaryMachine.step]
  cases hlu : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none =>
      rw [Option.bind_none, Option.getD_none]
      dsimp only
      exact ⟨rfl, hc, by omega, rfl, rfl⟩
  | some ins =>
      dsimp only
      by_cases hlt : ins.1 < p.length
      · have hact : (1 ≤ ins.2 ∧ ins.2 ≤ 5) → ∃ t', BinaryMachine.action ins.2 c.2 = some t' := by
          intro ⟨h1, h5⟩
          rcases h2 : ins.2 with _ | _ | _ | _ | _ | _ | k
          · omega
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · omega
        by_cases hrange : 1 ≤ ins.2 ∧ ins.2 ≤ 5
        · obtain ⟨t', ht'⟩ := hact hrange
          have htd : (if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then ins else (c.1, 0)) = ins := by
            split_ifs with hcond
            · rfl
            · exact absurd ⟨hlt, hrange⟩ hcond
          have hst : (if ins.1 < p.length then (BinaryMachine.action ins.2 c.2).map (ins.1, ·)
              else none) = some (ins.1, t') := by
            split_ifs
            rw [ht']; rfl
          rw [htd, Option.bind_some, hst, Option.getD_some, ht']
          exact ⟨rfl, Nat.lt_of_lt_of_le hlt (Nat.le_max_left _ _), by omega,
            hrange.1, hrange.2, rfl⟩
        · have hnone : BinaryMachine.action ins.2 c.2 = none := by
            rcases h2 : ins.2 with _ | _ | _ | _ | _ | _ | k
            · rfl
            · exfalso; exact hrange (by omega)
            · exfalso; exact hrange (by omega)
            · exfalso; exact hrange (by omega)
            · exfalso; exact hrange (by omega)
            · exfalso; exact hrange (by omega)
            · rfl
          have htd : (if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then ins else (c.1, 0)) =
              (c.1, 0) := by
            split_ifs with hcond
            · exact absurd hcond.2 hrange
            · rfl
          have hst : (if ins.1 < p.length then (BinaryMachine.action ins.2 c.2).map (ins.1, ·)
              else none) = none := by
            split_ifs
            rw [hnone]; rfl
          rw [htd, Option.bind_some, hst, Option.getD_none]
          exact ⟨rfl, hc, by omega, rfl, rfl⟩
      · have htd : (if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then ins else (c.1, 0)) =
            (c.1, 0) := by
          split_ifs with hcond
          · exact absurd hcond.1 hlt
          · rfl
        have hst : (if ins.1 < p.length then (BinaryMachine.action ins.2 c.2).map (ins.1, ·)
            else none) = none := by
          split_ifs
          rfl
        rw [htd, Option.bind_some, hst, Option.getD_none]
        exact ⟨rfl, hc, by omega, rfl, rfl⟩

private theorem ellSteps_lam3 (body a2 a1 a0 : ELLTerm) :
    ELLSteps (((body.lam.lam.lam.app a2).app a1).app a0)
      (substLin (substLin0Env a0)
        (substLin (liftLinPow 1 (substLin0Env a1))
          (substLin (liftLinPow 2 (substLin0Env a2)) body))) := by
  refine .trans (ellSteps_appL (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _)))) ?_
  simp only [substLin0]
  refine .trans (ellSteps_appL (.head (.beta (.betaLam _ _)) (.refl _))) ?_
  simp only [substLin0, substLin]
  refine .head (.beta (.betaLam _ _)) ?_
  simp only [substLin0, liftLinPow]
  exact .refl _

private theorem ellSteps_lam10_pow (body a9 a8 a7 a6 a5 a4 a3 a2 a1 a0 : ELLTerm) :
    ELLSteps (appList body.lam.lam.lam.lam.lam.lam.lam.lam.lam.lam
        [a9, a8, a7, a6, a5, a4, a3, a2, a1, a0])
      (substLin (substLin0Env a0)
        (substLin (liftLinPow 1 (substLin0Env a1))
          (substLin (liftLinPow 2 (substLin0Env a2))
            (substLin (liftLinPow 3 (substLin0Env a3))
              (substLin (liftLinPow 4 (substLin0Env a4))
                (substLin (liftLinPow 5 (substLin0Env a5))
                  (substLin (liftLinPow 6 (substLin0Env a6))
                    (substLin (liftLinPow 7 (substLin0Env a7))
                      (substLin (liftLinPow 8 (substLin0Env a8))
                        (substLin (liftLinPow 9 (substLin0Env a9)) body)))))))))) := by
  simp only [liftLinPow]
  exact ellSteps_lam10 body a9 a8 a7 a6 a5 a4 a3 a2 a1 a0

private theorem substLin_var_dec {k m L : Nat} (hk : k ≤ m) (u : ELLTerm) :
    substLin (liftLinPow k (substLin0Env u)) (.var (L + m + 1)) = .var (L + m) := by
  simp only [substLin_var_eq]
  exact liftLinPow_substLin0Env_ge k u (L + m) (by omega)

private def substRange (d L : Nat) : Nat → ELLTerm → ELLTerm
  | 0, t => t
  | n + 1, t =>
      substRange d L n (substLin (liftLinPow (d + 1 + n) (substLin0Env (.var (L + n)))) t)

private theorem substRange_var_above (d L n m : Nat) (hm : d + n < m) :
    substRange d L n (.var m) = .var (m - n) := by
  induction n generalizing m with
  | zero => simp only [substRange, Nat.sub_zero]
  | succ n ih =>
      simp only [substRange]
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hge := liftLinPow_substLin0Env_ge (d + 1 + n) (.var (L + n)) j (by omega)
      change substRange d L n (liftLinPow (d + 1 + n) (substLin0Env (.var (L + n))) (j + 1)) =
        .var (j + 1 - (n + 1))
      rw [hge, ih j (by omega)]
      congr 1; omega

private theorem substRange_var_at (d L n c : Nat) (hc : c < n) :
    substRange d L n (.var (d + 1 + c)) = .var (L + d + c + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [substRange]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | rfl
      · have h1 := liftLinPow_substLin0Env_lt (d + 1 + n) (.var (L + n)) (d + 1 + c) (by omega)
        change substRange d L n (liftLinPow (d + 1 + n) (substLin0Env (.var (L + n))) (d + 1 + c)) = _
        rw [h1]
        exact ih hlt
      · have h1 := liftLinPow_substLin0Env_at (d + 1 + c) (.var (L + c))
        change substRange d L c (liftLinPow (d + 1 + c) (substLin0Env (.var (L + c))) (d + 1 + c)) = _
        rw [h1, renLin]
        rw [substRange_var_above d L c (L + c + (d + 1 + c)) (by omega)]
        congr 1; omega

private theorem substRange_var_lt (d L n v : Nat) (hv : v ≤ d) :
    substRange d L n (.var v) = .var v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [substRange]
      have h1 := liftLinPow_substLin0Env_lt (d + 1 + n) (.var (L + n)) v (by omega)
      change substRange d L n (liftLinPow (d + 1 + n) (substLin0Env (.var (L + n))) v) = .var v
      rw [h1]
      exact ih

private theorem substLin9_vars_at_depth (d c L : Nat) (hc : c < 9) (cfgBody : ELLTerm) :
    substLin (liftLinPow d (substLin0Env cfgBody))
      (substLin (liftLinPow (d + 1) (substLin0Env (.var L)))
        (substLin (liftLinPow (d + 2) (substLin0Env (.var (L + 1))))
          (substLin (liftLinPow (d + 3) (substLin0Env (.var (L + 2))))
            (substLin (liftLinPow (d + 4) (substLin0Env (.var (L + 3))))
              (substLin (liftLinPow (d + 5) (substLin0Env (.var (L + 4))))
                (substLin (liftLinPow (d + 6) (substLin0Env (.var (L + 5))))
                  (substLin (liftLinPow (d + 7) (substLin0Env (.var (L + 6))))
                    (substLin (liftLinPow (d + 8) (substLin0Env (.var (L + 7))))
                      (substLin (liftLinPow (d + 9) (substLin0Env (.var (L + 8))))
                        (.var (d + 1 + c))))))))))) =
      .var (L + d + c) := by
  have hr :
      substRange d L 9 (.var (d + 1 + c)) = .var (L + d + c + 1) := substRange_var_at d L 9 c hc
  change substLin (liftLinPow d (substLin0Env cfgBody)) (substRange d L 9 (.var (d + 1 + c))) =
    .var (L + d + c)
  rw [hr]
  exact liftLinPow_substLin0Env_ge d cfgBody (L + d + c) (by omega)

private theorem substLin9_vars_lt (d v L : Nat) (hv : v ≤ d) :
    substLin (liftLinPow (d + 1) (substLin0Env (.var L)))
      (substLin (liftLinPow (d + 2) (substLin0Env (.var (L + 1))))
        (substLin (liftLinPow (d + 3) (substLin0Env (.var (L + 2))))
          (substLin (liftLinPow (d + 4) (substLin0Env (.var (L + 3))))
            (substLin (liftLinPow (d + 5) (substLin0Env (.var (L + 4))))
              (substLin (liftLinPow (d + 6) (substLin0Env (.var (L + 5))))
                (substLin (liftLinPow (d + 7) (substLin0Env (.var (L + 6))))
                  (substLin (liftLinPow (d + 8) (substLin0Env (.var (L + 7))))
                    (substLin (liftLinPow (d + 9) (substLin0Env (.var (L + 8))))
                      (.var v))))))))) =
      .var v :=
  substRange_var_lt d L 9 v hv

private theorem unpackTapeTerm_reduces (caps idxs : List Nat) (syms : List BinaryMachine.Symbol)
    (hmap : List.map (fun i => capToSym (caps[i]?.getD 0)) idxs = syms)
    (hcaps : ∀ k ∈ caps, k < 3) (hidxs : ∀ i ∈ idxs, i < caps.length) (idxBase : Nat) :
    let b0 := (((fStepLam none).app (.var 0)).app (.var 1)).app (.var 2)
    let b1 := (((fStepLam (some false)).app (.var 0)).app (.var 1)).app (.var 2)
    let b2 := (((fStepLam (some true)).app (.var 0)).app (.var 1)).app (.var 2)
    let tapeBody :=
      (applyTermChain (List.map (fun i => renLin (· + 1) (renLin (· + 3 * i)
        (match caps[i]?.getD 0 with | 0 => b0 | 1 => b1 | _ => b2))) idxs) (.var 0)).lam
    ELLSteps
      ((((unpackTapeAndDup.app tapeBody).app (.var idxBase)).app (.var (idxBase + 1))).app
        (.var (idxBase + 2)))
      (tuple4 (if syms.isEmpty then ffAff else ttAff)
        (encSymELL (syms.headD none))
        (.var (idxBase + symCap (syms.headD none)))
        (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0)).lam) := by
  intro b0 b1 b2 tapeBody
  cases syms with
  | nil =>
      have hidxsNil : idxs = [] := List.map_eq_nil_iff.mp hmap
      subst hidxsNil
      exact unpackTapeAndDup_reduces_empty idxBase (idxBase + 1) (idxBase + 2)
  | cons s0 tl =>
      cases idxs with
      | nil => simp at hmap
      | cons i0 is =>
          refine .trans (unpackTapeAndDup_reduces_nonempty caps i0 is s0 tl hmap hcaps hidxs
            idxBase (idxBase + 1) (idxBase + 2)) ?_
          rcases s0 with _ | b <;> [exact .refl _; cases b <;> exact .refl _]

private theorem renBang_encConfigCaps {n q : Nat} {hd : BinaryMachine.Symbol}
    {caps lIdxs rIdxs : List Nat} (hcaps : ∀ k ∈ caps, k < 3) (ξ : Nat → Nat) :
    renBang ξ (encConfigCaps n q hd caps lIdxs rIdxs) =
      encConfigCaps n q hd caps lIdxs rIdxs := by
  have hl3 : ∀ k < 3, liftRen (liftRen (liftRen ξ)) k = k := fun k hk => by
    rcases k with _ | _ | _ | k <;> [rfl; rfl; rfl; omega]
  have hmap : ∀ ls : List Nat, (∀ k ∈ ls, k < 3) →
      ls.map (liftRen (liftRen (liftRen ξ))) = ls := fun ls hls => by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, hl3 x (hls x List.mem_cons_self),
          ih fun y hy => hls y (List.mem_cons_of_mem _ hy)]
  simp only [encConfigCaps, renBang, hmap caps hcaps]

private theorem substLin_eq_renLin_of {σ : Nat → ELLTerm} {ξ : Nat → Nat}
    (h : ∀ i, σ i = .var (ξ i)) : ∀ t : ELLTerm, substLin σ t = renLin ξ t := by
  intro t
  induction t generalizing σ ξ with
  | var i => exact h i
  | lam b ih =>
      simp only [substLin, renLin]
      refine congrArg ELLTerm.lam (ih ?_)
      intro i
      cases i with
      | zero => rfl
      | succ j => simp only [liftLinSubst, h j, renLin, liftRen]
  | app a b ih1 ih2 => simp only [substLin, renLin, ih1 h, ih2 h]
  | pair a b ih1 ih2 => simp only [substLin, renLin, ih1 h, ih2 h]
  | letPair e b ih1 ih2 =>
      simp only [substLin, renLin]
      refine congrArg₂ ELLTerm.letPair (ih1 h) (ih2 ?_)
      intro i
      rcases i with _ | _ | j
      · rfl
      · rfl
      · simp only [liftLinSubst2, liftLinSubst, h j, renLin]; rfl
  | unit => rfl
  | letUnit u b ih1 ih2 => simp only [substLin, renLin, ih1 h, ih2 h]
  | tlam b ih => simp only [substLin, renLin, ih h]
  | tapp fn ih => simp only [substLin, renLin, ih h]
  | box xs b => rfl
  | letBang e b ih1 ih2 =>
      simp only [substLin, renLin]
      refine congrArg₂ ELLTerm.letBang (ih1 h) (ih2 ?_)
      intro i
      simp only [shiftBangLinSubst, h i, renBang]

private theorem liftLinPow_substLin01Env_lt (k : Nat) (u v : ELLTerm) :
    ∀ i < k, liftLinPow k (substLin01Env u v) i = .var i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
          simp only [liftLinPow, liftLinSubst, ih j (by omega), renLin]

private theorem liftLinPow_substLin01Env_at0 (k : Nat) (u v : ELLTerm) :
    liftLinPow k (substLin01Env u v) k = renLin (· + k) u := by
  induction k with
  | zero =>
      simp only [liftLinPow, substLin01Env]
      exact (renLin_add_zero u).symm
  | succ k ih =>
      simp only [liftLinPow, liftLinSubst, ih, renLin_renLin]
      congr 1

private theorem liftLinPow_substLin01Env_at1 (k : Nat) (u v : ELLTerm) :
    liftLinPow k (substLin01Env u v) (k + 1) = renLin (· + k) v := by
  induction k with
  | zero =>
      simp only [liftLinPow, substLin01Env]
      exact (renLin_add_zero v).symm
  | succ k ih =>
      simp only [liftLinPow, liftLinSubst, ih, renLin_renLin]
      congr 1

private theorem liftLinPow_substLin01Env_ge (k : Nat) (u v : ELLTerm) :
    ∀ j ≥ k, liftLinPow k (substLin01Env u v) (j + 2) = .var j := by
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
      intro j hj
      cases j with
      | zero => omega
      | succ m =>
          simp only [liftLinPow, liftLinSubst, ih m (by omega), renLin]

private theorem substLin_liftPow_substLin01Env_var_dec (k m L : Nat) (hk : k ≤ m) (u v : ELLTerm) :
    substLin (liftLinPow k (substLin01Env u v)) (.var (L + m + 2)) = .var (L + m) :=
  liftLinPow_substLin01Env_ge k u v (L + m) (by omega)

private theorem substLin_liftPow_substLin01Env_ren_add_ge (k m : Nat) (u v t : ELLTerm) :
    substLin (liftLinPow k (substLin01Env u v)) (renLin (· + (k + m + 2)) t) =
      renLin (· + (k + m)) t := by
  rw [substLin_renLin]
  refine substLin_eq_renLin_of (fun i => ?_) t
  simpa only [Nat.add_assoc] using liftLinPow_substLin01Env_ge k u v (i + (k + m)) (by omega)

private theorem substLin_liftPow_substLin01Env_var_lt {k i : Nat} (hi : i < k) (u v : ELLTerm) :
    substLin (liftLinPow k (substLin01Env u v)) (.var i) = .var i :=
  liftLinPow_substLin01Env_lt k u v i hi

private theorem substLin_liftPow_substLin01Env_var_at0 (k : Nat) (u v : ELLTerm) :
    substLin (liftLinPow k (substLin01Env u v)) (.var k) = renLin (· + k) u :=
  liftLinPow_substLin01Env_at0 k u v

private theorem substLin_liftPow_substLin01Env_var_at1 (k : Nat) (u v : ELLTerm) :
    substLin (liftLinPow k (substLin01Env u v)) (.var (k + 1)) = renLin (· + k) v :=
  liftLinPow_substLin01Env_at1 k u v

private theorem substLin_liftPow_substLin0Env_var_lt {k i : Nat} (hi : i < k) (u : ELLTerm) :
    substLin (liftLinPow k (substLin0Env u)) (.var i) = .var i :=
  liftLinPow_substLin0Env_lt k u i hi

private theorem substLin_liftPow_substLin0Env_var_at (k : Nat) (u : ELLTerm) :
    substLin (liftLinPow k (substLin0Env u)) (.var k) = renLin (· + k) u :=
  liftLinPow_substLin0Env_at k u

private theorem substLin4_vars_lt (d v : Nat) (hv : v < d) (a b e f : ELLTerm) :
    substLin (liftLinPow d (substLin0Env a))
      (substLin (liftLinPow (d + 1) (substLin0Env b))
        (substLin (liftLinPow (d + 2) (substLin0Env e))
          (substLin (liftLinPow (d + 3) (substLin0Env f)) (.var v)))) = .var v := by
  rw [substLin_liftPow_substLin0Env_var_lt (by omega),
    substLin_liftPow_substLin0Env_var_lt (by omega),
    substLin_liftPow_substLin0Env_var_lt (by omega),
    substLin_liftPow_substLin0Env_var_lt hv]

private theorem substLin4_var_dec (d L : Nat) (a b e f : ELLTerm) :
    substLin (liftLinPow d (substLin0Env a))
      (substLin (liftLinPow (d + 1) (substLin0Env b))
        (substLin (liftLinPow (d + 2) (substLin0Env e))
          (substLin (liftLinPow (d + 3) (substLin0Env f)) (.var (L + d + 4))))) =
      .var (L + d) := by
  rw [show L + d + 4 = L + (d + 3) + 1 by omega, substLin_var_dec (by omega),
    show L + (d + 3) = L + (d + 2) + 1 by omega, substLin_var_dec (by omega),
    show L + (d + 2) = L + (d + 1) + 1 by omega, substLin_var_dec (by omega)]
  exact substLin_var_dec (by omega) _

private theorem substLin4_var3 (d L : Nat) (a b e f : ELLTerm) :
    let f4 := fun v =>
      substLin (liftLinPow d (substLin0Env a))
        (substLin (liftLinPow (d + 1) (substLin0Env b))
          (substLin (liftLinPow (d + 2) (substLin0Env e))
            (substLin (liftLinPow (d + 3) (substLin0Env f)) (.var v))))
    f4 (L + d + 4) = .var (L + d) ∧
      f4 (L + d + 5) = .var (L + d + 1) ∧ f4 (L + d + 6) = .var (L + d + 2) := by
  refine ⟨substLin4_var_dec d L a b e f, ?_, ?_⟩
  · rw [show L + d + 5 = L + 1 + d + 4 by omega, show L + d + 1 = L + 1 + d by omega]
    exact substLin4_var_dec d (L + 1) a b e f
  · rw [show L + d + 6 = L + 2 + d + 4 by omega, show L + d + 2 = L + 2 + d by omega]
    exact substLin4_var_dec d (L + 2) a b e f

private theorem substLin_letPair_var3 (d m L : Nat) (hm : d ≤ m) (u v : ELLTerm) :
    let f2 := fun x => substLin (liftLinPow d (substLin01Env u v)) (.var x)
    f2 (L + m + 2) = .var (L + m) ∧
      f2 (L + m + 3) = .var (L + m + 1) ∧ f2 (L + m + 4) = .var (L + m + 2) := by
  refine ⟨substLin_liftPow_substLin01Env_var_dec d m L hm u v, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using
      substLin_liftPow_substLin01Env_var_dec d (m + 1) L (by omega) u v
  · simpa only [Nat.add_assoc] using
      substLin_liftPow_substLin01Env_var_dec d (m + 2) L (by omega) u v

private theorem substLin10_vars_lt (d v L : Nat) (hv : v < d) (cfgBody : ELLTerm) :
    substLin (liftLinPow d (substLin0Env cfgBody))
      (substLin (liftLinPow (d + 1) (substLin0Env (.var L)))
        (substLin (liftLinPow (d + 2) (substLin0Env (.var (L + 1))))
          (substLin (liftLinPow (d + 3) (substLin0Env (.var (L + 2))))
            (substLin (liftLinPow (d + 4) (substLin0Env (.var (L + 3))))
              (substLin (liftLinPow (d + 5) (substLin0Env (.var (L + 4))))
                (substLin (liftLinPow (d + 6) (substLin0Env (.var (L + 5))))
                  (substLin (liftLinPow (d + 7) (substLin0Env (.var (L + 6))))
                    (substLin (liftLinPow (d + 8) (substLin0Env (.var (L + 7))))
                      (substLin (liftLinPow (d + 9) (substLin0Env (.var (L + 8))))
                        (.var v)))))))))) =
      .var v := by
  rw [substLin9_vars_lt d v L (by omega)]
  exact liftLinPow_substLin0Env_lt d cfgBody v hv

private theorem substLin9_var0 (L : Nat) (cfgBody : ELLTerm) :
    substLin (substLin0Env cfgBody)
      (substLin (liftLinPow 1 (substLin0Env (.var L)))
        (substLin (liftLinPow 2 (substLin0Env (.var (L + 1))))
          (substLin (liftLinPow 3 (substLin0Env (.var (L + 2))))
            (substLin (liftLinPow 4 (substLin0Env (.var (L + 3))))
              (substLin (liftLinPow 5 (substLin0Env (.var (L + 4))))
                (substLin (liftLinPow 6 (substLin0Env (.var (L + 5))))
                  (substLin (liftLinPow 7 (substLin0Env (.var (L + 6))))
                    (substLin (liftLinPow 8 (substLin0Env (.var (L + 7))))
                      (substLin (liftLinPow 9 (substLin0Env (.var (L + 8)))) (.var 0)))))))))) =
      cfgBody := by
  have hlt : ∀ k u, 0 < k → substLin (liftLinPow k (substLin0Env u)) (.var 0) = .var 0 :=
    fun k u hi => liftLinPow_substLin0Env_lt k u 0 hi
  rw [hlt _ _ (by omega), hlt _ _ (by omega), hlt _ _ (by omega), hlt _ _ (by omega),
    hlt _ _ (by omega), hlt _ _ (by omega), hlt _ _ (by omega), hlt _ _ (by omega),
    hlt _ _ (by omega)]
  rfl

private theorem consOptLam_unpack_term_reduces (caps idxs : List Nat)
    (syms : List BinaryMachine.Symbol)
    (hmap : idxs.map (fun i => capToSym (caps[i]?.getD 0)) = syms)
    (idxBase : Nat) (fDummy : ELLTerm) :
    ELLSteps
      (((consOptLam.app (if syms.isEmpty then ffAff else ttAff)).app
        (match syms with
        | [] => fDummy
        | s0 :: _ => .var (idxBase + symCap s0))).app
          (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0)).lam)
      (applyIdxChain 1 (optTailIdxs idxs syms idxBase) (.var 0)).lam := by
  cases syms with
  | nil =>
      have hnil : idxs = [] := List.map_eq_nil_iff.mp hmap
      subst hnil
      exact consOptLam_empty fDummy _
  | cons s0 tl =>
      refine .trans (consOptLam_nonempty (.var (idxBase + symCap s0)) _) ?_
      refine ellSteps_lam (ellSteps_appR ?_)
      have hren : renLin (· + 1) (applyIdxChain 1 (tapeTailIdxs idxs (s0 :: tl)) (.var 0)).lam =
          (applyIdxChain 2 (tapeTailIdxs idxs (s0 :: tl)) (.var 0)).lam := by
        simp only [renLin]
        congr 1
        exact renLin_applyIdxChain (liftRen (· + 1)) rfl 1 2 (fun _ => rfl) _
      rw [hren]
      refine .head (.beta (.betaLam _ _)) ?_
      change ELLSteps (substLin (substLin0Env (.var 0))
        (applyIdxChain 2 (tapeTailIdxs idxs (s0 :: tl)) (.var 0))) _
      rw [applyIdxChain_substLin0_var0]
      exact .refl _

private theorem consOptLam_unpack_var_reduces (caps idxs : List Nat)
    (syms : List BinaryMachine.Symbol)
    (hmap : idxs.map (fun i => capToSym (caps[i]?.getD 0)) = syms)
    (idxBase : Nat) :
    ELLSteps
      (((consOptLam.app (if syms.isEmpty then ffAff else ttAff)).app
        (.var (idxBase + symCap (syms.headD none)))).app
          (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0)).lam)
      (applyIdxChain 1 (optTailIdxs idxs syms idxBase) (.var 0)).lam := by
  cases syms with
  | nil =>
      exact consOptLam_unpack_term_reduces caps idxs [] hmap idxBase
        (.var (idxBase + symCap (List.headD [] none)))
  | cons s0 tl =>
      exact consOptLam_unpack_term_reduces caps idxs (s0 :: tl) hmap idxBase (.var 0)

private theorem stepAssemble_stage1_lam10 (p : BinaryMachine.Program) (L : Nat) (cfgBody : ELLTerm) :
    ELLSteps
      (appList (stepAssembleFn p)
        [.var (3 * L + 8), .var (3 * L + 7), .var (3 * L + 6),
         .var (3 * L + 5), .var (3 * L + 4), .var (3 * L + 3),
         .var (3 * L + 2), .var (3 * L + 1), .var (3 * L), cfgBody])
      ((split4.app cfgBody).app
        ((dupSymELL.app (.var 2)).letPair
          ((((lookupTableELL p).app (.var 5)).app (.var 0)).letPair
            (((((symDupToFn.app (.var 3)).app (.var (3 * L + 8))).app
              (.var (3 * L + 9))).app (.var (3 * L + 10))).letPair
              ((split3.app
                (((((stepDispatch4.app (.var 3)).app
                  ((((unpackTapeAndDup.app (.var 7)).app (.var (3 * L + 13))).app
                    (.var (3 * L + 14))).app (.var (3 * L + 15)))).app
                      ((((unpackTapeAndDup.app (.var 6)).app (.var (3 * L + 16))).app
                        (.var (3 * L + 17))).app (.var (3 * L + 18)))).app
                          (.var 0)).app (.var 1))).app
                (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)).lam.lam.lam)))).lam.lam.lam.lam) := by
  unfold stepAssembleFn
  refine .trans (ellSteps_lam10_pow _ (.var (3 * L + 8)) (.var (3 * L + 7)) (.var (3 * L + 6))
    (.var (3 * L + 5)) (.var (3 * L + 4)) (.var (3 * L + 3))
    (.var (3 * L + 2)) (.var (3 * L + 1)) (.var (3 * L)) cfgBody) ?_
  simp only [tuple4, substLin_app_eq, substLin_pair_eq, substLin_lam_substLin0Env,
    substLin_lam_liftPow, substLin_letPair_liftPow,
    substLin_linScoped_zero split4_linScoped, substLin_linScoped_zero dupSymELL_linScoped,
    substLin_linScoped_zero (lookupTableELL_linScoped p), substLin_linScoped_zero symDupToFn_linScoped,
    substLin_linScoped_zero split3_linScoped, substLin_linScoped_zero stepDispatch4_linScoped,
    substLin_linScoped_zero unpackTapeAndDup_linScoped, Nat.reduceAdd]
  rw [substLin9_var0 (3 * L) cfgBody,
    substLin10_vars_lt 4 2 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 6 5 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 6 0 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 8 3 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 8 0 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 8 1 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 8 2 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 10 3 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 10 7 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 10 3 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 10 4 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 10 5 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 10 6 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 10 6 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 10 7 (3 * L) (by omega) cfgBody,
    substLin9_vars_at_depth 10 8 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 10 0 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 10 1 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 13 5 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 13 2 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 13 1 (3 * L) (by omega) cfgBody,
    substLin10_vars_lt 13 0 (3 * L) (by omega) cfgBody]
  exact .refl _

private theorem stepAssemble_stage2_split4 (p : BinaryMachine.Program) {n q L : Nat}
    (hq : q < n) (hd : BinaryMachine.Symbol) (lTerm rTerm : ELLTerm) :
    ELLSteps
      ((split4.app (tuple4 (finAff n q) (encSymELL hd) lTerm rTerm)).app
        ((dupSymELL.app (.var 2)).letPair
          ((((lookupTableELL p).app (.var 5)).app (.var 0)).letPair
            (((((symDupToFn.app (.var 3)).app (.var (3 * L + 8))).app
              (.var (3 * L + 9))).app (.var (3 * L + 10))).letPair
              ((split3.app
                (((((stepDispatch4.app (.var 3)).app
                  ((((unpackTapeAndDup.app (.var 7)).app (.var (3 * L + 13))).app
                    (.var (3 * L + 14))).app (.var (3 * L + 15)))).app
                      ((((unpackTapeAndDup.app (.var 6)).app (.var (3 * L + 16))).app
                        (.var (3 * L + 17))).app (.var (3 * L + 18)))).app
                          (.var 0)).app (.var 1))).app
                (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)).lam.lam.lam)))).lam.lam.lam.lam)
      ((dupSymELL.app (encSymELL hd)).letPair
        ((((lookupTableELL p).app (finAff n q)).app (.var 0)).letPair
          (((((symDupToFn.app (.var 3)).app (.var (3 * L + 4))).app
            (.var (3 * L + 5))).app (.var (3 * L + 6))).letPair
            ((split3.app
              (((((stepDispatch4.app (.var 3)).app
                ((((unpackTapeAndDup.app (renLin (· + 6) lTerm)).app (.var (3 * L + 9))).app
                  (.var (3 * L + 10))).app (.var (3 * L + 11)))).app
                    ((((unpackTapeAndDup.app (renLin (· + 6) rTerm)).app (.var (3 * L + 12))).app
                      (.var (3 * L + 13))).app (.var (3 * L + 14)))).app
                        (.var 0)).app (.var 1))).app
              (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)).lam.lam.lam)))) := by
  refine .trans (split4_reduces (finAff n q) (encSymELL hd) lTerm rTerm _) ?_
  refine .trans (ellSteps_lam4 _ (finAff n q) (encSymELL hd) lTerm rTerm) ?_
  have hq0 : LinScoped 0 (finAff n q) := finAff_linScoped hq
  have hhd0 : LinScoped 0 (encSymELL hd) := encSymELL_linScoped hd
  simp only [tuple4, substLin_app_eq, substLin_pair_eq, substLin_lam_liftPow,
    substLin_letPair_substLin0Env, substLin_letPair_liftPow,
    substLin_linScoped_zero dupSymELL_linScoped,
    substLin_linScoped_zero (lookupTableELL_linScoped p), substLin_linScoped_zero symDupToFn_linScoped,
    substLin_linScoped_zero split3_linScoped, substLin_linScoped_zero stepDispatch4_linScoped,
    substLin_linScoped_zero unpackTapeAndDup_linScoped, Nat.reduceAdd]
  have hhd_0 :
      substLin (substLin0Env rTerm)
        (substLin (liftLinPow 1 (substLin0Env lTerm))
          (substLin (liftLinPow 2 (substLin0Env (encSymELL hd)))
            (substLin (liftLinPow 3 (substLin0Env (finAff n q))) (.var 2)))) =
        encSymELL hd := by
    rw [substLin_liftPow_substLin0Env_var_lt (k := 3) (i := 2) (by omega),
      substLin_liftPow_substLin0Env_var_at 2 (encSymELL hd), renLin_linScoped_zero hhd0,
      substLin_linScoped_zero hhd0, substLin_linScoped_zero hhd0]
  have hq_2 :
      substLin (liftLinPow 2 (substLin0Env rTerm))
        (substLin (liftLinPow 3 (substLin0Env lTerm))
          (substLin (liftLinPow 4 (substLin0Env (encSymELL hd)))
            (substLin (liftLinPow 5 (substLin0Env (finAff n q))) (.var 5)))) =
        finAff n q := by
    rw [substLin_liftPow_substLin0Env_var_at 5 (finAff n q), renLin_linScoped_zero hq0,
      substLin_linScoped_zero hq0, substLin_linScoped_zero hq0, substLin_linScoped_zero hq0]
  have hlt_6 :
      substLin (liftLinPow 6 (substLin0Env rTerm))
        (substLin (liftLinPow 7 (substLin0Env lTerm))
          (substLin (liftLinPow 8 (substLin0Env (encSymELL hd)))
            (substLin (liftLinPow 9 (substLin0Env (finAff n q))) (.var 7)))) =
        renLin (· + 6) lTerm := by
    rw [substLin_liftPow_substLin0Env_var_lt (k := 9) (i := 7) (by omega),
      substLin_liftPow_substLin0Env_var_lt (k := 8) (i := 7) (by omega),
      substLin_liftPow_substLin0Env_var_at 7 lTerm]
    simpa only [Nat.add_zero] using substLin_liftPow_ren_add_ge 6 0 rTerm lTerm
  have hrt_6 :
      substLin (liftLinPow 6 (substLin0Env rTerm))
        (substLin (liftLinPow 7 (substLin0Env lTerm))
          (substLin (liftLinPow 8 (substLin0Env (encSymELL hd)))
            (substLin (liftLinPow 9 (substLin0Env (finAff n q))) (.var 6)))) =
        renLin (· + 6) rTerm := by
    rw [substLin_liftPow_substLin0Env_var_lt (k := 9) (i := 6) (by omega),
      substLin_liftPow_substLin0Env_var_lt (k := 8) (i := 6) (by omega),
      substLin_liftPow_substLin0Env_var_lt (k := 7) (i := 6) (by omega),
      substLin_liftPow_substLin0Env_var_at 6 rTerm]
  rw [hhd_0, hq_2, substLin4_vars_lt 2 0 (by omega), substLin4_vars_lt 4 3 (by omega),
    substLin4_vars_lt 6 3 (by omega), hlt_6, hrt_6,
    substLin4_vars_lt 6 0 (by omega), substLin4_vars_lt 6 1 (by omega),
    substLin4_vars_lt 9 5 (by omega), substLin4_vars_lt 9 2 (by omega),
    substLin4_vars_lt 9 1 (by omega), substLin4_vars_lt 9 0 (by omega)]
  obtain ⟨hd4a, hd4b, hd4c⟩ := substLin4_var3 4 (3 * L) rTerm lTerm (encSymELL hd) (finAff n q)
  obtain ⟨hd6a, hd6b, hd6c⟩ := substLin4_var3 6 (3 * L + 3) rTerm lTerm (encSymELL hd) (finAff n q)
  obtain ⟨hd6d, hd6e, hd6f⟩ := substLin4_var3 6 (3 * L + 6) rTerm lTerm (encSymELL hd) (finAff n q)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hd4a hd4b hd4c hd6a hd6b hd6c hd6d hd6e hd6f
  rw [hd4a, hd4b, hd4c, hd6a, hd6b, hd6c, hd6d, hd6e, hd6f]
  exact .refl _

private theorem stepAssemble_stage3_dupSym (p : BinaryMachine.Program) {n q L : Nat}
    (hq : q < n) (hd : BinaryMachine.Symbol) (lTerm rTerm : ELLTerm) :
    ELLSteps
      ((dupSymELL.app (encSymELL hd)).letPair
        ((((lookupTableELL p).app (finAff n q)).app (.var 0)).letPair
          (((((symDupToFn.app (.var 3)).app (.var (3 * L + 4))).app
            (.var (3 * L + 5))).app (.var (3 * L + 6))).letPair
            ((split3.app
              (((((stepDispatch4.app (.var 3)).app
                ((((unpackTapeAndDup.app (renLin (· + 6) lTerm)).app (.var (3 * L + 9))).app
                  (.var (3 * L + 10))).app (.var (3 * L + 11)))).app
                    ((((unpackTapeAndDup.app (renLin (· + 6) rTerm)).app (.var (3 * L + 12))).app
                      (.var (3 * L + 13))).app (.var (3 * L + 14)))).app
                        (.var 0)).app (.var 1))).app
              (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)).lam.lam.lam))))
      ((((lookupTableELL p).app (finAff n q)).app (encSymELL hd)).letPair
        (((((symDupToFn.app (encSymELL hd)).app (.var (3 * L + 2))).app
          (.var (3 * L + 3))).app (.var (3 * L + 4))).letPair
          ((split3.app
            (((((stepDispatch4.app (.var 3)).app
              ((((unpackTapeAndDup.app (renLin (· + 4) lTerm)).app (.var (3 * L + 7))).app
                (.var (3 * L + 8))).app (.var (3 * L + 9)))).app
                  ((((unpackTapeAndDup.app (renLin (· + 4) rTerm)).app (.var (3 * L + 10))).app
                    (.var (3 * L + 11))).app (.var (3 * L + 12)))).app
                      (.var 0)).app (.var 1))).app
            (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)).lam.lam.lam))) := by
  have hq0 : LinScoped 0 (finAff n q) := finAff_linScoped hq
  have hhd0 : LinScoped 0 (encSymELL hd) := encSymELL_linScoped hd
  refine .trans (ellSteps_letPairL (dupSymELL_reduces hd)) ?_
  refine .trans (.head (.beta (.betaPair _ _ _)) (.refl _)) ?_
  simp only [tuple4, substLin01, substLin_app_eq, substLin_pair_eq,
    substLin_lam_liftPow, substLin_letPair_substLin01Env, substLin_letPair_liftPow,
    substLin_linScoped_zero (lookupTableELL_linScoped p), substLin_linScoped_zero symDupToFn_linScoped,
    substLin_linScoped_zero split3_linScoped, substLin_linScoped_zero stepDispatch4_linScoped,
    substLin_linScoped_zero unpackTapeAndDup_linScoped, substLin_linScoped_zero hq0, Nat.reduceAdd]
  rw [show substLin (substLin01Env (encSymELL hd) (encSymELL hd)) (.var 0) = encSymELL hd from rfl,
    substLin_liftPow_substLin01Env_var_at1 2 _ _, renLin_linScoped_zero hhd0,
    substLin_liftPow_substLin01Env_var_lt (k := 4) (i := 3) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 7) (i := 5) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 7) (i := 2) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 7) (i := 1) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 7) (i := 0) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 4) (i := 0) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 4) (i := 1) (by omega)]
  obtain ⟨h2a, h2b, h2c⟩ := substLin_letPair_var3 2 2 (3 * L) (by omega) (encSymELL hd) (encSymELL hd)
  obtain ⟨h4a, h4b, h4c⟩ := substLin_letPair_var3 4 7 (3 * L) (by omega) (encSymELL hd) (encSymELL hd)
  obtain ⟨h4d, h4e, h4f⟩ := substLin_letPair_var3 4 10 (3 * L) (by omega) (encSymELL hd) (encSymELL hd)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2a h2b h2c h4a h4b h4c h4d h4e h4f
  have hl_4 := substLin_liftPow_substLin01Env_ren_add_ge 4 0 (encSymELL hd) (encSymELL hd) lTerm
  have hr_4 := substLin_liftPow_substLin01Env_ren_add_ge 4 0 (encSymELL hd) (encSymELL hd) rTerm
  simp only [Nat.add_zero] at hl_4 hr_4
  rw [h2a, h2b, h2c, h4a, h4b, h4c, h4d, h4e, h4f, hl_4, hr_4]
  exact .refl _

private theorem stepAssemble_stage4_lookup (p : BinaryMachine.Program) {q L : Nat}
    (hq : q < max p.length 1) (hd : BinaryMachine.Symbol) (lTerm rTerm : ELLTerm)
    (htd1_lt : (lookupTransDesc p q hd).1 < max p.length 1)
    (htd2_lt : (lookupTransDesc p q hd).2 < 6) :
    let td := lookupTransDesc p q hd
    let n := max p.length 1
    ELLSteps
      ((((lookupTableELL p).app (finAff n q)).app (encSymELL hd)).letPair
        (((((symDupToFn.app (encSymELL hd)).app (.var (3 * L + 2))).app
          (.var (3 * L + 3))).app (.var (3 * L + 4))).letPair
          ((split3.app
            (((((stepDispatch4.app (.var 3)).app
              ((((unpackTapeAndDup.app (renLin (· + 4) lTerm)).app (.var (3 * L + 7))).app
                (.var (3 * L + 8))).app (.var (3 * L + 9)))).app
                  ((((unpackTapeAndDup.app (renLin (· + 4) rTerm)).app (.var (3 * L + 10))).app
                    (.var (3 * L + 11))).app (.var (3 * L + 12)))).app
                      (.var 0)).app (.var 1))).app
            (tuple4 (.var 5) (.var 2) (.var 1) (.var 0)).lam.lam.lam)))
      (((((symDupToFn.app (encSymELL hd)).app (.var (3 * L))).app
        (.var (3 * L + 1))).app (.var (3 * L + 2))).letPair
        ((split3.app
          (((((stepDispatch4.app (finAff 6 td.2)).app
            ((((unpackTapeAndDup.app (renLin (· + 2) lTerm)).app (.var (3 * L + 5))).app
              (.var (3 * L + 6))).app (.var (3 * L + 7)))).app
                ((((unpackTapeAndDup.app (renLin (· + 2) rTerm)).app (.var (3 * L + 8))).app
                  (.var (3 * L + 9))).app (.var (3 * L + 10)))).app
                    (.var 0)).app (.var 1))).app
          (tuple4 (finAff n td.1) (.var 2) (.var 1) (.var 0)).lam.lam.lam)) := by
  intro td n
  have hhd0 : LinScoped 0 (encSymELL hd) := encSymELL_linScoped hd
  have hq'_0 : LinScoped 0 (finAff n td.1) := finAff_linScoped htd1_lt
  have hop_0 : LinScoped 0 (finAff 6 td.2) := finAff_linScoped htd2_lt
  refine .trans (ellSteps_letPairL (lookupTableELL_reduces p hq hd)) ?_
  refine .trans (.head (.beta (.betaPair _ _ _)) (.refl _)) ?_
  simp only [tuple4, substLin01, substLin_app_eq, substLin_pair_eq,
    substLin_lam_liftPow, substLin_letPair_substLin01Env,
    substLin_linScoped_zero symDupToFn_linScoped, substLin_linScoped_zero split3_linScoped,
    substLin_linScoped_zero stepDispatch4_linScoped, substLin_linScoped_zero unpackTapeAndDup_linScoped,
    substLin_linScoped_zero hhd0, Nat.reduceAdd]
  rw [substLin_liftPow_substLin01Env_var_at1 2 _ _, renLin_linScoped_zero hop_0,
    substLin_liftPow_substLin01Env_var_at0 5 _ _, renLin_linScoped_zero hq'_0,
    substLin_liftPow_substLin01Env_var_lt (k := 2) (i := 0) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 2) (i := 1) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 5) (i := 2) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 5) (i := 1) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 5) (i := 0) (by omega)]
  obtain ⟨h0a, h0b, h0c⟩ := substLin_letPair_var3 0 0 (3 * L) (by omega) (finAff n td.1) (finAff 6 td.2)
  obtain ⟨h2a, h2b, h2c⟩ := substLin_letPair_var3 2 5 (3 * L) (by omega) (finAff n td.1) (finAff 6 td.2)
  obtain ⟨h2d, h2e, h2f⟩ := substLin_letPair_var3 2 8 (3 * L) (by omega) (finAff n td.1) (finAff 6 td.2)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h0a h0b h0c h2a h2b h2c h2d h2e h2f
  change substLin (substLin01Env _ _) (.var (3 * L + 2)) = .var (3 * L) at h0a
  change substLin (substLin01Env _ _) (.var (3 * L + 3)) = .var (3 * L + 1) at h0b
  change substLin (substLin01Env _ _) (.var (3 * L + 4)) = .var (3 * L + 2) at h0c
  have hl_2 := substLin_liftPow_substLin01Env_ren_add_ge 2 0 (finAff n td.1) (finAff 6 td.2) lTerm
  have hr_2 := substLin_liftPow_substLin01Env_ren_add_ge 2 0 (finAff n td.1) (finAff 6 td.2) rTerm
  simp only [Nat.add_zero] at hl_2 hr_2
  rw [h0a, h0b, h0c, h2a, h2b, h2c, h2d, h2e, h2f, hl_2, hr_2]
  exact .refl _

private theorem stepAssemble_stage5_symDup {n L q' op : Nat} (hq' : q' < n) (hop : op < 6)
    (hd : BinaryMachine.Symbol) (lTerm rTerm : ELLTerm) :
    let iHd := 3 * L + symCap hd
    ELLSteps
      (((((symDupToFn.app (encSymELL hd)).app (.var (3 * L))).app
        (.var (3 * L + 1))).app (.var (3 * L + 2))).letPair
        ((split3.app
          (((((stepDispatch4.app (finAff 6 op)).app
            ((((unpackTapeAndDup.app (renLin (· + 2) lTerm)).app (.var (3 * L + 5))).app
              (.var (3 * L + 6))).app (.var (3 * L + 7)))).app
                ((((unpackTapeAndDup.app (renLin (· + 2) rTerm)).app (.var (3 * L + 8))).app
                  (.var (3 * L + 9))).app (.var (3 * L + 10)))).app
                    (.var 0)).app (.var 1))).app
          (tuple4 (finAff n q') (.var 2) (.var 1) (.var 0)).lam.lam.lam))
      ((split3.app
        (((((stepDispatch4.app (finAff 6 op)).app
          ((((unpackTapeAndDup.app lTerm).app (.var (3 * L + 3))).app
            (.var (3 * L + 4))).app (.var (3 * L + 5)))).app
              ((((unpackTapeAndDup.app rTerm).app (.var (3 * L + 6))).app
                (.var (3 * L + 7))).app (.var (3 * L + 8)))).app
                  (encSymELL hd)).app (.var iHd))).app
        (tuple4 (finAff n q') (.var 2) (.var 1) (.var 0)).lam.lam.lam) := by
  intro iHd
  have hq'_0 : LinScoped 0 (finAff n q') := finAff_linScoped hq'
  have hop_0 : LinScoped 0 (finAff 6 op) := finAff_linScoped hop
  refine .trans (ellSteps_letPairL (symDupToFn_reduces_vars hd (3 * L) (3 * L + 1) (3 * L + 2))) ?_
  have hsymCap_eq : (match hd with | none => 3 * L | some false => 3 * L + 1 | some true => 3 * L + 2) = iHd := by
    rcases hd with _ | b <;> [rfl; cases b <;> rfl]
  rw [hsymCap_eq]
  refine .trans (.head (.beta (.betaPair _ _ _)) (.refl _)) ?_
  simp only [tuple4, substLin01, substLin_app_eq, substLin_pair_eq, substLin_lam_substLin01Env,
    substLin_lam_liftPow, substLin_linScoped_zero split3_linScoped,
    substLin_linScoped_zero stepDispatch4_linScoped, substLin_linScoped_zero unpackTapeAndDup_linScoped,
    substLin_linScoped_zero hq'_0, substLin_linScoped_zero hop_0, Nat.reduceAdd]
  rw [show substLin (substLin01Env (encSymELL hd) (.var iHd)) (.var 0) = encSymELL hd from rfl,
    show substLin (substLin01Env (encSymELL hd) (.var iHd)) (.var 1) = .var iHd from rfl,
    substLin_liftPow_substLin01Env_var_lt (k := 3) (i := 2) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 3) (i := 1) (by omega),
    substLin_liftPow_substLin01Env_var_lt (k := 3) (i := 0) (by omega)]
  obtain ⟨h0a, h0b, h0c⟩ := substLin_letPair_var3 0 3 (3 * L) (by omega) (encSymELL hd) (.var iHd)
  obtain ⟨h0d, h0e, h0f⟩ := substLin_letPair_var3 0 6 (3 * L) (by omega) (encSymELL hd) (.var iHd)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0a h0b h0c h0d h0e h0f
  change substLin (substLin01Env _ _) (.var (3 * L + 5)) = .var (3 * L + 3) at h0a
  change substLin (substLin01Env _ _) (.var (3 * L + 6)) = .var (3 * L + 4) at h0b
  change substLin (substLin01Env _ _) (.var (3 * L + 7)) = .var (3 * L + 5) at h0c
  change substLin (substLin01Env _ _) (.var (3 * L + 8)) = .var (3 * L + 6) at h0d
  change substLin (substLin01Env _ _) (.var (3 * L + 9)) = .var (3 * L + 7) at h0e
  change substLin (substLin01Env _ _) (.var (3 * L + 10)) = .var (3 * L + 8) at h0f
  have hl_0 := substLin_liftPow_substLin01Env_ren_add_ge 0 0 (encSymELL hd) (.var iHd) lTerm
  have hr_0 := substLin_liftPow_substLin01Env_ren_add_ge 0 0 (encSymELL hd) (.var iHd) rTerm
  simp only [Nat.zero_add, renLin_add_zero] at hl_0 hr_0
  change substLin (substLin01Env (encSymELL hd) (.var iHd)) (renLin (· + 2) lTerm) = lTerm at hl_0
  change substLin (substLin01Env (encSymELL hd) (.var iHd)) (renLin (· + 2) rTerm) = rTerm at hr_0
  rw [h0a, h0b, h0c, h0d, h0e, h0f, hl_0, hr_0]
  exact .refl _

private def stepDispatch4Out (n q' op : Nat)
    (lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn : ELLTerm) : ELLTerm :=
  if op = 1 then
    tuple4 (finAff n q') lTop lTail
      ((renLin (· + 1) hdFn).app
        ((((consOptLam.app (renLin (· + 1) rNE)).app (renLin (· + 1) rTopFn)).app
          (renLin (· + 1) rTail)).app (.var 0))).lam
  else if op = 2 then
    tuple4 (finAff n q') rTop
      ((renLin (· + 1) hdFn).app
        ((((consOptLam.app (renLin (· + 1) lNE)).app (renLin (· + 1) lTopFn)).app
          (renLin (· + 1) lTail)).app (.var 0))).lam
      rTail
  else if op = 3 then
    tuple4 (finAff n q') symBlank (((consOptLam.app lNE).app lTopFn).app lTail)
      (((consOptLam.app rNE).app rTopFn).app rTail)
  else if op = 4 then
    tuple4 (finAff n q') symZero (((consOptLam.app lNE).app lTopFn).app lTail)
      (((consOptLam.app rNE).app rTopFn).app rTail)
  else if op = 5 then
    tuple4 (finAff n q') symOne (((consOptLam.app lNE).app lTopFn).app lTail)
      (((consOptLam.app rNE).app rTopFn).app rTail)
  else
    tuple4 (finAff n q') hd (((consOptLam.app lNE).app lTopFn).app lTail)
      (((consOptLam.app rNE).app rTopFn).app rTail)

private theorem stepDispatch4_split3_op {n q' op : Nat} (hq' : q' < n) (hop : op < 6)
    (lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn : ELLTerm)
    (hlNE : LinScoped 0 lNE) (hlTop : LinScoped 0 lTop)
    (hrNE : LinScoped 0 rNE) (hrTop : LinScoped 0 rTop) (hhd : LinScoped 0 hd) :
    ELLSteps
      ((split3.app
        (((((stepDispatch4.app (finAff 6 op)).app (tuple4 lNE lTop lTopFn lTail)).app
          (tuple4 rNE rTop rTopFn rTail)).app hd).app hdFn)).app
        (tuple4 (finAff n q') (.var 2) (.var 1) (.var 0)).lam.lam.lam)
      (stepDispatch4Out n q' op lNE lTop lTopFn lTail rNE rTop rTopFn rTail hd hdFn) := by
  have hq'_0 : LinScoped 0 (finAff n q') := finAff_linScoped hq'
  have hsplit3_res :
      ∀ hdt lnt rnt : ELLTerm,
        LinScoped 0 hdt →
        ELLSteps
          ((split3.app (tuple3 hdt lnt rnt)).app
            (tuple4 (finAff n q') (.var 2) (.var 1) (.var 0)).lam.lam.lam)
          (tuple4 (finAff n q') hdt lnt rnt) := by
    intro hdt lnt rnt hhdt
    refine .trans (split3_reduces hdt lnt rnt _) ?_
    refine .trans (ellSteps_lam3 _ hdt lnt rnt) ?_
    simp only [tuple4, substLin_pair_eq, substLin_linScoped_zero hq'_0]
    rw [substLin_liftPow_substLin0Env_var_at 2 hdt, renLin_linScoped_zero hhdt,
      substLin_linScoped_zero hhdt, substLin_linScoped_zero hhdt,
      substLin_liftPow_substLin0Env_var_lt (k := 2) (i := 1) (by omega),
      substLin_liftPow_substLin0Env_var_at 1 lnt, substLin0Env_renLin1 rnt lnt,
      substLin_liftPow_substLin0Env_var_lt (k := 2) (i := 0) (by omega),
      substLin_liftPow_substLin0Env_var_lt (k := 1) (i := 0) (by omega)]
    exact .refl _
  revert hop
  rcases op with _ | _ | _ | _ | _ | _ | opk <;> intro hop
  · refine .trans (ellSteps_appL (ellSteps_appR (stepDispatch4_reduces (op := 0) hop lNE lTop lTopFn
      lTail rNE rTop rTopFn rTail hd hdFn hlNE hlTop hrNE hrTop hhd))) ?_
    exact hsplit3_res _ _ _ hhd
  · refine .trans (ellSteps_appL (ellSteps_appR (stepDispatch4_reduces (op := 1) hop lNE lTop lTopFn
      lTail rNE rTop rTopFn rTail hd hdFn hlNE hlTop hrNE hrTop hhd))) ?_
    exact hsplit3_res _ _ _ hlTop
  · refine .trans (ellSteps_appL (ellSteps_appR (stepDispatch4_reduces (op := 2) hop lNE lTop lTopFn
      lTail rNE rTop rTopFn rTail hd hdFn hlNE hlTop hrNE hrTop hhd))) ?_
    exact hsplit3_res _ _ _ hrTop
  · refine .trans (ellSteps_appL (ellSteps_appR (stepDispatch4_reduces (op := 3) hop lNE lTop lTopFn
      lTail rNE rTop rTopFn rTail hd hdFn hlNE hlTop hrNE hrTop hhd))) ?_
    exact hsplit3_res _ _ _ (encSymELL_linScoped none)
  · refine .trans (ellSteps_appL (ellSteps_appR (stepDispatch4_reduces (op := 4) hop lNE lTop lTopFn
      lTail rNE rTop rTopFn rTail hd hdFn hlNE hlTop hrNE hrTop hhd))) ?_
    exact hsplit3_res _ _ _ (encSymELL_linScoped (some false))
  · refine .trans (ellSteps_appL (ellSteps_appR (stepDispatch4_reduces (op := 5) hop lNE lTop lTopFn
      lTail rNE rTop rTopFn rTail hd hdFn hlNE hlTop hrNE hrTop hhd))) ?_
    exact hsplit3_res _ _ _ (encSymELL_linScoped (some true))
  · omega

private def nextConfigCaps (caps : List Nat) : List Nat :=
  caps.flatMap (fun _ => [0, 1, 2]) ++ [0, 1, 2, 0, 1, 2, 0, 1, 2]

private def stepLeftIdxs (op : Nat) (caps lIdxs : List Nat)
    (lTape : List BinaryMachine.Symbol) (hd : BinaryMachine.Symbol) : List Nat :=
  match op with
  | 1 => tapeTailIdxs lIdxs lTape
  | 2 => (3 * caps.length + symCap hd) :: optTailIdxs lIdxs lTape (3 * caps.length + 3)
  | _ => optTailIdxs lIdxs lTape (3 * caps.length + 3)

private def stepRightIdxs (op : Nat) (caps rIdxs : List Nat)
    (rTape : List BinaryMachine.Symbol) (hd : BinaryMachine.Symbol) : List Nat :=
  match op with
  | 1 => (3 * caps.length + symCap hd) :: optTailIdxs rIdxs rTape (3 * caps.length + 6)
  | 2 => tapeTailIdxs rIdxs rTape
  | _ => optTailIdxs rIdxs rTape (3 * caps.length + 6)

private theorem step_action_of_td (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs)
    (h1 : 1 ≤ (lookupTransDesc p q hd).2) (h5 : (lookupTransDesc p q hd).2 ≤ 5) :
    ∃ c1, BinaryMachine.step p c = some c1 ∧
      BinaryMachine.action (lookupTransDesc p q hd).2 c.2 = some c1.2 := by
  have htd := lookupTransDesc_spec p c (by rw [← hv.q_eq]; exact hv.q_lt)
  rw [← hv.q_eq, ← hv.hd_eq] at htd
  rcases htd with ⟨_, _, _, hstep⟩
  cases hs : BinaryMachine.step p c with
  | none => rw [hs] at hstep; omega
  | some c1 =>
      rw [hs] at hstep
      obtain ⟨_, _, hmap⟩ := hstep
      cases ha : BinaryMachine.action (lookupTransDesc p q hd).2 c.2 with
      | none => rw [ha] at hmap; cases hmap
      | some t' =>
          rw [ha, Option.map_some] at hmap
          injection hmap with hpair
          exact ⟨c1, rfl, by rw [← hpair]⟩

private theorem step_move1_spec (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs)
    (htd2 : (lookupTransDesc p q hd).2 = 1) :
    let c' := (BinaryMachine.step p c).getD c
    c'.2.1 = c.2.1.tail ∧ c'.2.2.1 = c.2.1.headD none ∧ c'.2.2.2 = hd :: c.2.2.2 := by
  obtain ⟨c1, hstep, hact⟩ := step_action_of_td p hv (by omega) (by omega)
  rw [htd2] at hact
  have hc' : (BinaryMachine.step p c).getD c = c1 := by simp only [hstep, Option.getD_some]
  rw [hc']
  rcases hc2 : c.2 with ⟨l, h, r⟩
  rw [hc2] at hact
  have hhd_eq : h = hd := by rw [hv.hd_eq, hc2]
  cases l with
  | nil =>
      simp only [BinaryMachine.action, ↓reduceIte, BinaryMachine.left, Option.some.injEq] at hact
      dsimp only; rw [← hact, hhd_eq]; exact ⟨rfl, rfl, rfl⟩
  | cons s0 ls =>
      simp only [BinaryMachine.action, ↓reduceIte, BinaryMachine.left, Option.some.injEq] at hact
      dsimp only; rw [← hact, hhd_eq]; exact ⟨rfl, rfl, rfl⟩

private theorem step_move2_spec (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs)
    (htd2 : (lookupTransDesc p q hd).2 = 2) :
    let c' := (BinaryMachine.step p c).getD c
    c'.2.1 = hd :: c.2.1 ∧ c'.2.2.1 = c.2.2.2.headD none ∧ c'.2.2.2 = c.2.2.2.tail := by
  obtain ⟨c1, hstep, hact⟩ := step_action_of_td p hv (by omega) (by omega)
  rw [htd2] at hact
  have hc' : (BinaryMachine.step p c).getD c = c1 := by simp only [hstep, Option.getD_some]
  rw [hc']
  rcases hc2 : c.2 with ⟨l, h, r⟩
  rw [hc2] at hact
  have hhd_eq : h = hd := by rw [hv.hd_eq, hc2]
  cases r with
  | nil =>
      simp only [BinaryMachine.action, Nat.reduceEqDiff, ↓reduceIte, BinaryMachine.right,
        Option.some.injEq] at hact
      dsimp only; rw [← hact, hhd_eq]; exact ⟨rfl, rfl, rfl⟩
  | cons s0 rs =>
      simp only [BinaryMachine.action, Nat.reduceEqDiff, ↓reduceIte, BinaryMachine.right,
        Option.some.injEq] at hact
      dsimp only; rw [← hact, hhd_eq]; exact ⟨rfl, rfl, rfl⟩

private theorem step_write_spec (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs)
    {w : Nat} (hw : w = 3 ∨ w = 4 ∨ w = 5) (htd2 : (lookupTransDesc p q hd).2 = w) :
    let c' := (BinaryMachine.step p c).getD c
    c'.2.1 = c.2.1 ∧ c'.2.2.2 = c.2.2.2 ∧
      c'.2.2.1 = match w with | 3 => none | 4 => some false | _ => some true := by
  obtain ⟨c1, hstep, hact⟩ := step_action_of_td p hv (by omega) (by omega)
  rw [htd2] at hact
  have hc' : (BinaryMachine.step p c).getD c = c1 := by simp only [hstep, Option.getD_some]
  rw [hc']
  rcases hc2 : c.2 with ⟨l, h, r⟩
  rw [hc2] at hact
  rcases hw with rfl | rfl | rfl <;>
    (simp only [BinaryMachine.action, Nat.reduceEqDiff, ↓reduceIte, BinaryMachine.write,
      Option.some.injEq] at hact
     dsimp only; rw [← hact]; exact ⟨rfl, rfl, rfl⟩)

private theorem consOptLam_push_var_reduces (idxs : List Nat) (syms : List BinaryMachine.Symbol)
    (idxBase iHd : Nat) :
    ELLSteps
      (((renLin (· + 1) (.var iHd)).app
        ((((consOptLam.app (renLin (· + 1) (if syms.isEmpty then ffAff else ttAff))).app
          (renLin (· + 1) (.var (idxBase + symCap (syms.headD none))))).app
            (renLin (· + 1) (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0)).lam)).app
              (.var 0))).lam)
      (applyIdxChain 1 (iHd :: optTailIdxs idxs syms idxBase) (.var 0)).lam := by
  cases syms with
  | nil =>
      have hstep := consOptLam_stepPush_reduces idxs [] idxBase iHd (.var (idxBase + symCap none))
      simpa only [List.isEmpty_nil, List.headD_nil, renLin] using hstep
  | cons s0 tl =>
      have hstep := consOptLam_stepPush_reduces idxs (s0 :: tl) idxBase iHd (.var 0)
      simpa only [List.isEmpty_cons, List.headD_cons, renLin] using hstep

private theorem stepAssembleFn_apply_reduces (p : BinaryMachine.Program)
    {c : BinaryMachine.Config} {q : Nat} {hd : BinaryMachine.Symbol}
    {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs)
    (b0 b1 b2 : ELLTerm)
    (hb0 : b0 = (((fStepLam none).app (.var 0)).app (.var 1)).app (.var 2))
    (hb1 : b1 = (((fStepLam (some false)).app (.var 0)).app (.var 1)).app (.var 2))
    (hb2 : b2 = (((fStepLam (some true)).app (.var 0)).app (.var 1)).app (.var 2)) :
    let L := caps.length
    let n := max p.length 1
    let lTerm :=
      (applyTermChain (lIdxs.map fun i => renLin (· + 1) (renLin (· + 3 * i)
        (match caps[i]?.getD 0 with | 0 => b0 | 1 => b1 | _ => b2))) (.var 0)).lam
    let rTerm :=
      (applyTermChain (rIdxs.map fun i => renLin (· + 1) (renLin (· + 3 * i)
        (match caps[i]?.getD 0 with | 0 => b0 | 1 => b1 | _ => b2))) (.var 0)).lam
    let cfgBody := tuple4 (finAff n q) (encSymELL hd) lTerm rTerm
    let td := lookupTransDesc p q hd
    let c' := (BinaryMachine.step p c).getD c
    ELLSteps
      (appList (stepAssembleFn p)
        [.var (3 * L + 8), .var (3 * L + 7), .var (3 * L + 6),
         .var (3 * L + 5), .var (3 * L + 4), .var (3 * L + 3),
         .var (3 * L + 2), .var (3 * L + 1), .var (3 * L), cfgBody])
      (tuple4 (finAff n td.1) (encSymELL c'.2.2.1)
        (applyIdxChain 1 (stepLeftIdxs td.2 caps lIdxs c.2.1 hd) (.var 0)).lam
        (applyIdxChain 1 (stepRightIdxs td.2 caps rIdxs c.2.2.2 hd) (.var 0)).lam) := by
  intro L n lTerm rTerm cfgBody td c'
  have htd_spec := lookupTransDesc_spec p c (by rw [← hv.q_eq]; exact hv.q_lt)
  rw [← hv.q_eq, ← hv.hd_eq] at htd_spec
  rcases htd_spec with ⟨_, htd1_lt, htd2_lt, _⟩
  refine .trans (stepAssemble_stage1_lam10 p L cfgBody) ?_
  refine .trans (stepAssemble_stage2_split4 p hv.q_lt hd lTerm rTerm) ?_
  refine .trans (stepAssemble_stage3_dupSym p hv.q_lt hd lTerm rTerm) ?_
  refine .trans (stepAssemble_stage4_lookup p hv.q_lt hd lTerm rTerm htd1_lt htd2_lt) ?_
  refine .trans (stepAssemble_stage5_symDup htd1_lt htd2_lt hd lTerm rTerm) ?_
  have hhd0 : LinScoped 0 (encSymELL hd) := encSymELL_linScoped hd
  have hl_idxs : ∀ i ∈ lIdxs, i < caps.length := fun i hi => hv.idxs_lt i (List.mem_append_left _ hi)
  have hr_idxs : ∀ i ∈ rIdxs, i < caps.length := fun i hi => hv.idxs_lt i (List.mem_append_right _ hi)
  have hL_unp := unpackTapeTerm_reduces caps lIdxs c.2.1 hv.left_eq hv.caps_lt hl_idxs (3 * L + 3)
  have hR_unp := unpackTapeTerm_reduces caps rIdxs c.2.2.2 hv.right_eq hv.caps_lt hr_idxs (3 * L + 6)
  rw [← hb0, ← hb1, ← hb2] at hL_unp hR_unp
  refine .trans (ellSteps_appL (ellSteps_appR (ellSteps_appL (ellSteps_appL (ellSteps_appL
    (ellSteps_appR hL_unp)))))) ?_
  refine .trans (ellSteps_appL (ellSteps_appR (ellSteps_appL (ellSteps_appL
    (ellSteps_appR hR_unp))))) ?_
  have hlNE0 : LinScoped 0 (if c.2.1.isEmpty then ffAff else ttAff) := by
    cases c.2.1 <;> [exact boolAff_linScoped false; exact boolAff_linScoped true]
  have hrNE0 : LinScoped 0 (if c.2.2.2.isEmpty then ffAff else ttAff) := by
    cases c.2.2.2 <;> [exact boolAff_linScoped false; exact boolAff_linScoped true]
  have hlTop0 : LinScoped 0 (encSymELL (c.2.1.headD none)) := encSymELL_linScoped _
  have hrTop0 : LinScoped 0 (encSymELL (c.2.2.2.headD none)) := encSymELL_linScoped _
  let iHd := 3 * L + symCap hd
  refine .trans (stepDispatch4_split3_op htd1_lt htd2_lt _ _ _ _ _ _ _ _
    (encSymELL hd) (.var iHd) hlNE0 hlTop0 hrNE0 hrTop0 hhd0) ?_
  have htd_spec' := lookupTransDesc_spec p c (by rw [← hv.q_eq]; exact hv.q_lt)
  rw [← hv.q_eq, ← hv.hd_eq] at htd_spec'
  have hl_unpack := consOptLam_unpack_var_reduces caps lIdxs c.2.1 hv.left_eq (3 * L + 3)
  have hr_unpack := consOptLam_unpack_var_reduces caps rIdxs c.2.2.2 hv.right_eq (3 * L + 6)
  have hr_push := consOptLam_push_var_reduces rIdxs c.2.2.2 (3 * L + 6) iHd
  have hl_push := consOptLam_push_var_reduces lIdxs c.2.1 (3 * L + 3) iHd
  dsimp only [td, c'] at *
  rcases htd2_val : (lookupTransDesc p q hd).2 with _ | _ | _ | _ | _ | _ | opk
  · -- `td.2 = 0`
    have hstep0 : BinaryMachine.step p c = none := by
      cases hs : BinaryMachine.step p c <;> [rfl; (rw [hs, htd2_val] at htd_spec'; omega)]
    have hc' : (BinaryMachine.step p c).getD c = c := by simp only [hstep0, Option.getD_none]
    have hhd' : ((BinaryMachine.step p c).getD c).2.2.1 = hd := by rw [hc', hv.hd_eq]
    rw [hhd']
    simp only [stepDispatch4Out, stepLeftIdxs, stepRightIdxs]
    exact ellSteps_pairR (ellSteps_pairR (ellSteps_pair hl_unpack hr_unpack))
  · -- `td.2 = 1`
    have hhd' := (step_move1_spec p hv htd2_val).2.1
    rw [hhd']; simp only [Nat.reduceAdd, stepDispatch4Out, stepLeftIdxs, stepRightIdxs]
    exact ellSteps_pairR (ellSteps_pairR (ellSteps_pairR hr_push))
  · -- `td.2 = 2`
    have hhd' := (step_move2_spec p hv htd2_val).2.1
    rw [hhd']; simp only [Nat.reduceAdd, stepDispatch4Out, stepLeftIdxs, stepRightIdxs]
    exact ellSteps_pairR (ellSteps_pairR (ellSteps_pair hl_push (.refl _)))
  · -- `td.2 = 3`
    have hhd' := (step_write_spec p hv (Or.inl rfl) htd2_val).2.2
    rw [hhd']; simp only [Nat.reduceAdd, stepDispatch4Out, stepLeftIdxs, stepRightIdxs]
    exact ellSteps_pairR (ellSteps_pairR (ellSteps_pair hl_unpack hr_unpack))
  · -- `td.2 = 4`
    have hhd' := (step_write_spec p hv (Or.inr (Or.inl rfl)) htd2_val).2.2
    rw [hhd']; simp only [Nat.reduceAdd, stepDispatch4Out, stepLeftIdxs, stepRightIdxs]
    exact ellSteps_pairR (ellSteps_pairR (ellSteps_pair hl_unpack hr_unpack))
  · -- `td.2 = 5`
    have hhd' := (step_write_spec p hv (Or.inr (Or.inr rfl)) htd2_val).2.2
    rw [hhd']; simp only [Nat.reduceAdd, stepDispatch4Out, stepLeftIdxs, stepRightIdxs]
    exact ellSteps_pairR (ellSteps_pairR (ellSteps_pair hl_unpack hr_unpack))
  · omega

private theorem optTailIdxs_next_map {caps idxs : List Nat} {syms : List BinaryMachine.Symbol}
    {b : Nat} (hb : b = 3 ∨ b = 6)
    (hmap : idxs.map (fun i => capToSym (caps[i]?.getD 0)) = syms)
    (hidxs : ∀ i ∈ idxs, i < caps.length) :
    let nc := nextConfigCaps caps
    (optTailIdxs idxs syms (3 * caps.length + b)).map
      (fun i => capToSym (nc[i]?.getD 0)) = syms := by
  intro nc
  cases syms with
  | nil => simp [optTailIdxs]
  | cons s tl =>
      simp only [optTailIdxs, List.map_cons]
      have hhd_sym : capToSym (nc[3 * caps.length + b + symCap s]?.getD 0) = s := by
        dsimp only [nc, nextConfigCaps]
        rw [Nat.add_assoc, caps_flatMap_tail_getElem?]
        rcases hb with rfl | rfl <;>
          rcases s with _ | x <;> [simp [symCap, capToSym]; cases x <;> simp [symCap, capToSym];
            simp [symCap, capToSym]; cases x <;> simp [symCap, capToSym]]
      exact congrArg₂ List.cons hhd_sym (tapeTailIdxs_map hmap hidxs)

private theorem tapeTailIdxs_lt_and_div {idxs : List Nat} {syms : List BinaryMachine.Symbol}
    {L j : Nat} (hidxs : ∀ i ∈ idxs, i < L) (hj : j ∈ tapeTailIdxs idxs syms) :
    j < 3 * L ∧ j / 3 ∈ idxs := by
  obtain ⟨i, hi, c, hc, rfl⟩ := tapeTailIdxs_mem idxs syms hj
  have hlt := hidxs i hi
  refine ⟨by omega, ?_⟩
  rwa [show (3 * i + c) / 3 = i by omega]

private theorem optTailIdxs_lt_and_mem {idxs : List Nat} {syms : List BinaryMachine.Symbol}
    {L b j : Nat} (hidxs : ∀ i ∈ idxs, i < L)
    (hj : j ∈ optTailIdxs idxs syms (3 * L + b)) :
    j < 3 * L + b + 3 ∧ ((j < 3 * L ∧ j / 3 ∈ idxs) ∨ (3 * L + b ≤ j ∧ j < 3 * L + b + 3)) := by
  cases syms with
  | nil => simp [optTailIdxs] at hj
  | cons s tl =>
      simp only [optTailIdxs, List.mem_cons] at hj
      rcases hj with rfl | htail
      · have hs := symCap_lt_three s
        exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      · obtain ⟨hlt, hdiv⟩ := tapeTailIdxs_lt_and_div hidxs htail
        exact ⟨by omega, Or.inl ⟨hlt, hdiv⟩⟩

private theorem nodup_optTailIdxs_next {idxs : List Nat} {syms : List BinaryMachine.Symbol}
    {L b : Nat} (hn : idxs.Nodup) (hidxs : ∀ i ∈ idxs, i < L) :
    (optTailIdxs idxs syms (3 * L + b)).Nodup := by
  cases syms with
  | nil => simp [optTailIdxs]
  | cons s tl =>
      simp only [optTailIdxs, List.nodup_cons]
      refine ⟨fun hmem => ?_, tapeTailIdxs_nodup idxs (s :: tl) hn⟩
      obtain ⟨hlt, _⟩ := tapeTailIdxs_lt_and_div hidxs hmem
      omega

private theorem validConfigState_move_ok
    {aIdxs bIdxs : List Nat} {aSyms bSyms : List BinaryMachine.Symbol}
    {L b newIdx : Nat} (ha_nodup : aIdxs.Nodup) (hb_nodup : bIdxs.Nodup)
    (hab_disj : ∀ i ∈ aIdxs, i ∉ bIdxs) (ha_lt : ∀ i ∈ aIdxs, i < L)
    (hb_lt : ∀ i ∈ bIdxs, i < L) (hb_lo : 3 ≤ b) (hb_hi : b ≤ 6)
    (hnew : 3 * L ≤ newIdx ∧ newIdx < 3 * L + 3) :
    (tapeTailIdxs aIdxs aSyms ++ (newIdx :: optTailIdxs bIdxs bSyms (3 * L + b))).Nodup ∧
      ∀ i ∈ tapeTailIdxs aIdxs aSyms ++ (newIdx :: optTailIdxs bIdxs bSyms (3 * L + b)),
        i < 3 * L + 9 := by
  refine ⟨List.nodup_append.mpr ⟨tapeTailIdxs_nodup aIdxs aSyms ha_nodup, ?_, fun j hj1 j2 hj2 heq => ?_⟩,
      fun i hi => ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_optTailIdxs_next hb_nodup hb_lt⟩
    obtain ⟨_, hB⟩ := optTailIdxs_lt_and_mem hb_lt hmem
    rcases hB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · subst heq
    obtain ⟨_, hd1⟩ := tapeTailIdxs_lt_and_div ha_lt hj1
    simp only [List.mem_cons] at hj2
    rcases hj2 with rfl | hmem
    · omega
    · obtain ⟨_, hB⟩ := optTailIdxs_lt_and_mem hb_lt hmem
      rcases hB with ⟨_, hd2⟩ | ⟨_, _⟩
      · exact hab_disj _ hd1 hd2
      · omega
  · simp only [List.mem_append, List.mem_cons] at hi
    rcases hi with h1 | rfl | h2
    · exact Nat.lt_trans (tapeTailIdxs_lt_and_div ha_lt h1).1 (by omega)
    · omega
    · exact Nat.lt_of_lt_of_le (optTailIdxs_lt_and_mem hb_lt h2).1 (by omega)

private theorem validConfigState_step (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs) :
    let td := lookupTransDesc p q hd
    let c' := (BinaryMachine.step p c).getD c
    ValidConfigState (max p.length 1) c' td.1 c'.2.2.1 (nextConfigCaps caps)
      (stepLeftIdxs td.2 caps lIdxs c.2.1 hd)
      (stepRightIdxs td.2 caps rIdxs c.2.2.2 hd) := by
  intro td c'
  have htd := lookupTransDesc_spec p c (by rw [← hv.q_eq]; exact hv.q_lt)
  rw [← hv.q_eq, ← hv.hd_eq] at htd
  rcases htd with ⟨htd1, htd1_lt, htd2_lt, hstep⟩
  have hL_len : (nextConfigCaps caps).length = 3 * caps.length + 9 := by
    simp only [nextConfigCaps, List.length_append, caps_flatMap_len, List.length_cons, List.length_nil]
  have hcaps_lt : ∀ k ∈ nextConfigCaps caps, k < 3 := by
    intro k hk
    simp only [nextConfigCaps, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with ⟨_, _, rfl | rfl | rfl⟩ | hk <;> omega
  have hl_nodup : lIdxs.Nodup := (List.nodup_append.mp hv.idxs_nodup).1
  have hr_nodup : rIdxs.Nodup := (List.nodup_append.mp hv.idxs_nodup).2.1
  have hlr_disj : ∀ i ∈ lIdxs, i ∉ rIdxs :=
    fun i hi1 hi2 => (List.nodup_append.mp hv.idxs_nodup).2.2 i hi1 i hi2 rfl
  have hl_lt : ∀ i ∈ lIdxs, i < caps.length := fun i hi => hv.idxs_lt i (List.mem_append_left _ hi)
  have hr_lt : ∀ i ∈ rIdxs, i < caps.length := fun i hi => hv.idxs_lt i (List.mem_append_right _ hi)
  have hsymCap :
      let nc := nextConfigCaps caps
      capToSym (nc[3 * caps.length + symCap hd]?.getD 0) = hd := by
    dsimp only [nextConfigCaps]
    rw [caps_flatMap_tail_getElem?]
    rcases hd with _ | b <;> [rfl; cases b <;> rfl]
  have hsymCap_lt := symCap_lt_three hd
  have hnodup_optPair :
      (optTailIdxs lIdxs c.2.1 (3 * caps.length + 3) ++
        optTailIdxs rIdxs c.2.2.2 (3 * caps.length + 6)).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_optTailIdxs_next hl_nodup hl_lt,
      nodup_optTailIdxs_next hr_nodup hr_lt, fun j hj1 j2 hj2 heq => ?_⟩
    subst heq
    obtain ⟨_, hL⟩ := optTailIdxs_lt_and_mem hl_lt hj1
    obtain ⟨_, hR⟩ := optTailIdxs_lt_and_mem hr_lt hj2
    rcases hL with ⟨_, hd1⟩ | ⟨_, _⟩ <;> rcases hR with ⟨_, hd2⟩ | ⟨_, _⟩
    · exact hlr_disj _ hd1 hd2
    · omega
    · omega
    · omega
  have hlt_optPair :
      ∀ i ∈ optTailIdxs lIdxs c.2.1 (3 * caps.length + 3) ++
        optTailIdxs rIdxs c.2.2.2 (3 * caps.length + 6), i < (nextConfigCaps caps).length := by
    intro i hi
    rw [hL_len]
    simp only [List.mem_append] at hi
    rcases hi with h1 | h2
    · exact Nat.lt_of_lt_of_le (optTailIdxs_lt_and_mem hl_lt h1).1 (by omega)
    · exact Nat.lt_of_lt_of_le (optTailIdxs_lt_and_mem hr_lt h2).1 (by omega)
  have hleft_opt := optTailIdxs_next_map (Or.inl rfl) hv.left_eq hl_lt
  have hright_opt := optTailIdxs_next_map (Or.inr rfl) hv.right_eq hr_lt
  have hleft_tail := tapeTailIdxs_map hv.left_eq hl_lt
  have hright_tail := tapeTailIdxs_map hv.right_eq hr_lt
  dsimp only [td, c'] at *
  rcases htd2_val : (lookupTransDesc p q hd).2 with _ | _ | _ | _ | _ | _ | opk
  · -- `0`
    have hstep0 : BinaryMachine.step p c = none := by
      cases hs : BinaryMachine.step p c <;> [rfl; (rw [hs, htd2_val] at hstep; omega)]
    have hc' : (BinaryMachine.step p c).getD c = c := by simp only [hstep0, Option.getD_none]
    simp only [stepLeftIdxs, stepRightIdxs]
    rw [hc']
    exact ⟨by rw [htd1, hc'], htd1_lt, rfl, hcaps_lt,
      hnodup_optPair, hlt_optPair, hleft_opt, hright_opt⟩
  · -- `1`
    obtain ⟨hl_eq, _, hr_eq⟩ := step_move1_spec p hv htd2_val
    simp only [Nat.reduceAdd, stepLeftIdxs, stepRightIdxs]
    have hok := validConfigState_move_ok (aSyms := c.2.1) (bSyms := c.2.2.2)
      (L := caps.length) (b := 6) (newIdx := 3 * caps.length + symCap hd)
      hl_nodup hr_nodup hlr_disj hl_lt hr_lt (by omega) (by omega)
      ⟨Nat.le_add_right _ _, by omega⟩
    refine ⟨htd1, htd1_lt, rfl, hcaps_lt, hok.1, fun i hi => by rw [hL_len]; exact hok.2 i hi,
      by rw [hl_eq]; exact hleft_tail, by rw [hr_eq, List.map_cons, hsymCap, hright_opt]⟩
  · -- `2`
    obtain ⟨hl_eq, _, hr_eq⟩ := step_move2_spec p hv htd2_val
    simp only [Nat.reduceAdd, stepLeftIdxs, stepRightIdxs]
    have hok := validConfigState_move_ok (aSyms := c.2.2.2) (bSyms := c.2.1)
      (L := caps.length) (b := 3) (newIdx := 3 * caps.length + symCap hd)
      hr_nodup hl_nodup (fun i hi hli => hlr_disj i hli hi) hr_lt hl_lt (by omega) (by omega)
      ⟨Nat.le_add_right _ _, by omega⟩
    refine ⟨htd1, htd1_lt, rfl, hcaps_lt, (List.perm_append_comm.nodup_iff).mp hok.1,
      fun i hi => by
        rw [hL_len]
        exact hok.2 i ((List.mem_append.mpr ((List.mem_append.mp hi).symm))),
      by rw [hl_eq, List.map_cons, hsymCap, hleft_opt], by rw [hr_eq]; exact hright_tail⟩
  · -- `3`
    obtain ⟨hl_eq, hr_eq, _⟩ := step_write_spec p hv (Or.inl rfl) htd2_val
    simp only [Nat.reduceAdd, stepLeftIdxs, stepRightIdxs]
    exact ⟨htd1, htd1_lt, rfl, hcaps_lt, hnodup_optPair, hlt_optPair,
      by rw [hl_eq]; exact hleft_opt, by rw [hr_eq]; exact hright_opt⟩
  · -- `4`
    obtain ⟨hl_eq, hr_eq, _⟩ := step_write_spec p hv (Or.inr (Or.inl rfl)) htd2_val
    simp only [Nat.reduceAdd, stepLeftIdxs, stepRightIdxs]
    exact ⟨htd1, htd1_lt, rfl, hcaps_lt, hnodup_optPair, hlt_optPair,
      by rw [hl_eq]; exact hleft_opt, by rw [hr_eq]; exact hright_opt⟩
  · -- `5`
    obtain ⟨hl_eq, hr_eq, _⟩ := step_write_spec p hv (Or.inr (Or.inr rfl)) htd2_val
    simp only [Nat.reduceAdd, stepLeftIdxs, stepRightIdxs]
    exact ⟨htd1, htd1_lt, rfl, hcaps_lt, hnodup_optPair, hlt_optPair,
      by rw [hl_eq]; exact hleft_opt, by rw [hr_eq]; exact hright_opt⟩
  · omega

/-- Single physical `BinaryMachine` step simulation: `stepConfigELL p` advances any valid
encoded configuration `(encConfigCaps (max p.length 1) q hd caps lIdxs rIdxs)` to a valid
encoded configuration for `(BinaryMachine.step p c).getD c`. -/
theorem stepConfigELL_reduces (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs) :
    ∃ q' hd' caps' lIdxs' rIdxs',
      ELLSteps ((stepConfigELL p).app (encConfigCaps (max p.length 1) q hd caps lIdxs rIdxs))
        (encConfigCaps (max p.length 1) q' hd' caps' lIdxs' rIdxs') ∧
      ValidConfigState (max p.length 1) ((BinaryMachine.step p c).getD c)
        q' hd' caps' lIdxs' rIdxs' := by
  let td := lookupTransDesc p q hd
  let c' := (BinaryMachine.step p c).getD c
  refine ⟨td.1, c'.2.2.1, nextConfigCaps caps,
    stepLeftIdxs td.2 caps lIdxs c.2.1 hd, stepRightIdxs td.2 caps rIdxs c.2.2.2 hd, ?_,
    validConfigState_step p hv⟩
  have hcfg_lin : LinScoped 0 (encConfigCaps (max p.length 1) q hd caps lIdxs rIdxs) :=
    hasType_linScoped (encConfigCaps_typed hv (Δ := []) (Γ := []))
  unfold stepConfigELL
  refine .head (.beta (.betaLam _ _)) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, fStepBox,
    renLin_linScoped_zero hcfg_lin, renBang_encConfigCaps hv.caps_lt]
  refine ellSteps_tlam (ellSteps_lam (ellSteps_lam (ellSteps_lam
    (ellSteps_letBangR (ellSteps_letBangR (ellSteps_letBangR ?_))))))
  have hb0_ty : BoxScoped (fStepBox none) :=
    hasType_boxScoped (fStepBox_typed none (Δ := [.lolli .one .one, .lolli .one .one, .lolli .one .one])
      (Γ := []) rfl rfl rfl)
  have hb1_ty : BoxScoped (fStepBox (some false)) :=
    hasType_boxScoped (fStepBox_typed (some false)
      (Δ := [.lolli .one .one, .lolli .one .one, .lolli .one .one]) (Γ := []) rfl rfl rfl)
  have hb2_ty : BoxScoped (fStepBox (some true)) :=
    hasType_boxScoped (fStepBox_typed (some true)
      (Δ := [.lolli .one .one, .lolli .one .one, .lolli .one .one]) (Γ := []) rfl rfl rfl)
  dsimp only [BoxScoped, fStepBox, List.length_cons, List.length_nil, Nat.zero_add] at hb0_ty hb1_ty hb2_ty
  have hboxes := encConfigCaps_apply_boxes hv [0, 1, 2]
    ((((fStepLam none).app (.var 0)).app (.var 1)).app (.var 2))
    ((((fStepLam (some false)).app (.var 0)).app (.var 1)).app (.var 2))
    ((((fStepLam (some true)).app (.var 0)).app (.var 1)).app (.var 2))
    hb0_ty hb1_ty hb2_ty
  refine .trans (ellSteps_letBangL hboxes) ?_
  refine .head (.beta (.betaBang _ _ _)) ?_
  dsimp only [substBang0]
  rw [expandBang_stepConfigELL p caps _]
  refine ellSteps_boxBody ?_
  dsimp only [td, c']
  exact stepAssembleFn_apply_reduces p hv
    ((((fStepLam none).app (.var 0)).app (.var 1)).app (.var 2))
    ((((fStepLam (some false)).app (.var 0)).app (.var 1)).app (.var 2))
    ((((fStepLam (some true)).app (.var 0)).app (.var 1)).app (.var 2))
    rfl rfl rfl

/-- Iterating `stepConfigELL p` `k` times simulates `BinaryMachine.boundedRun p k c` at config level. -/
theorem stepConfigELL_iter_reduces (p : BinaryMachine.Program) (k : Nat)
    {c : BinaryMachine.Config} {q : Nat} {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs) :
    ∃ q' hd' caps' lIdxs' rIdxs',
      ELLSteps
        (iterApp (stepConfigELL p) k (encConfigCaps (max p.length 1) q hd caps lIdxs rIdxs))
        (encConfigCaps (max p.length 1) q' hd' caps' lIdxs' rIdxs') ∧
      ValidConfigState (max p.length 1) (BinaryMachine.boundedRun p k c).1
        q' hd' caps' lIdxs' rIdxs' := by
  induction k generalizing c q hd caps lIdxs rIdxs with
  | zero =>
      exact ⟨q, hd, caps, lIdxs, rIdxs, .refl _, hv⟩
  | succ k ih =>
      obtain ⟨q1, hd1, caps1, l1, r1, h1, hv1⟩ := ih hv
      obtain ⟨q2, hd2, caps2, l2, r2, h2, hv2⟩ := stepConfigELL_reduces p hv1
      refine ⟨q2, hd2, caps2, l2, r2, .trans (ellSteps_appR h1) h2, ?_⟩
      cases hs : BinaryMachine.step p (BinaryMachine.boundedRun p k c).1 <;>
        simpa only [BinaryMachine.boundedRun_succ, BinaryMachine.tick, hs,
          Option.getD_none, Option.getD_some] using hv2

end PNP.ElementaryLinearLogic

