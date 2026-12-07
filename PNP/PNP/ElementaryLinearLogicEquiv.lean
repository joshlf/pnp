import PNP.ElementaryLinearLogicComplete
import PNP.ElementaryLinearLogicRoundStep
import PNP.HeytingFPBinaryBridge
import PNP.WilkieParisExpIndependence
import PNP.StatmanOrevkovNonelementarySpeedup

/-!
# Exact `ELL2 = ELEMENTARY` Characterization & Three-Regime Cut-Elimination Synthesis

This module completes the Girard (1998) / Danos–Joinet (2003) characterization of Kalmár
elementary-time computation via second-order Elementary Linear Logic (`ELL2`) on physical
3-symbol `BinaryMachine` transducers (`PNP.BinaryMachine`).

## Main Results

1. **Physical `BinaryMachine` Elementary Time (`BMElementaryFn`, `BMElementaryBoolFn`):**
   Defines concrete clocked `BinaryMachine` word functions (`evalTransducer`) and deciders
   (`BinaryMachine.evaluate`) within `iterExp depth (|x| + shift)` physical transitions.
2. **Completeness (`bmElementaryFn_implies_ellComputable`, `bmElementaryBoolFn_implies_ellComputable`):**
   Constructs `extractOutputELL : configELLTy n ⊸ !(!Word_ELL)` (and `extractHeadELL`), lifts the
   elementary clock `iterExp depth (|w| + shift)` via `iterExpELL` and `mapBangPow1`/`mapBangPow2`,
   and proves every `BMElementaryFn` (and `BMElementaryBoolFn`) is `ELLComputable`.
3. **Soundness & Exact Equivalence (`ellComputable_implies_bmElementaryFn`, `ellComputable_iff_bmElementaryFn`):**
   Encodes Church words (`encChurchWordW`), simulates `roundStep` via `roundStepW` in
   `CorePolyTimeFn` up to the elementary normalization clock `padElemSProg`, decodes normal
   `!^d Word_ELL` outputs (`decBoxedWordW`), and establishes `ELLComputable f ↔ BMElementaryFn f`
   (`ELL2 = ELEMENTARY`) alongside the three-regime synthesis `ell_bounded_arith_three_regimes_synthesis`.

Credit note: Standard Linear Logic formalizations such as Olivier Laurent's Coq `Yalla` library
treat untimed / unstratified Linear Logic without `ELL` elementary normalization bounds or
`BinaryMachine` computational equivalence.
-/

namespace PNP.ElementaryLinearLogic

open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

/-! ### Part 1: Physical `BinaryMachine` Elementary Time & Completeness (`BMElementaryFn → ELLComputable`) -/

/-- Concrete physical `BinaryMachine` decider witness using `BinaryMachine.evaluate` within
`iterExp depth (|x| + shift)` transitions. -/
structure BMElementaryDeciderWitness (L : Word → Bool) where
  -- Finite 3-symbol transition table.
  prog : BinaryMachine.Program
  -- Constant exponential tower height independent of input word `x`.
  depth : Nat
  -- Constant additive shift inside the elementary clock `iterExp depth (|x| + shift)`.
  shift : Nat
  -- Decider correctness under `BinaryMachine.evaluate`.
  spec : ∀ x : Word,
    BinaryMachine.evaluate prog x (iterExp depth (x.length + shift)) = some (L x)

/-- Kalmár elementary-time decidable predicates via `BinaryMachine.evaluate`. -/
def BMElementaryBoolFn (L : Word → Bool) : Prop :=
  Nonempty (BMElementaryDeciderWitness L)

/-! #### Box-Tower & Congruence Helpers -/

private theorem bangPow_bang (k : Nat) (A : ELLTy) : bangPow k (.bang A) = bangPow (k + 1) A := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bangPow, ih]

private theorem boxPow_box (k : Nat) (t : ELLTerm) : boxPow k (.box [] t) = boxPow (k + 1) t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [boxPow, ih]

private theorem bangPow_bangPow (k m : Nat) (A : ELLTy) :
    bangPow k (bangPow m A) = bangPow (k + m) A := by
  induction k with
  | zero => simp only [bangPow, Nat.zero_add]
  | succ k ih => simp only [bangPow, ih, Nat.succ_add]

private theorem boxPow_boxPow (k m : Nat) (t : ELLTerm) :
    boxPow k (boxPow m t) = boxPow (k + m) t := by
  induction k with
  | zero => simp only [boxPow, Nat.zero_add]
  | succ k ih => simp only [boxPow, ih, Nat.succ_add]

private theorem ellSteps_letUnitL {u u' t : ELLTerm} (h : ELLSteps u u') :
    ELLSteps (.letUnit u t) (.letUnit u' t) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih =>
      cases hs with
      | beta hb => exact .head (.beta (.letUnitL hb)) ih
      | comm hc => exact .head (.comm (.letUnitL hc)) ih

private theorem ellSteps_letUnit_unit {t r : ELLTerm} (h : ELLSteps t r) :
    ELLSteps (.letUnit .unit t) r :=
  .head (.beta (.betaUnit _)) h

private theorem substLin0_letBang (u e b : ELLTerm) :
    substLin0 u (.letBang e b) =
      .letBang (substLin0 u e) (substLin (shiftBangLinSubst (substLin0Env u)) b) := rfl

private theorem linScoped_mono :
    ∀ {m n : Nat}, m ≤ n → ∀ {t : ELLTerm}, LinScoped m t → LinScoped n t := by
  intro m n hmn t
  induction t generalizing m n with
  | var i => intro h; exact Nat.lt_of_lt_of_le h hmn
  | lam _ ih => intro h; exact ih (Nat.add_le_add_right hmn 1) h
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | letUnit _ _ ih1 ih2 | letBang _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 hmn h.1, ih2 hmn h.2⟩
  | letPair _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 hmn h.1, ih2 (Nat.add_le_add_right hmn 2) h.2⟩
  | tlam _ ih | tapp _ ih => intro h; exact ih hmn h
  | unit | box _ _ => intro h; exact h

private theorem splitEmptyLeft : ∀ Γ : List (Option ELLTy), CtxSplit Γ (emptyLike Γ) Γ
  | [] => .nil
  | none :: Γ => .none (splitEmptyLeft Γ)
  | some _ :: Γ => .right (splitEmptyLeft Γ)

private theorem hasType_app_closed {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {f u : ELLTerm} {A B : ELLTy}
    (hf : HasType Δ Γ f (.lolli A B)) (hu : HasType Δ (emptyLike Γ) u A) :
    HasType Δ Γ (.app f u) B :=
  .app (splitEmptyRight Γ) hf hu

private theorem hasType_closed_app {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {f u : ELLTerm} {A B : ELLTy}
    (hf : HasType Δ (emptyLike Γ) f (.lolli A B)) (hu : HasType Δ Γ u A) :
    HasType Δ Γ (.app f u) B :=
  .app (splitEmptyLeft Γ) hf hu

private theorem renLin_add_zero (t : ELLTerm) : renLin (fun x => x + 0) t = t := by
  have hid : (fun x : Nat => x + 0) = id := funext Nat.add_zero
  rw [hid, renLin_id]

private theorem substLin_lift4_noop {t : ELLTerm} (ht : LinScoped 4 t) (σ : Nat → ELLTerm) :
    substLin (liftLinSubst (liftLinSubst (liftLinSubst (liftLinSubst σ)))) t = t :=
  (substLin_congr_scoped ht (fun i hi => by
    rcases i with _ | _ | _ | _ | j <;> first | rfl | omega) (ρ₂ := .var)).trans
    (substLin_var t)

private theorem linScoped1_applyTermChain {fs : List ELLTerm} (hfs : ∀ f ∈ fs, LinScoped 0 f) :
    LinScoped 1 (applyTermChain fs (.var 0)) := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons f fs ih =>
      exact ⟨linScoped_mono (Nat.zero_le 1) (hfs f List.mem_cons_self),
        ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))⟩

private theorem linScoped_appList {n : Nat} {f : ELLTerm} {xs : List ELLTerm}
    (hf : LinScoped n f) (hxs : ∀ x ∈ xs, LinScoped n x) :
    LinScoped n (appList f xs) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
      exact ih ⟨hf, hxs x List.mem_cons_self⟩
        (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem arrowRepeat_substTy0_one (n : Nat) :
    substTy0 .one (arrowRepeat n (.tvar 0) (.tvar 0)) = arrowRepeat n .one .one := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change ELLTy.lolli .one (substTy0 .one (arrowRepeat k (.tvar 0) (.tvar 0))) =
        ELLTy.lolli .one (arrowRepeat k .one .one)
      rw [ih]

/-! #### Output Extractor `extractOutputELL : configELLTy n ⊸ bangPow 2 wordELLTy` -/

private def extBlankBody : ELLTerm :=
  .lam (.letBang (.var 0) (.box [] (churchWordELL [])))

private def extBitBody (b : Bool) : ELLTerm :=
  .lam (.letBang (.var 0) (.box [0] (.app (prependBitELL b) (.var 0))))

private theorem extBlankBody_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ extBlankBody (.lolli (.bang wordELLTy) (.bang wordELLTy)) :=
  hasType_weaken_empty (.lam (.letBang (.left .nil) (.var rfl)
    (.box .nil (churchWordELL_typed []))))

private theorem extBitBody_typed (b : Bool) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (extBitBody b) (.lolli (.bang wordELLTy) (.bang wordELLTy)) :=
  hasType_weaken_empty (.lam (.letBang (.left .nil) (.var rfl)
    (.box (.cons rfl .nil) (.app (.right .nil)
      (hasType_weaken_empty (prependBitELL_typed b)) (.var rfl)))))

private theorem extBlankBody_reduces (xs : List Nat) (body : ELLTerm) :
    ELLSteps (.app extBlankBody (.box xs body)) (.box [] (churchWordELL [])) := by
  refine ellSteps_app_lam ?_
  rw [substLin0_letBang]
  dsimp only [substLin]
  refine ellSteps_letBang_box ?_
  simp only [substBang0, substBangPar, expandBangListAux]
  rw [substLin_zero (hasType_scoped (churchWordELL_typed [] (Δ := []) (Γ := []))).1]
  exact .refl _

private theorem extBitBody_reduces (b : Bool) (w : Word) :
    ELLSteps (.app (extBitBody b) (.box [] (churchWordELL w))) (.box [] (churchWordELL (b :: w))) := by
  refine ellSteps_app_lam ?_
  rw [substLin0_letBang]
  dsimp only [substLin]
  refine ellSteps_letBang_box ?_
  simp only [substBang0, substBangPar, expandBangListAux, substBang0Env, listToLinSubst,
    List.getElem?_cons_zero, Option.getD_some, renLin_zero (hasType_scoped
      (churchWordELL_typed w (Δ := []) (Γ := []))).1, substLin,
    substLin_zero (hasType_scoped (prependBitELL_typed b)).1]
  exact ellSteps_boxBody (prependBitELL_reduces b w)

private def extractInner (n : Nat) : ELLTerm :=
  .letUnit (appList (.tapp (.var 3)) (List.replicate n .unit))
    (.letBang (.app (.var 1) (.box [] (churchWordELL [])))
      (.app (.app (.app (.app (.tapp (.var 2))
        extBlankBody) (extBitBody false)) (extBitBody true))
        (.app (.var 0) (.box [] (churchWordELL [])))))

private theorem extractInner_typed (n : Nat) {Δ : List ELLTy} :
    HasType Δ
      [some (.lolli (.bang wordELLTy) (.bang wordELLTy)),
       some (.lolli (.bang wordELLTy) (.bang wordELLTy)),
       some symAffTy,
       some (finAffTy n),
       none]
      (extractInner n) (.bang wordELLTy) := by
  unfold extractInner
  refine .letUnit (.right (.right (.right (.left (.none .nil))))) ?_ ?_
  · refine hasType_appList_closed ?_ (fun a ha => by
      simp only [List.mem_replicate] at ha
      rw [ha.2]
      exact .unit)
    rw [List.length_replicate, ← arrowRepeat_substTy0_one n]
    exact .tapp (.var (i := 3) rfl)
  · refine .letBang (A := wordELLTy) (.right (.left (.right (.none (.none .nil))))) ?_ ?_
    · exact hasType_app_closed (.var (i := 1) rfl) (boxPow_typed 1 (churchWordELL_typed []))
    · refine .app (A := .bang wordELLTy) (.right (.none (.left (.none (.none .nil))))) ?_ ?_
      · refine hasType_app_closed (hasType_app_closed (hasType_app_closed ?_
          extBlankBody_typed) (extBitBody_typed false)) (extBitBody_typed true)
        have ht2 : HasType (wordELLTy :: Δ) [none, none, some symAffTy, none, none] (.var 2) symAffTy :=
          .var rfl
        simpa only [symAffTy, substTy0, substTy, liftTySubst, substTy0Env] using
          HasType.tapp (B := .lolli (.bang wordELLTy) (.bang wordELLTy)) ht2
      · exact hasType_app_closed (.var (i := 0) rfl) (boxPow_typed 1 (churchWordELL_typed []))

/-- Pure `ELL2` configuration output extractor `extractOutputELL n` of type
`configELLTy n ⊸ !(!Word_ELL)`. -/
def extractOutputELL (n : Nat) : ELLTerm :=
  .lam (.letBang
    (.app (.app (.app (.tapp (.var 0))
      (.box [] extBlankBody)) (.box [] (extBitBody false))) (.box [] (extBitBody true)))
    (.box [0] (.app (.app split4 (.var 0)) (.lam (.lam (.lam (.lam (extractInner n))))))))

/-- `extractOutputELL n` is closed and well-typed at `configELLTy n ⊸ bangPow 2 wordELLTy`. -/
theorem extractOutputELL_typed (n : Nat) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (extractOutputELL n) (.lolli (configELLTy n) (bangPow 2 wordELLTy)) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam (.letBang (A := configBodyTy n (.bang wordELLTy)) (.left .nil) ?_ ?_)
  · have htap : HasType [] [some (configELLTy n)] (.tapp (.var 0))
        (substTy0 (.bang wordELLTy) (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
            (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (configBodyTy n (.tvar 0))))))) :=
      .tapp (.var rfl)
    have hty_eq : substTy0 (.bang wordELLTy) (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (configBodyTy n (.tvar 0)))))) =
        .lolli (.bang (.lolli (.bang wordELLTy) (.bang wordELLTy)))
          (.lolli (.bang (.lolli (.bang wordELLTy) (.bang wordELLTy)))
            (.lolli (.bang (.lolli (.bang wordELLTy) (.bang wordELLTy)))
              (.bang (configBodyTy n (.bang wordELLTy))))) := by
      simp only [configBodyTy, tuple4Ty, substTy0, substTy, substTy0Env,
        substTy_finAffTy, substTy_symAffTy]
    rw [hty_eq] at htap
    exact hasType_app_closed (hasType_app_closed (hasType_app_closed htap
      (.box .nil extBlankBody_typed)) (.box .nil (extBitBody_typed false)))
      (.box .nil (extBitBody_typed true))
  · refine .box (.cons rfl .nil) ?_
    refine .app (A := .lolli (finAffTy n) (.lolli symAffTy
      (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy))
        (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.bang wordELLTy)))))
      (.left .nil) (.app (A := tuple4Ty (finAffTy n) symAffTy
        (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.lolli (.bang wordELLTy) (.bang wordELLTy)))
        (B := .lolli (.lolli (finAffTy n) (.lolli symAffTy
          (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy))
            (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.bang wordELLTy)))))
          (.bang wordELLTy))
        (.right .nil) ?_ (.var (A := configBodyTy n (.bang wordELLTy)) rfl)) ?_
    · exact hasType_weaken_empty (split4_typed (finAffTy n) symAffTy
        (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.lolli (.bang wordELLTy) (.bang wordELLTy))
        (.bang wordELLTy))
    · exact .lam (.lam (.lam (.lam (extractInner_typed n))))

private theorem substBangPar_extBlankBody (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    substBangPar θ extBlankBody = extBlankBody := by
  simp only [extBlankBody, substBangPar, expandBangListAux]
  rw [substLin_zero (hasType_scoped (churchWordELL_typed [] (Δ := []) (Γ := []))).1]

private theorem substBangPar_extBitBody (θ : Nat → Sum Nat (List Nat × ELLTerm)) (b : Bool) :
    substBangPar θ (extBitBody b) = extBitBody b := by
  simp only [extBitBody, substBangPar, expandBangListAux, liftBangSubst, listToLinSubst,
    List.getElem?_cons_zero, Option.getD_some, substLin,
    substLin_zero (hasType_scoped (prependBitELL_typed b)).1]

private theorem substBangPar_encSymELL (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (s : BinaryMachine.Symbol) : substBangPar θ (encSymELL s) = encSymELL s := by
  rcases s with _ | (_ | _) <;> rfl

private theorem substBangPar_applyTermChain (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (fs : List ELLTerm) (hfs : ∀ f ∈ fs, substBangPar θ f = f) (a : ELLTerm) :
    substBangPar θ (applyTermChain fs a) = applyTermChain fs (substBangPar θ a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [applyTermChain, substBangPar, hfs f List.mem_cons_self,
        ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))]

private theorem substLin_applyTermChain (σ : Nat → ELLTerm) (fs : List ELLTerm)
    (hfs : ∀ f ∈ fs, LinScoped 0 f) (a : ELLTerm) :
    substLin σ (applyTermChain fs a) = applyTermChain fs (substLin σ a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [applyTermChain, substLin, substLin_zero (hfs f List.mem_cons_self),
        ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))]

private theorem substLin_appList (σ : Nat → ELLTerm) (f : ELLTerm) (args : List ELLTerm) :
    substLin σ (appList f args) = appList (substLin σ f) (args.map (substLin σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => simp only [appList, List.map_cons, ih, substLin]

private theorem extractTape_applyTermChain (caps idxs : List Nat) (syms : List BinaryMachine.Symbol)
    (hmap : idxs.map (fun i => capToSym (caps[i]?.getD 0)) = syms) :
    ELLSteps
      (applyTermChain
        (idxs.map fun i => match caps[i]?.getD 0 with
          | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true)
        (.box [] (churchWordELL [])))
      (.box [] (churchWordELL (readTapePrefix syms))) := by
  induction idxs generalizing syms with
  | nil =>
      cases syms with
      | nil => exact .refl _
      | cons _ _ => simp only [List.map_nil] at hmap; cases hmap
  | cons i is ih =>
      cases syms with
      | nil => simp only [List.map_cons] at hmap; cases hmap
      | cons s ss =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hih := ih ss hmap.2
          simp only [List.map_cons, applyTermChain]
          have hstep := ellSteps_appR
            (t := match caps[i]?.getD 0 with
              | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) hih
          cases hcs : caps[i]?.getD 0 with
          | zero =>
              have hs : s = none := by rw [← hmap.1, hcs]; rfl
              rw [hs]
              rw [hcs] at hstep
              exact hstep.trans (extBlankBody_reduces [] (churchWordELL (readTapePrefix ss)))
          | succ k =>
              cases k with
              | zero =>
                  have hs : s = some false := by rw [← hmap.1, hcs]; rfl
                  rw [hs]
                  rw [hcs] at hstep
                  exact hstep.trans (extBitBody_reduces false (readTapePrefix ss))
              | succ _ =>
                  have hs : s = some true := by rw [← hmap.1, hcs]; rfl
                  rw [hs]
                  rw [hcs] at hstep
                  exact hstep.trans (extBitBody_reduces true (readTapePrefix ss))

private theorem encSymELL_apply_extract (s : BinaryMachine.Symbol) (w : Word) :
    ELLSteps
      (.app (.app (.app (.app (.tapp (encSymELL s))
        extBlankBody) (extBitBody false)) (extBitBody true)) (.box [] (churchWordELL w)))
      (.box [] (churchWordELL (readTapePrefix (s :: w.map some)))) := by
  have hb0 : LinScoped 0 extBlankBody := (hasType_scoped (extBlankBody_typed (Δ := []) (Γ := []))).1
  have hb1 : LinScoped 0 (extBitBody false) :=
    (hasType_scoped (extBitBody_typed false (Δ := []) (Γ := []))).1
  have hb2 : LinScoped 0 (extBitBody true) :=
    (hasType_scoped (extBitBody_typed true (Δ := []) (Γ := []))).1
  have hcw : LinScoped 0 (churchWordELL w) :=
    (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1
  have hw_read : readTapePrefix (w.map some) = w := by
    clear hcw
    induction w with
    | nil => rfl
    | cons b bs ih => cases b <;> simp only [List.map_cons, readTapePrefix, ih]
  rcases s with _ | b
  · refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
      (ellSteps_tapp_tlam (Star.refl _)))))) ?_
    refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))) ?_
    simp only [substLin0, substLin]
    refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
    simp only [substLin0, substLin]
    refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
    simp only [substLin0]
    exact extBlankBody_reduces [] (churchWordELL w)
  · cases b
    · refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
        (ellSteps_tapp_tlam (Star.refl _)))))) ?_
      refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))) ?_
      simp only [substLin0, substLin]
      refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
      simp only [substLin0, substLin]
      refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
      simp only [substLin0]
      simp only [readTapePrefix, hw_read]
      exact extBitBody_reduces false w
    · refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL
        (ellSteps_tapp_tlam (Star.refl _)))))) ?_
      refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))) ?_
      simp only [substLin0, substLin]
      refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
      simp only [substLin0, substLin]
      refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
      simp only [substLin0]
      simp only [readTapePrefix, hw_read]
      exact extBitBody_reduces true w

private theorem renBang_applyTermChain (ξ : Nat → Nat) (fs : List ELLTerm) (base : ELLTerm) :
    renBang ξ (applyTermChain fs base) = applyTermChain (fs.map (renBang ξ)) (renBang ξ base) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, applyTermChain, renBang, ih]

private theorem renBang_encSymELL (ξ : Nat → Nat) (s : BinaryMachine.Symbol) :
    renBang ξ (encSymELL s) = encSymELL s := by
  rcases s with _ | b
  · rfl
  · cases b <;> rfl

private theorem renBang_extBlankBody (ξ : Nat → Nat) :
    renBang ξ extBlankBody = extBlankBody := rfl

private theorem renBang_extBitBody (ξ : Nat → Nat) (b : Bool) :
    renBang ξ (extBitBody b) = extBitBody b := rfl

private theorem extractInner_apply_reduces {n : Nat} {c : BinaryMachine.Config} {q : Nat}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs) :
    let lFs := lIdxs.map fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true
    let rFs := rIdxs.map fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true
    ELLSteps
      (.app (.app (.app (.app (.lam (.lam (.lam (.lam (extractInner n)))))
        (finAff n q)) (encSymELL hd))
          (.lam (applyTermChain lFs (.var 0))))
          (.lam (applyTermChain rFs (.var 0))))
      (.box [] (churchWordELL (tapeWord c.2))) := by
  intro lFs rFs
  have hb0 : LinScoped 0 extBlankBody := (hasType_scoped (extBlankBody_typed (Δ := []) (Γ := []))).1
  have hb1 : LinScoped 0 (extBitBody false) :=
    (hasType_scoped (extBitBody_typed false (Δ := []) (Γ := []))).1
  have hb2 : LinScoped 0 (extBitBody true) :=
    (hasType_scoped (extBitBody_typed true (Δ := []) (Γ := []))).1
  have hcw0 : LinScoped 0 (churchWordELL []) :=
    (hasType_scoped (churchWordELL_typed [] (Δ := []) (Γ := []))).1
  have hLfs : ∀ f ∈ lFs, LinScoped 0 f := fun f hf => by
    simp only [lFs, List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
    cases caps[i]?.getD 0 with | zero => exact hb0 | succ k => cases k <;> [exact hb1; exact hb2]
  have hRfs : ∀ f ∈ rFs, LinScoped 0 f := fun f hf => by
    simp only [rFs, List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
    cases caps[i]?.getD 0 with | zero => exact hb0 | succ k => cases k <;> [exact hb1; exact hb2]
  have hlLam : LinScoped 0 (.lam (applyTermChain lFs (.var 0))) := linScoped1_applyTermChain hLfs
  have hrLam : LinScoped 0 (.lam (applyTermChain rFs (.var 0))) := linScoped1_applyTermChain hRfs
  have hq0 : LinScoped 0 (finAff n q) := (hasType_scoped (finAff_typed hv.q_lt (Δ := []) (Γ := []))).1
  have hhd0 : LinScoped 0 (encSymELL hd) := (hasType_scoped (encSymELL_typed hd (Δ := []) (Γ := []))).1
  have harg0 : LinScoped 0 (appList (.tapp (finAff n q)) (List.replicate n .unit)) :=
    linScoped_appList hq0 (fun a ha => by simp only [List.mem_replicate] at ha; rw [ha.2]; trivial)
  have hren_r : renBang (· + 1) (.lam (applyTermChain rFs (.var 0))) =
      .lam (applyTermChain rFs (.var 0)) := by
    simp only [renBang, renBang_applyTermChain]
    have hmap : rFs.map (renBang (· + 1)) = rFs := by
      rw [List.map_congr_left (g := id) (fun f hf => by
        simp only [rFs, List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
        cases caps[i]?.getD 0 with
        | zero => exact renBang_extBlankBody _
        | succ k => cases k <;> exact renBang_extBitBody _ _), List.map_id]
    rw [hmap]
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))) ?_
  dsimp only [extractInner, substLin0]
  simp only [substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin, renBang,
    substLin_appList, List.map_replicate, renLin_zero hq0, substLin_zero hb0, substLin_zero hb1,
    substLin_zero hb2]
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin, renBang,
    substLin_zero harg0, renLin_zero hhd0, renBang_encSymELL, substLin_zero hb0,
    substLin_zero hb1, substLin_zero hb2]
  refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renBang,
    substLin_zero harg0, substLin_zero hhd0, renLin_zero hlLam, substLin_zero hb0,
    substLin_zero hb1, substLin_zero hb2]
  refine .trans (ellSteps_app_lam (Star.refl _)) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env,
    substLin_zero harg0, substLin_zero hhd0, substLin_applyTermChain _ lFs hLfs, hren_r,
    substLin_zero hb0, substLin_zero hb1, substLin_zero hb2]
  have hfin : ELLSteps (appList (.tapp (finAff n q)) (List.replicate n .unit)) .unit := by
    have h0 := finAff_reduces (List.replicate n ELLTerm.unit) q (by simp [hv.q_lt])
      (fun a ha => by simp only [List.mem_replicate] at ha; rw [ha.2]; trivial)
    simpa [List.length_replicate, List.getElem_replicate] using h0
  refine .trans (ellSteps_letUnitL hfin) (ellSteps_letUnit_unit ?_)
  have hL_step : ELLSteps (.app (.lam (applyTermChain lFs (.var 0))) (.box [] (churchWordELL [])))
      (.box [] (churchWordELL (readTapePrefix c.2.1))) := by
    refine ellSteps_app_lam ?_
    rw [substLin0, substLin_applyTermChain _ lFs hLfs, substLin]
    exact extractTape_applyTermChain caps lIdxs c.2.1 hv.left_eq
  refine .trans (ellSteps_letBangL hL_step) ?_
  refine ellSteps_letBang_box ?_
  have hsb_r : substBangPar (substBang0Env [] (churchWordELL (readTapePrefix c.2.1)))
      (applyTermChain rFs (.var 0)) = applyTermChain rFs (.var 0) := by
    refine substBangPar_applyTermChain _ rFs (fun f hf => ?_) (.var 0)
    simp only [rFs, List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
    cases caps[i]?.getD 0 with
    | zero => exact substBangPar_extBlankBody _
    | succ k => cases k <;> exact substBangPar_extBitBody _ _
  simp only [substBang0, substBangPar, expandBangListAux, substBangPar_encSymELL,
    substBangPar_extBlankBody, substBangPar_extBitBody, substLin_zero hcw0, hsb_r]
  have hR_step : ELLSteps (.app (.lam (applyTermChain rFs (.var 0))) (.box [] (churchWordELL [])))
      (.box [] (churchWordELL (readTapePrefix c.2.2.2))) := by
    refine ellSteps_app_lam ?_
    rw [substLin0, substLin_applyTermChain _ rFs hRfs, substLin]
    exact extractTape_applyTermChain caps rIdxs c.2.2.2 hv.right_eq
  refine .trans (ellSteps_appR hR_step) ?_
  have hr_read : ∀ (s : BinaryMachine.Symbol) (xs : List BinaryMachine.Symbol),
      readTapePrefix (s :: (readTapePrefix xs).map some) = readTapePrefix (s :: xs) := by
    intro s xs
    cases s with
    | none => rfl
    | some b =>
        simp only [readTapePrefix]
        congr 1
        induction xs with
        | nil => rfl
        | cons x rest ih =>
            cases x with
            | none => rfl
            | some b' => simp only [readTapePrefix, List.map_cons, ih]
  simpa only [hv.hd_eq, tapeWord, hr_read] using encSymELL_apply_extract hd (readTapePrefix c.2.2.2)

private theorem flatMap_const_nil {α β : Type} (xs : List α) :
    xs.flatMap (fun _ => ([] : List β)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

private theorem encConfigCaps_apply_extractBoxes {n : Nat} {c : BinaryMachine.Config} {q : Nat}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs) :
    ELLSteps
      (.app (.app (.app (.tapp (encConfigCaps n q hd caps lIdxs rIdxs))
        (.box [] extBlankBody)) (.box [] (extBitBody false))) (.box [] (extBitBody true)))
      (.box [] (tuple4 (finAff n q) (encSymELL hd)
        (.lam (applyTermChain (lIdxs.map fun i => match caps[i]?.getD 0 with
          | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0)))
        (.lam (applyTermChain (rIdxs.map fun i => match caps[i]?.getD 0 with
          | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0))))) := by
  have hb0 := hasType_scoped (extBlankBody_typed (Δ := []) (Γ := []))
  have hb1 := hasType_scoped (extBitBody_typed false (Δ := []) (Γ := []))
  have hb2 := hasType_scoped (extBitBody_typed true (Δ := []) (Γ := []))
  have henc := encConfigCaps_apply_boxes hv [] extBlankBody (extBitBody false) (extBitBody true)
    hb0 hb1 hb2
  rw [flatMap_const_nil] at henc
  refine .trans henc ?_
  have hmap_eq : ∀ is : List Nat,
      (is.map fun i => renLin (· + 1) (renLin (· + ([] : List Nat).length * i)
        (match caps[i]?.getD 0 with
          | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true))) =
      (is.map fun i => match caps[i]?.getD 0 with
        | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) := by
    intro is
    refine List.map_congr_left fun i _ => ?_
    cases caps[i]?.getD 0 with
    | zero =>
        change renLin _ (renLin _ extBlankBody) = extBlankBody
        rw [renLin_zero (by exact hb0.1), renLin_zero (by exact hb0.1)]
    | succ k =>
        cases k with
        | zero =>
            change renLin _ (renLin _ (extBitBody false)) = extBitBody false
            rw [renLin_zero (by exact hb1.1), renLin_zero (by exact hb1.1)]
        | succ _ =>
            change renLin _ (renLin _ (extBitBody true)) = extBitBody true
            rw [renLin_zero (by exact hb2.1), renLin_zero (by exact hb2.1)]
  convert (Star.refl _ : ELLSteps _ _) using 5
  · exact (hmap_eq lIdxs).symm
  · exact (hmap_eq rIdxs).symm

/-- Reduction of `extractOutputELL n` on any valid encoded `BinaryMachine` configuration to
`boxPow 2 (churchWordELL (tapeWord c.2))`. -/
theorem extractOutputELL_reduces {n : Nat} {c : BinaryMachine.Config} {q : Nat}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs) :
    ELLSteps (.app (extractOutputELL n) (encConfigCaps n q hd caps lIdxs rIdxs))
      (boxPow 2 (churchWordELL (tapeWord c.2))) := by
  have hb0 := hasType_scoped (extBlankBody_typed (Δ := []) (Γ := []))
  have hb1 := hasType_scoped (extBitBody_typed false (Δ := []) (Γ := []))
  have hb2 := hasType_scoped (extBitBody_typed true (Δ := []) (Γ := []))
  have hsp4 := (hasType_scoped (split4_typed (finAffTy n) symAffTy
    (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.lolli (.bang wordELLTy) (.bang wordELLTy))
    (.bang wordELLTy) (Δ := []) (Γ := []))).1
  have hbox0 : LinScoped 4 (.box [] (churchWordELL [])) :=
    linScoped_mono (Nat.zero_le 4)
      (hasType_scoped (boxPow_typed 1 (churchWordELL_typed [] (Δ := []) (Γ := []))
        (Δ := []) (Γ := []))).1
  have hext4 : LinScoped 4 (extractInner n) := by
    unfold extractInner
    refine ⟨linScoped_appList (Nat.lt_of_sub_eq_succ rfl) (fun a ha => by
      simp only [List.mem_replicate] at ha; rw [ha.2]; trivial),
      ⟨⟨show 1 < 4 by decide, hbox0⟩,
        ⟨⟨⟨⟨show 2 < 4 by decide, linScoped_mono (Nat.zero_le 4) hb0.1⟩,
          linScoped_mono (Nat.zero_le 4) hb1.1⟩,
          linScoped_mono (Nat.zero_le 4) hb2.1⟩,
          ⟨show 0 < 4 by decide, hbox0⟩⟩⟩⟩
  unfold extractOutputELL
  refine ellSteps_app_lam ?_
  simp only [substLin0, substLin]
  refine .trans (ellSteps_letBangL (encConfigCaps_apply_extractBoxes hv)) ?_
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0, substBangPar, expandBangListAux, substBang0Env, listToLinSubst]
  simp only [substLin, substLin_zero hsp4, substLin_lift4_noop hext4, renLin_add_zero]
  refine ellSteps_boxBody (.trans (split4_reduces _ _ _ _ _) ?_)
  exact extractInner_apply_reduces hv

private def extractHeadInner (n : Nat) : ELLTerm :=
  .letUnit (appList (.tapp (.var 3)) (List.replicate n .unit))
    (.letBang (.app (.var 1) (.box [] (churchWordELL [])))
      (.letBang (.app (.var 0) (.box [] (churchWordELL [])))
        (.app (.app (.app (.tapp (.var 2))
          (.box [] (churchWordELL []))) (.box [] (churchWordELL [false])))
          (.box [] (churchWordELL [true])))))

private theorem extractHeadInner_typed (n : Nat) {Δ : List ELLTy} :
    HasType Δ
      [some (.lolli (.bang wordELLTy) (.bang wordELLTy)),
       some (.lolli (.bang wordELLTy) (.bang wordELLTy)),
       some symAffTy,
       some (finAffTy n),
       none]
      (extractHeadInner n) (.bang wordELLTy) := by
  unfold extractHeadInner
  refine .letUnit (.right (.right (.right (.left (.none .nil))))) ?_ ?_
  · refine hasType_appList_closed ?_ (fun a ha => by
      simp only [List.mem_replicate] at ha
      rw [ha.2]
      exact .unit)
    rw [List.length_replicate, ← arrowRepeat_substTy0_one n]
    exact .tapp (.var (i := 3) rfl)
  · refine .letBang (A := wordELLTy) (.right (.left (.right (.none (.none .nil))))) ?_ ?_
    · exact hasType_app_closed (.var (i := 1) rfl) (boxPow_typed 1 (churchWordELL_typed []))
    · refine .letBang (A := wordELLTy) (.left (.none (.right (.none (.none .nil))))) ?_ ?_
      · exact hasType_app_closed (.var (i := 0) rfl) (boxPow_typed 1 (churchWordELL_typed []))
      · refine hasType_app_closed (hasType_app_closed (hasType_app_closed ?_
          (boxPow_typed 1 (churchWordELL_typed [])))
          (boxPow_typed 1 (churchWordELL_typed [false])))
          (boxPow_typed 1 (churchWordELL_typed [true]))
        have ht2 : HasType (wordELLTy :: wordELLTy :: Δ) [none, none, some symAffTy, none, none]
            (.var 2) symAffTy := .var rfl
        simpa only [symAffTy, bangPow, substTy0, substTy, liftTySubst, substTy0Env] using
          HasType.tapp (B := .bang wordELLTy) ht2

/-- Pure `ELL2` decider head-symbol extractor `extractHeadELL n` of type
`configELLTy n ⊸ !(!Word_ELL)`. -/
def extractHeadELL (n : Nat) : ELLTerm :=
  .lam (.letBang
    (.app (.app (.app (.tapp (.var 0))
      (.box [] extBlankBody)) (.box [] (extBitBody false))) (.box [] (extBitBody true)))
    (.box [0] (.app (.app split4 (.var 0)) (.lam (.lam (.lam (.lam (extractHeadInner n))))))))

/-- `extractHeadELL n` is closed and well-typed at `configELLTy n ⊸ bangPow 2 wordELLTy`. -/
theorem extractHeadELL_typed (n : Nat) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (extractHeadELL n) (.lolli (configELLTy n) (bangPow 2 wordELLTy)) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam (.letBang (A := configBodyTy n (.bang wordELLTy)) (.left .nil) ?_ ?_)
  · have htap : HasType [] [some (configELLTy n)] (.tapp (.var 0))
        (substTy0 (.bang wordELLTy) (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
            (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (configBodyTy n (.tvar 0))))))) :=
      .tapp (.var rfl)
    have hty_eq : substTy0 (.bang wordELLTy) (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (configBodyTy n (.tvar 0)))))) =
        .lolli (.bang (.lolli (.bang wordELLTy) (.bang wordELLTy)))
          (.lolli (.bang (.lolli (.bang wordELLTy) (.bang wordELLTy)))
            (.lolli (.bang (.lolli (.bang wordELLTy) (.bang wordELLTy)))
              (.bang (configBodyTy n (.bang wordELLTy))))) := by
      simp only [configBodyTy, tuple4Ty, substTy0, substTy, substTy0Env,
        substTy_finAffTy, substTy_symAffTy]
    rw [hty_eq] at htap
    exact hasType_app_closed (hasType_app_closed (hasType_app_closed htap
      (.box .nil extBlankBody_typed)) (.box .nil (extBitBody_typed false)))
      (.box .nil (extBitBody_typed true))
  · refine .box (.cons rfl .nil) ?_
    refine .app (A := .lolli (finAffTy n) (.lolli symAffTy
      (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy))
        (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.bang wordELLTy)))))
      (.left .nil) (.app (A := tuple4Ty (finAffTy n) symAffTy
        (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.lolli (.bang wordELLTy) (.bang wordELLTy)))
        (B := .lolli (.lolli (finAffTy n) (.lolli symAffTy
          (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy))
            (.lolli (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.bang wordELLTy)))))
          (.bang wordELLTy))
        (.right .nil) ?_ (.var (A := configBodyTy n (.bang wordELLTy)) rfl)) ?_
    · exact hasType_weaken_empty (split4_typed (finAffTy n) symAffTy
        (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.lolli (.bang wordELLTy) (.bang wordELLTy))
        (.bang wordELLTy))
    · exact .lam (.lam (.lam (.lam (extractHeadInner_typed n))))

private theorem substBangPar_box_word (θ : Nat → Sum Nat (List Nat × ELLTerm)) (w : Word) :
    substBangPar θ (.box [] (churchWordELL w)) = .box [] (churchWordELL w) := by
  simp only [substBangPar, expandBangListAux]
  rw [substLin_zero (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1]

/-- Reduction of `extractHeadELL n` when the configuration tape head holds `some outBit`. -/
theorem extractHeadELL_reduces {n : Nat} {c : BinaryMachine.Config} {q : Nat}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat} {outBit : Bool}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs) (hhd : c.2.2.1 = some outBit) :
    ELLSteps (.app (extractHeadELL n) (encConfigCaps n q hd caps lIdxs rIdxs))
      (boxPow 2 (churchWordELL [outBit])) := by
  have hb0 := hasType_scoped (extBlankBody_typed (Δ := []) (Γ := []))
  have hb1 := hasType_scoped (extBitBody_typed false (Δ := []) (Γ := []))
  have hb2 := hasType_scoped (extBitBody_typed true (Δ := []) (Γ := []))
  have hsp4 := (hasType_scoped (split4_typed (finAffTy n) symAffTy
    (.lolli (.bang wordELLTy) (.bang wordELLTy)) (.lolli (.bang wordELLTy) (.bang wordELLTy))
    (.bang wordELLTy) (Δ := []) (Γ := []))).1
  have hbox0 : LinScoped 4 (.box [] (churchWordELL [])) :=
    linScoped_mono (Nat.zero_le 4)
      (hasType_scoped (boxPow_typed 1 (churchWordELL_typed [] (Δ := []) (Γ := []))
        (Δ := []) (Γ := []))).1
  have hboxf : LinScoped 4 (.box [] (churchWordELL [false])) :=
    linScoped_mono (Nat.zero_le 4)
      (hasType_scoped (boxPow_typed 1 (churchWordELL_typed [false] (Δ := []) (Γ := []))
        (Δ := []) (Γ := []))).1
  have hboxt : LinScoped 4 (.box [] (churchWordELL [true])) :=
    linScoped_mono (Nat.zero_le 4)
      (hasType_scoped (boxPow_typed 1 (churchWordELL_typed [true] (Δ := []) (Γ := []))
        (Δ := []) (Γ := []))).1
  have hcw0 : LinScoped 0 (churchWordELL []) :=
    (hasType_scoped (churchWordELL_typed [] (Δ := []) (Γ := []))).1
  have hcf : LinScoped 0 (churchWordELL [false]) :=
    (hasType_scoped (churchWordELL_typed [false] (Δ := []) (Γ := []))).1
  have hct : LinScoped 0 (churchWordELL [true]) :=
    (hasType_scoped (churchWordELL_typed [true] (Δ := []) (Γ := []))).1
  have hext4 : LinScoped 4 (extractHeadInner n) := by
    unfold extractHeadInner
    refine ⟨linScoped_appList (Nat.lt_of_sub_eq_succ rfl) (fun a ha => by
      simp only [List.mem_replicate] at ha; rw [ha.2]; trivial),
      ⟨⟨show 1 < 4 by decide, hbox0⟩,
        ⟨⟨show 0 < 4 by decide, hbox0⟩,
          ⟨⟨⟨show 2 < 4 by decide, hbox0⟩, hboxf⟩, hboxt⟩⟩⟩⟩
  have hLfs : ∀ f ∈ lIdxs.map (fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true), LinScoped 0 f := by
    intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
    cases caps[i]?.getD 0 with | zero => exact hb0.1 | succ k => cases k <;> [exact hb1.1; exact hb2.1]
  have hRfs : ∀ f ∈ rIdxs.map (fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true), LinScoped 0 f := by
    intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
    cases caps[i]?.getD 0 with | zero => exact hb0.1 | succ k => cases k <;> [exact hb1.1; exact hb2.1]
  have hlLam : LinScoped 0 (.lam (applyTermChain (lIdxs.map fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0))) :=
    linScoped1_applyTermChain hLfs
  have hren_r : renBang (· + 1) (.lam (applyTermChain (rIdxs.map fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0))) =
      .lam (applyTermChain (rIdxs.map fun i => match caps[i]?.getD 0 with
        | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0)) := by
    simp only [renBang, renBang_applyTermChain]
    have hmap : (rIdxs.map fun i => match caps[i]?.getD 0 with
        | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true).map (renBang (· + 1)) =
        rIdxs.map fun i => match caps[i]?.getD 0 with
          | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true := by
      rw [List.map_congr_left (g := id) (fun f hf => by
        simp only [List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
        cases caps[i]?.getD 0 with
        | zero => exact renBang_extBlankBody _
        | succ k => cases k <;> exact renBang_extBitBody _ _), List.map_id]
    rw [hmap]
  unfold extractHeadELL
  refine ellSteps_app_lam ?_
  simp only [substLin0, substLin]
  refine .trans (ellSteps_letBangL (encConfigCaps_apply_extractBoxes hv)) ?_
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0, substBangPar, expandBangListAux, substBang0Env, listToLinSubst]
  simp only [substLin, substLin_zero hsp4, substLin_lift4_noop hext4, renLin_add_zero]
  refine ellSteps_boxBody (.trans (split4_reduces _ _ _ _ _) ?_)
  have hq0 := (hasType_scoped (finAff_typed hv.q_lt (Δ := []) (Γ := []))).1
  have harg0 : LinScoped 0 (appList (.tapp (finAff n q)) (List.replicate n .unit)) :=
    linScoped_appList hq0 (fun a ha => by simp only [List.mem_replicate] at ha; rw [ha.2]; trivial)
  have hhd0 := (hasType_scoped (encSymELL_typed hd (Δ := []) (Γ := []))).1
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))) ?_
  dsimp only [extractHeadInner, substLin0]
  simp only [substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin, renBang,
    substLin_appList, List.map_replicate, renLin_zero hq0]
  refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin, renBang,
    substLin_zero harg0, renLin_zero hhd0, renBang_encSymELL]
  refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renBang,
    substLin_zero harg0, substLin_zero hhd0, renLin_zero hlLam]
  refine .trans (ellSteps_app_lam (Star.refl _)) ?_
  simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env,
    substLin_zero harg0, substLin_zero hhd0, substLin_applyTermChain _ _ hLfs, hren_r]
  have hfin : ELLSteps (appList (.tapp (finAff n q)) (List.replicate n .unit)) .unit := by
    have h0 := finAff_reduces (List.replicate n ELLTerm.unit) q (by simp [hv.q_lt])
      (fun a ha => by simp only [List.mem_replicate] at ha; rw [ha.2]; trivial)
    simpa [List.length_replicate, List.getElem_replicate] using h0
  refine .trans (ellSteps_letUnitL hfin) (ellSteps_letUnit_unit ?_)
  have hL_step : ELLSteps (.app (.lam (applyTermChain (lIdxs.map fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0)))
      (.box [] (churchWordELL [])))
      (.box [] (churchWordELL (readTapePrefix c.2.1))) := by
    refine ellSteps_app_lam ?_
    rw [substLin0, substLin_applyTermChain _ _ hLfs, substLin]
    exact extractTape_applyTermChain caps lIdxs c.2.1 hv.left_eq
  refine .trans (ellSteps_letBangL hL_step) (ellSteps_letBang_box ?_)
  have hsb_r : substBangPar (substBang0Env [] (churchWordELL (readTapePrefix c.2.1)))
      (applyTermChain (rIdxs.map fun i => match caps[i]?.getD 0 with
        | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0)) =
      applyTermChain (rIdxs.map fun i => match caps[i]?.getD 0 with
        | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0) := by
    refine substBangPar_applyTermChain _ _ (fun f hf => ?_) (.var 0)
    simp only [List.mem_map] at hf; rcases hf with ⟨i, _, rfl⟩
    cases caps[i]?.getD 0 with
    | zero => exact substBangPar_extBlankBody _
    | succ k => cases k <;> exact substBangPar_extBitBody _ _
  simp only [substBang0, substBangPar, expandBangListAux, substBangPar_encSymELL,
    substLin_zero hcw0, substLin_zero hcf, substLin_zero hct, hsb_r]
  have hR_step : ELLSteps (.app (.lam (applyTermChain (rIdxs.map fun i => match caps[i]?.getD 0 with
      | 0 => extBlankBody | 1 => extBitBody false | _ => extBitBody true) (.var 0)))
      (.box [] (churchWordELL [])))
      (.box [] (churchWordELL (readTapePrefix c.2.2.2))) := by
    refine ellSteps_app_lam ?_
    rw [substLin0, substLin_applyTermChain _ _ hRfs, substLin]
    exact extractTape_applyTermChain caps rIdxs c.2.2.2 hv.right_eq
  refine .trans (ellSteps_letBangL hR_step) (ellSteps_letBang_box ?_)
  simp only [substBang0, substBangPar, expandBangListAux, substBangPar_encSymELL,
    substLin_zero hcw0, substLin_zero hcf, substLin_zero hct]
  have hhd_val : hd = some outBit := hv.hd_eq.trans hhd
  rw [hhd_val]
  cases outBit
  · refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))) ?_
    refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
    simp only [substLin0, substLin]
    refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
    simp only [substLin0, substLin]
    refine .trans (ellSteps_app_lam (Star.refl _)) ?_
    simp only [substLin0]
    exact .refl _
  · refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))) ?_
    refine .trans (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))) ?_
    simp only [substLin0, substLin]
    refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
    simp only [substLin0, substLin]
    refine .trans (ellSteps_app_lam (Star.refl _)) ?_
    simp only [substLin0]
    exact .refl _

/-! #### Completeness Pipeline: `BMElementaryFn → ELLComputable` -/

private def applyELL : ELLTerm :=
  .lam (.lam (.app (.var 1) (.var 0)))

private theorem applyELL_typed {A B : ELLTy} {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ applyELL (.lolli (.lolli A B) (.lolli A B)) :=
  hasType_weaken_empty (.lam (.lam (.app (.right (.left .nil)) (.var rfl) (.var rfl))))

private theorem applyELL_reduces {f a : ELLTerm} (hf : LinScoped 0 f) :
    ELLSteps (.app (.app applyELL f) a) (.app f a) := by
  refine .trans (ellSteps_appL (ellSteps_app_lam (Star.refl _))) ?_
  simp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin_zero hf]
  refine ellSteps_app_lam ?_
  simp only [substLin0, substLin, substLin0Env, substLin_zero hf]
  exact .refl _

private def liftWordPow : Nat → ELLTerm
  | 0 => .lam (.var 0)
  | k + 1 => .lam (.app (mapBangPow1 k liftWordELL) (.app (liftWordPow k) (.var 0)))

private theorem liftWordPow_typed :
    ∀ (k : Nat), HasType [] [] (liftWordPow k) (.lolli wordELLTy (bangPow k wordELLTy))
  | 0 => .lam (.var rfl)
  | k + 1 => by
      refine .lam ?_
      rw [← bangPow_bang k wordELLTy]
      exact hasType_closed_app
        (hasType_weaken_empty (mapBangPow1_typed k liftWordELL_typed))
        (hasType_closed_app (hasType_weaken_empty (liftWordPow_typed k)) (.var rfl))

private theorem liftWordPow_reduces :
    ∀ (k : Nat) (w : Word), ELLSteps (.app (liftWordPow k) (churchWordELL w)) (boxPow k (churchWordELL w))
  | 0, w => ellSteps_app_lam (Star.refl _)
  | k + 1, w => by
      have hlw := (hasType_scoped liftWordELL_typed).1
      have hcw := (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1
      have hlp := (hasType_scoped (liftWordPow_typed k)).1
      have hmp := (hasType_scoped (mapBangPow1_typed k liftWordELL_typed)).1
      refine ellSteps_app_lam ?_
      simp only [substLin0, substLin, substLin0Env, substLin_zero hmp, substLin_zero hlp]
      refine .trans (ellSteps_appR (liftWordPow_reduces k w)) ?_
      rw [← boxPow_box k (churchWordELL w)]
      exact mapBangPow1_reduces k hlw hcw (liftWordELL_reduces w)

private def fuelWordELL (depth shift : Nat) : ELLTerm :=
  .lam (.app (iterExpELL depth) (.app (addConstNatELL shift) (.app wordToNatELL (.var 0))))

private theorem fuelWordELL_typed (depth shift : Nat) :
    HasType [] [] (fuelWordELL depth shift) (.lolli wordELLTy (bangPow depth natELLTy)) :=
  .lam (hasType_closed_app (hasType_weaken_empty (iterExpELL_typed depth))
    (hasType_closed_app (hasType_weaken_empty (addConstNatELL_typed shift))
      (hasType_closed_app (hasType_weaken_empty wordToNatELL_typed) (.var rfl))))

private theorem fuelWordELL_reduces (depth shift : Nat) (w : Word) :
    ELLSteps (.app (fuelWordELL depth shift) (churchWordELL w))
      (boxPow depth (churchNatELL (iterExp depth (w.length + shift)))) := by
  have hie := (hasType_scoped (iterExpELL_typed depth (Δ := []) (Γ := []))).1
  have had := (hasType_scoped (addConstNatELL_typed shift)).1
  have hwn := (hasType_scoped wordToNatELL_typed).1
  refine ellSteps_app_lam ?_
  simp only [substLin0, substLin, substLin0Env, substLin_zero hie, substLin_zero had, substLin_zero hwn]
  refine .trans (ellSteps_appR (ellSteps_appR (wordToNatELL_reduces w))) ?_
  refine .trans (ellSteps_appR (addConstNatELL_reduces shift w.length)) ?_
  exact iterExpELL_reduces depth (w.length + shift)

private def runFuelCfgELL (p : BinaryMachine.Program) : ELLTerm :=
  .lam (.app (.tapp (.var 0)) (.box [] (stepConfigELL p)))

private theorem runFuelCfgELL_typed (p : BinaryMachine.Program) :
    HasType [] [] (runFuelCfgELL p)
      (.lolli natELLTy (.bang (.lolli (configELLTy (max p.length 1)) (configELLTy (max p.length 1))))) := by
  refine .lam (.app (splitEmptyRight _) ?_ (.box .nil (stepConfigELL_typed p)))
  have ht : HasType [] [some natELLTy] (.tapp (.var 0))
      (substTy0 (configELLTy (max p.length 1))
        (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0))))) :=
    .tapp (.var rfl)
  simpa only [substTy0, substTy, substTy0Env] using ht

private theorem runFuelCfgELL_reduces (p : BinaryMachine.Program) (k : Nat) :
    ELLSteps (.app (runFuelCfgELL p) (churchNatELL k))
      (.box [] (.lam (iterApp (stepConfigELL p) k (.var 0)))) := by
  have hst := (hasType_scoped (stepConfigELL_typed p (Δ := []) (Γ := []))).1
  refine ellSteps_app_lam ?_
  simp only [substLin0, substLin, substLin0Env]
  exact churchNatELL_apply_empty k hst

private theorem iterApp_linScoped {f t : ELLTerm} (hf : LinScoped 0 f) (k : Nat)
    (ht : LinScoped 1 t) : LinScoped 1 (iterApp f k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ⟨linScoped_mono (by omega) hf, ih⟩

private def bmProgWithExtractor (p : BinaryMachine.Program) (depth shift : Nat)
    (ext : ELLTerm) : ELLTerm :=
  let n := max p.length 1
  .lam (.letPair (.app dupWordELL (.var 0))
    (.app (mapBangPow1 (depth + 2) ext)
      (.app
        (.app (mapBangPow2 (depth + 2) applyELL)
          (.app (mapBangPow1 (depth + 1) (runFuelCfgELL p))
            (.app (mapBangPow1 1 (fuelWordELL depth shift)) (.var 1))))
        (.app (mapBangPow1 (depth + 2) (initConfigELL n))
          (.app (mapBangPow1 1 (liftWordPow (depth + 1))) (.var 0))))))

private theorem bmProgWithExtractor_typed (p : BinaryMachine.Program) (depth shift : Nat)
    {ext : ELLTerm} (hext : HasType [] [] ext (.lolli (configELLTy (max p.length 1)) (bangPow 2 wordELLTy))) :
    HasType [] [] (bmProgWithExtractor p depth shift ext)
      (.lolli wordELLTy (bangPow (depth + 4) wordELLTy)) := by
  let n := max p.length 1
  refine .lam (.letPair (.left .nil) (hasType_closed_app (hasType_weaken_empty dupWordELL_typed) (.var rfl)) ?_)
  rw [← bangPow_bangPow (depth + 2) 2 wordELLTy]
  refine hasType_closed_app (hasType_weaken_empty (mapBangPow1_typed (depth + 2) hext)) ?_
  refine .app (.right (.left (.none .nil))) (hasType_closed_app
    (hasType_weaken_empty (mapBangPow2_typed (depth + 2)
      (applyELL_typed (A := configELLTy n) (B := configELLTy n)))) ?_) ?_
  · rw [← bangPow_bang (depth + 1) (.lolli (configELLTy n) (configELLTy n))]
    refine hasType_closed_app
      (hasType_weaken_empty (mapBangPow1_typed (depth + 1) (runFuelCfgELL_typed p))) ?_
    rw [show bangPow (depth + 1) natELLTy = bangPow 1 (bangPow depth natELLTy) from rfl]
    exact hasType_closed_app (hasType_weaken_empty (mapBangPow1_typed 1 (fuelWordELL_typed depth shift)))
      (.var rfl)
  · refine hasType_closed_app
      (hasType_weaken_empty (mapBangPow1_typed (depth + 2) (initConfigELL_typed (by omega : 0 < n)))) ?_
    rw [show bangPow (depth + 2) wordELLTy = bangPow 1 (bangPow (depth + 1) wordELLTy) from rfl]
    exact hasType_closed_app (hasType_weaken_empty (mapBangPow1_typed 1 (liftWordPow_typed (depth + 1))))
      (.var rfl)

private theorem bmProgWithExtractor_reduces (p : BinaryMachine.Program) (depth shift : Nat)
    {ext : ELLTerm} (hext0 : LinScoped 0 ext) (w : Word)
    {outWord : Word}
    (hext_run : ∀ {c : BinaryMachine.Config} {q : Nat} {hd : BinaryMachine.Symbol}
        {caps lIdxs rIdxs : List Nat},
        c = (BinaryMachine.boundedRun p (iterExp depth (w.length + shift)) (BinaryMachine.initial w)).1 →
        ValidConfigState (max p.length 1) c q hd caps lIdxs rIdxs →
        ELLSteps (.app ext (encConfigCaps (max p.length 1) q hd caps lIdxs rIdxs))
          (boxPow 2 (churchWordELL outWord))) :
    ELLSteps (.app (bmProgWithExtractor p depth shift ext) (churchWordELL w))
      (boxPow (depth + 4) (churchWordELL outWord)) := by
  let n := max p.length 1
  let k := iterExp depth (w.length + shift)
  have hn : 0 < n := by omega
  have hcw := (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1
  have hdw := (hasType_scoped dupWordELL_typed).1
  have hmp_ext : LinScoped 0 (mapBangPow1 (depth + 2) ext) := by
    clear hext_run
    generalize depth + 2 = m
    induction m with
    | zero => exact hext0
    | succ m _ => exact ⟨Nat.zero_lt_one, trivial⟩
  have hm2_app := (hasType_scoped (mapBangPow2_typed (depth + 2)
    (applyELL_typed (A := configELLTy n) (B := configELLTy n) (Δ := []) (Γ := [])))).1
  have hm1_run := (hasType_scoped (mapBangPow1_typed (depth + 1) (runFuelCfgELL_typed p))).1
  have hm1_fw := (hasType_scoped (mapBangPow1_typed 1 (fuelWordELL_typed depth shift))).1
  have hm1_ic := (hasType_scoped (mapBangPow1_typed (depth + 2) (initConfigELL_typed hn))).1
  have hm1_lw := (hasType_scoped (mapBangPow1_typed 1 (liftWordPow_typed (depth + 1)))).1
  have hfw0 := (hasType_scoped (fuelWordELL_typed depth shift)).1
  have hrun0 := (hasType_scoped (runFuelCfgELL_typed p)).1
  have hic0 := (hasType_scoped (initConfigELL_typed hn (Δ := []) (Γ := []))).1
  have hlw0 := (hasType_scoped (liftWordPow_typed (depth + 1))).1
  have happ0 := (hasType_scoped (applyELL_typed (A := configELLTy n) (B := configELLTy n)
    (Δ := []) (Γ := []))).1
  unfold bmProgWithExtractor
  refine ellSteps_app_lam ?_
  simp only [substLin0, substLin, substLin0Env, substLin_zero hdw,
    substLin_zero hmp_ext, substLin_zero hm2_app, substLin_zero hm1_run,
    substLin_zero hm1_fw, substLin_zero hm1_lw]
  refine .trans (ellSteps_letPairL (dupWordELL_reduces w)) ?_
  refine ellSteps_letPair_pair ?_
  simp only [substLin01, substLin,
    substLin_zero hmp_ext, substLin_zero hm2_app, substLin_zero hm1_run,
    substLin_zero hm1_fw, substLin_zero hm1_lw]
  have hside1 : ELLSteps
      (.app (mapBangPow1 (depth + 1) (runFuelCfgELL p))
        (.app (mapBangPow1 1 (fuelWordELL depth shift)) (.box [] (churchWordELL w))))
      (boxPow (depth + 2) (.lam (iterApp (stepConfigELL p) k (.var 0)))) := by
    have h1 := mapBangPow1_reduces 1 hfw0 hcw (fuelWordELL_reduces depth shift w)
    rw [boxPow_boxPow 1 depth, Nat.add_comm 1 depth] at h1
    refine .trans (ellSteps_appR h1) ?_
    have hcn := (hasType_scoped (churchNatELL_typed k (Δ := []) (Γ := []))).1
    have h2 := mapBangPow1_reduces (depth + 1) hrun0 hcn (runFuelCfgELL_reduces p k)
    simpa only [boxPow_box] using h2
  obtain ⟨hd0, caps0, rIdxs0, hinit_red, hv0⟩ := initConfigELL_reduces hn w
  have hcfg0_0 := (hasType_scoped (encConfigCaps_typed hv0 (Δ := []) (Γ := []))).1
  have hside2 : ELLSteps
      (.app (mapBangPow1 (depth + 2) (initConfigELL n))
        (.app (mapBangPow1 1 (liftWordPow (depth + 1))) (.box [] (churchWordELL w))))
      (boxPow (depth + 2) (encConfigCaps n 0 hd0 caps0 [] rIdxs0)) := by
    have h1 := mapBangPow1_reduces 1 hlw0 hcw (liftWordPow_reduces (depth + 1) w)
    rw [boxPow_boxPow 1 (depth + 1), Nat.add_comm 1 (depth + 1)] at h1
    refine .trans (ellSteps_appR h1) ?_
    exact mapBangPow1_reduces (depth + 2) hic0 hcw hinit_red
  refine .trans (ellSteps_appR (ellSteps_app (ellSteps_appR hside1) hside2)) ?_
  obtain ⟨qN, hdN, capsN, lN, rN, hstepN, hvN⟩ := stepConfigELL_iter_reduces p k hv0
  have hfn_sc : LinScoped 0 (.lam (iterApp (stepConfigELL p) k (.var 0))) :=
    iterApp_linScoped (hasType_scoped (stepConfigELL_typed p (Δ := []) (Γ := []))).1 k Nat.zero_lt_one
  have hinner_app : ELLSteps
      (.app (.app applyELL (.lam (iterApp (stepConfigELL p) k (.var 0))))
        (encConfigCaps n 0 hd0 caps0 [] rIdxs0))
      (encConfigCaps n qN hdN capsN lN rN) := by
    refine .trans (applyELL_reduces hfn_sc) ?_
    refine ellSteps_app_lam ?_
    have hsub_iter : substLin0 (encConfigCaps n 0 hd0 caps0 [] rIdxs0)
        (iterApp (stepConfigELL p) k (.var 0)) =
        iterApp (stepConfigELL p) k (encConfigCaps n 0 hd0 caps0 [] rIdxs0) := by
      clear hstepN hvN
      induction k with
      | zero => rfl
      | succ m ih =>
          change ELLTerm.app (substLin (substLin0Env _) (stepConfigELL p))
            (substLin0 (encConfigCaps n 0 hd0 caps0 [] rIdxs0) (iterApp (stepConfigELL p) m (.var 0))) =
            ELLTerm.app (stepConfigELL p) (iterApp (stepConfigELL p) m (encConfigCaps n 0 hd0 caps0 [] rIdxs0))
          rw [substLin_zero (hasType_scoped (stepConfigELL_typed p (Δ := []) (Γ := []))).1, ih]
    rw [hsub_iter]
    exact hstepN
  have hcfgN_sc := (hasType_scoped (encConfigCaps_typed hvN (Δ := []) (Γ := []))).1
  have hm2 := mapBangPow2_reduces (depth + 2) happ0 hfn_sc hcfg0_0 hinner_app
  refine .trans (ellSteps_appR hm2) ?_
  have hex_fin := mapBangPow1_reduces (depth + 2) hext0 hcfgN_sc (hext_run rfl hvN)
  simpa only [boxPow_boxPow] using hex_fin

/-- **Completeness (`ELEMENTARY ⊆ ELL2`, word transducers):**
Every physical `BinaryMachine` Kalmár elementary-time word function `BMElementaryFn f`
is computable by a closed stratified `ELL2` term of fixed box-depth independent of the input. -/
theorem bmElementaryFn_implies_ellComputable {f : Word → Word} (hf : BMElementaryFn f) :
    ELLComputable f := by
  rcases hf with ⟨w⟩
  refine ⟨bmProgWithExtractor w.prog w.depth w.shift (extractOutputELL (max w.prog.length 1)),
    w.depth + 4, ?_, fun x => ?_⟩
  · exact bmProgWithExtractor_typed w.prog w.depth w.shift (extractOutputELL_typed _)
  · refine bmProgWithExtractor_reduces w.prog w.depth w.shift
      (hasType_scoped (extractOutputELL_typed _ (Δ := []) (Γ := []))).1 x ?_
    intro c q hd caps lIdxs rIdxs hc hv
    have hspec := w.spec x
    simp only [evalTransducer, haltWordOutput] at hspec
    split_ifs at hspec with hhalt
    rw [Option.some.injEq] at hspec
    rw [← hc] at hspec
    simpa only [hspec] using extractOutputELL_reduces hv

/-- **Completeness (`ELEMENTARY ⊆ ELL2`, `BinaryMachine.evaluate` deciders):**
Every `BinaryMachine.evaluate` predicate in `BMElementaryBoolFn L` has its characteristic
word function `fun x => [L x]` computed by a closed stratified `ELL2` term. -/
theorem bmElementaryBoolFn_implies_ellComputable {L : Word → Bool} (hL : BMElementaryBoolFn L) :
    ELLComputable (fun x => [L x]) := by
  rcases hL with ⟨w⟩
  refine ⟨bmProgWithExtractor w.prog w.depth w.shift (extractHeadELL (max w.prog.length 1)),
    w.depth + 4, ?_, fun x => ?_⟩
  · exact bmProgWithExtractor_typed w.prog w.depth w.shift (extractHeadELL_typed _)
  · refine bmProgWithExtractor_reduces w.prog w.depth w.shift
      (hasType_scoped (extractHeadELL_typed _ (Δ := []) (Γ := []))).1 x ?_
    intro c q hd caps lIdxs rIdxs hc hv
    have hspec := w.spec x
    simp only [BinaryMachine.evaluate, BinaryMachine.haltOutput] at hspec
    cases hlk : BinaryMachine.lookup w.prog
        (BinaryMachine.boundedRun w.prog (iterExp w.depth (x.length + w.shift))
          (BinaryMachine.initial x)).1.1
        (BinaryMachine.boundedRun w.prog (iterExp w.depth (x.length + w.shift))
          (BinaryMachine.initial x)).1.2.2.1 with
    | none => simp only [hlk, Option.bind_none] at hspec; cases hspec
    | some ins =>
        simp only [hlk, Option.bind_some] at hspec
        split_ifs at hspec with h0
        cases hhd : c.2.2.1 with
        | none =>
            rw [← hc, hhd] at hspec
            cases hspec
        | some b =>
            rw [← hc, hhd, Option.some.injEq] at hspec
            rw [hspec] at hhd
            exact extractHeadELL_reduces hv hhd


/-! ### Part 2: `ELL2` Soundness (`ELLComputable → BMElementaryFn`) & `ELL2 = ELEMENTARY` -/

section SoundnessAndEquiv

private theorem iterExp_mono_right_eq : ∀ (d a b : Nat), a ≤ b → iterExp d a ≤ iterExp d b
  | 0, _, _, h => h
  | d + 1, a, b, h => Nat.pow_le_pow_right (by decide) (iterExp_mono_right_eq d a b h)

private theorem iterExp_le_succ : ∀ (d a : Nat), iterExp d a ≤ iterExp (d + 1) a
  | 0, a => Nat.le_of_lt Nat.lt_two_pow_self
  | d + 1, a => Nat.pow_le_pow_right (by decide) (iterExp_le_succ d a)

private theorem iterExp_mono_left_eq (d₁ d₂ a : Nat) (h : d₁ ≤ d₂) :
    iterExp d₁ a ≤ iterExp d₂ a := by
  induction d₂ with
  | zero =>
      have hd : d₁ = 0 := by omega
      subst hd
      exact le_rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact Nat.le_trans (ih (Nat.lt_succ_iff.mp hlt)) (iterExp_le_succ k a)

private theorem iterExp_comp_eq (d₁ d₂ n : Nat) :
    iterExp d₁ (iterExp d₂ n) = iterExp (d₁ + d₂) n := by
  induction d₁ with
  | zero => simp only [iterExp, StatmanOrevkovNonelementarySpeedup.iterTower, Nat.zero_add]
  | succ k ih =>
      rw [Nat.succ_add]
      change 2 ^ iterExp k (iterExp d₂ n) = 2 ^ iterExp (k + d₂) n
      rw [ih]

/-- Step function appending bit `b` (`if b then [true] else []`) in reverse-order fold to
construct `encNatList (x.map (fun b => if b then 1 else 0))`. -/
private def encBoxBitStepW (b : Bool) (acc _ : Word) : Word :=
  pairWord (if b then [true] else []) acc

/-- Polynomial-time binary word index list encoder matching `churchWordELL`'s box captures. -/
private def encBoxIndicesW (x : Word) : Word :=
  let maxW := List.replicate (8 * (x.length + 1)) true
  x.reverse.foldl (fun acc b => capLen (encBoxBitStepW b acc x) maxW) (capLen [] maxW)

private theorem core_encBoxIndicesW {fx : Word → Word} (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => encBoxIndicesW (fx u)) := by
  have hclk : CorePolyTimeFn (fun x : Word => x.reverse) := core_reverseW core_id
  have hstep : CorePolyTimeFn (fun p =>
      encBoxBitStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool
      (core_eq (core_comp core_headBit core_fst) (core_const [true]))
      (core_pair (core_const [true]) (core_fst_of core_snd))
      (core_pair (core_const []) (core_fst_of core_snd))).of_eq fun p => by
        dsimp only [encBoxBitStepW]
        cases fstWord p with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hmax : CorePolyTimeFn (fun x : Word => List.replicate (8 * (x.length + 1)) true) :=
    (core_polyBudget_of (core_const (List.replicate 7 true)) core_id 1).of_eq fun x => by
      simp only [List.length_replicate, Nat.pow_one]
  exact core_comp (core_foldBounded hclk (core_const []) hstep hmax) hx

private theorem encBoxIndicesW_fold_eq (maxW : Word) :
    ∀ (x : Word), 8 * x.length ≤ maxW.length →
      x.reverse.foldl (fun acc b => capLen (encBoxBitStepW b acc x) maxW) (capLen [] maxW) =
        encNatList (x.map (fun b => if b then 1 else 0)) := by
  intro x hx
  have h0 : capLen [] maxW = [] := capLen_eq_of_le (Nat.zero_le _)
  rw [h0]
  induction x with
  | nil => rfl
  | cons b xs ih =>
      have hxs : 8 * xs.length ≤ maxW.length := by
        simp only [List.length_cons] at hx
        omega
      have hlen_xs : (encNatList (xs.map (fun b => if b then 1 else 0))).length ≤ xs.length * 7 := by
        have h1 := encNatList_length_le (xs.map (fun b => if b then 1 else 0))
        have hlm : listMax (xs.map (fun b => if b then (1 : Nat) else 0)) ≤ 1 := by
          clear h1 hx hxs ih
          induction xs with
          | nil => exact Nat.zero_le 1
          | cons c cs ihc =>
              simp only [List.map_cons, listMax]
              cases c <;> simp at ihc ⊢ <;> exact ihc
        have hmul : (xs.map (fun b => if b then (1 : Nat) else 0)).length *
              (2 * listMax (xs.map (fun b => if b then (1 : Nat) else 0)) + 5) ≤
            xs.length * 7 := by
          rw [List.length_map]
          exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_trans h1 hmul
      have hfold : ∀ (ys : List Bool) (w0 w1 : Word),
          ys.foldl (fun acc c => capLen (encBoxBitStepW c acc w0) maxW) [] =
            ys.foldl (fun acc c => capLen (encBoxBitStepW c acc w1) maxW) [] := by
        intro ys w0 w1
        rfl
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_cons, encNatList_cons]
      rw [hfold xs.reverse (b :: xs) xs, ih hxs]
      have hstep_len :
          (encBoxBitStepW b (encNatList (xs.map (fun b => if b then 1 else 0))) (b :: xs)).length ≤
            maxW.length := by
        dsimp only [encBoxBitStepW]
        rw [pairWord_length]
        have hb : (if b then [true] else ([] : Word)).length ≤ 1 := by
          cases b <;> simp
        simp only [List.length_cons] at hx
        omega
      rw [capLen_eq_of_le hstep_len]
      cases b <;> rfl

private theorem encBoxIndicesW_eq (x : Word) :
    encBoxIndicesW x = encNatList (x.map (fun b => if b then 1 else 0)) :=
  encBoxIndicesW_fold_eq _ x (by rw [List.length_replicate]; omega)

/-- Step function prepending `.app (.var k)` tokens onto the accumulator from right to left. -/
private def encChainStepW (_ : Bool) (st _ : Word) : Word :=
  let idx := fstWord st
  let acc := sndWord st
  if idx.isEmpty then st
  else pairWord idx.tail (pairWord tokApp (pairWord (pairWord [] idx) acc))

/-- Polynomial-time encoder for `encList (encTokens (applyChain 1 x.length (.var 0)))`. -/
private def encApplyChainW (x : Word) : Word :=
  let maxW := List.replicate (64 * (x.length + 8) ^ 2) true
  sndWord (x.foldl (fun a b => capLen (encChainStepW b a x) maxW)
    (capLen (pairWord (List.replicate x.length true) (pairWord (tokVar 0) [])) maxW))

private theorem core_encApplyChainW {fx : Word → Word} (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => encApplyChainW (fx u)) := by
  have hinit : CorePolyTimeFn (fun x : Word =>
      pairWord (List.replicate x.length true) (pairWord (tokVar 0) [])) :=
    core_pair (core_repTrueLen core_id) (core_const (pairWord (tokVar 0) []))
  have hacc := core_fst_of core_snd
  have hidx := core_fst_of hacc
  have hrest := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      encChainStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hidx) hacc
      (core_pair (core_tailW_of hidx)
        (core_pair (core_const tokApp) (core_pair (core_pair (core_const []) hidx) hrest)))).of_eq
      fun p => rfl
  have hmax : CorePolyTimeFn (fun x : Word => List.replicate (64 * (x.length + 8) ^ 2) true) :=
    (core_polyBudget_of (core_const (List.replicate 63 true))
      (core_append core_id (core_const (List.replicate 7 true))) 2).of_eq fun x => by
        simp only [List.length_replicate, List.length_append]
  exact core_comp (core_snd_of (core_foldBounded core_id hinit hstep hmax)) hx

private theorem encApplyChain_size_le (off k : Nat) :
    (encList (encTokens (applyChain off k (.var 0)))).length ≤
      (2 * k + 1) * (2 * (off + k + 14) + 1) := by
  induction k generalizing off with
  | zero =>
      simp only [applyChain, encTokens, encList_cons, encList_nil, pairWord_length, tokVar,
        List.length_nil, List.replicate_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
      omega
  | succ m ih =>
      have ihm := ih (off + 1)
      have hlen : (encList (encTokens (applyChain off (m + 1) (.var 0)))).length =
          2 * tokApp.length + 1 + (2 * (tokVar off).length + 1 +
            (encList (encTokens (applyChain (off + 1) m (.var 0)))).length) := by
        simp only [applyChain, encTokens, List.cons_append, List.nil_append, encList_cons,
          pairWord_length]
        omega
      have htv : (tokVar off).length = off + 1 := by
        simp only [tokVar, pairWord_length, List.length_nil, List.length_replicate]
        omega
      have hta : tokApp.length = 11 := rfl
      have hsub : (2 * m + 1) * (2 * (off + 1 + m + 14) + 1) ≤
          (2 * m + 1) * (2 * (off + (m + 1) + 14) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hadd : (2 * (m + 1) + 1) * (2 * (off + (m + 1) + 14) + 1) =
          (2 * m + 1) * (2 * (off + (m + 1) + 14) + 1) + 2 * (2 * (off + (m + 1) + 14) + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.add_mul]
      omega

private theorem encApplyChain_step_inv (maxW u : Word) (n : Nat)
    (hmax : 64 * (n + 8) ^ 2 ≤ maxW.length) :
    ∀ (m k : Nat) (clk : Word), m + k = n → clk.length = m →
      clk.foldl (fun a b => capLen (encChainStepW b a u) maxW)
        (capLen (pairWord (List.replicate m true)
          (encList (encTokens (applyChain (m + 1) k (.var 0))))) maxW) =
      pairWord [] (encList (encTokens (applyChain 1 n (.var 0)))) := by
  intro m
  induction m with
  | zero =>
      intro k clk hmk hclk
      have hk : k = n := by omega
      have hc0 : clk = [] := List.eq_nil_of_length_eq_zero hclk
      rw [hk, hc0, List.foldl_nil, List.replicate_zero]
      have hsz : (pairWord ([] : Word) (encList (encTokens (applyChain 1 n (.var 0))))).length ≤
          maxW.length := by
        have hlen := encApplyChain_size_le 1 n
        have hle1 : (2 * n + 1) * (2 * (1 + n + 14) + 1) ≤ 8 * (n + 8) ^ 2 := by
          have h1 : 2 * n + 1 ≤ 2 * (n + 8) := by omega
          have h2 : 2 * (1 + n + 14) + 1 ≤ 4 * (n + 8) := by omega
          have hm := Nat.mul_le_mul h1 h2
          have h8 : 2 * (n + 8) * (4 * (n + 8)) = 8 * (n + 8) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (n + 8) 4, ← Nat.mul_assoc 2 4]
          omega
        rw [pairWord_length, List.length_nil]
        have hpos : 1 ≤ (n + 8) ^ 2 := Nat.one_le_pow 2 (n + 8) (by omega)
        omega
      exact capLen_eq_of_le hsz
  | succ m ih =>
      intro k clk hmk hclk
      cases clk with
      | nil => simp at hclk
      | cons b bs =>
          have hsz0 : (pairWord (List.replicate (m + 1) true)
              (encList (encTokens (applyChain (m + 2) k (.var 0))))).length ≤
              maxW.length := by
            have hlen := encApplyChain_size_le (m + 2) k
            have h1 : 2 * k + 1 ≤ 2 * (n + 8) := by omega
            have h2 : 2 * (m + 2 + k + 14) + 1 ≤ 4 * (n + 8) := by omega
            have hle1 := Nat.le_trans hlen (Nat.mul_le_mul h1 h2)
            rw [pairWord_length, List.length_replicate]
            have hn2 : n + 8 ≤ (n + 8) ^ 2 := Nat.le_self_pow (by decide) (n + 8)
            have h8 : 2 * (n + 8) * (4 * (n + 8)) = 8 * (n + 8) ^ 2 := by
              rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (n + 8) 4, ← Nat.mul_assoc 2 4]
            omega
          rw [show m + 1 + 1 = m + 2 from rfl]
          rw [capLen_eq_of_le hsz0, List.foldl_cons]
          have hstep : encChainStepW b
              (pairWord (List.replicate (m + 1) true)
                (encList (encTokens (applyChain (m + 2) k (.var 0))))) u =
              pairWord (List.replicate m true)
                (encList (encTokens (applyChain (m + 1) (k + 1) (.var 0)))) := by
            simp only [encChainStepW, fstWord_pairWord, sndWord_pairWord, List.replicate_succ,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, applyChain,
              encTokens, List.cons_append, encList_cons]
            rfl
          rw [hstep]
          exact ih (k + 1) bs (by omega) (by simp only [List.length_cons] at hclk; omega)

private theorem encApplyChainW_eq (x : Word) :
    encApplyChainW x = encList (encTokens (applyChain 1 x.length (.var 0))) := by
  unfold encApplyChainW
  dsimp only
  have h0 : pairWord (tokVar 0) [] = encList (encTokens (applyChain (x.length + 1) 0 (.var 0))) := by
    simp only [applyChain, encTokens, encList_cons, encList_nil]
  rw [h0]
  have hinv := encApplyChain_step_inv (List.replicate (64 * (x.length + 8) ^ 2) true) x x.length
    (by rw [List.length_replicate]) x.length 0 x (Nat.add_zero _) rfl
  rw [hinv, sndWord_pairWord]

/-- Polynomial-time encoder constructing `encTermW (churchWordELL x)` directly from `x : Word`. -/
def encChurchWordW (x : Word) : Word :=
  pairWord tokTlam
    (pairWord tokLam
      (pairWord tokLam
        (pairWord tokLetBang
          (pairWord (tokVar 0)
            (pairWord tokLetBang
              (pairWord (tokVar 1)
                (pairWord (pairWord (List.replicate 10 true) (encBoxIndicesW x))
                  (pairWord tokLam (encApplyChainW x)))))))))

/-- `encChurchWordW` belongs to `CorePolyTimeFn`. -/
theorem core_encChurchWordW {fx : Word → Word} (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => encChurchWordW (fx u)) :=
  core_pair (core_const tokTlam)
    (core_pair (core_const tokLam)
      (core_pair (core_const tokLam)
        (core_pair (core_const tokLetBang)
          (core_pair (core_const (tokVar 0))
            (core_pair (core_const tokLetBang)
              (core_pair (core_const (tokVar 1))
                (core_pair (core_pair (core_const (List.replicate 10 true)) (core_encBoxIndicesW hx))
                  (core_pair (core_const tokLam) (core_encApplyChainW hx)))))))))

/-- Exact correctness of `encChurchWordW`: it produces `encTermW (churchWordELL x)`. -/
theorem encChurchWordW_eq (x : Word) : encChurchWordW x = encTermW (churchWordELL x) := by
  simp only [encChurchWordW, encBoxIndicesW_eq, encApplyChainW_eq, churchWordELL, encTermW,
    encTokens, List.cons_append, encList_cons, encList_append, tokBox]
  rfl

/-- Strip `k` outer `pairWord` wrappers using `sndWord`. -/
private def stripSnd (k : Nat) (w : Word) : Word :=
  Nat.iterate sndWord k w

private theorem core_stripSnd (k : Nat) {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => stripSnd k (fw u)) := by
  induction k generalizing fw with
  | zero => exact hw
  | succ m ih => exact ih (core_snd_of hw)

private theorem stripSnd_boxPow (d : Nat) (t : ELLTerm) :
    stripSnd d (encTermW (boxPow d t)) = encTermW t := by
  induction d with
  | zero => rfl
  | succ k ih =>
      have hsucc : stripSnd (k + 1) (encTermW (boxPow (k + 1) t)) =
          stripSnd k (sndWord (encTermW (.box [] (boxPow k t)))) :=
        Function.iterate_succ_apply sndWord k _
      rw [hsucc]
      simpa only [encTermW, encTokens, encList_cons, sndWord_pairWord] using ih

/-- Step function decoding one unary entry of `encNatList (y.map ...)` into a bit appended to `acc`. -/
private def decBoxBitStepW (_ elemW acc : Word) : Word :=
  acc ++ [!(elemW.isEmpty)]

/-- Polynomial-time decoder extracting `y : Word` from `encTermW (boxPow d (churchWordELL y))`. -/
def decBoxedWordW (d : Nat) (w : Word) : Word :=
  let inner := stripSnd (d + 7) w
  let xsW := sndWord (fstWord inner)
  foldEncListRun decBoxBitStepW xsW xsW [] xsW

/-- `decBoxedWordW d` belongs to `CorePolyTimeFn`. -/
theorem core_decBoxedWordW (d : Nat) {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => decBoxedWordW d (fw u)) := by
  have hxs : CorePolyTimeFn (fun w => sndWord (fstWord (stripSnd (d + 7) w))) :=
    core_snd_of (core_fst_of (core_stripSnd (d + 7) core_id))
  have helem := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  have hstep : CorePolyTimeFn (fun q =>
      decBoxBitStepW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_append hacc
      (core_iteBool (core_isNil_of helem) (core_const [false]) (core_const [true]))).of_eq
      fun q => by
        dsimp only [decBoxBitStepW]
        cases (fstWord (sndWord q)).isEmpty <;> rfl
  exact core_comp (core_foldEncList hxs (core_const []) hstep hxs) hw

private theorem foldl_decBoxBitStepW_eq (u maxW : Word) :
    ∀ (y acc : Word), acc.length + y.length ≤ maxW.length →
      (y.map (fun b => List.replicate (if b then 1 else 0) true)).foldl
          (fun a e => capLen (decBoxBitStepW u e a) maxW) acc =
        acc ++ y := by
  intro y
  induction y with
  | nil => intro acc _; simp only [List.map_nil, List.foldl_nil, List.append_nil]
  | cons b bs ih =>
      intro acc hlen
      simp only [List.map_cons, List.foldl_cons, decBoxBitStepW]
      have hbit : (!(List.replicate (if b then 1 else 0) true).isEmpty) = b := by
        cases b <;> rfl
      rw [hbit]
      have hcap : (acc ++ [b]).length ≤ maxW.length := by
        simp only [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hlen
        omega
      rw [capLen_eq_of_le hcap]
      simpa only [decBoxBitStepW, List.append_assoc, List.singleton_append] using
        ih (acc ++ [b]) (by
          simp only [List.length_append, List.length_singleton]
          simp only [List.length_cons] at hlen
          omega)

/-- Exact correctness of `decBoxedWordW`: it recovers `y` from `encTermW (boxPow d (churchWordELL y))`. -/
theorem decBoxedWordW_eq (d : Nat) (y : Word) :
    decBoxedWordW d (encTermW (boxPow d (churchWordELL y))) = y := by
  unfold decBoxedWordW
  dsimp only
  have hst : stripSnd (d + 7) (encTermW (boxPow d (churchWordELL y))) =
      stripSnd 7 (encTermW (churchWordELL y)) := by
    have hcomp : stripSnd (d + 7) (encTermW (boxPow d (churchWordELL y))) =
        stripSnd 7 (stripSnd d (encTermW (boxPow d (churchWordELL y)))) := by
      simpa only [stripSnd, Nat.add_comm] using
        Function.iterate_add_apply sndWord 7 d (encTermW (boxPow d (churchWordELL y)))
    rw [hcomp, stripSnd_boxPow]
  have hch : stripSnd 7 (encTermW (churchWordELL y)) =
      encTermW (.box (y.map (fun b => if b then 1 else 0))
        (.lam (applyChain 1 y.length (.var 0)))) := by
    simp only [stripSnd, Function.iterate_succ_apply', Function.iterate_zero_apply, churchWordELL,
      encTermW, encTokens, List.cons_append, List.nil_append, encList_cons, sndWord_pairWord]
  have hxs : sndWord (fstWord (stripSnd (d + 7) (encTermW (boxPow d (churchWordELL y))))) =
      encNatList (y.map (fun b => if b then 1 else 0)) := by
    rw [hst, hch]
    simp only [encTermW, encTokens, encList_cons, tokBox, fstWord_pairWord, sndWord_pairWord]
  rw [hxs]
  unfold encNatList
  have hmap : y.map ((fun n => List.replicate n true) ∘ fun b => if b then 1 else 0) =
      y.map (fun b => List.replicate (if b then 1 else 0) true) := rfl
  rw [List.map_map, hmap]
  have hfold := foldEncListRun_eq (stepFn := decBoxBitStepW)
    (u := encList (y.map (fun x => List.replicate ((fun b => if b then 1 else 0) x) true)))
    (ws := y.map (fun b => List.replicate (if b then 1 else 0) true))
    (init := [])
    (maxW := encList (y.map (fun x => List.replicate ((fun b => if b then 1 else 0) x) true)))
    rfl
  rw [hfold, capLen_eq_of_le (Nat.zero_le _)]
  have hlen : ([] : Word).length + y.length ≤
      (encList (y.map (fun x => List.replicate ((fun b => if b then 1 else 0) x) true))).length := by
    have h1 := encList_length_ge (y.map (fun x => List.replicate ((fun b => if b then 1 else 0) x) true))
    simp only [List.length_map, List.length_nil, Nat.zero_add] at h1 ⊢
    exact h1
  exact foldl_decBoxBitStepW_eq _ _ y [] hlen

/-- Single normalization step keeping normal terms unchanged. -/
private def roundStepOrKeepW (curW : Word) : Word :=
  let nxt := roundStepW curW
  if nxt.isEmpty then curW else sndWord nxt

/-- Polynomial-time bounded `ELL2` evaluator running `roundStepW` up to the unary clock `sndWord u`. -/
def evalEllOnBudgetW (t : ELLTerm) (d : Nat) (u : Word) : Word :=
  let initW := pairWord tokApp (encTermW t ++ encChurchWordW (fstWord u))
  let maxW := List.replicate (80 * ((sndWord u).length + 1) ^ 2) true
  let nfW := (sndWord u).foldl (fun a _ => capLen (roundStepOrKeepW a) maxW) (capLen initW maxW)
  decBoxedWordW d nfW

/-- `evalEllOnBudgetW t d` belongs to `CorePolyTimeFn`. -/
theorem core_evalEllOnBudgetW (t : ELLTerm) (d : Nat) :
    CorePolyTimeFn (evalEllOnBudgetW t d) := by
  have hinit : CorePolyTimeFn (fun u =>
      pairWord tokApp (encTermW t ++ encChurchWordW (fstWord u))) :=
    core_pair (core_const tokApp) (core_append (core_const (encTermW t)) (core_encChurchWordW core_fst))
  have hcur := core_fst_of core_snd
  have hnxt := core_roundStepW hcur
  have hstep : CorePolyTimeFn (fun p =>
      roundStepOrKeepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hnxt) hcur (core_snd_of hnxt)).of_eq fun p => rfl
  have hmax : CorePolyTimeFn (fun u => List.replicate (80 * ((sndWord u).length + 1) ^ 2) true) :=
    (core_polyBudget_of (core_const (List.replicate 79 true)) core_snd 2).of_eq fun u => by
      simp only [List.length_replicate]
  exact core_decBoxedWordW d (core_foldBounded core_snd hinit hstep hmax)

private theorem roundStepOrKeepW_normal_fixed (maxW : Word) {nf : ELLTerm}
    (hnf : roundStep nf = none) (hlen : (encTermW nf).length ≤ maxW.length) :
    ∀ m : Nat,
      (List.replicate m true).foldl (fun a _ => capLen (roundStepOrKeepW a) maxW) (encTermW nf) =
        encTermW nf := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons]
      have hr : roundStepOrKeepW (encTermW nf) = encTermW nf := by
        simp only [roundStepOrKeepW, roundStepW_eq nf, hnf, List.isEmpty_nil, ↓reduceIte]
      rw [hr, capLen_eq_of_le hlen]
      exact ih

private theorem roundTrace_fold_eq {A : ELLTy} {nf : ELLTerm} {maxW : Word}
    (hnf : roundStep nf = none) :
    ∀ {s : ELLTerm} {k M : Nat},
      80 * (M + 1) ^ 2 ≤ maxW.length →
      HasType [] [] s A →
      RoundTrace s nf k M →
      ∀ fuel : Nat, k ≤ fuel →
        (List.replicate fuel true).foldl (fun a _ => capLen (roundStepOrKeepW a) maxW)
            (capLen (encTermW s) maxW) =
          encTermW nf := by
  intro s k M hmax hs htr
  induction htr with
  | refl s hsz =>
      intro fuel _
      have hs_len : (encTermW s).length ≤ maxW.length := by
        have h1 := encTermW_length_le_of_hasType hs
        have hsq : (fullSize s + 1) ^ 2 ≤ (_ + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hsz 1) 2
        omega
      rw [capLen_eq_of_le hs_len]
      exact roundStepOrKeepW_normal_fixed maxW hnf hs_len fuel
  | @step t t' _ _ _ hsz hst _ ih =>
      intro fuel hle
      cases fuel with
      | zero => omega
      | succ fuel' =>
          have hs_len : (encTermW t).length ≤ maxW.length := by
            have h1 := encTermW_length_le_of_hasType hs
            have hsq : (fullSize t + 1) ^ 2 ≤ (_ + 1) ^ 2 :=
              Nat.pow_le_pow_left (Nat.add_le_add_right hsz 1) 2
            omega
          rw [capLen_eq_of_le hs_len, List.replicate_succ, List.foldl_cons]
          have hstep_w : roundStepOrKeepW (encTermW t) = encTermW t' := by
            simp only [roundStepOrKeepW, roundStepW_eq t, hst]
            have hne : (pairWord [true] (encTermW t')).isEmpty = false := rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
          rw [hstep_w]
          exact ih hnf hmax (ellStep_preserves_typing hs (roundStep_sound hst)) fuel' (by omega)

/-- Exact correctness of `evalEllOnBudgetW` when supplied an elementary normalization clock. -/
theorem evalEllOnBudgetW_correct {f : Word → Word} {t : ELLTerm} {d : Nat}
    (ht : HasType [] [] t (.lolli wordELLTy (bangPow d wordELLTy)))
    (heval : ∀ w : Word, ELLSteps (.app t (churchWordELL w)) (boxPow d (churchWordELL (f w))))
    (x : Word) {clkLen : Nat}
    (hstep :
      iterExp (boxDepth (.app t (churchWordELL x)))
          ((fullSize (.app t (churchWordELL x)) + 4) ^ 3) ≤
        clkLen) :
    evalEllOnBudgetW t d (pairWord x (List.replicate clkLen true)) = f x := by
  let s0 := ELLTerm.app t (churchWordELL x)
  have hs0 : HasType [] [] s0 (bangPow d wordELLTy) :=
    hasType_app_closed ht (churchWordELL_typed x)
  obtain ⟨nf, k, htr, hsteps, hnf_norm, hk, _, huniq⟩ := ell_elementary_normalization_bound hs0
  have hnf_target : nf = boxPow d (churchWordELL (f x)) :=
    (huniq (boxPow d (churchWordELL (f x))) (heval x)
      (boxPow_isNormal d (churchWordELL_isNormal (f x)))).symm
  have hnf_none : roundStep nf = none := (roundStep_none_iff_isNormal nf).mpr hnf_norm
  have hmax : 80 * (iterExp (boxDepth s0) ((fullSize s0 + 4) ^ 3) + 1) ^ 2 ≤
      (List.replicate (80 * ((List.replicate clkLen true).length + 1) ^ 2) true).length := by
    simp only [List.length_replicate]
    exact Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left (Nat.add_le_add_right hstep 1) 2)
  have hfold := roundTrace_fold_eq hnf_none hmax hs0 htr clkLen (Nat.le_trans hk hstep)
  have hinit_eq : pairWord tokApp (encTermW t ++ encChurchWordW x) = encTermW s0 := by
    simp only [s0, encChurchWordW_eq, encTermW, encTokens, List.cons_append, encList_cons,
      encList_append]
  unfold evalEllOnBudgetW
  simp only [fstWord_pairWord, sndWord_pairWord, hinit_eq, hfold, hnf_target]
  exact decBoxedWordW_eq d (f x)

/-- **Soundness (`ELL2 ⊆ ELEMENTARY`):**
Every `ELL2`-computable word function `f` is computable on a physical 3-symbol `BinaryMachine`
within Kalmár elementary time (`BMElementaryFn f`). -/
theorem ellComputable_implies_bmElementaryFn {f : Word → Word} (hf : ELLComputable f) :
    BMElementaryFn f := by
  rcases hf with ⟨t, d, ht, heval⟩
  obtain ⟨w⟩ := (bm_heyting_search_lattice_synthesis.1 (evalEllOnBudgetW t d)).mp
    (core_evalEllOnBudgetW t d)
  let dClk := boxDepth t + 3
  let sClk := fullSize t + 64
  refine bmElementaryFn_of_sprog_chain_bm
    (prep := fun x => pairWord x (List.replicate (iterExp dClk (x.length + sClk)) true))
    (padElemSProg dClk sClk) (padElemSProg_len_pos dClk sClk) w (dClk + 1) (sClk + dClk + 20)
    (fun x => ?_)
  obtain ⟨tRun, mRun, htRun, hmRun, hsr⟩ := padElemSProg_runs dClk sClk x
  refine ⟨tRun, mRun, ?_, ?_, hsr, ?_⟩
  · simpa only [Nat.add_assoc] using htRun
  · simpa only [Nat.add_assoc] using hmRun
  · have hbd : boxDepth (.app t (churchWordELL x)) ≤ boxDepth t + 1 := by
      simp only [boxDepth, churchWordELL_boxDepth]
      omega
    have hpoly : (fullSize (.app t (churchWordELL x)) + 4) ^ 3 ≤
        iterExp 2 (x.length + sClk) := by
      have hsz : fullSize (.app t (churchWordELL x)) + 4 ≤ 3 * (x.length + fullSize t + 6) := by
        simp only [fullSize, churchWordELL_fullSize]
        omega
      have hcube : (fullSize (.app t (churchWordELL x)) + 4) ^ 3 ≤
          27 * (x.length + fullSize t + 6) ^ 3 := by
        calc
          (fullSize (.app t (churchWordELL x)) + 4) ^ 3 ≤
              (3 * (x.length + fullSize t + 6)) ^ 3 := Nat.pow_le_pow_left hsz 3
          _ = 27 * (x.length + fullSize t + 6) ^ 3 := by rw [Nat.mul_pow]
      have hexp := poly_le_iterExp2 27 3 (x.length + fullSize t + 5)
      have hmon : iterExp 2 (x.length + fullSize t + 5 + 27 + 3 + 2) ≤
          iterExp 2 (x.length + sClk) :=
        iterExp_mono_right_eq 2 _ _ (by simp only [sClk]; omega)
      exact Nat.le_trans hcube (Nat.le_trans hexp hmon)
    have hclock :
        iterExp (boxDepth (.app t (churchWordELL x)))
            ((fullSize (.app t (churchWordELL x)) + 4) ^ 3) ≤
          iterExp dClk (x.length + sClk) := by
      calc
        iterExp (boxDepth (.app t (churchWordELL x)))
            ((fullSize (.app t (churchWordELL x)) + 4) ^ 3) ≤
            iterExp (boxDepth (.app t (churchWordELL x))) (iterExp 2 (x.length + sClk)) :=
          iterExp_mono_right_eq _ _ _ hpoly
        _ = iterExp (boxDepth (.app t (churchWordELL x)) + 2) (x.length + sClk) :=
          iterExp_comp_eq _ 2 _
        _ ≤ iterExp dClk (x.length + sClk) :=
          iterExp_mono_left_eq _ dClk _ (by simp only [dClk]; omega)
    exact evalEllOnBudgetW_correct ht heval x hclock

/-- **Exact Bidirectional Equivalence (`ELL2 = ELEMENTARY`):**
A word function `f : Word → Word` is representable in stratified second-order Elementary Linear
Logic (`ELLComputable f`) if and only if it is computable in Kalmár elementary time on a physical
3-symbol `BinaryMachine` (`BMElementaryFn f`). -/
theorem ellComputable_iff_bmElementaryFn (f : Word → Word) :
    ELLComputable f ↔ BMElementaryFn f :=
  ⟨ellComputable_implies_bmElementaryFn, bmElementaryFn_implies_ellComputable⟩

/-- **Substructural & Bounded-Arithmetic Three-Regime Synthesis:**
Synthesizes the three proof-theoretic / complexity regimes across `S¹₂`, `ELL2`, and `LL`/`LK`:
1. **Regime I (Polynomial-Time Bounded Arithmetic `S¹₂`):** `S¹₂ ⊊ S¹₂ + Exp` strictly
   (`WilkieParisExpIndependence.s12_strictly_weaker_than_s12_plus_exp`, unprovability of `Exp`).
2. **Regime II (Stratified Elementary Linear Logic `ELL2 = ELEMENTARY`):**
   Subject reduction, box-depth stratification, unique normal forms, `iterExp d (poly S)`
   round-by-round cut-elimination, and exact bidirectional equivalence `ELLComputable ↔ BMElementaryFn`.
3. **Regime III (Unstratified `LL` / `LK` Nonelementary `Tower(n)` Regime):**
   Adding dereliction and digging recovers `Tower(n)` normal-form blowup strictly dominating every
   fixed-depth `ELL2` envelope, matching `StatmanOrevkovNonelementarySpeedup.cut_elimination_three_regime_panorama`. -/
theorem ell_bounded_arith_three_regimes_synthesis :
    -- Regime I: Wilkie-Paris unprovability of Exp in S¹₂
    ((∀ {ctx : Nat} {Γ Δ : List (PNP.S12FreeCutElimination.FOForm ctx)},
        PNP.S12FreeCutElimination.FOS12Proof PNP.BussS12Witnessing.BussBasicAx Γ Δ →
          PNP.WilkieParisExpIndependence.S12PlusExpProof
            (Γ.map PNP.WilkieParisExpIndependence.ofFOForm)
            (Δ.map PNP.WilkieParisExpIndependence.ofFOForm)) ∧
      IsEmpty (PNP.WilkieParisExpIndependence.S12PlusExpProof
        ([] : List (PNP.WilkieParisExpIndependence.ExpForm 0)) [.bot]) ∧
      ∃ ψ : PNP.S12FreeCutElimination.FOForm 0,
        PNP.WilkieParisExpIndependence.S12PlusExpProof []
          [PNP.WilkieParisExpIndependence.ofFOForm ψ] ∧
        IsEmpty (PNP.S12FreeCutElimination.FOS12Proof
          PNP.BussS12Witnessing.BussBasicAx [] [ψ])) ∧
    -- Regime II: Exact ELL2 = ELEMENTARY & stratified cut-elimination
    ((∀ f : Word → Word, ELLComputable f ↔ BMElementaryFn f) ∧
      (∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
        HasType Δ Γ t A →
        ∃ nf k,
          RoundTrace t nf k (iterExp (boxDepth t) ((fullSize t + 4) ^ 3)) ∧
          ELLSteps t nf ∧
          IsNormal nf ∧
          k ≤ iterExp (boxDepth t) ((fullSize t + 4) ^ 3) ∧
          fullSize nf ≤ iterExp (boxDepth t) ((fullSize t + 4) ^ 3) ∧
          (∀ nf', ELLSteps t nf' → IsNormal nf' → nf' = nf)) ∧
      (∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t t' : ELLTerm} {A : ELLTy},
        HasType Δ Γ t A → ELLStep t t' →
        HasType Δ Γ t' A ∧ boxDepth t' ≤ boxDepth t)) ∧
    -- Regime III: Unstratified dereliction+digging Tower(n) separation
    (∀ d : Nat,
      (∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
        HasType Δ Γ t A → boxDepth t ≤ d →
        ∃ nf k, ELLSteps t nf ∧ IsNormal nf ∧
          k ≤ iterExp d ((fullSize t + 4) ^ 3) ∧
          fullSize nf ≤ iterExp d ((fullSize t + 4) ^ 3)) ∧
      (∃ N : Nat, ∀ n ≥ N,
        let t := LLTerm.app towerLL (churchNatLL n)
        let nf := churchNatLL (StatmanOrevkovNonelementarySpeedup.tower n)
        LLHasType [] [] t natLLTy ∧ LLSteps t nf ∧ IsLLNormal nf ∧
        iterExp d ((llSize t + 4) ^ 3) < llSize nf)) := by
  refine ⟨PNP.WilkieParisExpIndependence.s12_strictly_weaker_than_s12_plus_exp, ?_,
    fun d => ell_vs_ll_tower_separation d⟩
  refine ⟨ellComputable_iff_bmElementaryFn, fun ht => ell_elementary_normalization_bound ht,
    fun ht hs => ⟨ellStep_preserves_typing ht hs, ellStep_preserves_boxDepth hs⟩⟩

end SoundnessAndEquiv

end PNP.ElementaryLinearLogic
