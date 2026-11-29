import PNP.ElementaryLinearLogicSoundness

/-!
# Soundness Infrastructure Part II: Polynomial-Time `ELL2` Round-Step Simulation (`roundStepW`)

This module implements and verifies the `CorePolyTimeFn` single-round cut-reduction transducer
`roundStepW` backing `ELL2` soundness (`ELL2 ⊆ ELEMENTARY`) on physical 3-symbol `BinaryMachine`s:

1. **Bottom-Up Unary/Binary Local Contractions (`roundUnaryEntry`, `roundBinaryEntry`):**
   Performs depth-0 linear beta, pair, unit, and exponential commutative/beta reductions directly
   on serialized `encTermW` payloads via `substLin0W`, `substLin01W`, and `substBang0W`.
2. **One-Pass Postorder Round Transducer (`roundStepW`, `core_roundStepW`, `roundStepW_eq`):**
   Simulates `roundStep : ELLTerm → Option ELLTerm` over `encTokens t` inside `CorePolyTimeFn`.

Note: Unlike Olivier Laurent's Coq `Yalla` library (which formalizes standard Linear Logic without
elementary time complexity bounds or physical machine simulation), all reduction bounds and
`BinaryMachine` transducers constructed here target Kalmár `ELEMENTARY`.
-/

namespace PNP.ElementaryLinearLogic

open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

/-! ### Part 3: Bottom-Up 1-Pass `roundStepW` in `CorePolyTimeFn` (`RoundStepSim`) -/

section RoundStepSim

private theorem shiftAbove_one_eq : shiftAbove 1 1 = liftRen (· + 1) := by
  funext i
  cases i with
  | zero => rfl
  | succ k => simp [shiftAbove, liftRen]

private theorem encTermW_renBang_succ_le (u : ELLTerm) :
    (encTermW (renBang (· + 1) u)).length ≤ 5 * (encTermW u).length := by
  rw [← shiftAbove_zero 1]
  exact Nat.le_trans (encTermW_renBang_shift_le 0 1 u) (by omega)

private theorem encTermW_renBang_lift_le (b : ELLTerm) :
    (encTermW (renBang (liftRen (· + 1)) b)).length ≤ 5 * (encTermW b).length := by
  rw [← shiftAbove_one_eq]
  exact Nat.le_trans (encTermW_renBang_shift_le 1 1 b) (by omega)

private theorem encTermW_unary_length (tok : Word) (ws : List Word) :
    (encList (tok :: ws)).length = 2 * tok.length + 1 + (encList ws).length := by
  simp only [encList_cons, pairWord_length]
  omega

private theorem encTermW_binary_length (tok : Word) (xs ys : List Word) :
    (encList ((tok :: xs) ++ ys)).length =
      2 * tok.length + 1 + (encList xs).length + (encList ys).length := by
  simp only [List.cons_append, encList_cons, encList_append, pairWord_length, List.length_append]
  omega

private theorem substLinSmall_encLen_le {M : Nat} (hM : 1 ≤ M) {σ : List ELLTerm}
    (hS : ∀ w ∈ σ, (encTermW w).length ≤ M) {t : ELLTerm} (ht : (encTermW t).length ≤ M) :
    (encTermW (substLin (genLinEnvAt true 0 0 σ) t)).length ≤
      (encTermW t).length + 81 * M ^ 4 := by
  have htokM := Nat.le_trans (encList_length_ge (encTokens t)) ht
  have hlin := encTermW_substLin_genLinEnvAt_le true (2 * M) (2 * M) M σ hS 0 0 t
    (by omega) (by omega)
  have h1 : 1 + 4 * (2 * M) ≤ 9 * M := by omega
  have hm1 := Nat.mul_le_mul h1 h1
  have hm2 := Nat.mul_le_mul_right M hm1
  have hm3 := Nat.mul_le_mul htokM hm2
  have hp4 : M ^ 4 = M * (M * (M * M)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  have h81 : M * (9 * M * (9 * M) * M) = 81 * M ^ 4 := by
    calc M * (9 * M * (9 * M) * M)
        = (9 * 9) * (M * (M * (M * M))) := by ac_rfl
      _ = 81 * M ^ 4 := by rw [← hp4]
  omega

private theorem substBang0_encLen_le {M : Nat} (hM : 64 ≤ M) {xs : List Nat}
    {body b : ELLTerm} (hxs : (encNatList xs).length ≤ M) (hbody : (encTermW body).length ≤ M)
    (hb : (encTermW b).length ≤ M) :
    (encTermW (substBang0 xs body b)).length ≤ (encTermW b).length + 1500 * M ^ 7 := by
  have htokM := Nat.le_trans (encList_length_ge (encTokens b)) hb
  have hlin := encTermW_substBangPar_bang0_le xs body hM hxs hbody 0 b hb (by omega)
  have hmul := Nat.mul_le_mul_right (1500 * M ^ 6) htokM
  have hp7 : M * (1500 * M ^ 6) = 1500 * M ^ 7 := by
    rw [Nat.mul_left_comm, ← Nat.pow_succ']
  rw [substBang0, ← bang0EnvAt_zero]
  omega

private theorem unary_step_encLen_le {stepFn : ELLTerm → Option ELLTerm}
    {ctor : ELLTerm → ELLTerm} {tok : Word} {t s' : ELLTerm} {Δ : Nat}
    (hc : ∀ x, (encTermW (ctor x)).length = 2 * tok.length + 1 + (encTermW x).length)
    (hs : (stepFn t).map ctor = some s')
    (ih : ∀ t', stepFn t = some t' → (encTermW t').length ≤ (encTermW t).length + Δ) :
    (encTermW s').length ≤ (encTermW (ctor t)).length + Δ := by
  cases h : stepFn t with
  | none => simp [h] at hs
  | some t' =>
      simp only [h, Option.map_some, Option.some.injEq] at hs
      subst hs
      have h1 := ih t' h
      rw [hc t', hc t]
      omega

private theorem binary_step_encLen_le {stepFn : ELLTerm → Option ELLTerm}
    {ctor : ELLTerm → ELLTerm → ELLTerm} {tok : Word} {a b s' : ELLTerm} {Δ : Nat}
    (hc : ∀ x y,
      (encTermW (ctor x y)).length = 2 * tok.length + 1 + (encTermW x).length + (encTermW y).length)
    (hs : Option.casesOn (stepFn a) ((stepFn b).map (ctor a)) (fun a' => some (ctor a' b)) = some s')
    (iha : ∀ a', stepFn a = some a' → (encTermW a').length ≤ (encTermW a).length + Δ)
    (ihb : ∀ b', stepFn b = some b' → (encTermW b').length ≤ (encTermW b).length + Δ) :
    (encTermW s').length ≤ (encTermW (ctor a b)).length + Δ := by
  cases ha : stepFn a with
  | some a' =>
      simp only [ha, Option.some.injEq] at hs
      subst hs
      have h1 := iha a' ha
      rw [hc a' b, hc a b]
      omega
  | none =>
      simp only [ha] at hs
      cases hb : stepFn b with
      | none => simp [hb] at hs
      | some b' =>
          simp only [hb, Option.map_some, Option.some.injEq] at hs
          subst hs
          have h2 := ihb b' hb
          rw [hc a b', hc a b]
          omega

private theorem comm_letBang_bin_encLen_le {M : Nat}
    {tok : Word} {c1 : ELLTerm → ELLTerm → ELLTerm}
    (hc1 : ∀ x y, (encTermW (c1 x y)).length =
      2 * tok.length + 1 + (encTermW x).length + (encTermW y).length)
    {e t0 b b' : ELLTerm} (hb : (encTermW b).length ≤ M)
    (hrb : (encTermW b').length ≤ 5 * (encTermW b).length) :
    (encTermW (.letBang e (c1 t0 b'))).length ≤ (encTermW (c1 (.letBang e t0) b)).length + 82 * M ^ 4 := by
  have hM4 : 4 * M ≤ 82 * M ^ 4 := by
    have := Nat.le_self_pow (by omega : 4 ≠ 0) M
    omega
  have hlb : ∀ x y, (encTermW (.letBang x y)).length =
      2 * tokLetBang.length + 1 + (encTermW x).length + (encTermW y).length :=
    fun x y => encTermW_binary_length tokLetBang (encTokens x) (encTokens y)
  rw [hlb, hc1, hc1, hlb]
  omega

/-- Numeric constructor tag in `0..10` matching `tokVar`..`tokBox`. -/
private def termTag : ELLTerm → Nat
  | .var _ => 0
  | .unit => 1
  | .lam _ => 2
  | .tlam _ => 3
  | .tapp _ => 4
  | .app _ _ => 5
  | .pair _ _ => 6
  | .letPair _ _ => 7
  | .letUnit _ _ => 8
  | .letBang _ _ => 9
  | .box _ _ => 10

private theorem ite_termTag_ne {α : Type} (t : ELLTerm) (k : Nat) (a b : α) (h : termTag t ≠ k) :
    (if (termTag t == k) = true then a else b) = b := by
  simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

private theorem tagOfTerm_eq (t : ELLTerm) :
    fstWord (fstWord (encTermW t)) = List.replicate (termTag t) true := by
  cases t with
  | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _
  | letUnit _ _ | letBang _ _ | box _ _ =>
      simp only [encTermW, encTokens, List.cons_append, encList_cons, fstWord_pairWord,
        List.replicate_zero, tokVar, tokUnit, tokLam, tokTlam, tokTapp, tokApp, tokPair,
        tokLetPair, tokLetUnit, tokLetBang, tokBox, termTag]

private theorem tagOfTerm_length (t : ELLTerm) :
    (fstWord (fstWord (encTermW t))).length = termTag t := by
  rw [tagOfTerm_eq, List.length_replicate]

private theorem stepDepth0LinComm_tapp_congr {t : ELLTerm}
    (htl : termTag t ≠ 3) (hlb : termTag t ≠ 9) :
    stepDepth0LinComm (.tapp t) = (stepDepth0LinComm t).map .tapp := by
  cases t with
  | tlam _ => exact absurd rfl htl
  | letBang _ _ => exact absurd rfl hlb
  | var _ | unit | lam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | box _ _ => rfl

private theorem stepDepth0LinComm_app_congr {t u : ELLTerm}
    (hl : termTag t ≠ 2) (hlb : termTag t ≠ 9) :
    stepDepth0LinComm (.app t u) =
      Option.casesOn (stepDepth0LinComm t) ((stepDepth0LinComm u).map (.app t))
        (fun t' => some (.app t' u)) := by
  have hm : stepDepth0LinComm (.app t u) =
      match stepDepth0LinComm t with
      | some t' => some (.app t' u)
      | none => (stepDepth0LinComm u).map (.app t) := by
    cases t with
    | lam _ => exact absurd rfl hl
    | letBang _ _ => exact absurd rfl hlb
    | var _ | unit | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _
    | box _ _ => rfl
  rw [hm]
  cases stepDepth0LinComm t
  · rfl
  · rfl

private theorem stepDepth0LinComm_letPair_congr {p t : ELLTerm}
    (hp : termTag p ≠ 6) (hlb : termTag p ≠ 9) :
    stepDepth0LinComm (.letPair p t) =
      Option.casesOn (stepDepth0LinComm p) ((stepDepth0LinComm t).map (.letPair p))
        (fun p' => some (.letPair p' t)) := by
  have hm : stepDepth0LinComm (.letPair p t) =
      match stepDepth0LinComm p with
      | some p' => some (.letPair p' t)
      | none => (stepDepth0LinComm t).map (.letPair p) := by
    cases p with
    | pair _ _ => exact absurd rfl hp
    | letBang _ _ => exact absurd rfl hlb
    | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | letPair _ _ | letUnit _ _
    | box _ _ => rfl
  rw [hm]
  cases stepDepth0LinComm p
  · rfl
  · rfl

private theorem stepDepth0LinComm_letUnit_congr {u t : ELLTerm}
    (hu : termTag u ≠ 1) (hlb : termTag u ≠ 9) :
    stepDepth0LinComm (.letUnit u t) =
      Option.casesOn (stepDepth0LinComm u) ((stepDepth0LinComm t).map (.letUnit u))
        (fun u' => some (.letUnit u' t)) := by
  have hm : stepDepth0LinComm (.letUnit u t) =
      match stepDepth0LinComm u with
      | some u' => some (.letUnit u' t)
      | none => (stepDepth0LinComm t).map (.letUnit u) := by
    cases u with
    | unit => exact absurd rfl hu
    | letBang _ _ => exact absurd rfl hlb
    | var _ | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _
    | box _ _ => rfl
  rw [hm]
  cases stepDepth0LinComm u
  · rfl
  · rfl

private theorem stepDepth0LinComm_letBang_congr {e t : ELLTerm} (hlb : termTag e ≠ 9) :
    stepDepth0LinComm (.letBang e t) =
      Option.casesOn (stepDepth0LinComm e) ((stepDepth0LinComm t).map (.letBang e))
        (fun e' => some (.letBang e' t)) := by
  have hm : stepDepth0LinComm (.letBang e t) =
      match stepDepth0LinComm e with
      | some e' => some (.letBang e' t)
      | none => (stepDepth0LinComm t).map (.letBang e) := by
    cases e with
    | letBang _ _ => exact absurd rfl hlb
    | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _
    | letUnit _ _ | box _ _ => rfl
  rw [hm]
  cases stepDepth0LinComm e
  · rfl
  · rfl

private theorem stepDepth0BetaBang_letBang_congr {e t : ELLTerm} (hbx : termTag e ≠ 10) :
    stepDepth0BetaBang (.letBang e t) =
      Option.casesOn (stepDepth0BetaBang e) ((stepDepth0BetaBang t).map (.letBang e))
        (fun e' => some (.letBang e' t)) := by
  have hm : stepDepth0BetaBang (.letBang e t) =
      match stepDepth0BetaBang e with
      | some e' => some (.letBang e' t)
      | none => (stepDepth0BetaBang t).map (.letBang e) := by
    cases e with
    | box _ _ => exact absurd rfl hbx
    | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _
    | letUnit _ _ | letBang _ _ => rfl
  rw [hm]
  cases stepDepth0BetaBang e
  · rfl
  · rfl

private theorem roundStepAux_unary_all {M : Nat} {ctor : ELLTerm → ELLTerm} {tok : Word} {t : ELLTerm}
    (hc : ∀ x, (encTermW (ctor x)).length = 2 * tok.length + 1 + (encTermW x).length)
    (hlc : stepDepth0LinComm (ctor t) = (stepDepth0LinComm t).map ctor)
    (hbb : stepDepth0BetaBang (ctor t) = (stepDepth0BetaBang t).map ctor)
    (hins : roundStepAux true (ctor t) = (roundStepAux true t).map ctor)
    (ih : (∀ s', stepDepth0LinComm t = some s' → (encTermW s').length ≤ (encTermW t).length + 82 * M ^ 4) ∧
      (∀ s', stepDepth0BetaBang t = some s' → (encTermW s').length ≤ (encTermW t).length + 1501 * M ^ 7) ∧
      (∀ s', roundStepAux true t = some s' → (encTermW s').length ≤ (encTermW t).length + 1501 * M ^ 7)) :
    (∀ s', stepDepth0LinComm (ctor t) = some s' →
        (encTermW s').length ≤ (encTermW (ctor t)).length + 82 * M ^ 4) ∧
      (∀ s', stepDepth0BetaBang (ctor t) = some s' →
        (encTermW s').length ≤ (encTermW (ctor t)).length + 1501 * M ^ 7) ∧
      (∀ s', roundStepAux true (ctor t) = some s' →
        (encTermW s').length ≤ (encTermW (ctor t)).length + 1501 * M ^ 7) :=
  ⟨fun _ h => unary_step_encLen_le hc (hlc ▸ h) ih.1,
   fun _ h => unary_step_encLen_le hc (hbb ▸ h) ih.2.1,
   fun _ h => unary_step_encLen_le hc (hins ▸ h) ih.2.2⟩

private theorem roundStepAux_bin_rest {M : Nat} {ctor : ELLTerm → ELLTerm → ELLTerm} {tok : Word}
    {a b : ELLTerm}
    (hc : ∀ x y, (encTermW (ctor x y)).length =
      2 * tok.length + 1 + (encTermW x).length + (encTermW y).length)
    (hbb : stepDepth0BetaBang (ctor a b) =
      Option.casesOn (stepDepth0BetaBang a) ((stepDepth0BetaBang b).map (ctor a))
        (fun a' => some (ctor a' b)))
    (hins : roundStepAux true (ctor a b) =
      Option.casesOn (roundStepAux true a) ((roundStepAux true b).map (ctor a))
        (fun a' => some (ctor a' b)))
    (iha : (∀ s', stepDepth0BetaBang a = some s' → (encTermW s').length ≤ (encTermW a).length + 1501 * M ^ 7) ∧
      (∀ s', roundStepAux true a = some s' → (encTermW s').length ≤ (encTermW a).length + 1501 * M ^ 7))
    (ihb : (∀ s', stepDepth0BetaBang b = some s' → (encTermW s').length ≤ (encTermW b).length + 1501 * M ^ 7) ∧
      (∀ s', roundStepAux true b = some s' → (encTermW s').length ≤ (encTermW b).length + 1501 * M ^ 7)) :
    (∀ s', stepDepth0BetaBang (ctor a b) = some s' →
        (encTermW s').length ≤ (encTermW (ctor a b)).length + 1501 * M ^ 7) ∧
      (∀ s', roundStepAux true (ctor a b) = some s' →
        (encTermW s').length ≤ (encTermW (ctor a b)).length + 1501 * M ^ 7) :=
  ⟨fun _ h => binary_step_encLen_le hc (hbb ▸ h) iha.1 ihb.1,
   fun _ h => binary_step_encLen_le hc (hins ▸ h) iha.2 ihb.2⟩

/-- Encoded-size preservation/slack bound for all three sub-reducers of `roundStepAux`. -/
private theorem roundStepAux_encLen_le (M : Nat) (hM : 64 ≤ M) :
    ∀ s : ELLTerm, (encTermW s).length ≤ M →
      (∀ s', stepDepth0LinComm s = some s' → (encTermW s').length ≤ (encTermW s).length + 82 * M ^ 4) ∧
      (∀ s', stepDepth0BetaBang s = some s' → (encTermW s').length ≤ (encTermW s).length + 1501 * M ^ 7) ∧
      (∀ s', roundStepAux true s = some s' → (encTermW s').length ≤ (encTermW s).length + 1501 * M ^ 7)
  | .var _, _ | .unit, _ =>
      ⟨fun _ h => (by simp only [stepDepth0LinComm] at h; cases h),
       fun _ h => (by simp only [stepDepth0BetaBang] at h; cases h),
       fun _ h => (by simp only [roundStepAux] at h; cases h)⟩
  | .lam t, hs =>
      roundStepAux_unary_all (fun x => encTermW_unary_length tokLam (encTokens x))
        rfl rfl (by simp only [roundStepAux])
        (roundStepAux_encLen_le M hM t (Nat.le_trans (encTermW_child_lam t) hs))
  | .tlam t, hs =>
      roundStepAux_unary_all (fun x => encTermW_unary_length tokTlam (encTokens x))
        rfl rfl (by simp only [roundStepAux])
        (roundStepAux_encLen_le M hM t (Nat.le_trans (encTermW_child_tlam t) hs))
  | .tapp t, hs => by
      have ih := roundStepAux_encLen_le M hM t (Nat.le_trans (encTermW_child_tapp t) hs)
      refine ⟨fun s' h => ?_,
        fun _ h => unary_step_encLen_le (fun x => encTermW_unary_length tokTapp (encTokens x))
          (by simpa [stepDepth0BetaBang] using h) ih.2.1,
        fun _ h => unary_step_encLen_le (fun x => encTermW_unary_length tokTapp (encTokens x))
          (by simpa [roundStepAux] using h) ih.2.2⟩
      cases t with
      | tlam u =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h; subst h
          have h1 := encTermW_child_tlam u; have h2 := encTermW_child_tapp (.tlam u); omega
      | letBang e u =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h; subst h
          have hlb : ∀ x y, (encTermW (.letBang x y)).length =
              2 * tokLetBang.length + 1 + (encTermW x).length + (encTermW y).length :=
            fun x y => encTermW_binary_length tokLetBang (encTokens x) (encTokens y)
          have htp : ∀ x, (encTermW (.tapp x)).length =
              2 * tokTapp.length + 1 + (encTermW x).length :=
            fun x => encTermW_unary_length tokTapp (encTokens x)
          rw [hlb, htp, htp, hlb]; omega
      | var _ | unit | lam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | box _ _ =>
          rw [stepDepth0LinComm_tapp_congr (by simp [termTag]) (by simp [termTag])] at h
          exact unary_step_encLen_le (fun x => encTermW_unary_length tokTapp (encTokens x)) h ih.1
  | .pair a b, hs => by
      have hch := encTermW_binary_children tokPair a b
      have iha := roundStepAux_encLen_le M hM a (Nat.le_trans hch.1 hs)
      have ihb := roundStepAux_encLen_le M hM b (Nat.le_trans hch.2 hs)
      have hc : ∀ x y, (encTermW (.pair x y)).length =
          2 * tokPair.length + 1 + (encTermW x).length + (encTermW y).length :=
        fun x y => encTermW_binary_length tokPair (encTokens x) (encTokens y)
      exact ⟨fun _ h => binary_step_encLen_le hc (by
          cases h0 : stepDepth0LinComm a with
          | none => simpa only [stepDepth0LinComm, h0] using h
          | some a' => simpa only [stepDepth0LinComm, h0] using h) iha.1 ihb.1,
        roundStepAux_bin_rest hc (by cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0])
          (by cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]) iha.2 ihb.2⟩
  | .app a b, hs => by
      have hch := encTermW_binary_children tokApp a b
      have ha : (encTermW a).length ≤ M := Nat.le_trans hch.1 hs
      have hb : (encTermW b).length ≤ M := Nat.le_trans hch.2 hs
      have iha := roundStepAux_encLen_le M hM a ha
      have ihb := roundStepAux_encLen_le M hM b hb
      have hc : ∀ x y, (encTermW (.app x y)).length =
          2 * tokApp.length + 1 + (encTermW x).length + (encTermW y).length :=
        fun x y => encTermW_binary_length tokApp (encTokens x) (encTokens y)
      refine ⟨fun s' h => ?_,
        roundStepAux_bin_rest hc (by cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0])
          (by cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]) iha.2 ihb.2⟩
      cases a with
      | lam t0 =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h
          subst h
          have hsub := substLinSmall_encLen_le (by omega) (σ := [b])
            (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hb)
            (Nat.le_trans (encTermW_child_lam t0) ha)
          rw [genLinEnvAt_substLin0 b] at hsub
          change (encTermW (substLin0 b t0)).length ≤ (encTermW t0).length + 81 * M ^ 4 at hsub
          have h1 := encTermW_child_lam t0
          have h2 : (encTermW (.lam t0)).length ≤ (encTermW (.app (.lam t0) b)).length := hch.1
          omega
      | letBang e t0 =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h
          subst h
          exact comm_letBang_bin_encLen_le hc hb (encTermW_renBang_succ_le b)
      | var _ | unit | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | box _ _ =>
          rw [stepDepth0LinComm_app_congr (by simp [termTag]) (by simp [termTag])] at h
          exact binary_step_encLen_le hc h iha.1 ihb.1
  | .letPair a b, hs => by
      have hch := encTermW_binary_children tokLetPair a b
      have ha : (encTermW a).length ≤ M := Nat.le_trans hch.1 hs
      have hb : (encTermW b).length ≤ M := Nat.le_trans hch.2 hs
      have iha := roundStepAux_encLen_le M hM a ha
      have ihb := roundStepAux_encLen_le M hM b hb
      have hc : ∀ x y, (encTermW (.letPair x y)).length =
          2 * tokLetPair.length + 1 + (encTermW x).length + (encTermW y).length :=
        fun x y => encTermW_binary_length tokLetPair (encTokens x) (encTokens y)
      refine ⟨fun s' h => ?_,
        roundStepAux_bin_rest hc (by cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0])
          (by cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]) iha.2 ihb.2⟩
      cases a with
      | pair u v =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h
          subst h
          have hpch := encTermW_binary_children tokPair u v
          have hsub := substLinSmall_encLen_le (by omega) (σ := [u, v])
            (fun w hw => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact Nat.le_trans hpch.1 ha
              · exact Nat.le_trans hpch.2 ha) hb
          rw [genLinEnvAt_substLin01 u v] at hsub
          change (encTermW (substLin01 u v b)).length ≤ (encTermW b).length + 81 * M ^ 4 at hsub
          have hcb : (encTermW b).length ≤ (encTermW (.letPair (.pair u v) b)).length := hch.2
          omega
      | letBang e t0 =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h
          subst h
          exact comm_letBang_bin_encLen_le hc hb (encTermW_renBang_succ_le b)
      | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | letPair _ _ | letUnit _ _ | box _ _ =>
          rw [stepDepth0LinComm_letPair_congr (by simp [termTag]) (by simp [termTag])] at h
          exact binary_step_encLen_le hc h iha.1 ihb.1
  | .letUnit a b, hs => by
      have hch := encTermW_binary_children tokLetUnit a b
      have hb : (encTermW b).length ≤ M := Nat.le_trans hch.2 hs
      have iha := roundStepAux_encLen_le M hM a (Nat.le_trans hch.1 hs)
      have ihb := roundStepAux_encLen_le M hM b hb
      have hc : ∀ x y, (encTermW (.letUnit x y)).length =
          2 * tokLetUnit.length + 1 + (encTermW x).length + (encTermW y).length :=
        fun x y => encTermW_binary_length tokLetUnit (encTokens x) (encTokens y)
      refine ⟨fun s' h => ?_,
        roundStepAux_bin_rest hc (by cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0])
          (by cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]) iha.2 ihb.2⟩
      cases a with
      | unit =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h
          subst h
          have hcb : (encTermW b).length ≤ (encTermW (.letUnit .unit b)).length := hch.2
          omega
      | letBang e t0 =>
          simp only [stepDepth0LinComm, Option.some.injEq] at h
          subst h
          exact comm_letBang_bin_encLen_le hc hb (encTermW_renBang_succ_le b)
      | var _ | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | box _ _ =>
          rw [stepDepth0LinComm_letUnit_congr (by simp [termTag]) (by simp [termTag])] at h
          exact binary_step_encLen_le hc h iha.1 ihb.1
  | .letBang a b, hs => by
      have hch := encTermW_binary_children tokLetBang a b
      have ha : (encTermW a).length ≤ M := Nat.le_trans hch.1 hs
      have hb : (encTermW b).length ≤ M := Nat.le_trans hch.2 hs
      have iha := roundStepAux_encLen_le M hM a ha
      have ihb := roundStepAux_encLen_le M hM b hb
      have hc : ∀ x y, (encTermW (.letBang x y)).length =
          2 * tokLetBang.length + 1 + (encTermW x).length + (encTermW y).length :=
        fun x y => encTermW_binary_length tokLetBang (encTokens x) (encTokens y)
      refine ⟨fun s' h => ?_, fun s' h => ?_,
        fun _ h => binary_step_encLen_le hc (by
          cases h0 : roundStepAux true a with
          | none => simpa only [roundStepAux, h0] using h
          | some a' => simpa only [roundStepAux, h0] using h) iha.2.2 ihb.2.2⟩
      · cases a with
        | letBang e t0 =>
            simp only [stepDepth0LinComm, Option.some.injEq] at h
            subst h
            exact comm_letBang_bin_encLen_le hc hb (encTermW_renBang_lift_le b)
        | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _
        | box _ _ =>
            rw [stepDepth0LinComm_letBang_congr (by simp [termTag])] at h
            exact binary_step_encLen_le hc h iha.1 ihb.1
      · cases a with
        | box xs body =>
            simp only [stepDepth0BetaBang, Option.some.injEq] at h
            subst h
            have hbp := encTermW_box_parts xs body
            have hsub := substBang0_encLen_le hM (Nat.le_trans hbp.1 ha) (Nat.le_trans hbp.2 ha) hb
            have hcb : (encTermW b).length ≤ (encTermW (.letBang (.box xs body) b)).length := hch.2
            omega
        | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _
        | letBang _ _ =>
            rw [stepDepth0BetaBang_letBang_congr (by simp [termTag])] at h
            exact binary_step_encLen_le hc h iha.2.1 ihb.2.1
  | .box xs body, hs => by
      have hbp := encTermW_box_parts xs body
      have ih := roundStepAux_encLen_le M hM body (Nat.le_trans hbp.2 hs)
      refine ⟨fun _ h => ?_, fun _ h => ?_, fun s' h => ?_⟩
      · simp only [stepDepth0LinComm] at h
        cases h
      · simp only [stepDepth0BetaBang] at h
        cases h
      have hrt : roundStepAux true (.box xs body) = (roundStepAux false body).map (.box xs) := by
        simp only [roundStepAux]
      rw [hrt] at h
      cases hrf : roundStepAux false body with
      | none => rw [hrf] at h; cases h
      | some body' =>
          rw [hrf] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have hrf' : (encTermW body').length ≤ (encTermW body).length + 1501 * M ^ 7 := by
            simp only [roundStepAux] at hrf
            cases h1 : stepDepth0LinComm body with
            | some b1 =>
                simp only [h1, Option.some.injEq] at hrf; subst hrf
                have hM47 : 82 * M ^ 4 ≤ 1501 * M ^ 7 := by
                  have := Nat.pow_le_pow_right (by omega : 1 ≤ M) (by omega : 4 ≤ 7); omega
                exact Nat.le_trans (ih.1 b1 h1) (by omega)
            | none =>
                cases h2 : stepDepth0BetaBang body with
                | some b2 =>
                    simp only [h1, h2, Option.some.injEq] at hrf; subst hrf; exact ih.2.1 b2 h2
                | none =>
                    simp only [h1, h2] at hrf; exact ih.2.2 body' hrf
          have hbx : ∀ x, (encTermW (.box xs x)).length =
              2 * (tokBox xs).length + 1 + (encTermW x).length :=
            fun x => encTermW_unary_length (tokBox xs) (encTokens x)
          rw [hbx body', hbx body]; omega

/-- Choice combinator returning `a` if nonempty, else `b`. -/
private def optOrW (a b : Word) : Word :=
  if a.isEmpty then b else a

/-- Composition wrapper for `optOrW` in `CorePolyTimeFn`. -/
private theorem core_optOr {fa fb : Word → Word} (ca : CorePolyTimeFn fa) (cb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => optOrW (fa x) (fb x)) :=
  (core_iteBool (core_isNil_of ca) cb ca).of_eq fun x => by
    simp only [optOrW]

/-- Prepends token `tokW` onto `w` when `w` is nonempty. -/
private def wrapTokW (tokW w : Word) : Word :=
  if w.isEmpty then [] else pairWord tokW w

/-- Composition wrapper for `wrapTokW` in `CorePolyTimeFn`. -/
private theorem core_wrapTok {ft fw : Word → Word} (ct : CorePolyTimeFn ft) (cw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => wrapTokW (ft x) (fw x)) :=
  (core_iteBool (core_isNil_of cw) (core_const []) (core_pair ct cw)).of_eq fun x => by
    simp only [wrapTokW]

/-- Standard left-to-right binary congruence step on encoded terms. -/
private def binStepW (tokW optL origL origR optR : Word) : Word :=
  if optL.isEmpty then
    if optR.isEmpty then [] else pairWord tokW (origL ++ optR)
  else
    pairWord tokW (optL ++ origR)

/-- Composition wrapper for `binStepW` in `CorePolyTimeFn`. -/
private theorem core_binStep {ft fOL fL fR fOR : Word → Word}
    (ct : CorePolyTimeFn ft) (cOL : CorePolyTimeFn fOL) (cL : CorePolyTimeFn fL)
    (cR : CorePolyTimeFn fR) (cOR : CorePolyTimeFn fOR) :
    CorePolyTimeFn (fun x => binStepW (ft x) (fOL x) (fL x) (fR x) (fOR x)) :=
  (core_iteBool (core_isNil_of cOL)
    (core_iteBool (core_isNil_of cOR) (core_const []) (core_pair ct (core_append cL cOR)))
    (core_pair ct (core_append cOL cR))).of_eq fun x => by
      simp only [binStepW]

/-- Packs the five fields of a bottom-up `roundStepW` subtree entry. -/
private def roundEntrySpec (origW lcW bbW insW childW : Word) : Word :=
  pairWord origW (pairWord lcW (pairWord bbW (pairWord insW childW)))

/-- Composition wrapper for `roundEntrySpec` in `CorePolyTimeFn`. -/
private theorem core_roundEntrySpec {f0 f1 f2 f3 f4 : Word → Word}
    (c0 : CorePolyTimeFn f0) (c1 : CorePolyTimeFn f1) (c2 : CorePolyTimeFn f2)
    (c3 : CorePolyTimeFn f3) (c4 : CorePolyTimeFn f4) :
    CorePolyTimeFn (fun x => roundEntrySpec (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) :=
  core_pair c0 (core_pair c1 (core_pair c2 (core_pair c3 c4)))

/-- Bottom-up entry constructor for unary AST tokens (`lam`, `tlam`, `tapp`, `box`). -/
private def roundUnaryEntry (tokW payW c1 : Word) : Word :=
  let tagW := fstWord tokW
  let orig1 := fstWord c1
  let lc1 := fstWord (sndWord c1)
  let bb1 := fstWord (sndWord (sndWord c1))
  let ins1 := fstWord (sndWord (sndWord (sndWord c1)))
  let ch1 := sndWord (sndWord (sndWord (sndWord c1)))
  let tag1 := fstWord (fstWord orig1)
  let origW := pairWord tokW orig1
  if tagW.length == 10 then
    roundEntrySpec origW [] [] (wrapTokW tokW (optOrW lc1 (optOrW bb1 ins1))) (pairWord payW orig1)
  else if tagW.length == 4 then
    let lc := if tag1.length == 3 then ch1
      else if tag1.length == 9 then
        pairWord tokLetBang (fstWord ch1 ++ pairWord tokW (sndWord ch1))
      else wrapTokW tokW lc1
    roundEntrySpec origW lc (wrapTokW tokW bb1) (wrapTokW tokW ins1) []
  else
    roundEntrySpec origW (wrapTokW tokW lc1) (wrapTokW tokW bb1) (wrapTokW tokW ins1) orig1

/-- Packed `CorePolyTimeFn` theorem for `roundUnaryEntry`. -/
private theorem core_roundUnaryEntry :
    CorePolyTimeFn (fun q =>
      roundUnaryEntry (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have htok := core_fst
  have hpay := core_fst_of core_snd
  have hc1 := core_snd_of core_snd
  have htag := core_fst_of htok
  have ho1 := core_fst_of hc1
  have hlc1 := core_fst_of (core_snd_of hc1)
  have hbb1 := core_fst_of (core_snd_of (core_snd_of hc1))
  have hins1 := core_fst_of (core_snd_of (core_snd_of (core_snd_of hc1)))
  have hch1 := core_snd_of (core_snd_of (core_snd_of (core_snd_of hc1)))
  have htag1 := core_fst_of (core_fst_of ho1)
  have horig := core_pair htok ho1
  have hbox := core_roundEntrySpec horig (core_const []) (core_const [])
    (core_wrapTok htok (core_optOr hlc1 (core_optOr hbb1 hins1))) (core_pair hpay ho1)
  have htappComm := core_pair (core_const tokLetBang)
    (core_append (core_fst_of hch1) (core_pair htok (core_snd_of hch1)))
  have htappLc := core_iteBool (core_lenEqW htag1 (core_const (List.replicate 3 true))) hch1
    (core_iteBool (core_lenEqW htag1 (core_const (List.replicate 9 true))) htappComm
      (core_wrapTok htok hlc1))
  have htapp := core_roundEntrySpec horig htappLc
    (core_wrapTok htok hbb1) (core_wrapTok htok hins1) (core_const [])
  have hlam := core_roundEntrySpec horig
    (core_wrapTok htok hlc1) (core_wrapTok htok hbb1) (core_wrapTok htok hins1) ho1
  exact core_iteBool (core_lenEqW htag (core_const (List.replicate 10 true))) hbox
    (core_iteBool (core_lenEqW htag (core_const (List.replicate 4 true))) htapp hlam)

/-- Bottom-up entry constructor for binary AST tokens (`app`, `pair`, `letPair`, `letUnit`, `letBang`). -/
private def roundBinaryEntry (tokW c1 c2 : Word) : Word :=
  let tagW := fstWord tokW
  let orig1 := fstWord c1
  let lc1 := fstWord (sndWord c1)
  let bb1 := fstWord (sndWord (sndWord c1))
  let ins1 := fstWord (sndWord (sndWord (sndWord c1)))
  let ch1 := sndWord (sndWord (sndWord (sndWord c1)))
  let orig2 := fstWord c2
  let lc2 := fstWord (sndWord c2)
  let bb2 := fstWord (sndWord (sndWord c2))
  let ins2 := fstWord (sndWord (sndWord (sndWord c2)))
  let tag1 := fstWord (fstWord orig1)
  let origW := pairWord tokW (orig1 ++ orig2)
  let lcStd := binStepW tokW lc1 orig1 orig2 lc2
  let bbStd := binStepW tokW bb1 orig1 orig2 bb2
  let insW := binStepW tokW ins1 orig1 orig2 ins2
  let commLB := pairWord tokLetBang
    (fstWord ch1 ++ pairWord tokW (sndWord ch1 ++ shiftW [true] orig2 [] [true]))
  let lcW :=
    if tagW.length == 5 then
      if tag1.length == 2 then substLin0W orig2 ch1
      else if tag1.length == 9 then commLB
      else lcStd
    else if tagW.length == 7 then
      if tag1.length == 6 then substLin01W (fstWord ch1) (sndWord ch1) orig2
      else if tag1.length == 9 then commLB
      else lcStd
    else if tagW.length == 8 then
      if tag1.length == 1 then orig2
      else if tag1.length == 9 then commLB
      else lcStd
    else if tagW.length == 9 then
      if tag1.length == 9 then
        pairWord tokLetBang
          (fstWord ch1 ++ pairWord tokW (sndWord ch1 ++ shiftW [true] orig2 [true] [true]))
      else lcStd
    else lcStd
  let bbW :=
    if tagW.length == 9 then
      if tag1.length == 10 then substBang0W (fstWord ch1) (sndWord ch1) orig2
      else bbStd
    else bbStd
  let chW := if tagW.length == 6 then pairWord orig1 orig2
    else if tagW.length == 9 then pairWord orig1 orig2
    else []
  roundEntrySpec origW lcW bbW insW chW

/-- Packed `CorePolyTimeFn` theorem for `roundBinaryEntry`. -/
private theorem core_roundBinaryEntry :
    CorePolyTimeFn (fun q =>
      roundBinaryEntry (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have htok := core_fst
  have hc1 := core_fst_of core_snd
  have hc2 := core_snd_of core_snd
  have htag := core_fst_of htok
  have ho1 := core_fst_of hc1
  have hlc1 := core_fst_of (core_snd_of hc1)
  have hbb1 := core_fst_of (core_snd_of (core_snd_of hc1))
  have hins1 := core_fst_of (core_snd_of (core_snd_of (core_snd_of hc1)))
  have hch1 := core_snd_of (core_snd_of (core_snd_of (core_snd_of hc1)))
  have ho2 := core_fst_of hc2
  have hlc2 := core_fst_of (core_snd_of hc2)
  have hbb2 := core_fst_of (core_snd_of (core_snd_of hc2))
  have hins2 := core_fst_of (core_snd_of (core_snd_of (core_snd_of hc2)))
  have htag1 := core_fst_of (core_fst_of ho1)
  have horig := core_pair htok (core_append ho1 ho2)
  have hlcStd := core_binStep htok hlc1 ho1 ho2 hlc2
  have hbbStd := core_binStep htok hbb1 ho1 ho2 hbb2
  have hinsW := core_binStep htok hins1 ho1 ho2 hins2
  have hsh0 := core_shiftW (core_const [true]) ho2 (core_const []) (core_const [true])
  have hsh1 := core_shiftW (core_const [true]) ho2 (core_const [true]) (core_const [true])
  have hcomm := core_pair (core_const tokLetBang)
    (core_append (core_fst_of hch1) (core_pair htok (core_append (core_snd_of hch1) hsh0)))
  have hcommB := core_pair (core_const tokLetBang)
    (core_append (core_fst_of hch1) (core_pair htok (core_append (core_snd_of hch1) hsh1)))
  have hIs9 := core_lenEqW htag1 (core_const (List.replicate 9 true))
  have hAppLc := core_iteBool (core_lenEqW htag1 (core_const (List.replicate 2 true)))
    (core_substLin0 ho2 hch1) (core_iteBool hIs9 hcomm hlcStd)
  have hLpLc := core_iteBool (core_lenEqW htag1 (core_const (List.replicate 6 true)))
    (core_substLin01 (core_fst_of hch1) (core_snd_of hch1) ho2) (core_iteBool hIs9 hcomm hlcStd)
  have hLuLc := core_iteBool (core_lenEqW htag1 (core_const (List.replicate 1 true)))
    ho2 (core_iteBool hIs9 hcomm hlcStd)
  have hLbLc := core_iteBool hIs9 hcommB hlcStd
  have hlcW := core_iteBool (core_lenEqW htag (core_const (List.replicate 5 true))) hAppLc
    (core_iteBool (core_lenEqW htag (core_const (List.replicate 7 true))) hLpLc
      (core_iteBool (core_lenEqW htag (core_const (List.replicate 8 true))) hLuLc
        (core_iteBool (core_lenEqW htag (core_const (List.replicate 9 true))) hLbLc hlcStd)))
  have hbbHit := core_substBang0 (core_fst_of hch1) (core_snd_of hch1) ho2
  have hbbW := core_iteBool (core_lenEqW htag (core_const (List.replicate 9 true)))
    (core_iteBool (core_lenEqW htag1 (core_const (List.replicate 10 true))) hbbHit hbbStd) hbbStd
  have hpair := core_pair ho1 ho2
  have hchW := core_iteBool (core_lenEqW htag (core_const (List.replicate 6 true))) hpair
    (core_iteBool (core_lenEqW htag (core_const (List.replicate 9 true))) hpair (core_const []))
  exact core_roundEntrySpec horig hlcW hbbW hinsW hchW

/-- Single token transition on the reverse-polish bottom-up stack of `roundStepW`. -/
private def roundStepBody (tokW acc : Word) : Word :=
  let tagW := fstWord tokW
  let payW := sndWord tokW
  if tagW.isEmpty then
    pairWord (roundEntrySpec (pairWord tokW []) [] [] [] []) acc
  else if tagW.length == 1 then
    pairWord (roundEntrySpec (pairWord tokW []) [] [] [] []) acc
  else if tagW.length == 2 then
    pairWord (roundUnaryEntry tokW payW (fstWord acc)) (sndWord acc)
  else if tagW.length == 3 then
    pairWord (roundUnaryEntry tokW payW (fstWord acc)) (sndWord acc)
  else if tagW.length == 4 then
    pairWord (roundUnaryEntry tokW payW (fstWord acc)) (sndWord acc)
  else if tagW.length == 10 then
    pairWord (roundUnaryEntry tokW payW (fstWord acc)) (sndWord acc)
  else
    pairWord (roundBinaryEntry tokW (fstWord acc) (fstWord (sndWord acc))) (sndWord (sndWord acc))

/-- `roundStepBody` belongs to `CorePolyTimeFn`. -/
private theorem core_roundStepBody :
    CorePolyTimeFn (fun q => roundStepBody (fstWord q) (sndWord q)) := by
  have htok := core_fst
  have hacc := core_snd
  have htag := core_fst_of htok
  have hpay := core_snd_of htok
  have hleaf := core_pair
    (core_roundEntrySpec (core_pair htok (core_const []))
      (core_const []) (core_const []) (core_const []) (core_const [])) hacc
  have hunary := core_pair
    (core_comp core_roundUnaryEntry (core_pair htok (core_pair hpay (core_fst_of hacc))))
    (core_snd_of hacc)
  have hbinary := core_pair
    (core_comp core_roundBinaryEntry
      (core_pair htok (core_pair (core_fst_of hacc) (core_fst_of (core_snd_of hacc)))))
    (core_snd_of (core_snd_of hacc))
  have hb10 := core_iteBool (core_lenEqW htag (core_const (List.replicate 10 true))) hunary hbinary
  have hb4 := core_iteBool (core_lenEqW htag (core_const (List.replicate 4 true))) hunary hb10
  have hb3 := core_iteBool (core_lenEqW htag (core_const (List.replicate 3 true))) hunary hb4
  have hb2 := core_iteBool (core_lenEqW htag (core_const (List.replicate 2 true))) hunary hb3
  have hb1 := core_iteBool (core_lenEqW htag (core_const [true])) hleaf hb2
  exact (core_iteBool (core_isNil_of htag) hleaf hb1).of_eq fun q => by
    simp only [roundStepBody, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
      List.length_singleton]

/-- Step adapter matching `foldEncListRun` signature for `roundStepW`. -/
private def roundStepStepFn (_u tokW acc : Word) : Word :=
  roundStepBody tokW acc

/-- Polynomial stack buffer budget for `roundStepW`. -/
private def roundMaxW (tW : Word) : Word :=
  List.replicate ((255 + 1) * ((tW.length + 64) ^ 10)) true

/-- Single-pass polynomial-time `roundStep` evaluator on encoded terms (`none ↦ []`,
`some t' ↦ pairWord [true] (encTermW t')`). -/
def roundStepW (tW : Word) : Word :=
  let maxW := roundMaxW tW
  let stk := foldEncListRun roundStepStepFn tW (revEncListW tW) [] maxW
  let top := fstWord stk
  let lc := fstWord (sndWord top)
  let bb := fstWord (sndWord (sndWord top))
  let ins := fstWord (sndWord (sndWord (sndWord top)))
  let res := optOrW lc (optOrW bb ins)
  if res.isEmpty then [] else pairWord [true] res

/-- Composition wrapper for `roundStepW` in `CorePolyTimeFn`. -/
theorem core_roundStepW {ht : Word → Word} (ct : CorePolyTimeFn ht) :
    CorePolyTimeFn (fun x => roundStepW (ht x)) := by
  have hStepFn : CorePolyTimeFn (fun q =>
      roundStepStepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_comp core_roundStepBody core_snd).of_eq fun _ => rfl
  have hmax : CorePolyTimeFn roundMaxW :=
    (core_polyBudget_of (core_const (List.replicate 255 true))
      (core_append core_id (core_const (List.replicate 63 true))) 10).of_eq fun tW => by
        dsimp only [roundMaxW]
        have hc : (List.replicate 255 true).length + 1 = 255 + 1 := by
          rw [List.length_replicate]
        have ha : (tW ++ List.replicate 63 true).length + 1 = tW.length + 64 := by
          simp only [List.length_append, List.length_replicate]
        rw [hc, ha]
  have hstk := core_foldEncList (core_revEncList core_id) (core_const []) hStepFn hmax
  have htop := core_fst_of hstk
  have hlc := core_fst_of (core_snd_of htop)
  have hbb := core_fst_of (core_snd_of (core_snd_of htop))
  have hins := core_fst_of (core_snd_of (core_snd_of (core_snd_of htop)))
  have hres := core_optOr hlc (core_optOr hbb hins)
  have hbase : CorePolyTimeFn roundStepW :=
    (core_iteBool (core_isNil_of hres) (core_const []) (core_pair (core_const [true]) hres)).of_eq
      fun tW => by rfl
  exact core_comp hbase ct

/-- Encodes `Option ELLTerm` as `[]` (`none`) or `encTermW t` (`some t`). -/
private def encOptTermW : Option ELLTerm → Word
  | none => []
  | some t => encTermW t

private theorem optOrW_encOptTermW (o₁ o₂ : Option ELLTerm) :
    optOrW (encOptTermW o₁) (encOptTermW o₂) =
      encOptTermW (match o₁ with | some x => some x | none => o₂) := by
  cases o₁ with
  | none => rfl
  | some x =>
      have hne : (encTermW x).isEmpty = false := by
        cases hx : encTermW x with
        | nil => exact absurd hx (encTermW_ne_nil x)
        | cons _ _ => rfl
      simp only [optOrW, encOptTermW, hne, Bool.false_eq_true, ↓reduceIte]

private theorem wrapTokW_encOptTermW {ctor : ELLTerm → ELLTerm} {tok : Word}
    (hc : ∀ x, encTermW (ctor x) = pairWord tok (encTermW x)) (o : Option ELLTerm) :
    wrapTokW tok (encOptTermW o) = encOptTermW (o.map ctor) := by
  cases o with
  | none => rfl
  | some x =>
      have hne : (encTermW x).isEmpty = false := by
        cases hx : encTermW x with
        | nil => exact absurd hx (encTermW_ne_nil x)
        | cons _ _ => rfl
      simp only [wrapTokW, encOptTermW, hne, Bool.false_eq_true, ↓reduceIte, Option.map_some, hc]

private theorem binStepW_encOptTermW {ctor : ELLTerm → ELLTerm → ELLTerm} {tok : Word}
    (hc : ∀ x y, encTermW (ctor x y) = pairWord tok (encTermW x ++ encTermW y))
    (oL : Option ELLTerm) (a b : ELLTerm) (oR : Option ELLTerm) :
    binStepW tok (encOptTermW oL) (encTermW a) (encTermW b) (encOptTermW oR) =
      encOptTermW (Option.casesOn oL (oR.map (ctor a)) (fun a' => some (ctor a' b))) := by
  cases oL with
  | some a' =>
      have hne : (encTermW a').isEmpty = false := by
        cases hx : encTermW a' with
        | nil => exact absurd hx (encTermW_ne_nil a')
        | cons _ _ => rfl
      simp only [binStepW, encOptTermW, hne, Bool.false_eq_true, ↓reduceIte, hc]
  | none =>
      cases oR with
      | none => rfl
      | some b' =>
          have hne : (encTermW b').isEmpty = false := by
            cases hx : encTermW b' with
            | nil => exact absurd hx (encTermW_ne_nil b')
            | cons _ _ => rfl
          simp only [binStepW, encOptTermW, List.isEmpty_nil, hne, Bool.false_eq_true, ↓reduceIte,
            Option.map_some, hc]

/-- Child payload stored in `roundEntrySpec` for `lam`/`tlam`/`pair`/`letBang`/`box`. -/
private def termChildW : ELLTerm → Word
  | .lam t => encTermW t
  | .tlam t => encTermW t
  | .pair a b => pairWord (encTermW a) (encTermW b)
  | .letBang e b => pairWord (encTermW e) (encTermW b)
  | .box xs body => pairWord (encNatList xs) (encTermW body)
  | _ => []

private theorem termChildW_length_le :
    ∀ s : ELLTerm, (termChildW s).length ≤ 2 * (encTermW s).length + 2
  | .var _ | .unit | .tapp _ | .app _ _ | .letPair _ _ | .letUnit _ _ => by
      simp only [termChildW, List.length_nil]; omega
  | .lam t => by have h := encTermW_child_lam t; simp only [termChildW]; omega
  | .tlam t => by have h := encTermW_child_tlam t; simp only [termChildW]; omega
  | .pair a b => by
      simp only [termChildW, pairWord_length]
      have h : (encTermW (.pair a b)).length =
          2 * tokPair.length + 1 + (encTermW a).length + (encTermW b).length :=
        encTermW_binary_length tokPair (encTokens a) (encTokens b)
      omega
  | .letBang e b => by
      simp only [termChildW, pairWord_length]
      have h : (encTermW (.letBang e b)).length =
          2 * tokLetBang.length + 1 + (encTermW e).length + (encTermW b).length :=
        encTermW_binary_length tokLetBang (encTokens e) (encTokens b)
      omega
  | .box xs body => by
      simp only [termChildW, pairWord_length]
      have h := encTermW_unary_length (tokBox xs) (encTokens body)
      rw [tokBox, pairWord_length] at h
      change (encTermW (.box xs body)).length =
          2 * (2 * (List.replicate 10 true).length + (encNatList xs).length + 1) + 1 +
            (encTermW body).length at h
      omega

/-- Canonical 5-field `roundStepW` entry encoding an AST subtree `s`. -/
private def encRoundEntry (s : ELLTerm) : Word :=
  roundEntrySpec (encTermW s)
    (encOptTermW (stepDepth0LinComm s))
    (encOptTermW (stepDepth0BetaBang s))
    (encOptTermW (roundStepAux true s))
    (termChildW s)

private theorem encRoundEntry_length_le {M : Nat} (hM : 64 ≤ M) {s : ELLTerm}
    (hs : (encTermW s).length ≤ M) :
    (encRoundEntry s).length ≤ 6200 * M ^ 7 := by
  have hbnd := roundStepAux_encLen_le M hM s hs
  have hlc : (encOptTermW (stepDepth0LinComm s)).length ≤ M + 82 * M ^ 4 := by
    cases h : stepDepth0LinComm s with
    | none => simp only [encOptTermW, List.length_nil]; omega
    | some s' => exact Nat.le_trans (hbnd.1 s' h) (by omega)
  have hbb : (encOptTermW (stepDepth0BetaBang s)).length ≤ M + 1501 * M ^ 7 := by
    cases h : stepDepth0BetaBang s with
    | none => simp only [encOptTermW, List.length_nil]; omega
    | some s' => exact Nat.le_trans (hbnd.2.1 s' h) (by omega)
  have hins : (encOptTermW (roundStepAux true s)).length ≤ M + 1501 * M ^ 7 := by
    cases h : roundStepAux true s with
    | none => simp only [encOptTermW, List.length_nil]; omega
    | some s' => exact Nat.le_trans (hbnd.2.2 s' h) (by omega)
  have hch := Nat.le_trans (termChildW_length_le s) (by omega : 2 * (encTermW s).length + 2 ≤ 2 * M + 2)
  have hM17 : M ≤ M ^ 7 := Nat.le_self_pow (by omega : 7 ≠ 0) M
  have hM47 : M ^ 4 ≤ M ^ 7 := Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 7)
  have hM7_1 : 1 ≤ M ^ 7 := Nat.le_trans (by omega) hM17
  simp only [encRoundEntry, roundEntrySpec, pairWord_length]
  omega

private theorem roundCap_le {M : Nat} {maxW : Word} {ts : List ELLTerm}
    (hM : 64 ≤ M) (hmax : maxW.length = 256 * M ^ 10)
    (htsL : ts.length ≤ M) (htsB : ∀ s ∈ ts, (encTermW s).length ≤ M) :
    (encList (ts.map encRoundEntry)).length ≤ maxW.length := by
  have hlist : ∀ l : List ELLTerm, (∀ s ∈ l, (encTermW s).length ≤ M) →
      (encList (l.map encRoundEntry)).length ≤ l.length * (12401 * M ^ 7) := by
    intro l hl
    induction l with
    | nil => simp only [List.map_nil, encList_nil, List.length_nil, Nat.zero_mul, le_rfl]
    | cons x xs ih =>
        have hx := encRoundEntry_length_le hM (hl x (List.mem_cons.mpr (Or.inl rfl)))
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        have hM17 : 1 ≤ M ^ 7 := Nat.one_le_pow 7 M (by omega)
        simp only [List.map_cons, encList_cons, pairWord_length, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have h1 := Nat.le_trans (hlist ts htsB) (Nat.mul_le_mul_right (12401 * M ^ 7) htsL)
  have hm8 : M * (12401 * M ^ 7) = 12401 * M ^ 8 := by
    rw [Nat.mul_left_comm, ← Nat.pow_succ']
  have hp10 : 256 * M ^ 10 = (256 * (M * M)) * M ^ 8 := by
    have hpow : M ^ 10 = (M * M) * M ^ 8 := by
      calc M ^ 10 = M ^ (2 + 8) := rfl
        _ = M ^ 2 * M ^ 8 := Nat.pow_add M 2 8
        _ = (M * M) * M ^ 8 := by rw [Nat.pow_two]
    rw [hpow]
    ac_rfl
  have hm2 : 12401 ≤ 256 * (M * M) := by
    have hmm : 64 * 64 ≤ M * M := Nat.mul_le_mul hM hM
    omega
  have h810 := Nat.mul_le_mul_right (M ^ 8) hm2
  rw [hmax, hp10]
  omega

/-- Induction invariant for the single-pass `roundStepW` fold over `(encTokens s).reverse`. -/
private def RoundFoldAt (maxW : Word) (M : Nat) (s : ELLTerm) : Prop :=
  ∀ rest : List ELLTerm,
    64 ≤ M →
    maxW.length = 256 * M ^ 10 →
    (encTermW s).length ≤ M →
    rest.length + (encTokens s).length ≤ M →
    (∀ r ∈ rest, (encTermW r).length ≤ M) →
    (encTokens s).reverse.foldl (fun stk tokW => capLen (roundStepBody tokW stk) maxW)
        (encList (rest.map encRoundEntry)) =
      encList ((s :: rest).map encRoundEntry)

private theorem roundFold_unary {maxW : Word} {M : Nat} {s t : ELLTerm} {tok : Word}
    (htok : encTokens s = tok :: encTokens t)
    (hch : (encTermW t).length ≤ (encTermW s).length)
    (hstep : ∀ rest,
      roundStepBody tok (encList ((t :: rest).map encRoundEntry)) =
        encList ((s :: rest).map encRoundEntry))
    (ih : RoundFoldAt maxW M t) :
    RoundFoldAt maxW M s := by
  intro rest hM hmax hsM hlen hrest
  have ht_len : (encTokens s).length = 1 + (encTokens t).length := by
    rw [htok, List.length_cons]; omega
  rw [htok, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [ih rest hM hmax (Nat.le_trans hch hsM) (by rw [ht_len] at hlen; omega) hrest, hstep rest]
  have hcap := roundCap_le hM hmax (ts := s :: rest) (by
    have hs1 := encTokens_pos s
    simp only [List.length_cons]
    omega) (fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hsM
      · exact hrest r hmem)
  exact capLen_eq_of_le hcap

private theorem roundFold_binary {maxW : Word} {M : Nat} {s a b : ELLTerm} {tok : Word}
    (htok : encTokens s = tok :: (encTokens a ++ encTokens b))
    (hcha : (encTermW a).length ≤ (encTermW s).length)
    (hchb : (encTermW b).length ≤ (encTermW s).length)
    (hstep : ∀ rest,
      roundStepBody tok (encList ((a :: b :: rest).map encRoundEntry)) =
        encList ((s :: rest).map encRoundEntry))
    (iha : RoundFoldAt maxW M a) (ihb : RoundFoldAt maxW M b) :
    RoundFoldAt maxW M s := by
  intro rest hM hmax hsM hlen hrest
  have ht_len : (encTokens s).length = 1 + (encTokens a).length + (encTokens b).length := by
    rw [htok, List.length_cons, List.length_append]; omega
  have ha1 := encTokens_pos a
  have hb1 := encTokens_pos b
  rw [htok, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have hbM : (encTermW b).length ≤ M := Nat.le_trans hchb hsM
  rw [ihb rest hM hmax hbM (by rw [ht_len] at hlen; omega) hrest]
  have hbrest : ∀ r ∈ (b :: rest), (encTermW r).length ≤ M := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hbM
    · exact hrest r hmem
  rw [iha (b :: rest) hM hmax (Nat.le_trans hcha hsM)
    (by simp only [List.length_cons]; rw [ht_len] at hlen; omega) hbrest, hstep rest]
  have hcap := roundCap_le hM hmax (ts := s :: rest) (by
    have hs1 := encTokens_pos s
    simp only [List.length_cons]
    omega) (fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hsM
      · exact hrest r hmem)
  exact capLen_eq_of_le hcap

private theorem roundStepBody_unary_eq {tag : Nat} {pay : Word} (h1 : tag ≠ 1)
    (h5 : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 10) (t : ELLTerm) (rest : List ELLTerm) :
    roundStepBody (pairWord (List.replicate tag true) pay) (encList ((t :: rest).map encRoundEntry)) =
      pairWord (roundUnaryEntry (pairWord (List.replicate tag true) pay) pay (encRoundEntry t))
        (encList (rest.map encRoundEntry)) := by
  have hne0 : (List.replicate tag true).isEmpty = false := by
    rcases h5 with rfl | rfl | rfl | rfl <;> rfl
  have hne1 : ((List.replicate tag true).length == 1) = false := by
    rw [List.length_replicate]; exact beq_false_of_ne h1
  unfold roundStepBody
  simp only [fstWord_pairWord, sndWord_pairWord, List.map_cons, encList_cons, hne0, hne1,
    Bool.false_eq_true, ↓reduceIte]
  rcases h5 with rfl | rfl | rfl | rfl <;> rfl

private theorem roundStepBody_binary_eq {tag : Nat} (hgt : 5 ≤ tag) (hle : tag ≤ 9)
    (a b : ELLTerm) (rest : List ELLTerm) :
    roundStepBody (pairWord (List.replicate tag true) [])
        (encList ((a :: b :: rest).map encRoundEntry)) =
      pairWord
        (roundBinaryEntry (pairWord (List.replicate tag true) [])
          (encRoundEntry a) (encRoundEntry b))
        (encList (rest.map encRoundEntry)) := by
  have hne0 : (List.replicate tag true).isEmpty = false := by
    cases tag with | zero => omega | succ _ => rfl
  have hne1 : ((List.replicate tag true).length == 1) = false := by
    rw [List.length_replicate]; exact beq_false_of_ne (by omega)
  have hne2 : ((List.replicate tag true).length == 2) = false := by
    rw [List.length_replicate]; exact beq_false_of_ne (by omega)
  have hne3 : ((List.replicate tag true).length == 3) = false := by
    rw [List.length_replicate]; exact beq_false_of_ne (by omega)
  have hne4 : ((List.replicate tag true).length == 4) = false := by
    rw [List.length_replicate]; exact beq_false_of_ne (by omega)
  have hne10 : ((List.replicate tag true).length == 10) = false := by
    rw [List.length_replicate]; exact beq_false_of_ne (by omega)
  unfold roundStepBody
  simp only [fstWord_pairWord, sndWord_pairWord, List.map_cons, encList_cons, hne0, hne1, hne2,
    hne3, hne4, hne10, Bool.false_eq_true, ↓reduceIte]

private theorem roundUnaryEntry_lam_tlam {tag : Nat} (h23 : tag = 2 ∨ tag = 3)
    {t : ELLTerm} {ctor : ELLTerm → ELLTerm}
    (hs : ∀ x, encTermW (ctor x) = pairWord (pairWord (List.replicate tag true) []) (encTermW x))
    (hlc : stepDepth0LinComm (ctor t) = (stepDepth0LinComm t).map ctor)
    (hbb : stepDepth0BetaBang (ctor t) = (stepDepth0BetaBang t).map ctor)
    (hins : roundStepAux true (ctor t) = (roundStepAux true t).map ctor)
    (hch : termChildW (ctor t) = encTermW t) :
    roundUnaryEntry (pairWord (List.replicate tag true) []) [] (encRoundEntry t) =
      encRoundEntry (ctor t) := by
  have hne10 : ((List.replicate tag true).length == 10) = false := by
    rw [List.length_replicate]; rcases h23 with rfl | rfl <;> rfl
  have hne4 : ((List.replicate tag true).length == 4) = false := by
    rw [List.length_replicate]; rcases h23 with rfl | rfl <;> rfl
  unfold roundUnaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord, hne10, hne4,
    Bool.false_eq_true, ↓reduceIte, hs, hlc, hbb, hins, hch, wrapTokW_encOptTermW hs]

private theorem roundUnaryEntry_tapp (t : ELLTerm) :
    roundUnaryEntry tokTapp [] (encRoundEntry t) = encRoundEntry (.tapp t) := by
  have hne10 : ((fstWord tokTapp).length == 10) = false := rfl
  have he4 : ((fstWord tokTapp).length == 4) = true := rfl
  have hct : ∀ x, encTermW (.tapp x) = pairWord tokTapp (encTermW x) := fun _ => rfl
  have hbb : stepDepth0BetaBang (.tapp t) = (stepDepth0BetaBang t).map .tapp := rfl
  have hins : roundStepAux true (.tapp t) = (roundStepAux true t).map .tapp := by
    simp only [roundStepAux]
  unfold roundUnaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord, hne10,
    he4, Bool.false_eq_true, ↓reduceIte, tagOfTerm_length, wrapTokW_encOptTermW hct,
    ← hct t, hbb, hins, termChildW]
  congr 1
  congr 1
  cases t with
  | tlam u =>
      simp only [termTag, beq_self_eq_true, ↓reduceIte, stepDepth0LinComm, encOptTermW]
  | letBang e u =>
      have hne3 : (9 == 3) = false := rfl
      have he9 : (9 == 9) = true := rfl
      simp only [termTag, hne3, he9, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, stepDepth0LinComm, encOptTermW]
      simp only [encTermW, encTokens, List.cons_append, encList_cons, encList_append,
        tokLetBang, tokTapp]
  | tapp t0 =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_tapp_congr (t := .tapp t0) (by simp [termTag]) (by simp [termTag])]
  | var _ | unit | lam _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | box _ _ =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_tapp_congr (by simp [termTag]) (by simp [termTag])]

private theorem roundUnaryEntry_box (xs : List Nat) (body : ELLTerm) :
    roundUnaryEntry (tokBox xs) (encNatList xs) (encRoundEntry body) =
      encRoundEntry (.box xs body) := by
  have he10 : ((fstWord (tokBox xs)).length == 10) = true := rfl
  have hcb : ∀ x, encTermW (.box xs x) = pairWord (tokBox xs) (encTermW x) := fun _ => rfl
  unfold roundUnaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord, he10,
    ↓reduceIte, optOrW_encOptTermW, wrapTokW_encOptTermW hcb]
  have hcomb : (match stepDepth0LinComm body with
      | some x => some x
      | none =>
          match stepDepth0BetaBang body with
          | some x => some x
          | none => roundStepAux true body) = roundStepAux false body := by
    cases h1 : stepDepth0LinComm body with
    | some x => simp only [roundStepAux, h1]
    | none =>
        cases h2 : stepDepth0BetaBang body with
        | some x => simp only [roundStepAux, h1, h2]
        | none => simp only [roundStepAux, h1, h2]
  have hins : roundStepAux true (.box xs body) = (roundStepAux false body).map (.box xs) := by
    simp only [roundStepAux]
  rw [hcomb, ← hins, ← hcb body]
  rfl

private theorem encTermW_letBang_eq (x y : ELLTerm) :
    encTermW (.letBang x y) = pairWord tokLetBang (encTermW x ++ encTermW y) := by
  simp only [encTermW, encTokens, List.cons_append, encList_cons, encList_append]

private theorem comm_letBang_encTermW {tok : Word} {ctor : ELLTerm → ELLTerm → ELLTerm}
    (hc : ∀ x y, encTermW (ctor x y) = pairWord tok (encTermW x ++ encTermW y)) (e t0 b : ELLTerm) :
    pairWord tokLetBang (fstWord (pairWord (encTermW e) (encTermW t0)) ++
      pairWord tok (sndWord (pairWord (encTermW e) (encTermW t0)) ++
        shiftW [true] (encTermW b) [] [true])) =
      encTermW (.letBang e (ctor t0 (renBang (· + 1) b))) := by
  have hsb := shiftW_bang_eq b 0 1
  simp only [List.replicate_zero, List.replicate_one, shiftAbove_zero] at hsb
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hsb, ← hc, ← encTermW_letBang_eq]

private theorem roundBinaryEntry_pair (a b : ELLTerm) :
    roundBinaryEntry tokPair (encRoundEntry a) (encRoundEntry b) = encRoundEntry (.pair a b) := by
  have hcp : ∀ x y, encTermW (.pair x y) = pairWord tokPair (encTermW x ++ encTermW y) :=
    fun _ _ => by simp only [encTermW, encTokens, List.cons_append, encList_cons, encList_append]
  have htag : (fstWord tokPair).length = 6 := rfl
  have hlc : stepDepth0LinComm (.pair a b) =
      Option.casesOn (stepDepth0LinComm a) ((stepDepth0LinComm b).map (.pair a))
        (fun a' => some (.pair a' b)) := by
    cases h0 : stepDepth0LinComm a <;> simp only [stepDepth0LinComm, h0]
  have hbb : stepDepth0BetaBang (.pair a b) =
      Option.casesOn (stepDepth0BetaBang a) ((stepDepth0BetaBang b).map (.pair a))
        (fun a' => some (.pair a' b)) := by
    cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0]
  have hrt : roundStepAux true (.pair a b) =
      Option.casesOn (roundStepAux true a) ((roundStepAux true b).map (.pair a))
        (fun a' => some (.pair a' b)) := by
    cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]
  unfold roundBinaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord, htag,
    show (6 == 5) = false from rfl, show (6 == 7) = false from rfl,
    show (6 == 8) = false from rfl, show (6 == 9) = false from rfl,
    show (6 == 6) = true from rfl, Bool.false_eq_true, ↓reduceIte,
    binStepW_encOptTermW hcp, ← hcp a b, hlc, hbb, hrt, termChildW]

private theorem roundBinaryEntry_app (a b : ELLTerm) :
    roundBinaryEntry tokApp (encRoundEntry a) (encRoundEntry b) = encRoundEntry (.app a b) := by
  have hca : ∀ x y, encTermW (.app x y) = pairWord tokApp (encTermW x ++ encTermW y) :=
    fun _ _ => by simp only [encTermW, encTokens, List.cons_append, encList_cons, encList_append]
  have htag : (fstWord tokApp).length = 5 := rfl
  have hbb : stepDepth0BetaBang (.app a b) =
      Option.casesOn (stepDepth0BetaBang a) ((stepDepth0BetaBang b).map (.app a))
        (fun a' => some (.app a' b)) := by
    cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0]
  have hrt : roundStepAux true (.app a b) =
      Option.casesOn (roundStepAux true a) ((roundStepAux true b).map (.app a))
        (fun a' => some (.app a' b)) := by
    cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]
  unfold roundBinaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord,
    tagOfTerm_length, htag, show (5 == 5) = true from rfl, show (5 == 9) = false from rfl,
    show (5 == 6) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    binStepW_encOptTermW hca, ← hca a b, hbb, hrt, termChildW]
  congr 1
  congr 1
  cases a with
  | lam t0 =>
      simp only [termTag, show (2 == 2) = true from rfl, ↓reduceIte,
        substLin0W_eq, stepDepth0LinComm, encOptTermW]
  | letBang e t0 =>
      simp only [termTag, show (9 == 2) = false from rfl, show (9 == 9) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, stepDepth0LinComm, encOptTermW,
        comm_letBang_encTermW hca]
  | app a0 b0 =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_app_congr (t := .app a0 b0) (by simp [termTag]) (by simp [termTag])]
  | var _ | unit | tlam _ | tapp _ | pair _ _ | letPair _ _ | letUnit _ _ | box _ _ =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_app_congr (by simp [termTag]) (by simp [termTag])]

private theorem roundBinaryEntry_letPair (a b : ELLTerm) :
    roundBinaryEntry tokLetPair (encRoundEntry a) (encRoundEntry b) =
      encRoundEntry (.letPair a b) := by
  have hclp : ∀ x y, encTermW (.letPair x y) = pairWord tokLetPair (encTermW x ++ encTermW y) :=
    fun _ _ => by simp only [encTermW, encTokens, List.cons_append, encList_cons, encList_append]
  have htag : (fstWord tokLetPair).length = 7 := rfl
  have hbb : stepDepth0BetaBang (.letPair a b) =
      Option.casesOn (stepDepth0BetaBang a) ((stepDepth0BetaBang b).map (.letPair a))
        (fun a' => some (.letPair a' b)) := by
    cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0]
  have hrt : roundStepAux true (.letPair a b) =
      Option.casesOn (roundStepAux true a) ((roundStepAux true b).map (.letPair a))
        (fun a' => some (.letPair a' b)) := by
    cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]
  unfold roundBinaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord,
    tagOfTerm_length, htag, show (7 == 5) = false from rfl, show (7 == 7) = true from rfl,
    show (7 == 9) = false from rfl, show (7 == 6) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    binStepW_encOptTermW hclp, ← hclp a b, hbb, hrt, termChildW]
  congr 1
  congr 1
  cases a with
  | pair u v =>
      simp only [termTag, show (6 == 6) = true from rfl, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, substLin01W_eq, stepDepth0LinComm, encOptTermW]
  | letBang e t0 =>
      simp only [termTag, show (9 == 6) = false from rfl, show (9 == 9) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, stepDepth0LinComm, encOptTermW,
        comm_letBang_encTermW hclp]
  | letPair a0 b0 =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_letPair_congr (p := .letPair a0 b0) (by simp [termTag]) (by simp [termTag])]
  | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | letUnit _ _ | box _ _ =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_letPair_congr (by simp [termTag]) (by simp [termTag])]

private theorem roundBinaryEntry_letUnit (a b : ELLTerm) :
    roundBinaryEntry tokLetUnit (encRoundEntry a) (encRoundEntry b) =
      encRoundEntry (.letUnit a b) := by
  have hclu : ∀ x y, encTermW (.letUnit x y) = pairWord tokLetUnit (encTermW x ++ encTermW y) :=
    fun _ _ => by simp only [encTermW, encTokens, List.cons_append, encList_cons, encList_append]
  have htag : (fstWord tokLetUnit).length = 8 := rfl
  have hbb : stepDepth0BetaBang (.letUnit a b) =
      Option.casesOn (stepDepth0BetaBang a) ((stepDepth0BetaBang b).map (.letUnit a))
        (fun a' => some (.letUnit a' b)) := by
    cases h0 : stepDepth0BetaBang a <;> simp only [stepDepth0BetaBang, h0]
  have hrt : roundStepAux true (.letUnit a b) =
      Option.casesOn (roundStepAux true a) ((roundStepAux true b).map (.letUnit a))
        (fun a' => some (.letUnit a' b)) := by
    cases h0 : roundStepAux true a <;> simp only [roundStepAux, h0]
  unfold roundBinaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord,
    tagOfTerm_length, htag, show (8 == 5) = false from rfl, show (8 == 7) = false from rfl,
    show (8 == 8) = true from rfl, show (8 == 9) = false from rfl, show (8 == 6) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, binStepW_encOptTermW hclu, ← hclu a b, hbb, hrt, termChildW]
  congr 1
  congr 1
  cases a with
  | unit =>
      simp only [termTag, show (1 == 1) = true from rfl, ↓reduceIte, stepDepth0LinComm, encOptTermW]
  | letBang e t0 =>
      simp only [termTag, show (9 == 1) = false from rfl, show (9 == 9) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, stepDepth0LinComm, encOptTermW,
        comm_letBang_encTermW hclu]
  | letUnit a0 b0 =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_letUnit_congr (u := .letUnit a0 b0) (by simp [termTag]) (by simp [termTag])]
  | var _ | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | box _ _ =>
      rw [ite_termTag_ne _ _ _ _ (by simp [termTag]), ite_termTag_ne _ _ _ _ (by simp [termTag]),
        stepDepth0LinComm_letUnit_congr (by simp [termTag]) (by simp [termTag])]

private theorem roundBinaryEntry_letBang (a b : ELLTerm) :
    roundBinaryEntry tokLetBang (encRoundEntry a) (encRoundEntry b) =
      encRoundEntry (.letBang a b) := by
  have htag : (fstWord tokLetBang).length = 9 := rfl
  have hrt : roundStepAux true (.letBang a b) =
      Option.casesOn (roundStepAux true a) ((roundStepAux true b).map (.letBang a))
        (fun a' => some (.letBang a' b)) := by
    cases h0 : roundStepAux true a with
    | none => simp only [roundStepAux, h0]
    | some a' => simp only [roundStepAux, h0]
  unfold roundBinaryEntry
  simp only [encRoundEntry, roundEntrySpec, fstWord_pairWord, sndWord_pairWord,
    tagOfTerm_length, htag, show (9 == 5) = false from rfl, show (9 == 7) = false from rfl,
    show (9 == 8) = false from rfl, show (9 == 9) = true from rfl, show (9 == 6) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, binStepW_encOptTermW encTermW_letBang_eq, ← encTermW_letBang_eq a b,
    hrt, termChildW]
  congr 1
  congr 1
  · cases a with
    | letBang e t0 =>
        have hsb := shiftW_bang_eq b 1 1
        rw [shiftAbove_one_eq] at hsb
        simp only [List.replicate_one] at hsb
        simp only [termTag, show (9 == 9) = true from rfl, ↓reduceIte, fstWord_pairWord,
          sndWord_pairWord, stepDepth0LinComm, encOptTermW]
        rw [hsb, ← encTermW_letBang_eq, ← encTermW_letBang_eq]
    | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _
    | box _ _ =>
        rw [ite_termTag_ne _ _ _ _ (by simp [termTag]),
          stepDepth0LinComm_letBang_congr (by simp [termTag])]
  · congr 1
    cases a with
    | box xs body =>
        simp only [termTag, show (10 == 10) = true from rfl, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord, stepDepth0BetaBang, encOptTermW]
        exact substBang0W_eq xs body b
    | letBang e0 t0 =>
        rw [ite_termTag_ne _ _ _ _ (by simp [termTag]),
          stepDepth0BetaBang_letBang_congr (e := .letBang e0 t0) (by simp [termTag])]
    | var _ | unit | lam _ | tlam _ | tapp _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ =>
        rw [ite_termTag_ne _ _ _ _ (by simp [termTag]),
          stepDepth0BetaBang_letBang_congr (by simp [termTag])]

private theorem roundStepFold_eq (maxW : Word) (M : Nat) : ∀ s : ELLTerm, RoundFoldAt maxW M s
  | .var i => by
      intro rest hM hmax hsM hlen hrest
      simp only [encTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
        roundStepBody, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte, tokVar]
      have hrs : roundStepAux true (.var i) = none := by
        simp only [roundStepAux]
      have he : pairWord (roundEntrySpec (pairWord (pairWord [] (List.replicate i true)) []) [] [] [] [])
          (encList (rest.map encRoundEntry)) = encList ((.var i :: rest).map encRoundEntry) := by
        simp only [List.map_cons, encList_cons, encRoundEntry, encTermW, encTokens, encList_nil,
          tokVar, stepDepth0LinComm, stepDepth0BetaBang, hrs, encOptTermW, termChildW]
      rw [he]
      refine capLen_eq_of_le (roundCap_le hM hmax ?_ ?_)
      · simp only [List.length_cons]
        simp only [encTokens, List.length_singleton] at hlen
        exact hlen
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hsM
        · exact hrest r hmem
  | .unit => by
      intro rest hM hmax hsM hlen hrest
      have hne0 : ([true] : Word).isEmpty = false := rfl
      have he1 : (([true] : Word).length == 1) = true := rfl
      simp only [encTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
        roundStepBody, tokUnit, List.replicate_one, fstWord_pairWord, hne0, he1,
        Bool.false_eq_true, ↓reduceIte]
      have hrs : roundStepAux true .unit = none := by
        simp only [roundStepAux]
      have he : pairWord (roundEntrySpec (pairWord (pairWord [true] []) []) [] [] [] [])
          (encList (rest.map encRoundEntry)) = encList ((.unit :: rest).map encRoundEntry) := by
        simp only [List.map_cons, encList_cons, encRoundEntry, encTermW, encTokens, encList_nil,
          tokUnit, List.replicate_one, stepDepth0LinComm, stepDepth0BetaBang, hrs, encOptTermW,
          termChildW]
      rw [he]
      refine capLen_eq_of_le (roundCap_le hM hmax ?_ ?_)
      · simp only [List.length_cons]
        simp only [encTokens, List.length_singleton] at hlen
        exact hlen
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hsM
        · exact hrest r hmem
  | .lam t => roundFold_unary rfl (encTermW_child_lam t) (fun rest => by
      have hins : roundStepAux true (.lam t) = (roundStepAux true t).map .lam := by
        simp only [roundStepAux]
      rw [tokLam, roundStepBody_unary_eq (by omega) (Or.inl rfl),
        roundUnaryEntry_lam_tlam (Or.inl rfl) (fun _ => rfl) rfl rfl hins rfl,
        List.map_cons, encList_cons])
      (roundStepFold_eq maxW M t)
  | .tlam t => roundFold_unary rfl (encTermW_child_tlam t) (fun rest => by
      have hins : roundStepAux true (.tlam t) = (roundStepAux true t).map .tlam := by
        simp only [roundStepAux]
      rw [tokTlam, roundStepBody_unary_eq (by omega) (Or.inr (Or.inl rfl)),
        roundUnaryEntry_lam_tlam (Or.inr rfl) (fun _ => rfl) rfl rfl hins rfl,
        List.map_cons, encList_cons])
      (roundStepFold_eq maxW M t)
  | .tapp t => roundFold_unary rfl (encTermW_child_tapp t) (fun rest => by
      rw [tokTapp, roundStepBody_unary_eq (by omega) (Or.inr (Or.inr (Or.inl rfl))),
        ← tokTapp, roundUnaryEntry_tapp t, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M t)
  | .box xs body => roundFold_unary rfl (encTermW_box_parts xs body).2 (fun rest => by
      rw [tokBox, roundStepBody_unary_eq (by omega) (Or.inr (Or.inr (Or.inr rfl))),
        ← tokBox, roundUnaryEntry_box xs body, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M body)
  | .pair a b => roundFold_binary rfl
      (encTermW_binary_children tokPair a b).1 (encTermW_binary_children tokPair a b).2
      (fun rest => by
        rw [tokPair, roundStepBody_binary_eq (by omega) (by omega), ← tokPair,
          roundBinaryEntry_pair, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M a) (roundStepFold_eq maxW M b)
  | .app a b => roundFold_binary rfl
      (encTermW_binary_children tokApp a b).1 (encTermW_binary_children tokApp a b).2
      (fun rest => by
        rw [tokApp, roundStepBody_binary_eq (by omega) (by omega), ← tokApp,
          roundBinaryEntry_app, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M a) (roundStepFold_eq maxW M b)
  | .letPair a b => roundFold_binary rfl
      (encTermW_binary_children tokLetPair a b).1 (encTermW_binary_children tokLetPair a b).2
      (fun rest => by
        rw [tokLetPair, roundStepBody_binary_eq (by omega) (by omega), ← tokLetPair,
          roundBinaryEntry_letPair, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M a) (roundStepFold_eq maxW M b)
  | .letUnit a b => roundFold_binary rfl
      (encTermW_binary_children tokLetUnit a b).1 (encTermW_binary_children tokLetUnit a b).2
      (fun rest => by
        rw [tokLetUnit, roundStepBody_binary_eq (by omega) (by omega), ← tokLetUnit,
          roundBinaryEntry_letUnit, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M a) (roundStepFold_eq maxW M b)
  | .letBang a b => roundFold_binary rfl
      (encTermW_binary_children tokLetBang a b).1 (encTermW_binary_children tokLetBang a b).2
      (fun rest => by
        rw [tokLetBang, roundStepBody_binary_eq (by omega) (by omega), ← tokLetBang,
          roundBinaryEntry_letBang, List.map_cons, encList_cons])
      (roundStepFold_eq maxW M a) (roundStepFold_eq maxW M b)

/-- Exact specification of `roundStepW`: returns `[]` iff `roundStep t = none`, and
`pairWord [true] (encTermW t')` iff `roundStep t = some t'`. -/
theorem roundStepW_eq (t : ELLTerm) :
    roundStepW (encTermW t) =
      match roundStep t with
      | none => []
      | some t' => pairWord [true] (encTermW t') := by
  unfold roundStepW
  dsimp only
  let tW := encTermW t
  let M := tW.length + 64
  let maxW := roundMaxW tW
  have hM : 64 ≤ M := by simp only [M]; omega
  have hmax : maxW.length = 256 * M ^ 10 := by
    simp only [maxW, roundMaxW, List.length_replicate, M]
  have hsM : (encTermW t).length ≤ M := by simp only [M, tW]; omega
  have htokM : ([] : List ELLTerm).length + (encTokens t).length ≤ M := by
    have h1 : (encTokens t).length ≤ tW.length := encList_length_ge (encTokens t)
    simp only [M, List.length_nil]
    omega
  have hrev : revEncListW tW = encList (encTokens t).reverse := by
    simpa only [tW, encTermW] using revEncListW_eq (encTokens t)
  rw [foldEncListRun_eq hrev, capLen_eq_of_le (Nat.zero_le _)]
  have hfold := roundStepFold_eq maxW M t [] hM hmax hsM htokM (fun _ hg => by cases hg)
  have hfold' : (encTokens t).reverse.foldl
      (fun a e => capLen (roundStepStepFn tW e a) maxW) [] =
      encList ([t].map encRoundEntry) := by
    simpa [roundStepStepFn, encList] using hfold
  rw [hfold']
  simp only [List.map_cons, List.map_nil, encList_cons, encList_nil, encRoundEntry, roundEntrySpec,
    fstWord_pairWord, sndWord_pairWord, optOrW_encOptTermW]
  have hcomb : (match stepDepth0LinComm t with
      | some x => some x
      | none =>
          match stepDepth0BetaBang t with
          | some x => some x
          | none => roundStepAux true t) = roundStep t := by
    cases h1 : stepDepth0LinComm t with
    | some x => simp only [roundStep, roundStepAux, h1]
    | none =>
        cases h2 : stepDepth0BetaBang t with
        | some x => simp only [roundStep, roundStepAux, h1, h2]
        | none => simp only [roundStep, roundStepAux, h1, h2]
  rw [hcomb]
  cases hr : roundStep t with
  | none => rfl
  | some t' =>
      have hne : (encTermW t').isEmpty = false := by
        cases ht' : encTermW t' with
        | nil => exact absurd ht' (encTermW_ne_nil t')
        | cons _ _ => rfl
      simp only [encOptTermW, hne, Bool.false_eq_true, ↓reduceIte]

end RoundStepSim

end PNP.ElementaryLinearLogic


