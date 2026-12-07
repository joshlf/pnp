/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineSound
import PNP.DualLightAffineKernel

/-!
# Bidirectional Polynomial-Time Equivalence for Dual Light Affine Logic (`DLAL`)

This module proves the Baillot–Terui characterization of polynomial-time word functions (`FP`) in
Dual Light Affine Logic (`DLAL`), establishing the bidirectional equivalence
`InDLALComputable F ↔ BMPolyTimeFn F`:

1. **Three-Stack `BinaryMachine` Simulation (`Section 1`):**
   Defines seven cell-conserving `ConfigAction` transitions (`transMoveRight`, `transPushInput`,
   `transBMStep`, `transStartSweep`, `transSweepOut`, `transClearLeft`, `transRevOut`) and
   proves exact step-by-step simulation invariants against `BinaryMachine.step`,
   `BinaryMachine.evalTransducer`, and `extractConfigBits`.
2. **Typed `DLAL` Transducer Compiler & Soundness/Completeness Bridge (`Section 2`):**
   Compiles any polynomial-time `BinaryMachine` transducer witness `(p, c, d)` into a closed
   typed term `bmProgramDLAL p c d : WordDLAL ⇒ §^{2d + 6} WordDLAL`, proving
   `bmProgramDLAL_hasType`, `bm_polytime_implies_dlal_computable`, the bidirectional equivalence
   `dlal_iff_bm_polytime`, and the unified synthesis theorem `dlal_fp_synthesis`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.BinaryMachine
open PNP.SoftLinearLogic
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Pure Three-Stack `BinaryMachine` Simulation -/

/-- Pure `moveRight` transition to pre-populate the left blank cushion before reading input bits. -/
def transMoveRight (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .moveRight 0 (by omega)

/-- Pure `pushInput` transition pushing one input bit onto the `ConfigState` tape head. -/
def transPushInput (Q : Nat) (b : Bool) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .pushInput b 0 (by omega)

/-- Compiled single step of `BinaryMachine.Program` `p` inside `ConfigAction (max 2 p.length)`.
Halting, missing rows, out-of-range targets, and invalid opcodes become state-preserving
no-ops when `q < max 2 p.length`. -/
def transBMStep (p : BinaryMachine.Program) :
    Nat → BinaryMachine.Symbol → ConfigAction (max 2 p.length) :=
  fun q a =>
    match BinaryMachine.lookup p q a with
    | some (q', op) =>
        if hq : q' < p.length then
          if op = 1 then .moveLeft q' (by omega)
          else if op = 2 then .moveRight q' (by omega)
          else if op = 3 then .write none q' (by omega)
          else if op = 4 then .write (some false) q' (by omega)
          else if op = 5 then .write (some true) q' (by omega)
          else if hq0 : q < max 2 p.length then .write a q (by omega)
          else .write a 0 (by omega)
        else if hq0 : q < max 2 p.length then .write a q (by omega)
        else .write a 0 (by omega)
    | none =>
        if hq0 : q < max 2 p.length then .write a q (by omega)
        else .write a 0 (by omega)

/-- Transition normalizing any machine control state back to `0` before output sweeping. -/
def transStartSweep (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ s => .write s 0 (by omega)

/-- Two-state output-sweeping transition over `R`: in state `0`, copies the contiguous leading
Boolean prefix into `Out`; upon encountering the first blank (`none`), switches to state `1` and
replaces all remaining cells of `R` with `none` entries in `Out`. -/
def transSweepOut (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction (max 2 Q)
  | 0, some b => .sweep (some b) 0 (by omega)
  | _, _ => .sweep none 1 (by omega)

/-- Transition draining all symbols from the left tape stack `L` as blanks onto `R`. -/
def transClearLeft (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .clearLeft 0 (by omega)

/-- Transition reversing the swept output stack `Out` back onto `L` for extraction. -/
def transRevOut (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .revOut 0 (by omega)

/-- Iterating `transMoveRight` `k` times moves `k` blanks from `R` onto `L`. -/
theorem iter_moveRight_blanks (Q k m : Nat) (L0 : List BinaryMachine.Symbol) :
    (evalConfigStep (transMoveRight Q))^[k]
        (0, L0, none, List.replicate (k + m) none, []) =
      (0, List.replicate k none ++ L0, none, List.replicate m none, []) := by
  induction k generalizing L0 with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hrep : List.replicate (k + 1 + m) (none : BinaryMachine.Symbol) =
          none :: List.replicate (k + m) none := by
        rw [show k + 1 + m = k + m + 1 by omega, List.replicate_succ]
      have hstep : evalConfigStep (transMoveRight Q)
          (0, L0, none, List.replicate (k + 1 + m) none, []) =
          (0, none :: L0, none, List.replicate (k + m) none, []) := by
        simp [evalConfigStep, transMoveRight, evalConfigAction, hrep]
      rw [hstep, ih (none :: L0)]
      simp [List.replicate_succ', List.append_assoc]

/-- Folding `transPushInput` over `w` consumes `|w|` blanks from `L` and installs
`BinaryMachine.initial w` padded by `R0` (with an extra separating blank when `w` is nonempty). -/
theorem foldr_pushInput (Q k : Nat) (w : Word) (R0 : List BinaryMachine.Symbol) (hk : w.length ≤ k) :
    List.foldr
        (fun b s =>
          bif b then evalConfigStep (transPushInput Q true) s
          else evalConfigStep (transPushInput Q false) s)
        (0, List.replicate k none, none, R0, []) w =
      (0, List.replicate (k - w.length) none, (w.map some).head?.getD none,
        (w.map some).tail ++ (if w.isEmpty then R0 else none :: R0), []) := by
  induction w with
  | nil => simp
  | cons b bs ih =>
      have hk_bs : bs.length ≤ k := by simp only [List.length_cons] at hk; omega
      have hih := ih hk_bs
      simp only [List.foldr_cons]
      rw [hih]
      cases bs with
      | nil =>
          have hrep : List.replicate k (none : BinaryMachine.Symbol) =
              none :: List.replicate (k - 1) none := by
            cases k with
            | zero => simp at hk
            | succ k' => simp [List.replicate_succ]
          simp only [List.length_nil, Nat.sub_zero, List.length_singleton]
          rw [hrep]
          cases b <;> simp [evalConfigStep, transPushInput, evalConfigAction]
      | cons b' bs' =>
          have hk2 : (b' :: bs').length + 1 ≤ k := hk
          have hrep : List.replicate (k - (b' :: bs').length) (none : BinaryMachine.Symbol) =
              none :: List.replicate (k - (b :: b' :: bs').length) none := by
            have h1 : k - (b' :: bs').length = (k - (b :: b' :: bs').length) + 1 := by
              simp only [List.length_cons] at hk2 ⊢; omega
            rw [h1, List.replicate_succ]
          rw [hrep]
          cases b <;> simp [evalConfigStep, transPushInput, evalConfigAction]

/-- Single-step exact simulation of `BinaryMachine.step p` by `transBMStep p` whenever both `L`
and `R` hold at least one padding blank. -/
theorem evalConfigStep_transBMStep_of_step {p : BinaryMachine.Program} {c c' : BinaryMachine.Config}
    {padL padR : Nat} (hs : BinaryMachine.step p c = some c')
    (hL : 1 ≤ padL) (hR : 1 ≤ padR) :
    c'.1 < p.length ∧
    ∃ padL' padR',
      padL - 1 ≤ padL' ∧ padR - 1 ≤ padR' ∧
      evalConfigStep (transBMStep p)
          (c.1, c.2.1 ++ List.replicate padL none, c.2.2.1,
            c.2.2.2 ++ List.replicate padR none, []) =
        (c'.1, c'.2.1 ++ List.replicate padL' none, c'.2.2.1,
          c'.2.2.2 ++ List.replicate padR' none, []) := by
  rcases c with ⟨q, ⟨L, h, R⟩⟩
  simp only [BinaryMachine.step] at hs
  cases hlu : BinaryMachine.lookup p q h with
  | none => simp [hlu] at hs
  | some ins =>
      rcases ins with ⟨q', op⟩
      simp only [hlu, Option.bind_some] at hs
      by_cases hq' : q' < p.length
      · simp only [hq', ↓reduceIte] at hs
        have hact : ∃ t', BinaryMachine.action op (L, h, R) = some t' ∧ c' = (q', t') := by
          cases ha : BinaryMachine.action op (L, h, R) with
          | none => simp [ha] at hs
          | some t' =>
              simp only [ha, Option.map_some, Option.some.injEq] at hs
              exact ⟨t', rfl, hs.symm⟩
        rcases hact with ⟨t', ha, hc'⟩
        subst hc'
        refine ⟨hq', ?_⟩
        by_cases hop1 : op = 1
        · subst hop1
          simp only [BinaryMachine.action, ↓reduceIte, Option.some.injEq] at ha
          subst ha
          cases L with
          | nil =>
              have hrep : List.replicate padL (none : BinaryMachine.Symbol) =
                  none :: List.replicate (padL - 1) none := by
                cases padL with
                | zero => omega
                | succ m => simp [List.replicate_succ]
              refine ⟨padL - 1, padR, by omega, by omega, ?_⟩
              rw [hrep]
              simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.left]
          | cons l₀ L' =>
              refine ⟨padL, padR, by omega, by omega, ?_⟩
              simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.left]
        · by_cases hop2 : op = 2
          · subst hop2
            simp [BinaryMachine.action] at ha
            subst ha
            cases R with
            | nil =>
                have hrep : List.replicate padR (none : BinaryMachine.Symbol) =
                    none :: List.replicate (padR - 1) none := by
                  cases padR with
                  | zero => omega
                  | succ m => simp [List.replicate_succ]
                refine ⟨padL, padR - 1, by omega, by omega, ?_⟩
                rw [hrep]
                simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.right]
            | cons r₀ R' =>
                refine ⟨padL, padR, by omega, by omega, ?_⟩
                simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.right]
          · by_cases hop3 : op = 3
            · subst hop3
              simp [BinaryMachine.action] at ha
              subst ha
              refine ⟨padL, padR, by omega, by omega, ?_⟩
              simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.write]
            · by_cases hop4 : op = 4
              · subst hop4
                simp [BinaryMachine.action] at ha
                subst ha
                refine ⟨padL, padR, by omega, by omega, ?_⟩
                simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.write]
              · by_cases hop5 : op = 5
                · subst hop5
                  simp [BinaryMachine.action] at ha
                  subst ha
                  refine ⟨padL, padR, by omega, by omega, ?_⟩
                  simp [evalConfigStep, transBMStep, hlu, hq', evalConfigAction, BinaryMachine.write]
                · simp [BinaryMachine.action, hop1, hop2, hop3, hop4, hop5] at ha
      · simp [hq'] at hs

/-- Halted configurations (`haltWordOutput p c = some w`) are fixed points of
`evalConfigStep (transBMStep p)`. -/
theorem evalConfigStep_transBMStep_of_halt {p : BinaryMachine.Program} {c : BinaryMachine.Config}
    {w : Word} (hh : haltWordOutput p c = some w)
    (L R Out : List BinaryMachine.Symbol) :
    evalConfigStep (transBMStep p) (c.1, L, c.2.2.1, R, Out) = (c.1, L, c.2.2.1, R, Out) := by
  rcases c with ⟨q, ⟨Lc, h, Rc⟩⟩
  simp only [haltWordOutput, isHaltConfig] at hh
  cases hlu : BinaryMachine.lookup p q h with
  | none => simp [hlu] at hh
  | some ins =>
      rcases ins with ⟨q', op⟩
      simp only [hlu] at hh
      by_cases hop : op = 0
      · subst hop
        have hq : q < p.length := by
          simp only [BinaryMachine.lookup] at hlu
          cases hpq : p[q]? with
          | none => simp [hpq] at hlu
          | some _ => exact (List.getElem?_eq_some_iff.mp hpq).1
        have hq_max : q < max 2 p.length := Nat.lt_of_lt_of_le hq (Nat.le_max_right _ _)
        dsimp only [evalConfigStep, transBMStep]
        rw [hlu]
        by_cases hq' : q' < p.length <;> simp [hq', hq_max, evalConfigAction]
      · simp [hop] at hh

/-- Multi-step execution `Executes (step p) c₀ t c₁` lifts cleanly to `t` iterations of
`evalConfigStep (transBMStep p)` when initial blank paddings satisfy `t ≤ padL` and `t ≤ padR`. -/
theorem iter_transBMStep_executes {p : BinaryMachine.Program} {c₀ c₁ : BinaryMachine.Config} {t : Nat}
    (hex : ClockedSearch.Executes (BinaryMachine.step p) c₀ t c₁)
    {padL padR : Nat} (hL : t ≤ padL) (hR : t ≤ padR) :
    ∃ padL' padR',
      padL - t ≤ padL' ∧ padR - t ≤ padR' ∧
      (evalConfigStep (transBMStep p))^[t]
          (c₀.1, c₀.2.1 ++ List.replicate padL none, c₀.2.2.1,
            c₀.2.2.2 ++ List.replicate padR none, []) =
        (c₁.1, c₁.2.1 ++ List.replicate padL' none, c₁.2.2.1,
          c₁.2.2.2 ++ List.replicate padR' none, []) := by
  induction hex generalizing padL padR with
  | refl c =>
      exact ⟨padL, padR, le_rfl, le_rfl, rfl⟩
  | @next c cmid cf m hs hex_rest ih =>
      obtain ⟨_, padL1, padR1, hL1, hR1, hstep⟩ :=
        evalConfigStep_transBMStep_of_step (padL := padL) (padR := padR) hs (by omega) (by omega)
      have hL1m : m ≤ padL1 := by omega
      have hR1m : m ≤ padR1 := by omega
      obtain ⟨padLf, padRf, hLf, hRf, hiter⟩ := ih hL1m hR1m
      refine ⟨padLf, padRf, by omega, by omega, ?_⟩
      rw [Function.iterate_succ_apply, hstep, hiter]

/-- Iterated `transBMStep` on an explicit `evalTransducer p w budget = some out` machine within
budget `T ≥ budget` preserves padded halting output with positive right blank cushion. -/
theorem iter_transBMStep_halted {p : BinaryMachine.Program} {w out : Word} {budget T : Nat}
    (hev : evalTransducer p w budget = some out) (hT : budget ≤ T)
    {padL padR : Nat} (hL : T ≤ padL) (hR : T + 1 ≤ padR) :
    ∃ final L' R' padR',
      1 ≤ padR' ∧
      haltWordOutput p final = some out ∧
      R' = final.2.2.2 ++ List.replicate padR' none ∧
      (evalConfigStep (transBMStep p))^[T]
          (0, (BinaryMachine.initial w).2.1 ++ List.replicate padL none,
            (BinaryMachine.initial w).2.2.1,
            (BinaryMachine.initial w).2.2.2 ++ List.replicate padR none, []) =
        (final.1, L', final.2.2.1, R', []) := by
  obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec p w budget out).mp hev
  obtain ⟨padL', padR', _, hR', hiter⟩ :=
    @iter_transBMStep_executes p (BinaryMachine.initial w) final t hex padL padR
      (by omega) (by omega)
  have hfix : ∀ m, (evalConfigStep (transBMStep p))^[m]
      (final.1, final.2.1 ++ List.replicate padL' none, final.2.2.1,
        final.2.2.2 ++ List.replicate padR' none, []) =
      (final.1, final.2.1 ++ List.replicate padL' none, final.2.2.1,
        final.2.2.2 ++ List.replicate padR' none, []) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, evalConfigStep_transBMStep_of_halt hhalt]
  refine ⟨final, final.2.1 ++ List.replicate padL' none,
    final.2.2.2 ++ List.replicate padR' none, padR', by omega, hhalt, rfl, ?_⟩
  rw [show T = (T - t) + t by omega, Function.iterate_add_apply]
  change (evalConfigStep (transBMStep p))^[T - t] ((evalConfigStep (transBMStep p))^[t]
      ((BinaryMachine.initial w).1, (BinaryMachine.initial w).2.1 ++ List.replicate padL none,
        (BinaryMachine.initial w).2.2.1,
        (BinaryMachine.initial w).2.2.2 ++ List.replicate padR none, [])) = _
  rw [hiter, hfix (T - t)]

/-- Every `evalConfigAction` step never increases the total cell count `L.length + R.length + Out.length`. -/
theorem evalConfigAction_sum_len_le {Q : Nat} (s : BinaryMachine.Symbol) (act : ConfigAction Q)
    (q : Nat) (L : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol)
    (R Out : List BinaryMachine.Symbol) :
    let st' := evalConfigAction s act (q, L, h, R, Out)
    st'.2.1.length + st'.2.2.2.1.length + st'.2.2.2.2.length ≤ L.length + R.length + Out.length := by
  cases act with
  | write _ _ _ => simp [evalConfigAction]
  | moveLeft _ _ =>
      cases L <;> (simp [evalConfigAction]; try omega)
  | moveRight _ _ =>
      cases R <;> (simp [evalConfigAction]; try omega)
  | pushInput _ _ _ =>
      cases L <;> (simp [evalConfigAction]; try omega)
  | sweep _ _ _ =>
      cases R <;> (simp [evalConfigAction]; try omega)
  | clearLeft _ _ =>
      cases L <;> (simp [evalConfigAction]; try omega)
  | revOut _ _ =>
      cases Out <;> (simp [evalConfigAction]; try omega)

/-- Iterating `evalConfigStep trans` preserves any upper bound on `L.length + R.length + Out.length`. -/
theorem iter_evalConfigStep_sum_len_le {Q : Nat}
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) (k : Nat) (st : ConfigState) :
    ((evalConfigStep trans)^[k] st).2.1.length +
        ((evalConfigStep trans)^[k] st).2.2.2.1.length +
        ((evalConfigStep trans)^[k] st).2.2.2.2.length ≤
      st.2.1.length + st.2.2.2.1.length + st.2.2.2.2.length := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h1 : (evalConfigStep trans st).2.1.length +
          (evalConfigStep trans st).2.2.2.1.length +
          (evalConfigStep trans st).2.2.2.2.length ≤
          st.2.1.length + st.2.2.2.1.length + st.2.2.2.2.length := by
        rcases st with ⟨q, L, h, R, Out⟩
        exact evalConfigAction_sum_len_le h (trans q h) q L h R Out
      exact le_trans (ih _) h1

/-- Any `Symbol` list containing `none` splits at its first `none` around `readTapePrefix`. -/
theorem readTapePrefix_split (s : BinaryMachine.Symbol) (xs : List BinaryMachine.Symbol)
    (hnone : none ∈ s :: xs) :
    ∃ tail : List BinaryMachine.Symbol, s :: xs = (readTapePrefix (s :: xs)).map some ++ none :: tail := by
  induction xs generalizing s with
  | nil =>
      cases s with
      | none => exact ⟨[], rfl⟩
      | some b => simp at hnone
  | cons r xs ih =>
      cases s with
      | none => exact ⟨r :: xs, rfl⟩
      | some b =>
          rcases List.mem_cons.mp hnone with h0 | hnone
          · cases h0
          · obtain ⟨tail, htail⟩ := ih r hnone
            refine ⟨tail, ?_⟩
            conv_lhs => rw [htail]
            rw [show readTapePrefix (some b :: r :: xs) = b :: readTapePrefix (r :: xs) from rfl,
              List.map_cons, List.cons_append]

/-- Phase 1 of `transSweepOut`: consumes the leading Boolean prefix `w_out` into `Out` reversed,
stopping in state `0` right at the separating `none`. -/
theorem iter_sweepOut_prefix (Q : Nat) (w_out : Word) (L tail Out : List BinaryMachine.Symbol) :
    ∀ (h : BinaryMachine.Symbol) (R : List BinaryMachine.Symbol),
      h :: R = w_out.map some ++ none :: tail →
      (evalConfigStep (transSweepOut Q))^[w_out.length] (0, L, h, R, Out) =
        (0, L, none, tail, w_out.reverse.map some ++ Out) := by
  induction w_out generalizing Out with
  | nil =>
      intro h R hEq
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hEq
      rcases hEq with ⟨hh, hR⟩
      subst hh hR
      simp
  | cons b bs ih =>
      intro h R hEq
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨hh, hR⟩
      subst hh
      cases hnext : bs.map some ++ none :: tail with
      | nil => cases bs <;> simp at hnext
      | cons r₀ R' =>
          rw [List.length_cons, Function.iterate_succ_apply]
          have hstep : evalConfigStep (transSweepOut Q) (0, L, some b, R, Out) =
              (0, L, r₀, R', some b :: Out) := by
            simp [evalConfigStep, transSweepOut, evalConfigAction, hR, hnext]
          rw [hstep, ih (some b :: Out) r₀ R' hnext.symm]
          simp [List.reverse_cons, List.append_assoc]

/-- Phase 2 of `transSweepOut`: from `(0, L, none, tail, Out)` or `(1, L, h, tail, Out)`,
running at least `tail.length + 1` steps clears `h` and `tail` while pushing `none` onto `Out`. -/
theorem iter_sweepOut_drain (Q : Nat) (m : Nat) :
    ∀ (q : Nat) (L : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol)
      (R Out : List BinaryMachine.Symbol),
      (q = 0 ∧ h = none) ∨ q = 1 →
      R.length + 1 ≤ m →
      ∃ nZero : Nat,
        (evalConfigStep (transSweepOut Q))^[m] (q, L, h, R, Out) =
          (1, L, none, [], List.replicate nZero none ++ Out) := by
  induction m with
  | zero =>
      intro _ _ _ _ _ _ hm
      omega
  | succ m ih =>
      intro q L h R Out hq hm
      have hstep_case : ∃ n0 : Nat,
          ((evalConfigStep (transSweepOut Q)) (q, L, h, R, Out) =
            (1, L, none, [], List.replicate n0 none ++ Out) ∧ R = []) ∨
          (∃ h' R', R'.length < R.length ∧
            (evalConfigStep (transSweepOut Q)) (q, L, h, R, Out) =
              (1, L, h', R', List.replicate n0 none ++ Out)) := by
        have hact : transSweepOut Q q h = .sweep none 1 (by omega) := by
          rcases hq with ⟨rfl, rfl⟩ | rfl
          · rfl
          · cases h <;> rfl
        cases R with
        | nil =>
            refine ⟨0, Or.inl ⟨?_, rfl⟩⟩
            simp [evalConfigStep, hact, evalConfigAction]
        | cons r₀ R' =>
            refine ⟨1, Or.inr ⟨r₀, R', by simp, ?_⟩⟩
            simp [evalConfigStep, hact, evalConfigAction]
      rcases hstep_case with ⟨n0, ⟨hdone, hRnil⟩ | ⟨h', R', hlt, hstep⟩⟩
      · have hfix : ∀ k, (evalConfigStep (transSweepOut Q))^[k]
            (1, L, none, [], List.replicate n0 none ++ Out) =
            (1, L, none, [], List.replicate n0 none ++ Out) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
              rw [Function.iterate_succ_apply', ihk]
              simp [evalConfigStep, transSweepOut, evalConfigAction]
        refine ⟨n0, ?_⟩
        rw [Function.iterate_succ_apply, hdone, hfix m]
      · obtain ⟨n1, hn1⟩ := ih 1 L h' R' (List.replicate n0 none ++ Out) (Or.inr rfl) (by omega)
        refine ⟨n1 + n0, ?_⟩
        rw [Function.iterate_succ_apply, hstep, hn1, ← List.append_assoc, ← List.replicate_add]

/-- Combined `transSweepOut` specification: on any state `(0, L, h, R, [])` with `none ∈ h :: R`,
iterating `transSweepOut Q` at least `(h :: R).length` times produces `(1, L, none, [], Out')`
where `Out'` equals `readTapePrefix (h :: R)` reversed with leading `none`s. -/
theorem iter_sweepOut_spec (Q m : Nat) (L : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol)
    (R : List BinaryMachine.Symbol) (hnone : none ∈ h :: R) (hm : (h :: R).length ≤ m) :
    ∃ nZero : Nat,
      (evalConfigStep (transSweepOut Q))^[m] (0, L, h, R, []) =
        (1, L, none, [], List.replicate nZero none ++ (readTapePrefix (h :: R)).reverse.map some) := by
  obtain ⟨tail, hsplit⟩ := readTapePrefix_split h R hnone
  let w_out := readTapePrefix (h :: R)
  have hlen : w_out.length + 1 + tail.length = (h :: R).length := by
    have := congrArg List.length hsplit
    simp only [List.length_cons, List.length_append, List.length_map] at this
    dsimp only [w_out]
    simp only [List.length_cons]
    omega
  dsimp only [w_out] at hlen
  have h1 := iter_sweepOut_prefix Q w_out L tail [] h R hsplit
  have h2 := iter_sweepOut_drain Q (m - w_out.length) 0 L none tail
    (w_out.reverse.map some ++ []) (Or.inl ⟨rfl, rfl⟩) (by
      dsimp only [w_out]
      have hcon : (readTapePrefix (h :: R)).length + 1 + tail.length = (h :: R).length := hlen
      omega)
  rcases h2 with ⟨nZero, hn2⟩
  refine ⟨nZero, ?_⟩
  have hm_w : w_out.length ≤ m := by dsimp only [w_out]; omega
  rw [show m = (m - w_out.length) + w_out.length by omega, Function.iterate_add_apply, h1, hn2]
  dsimp only [w_out]
  simp

/-- Iterating `transClearLeft` at least `max 1 L.length` times drains `L` to `[]` while
pushing only `none`s onto `R`. -/
theorem iter_clearLeft_spec (Q m : Nat) (L R Out : List BinaryMachine.Symbol)
    (hm1 : 1 ≤ m) (hmL : L.length ≤ m) :
    ∃ nZero : Nat,
      (evalConfigStep (transClearLeft Q))^[m] (1, L, none, R, Out) =
        (0, [], none, List.replicate nZero none ++ R, Out) := by
  induction L generalizing m R with
  | nil =>
      cases m with
      | zero => omega
      | succ k =>
          have hfix : ∀ t, (evalConfigStep (transClearLeft Q))^[t] (0, [], none, R, Out) =
              (0, [], none, R, Out) := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
                rw [Function.iterate_succ_apply', iht]
                simp [evalConfigStep, transClearLeft, evalConfigAction]
          refine ⟨0, ?_⟩
          rw [Function.iterate_succ_apply]
          have h0 : evalConfigStep (transClearLeft Q) (1, [], none, R, Out) = (0, [], none, R, Out) := by
            simp [evalConfigStep, transClearLeft, evalConfigAction]
          rw [h0, hfix k]
          simp
  | cons l₀ L' ih =>
      cases m with
      | zero => simp at hmL
      | succ k =>
          have hstep : evalConfigStep (transClearLeft Q) (1, l₀ :: L', none, R, Out) =
              (0, L', none, none :: R, Out) := by
            simp [evalConfigStep, transClearLeft, evalConfigAction]
          have ih0 : ∀ t q0 L0 R0, L0.length ≤ t →
              ∃ nZ : Nat,
                (evalConfigStep (transClearLeft Q))^[t] (q0, L0, none, R0, Out) =
                  (if t = 0 then q0 else 0, [], none, List.replicate nZ none ++ R0, Out) := by
            intro t
            induction t with
            | zero =>
                intro q0 L0 R0 hlen
                have hL0 : L0 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
                subst hL0
                exact ⟨0, by simp⟩
            | succ t ih_t =>
                intro q0 L0 R0 hlen
                cases L0 with
                | nil =>
                    obtain ⟨nZ, hnZ⟩ := ih_t 0 [] R0 (by simp)
                    refine ⟨nZ, ?_⟩
                    have h1 : evalConfigStep (transClearLeft Q) (q0, [], none, R0, Out) =
                        (0, [], none, R0, Out) := by
                      simp [evalConfigStep, transClearLeft, evalConfigAction]
                    rw [Function.iterate_succ_apply, h1, hnZ]
                    simp
                | cons x xs =>
                    have h1 : evalConfigStep (transClearLeft Q) (q0, x :: xs, none, R0, Out) =
                        (0, xs, none, none :: R0, Out) := by
                      simp [evalConfigStep, transClearLeft, evalConfigAction]
                    obtain ⟨nZ, hnZ⟩ := ih_t 0 xs (none :: R0) (by simp at hlen; omega)
                    refine ⟨nZ + 1, ?_⟩
                    rw [Function.iterate_succ_apply, h1, hnZ]
                    simp [List.replicate_succ', List.append_assoc]
          obtain ⟨nZ, hnZ⟩ := ih0 k 0 L' (none :: R) (by simp at hmL; omega)
          refine ⟨nZ + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep, hnZ]
          simp [List.replicate_succ', List.append_assoc]

/-- Iterating `transRevOut` at least `Out.length` times from `(0, [], none, R, Out)` reverses
`Out` onto `L` and empties `Out`. -/
theorem iter_revOut_spec (Q m : Nat) (R Out : List BinaryMachine.Symbol) (hm : Out.length ≤ m) :
    (evalConfigStep (transRevOut Q))^[m] (0, [], none, R, Out) =
      (0, Out.reverse, none, R, []) := by
  have hgen : ∀ k (L : List BinaryMachine.Symbol) (O : List BinaryMachine.Symbol), O.length ≤ k →
      (evalConfigStep (transRevOut Q))^[k] (0, L, none, R, O) =
        (0, O.reverse ++ L, none, R, []) := by
    intro k
    induction k with
    | zero =>
        intro L O hlen
        have hO : O = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hO
        simp
    | succ k ih =>
        intro L O hlen
        cases O with
        | nil =>
            have h1 : evalConfigStep (transRevOut Q) (0, L, none, R, []) = (0, L, none, R, []) := by
              simp [evalConfigStep, transRevOut, evalConfigAction]
            rw [Function.iterate_succ_apply, h1, ih L [] (by simp)]
        | cons o₀ O' =>
            have h1 : evalConfigStep (transRevOut Q) (0, L, none, R, o₀ :: O') =
                (0, o₀ :: L, none, R, O') := by
              simp [evalConfigStep, transRevOut, evalConfigAction]
            rw [Function.iterate_succ_apply, h1, ih (o₀ :: L) O' (by simp at hlen; omega)]
            simp [List.reverse_cons, List.append_assoc]
  simpa using hgen m [] Out hm

/-- `extractConfigBits` recovers `w_out` from `(0, w_out.map some ++ replicate nZero none, none,
replicate m none, [])`. -/
theorem extractConfigBits_final (w_out : Word) (nZero m : Nat) (R0 : List BinaryMachine.Symbol)
    (hR0 : List.filterMap id R0 = []) :
    extractConfigBits
        (0, (List.replicate nZero none ++ w_out.reverse.map some).reverse, none,
          List.replicate m none ++ R0, []) = w_out := by
  have hfm_rep : ∀ k, List.filterMap (id : BinaryMachine.Symbol → Option Bool) (List.replicate k none) = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ]
        exact ih
  have hfm_map : List.filterMap (id : BinaryMachine.Symbol → Option Bool) (w_out.map some) = w_out := by
    induction w_out with
    | nil => rfl
    | cons b bs ih =>
        change b :: List.filterMap id (bs.map some) = b :: bs
        rw [ih]
  simp only [extractConfigBits, List.reverse_append, List.reverse_replicate,
    ← List.map_reverse, List.reverse_reverse, List.filterMap_append, hfm_rep, hR0, List.append_nil]
  rw [hfm_map]
  simp

/-- Arithmetic bridge: for `y = pow2iter d (n + 1)` and `U = pow2iter (d + 1) (n + 1)`, we have
`1 ≤ y`, `n + 1 ≤ y`, and `c * y + n + 1 ≤ (c + 2) * U`. -/
theorem pow2iter_budget_ineqs (c d n : Nat) :
    let y := pow2iter d (n + 1)
    let U := pow2iter (d + 1) (n + 1)
    1 ≤ y ∧ n + 1 ≤ y ∧ c * y + n + 2 ≤ (c + 2) * U := by
  intro y U
  have hy_n : n + 1 ≤ y := id_le_pow2iter d (n + 1)
  have hy_1 : 1 ≤ y := by omega
  have hU_eq : U = (y + 1) * (y + 1) := by simp [U, y, pow2iter]
  have hsq : y + n + 2 ≤ U := by
    rw [hU_eq]
    have h1 : 1 ≤ y * y := by nlinarith
    nlinarith
  have hcy : c * y ≤ c * U := Nat.mul_le_mul_left c (by omega)
  refine ⟨hy_1, hy_n, ?_⟩
  nlinarith

/-! ## Section 2: `bmProgramDLAL` Compiler, Typing, and `InDLALComputable ↔ BMPolyTimeFn` -/

/-- Closed linear context with a single resource of type `T` at index `k` and `n` trailing
`none` entries (`length = k + 1 + n`). -/
def singleLinCtx (k n : Nat) (T : DLALType) : LinCtx :=
  List.replicate k none ++ [some T] ++ List.replicate n none

/-- Typing rule for `.var k` inside `singleLinCtx k n T`. -/
theorem hasDLALType_var_single (k n : Nat) (T : DLALType) :
    HasDLALType [] (singleLinCtx k n T) (.var k) T := by
  refine .var ?_
  simp only [singleLinCtx, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp

/-- Context split peeling the active variable slot at index `k` from `k` leading `none`s and
`n + 2` trailing active slots. -/
theorem ctxSplit_single_rest (k n : Nat) (T : DLALType) :
    CtxSplit
      (singleLinCtx k (n + 1) T)
      (List.replicate (k + 1) none ++ List.replicate (n + 1) (some T))
      (List.replicate k none ++ List.replicate (n + 2) (some T)) := by
  induction k with
  | zero =>
      simp only [singleLinCtx, List.replicate_zero, List.nil_append, List.singleton_append]
      rw [show List.replicate (n + 2) (some T) = some T :: List.replicate (n + 1) (some T) from
        List.replicate_succ]
      rw [show List.replicate 1 (none : Option DLALType) = [none] from rfl]
      rw [List.singleton_append]
      refine .cons (.left T) ?_
      generalize (n + 1) = m
      induction m with
      | zero => exact .nil
      | succ m ih =>
          rw [List.replicate_succ]
          exact .cons (.right T) ih
  | succ k ih =>
      simp only [singleLinCtx, List.replicate_succ, List.cons_append]
      exact .cons .none ih

/-- `substImpPara` at `k = 0, impSrc = none` over `List.replicate m (.inl 0)` produces an empty
argument list and binds linear variables `0 .. m - 1` to `arg`. -/
theorem substImpPara_none_replicate_inl0 (arg : DLALTerm) (m : Nat) :
    (substImpPara 0 none arg (List.replicate m (.inl 0))).1 = [] ∧
      ∀ i, i < m → (substImpPara 0 none arg (List.replicate m (.inl 0))).2 i = arg := by
  induction m with
  | zero =>
      refine ⟨rfl, fun i hi => by omega⟩
  | succ m ih =>
      simp only [List.replicate_succ, substImpPara, ↓reduceIte]
      refine ⟨ih.1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ j =>
          simpa using ih.2 j (by omega)

/-- Closed `DLAL` combinator taking a `WordDLAL` input and allocating a right-padded initial
configuration of depth `2 * d + 4` with `(2 * c + 4) * pow2iter (d + 1) (|w| + 1)` blank cells. -/
def phaseInitDLAL (Q c d : Nat) : DLALTerm :=
  .lamLin WordDLAL
    (.appLin (liftParaFun (NatDLAL 1) (ConfigDLAL Q) (initRightPaddedConfigDLAL Q) (2 * d + 4))
      (.appLin (raiseNatParaDLAL (2 * d + 3) 1)
        (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (.var 0))))

/-- Closed typing of `phaseInitDLAL Q c d`. -/
theorem phaseInitDLAL_hasType (Q c d : Nat) :
    HasDLALType [] [] (phaseInitDLAL Q c d)
      (WordDLAL.lolli (paraIter (2 * d + 4) (ConfigDLAL Q))) := by
  refine .lamLin ?_
  have h1 : HasDLALType [] [some WordDLAL]
      (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (.var 0))
      (paraIter (2 * d + 3) (NatDLAL 1)) := by
    refine .appLin (.cons (.right WordDLAL) .nil)
      (HasDLALType.weaken_empty ?_) (.var rfl)
    simpa [show 2 * (d + 1) + 1 = 2 * d + 3 by omega] using
      polyClockBaseDLAL_hasType (2 * c + 4) (d + 1)
  have h2 : HasDLALType [] [some WordDLAL]
      (.appLin (raiseNatParaDLAL (2 * d + 3) 1)
        (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (.var 0)))
      (paraIter (2 * d + 4) (NatDLAL 1)) := by
    refine .appLin (.cons (.right WordDLAL) .nil)
      (HasDLALType.weaken_empty ?_) h1
    simpa [show (2 * d + 3) + 1 = 2 * d + 4 by omega] using
      raiseNatParaDLAL_hasType (2 * d + 3) 1
  exact .appLin (.cons (.right WordDLAL) .nil)
    (HasDLALType.weaken_empty (liftParaFun_hasType (initRightPaddedConfigDLAL_hasType Q) (2 * d + 4)))
    h2

/-- Semantic evaluation of `phaseInitDLAL Q c d` applied to `encodeDLALWord w`. -/
theorem phaseInitDLAL_eval (Q c d : Nat) (w : Word) :
    RepresentsConfigParaDLAL (2 * d + 4) Q
      (0, [], none, List.replicate ((2 * c + 4) * pow2iter (d + 1) (w.length + 1)) none, [])
      (.appLin (phaseInitDLAL Q c d) (encodeDLALWord w)) := by
  have hcl_ph := closed_scoped (phaseInitDLAL_hasType Q c d)
  have hcl_w := closed_scoped (encodeDLALWord_hasType w)
  have hred_beta : DLALSteps
      (.appLin (phaseInitDLAL Q c d) (encodeDLALWord w))
      (.appLin (liftParaFun (NatDLAL 1) (ConfigDLAL Q) (initRightPaddedConfigDLAL Q) (2 * d + 4))
        (.appLin (raiseNatParaDLAL (2 * d + 3) 1)
          (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (encodeDLALWord w)))) := by
    have hb : DLALStep (.appLin (phaseInitDLAL Q c d) (encodeDLALWord w))
        (substLin0 (encodeDLALWord w) _) :=
      .step0 .betaLin
    have hcl_lift := (closed_scoped
      (liftParaFun_hasType (initRightPaddedConfigDLAL_hasType Q) (2 * d + 4))).1
    have hcl_raise := (closed_scoped (raiseNatParaDLAL_hasType (2 * d + 3) 1)).1
    have hcl_poly := (closed_scoped (polyClockBaseDLAL_hasType (2 * c + 4) (d + 1))).1
    have hsub : substLin0 (encodeDLALWord w)
        (.appLin (liftParaFun (NatDLAL 1) (ConfigDLAL Q) (initRightPaddedConfigDLAL Q) (2 * d + 4))
          (.appLin (raiseNatParaDLAL (2 * d + 3) 1)
            (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (.var 0)))) =
        .appLin (liftParaFun (NatDLAL 1) (ConfigDLAL Q) (initRightPaddedConfigDLAL Q) (2 * d + 4))
          (.appLin (raiseNatParaDLAL (2 * d + 3) 1)
            (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (encodeDLALWord w))) := by
      simp [substLin0, substLin, substLin_zero hcl_lift, substLin_zero hcl_raise,
        substLin_zero hcl_poly]
    exact hsub ▸ .single hb
  refine paraVal_back hred_beta ?_
  have hclk := (polyClockBaseDLAL_red (2 * c + 4) (d + 1) w).2
  rw [show 2 * (d + 1) + 1 = 2 * d + 3 by omega] at hclk
  have hr_clk := raiseNatParaDLAL_red (2 * d + 3) 1
    ((2 * c + 4) * pow2iter (d + 1) (w.length + 1)) hclk
  rw [show (2 * d + 3) + 1 = 2 * d + 4 by omega] at hr_clk
  have hnat_sc := closed_scoped
    (encodeDLALNat_hasType ((2 * c + 4) * pow2iter (d + 1) (w.length + 1)))
  have hpara_clk : ParaVal (2 * d + 4)
      (fun u => linScoped 0 u = true ∧ impScoped 0 u = true ∧
        DLALSteps u (encodeDLALNat ((2 * c + 4) * pow2iter (d + 1) (w.length + 1))))
      (.appLin (raiseNatParaDLAL (2 * d + 3) 1)
        (.appLin (polyClockBaseDLAL (2 * c + 4) (d + 1)) (encodeDLALWord w))) :=
    paraVal_back hr_clk
      (paraVal_paraIterTerm hnat_sc.1 ⟨hnat_sc.1, hnat_sc.2, .refl _⟩ (2 * d + 4))
  exact liftParaFun_eval (initRightPaddedConfigDLAL_hasType Q)
    (fun u _ ⟨hu_l, hu_i, hu_red⟩ =>
      paraVal_base (by simp [linScoped, (closed_scoped (initRightPaddedConfigDLAL_hasType Q)).1, hu_l])
        (initRightPaddedConfigDLAL_spec hu_l hu_i hu_red))
    (2 * d + 4) hpara_clk

/-- Closed `DLAL` combinator taking `WordDLAL` and iterating `trans` for
`c * pow2iter (d + 1) (|w| + 1)` steps at configuration depth `2 * d + 4`. -/
def phaseClockStepDLAL (Q c d : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : DLALTerm :=
  .lamLin WordDLAL
    (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
      (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (clockToConfigFnDLAL Q trans) (2 * d + 3))
        (.appLin (polyClockBaseDLAL c (d + 1)) (.var 0))))

/-- Closed typing of `phaseClockStepDLAL Q c d trans`. -/
theorem phaseClockStepDLAL_hasType (Q c d : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasDLALType [] [] (phaseClockStepDLAL Q c d trans)
      (WordDLAL.lolli ((paraIter (2 * d + 4) (ConfigDLAL Q)).lolli
        (paraIter (2 * d + 4) (ConfigDLAL Q)))) := by
  refine .lamLin ?_
  have h1 : HasDLALType [] [some WordDLAL]
      (.appLin (polyClockBaseDLAL c (d + 1)) (.var 0))
      (paraIter (2 * d + 3) (NatDLAL 1)) := by
    refine .appLin (.cons (.right WordDLAL) .nil)
      (HasDLALType.weaken_empty ?_) (.var rfl)
    simpa [show 2 * (d + 1) + 1 = 2 * d + 3 by omega] using
      polyClockBaseDLAL_hasType c (d + 1)
  have h2 : HasDLALType [] [some WordDLAL]
      (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (clockToConfigFnDLAL Q trans) (2 * d + 3))
        (.appLin (polyClockBaseDLAL c (d + 1)) (.var 0)))
      (paraIter (2 * d + 4) ((ConfigDLAL Q).lolli (ConfigDLAL Q))) := by
    have hty := liftParaFun_hasType (clockToConfigFnDLAL_hasType Q trans) (2 * d + 3)
    have hpeq : paraIter (2 * d + 3) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para =
        paraIter (2 * d + 4) ((ConfigDLAL Q).lolli (ConfigDLAL Q)) := by
      have hp := paraIter_add (2 * d + 3) 1 ((ConfigDLAL Q).lolli (ConfigDLAL Q))
      simpa [paraIter, show (2 * d + 3) + 1 = 2 * d + 4 by omega] using hp
    rw [hpeq] at hty
    exact .appLin (.cons (.right WordDLAL) .nil) (HasDLALType.weaken_empty hty) h1
  exact .appLin (.cons (.right WordDLAL) .nil)
    (HasDLALType.weaken_empty (seqPara_hasType (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))) h2

/-- Semantic evaluation of `phaseClockStepDLAL Q c d trans` on `encodeDLALWord w`. -/
theorem phaseClockStepDLAL_eval (Q c d : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) (w : Word)
    {st : ConfigState} {cfg : DLALTerm}
    (hcfg : RepresentsConfigParaDLAL (2 * d + 4) Q st cfg) :
    RepresentsConfigParaDLAL (2 * d + 4) Q
      ((evalConfigStep trans)^[c * pow2iter (d + 1) (w.length + 1)] st)
      (.appLin (.appLin (phaseClockStepDLAL Q c d trans) (encodeDLALWord w)) cfg) := by
  have hcl_seq := (closed_scoped (seqPara_hasType (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))).1
  have hcl_lift := (closed_scoped
    (liftParaFun_hasType (clockToConfigFnDLAL_hasType Q trans) (2 * d + 3))).1
  have hcl_poly := (closed_scoped (polyClockBaseDLAL_hasType c (d + 1))).1
  have hcl_clkfn := (closed_scoped (clockToConfigFnDLAL_hasType Q trans)).1
  have hred_beta : DLALSteps
      (.appLin (.appLin (phaseClockStepDLAL Q c d trans) (encodeDLALWord w)) cfg)
      (.appLin (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (clockToConfigFnDLAL Q trans) (2 * d + 3))
            (.appLin (polyClockBaseDLAL c (d + 1)) (encodeDLALWord w))))
        cfg) := by
    have hsub : substLin0 (encodeDLALWord w)
        (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (clockToConfigFnDLAL Q trans) (2 * d + 3))
            (.appLin (polyClockBaseDLAL c (d + 1)) (.var 0)))) =
        .appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (clockToConfigFnDLAL Q trans) (2 * d + 3))
            (.appLin (polyClockBaseDLAL c (d + 1)) (encodeDLALWord w))) := by
      simp [substLin0, substLin, substLin_zero hcl_seq, substLin_zero hcl_lift,
        substLin_zero hcl_poly]
    exact .single (.appLinL (hsub ▸ .step0 .betaLin))
  refine paraVal_back hred_beta ?_
  have hclk := (polyClockBaseDLAL_red c (d + 1) w).2
  rw [show 2 * (d + 1) + 1 = 2 * d + 3 by omega] at hclk
  have hnat_sc := (closed_scoped
    (encodeDLALNat_hasType (c * pow2iter (d + 1) (w.length + 1)))).1
  have hpara_clk : ParaVal (2 * d + 3)
      (fun u => DLALSteps u (encodeDLALNat (c * pow2iter (d + 1) (w.length + 1))))
      (.appLin (polyClockBaseDLAL c (d + 1)) (encodeDLALWord w)) :=
    paraVal_back hclk (paraVal_paraIterTerm hnat_sc (.refl _) (2 * d + 3))
  have hfn_p : ConfigFnParaSemDLAL (2 * d + 4) Q
      ((evalConfigStep trans)^[c * pow2iter (d + 1) (w.length + 1)])
      (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (clockToConfigFnDLAL Q trans) (2 * d + 3))
        (.appLin (polyClockBaseDLAL c (d + 1)) (encodeDLALWord w))) := by
    have hev := liftParaFun_eval (clockToConfigFnDLAL_hasType Q trans)
      (fun u hu_l hu_red =>
        paraVal_base (by simp [linScoped, hcl_clkfn, hu_l])
          (clockToConfigFnDLAL_spec trans hu_red))
      (2 * d + 3) hpara_clk
    rw [show 2 * d + 4 = (2 * d + 3) + 1 by omega]
    exact paraVal_flatten (2 * d + 3) 1 hev
  exact seqConfigParaDLAL_eval hfn_p hcfg

/-- Closed `DLAL` combinator taking `WordDLAL` and pushing its bits onto the configuration
tape at depth `2 * d + 4`. -/
def phaseWordStepDLAL (Q d : Nat) (f0 f1 : DLALTerm) : DLALTerm :=
  .lamLin WordDLAL
    (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
      (.appLin (liftParaFun WordDLAL ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (wordToConfigFnDLAL Q f0 f1) (2 * d + 3))
        (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (.var 0))))

/-- Closed typing of `phaseWordStepDLAL Q d f0 f1`. -/
theorem phaseWordStepDLAL_hasType {Q d : Nat} {f0 f1 : DLALTerm}
    (hf0 : HasDLALType [] [] f0 ((ConfigDLAL Q).lolli (ConfigDLAL Q)))
    (hf1 : HasDLALType [] [] f1 ((ConfigDLAL Q).lolli (ConfigDLAL Q))) :
    HasDLALType [] [] (phaseWordStepDLAL Q d f0 f1)
      (WordDLAL.lolli ((paraIter (2 * d + 4) (ConfigDLAL Q)).lolli
        (paraIter (2 * d + 4) (ConfigDLAL Q)))) := by
  refine .lamLin ?_
  have h1 : HasDLALType [] [some WordDLAL]
      (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (.var 0))
      (paraIter (2 * d + 3) WordDLAL) := by
    refine .appLin (.cons (.right WordDLAL) .nil) (HasDLALType.weaken_empty ?_) (.var rfl)
    have hr := raiseWordParaDLAL_hasType 0 (2 * d + 3)
    have h0 : paraIter 0 WordDLAL = WordDLAL := by rw [paraIter.eq_def]
    rw [h0, Nat.zero_add] at hr
    exact hr
  have h2 : HasDLALType [] [some WordDLAL]
      (.appLin (liftParaFun WordDLAL ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (wordToConfigFnDLAL Q f0 f1) (2 * d + 3))
        (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (.var 0)))
      (paraIter (2 * d + 4) ((ConfigDLAL Q).lolli (ConfigDLAL Q))) := by
    have hty := liftParaFun_hasType (wordToConfigFnDLAL_hasType hf0 hf1) (2 * d + 3)
    have hpeq : paraIter (2 * d + 3) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para =
        paraIter (2 * d + 4) ((ConfigDLAL Q).lolli (ConfigDLAL Q)) := by
      have hp := paraIter_add (2 * d + 3) 1 ((ConfigDLAL Q).lolli (ConfigDLAL Q))
      simpa [paraIter, show (2 * d + 3) + 1 = 2 * d + 4 by omega] using hp
    rw [hpeq] at hty
    exact .appLin (.cons (.right WordDLAL) .nil) (HasDLALType.weaken_empty hty) h1
  exact .appLin (.cons (.right WordDLAL) .nil)
    (HasDLALType.weaken_empty (seqPara_hasType (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))) h2

/-- Semantic evaluation of `phaseWordStepDLAL Q d f0 f1` on `encodeDLALWord w`. -/
theorem phaseWordStepDLAL_eval {Q d : Nat} {f0 f1 : DLALTerm}
    {step0 step1 : ConfigState → ConfigState}
    (hf0 : HasDLALType [] [] f0 ((ConfigDLAL Q).lolli (ConfigDLAL Q)))
    (hf1 : HasDLALType [] [] f1 ((ConfigDLAL Q).lolli (ConfigDLAL Q)))
    (hf0_spec : ∀ st cfg, RepresentsConfigDLAL Q st cfg →
      RepresentsConfigDLAL Q (step0 st) (.appLin f0 cfg))
    (hf1_spec : ∀ st cfg, RepresentsConfigDLAL Q st cfg →
      RepresentsConfigDLAL Q (step1 st) (.appLin f1 cfg))
    (w : Word) {st : ConfigState} {cfg : DLALTerm}
    (hcfg : RepresentsConfigParaDLAL (2 * d + 4) Q st cfg) :
    RepresentsConfigParaDLAL (2 * d + 4) Q
      (List.foldr (fun b s => bif b then step1 s else step0 s) st w)
      (.appLin (.appLin (phaseWordStepDLAL Q d f0 f1) (encodeDLALWord w)) cfg) := by
  have hcl_seq := (closed_scoped (seqPara_hasType (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))).1
  have hcl_wfn := (closed_scoped (wordToConfigFnDLAL_hasType hf0 hf1)).1
  have hcl_lift := (closed_scoped
    (liftParaFun_hasType (wordToConfigFnDLAL_hasType hf0 hf1) (2 * d + 3))).1
  have hcl_raise := (closed_scoped (raiseWordParaDLAL_hasType 0 (2 * d + 3))).1
  have hred_beta : DLALSteps
      (.appLin (.appLin (phaseWordStepDLAL Q d f0 f1) (encodeDLALWord w)) cfg)
      (.appLin (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun WordDLAL ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (wordToConfigFnDLAL Q f0 f1) (2 * d + 3))
            (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (encodeDLALWord w))))
        cfg) := by
    have hsub : substLin0 (encodeDLALWord w)
        (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun WordDLAL ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (wordToConfigFnDLAL Q f0 f1) (2 * d + 3))
            (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (.var 0)))) =
        .appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun WordDLAL ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (wordToConfigFnDLAL Q f0 f1) (2 * d + 3))
            (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (encodeDLALWord w))) := by
      simp [substLin0, substLin, substLin_zero hcl_seq, substLin_zero hcl_lift,
        substLin_zero hcl_raise]
    exact .single (.appLinL (hsub ▸ .step0 .betaLin))
  refine paraVal_back hred_beta ?_
  have hw_sc := (closed_scoped (encodeDLALWord_hasType w)).1
  have hr_w := raiseWordParaDLAL_red 0 (2 * d + 3) w (.refl (encodeDLALWord w))
  rw [Nat.zero_add] at hr_w
  have hpara_w : ParaVal (2 * d + 3) (fun u => DLALSteps u (encodeDLALWord w))
      (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (encodeDLALWord w)) :=
    paraVal_back hr_w (paraVal_paraIterTerm hw_sc (.refl _) (2 * d + 3))
  have hfn_p : ConfigFnParaSemDLAL (2 * d + 4) Q
      (fun s => List.foldr (fun b r => bif b then step1 r else step0 r) s w)
      (.appLin (liftParaFun WordDLAL ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (wordToConfigFnDLAL Q f0 f1) (2 * d + 3))
        (.appLin (raiseWordParaDLAL 0 (2 * d + 3)) (encodeDLALWord w))) := by
    have hev := liftParaFun_eval (wordToConfigFnDLAL_hasType hf0 hf1)
      (fun u hu_l hu_red =>
        paraVal_base (by simp [linScoped, hcl_wfn, hu_l])
          (wordToConfigFnDLAL_spec hf0 hf1 hf0_spec hf1_spec hu_red))
      (2 * d + 3) hpara_w
    rw [show 2 * d + 4 = (2 * d + 3) + 1 by omega]
    exact paraVal_flatten (2 * d + 3) 1 hev
  exact seqConfigParaDLAL_eval hfn_p hcfg

/-- Closed `DLAL` combinator taking `WordDLAL` and running `c * pow2iter d (|w| + 1)` transitions
of `BinaryMachine.Program` `p` at configuration depth `2 * d + 4`. -/
def phaseBMStepDLAL (p : BinaryMachine.Program) (c d : Nat) : DLALTerm :=
  let Q := max 2 p.length
  .lamLin WordDLAL
    (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
      (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (clockToConfigFnDLAL Q (transBMStep p)) (2 * d + 3))
        (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
            (polyClockBaseDLAL c d) 2)
          (.appLin (raiseWordParaDLAL 0 2) (.var 0)))))

/-- Closed typing of `phaseBMStepDLAL p c d`. -/
theorem phaseBMStepDLAL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    let Q := max 2 p.length
    HasDLALType [] [] (phaseBMStepDLAL p c d)
      (WordDLAL.lolli ((paraIter (2 * d + 4) (ConfigDLAL Q)).lolli
        (paraIter (2 * d + 4) (ConfigDLAL Q)))) := by
  intro Q
  refine .lamLin ?_
  have h1 : HasDLALType [] [some WordDLAL]
      (.appLin (raiseWordParaDLAL 0 2) (.var 0))
      (paraIter 2 WordDLAL) := by
    refine .appLin (.cons (.right WordDLAL) .nil) (HasDLALType.weaken_empty ?_) (.var rfl)
    have hr := raiseWordParaDLAL_hasType 0 2
    have h0 : paraIter 0 WordDLAL = WordDLAL := by rw [paraIter.eq_def]
    rw [h0] at hr
    exact hr
  have h2 : HasDLALType [] [some WordDLAL]
      (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
          (polyClockBaseDLAL c d) 2)
        (.appLin (raiseWordParaDLAL 0 2) (.var 0)))
      (paraIter (2 * d + 3) (NatDLAL 1)) := by
    have hty := liftParaFun_hasType (polyClockBaseDLAL_hasType c d) 2
    have hpeq : paraIter 2 (paraIter (2 * d + 1) (NatDLAL 1)) =
        paraIter (2 * d + 3) (NatDLAL 1) := by
      have hp := paraIter_add 2 (2 * d + 1) (NatDLAL 1)
      simpa [show 2 + (2 * d + 1) = 2 * d + 3 by omega] using hp
    rw [hpeq] at hty
    exact .appLin (.cons (.right WordDLAL) .nil) (HasDLALType.weaken_empty hty) h1
  have h3 : HasDLALType [] [some WordDLAL]
      (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (clockToConfigFnDLAL Q (transBMStep p)) (2 * d + 3))
        (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
            (polyClockBaseDLAL c d) 2)
          (.appLin (raiseWordParaDLAL 0 2) (.var 0))))
      (paraIter (2 * d + 4) ((ConfigDLAL Q).lolli (ConfigDLAL Q))) := by
    have hty := liftParaFun_hasType (clockToConfigFnDLAL_hasType Q (transBMStep p)) (2 * d + 3)
    have hpeq : paraIter (2 * d + 3) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para =
        paraIter (2 * d + 4) ((ConfigDLAL Q).lolli (ConfigDLAL Q)) := by
      have hp := paraIter_add (2 * d + 3) 1 ((ConfigDLAL Q).lolli (ConfigDLAL Q))
      simpa [paraIter, show (2 * d + 3) + 1 = 2 * d + 4 by omega] using hp
    rw [hpeq] at hty
    exact .appLin (.cons (.right WordDLAL) .nil) (HasDLALType.weaken_empty hty) h2
  exact .appLin (.cons (.right WordDLAL) .nil)
    (HasDLALType.weaken_empty (seqPara_hasType (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))) h3

/-- Semantic evaluation of `phaseBMStepDLAL p c d` on `encodeDLALWord w`. -/
theorem phaseBMStepDLAL_eval (p : BinaryMachine.Program) (c d : Nat) (w : Word)
    {st : ConfigState} {cfg : DLALTerm}
    (hcfg : RepresentsConfigParaDLAL (2 * d + 4) (max 2 p.length) st cfg) :
    RepresentsConfigParaDLAL (2 * d + 4) (max 2 p.length)
      ((evalConfigStep (transBMStep p))^[c * pow2iter d (w.length + 1)] st)
      (.appLin (.appLin (phaseBMStepDLAL p c d) (encodeDLALWord w)) cfg) := by
  let Q := max 2 p.length
  have hcl_seq := (closed_scoped (seqPara_hasType (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))).1
  have hcl_clkfn := (closed_scoped (clockToConfigFnDLAL_hasType Q (transBMStep p))).1
  have hcl_lift2 := (closed_scoped
    (liftParaFun_hasType (clockToConfigFnDLAL_hasType Q (transBMStep p)) (2 * d + 3))).1
  have hcl_lift1 := (closed_scoped
    (liftParaFun_hasType (polyClockBaseDLAL_hasType c d) 2)).1
  have hcl_raise := (closed_scoped (raiseWordParaDLAL_hasType 0 2)).1
  have hred_beta : DLALSteps
      (.appLin (.appLin (phaseBMStepDLAL p c d) (encodeDLALWord w)) cfg)
      (.appLin (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (clockToConfigFnDLAL Q (transBMStep p)) (2 * d + 3))
            (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
                (polyClockBaseDLAL c d) 2)
              (.appLin (raiseWordParaDLAL 0 2) (encodeDLALWord w)))))
        cfg) := by
    have hsub : substLin0 (encodeDLALWord w)
        (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (clockToConfigFnDLAL Q (transBMStep p)) (2 * d + 3))
            (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
                (polyClockBaseDLAL c d) 2)
              (.appLin (raiseWordParaDLAL 0 2) (.var 0))))) =
        .appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) (2 * d + 4))
          (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
              (clockToConfigFnDLAL Q (transBMStep p)) (2 * d + 3))
            (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
                (polyClockBaseDLAL c d) 2)
              (.appLin (raiseWordParaDLAL 0 2) (encodeDLALWord w)))) := by
      simp [substLin0, substLin, substLin_zero hcl_seq, substLin_zero hcl_lift2,
        substLin_zero hcl_lift1, substLin_zero hcl_raise]
    exact .single (.appLinL (hsub ▸ .step0 .betaLin))
  refine paraVal_back hred_beta ?_
  have hw_sc := (closed_scoped (encodeDLALWord_hasType w)).1
  have hnat_sc := (closed_scoped (encodeDLALNat_hasType (c * pow2iter d (w.length + 1)))).1
  have hr_w := raiseWordParaDLAL_red 0 2 w (.refl (encodeDLALWord w))
  rw [Nat.zero_add] at hr_w
  have hr_clk := liftParaFun_paraIter (polyClockBaseDLAL_hasType c d) hw_sc hnat_sc
    hr_w (polyClockBaseDLAL_red c d w).2
  rw [show 2 + (2 * d + 1) = 2 * d + 3 by omega] at hr_clk
  have hpara_clk : ParaVal (2 * d + 3)
      (fun u => DLALSteps u (encodeDLALNat (c * pow2iter d (w.length + 1))))
      (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
          (polyClockBaseDLAL c d) 2)
        (.appLin (raiseWordParaDLAL 0 2) (encodeDLALWord w))) :=
    paraVal_back hr_clk (paraVal_paraIterTerm hnat_sc (.refl _) (2 * d + 3))
  have hfn_p : ConfigFnParaSemDLAL (2 * d + 4) Q
      ((evalConfigStep (transBMStep p))^[c * pow2iter d (w.length + 1)])
      (.appLin (liftParaFun (NatDLAL 1) ((ConfigDLAL Q).lolli (ConfigDLAL Q)).para
          (clockToConfigFnDLAL Q (transBMStep p)) (2 * d + 3))
        (.appLin (liftParaFun WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))
            (polyClockBaseDLAL c d) 2)
          (.appLin (raiseWordParaDLAL 0 2) (encodeDLALWord w)))) := by
    have hev := liftParaFun_eval (clockToConfigFnDLAL_hasType Q (transBMStep p))
      (fun u hu_l hu_red =>
        paraVal_base (by simp [linScoped, hcl_clkfn, hu_l])
          (clockToConfigFnDLAL_spec (transBMStep p) hu_red))
      (2 * d + 3) hpara_clk
    rw [show 2 * d + 4 = (2 * d + 3) + 1 by omega]
    exact paraVal_flatten (2 * d + 3) 1 hev
  exact seqConfigParaDLAL_eval hfn_p hcfg

/-- Linear body term inside the outer `§` box of `bmProgramDLAL p c d`, consuming seven copies of
`WordDLAL` (`var 0`..`var 6`) to initialize, shift, write input, simulate `p`, sweep output, clear
left scratch cells, reverse `Out`, and extract `WordDLALAt (2 * d + 5)`. -/
def bmInnerBodyDLAL (p : BinaryMachine.Program) (c d : Nat) : DLALTerm :=
  let Q := max 2 p.length
  let sInit := DLALTerm.appLin (phaseInitDLAL Q c d) (.var 6)
  let sMR := DLALTerm.appLin (.appLin (phaseClockStepDLAL Q (c + 2) d (transMoveRight Q)) (.var 5)) sInit
  let sPI := DLALTerm.appLin (.appLin (phaseWordStepDLAL Q d
    (configTransDLAL Q (transPushInput Q false))
    (configTransDLAL Q (transPushInput Q true))) (.var 4)) sMR
  let sBM := DLALTerm.appLin (.appLin (phaseBMStepDLAL p c d) (.var 3)) sPI
  let sSS := DLALTerm.appLin
    (liftParaFun (ConfigDLAL Q) (ConfigDLAL Q) (configTransDLAL Q (transStartSweep Q)) (2 * d + 4)) sBM
  let sSW := DLALTerm.appLin
    (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transSweepOut p.length)) (.var 2)) sSS
  let sCL := DLALTerm.appLin
    (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transClearLeft Q)) (.var 1)) sSW
  let sRO := DLALTerm.appLin
    (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transRevOut Q)) (.var 0)) sCL
  DLALTerm.appLin (liftParaFun (ConfigDLAL Q) WordDLAL.para (extractWordConfigDLAL Q) (2 * d + 4)) sRO

/-- Splitting an all-`none` padding context on the left of `Δ`. -/
theorem ctxSplit_repNone_left (Δ : LinCtx) :
    CtxSplit (List.replicate Δ.length none) Δ Δ := by
  induction Δ with
  | nil => exact .nil
  | cons e Δ ih =>
      simp only [List.length_cons, List.replicate_succ]
      cases e with
      | none => exact .cons .none ih
      | some T => exact .cons (.right T) ih

/-- Apply a closed two-argument phase combinator to a variable at slot `k` and accumulator
consuming slots `k + 1 .. k + n + 1`. -/
theorem hasDLALType_applyVar (k n : Nat) (T C D : DLALType) {fn : DLALTerm}
    (hfn : HasDLALType [] [] fn (T.lolli (C.lolli D)))
    {arg : DLALTerm}
    (harg : HasDLALType [] (List.replicate (k + 1) none ++ List.replicate (n + 1) (some T)) arg C) :
    HasDLALType [] (List.replicate k none ++ List.replicate (n + 2) (some T))
      (.appLin (.appLin fn (.var k)) arg) D := by
  refine .appLin (ctxSplit_single_rest k n T) ?_ harg
  have hvar : HasDLALType [] (singleLinCtx k (n + 1) T) (.var k) T :=
    hasDLALType_var_single k (n + 1) T
  exact .appLin (ctxSplit_repNone_left _) (HasDLALType.weaken_empty hfn) hvar

/-- Linear typing of `bmInnerBodyDLAL p c d` under `Δ = List.replicate 7 (some WordDLAL)`. -/
theorem bmInnerBodyDLAL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasDLALType [] (List.replicate 7 (some WordDLAL)) (bmInnerBodyDLAL p c d)
      (WordDLALAt (2 * d + 5)) := by
  let Q := max 2 p.length
  let C := paraIter (2 * d + 4) (ConfigDLAL Q)
  have hvar6 : HasDLALType [] (List.replicate 6 none ++ List.replicate 1 (some WordDLAL))
      (.var 6) WordDLAL := by
    simpa [singleLinCtx] using hasDLALType_var_single 6 0 WordDLAL
  have hInit : HasDLALType [] (List.replicate 6 none ++ List.replicate 1 (some WordDLAL))
      (.appLin (phaseInitDLAL Q c d) (.var 6)) C :=
    .appLin (ctxSplit_repNone_left _) (HasDLALType.weaken_empty (phaseInitDLAL_hasType Q c d)) hvar6
  have hMR := hasDLALType_applyVar 5 0 WordDLAL C C
    (phaseClockStepDLAL_hasType Q (c + 2) d (transMoveRight Q)) hInit
  have hf0 : HasDLALType [] [] (configTransDLAL Q (transPushInput Q false))
      ((ConfigDLAL Q).lolli (ConfigDLAL Q)) :=
    configTransDLAL_hasType Q (transPushInput Q false)
  have hf1 : HasDLALType [] [] (configTransDLAL Q (transPushInput Q true))
      ((ConfigDLAL Q).lolli (ConfigDLAL Q)) :=
    configTransDLAL_hasType Q (transPushInput Q true)
  have hPI := hasDLALType_applyVar 4 1 WordDLAL C C (phaseWordStepDLAL_hasType hf0 hf1) hMR
  have hBM := hasDLALType_applyVar 3 2 WordDLAL C C (phaseBMStepDLAL_hasType p c d) hPI
  have hSS : HasDLALType [] (List.replicate 3 none ++ List.replicate 4 (some WordDLAL))
      (.appLin (liftParaFun (ConfigDLAL Q) (ConfigDLAL Q)
        (configTransDLAL Q (transStartSweep Q)) (2 * d + 4)) _) C :=
    .appLin (ctxSplit_repNone_left _)
      (HasDLALType.weaken_empty (liftParaFun_hasType (configTransDLAL_hasType Q (transStartSweep Q))
        (2 * d + 4))) hBM
  have hSW := hasDLALType_applyVar 2 3 WordDLAL C C
    (phaseClockStepDLAL_hasType Q (2 * c + 5) d (transSweepOut p.length)) hSS
  have hCL := hasDLALType_applyVar 1 4 WordDLAL C C
    (phaseClockStepDLAL_hasType Q (2 * c + 5) d (transClearLeft Q)) hSW
  have hRO := hasDLALType_applyVar 0 5 WordDLAL C C
    (phaseClockStepDLAL_hasType Q (2 * c + 5) d (transRevOut Q)) hCL
  have hExt : HasDLALType [] []
      (liftParaFun (ConfigDLAL Q) WordDLAL.para (extractWordConfigDLAL Q) (2 * d + 4))
      (C.lolli (WordDLALAt (2 * d + 5))) := by
    have hty := liftParaFun_hasType (extractWordConfigDLAL_hasType Q) (2 * d + 4)
    have hpeq : paraIter (2 * d + 4) WordDLAL.para = WordDLALAt (2 * d + 5) := by
      have hp := paraIter_add (2 * d + 4) 1 WordDLAL
      simpa [WordDLALAt, paraIter, show (2 * d + 4) + 1 = 2 * d + 5 by omega] using hp
    rwa [hpeq] at hty
  exact .appLin (ctxSplit_repNone_left _) (HasDLALType.weaken_empty hExt) hRO

/-- Closed compiled `DLAL` transducer for `BinaryMachine.Program` `p` clocked at degree `d`
and coefficient `c`, with type `WordDLAL ⇒ WordDLALAt (2 * d + 6)`. -/
def bmProgramDLAL (p : BinaryMachine.Program) (c d : Nat) : DLALTerm :=
  .lamImp WordDLAL (.para (List.replicate 7 (.inl 0)) (bmInnerBodyDLAL p c d))

/-- `bmProgramDLAL p c d` is closed and well-typed at `WordDLAL ⇒ WordDLALAt (2 * d + 6)`. -/
theorem bmProgramDLAL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasDLALType [] [] (bmProgramDLAL p c d) (WordDLAL.imp (WordDLALAt (2 * d + 6))) := by
  have hargs : HasDLALArgs [WordDLAL] [] (List.replicate 7 (.inl 0)) (List.replicate 7 WordDLAL) := by
    have hgen : ∀ m, HasDLALArgs [WordDLAL] [] (List.replicate m (.inl 0)) (List.replicate m WordDLAL) := by
      intro m
      induction m with
      | zero => exact .nil
      | succ m ih => exact .consImp rfl ih
    exact hgen 7
  have hbody := bmInnerBodyDLAL_hasType p c d
  have hpara : HasDLALType [WordDLAL] []
      (.para (List.replicate 7 (.inl 0)) (bmInnerBodyDLAL p c d))
      ((WordDLALAt (2 * d + 5)).para) :=
    .para hargs hbody
  have hty : (WordDLALAt (2 * d + 5)).para = WordDLALAt (2 * d + 6) := rfl
  rw [hty] at hpara
  exact .lamImp hpara

/-- Direct evaluation of `bmProgramDLAL p c d` applied to any `encodeDLALWord w` whose
execution satisfies `evalTransducer p w (c * (w.length + 1) ^ d) = some out`, reducing
strictly to `paraWordDLAL (2 * d + 6) out`. -/
theorem bmProgramDLAL_eval {p : BinaryMachine.Program} {c d : Nat} {w out : Word}
    (hev : evalTransducer p w (c * (w.length + 1) ^ d) = some out) :
    DLALSteps ((bmProgramDLAL p c d).appImp none (encodeDLALWord w))
      (paraWordDLAL (2 * d + 6) out) := by
  let Q := max 2 p.length
  let σ := (substImpPara 0 none (encodeDLALWord w) (List.replicate 7 (.inl 0))).2
  obtain ⟨hargs_nil, hσ⟩ := substImpPara_none_replicate_inl0 (encodeDLALWord w) 7
  have hcl_init := (closed_scoped (phaseInitDLAL_hasType Q c d)).1
  have hcl_mr := (closed_scoped (phaseClockStepDLAL_hasType Q (c + 2) d (transMoveRight Q))).1
  have hf0 : HasDLALType [] [] (configTransDLAL Q (transPushInput Q false))
      ((ConfigDLAL Q).lolli (ConfigDLAL Q)) :=
    configTransDLAL_hasType Q (transPushInput Q false)
  have hf1 : HasDLALType [] [] (configTransDLAL Q (transPushInput Q true))
      ((ConfigDLAL Q).lolli (ConfigDLAL Q)) :=
    configTransDLAL_hasType Q (transPushInput Q true)
  have hcl_pi := (closed_scoped (phaseWordStepDLAL_hasType (d := d) hf0 hf1)).1
  have hcl_bm := (closed_scoped (phaseBMStepDLAL_hasType p c d)).1
  have hcl_ss := (closed_scoped
    (liftParaFun_hasType (configTransDLAL_hasType Q (transStartSweep Q)) (2 * d + 4))).1
  have hcl_sw := (closed_scoped
    (phaseClockStepDLAL_hasType Q (2 * c + 5) d (transSweepOut p.length))).1
  have hcl_cl := (closed_scoped (phaseClockStepDLAL_hasType Q (2 * c + 5) d (transClearLeft Q))).1
  have hcl_ro := (closed_scoped (phaseClockStepDLAL_hasType Q (2 * c + 5) d (transRevOut Q))).1
  have hcl_ext := (closed_scoped (liftParaFun_hasType (extractWordConfigDLAL_hasType Q) (2 * d + 4))).1
  let wTerm := encodeDLALWord w
  let tInit := DLALTerm.appLin (phaseInitDLAL Q c d) wTerm
  let tMR := DLALTerm.appLin (.appLin (phaseClockStepDLAL Q (c + 2) d (transMoveRight Q)) wTerm) tInit
  let tPI := DLALTerm.appLin (.appLin (phaseWordStepDLAL Q d
    (configTransDLAL Q (transPushInput Q false))
    (configTransDLAL Q (transPushInput Q true))) wTerm) tMR
  let tBM := DLALTerm.appLin (.appLin (phaseBMStepDLAL p c d) wTerm) tPI
  let tSS := DLALTerm.appLin
    (liftParaFun (ConfigDLAL Q) (ConfigDLAL Q) (configTransDLAL Q (transStartSweep Q)) (2 * d + 4)) tBM
  let tSW := DLALTerm.appLin
    (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transSweepOut p.length)) wTerm) tSS
  let tCL := DLALTerm.appLin
    (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transClearLeft Q)) wTerm) tSW
  let tRO := DLALTerm.appLin
    (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transRevOut Q)) wTerm) tCL
  let bodyW :=
    DLALTerm.appLin (liftParaFun (ConfigDLAL Q) WordDLAL.para (extractWordConfigDLAL Q) (2 * d + 4)) tRO
  have hsub_body : substLin σ (bmInnerBodyDLAL p c d) = bodyW := by
    dsimp only [bmInnerBodyDLAL, bodyW, tRO, tCL, tSW, tSS, tBM, tPI, tMR, tInit]
    simp only [substLin]
    rw [substLin_zero hcl_ext, substLin_zero hcl_ro, substLin_zero hcl_cl,
      substLin_zero hcl_sw, substLin_zero hcl_ss, substLin_zero hcl_bm,
      substLin_zero hcl_pi, substLin_zero hcl_mr, substLin_zero hcl_init]
    have h0 : σ 0 = wTerm := hσ 0 (by omega)
    have h1 : σ 1 = wTerm := hσ 1 (by omega)
    have h2 : σ 2 = wTerm := hσ 2 (by omega)
    have h3 : σ 3 = wTerm := hσ 3 (by omega)
    have h4 : σ 4 = wTerm := hσ 4 (by omega)
    have h5 : σ 5 = wTerm := hσ 5 (by omega)
    have h6 : σ 6 = wTerm := hσ 6 (by omega)
    change DLALTerm.appLin (liftParaFun (ConfigDLAL Q) WordDLAL.para (extractWordConfigDLAL Q) (2 * d + 4))
      (DLALTerm.appLin (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transRevOut Q)) (σ 0))
        (DLALTerm.appLin (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transClearLeft Q)) (σ 1))
          (DLALTerm.appLin (.appLin (phaseClockStepDLAL Q (2 * c + 5) d (transSweepOut p.length)) (σ 2))
            (DLALTerm.appLin (liftParaFun (ConfigDLAL Q) (ConfigDLAL Q)
              (configTransDLAL Q (transStartSweep Q)) (2 * d + 4))
              (DLALTerm.appLin (.appLin (phaseBMStepDLAL p c d) (σ 3))
                (DLALTerm.appLin (.appLin (phaseWordStepDLAL Q d
                  (configTransDLAL Q (transPushInput Q false))
                  (configTransDLAL Q (transPushInput Q true))) (σ 4))
                  (DLALTerm.appLin (.appLin (phaseClockStepDLAL Q (c + 2) d (transMoveRight Q)) (σ 5))
                    (DLALTerm.appLin (phaseInitDLAL Q c d) (σ 6))))))))) = _
    rw [h0, h1, h2, h3, h4, h5, h6]
  have hred_beta : DLALSteps ((bmProgramDLAL p c d).appImp none wTerm) (.para [] bodyW) := by
    have hb : DLALStep ((bmProgramDLAL p c d).appImp none wTerm)
        (substImp0 none wTerm (.para (List.replicate 7 (.inl 0)) (bmInnerBodyDLAL p c d))) :=
      .step0 .betaImp
    have hsub : substImp0 none wTerm (.para (List.replicate 7 (.inl 0)) (bmInnerBodyDLAL p c d)) =
        .para [] bodyW := by
      change DLALTerm.para (substImpPara 0 none wTerm (List.replicate 7 (.inl 0))).1
          (substLin σ (bmInnerBodyDLAL p c d)) = .para [] bodyW
      rw [hargs_nil, hsub_body]
    exact hsub ▸ .single hb
  let U := pow2iter (d + 1) (w.length + 1)
  let y := pow2iter d (w.length + 1)
  obtain ⟨hy1, hy_n, hU_ineq⟩ := pow2iter_budget_ineqs c d w.length
  change 1 ≤ y at hy1
  change w.length + 1 ≤ y at hy_n
  change c * y + w.length + 2 ≤ (c + 2) * U at hU_ineq
  let P0 := (2 * c + 4) * U
  let M := (c + 2) * U
  let T := c * y
  have hP0_eq : P0 = M + M := by dsimp [P0, M]; ring
  have hbudget : c * (w.length + 1) ^ d ≤ T := (polyClockBaseDLAL_red c d w).1
  have hM_w : w.length ≤ M := by
    dsimp [M]; omega
  have hT_M_padL : T ≤ M - w.length := by
    dsimp [T, M]; omega
  have hT_M_padR : T + 1 ≤ M + (if w.isEmpty then 0 else 1) := by
    dsimp [T, M]
    cases w.isEmpty <;> omega
  have h_sInit : RepresentsConfigParaDLAL (2 * d + 4) Q
      (0, [], none, List.replicate P0 none, []) tInit :=
    phaseInitDLAL_eval Q c d w
  have h_sMR_raw := phaseClockStepDLAL_eval Q (c + 2) d (transMoveRight Q) w h_sInit
  have h_mr_state :
      (evalConfigStep (transMoveRight Q))^[M] (0, [], none, List.replicate P0 none, []) =
        (0, List.replicate M none, none, List.replicate M none, []) := by
    simpa [P0, M, hP0_eq] using iter_moveRight_blanks Q M M []
  have h_sMR : RepresentsConfigParaDLAL (2 * d + 4) Q
      (0, List.replicate M none, none, List.replicate M none, []) tMR := by
    have h_raw : RepresentsConfigParaDLAL (2 * d + 4) Q
        ((evalConfigStep (transMoveRight Q))^[M] (0, [], none, List.replicate P0 none, [])) tMR :=
      h_sMR_raw
    simpa [h_mr_state] using h_raw
  have h_sPI_raw := phaseWordStepDLAL_eval hf0 hf1
    (fun _ _ h => configTransDLAL_spec (transPushInput Q false) h)
    (fun _ _ h => configTransDLAL_spec (transPushInput Q true) h)
    w h_sMR
  have h_pi_state :
      List.foldr (fun b s => bif b then evalConfigStep (transPushInput Q true) s
        else evalConfigStep (transPushInput Q false) s)
        (0, List.replicate M none, none, List.replicate M none, []) w =
      (0, (BinaryMachine.initial w).2.1 ++ List.replicate (M - w.length) none,
        (BinaryMachine.initial w).2.2.1,
        (BinaryMachine.initial w).2.2.2 ++ List.replicate (M + if w.isEmpty then 0 else 1) none, []) := by
    rw [foldr_pushInput Q M w (List.replicate M none) hM_w]
    simp only [BinaryMachine.initial, List.nil_append]
    cases h_empty : w.isEmpty with
    | true => simp
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show M + 1 = 1 + M by omega, List.replicate_add]
        simp
  have h_sPI : RepresentsConfigParaDLAL (2 * d + 4) Q
      (0, (BinaryMachine.initial w).2.1 ++ List.replicate (M - w.length) none,
        (BinaryMachine.initial w).2.2.1,
        (BinaryMachine.initial w).2.2.2 ++ List.replicate (M + if w.isEmpty then 0 else 1) none, [])
      tPI := by
    rw [h_pi_state] at h_sPI_raw
    exact h_sPI_raw
  have h_sBM_raw := phaseBMStepDLAL_eval p c d w h_sPI
  obtain ⟨final, L', R', padR', hpadR'_pos, hhalt, hR'_eq, hbm_state⟩ :=
    iter_transBMStep_halted hev hbudget hT_M_padL hT_M_padR
  have h_sum_pi :
      ((BinaryMachine.initial w).2.1 ++ List.replicate (M - w.length) none).length +
        ((BinaryMachine.initial w).2.2.2 ++ List.replicate (M + if w.isEmpty then 0 else 1) none).length =
      P0 := by
    rw [hP0_eq]
    simp only [List.length_append, List.length_replicate, BinaryMachine.initial, List.length_nil,
      List.length_tail, List.length_map, Nat.zero_add]
    cases w with
    | nil => simp
    | cons _ _ =>
        simp only [List.length_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        simp only [List.length_cons] at hM_w
        omega
  have h_sum_bm : L'.length + R'.length ≤ P0 := by
    have hsum := iter_evalConfigStep_sum_len_le (transBMStep p) T
      (0, (BinaryMachine.initial w).2.1 ++ List.replicate (M - w.length) none,
        (BinaryMachine.initial w).2.2.1,
        (BinaryMachine.initial w).2.2.2 ++ List.replicate (M + if w.isEmpty then 0 else 1) none, [])
    rw [hbm_state] at hsum
    dsimp only at hsum
    omega
  have h_sBM : RepresentsConfigParaDLAL (2 * d + 4) Q
      (final.1, L', final.2.2.1, R', []) tBM := by
    change RepresentsConfigParaDLAL (2 * d + 4) Q
      ((evalConfigStep (transBMStep p))^[T] _) tBM at h_sBM_raw
    rw [hbm_state] at h_sBM_raw
    exact h_sBM_raw
  have h_sSS_raw := liftParaFun_configTransDLAL (transStartSweep Q) h_sBM
  have h_ss_state : evalConfigStep (transStartSweep Q) (final.1, L', final.2.2.1, R', []) =
      (0, L', final.2.2.1, R', []) := rfl
  have h_sSS : RepresentsConfigParaDLAL (2 * d + 4) Q (0, L', final.2.2.1, R', []) tSS := by
    rw [h_ss_state] at h_sSS_raw
    exact h_sSS_raw
  have h_none_mem : none ∈ final.2.2.1 :: R' := by
    rw [hR'_eq]
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    have hrep : (none : BinaryMachine.Symbol) ∈ List.replicate padR' none :=
      List.mem_replicate.mpr ⟨by omega, rfl⟩
    exact hrep
  have h_tapeWord_eq : readTapePrefix (final.2.2.1 :: R') = out := by
    rw [hR'_eq]
    have ht1 : readTapePrefix (final.2.2.1 :: (final.2.2.2 ++ List.replicate padR' none)) =
        tapeWord final.2 := by
      simp only [tapeWord, ← List.cons_append]
      exact readTapePrefix_append_blanks (final.2.2.1 :: final.2.2.2) padR'
    rw [ht1]
    simp only [haltWordOutput] at hhalt
    split at hhalt
    · exact Option.some.inj hhalt
    · simp at hhalt
  let SW := (2 * c + 5) * U
  have hU_ge1 : 1 ≤ U := by
    dsimp [U]
    exact Nat.le_trans (by omega) (id_le_pow2iter (d + 1) (w.length + 1))
  have hSW_len : (final.2.2.1 :: R').length ≤ SW := by
    simp only [List.length_cons]
    dsimp [SW, P0] at h_sum_bm ⊢
    nlinarith
  have h_sSW_raw := phaseClockStepDLAL_eval Q (2 * c + 5) d (transSweepOut p.length) w h_sSS
  obtain ⟨nZero, hsw_state⟩ := iter_sweepOut_spec p.length SW L' final.2.2.1 R' h_none_mem hSW_len
  rw [h_tapeWord_eq] at hsw_state
  have h_sSW : RepresentsConfigParaDLAL (2 * d + 4) Q
      (1, L', none, [], List.replicate nZero none ++ out.reverse.map some) tSW := by
    change RepresentsConfigParaDLAL (2 * d + 4) Q
      ((evalConfigStep (transSweepOut p.length))^[SW] (0, L', final.2.2.1, R', [])) tSW at h_sSW_raw
    rw [hsw_state] at h_sSW_raw
    exact h_sSW_raw
  have h_sCL_raw := phaseClockStepDLAL_eval Q (2 * c + 5) d (transClearLeft Q) w h_sSW
  have hSW_ge1 : 1 ≤ SW := by
    dsimp [SW]
    nlinarith
  have hSW_L' : L'.length ≤ SW := by
    dsimp [SW, P0] at h_sum_bm ⊢
    nlinarith
  obtain ⟨nCL, hcl_state⟩ := iter_clearLeft_spec Q SW L' []
    (List.replicate nZero none ++ out.reverse.map some) hSW_ge1 hSW_L'
  have h_sCL : RepresentsConfigParaDLAL (2 * d + 4) Q
      (0, [], none, List.replicate nCL none, List.replicate nZero none ++ out.reverse.map some) tCL := by
    change RepresentsConfigParaDLAL (2 * d + 4) Q
      ((evalConfigStep (transClearLeft Q))^[SW]
        (1, L', none, [], List.replicate nZero none ++ out.reverse.map some)) tCL at h_sCL_raw
    rw [hcl_state] at h_sCL_raw
    simp only [List.append_nil] at h_sCL_raw
    exact h_sCL_raw
  have h_sRO_raw := phaseClockStepDLAL_eval Q (2 * c + 5) d (transRevOut Q) w h_sCL
  have h_out_len : (List.replicate nZero (none : BinaryMachine.Symbol) ++ out.reverse.map some).length ≤
      SW := by
    have hlen_sw : nZero + out.length ≤ SW := by
      have : ∀ (k : Nat) (st : ConfigState),
          ((evalConfigStep (transSweepOut p.length))^[k] st).2.2.2.2.length ≤
            st.2.2.2.2.length + k := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
            intro st
            rw [Function.iterate_succ_apply]
            have h1 : (evalConfigStep (transSweepOut p.length) st).2.2.2.2.length ≤
                st.2.2.2.2.length + 1 := by
              rcases st with ⟨q, Ls, hs, Rs, Outs⟩
              dsimp [evalConfigStep]
              cases transSweepOut p.length q hs <;> cases Ls <;> cases Rs <;> cases Outs <;>
                simp [evalConfigAction] <;> omega
            exact le_trans (ihk _) (by omega)
      have h0 := this SW (0, L', final.2.2.1, R', [])
      rw [hsw_state] at h0
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_reverse,
        List.length_nil, Nat.zero_add] at h0
      exact h0
    simp only [List.length_append, List.length_replicate, List.length_map, List.length_reverse]
    exact hlen_sw
  have hro_state := iter_revOut_spec Q SW (List.replicate nCL none)
    (List.replicate nZero none ++ out.reverse.map some) h_out_len
  have h_sRO : RepresentsConfigParaDLAL (2 * d + 4) Q
      (0, (List.replicate nZero none ++ out.reverse.map some).reverse, none,
        List.replicate nCL none, []) tRO := by
    have h_raw : RepresentsConfigParaDLAL (2 * d + 4) Q
        ((evalConfigStep (transRevOut Q))^[SW]
          (0, [], none, List.replicate nCL none, List.replicate nZero none ++ out.reverse.map some)) tRO :=
      h_sRO_raw
    rw [hro_state] at h_raw
    exact h_raw
  have hext := extractWordConfigDLAL_para_red h_sRO
  have hbits : extractConfigBits
      (0, (List.replicate nZero none ++ out.reverse.map some).reverse, none,
        List.replicate nCL none, []) = out := by
    simpa using extractConfigBits_final out nZero nCL [] rfl
  rw [hbits] at hext
  have hinner : DLALSteps bodyW (paraWordDLAL (2 * d + 5) out) := by
    simpa [bodyW, show (2 * d + 4) + 1 = 2 * d + 5 by omega] using hext
  have hpara_steps : ∀ {a b : DLALTerm}, DLALSteps a b → DLALSteps (.para [] a) (.para [] b) := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | head hs _ ih => exact .head (.paraBody hs) ih
  have heq_out : DLALTerm.para [] (paraWordDLAL (2 * d + 5) out) = paraWordDLAL (2 * d + 6) out := by
    dsimp only [paraWordDLAL]
    rw [show (2 * d + 6 : Nat) = (2 * d + 5) + 1 by omega]
    conv_rhs => rw [paraIterTerm.eq_def]
  exact hred_beta.trans (heq_out ▸ hpara_steps hinner)

/-- Every polynomial-time `BinaryMachine` transducer function is `DLAL`-computable. -/
theorem bm_polytime_implies_dlal_computable (F : Word → Word) (hF : BMPolyTimeFn F) :
    InDLALComputable F := by
  rcases hF with ⟨⟨p, c, d, hspec⟩⟩
  refine ⟨2 * d + 6, bmProgramDLAL p c d, bmProgramDLAL_hasType p c d, fun w => ?_⟩
  exact ⟨paraWordDLAL (2 * d + 6) (F w), bmProgramDLAL_eval (hspec w),
    isDLALNormal_paraWordDLAL (2 * d + 6) (F w), decodeDLALWord_paraWordDLAL (2 * d + 6) (F w)⟩

/-- **Baillot–Terui Characterization of `FP` in Dual Light Affine Logic (`DLAL`):**
a binary word function is `DLAL`-computable iff it is computed by a polynomial-time clocked
`BinaryMachine` transducer. -/
theorem dlal_iff_bm_polytime (F : Word → Word) :
    InDLALComputable F ↔ BMPolyTimeFn F :=
  ⟨dlal_computable_implies_bm_polytime F, bm_polytime_implies_dlal_computable F⟩

/-- **Unified Baillot–Terui `DLAL` / `FP` Synthesis:**
packages bidirectional `FP` characterization together with explicit typed `bmProgramDLAL`
compilation and normal-form evaluation to `paraWordDLAL`. -/
theorem dlal_fp_synthesis :
    (∀ F : Word → Word, InDLALComputable F ↔ BMPolyTimeFn F) ∧
    (∀ F : Word → Word, BMPolyTimeFn F →
      ∃ p c d,
        HasDLALType [] [] (bmProgramDLAL p c d) (WordDLAL.imp (WordDLALAt (2 * d + 6))) ∧
        ∀ w,
          DLALSteps ((bmProgramDLAL p c d).appImp none (encodeDLALWord w))
            (paraWordDLAL (2 * d + 6) (F w)) ∧
          IsDLALNormal (paraWordDLAL (2 * d + 6) (F w)) ∧
          decodeDLALWord (paraWordDLAL (2 * d + 6) (F w)) = F w) := by
  refine ⟨dlal_iff_bm_polytime, fun F hF => ?_⟩
  rcases hF with ⟨⟨p, c, d, hspec⟩⟩
  exact ⟨p, c, d, bmProgramDLAL_hasType p c d, fun w =>
    ⟨bmProgramDLAL_eval (hspec w), isDLALNormal_paraWordDLAL (2 * d + 6) (F w),
      decodeDLALWord_paraWordDLAL (2 * d + 6) (F w)⟩⟩

end PNP.DualLightAffineLogic
