/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.Imm87FixedPointAndTCLogicCore
import PNP.Imm87DataComplexityUpperBoundsCore

/-!
# Immerman (1987) Logspace Data-Complexity Upper Bounds (`FO(DTC) ⊆ L`, `FO(TC) ⊆ NL`)

This module proves the logspace data-complexity upper bounds of Neil Immerman (1987),
*"Languages That Capture Complexity Classes"*, *SIAM Journal on Computing* **16**(4):760–778
(`doi:10.1137/0216051`), over the concrete multi-tape `DTM`/`NTM` library of
`PNP.Imm87DataComplexityUpperBoundsCore`:

1. **`imm87_fodtc_subset_L : InFODTC L → InL L` (Section 1):**
   Deterministic `O(log n)`-space compilation of `FO(DTC)` via unique-successor pointer following
   with a `k`-tuple step counter capped at `n^k`.
2. **`imm87_fotc_subset_NL : InFOTC L → InNL L` (Section 2):**
   Two-sided nondeterministic `O(log n)`-space compilation of `FO(TC)` via Immerman–Szelepcsényi
   inductive counting over `(k + 1)`-tuple reachability counts (valid for `n ≥ 2`, with `n ≤ 1`
   handled by `ntmGuardSmall`).

The polynomial-time (`FO(LFP) ⊆ P`) and polynomial-space (`FO(PFP) ⊆ PSPACE`) upper bounds,
together with all four machine-to-logic capture theorems, live in
`PNP.Imm87DescriptiveCaptureTheoremsCore`.
-/

namespace PNP.Imm87DataComplexityUpperBoundsTheorems

open PNP.Imm87FixedPointAndTCLogicCore
open PNP.Imm87DataComplexityUpperBoundsCore

/-- Explicit `FinStates` constructor for `dtmIte`/`ntmIte` avoiding exponential TC search. -/
@[instance_reducible] def finIte {QC QT QE : Type} (hC : FinStates QC) (hT : FinStates QT)
    (hE : FinStates QE) : FinStates (QC ⊕ (QT ⊕ QE)) :=
  letI := hC; letI := hT; letI := hE; inferInstance

/-- Explicit `FinStates` constructor for `dtmSeq`/`ntmSeq`. -/
@[instance_reducible] def finSeq {Q₁ Q₂ : Type} (h₁ : FinStates Q₁) (h₂ : FinStates Q₂) :
    FinStates (Q₁ ⊕ (Q₂ ⊕ Q₂)) :=
  finIte h₁ h₂ h₂

/-- Explicit `FinStates` constructor for `dtmNeg`/`ntmNeg`. -/
@[instance_reducible] def finNeg {Q : Type} (h : FinStates Q) : FinStates (Q ⊕ (Unit ⊕ Unit)) :=
  finIte h (inferInstance : FinStates Unit) (inferInstance : FinStates Unit)

/-- Explicit `FinStates` constructor for `dtmWhile`/`ntmWhile`. -/
@[instance_reducible] def finWhile {QC QB : Type} (hC : FinStates QC) (hB : FinStates QB) :
    FinStates (QC ⊕ QB) :=
  letI := hC; letI := hB; inferInstance

/-- Explicit `FinStates` constructor for `dtmSaveOut`/`ntmSaveOut`. -/
@[instance_reducible] def finSaveOut {QM QC : Type} (hM : FinStates QM) (hC : FinStates QC) :
    FinStates (QM ⊕ ((QC ⊕ (Unit ⊕ Unit)) ⊕ (QC ⊕ (Unit ⊕ Unit)))) :=
  finIte hM (finSeq hC (inferInstance : FinStates Unit)) (finSeq hC (inferInstance : FinStates Unit))

/-- Explicit `FinStates` witness for `dtmGuardEmpty`. -/
@[instance_reducible] def finGuardEmpty {Q : Type} (h : FinStates Q) :=
  finSeq (inferInstance : FinStates Bool)
    (finIte (inferInstance : FinStates Unit)
      (finSeq (inferInstance : FinStates Unit) h) (inferInstance : FinStates Unit))

/-- Explicit `FinStates` witness for `ntmGuardSmall`. -/
@[instance_reducible] def finGuardSmall {Q : Type} (h : FinStates Q) :=
  let b := finSeq (inferInstance : FinStates Bool)
    (finIte (inferInstance : FinStates Unit)
      (finSeq (inferInstance : FinStates Unit) h) (inferInstance : FinStates Unit))
  finSeq (inferInstance : FinStates Bool)
    (finIte (inferInstance : FinStates Unit)
      (finIte (inferInstance : FinStates Unit) b b) (inferInstance : FinStates Unit))

/-- Explicit `FinStates` witness for `dtmTupleFind`. -/
@[instance_reducible] def finTupleFind {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (hM : FinStates Q) :=
  finSeq (dtmTupleZero nT ts).2.1
    (finSeq
      (finWhile (finIte hM (inferInstance : FinStates Unit) (finNeg (dtmTupleInc nT ts).2.1))
        (inferInstance : FinStates Unit))
      hM)

/-- Explicit `FinStates` witness for `dtmTupleExists`. -/
@[instance_reducible] def finTupleExists {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (hM : FinStates Q) :=
  finSaveOut (finTupleFind nT ts hM) (dtmTupleErase ts).2.1

/-- Explicit `FinStates` witness for `dtmComputeLen`. -/
@[instance_reducible] def finComputeLen :=
  finSeq (inferInstance : FinStates Bool)
    (finSeq (finWhile (inferInstance : FinStates Unit)
      (finSeq (inferInstance : FinStates (Option (Bool × Bool))) (inferInstance : FinStates Bool)))
      (inferInstance : FinStates Unit))

/-- Explicit `FinStates` witness for `dtmReadInputBit`. -/
@[instance_reducible] def finReadInputBit :=
  finSeq (inferInstance : FinStates (Option (Bool × Unit)))
    (finSeq (inferInstance : FinStates Bool)
      (finSeq (finWhile (finNeg (inferInstance : FinStates (Option (Bool × Bool))))
        (finSeq (inferInstance : FinStates (Option (Bool × Bool))) (inferInstance : FinStates Bool)))
        (finSaveOut (inferInstance : FinStates Unit)
          (finSeq (inferInstance : FinStates Unit) (inferInstance : FinStates (Option Bool))))))

private theorem update_self_of_restrict {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂} {s₂ : TMState t₂} :
    s₂.update f (s₂.restrict f) = s₂ := by
  ext
  · rfl
  · next j =>
    simp only [TMState.update]
    cases h : (List.finRange t₁).find? (fun i => decide (f i = j)) with
    | none => rfl
    | some i =>
      have hi : f i = j := of_decide_eq_true (List.find?_some (p := fun a => decide (f a = j)) h)
      simp [TMState.restrict, hi]
  · next j p =>
    simp only [TMState.update]
    cases h : (List.finRange t₁).find? (fun i => decide (f i = j)) with
    | none => rfl
    | some i =>
      have hi : f i = j := of_decide_eq_true (List.find?_some (p := fun a => decide (f a = j)) h)
      simp [TMState.restrict, hi]

private theorem dtmRuns_liftTape_keep {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : DTM Q t₁} {w : List Bool} {S k : Nat}
    {s₂ : TMState t₂} {b : Bool} (hS : ∀ j, s₂.workHead j ≤ S)
    (hM : dtmRuns M w S k (s₂.restrict f) (s₂.restrict f) b) :
    dtmRuns (dtmLiftTape f M) w S k s₂ s₂ b := by
  have hL := dtmRuns_liftTape (f := f) (s₂ := s₂) hf hS hM
  rwa [update_self_of_restrict] at hL

private theorem ntmComputes_liftTape_keep {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : NTM Q t₁} {w : List Bool} {S : Nat}
    {s₂ : TMState t₂} {b : Bool} (hS : ∀ j, s₂.workHead j ≤ S)
    (hM : ntmComputes M w S (s₂.restrict f) (s₂.restrict f) b) :
    ntmComputes (ntmLiftTape f M) w S s₂ s₂ b := by
  have hL := ntmComputes_liftTape (f := f) (s₂ := s₂) hf hS hM
  rwa [update_self_of_restrict] at hL

/-! ## Section 1: `FO(DTC) ⊆ L` -/

/-- Scratch-tape count required by `compileFODTC φ`. -/
@[reducible] def fodtcExtra : ∀ {m : Nat}, FODTCForm m → Nat
  | _, .tt => 0
  | _, .ff => 0
  | _, .input _ => 1
  | _, .eq _ _ => 0
  | _, .lt _ _ => 0
  | _, .not φ => fodtcExtra φ
  | _, .and φ ψ => max (fodtcExtra φ) (fodtcExtra ψ)
  | _, .or φ ψ => max (fodtcExtra φ) (fodtcExtra ψ)
  | _, .ex φ => 1 + fodtcExtra φ
  | _, .all φ => 1 + fodtcExtra φ
  | _, .dtc k φ _ _ => 5 * k + fodtcExtra φ

/-- Canonical state invariant for `compileFODTC φ` (`n` on tape `0`, `env` on `1..m`, `blankTape` on
`1+m..`, all heads at `0`). -/
def FODTCInv {n m extra : Nat} (s : TMState (1 + m + extra)) (W : Nat) (env : Fin m → Fin n) :
    Prop :=
  s.inHead = 0 ∧ (∀ r, s.workHead r = 0) ∧
  s.workTape ⟨0, by omega⟩ = valTape W n ∧
  (∀ i : Fin m, s.workTape ⟨1 + i.val, by omega⟩ = valTape W (env i).val) ∧
  (∀ j : Fin extra, s.workTape ⟨1 + m + j.val, by omega⟩ = blankTape)

/-- `FO(DTC)` deterministic logspace compiler. -/
def compileFODTC : ∀ {m : Nat} (φ : FODTCForm m),
    Σ Q : Type, FinStates Q × DTM Q (1 + m + fodtcExtra φ)
  | m, .tt => ⟨Unit, inferInstance, dtmConst (1 + m + 0) true⟩
  | m, .ff => ⟨Unit, inferInstance, dtmConst (1 + m + 0) false⟩
  | m, .input x =>
    ⟨_, finReadInputBit,
      dtmLift2 (t := 1 + m + 1) ⟨1 + x.val, by omega⟩ ⟨1 + m, by omega⟩ dtmReadInputBit⟩
  | m, .eq x y =>
    if x = y then ⟨Unit, inferInstance, dtmConst (1 + m + 0) true⟩
    else ⟨_, inferInstance,
      dtmLift2 (t := 1 + m + 0) ⟨1 + x.val, by omega⟩ ⟨1 + y.val, by omega⟩ dtmEq⟩
  | m, .lt x y =>
    if x = y then ⟨Unit, inferInstance, dtmConst (1 + m + 0) false⟩
    else ⟨_, inferInstance,
      dtmLift2 (t := 1 + m + 0) ⟨1 + x.val, by omega⟩ ⟨1 + y.val, by omega⟩ dtmLt⟩
  | _, .not φ =>
    let ⟨_, hQ, M⟩ := compileFODTC φ; ⟨_, finNeg hQ, dtmNeg M⟩
  | m, .and φ ψ =>
    let ⟨_, hQ1, M1⟩ := compileFODTC φ; let ⟨_, hQ2, M2⟩ := compileFODTC ψ
    ⟨_, finIte hQ1 hQ2 inferInstance, dtmIte (dtmWiden (by simp [fodtcExtra]; omega) M1)
      (dtmWiden (by simp [fodtcExtra]; omega) M2) (dtmConst _ false)⟩
  | m, .or φ ψ =>
    let ⟨_, hQ1, M1⟩ := compileFODTC φ; let ⟨_, hQ2, M2⟩ := compileFODTC ψ
    ⟨_, finIte hQ1 inferInstance hQ2, dtmIte (dtmWiden (by simp [fodtcExtra]; omega) M1)
      (dtmConst _ true) (dtmWiden (by simp [fodtcExtra]; omega) M2)⟩
  | m, .ex φ =>
    let ⟨_, hQ, M⟩ := compileFODTC φ
    let tTot := 1 + m + (1 + fodtcExtra φ)
    let M' := dtmLiftTape (t₂ := tTot)
      (fun i : Fin (1 + (m + 1) + fodtcExtra φ) => ⟨i.val, by omega⟩) M
    ⟨_, finTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩) hQ,
      dtmTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩) M'⟩
  | m, .all φ =>
    let ⟨_, hQ, M⟩ := compileFODTC φ
    let tTot := 1 + m + (1 + fodtcExtra φ)
    let M' := dtmLiftTape (t₂ := tTot)
      (fun i : Fin (1 + (m + 1) + fodtcExtra φ) => ⟨i.val, by omega⟩) M
    ⟨_, finNeg (finTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩)
          (finNeg hQ)),
      dtmNeg (dtmTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩)
        (dtmNeg M'))⟩
  | m, .dtc k φ sArg tArg =>
    let tTot := 1 + m + (5 * k + fodtcExtra φ)
    let ⟨_, hQ, Mφ⟩ := compileFODTC φ
    let nT : Fin tTot := ⟨0, by omega⟩
    let curT : Fin k → Fin tTot := fun i => ⟨1 + m + i.val, by omega⟩
    let candT : Fin k → Fin tTot := fun i => ⟨1 + m + k + i.val, by omega⟩
    let wT : Fin k → Fin tTot := fun i => ⟨1 + m + 2 * k + i.val, by omega⟩
    let tgtT : Fin k → Fin tTot := fun i => ⟨1 + m + 3 * k + i.val, by omega⟩
    let cntT : Fin k → Fin tTot := fun i => ⟨1 + m + 4 * k + i.val, by omega⟩
    let fCand : Fin (1 + (m + k + k) + fodtcExtra φ) → Fin tTot := fun i =>
      if h1 : i.val < 1 + m + k + k then ⟨i.val, by omega⟩
      else ⟨1 + m + 5 * k + (i.val - (1 + m + k + k)), by omega⟩
    let fW : Fin (1 + (m + k + k) + fodtcExtra φ) → Fin tTot := fun i =>
      if h1 : i.val < 1 + m + k then ⟨i.val, by omega⟩
      else if h2 : i.val < 1 + m + k + k then ⟨1 + m + 2 * k + (i.val - (1 + m + k)), by omega⟩
      else ⟨1 + m + 5 * k + (i.val - (1 + m + k + k)), by omega⟩
    let M_badW :=
      dtmIte (dtmLiftTape fW Mφ) (dtmNeg (dtmTupleEq wT candT).2.2) (dtmConst tTot false)
    let h_badW := finIte hQ (finNeg (dtmTupleEq wT candT).2.1) inferInstance
    let M_det :=
      dtmIte (dtmLiftTape fCand Mφ) (dtmNeg (dtmTupleExists nT wT M_badW)) (dtmConst tTot false)
    let h_det := finIte hQ (finNeg (finTupleExists nT wT h_badW)) inferInstance
    let M_stepCond := dtmIte (dtmTupleEq curT tgtT).2.2 (dtmConst tTot false)
      (dtmIte (dtmTupleFind nT candT M_det)
        (dtmIte (dtmTupleInc nT cntT).2.2 (dtmSeq (dtmTupleErase candT).2.2 (dtmConst tTot false))
          (dtmConst tTot true))
        (dtmSeq (dtmTupleErase candT).2.2 (dtmConst tTot false)))
    let h_stepCond := finIte (dtmTupleEq curT tgtT).2.1 inferInstance
      (finIte (finTupleFind nT candT h_det)
        (finIte (dtmTupleInc nT cntT).2.1 (finSeq (dtmTupleErase candT).2.1 inferInstance)
          inferInstance)
        (finSeq (dtmTupleErase candT).2.1 inferInstance))
    let M_stepBody := dtmSeq (dtmTupleCopy candT curT).2.2 (dtmTupleErase candT).2.2
    let h_stepBody := finSeq (dtmTupleCopy candT curT).2.1 (dtmTupleErase candT).2.1
    let M_init := dtmSeq (dtmTupleCopy (fun i => ⟨1 + (sArg i).val, by omega⟩) curT).2.2
      (dtmSeq (dtmTupleCopy (fun i => ⟨1 + (tArg i).val, by omega⟩) tgtT).2.2
        (dtmTupleZero nT cntT).2.2)
    let h_init := finSeq (dtmTupleCopy (fun i => ⟨1 + (sArg i).val, by omega⟩) curT).2.1
      (finSeq (dtmTupleCopy (fun i => ⟨1 + (tArg i).val, by omega⟩) tgtT).2.1
        (dtmTupleZero nT cntT).2.1)
    let M_clean := dtmSeq (dtmTupleErase curT).2.2
      (dtmSeq (dtmTupleErase tgtT).2.2 (dtmTupleErase cntT).2.2)
    let h_clean := finSeq (dtmTupleErase curT).2.1
      (finSeq (dtmTupleErase tgtT).2.1 (dtmTupleErase cntT).2.1)
    ⟨_, finSeq h_init (finSeq (finWhile h_stepCond h_stepBody)
          (finSaveOut (dtmTupleEq curT tgtT).2.1 h_clean)),
      dtmSeq M_init
        (dtmSeq (dtmWhile M_stepCond M_stepBody) (dtmSaveOut (dtmTupleEq curT tgtT).2.2 M_clean))⟩

private theorem reach_short {n k : Nat} (E : Tuple n k → Tuple n k → Prop) (s t : Tuple n k) :
    Reach E s t ↔ ∃ d < n ^ k, ExactPath E d s t := by
  constructor
  · intro hr
    have hEx : ∃ d, ExactPath E d s t := by
      induction hr with
      | refl _ => exact ⟨0, rfl⟩
      | step h _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 1, _, h, hd⟩
    obtain ⟨d0, hd0⟩ := hEx
    induction d0 using Nat.strongRecOn with
    | ind d0 ih =>
      by_cases hlt : d0 < n ^ k
      · exact ⟨d0, hlt, hd0⟩
      · have hverts : ∀ (d : Nat) (x y : Tuple n k), ExactPath E d x y →
            ∃ f : Nat → Tuple n k, f 0 = x ∧ f d = y ∧ ∀ i < d, E (f i) (f (i + 1)) := by
          intro d; induction d with
          | zero => intro x y h; exact ⟨fun _ => x, rfl, h, fun _ hi => by omega⟩
          | succ d ihd =>
            intro x y ⟨z, hxz, hzy⟩; obtain ⟨f, hf0, hfd, hst⟩ := ihd z y hzy
            refine ⟨fun i => match i with | 0 => x | i + 1 => f i, rfl, hfd, fun i hi => ?_⟩
            cases i with | zero => simpa [hf0] using hxz | succ i' => exact hst i' (by omega)
        have hofv : ∀ (f : Nat → Tuple n k) (a b : Nat), a ≤ b →
            (∀ i, a ≤ i → i < b → E (f i) (f (i + 1))) → ExactPath E (b - a) (f a) (f b) := by
          intro f a b hle' hst; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle'
          rw [Nat.add_sub_cancel_left]; clear hle'
          induction d generalizing a with
          | zero => rfl
          | succ d ihd =>
            have h2 := ihd (a + 1) (fun i hi1 hi2 => hst i (by omega) (by omega))
            rw [show a + 1 + d = a + (d + 1) by omega] at h2
            exact ⟨f (a + 1), hst a (Nat.le_refl a) (by omega), h2⟩
        have htr : ∀ {d₁ d₂ : Nat} {x y z : Tuple n k},
            ExactPath E d₁ x y → ExactPath E d₂ y z → ExactPath E (d₁ + d₂) x z := by
          intro d₁; induction d₁ with
          | zero => intro _ _ _ _ h1 h2; rw [Nat.zero_add]; exact h1 ▸ h2
          | succ d₁ ih1 =>
            intro _ _ _ _ ⟨w, hxw, hwy⟩ hyz; rw [Nat.succ_add]; exact ⟨w, hxw, ih1 hwy hyz⟩
        obtain ⟨f, hf0, hfd, hst⟩ := hverts d0 s t hd0
        obtain ⟨i, j, hij, hj, heq⟩ := nat_pigeonhole (M := n ^ k) (N := d0 + 1)
          (fun m => lexIdx (f m)) (fun m _ => lexIdx_lt (f m)) (by omega)
        have hp1 := hofv f 0 i (Nat.zero_le i) (fun m _ hm => hst m (by omega))
        have hp2 := hofv f j d0 (by omega) (fun m _ hm => hst m hm)
        rw [hf0, Nat.sub_zero] at hp1; rw [← lexIdx_injective heq, hfd] at hp2
        exact ih (i + (d0 - j)) (by omega) (htr hp1 hp2)
  · rintro ⟨d, hlt, hp⟩
    clear hlt
    induction d generalizing s with
    | zero => exact hp ▸ Reach.refl _
    | succ d ih => obtain ⟨z, hsz, hzt⟩ := hp; exact Reach.step hsz (ih z hzt)

private theorem fodtcInv_snoc {n m ex W : Nat} {env : Fin m → Fin n}
    {s : TMState (1 + m + (1 + ex))} (hI : FODTCInv s W env) (u : Tuple n 1) :
    let f : Fin (1 + (m + 1) + ex) → Fin (1 + m + (1 + ex)) := fun i => ⟨i.val, by omega⟩
    let ts : Fin 1 → Fin (1 + m + (1 + ex)) := fun _ => ⟨1 + m, by omega⟩
    FODTCInv ((setTuple s W ts u).restrict f) W (snocEnv env (u 0)) := by
  intro f ts; refine ⟨hI.1, fun _ => hI.2.1 _, ?_, ?_, ?_⟩
  · simp only [TMState.restrict]
    rw [setTuple_other _ _ _ (fun _ h => by simp [f, ts, Fin.ext_iff] at h; omega)]; exact hI.2.2.1
  · intro i; by_cases hi : i.val < m
    · rw [show snocEnv env (u 0) i = env ⟨i.val, hi⟩ by unfold snocEnv; simp [hi]]
      simp only [TMState.restrict]
      rw [setTuple_other _ _ _ (fun _ h => by simp [f, ts, Fin.ext_iff] at h; omega)]
      exact hI.2.2.2.1 ⟨i.val, hi⟩
    · have heq : i.val = m := by have := i.isLt; omega
      rw [show snocEnv env (u 0) i = u 0 by unfold snocEnv; simp [hi]]
      simp only [TMState.restrict,
        show f ⟨1 + i.val, by omega⟩ = ts 0 from Fin.ext (by simp [f, ts, heq])]
      exact setTuple_at (fin1_inj _) s W u 0
  · intro j; simp only [TMState.restrict]
    rw [setTuple_other _ _ _ (fun _ h => by simp [f, ts, Fin.ext_iff] at h; omega),
      show f ⟨1 + (m + 1) + j.val, by omega⟩ = ⟨1 + m + (j.val + 1), by omega⟩ from
        Fin.ext (by simp [f]; omega)]
    exact hI.2.2.2.2 ⟨j.val + 1, by omega⟩

/-- Main correctness theorem for `compileFODTC` (in `lenWidth n + 1` work space). -/
theorem compileFODTC_runs : ∀ {m : Nat} (φ : FODTCForm m) (w : List Bool) (Sp : Nat)
    (_ : 0 < w.length) (env : Fin m → Fin w.length) (s : TMState (1 + m + fodtcExtra φ)),
    lenWidth w.length + 1 ≤ Sp → FODTCInv s (lenWidth w.length) env →
    ∃ steps, dtmRuns (compileFODTC φ).2.2 w Sp steps s s (evalFODTC (WordStruct.ofList w) env φ)
  | _, .tt, w, Sp, _, _, s, _, hI =>
    ⟨0, by simpa [compileFODTC, evalFODTC] using
      dtmRuns_const true w Sp s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp)⟩
  | _, .ff, w, Sp, _, _, s, _, hI =>
    ⟨0, by simpa [compileFODTC, evalFODTC] using
      dtmRuns_const false w Sp s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp)⟩
  | m, .input x, w, Sp, hn, env, s, hSp, hI => by
    dsimp only [fodtcExtra] at s hI ⊢
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + 1)) ≠ ⟨1 + m, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; have := x.isLt; omega
    obtain ⟨steps, _, hrun⟩ := dtmReadInputBit_lift hne w Sp (lenWidth w.length) (env x).val s
      (env x).isLt hS hSp hI.1 (hI.2.1 _) (hI.2.1 _)
      (by have hx := hI.2.2.2.1 x; rw [hx]
          exact valTape_spec (Nat.lt_trans (env x).isLt (lt_two_pow_lenWidth hn).1))
      (by have hb : s.workTape ⟨1 + m, by omega⟩ = blankTape := by
            simpa using hI.2.2.2.2 ⟨0, Nat.zero_lt_one⟩
          rw [hb]; exact blankTape_spec)
    exact ⟨steps, by simpa [compileFODTC, evalFODTC, WordStruct.ofList] using hrun⟩
  | m, .eq x y, w, Sp, hn, env, s, hSp, hI => by
    dsimp only [fodtcExtra] at s hI ⊢
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    simp only [compileFODTC, evalFODTC]
    by_cases hxy : x = y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]; subst hxy; simp only [decide_true]
      exact ⟨0, dtmRuns_const true w Sp s hS⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + 0)) ≠ ⟨1 + y.val, by omega⟩ := by
        intro h; exact hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      have hx : TapeVal (s.workTape ⟨1 + x.val, by omega⟩) (lenWidth w.length) (env x).val := by
        rw [hI.2.2.2.1 x]; exact valTape_spec (Nat.lt_trans (env x).isLt (lt_two_pow_lenWidth hn).1)
      have hy : TapeVal (s.workTape ⟨1 + y.val, by omega⟩) (lenWidth w.length) (env y).val := by
        rw [hI.2.2.2.1 y]; exact valTape_spec (Nat.lt_trans (env y).isLt (lt_two_pow_lenWidth hn).1)
      have hrun :=
        dtmEq_lift hne w Sp (lenWidth w.length) s _ _ hS hSp (hI.2.1 _) (hI.2.1 _) hx.2 hy.2
      rw [bitsToNat_of_val hx.1, bitsToNat_of_val hy.1] at hrun
      have heq : decide ((env x).val = (env y).val) = decide (env x = env y) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      rw [heq] at hrun; exact ⟨_, hrun⟩
  | m, .lt x y, w, Sp, hn, env, s, hSp, hI => by
    dsimp only [fodtcExtra] at s hI ⊢
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    simp only [compileFODTC, evalFODTC]
    by_cases hxy : x = y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]; subst hxy; simp only [Nat.lt_irrefl, decide_false]
      exact ⟨0, dtmRuns_const false w Sp s hS⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + 0)) ≠ ⟨1 + y.val, by omega⟩ := by
        intro h; exact hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      have hx : TapeVal (s.workTape ⟨1 + x.val, by omega⟩) (lenWidth w.length) (env x).val := by
        rw [hI.2.2.2.1 x]; exact valTape_spec (Nat.lt_trans (env x).isLt (lt_two_pow_lenWidth hn).1)
      have hy : TapeVal (s.workTape ⟨1 + y.val, by omega⟩) (lenWidth w.length) (env y).val := by
        rw [hI.2.2.2.1 y]; exact valTape_spec (Nat.lt_trans (env y).isLt (lt_two_pow_lenWidth hn).1)
      have hrun :=
        dtmLt_lift hne w Sp (lenWidth w.length) s _ _ hS hSp (hI.2.1 _) (hI.2.1 _) hx.2 hy.2
      rw [bitsToNat_of_val hx.1, bitsToNat_of_val hy.1] at hrun; exact ⟨_, hrun⟩
  | _, .not φ, w, Sp, hn, env, s, hSp, hI => by
    obtain ⟨st, hr⟩ := compileFODTC_runs φ w Sp hn env s hSp hI
    exact ⟨st + 1, by
      simpa [compileFODTC, evalFODTC] using
        dtmRuns_neg (fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp) hr⟩
  | m, .and φ ψ, w, Sp, hn, env, s, hSp, hI => by
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have h1 : 1 + m + fodtcExtra φ ≤ 1 + m + max (fodtcExtra φ) (fodtcExtra ψ) := by omega
    have h2 : 1 + m + fodtcExtra ψ ≤ 1 + m + max (fodtcExtra φ) (fodtcExtra ψ) := by omega
    obtain ⟨_, hr1⟩ := compileFODTC_runs φ w Sp hn env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h1⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_left _ _)⟩⟩
    obtain ⟨_, hr2⟩ := compileFODTC_runs ψ w Sp hn env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h2⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _)⟩⟩
    have hr1w := dtmRuns_widen_keep h1 hS hr1; have hr2w := dtmRuns_widen_keep h2 hS hr2
    cases hb : evalFODTC (WordStruct.ofList w) env φ with
    | true =>
      rw [hb] at hr1w
      exact ⟨_, by simpa [compileFODTC, evalFODTC, hb] using dtmRuns_ite hr1w hr2w⟩
    | false =>
      rw [hb] at hr1w
      exact ⟨_, by
        simpa [compileFODTC, evalFODTC, hb] using dtmRuns_ite hr1w (dtmRuns_const false w Sp s hS)⟩
  | m, .or φ ψ, w, Sp, hn, env, s, hSp, hI => by
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have h1 : 1 + m + fodtcExtra φ ≤ 1 + m + max (fodtcExtra φ) (fodtcExtra ψ) := by omega
    have h2 : 1 + m + fodtcExtra ψ ≤ 1 + m + max (fodtcExtra φ) (fodtcExtra ψ) := by omega
    obtain ⟨_, hr1⟩ := compileFODTC_runs φ w Sp hn env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h1⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_left _ _)⟩⟩
    obtain ⟨_, hr2⟩ := compileFODTC_runs ψ w Sp hn env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h2⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _)⟩⟩
    have hr1w := dtmRuns_widen_keep h1 hS hr1; have hr2w := dtmRuns_widen_keep h2 hS hr2
    cases hb : evalFODTC (WordStruct.ofList w) env φ with
    | true =>
      rw [hb] at hr1w
      exact ⟨_, by
        simpa [compileFODTC, evalFODTC, hb] using dtmRuns_ite hr1w (dtmRuns_const true w Sp s hS)⟩
    | false =>
      rw [hb] at hr1w
      exact ⟨_, by simpa [compileFODTC, evalFODTC, hb] using dtmRuns_ite hr1w hr2w⟩
  | m, .ex φ, w, Sp, hn, env, s, hSp, hI => by
    dsimp only [fodtcExtra] at s hI ⊢
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    let tTot := 1 + m + (1 + fodtcExtra φ)
    let f : Fin (1 + (m + 1) + fodtcExtra φ) → Fin tTot := fun i => ⟨i.val, by omega⟩
    let ts : Fin 1 → Fin tTot := fun _ => ⟨1 + m, by omega⟩
    let P : Tuple w.length 1 → Bool :=
      fun u => evalFODTC (WordStruct.ofList w) (snocEnv env (u 0)) φ
    obtain ⟨steps, hrun⟩ := dtmTupleExists_runs (t := tTot) ⟨0, by omega⟩ ts
      (dtmLiftTape f (compileFODTC φ).2.2) w Sp (lenWidth w.length) w.length s hn P
      (lt_two_pow_lenWidth hn).1 (fun _ h => by simp [ts, Fin.ext_iff] at h; omega) (fin1_inj _)
      hS hSp (hI.2.1 _) (by rw [hI.2.2.1]; exact valTape_spec (lt_two_pow_lenWidth hn).1)
      (fun _ => ⟨hI.2.1 _, by simpa using hI.2.2.2.2 ⟨0, by omega⟩⟩) (fun u => by
        obtain ⟨st, hr⟩ := compileFODTC_runs φ w Sp hn _ _ hSp (fodtcInv_snoc hI u)
        exact ⟨st, dtmRuns_liftTape_keep (f := f)
          (fun _ _ h => Fin.ext (by simpa [f, Fin.ext_iff] using h)) hS hr⟩)
    have hOut : tupleAny w.length 1 P = evalFODTC (WordStruct.ofList w) env (.ex φ) := by
      apply Bool.eq_iff_iff.mpr; simp only [tupleAny_eq_true, evalFODTC, finAny_eq_true, P]
      exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu⟩, fun ⟨v, hv⟩ => ⟨fun _ => v, hv⟩⟩
    rw [hOut] at hrun; exact ⟨steps, hrun⟩
  | m, .all φ, w, Sp, hn, env, s, hSp, hI => by
    dsimp only [fodtcExtra] at s hI ⊢
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    let tTot := 1 + m + (1 + fodtcExtra φ)
    let f : Fin (1 + (m + 1) + fodtcExtra φ) → Fin tTot := fun i => ⟨i.val, by omega⟩
    let ts : Fin 1 → Fin tTot := fun _ => ⟨1 + m, by omega⟩
    let P : Tuple w.length 1 → Bool :=
      fun u => !evalFODTC (WordStruct.ofList w) (snocEnv env (u 0)) φ
    obtain ⟨steps, hrun⟩ := dtmTupleExists_runs (t := tTot) ⟨0, by omega⟩ ts
      (dtmNeg (dtmLiftTape f (compileFODTC φ).2.2)) w Sp (lenWidth w.length) w.length s hn P
      (lt_two_pow_lenWidth hn).1 (fun _ h => by simp [ts, Fin.ext_iff] at h; omega) (fin1_inj _)
      hS hSp (hI.2.1 _) (by rw [hI.2.2.1]; exact valTape_spec (lt_two_pow_lenWidth hn).1)
      (fun _ => ⟨hI.2.1 _, by simpa using hI.2.2.2.2 ⟨0, by omega⟩⟩) (fun u => by
        obtain ⟨st, hr⟩ := compileFODTC_runs φ w Sp hn _ _ hSp (fodtcInv_snoc hI u)
        have hL := dtmRuns_liftTape_keep (f := f) (s₂ := setTuple s (lenWidth w.length) ts u)
          (fun _ _ h => Fin.ext (by simpa [f, Fin.ext_iff] using h)) hS hr
        exact ⟨st + 1, dtmRuns_neg (s₂ := setTuple s (lenWidth w.length) ts u) hS hL⟩)
    have hneg := dtmRuns_neg hS hrun
    have hOut : (!tupleAny w.length 1 P) = evalFODTC (WordStruct.ofList w) env (.all φ) := by
      cases ha : tupleAny w.length 1 P with
      | false =>
        symm; simp only [Bool.not_false, evalFODTC, finAll_eq_true]; intro v
        cases hv : evalFODTC (WordStruct.ofList w) (snocEnv env v) φ with
        | true => rfl
        | false =>
          have := (tupleAny_eq_true w.length 1 P).mpr ⟨fun _ => v, by simp [P, hv]⟩
          rw [ha] at this; cases this
      | true =>
        obtain ⟨u, hu⟩ := (tupleAny_eq_true w.length 1 P).mp ha
        cases hb : evalFODTC (WordStruct.ofList w) env (.all φ) with
        | false => rfl
        | true =>
          simp only [evalFODTC, finAll_eq_true] at hb
          simp [P, hb (u 0)] at hu
    rw [hOut] at hneg; exact ⟨steps + 1, hneg⟩
  | m, .dtc k φ sArg tArg, w, Sp, hn, env, s, hSp, hI => by
    dsimp only [fodtcExtra] at s hI ⊢
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have hW := (lt_two_pow_lenWidth hn).1
    let W := lenWidth w.length
    let tTot := 1 + m + (5 * k + fodtcExtra φ)
    let nT : Fin tTot := ⟨0, by omega⟩
    let curT : Fin k → Fin tTot := fun i => ⟨1 + m + i.val, by omega⟩
    let candT : Fin k → Fin tTot := fun i => ⟨1 + m + k + i.val, by omega⟩
    let wT : Fin k → Fin tTot := fun i => ⟨1 + m + 2 * k + i.val, by omega⟩
    let tgtT : Fin k → Fin tTot := fun i => ⟨1 + m + 3 * k + i.val, by omega⟩
    let cntT : Fin k → Fin tTot := fun i => ⟨1 + m + 4 * k + i.val, by omega⟩
    have hcurI : ∀ i j, curT i = curT j → i = j :=
      fun _ _ h => Fin.ext (by simp [curT, Fin.ext_iff] at h; omega)
    have hcandI : ∀ i j, candT i = candT j → i = j :=
      fun _ _ h => Fin.ext (by simp [candT, Fin.ext_iff] at h; omega)
    have hwI : ∀ i j, wT i = wT j → i = j :=
      fun _ _ h => Fin.ext (by simp [wT, Fin.ext_iff] at h; omega)
    have htgtI : ∀ i j, tgtT i = tgtT j → i = j :=
      fun _ _ h => Fin.ext (by simp [tgtT, Fin.ext_iff] at h; omega)
    have hcntI : ∀ i j, cntT i = cntT j → i = j :=
      fun _ _ h => Fin.ext (by simp [cntT, Fin.ext_iff] at h; omega)
    let fCand : Fin (1 + (m + k + k) + fodtcExtra φ) → Fin tTot := fun i =>
      if h1 : i.val < 1 + m + k + k then ⟨i.val, by omega⟩
      else ⟨1 + m + 5 * k + (i.val - (1 + m + k + k)), by omega⟩
    let fW : Fin (1 + (m + k + k) + fodtcExtra φ) → Fin tTot := fun i =>
      if h1 : i.val < 1 + m + k then ⟨i.val, by omega⟩
      else if h2 : i.val < 1 + m + k + k then ⟨1 + m + 2 * k + (i.val - (1 + m + k)), by omega⟩
      else ⟨1 + m + 5 * k + (i.val - (1 + m + k + k)), by omega⟩
    have hfCand : ∀ a b, fCand a = fCand b → a = b := fun ⟨a, _⟩ ⟨b, _⟩ h => by
      simp only [fCand] at h
      by_cases h1 : a < 1 + m + k + k <;> by_cases h2 : b < 1 + m + k + k <;>
        simp [h1, h2, Fin.ext_iff] at h ⊢ <;> omega
    have hfW : ∀ a b, fW a = fW b → a = b := fun ⟨a, _⟩ ⟨b, _⟩ h => by
      simp only [fW] at h
      by_cases a1 : a < 1 + m + k <;> by_cases b1 : b < 1 + m + k <;>
      by_cases a2 : a < 1 + m + k + k <;> by_cases b2 : b < 1 + m + k + k <;>
        simp [a1, b1, a2, b2, Fin.ext_iff] at h ⊢ <;> omega
    let E : Tuple w.length k → Tuple w.length k → Bool := fun u v =>
      evalFODTC (WordStruct.ofList w) (appendEnv (appendEnv env u) v) φ
    let sVal : Tuple w.length k := fun i => env (sArg i)
    let tVal : Tuple w.length k := fun i => env (tArg i)
    let stOf (u c : Tuple w.length k) : TMState tTot :=
      setTuple (setTuple (setTuple s W curT u) W tgtT tVal) W cntT c
    have hst_base : ∀ u c, (stOf u c).workTape nT = valTape W w.length ∧
        (∀ i : Fin m, (stOf u c).workTape ⟨1 + i.val, by omega⟩ = valTape W (env i).val) ∧
        (∀ j : Fin (fodtcExtra φ),
          (stOf u c).workTape ⟨1 + m + 5 * k + j.val, by omega⟩ = blankTape) ∧
        (∀ i, (stOf u c).workTape (curT i) = valTape W (u i).val) ∧
        (∀ i, (stOf u c).workTape (tgtT i) = valTape W (tVal i).val) ∧
        (∀ i, (stOf u c).workTape (cntT i) = valTape W (c i).val) ∧
        (∀ i, (stOf u c).workTape (candT i) = blankTape) ∧
        (∀ i, (stOf u c).workTape (wT i) = blankTape) := by
      intro u c
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [nT, tgtT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [nT, curT, Fin.ext_iff] at h; omega)]
        exact hI.2.2.1
      · intro i; dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [tgtT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [curT, Fin.ext_iff] at h; omega)]
        exact hI.2.2.2.1 i
      · intro j; dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [tgtT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [curT, Fin.ext_iff] at h; omega)]
        simpa only [Nat.add_assoc] using hI.2.2.2.2 ⟨5 * k + j.val, by omega⟩
      · intro i; dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [curT, cntT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [curT, tgtT, Fin.ext_iff] at h; omega),
          setTuple_at hcurI]
      · intro i; dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [tgtT, cntT, Fin.ext_iff] at h; omega),
          setTuple_at htgtI]
      · intro i; dsimp only [stOf]; rw [setTuple_at hcntI]
      · intro i; dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [candT, cntT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [candT, tgtT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [candT, curT, Fin.ext_iff] at h; omega)]
        simpa only [candT, Nat.add_assoc] using hI.2.2.2.2 ⟨k + i.val, by omega⟩
      · intro i; dsimp only [stOf]
        rw [setTuple_other _ _ _ (fun _ h => by simp [wT, cntT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [wT, tgtT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [wT, curT, Fin.ext_iff] at h; omega)]
        simpa only [wT, Nat.add_assoc] using hI.2.2.2.2 ⟨2 * k + i.val, by omega⟩
    let M_badW :=
      dtmIte (dtmLiftTape fW (compileFODTC φ).2.2) (dtmNeg (dtmTupleEq wT candT).2.2)
        (dtmConst tTot false)
    let M_det :=
      dtmIte (dtmLiftTape fCand (compileFODTC φ).2.2) (dtmNeg (dtmTupleExists nT wT M_badW))
        (dtmConst tTot false)
    have hDet : ∀ u c v, ∃ st, dtmRuns M_det w Sp st
        (setTuple (stOf u c) W candT v) (setTuple (stOf u c) W candT v) (detEdge E u v) := by
      intro u c v
      let sv := setTuple (stOf u c) W candT v
      have hB := hst_base u c
      have hInvC : FODTCInv (sv.restrict fCand) W (appendEnv (appendEnv env u) v) := by
        refine ⟨hI.1, fun _ => hI.2.1 _, ?_, fun i => ?_, fun j => ?_⟩
        · have hf0 : fCand ⟨0, by omega⟩ = nT :=
            Fin.ext (by simp [fCand, nT, show 0 < 1 + m + k + k by omega])
          simp only [TMState.restrict, hf0]
          rw [setTuple_other _ _ _ (fun _ h => by simp [nT, candT, Fin.ext_iff] at h; omega)]
          exact hB.1
        · simp only [TMState.restrict, fCand, show 1 + i.val < 1 + m + k + k by omega, ↓reduceDIte]
          unfold appendEnv
          by_cases h1 : i.val < m
          · simp only [h1, show i.val < m + k by omega, ↓reduceDIte]
            rw [setTuple_other _ _ _ (fun _ h => by simp [candT, Fin.ext_iff] at h; omega)]
            exact hB.2.1 ⟨i.val, h1⟩
          · by_cases h2 : i.val < m + k
            · simp only [h1, h2, ↓reduceDIte]
              rw [setTuple_other _ _ _ (fun _ h => by simp [candT, Fin.ext_iff] at h; omega)]
              have hc : (⟨1 + i.val, by omega⟩ : Fin tTot) = curT ⟨i.val - m, by omega⟩ :=
                Fin.ext (by simp [curT]; omega)
              rw [hc]; exact hB.2.2.2.1 ⟨i.val - m, by omega⟩
            · simp only [h2, ↓reduceDIte]
              have hidx : (⟨1 + i.val, by omega⟩ : Fin tTot) = candT ⟨i.val - (m + k), by omega⟩ :=
                Fin.ext (by simp [candT]; omega)
              rw [hidx, setTuple_at hcandI]
        · have hnot : ¬(1 + (m + k + k) + j.val < 1 + m + k + k) := by omega
          simp only [TMState.restrict, fCand, hnot, ↓reduceDIte,
            show 1 + (m + k + k) + j.val - (1 + m + k + k) = j.val by omega]
          rw [setTuple_other _ _ _ (fun _ h => by simp [candT, Fin.ext_iff] at h; omega)]
          exact hB.2.2.1 j
      obtain ⟨_, hr1⟩ := compileFODTC_runs φ w Sp hn _ _ hSp hInvC
      have hr1L := dtmRuns_liftTape_keep (f := fCand) (s₂ := sv) hfCand hS hr1
      change dtmRuns _ w Sp _ sv sv (E u v) at hr1L
      cases hEuv : E u v with
      | false =>
        rw [hEuv] at hr1L; simp only [detEdge, hEuv, Bool.false_and]
        exact ⟨_, dtmRuns_ite hr1L (dtmRuns_const false w Sp sv hS)⟩
      | true =>
        rw [hEuv] at hr1L
        let Pbad : Tuple w.length k → Bool := fun z => E u z && !tupleEq z v
        obtain ⟨_, hEx⟩ := dtmTupleExists_runs nT wT M_badW w Sp W w.length sv hn Pbad hW
          (fun _ h => by simp [nT, wT, Fin.ext_iff] at h; omega) hwI hS hSp (hI.2.1 nT)
          (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, candT, Fin.ext_iff] at h; omega),
                hB.1]
              exact valTape_spec hW)
          (fun i => ⟨hI.2.1 _, by
            rw [setTuple_other _ _ _ (fun _ h => by simp [wT, candT, Fin.ext_iff] at h; omega)]
            exact hB.2.2.2.2.2.2.2 i⟩)
          (fun z => by
            let sz := setTuple sv W wT z
            have hInvW : FODTCInv (sz.restrict fW) W (appendEnv (appendEnv env u) z) := by
              refine ⟨hI.1, fun _ => hI.2.1 _, ?_, fun i => ?_, fun j => ?_⟩
              · have hf0 : fW ⟨0, by omega⟩ = nT :=
                  Fin.ext (by simp [fW, nT, show 0 < 1 + m + k by omega])
                simp only [TMState.restrict, hf0]
                rw [setTuple_other _ _ _ (fun _ h => by simp [nT, wT, Fin.ext_iff] at h; omega),
                  setTuple_other _ _ _ (fun _ h => by simp [nT, candT, Fin.ext_iff] at h; omega)]
                exact hB.1
              · unfold appendEnv; by_cases h1 : i.val < m
                · simp only [TMState.restrict, fW, show 1 + i.val < 1 + m + k by omega, ↓reduceDIte,
                    h1, show i.val < m + k by omega]
                  rw [setTuple_other _ _ _ (fun _ h => by simp [wT, Fin.ext_iff] at h; omega),
                    setTuple_other _ _ _ (fun _ h => by simp [candT, Fin.ext_iff] at h; omega)]
                  exact hB.2.1 ⟨i.val, h1⟩
                · by_cases h2 : i.val < m + k
                  · simp only [TMState.restrict, fW, show 1 + i.val < 1 + m + k by omega,
                      ↓reduceDIte, h1, h2]
                    rw [setTuple_other _ _ _ (fun _ h => by simp [wT, Fin.ext_iff] at h; omega),
                      setTuple_other _ _ _ (fun _ h => by simp [candT, Fin.ext_iff] at h; omega)]
                    have hc : (⟨1 + i.val, by omega⟩ : Fin tTot) = curT ⟨i.val - m, by omega⟩ :=
                      Fin.ext (by simp [curT]; omega)
                    rw [hc]; exact hB.2.2.2.1 ⟨i.val - m, by omega⟩
                  · have hnot1 : ¬(1 + i.val < 1 + m + k) := by omega
                    simp only [TMState.restrict, fW, hnot1, show 1 + i.val < 1 + m + k + k by omega,
                      ↓reduceDIte, h2]
                    have hidx : (⟨1 + m + 2 * k + (1 + i.val - (1 + m + k)), by omega⟩ : Fin tTot) =
                        wT ⟨i.val - (m + k), by omega⟩ := Fin.ext (by simp [wT]; omega)
                    rw [hidx, setTuple_at hwI]
              · have h1 : ¬(1 + (m + k + k) + j.val < 1 + m + k) := by omega
                have h2 : ¬(1 + (m + k + k) + j.val < 1 + m + k + k) := by omega
                simp only [TMState.restrict, fW, h1, h2, ↓reduceDIte,
                  show 1 + (m + k + k) + j.val - (1 + m + k + k) = j.val by omega]
                rw [setTuple_other _ _ _ (fun _ h => by simp [wT, Fin.ext_iff] at h; omega),
                  setTuple_other _ _ _ (fun _ h => by simp [candT, Fin.ext_iff] at h; omega)]
                exact hB.2.2.1 j
            obtain ⟨_, he⟩ := compileFODTC_runs φ w Sp hn _ _ hSp hInvW
            have heL := dtmRuns_liftTape_keep (f := fW) (s₂ := sz) hfW hS he
            change dtmRuns _ w Sp _ sz sz (E u z) at heL
            cases hEuz : E u z with
            | false =>
              rw [hEuz] at heL
              exact ⟨_, by
                simpa [M_badW, Pbad, hEuz] using dtmRuns_ite heL (dtmRuns_const false w Sp sz hS)⟩
            | true =>
              rw [hEuz] at heL
              obtain ⟨_, _, hq⟩ := dtmTupleEq_runs wT candT w Sp W w.length sz z v
                (fun i h => by simp [wT, candT, Fin.ext_iff] at h; have := i.isLt; omega) hS hSp
                (fun i => ⟨hI.2.1 _, by
                  rw [setTuple_at hwI]; exact valTape_spec (Nat.lt_trans (z i).isLt hW)⟩)
                (fun i => ⟨hI.2.1 _, by
                  rw [setTuple_other _ _ _ (fun _ h => by simp [candT, wT, Fin.ext_iff] at h; omega),
                    setTuple_at hcandI]
                  exact valTape_spec (Nat.lt_trans (v i).isLt hW)⟩)
              exact ⟨_, by
                simpa [M_badW, Pbad, hEuz] using dtmRuns_ite heL (dtmRuns_neg (s₂ := sz) hS hq)⟩)
        have hneg := dtmRuns_neg (s₂ := sv) hS hEx
        have hdetEq : (!tupleAny w.length k Pbad) = detEdge E u v := by
          cases ha : tupleAny w.length k Pbad with
          | false =>
            symm; rw [Bool.not_false, detEdge_eq_true]; refine ⟨hEuv, fun z hEuz => ?_⟩
            cases hq : tupleEq z v with
            | true => exact (tupleEq_eq_true z v).mp hq
            | false =>
              have := (tupleAny_eq_true w.length k Pbad).mpr ⟨z, by simp [Pbad, hEuz, hq]⟩
              rw [ha] at this; cases this
          | true =>
            obtain ⟨z, hz⟩ := (tupleAny_eq_true w.length k Pbad).mp ha
            simp only [Pbad, Bool.and_eq_true, Bool.not_eq_true'] at hz
            cases hd : detEdge E u v with
            | false => rfl
            | true =>
              have hzv := ((detEdge_eq_true E u v).mp hd).2 z hz.1
              rw [(tupleEq_eq_true z v).mpr hzv] at hz; cases hz.2
        rw [hdetEq] at hneg; exact ⟨_, dtmRuns_ite hr1L hneg⟩
    let M_stepCond := dtmIte (dtmTupleEq curT tgtT).2.2 (dtmConst tTot false)
      (dtmIte (dtmTupleFind nT candT M_det)
        (dtmIte (dtmTupleInc nT cntT).2.2 (dtmSeq (dtmTupleErase candT).2.2 (dtmConst tTot false))
          (dtmConst tTot true))
        (dtmSeq (dtmTupleErase candT).2.2 (dtmConst tTot false)))
    let M_stepBody := dtmSeq (dtmTupleCopy candT curT).2.2 (dtmTupleErase candT).2.2
    have hLoop : ∀ (rem : Nat) (u : Tuple w.length k), rem ≤ w.length ^ k → 0 < rem →
        ∃ steps uEnd cEnd,
          (uEnd = tVal ↔ ∃ d < rem, ExactPath (fun a b => detEdge E a b = true) d u tVal) ∧
          dtmRuns (dtmWhile M_stepCond M_stepBody) w Sp steps
            (stOf u (ofLexIdx w.length hn k (w.length ^ k - rem))) (stOf uEnd cEnd) false := by
      intro rem; induction rem with
      | zero => intro _ _ hpos; omega
      | succ r ihr =>
        intro u hr _
        let cCur := ofLexIdx w.length hn k (w.length ^ k - (r + 1))
        let st := stOf u cCur
        have hB := hst_base u cCur
        obtain ⟨_, _, hEq⟩ := dtmTupleEq_runs curT tgtT w Sp W w.length st u tVal
          (fun i h => by simp [curT, tgtT, Fin.ext_iff] at h; have := i.isLt; omega) hS hSp
          (fun i => ⟨hI.2.1 _, hB.2.2.2.1 i ▸ valTape_spec (Nat.lt_trans (u i).isLt hW)⟩)
          (fun i => ⟨hI.2.1 _, hB.2.2.2.2.1 i ▸ valTape_spec (Nat.lt_trans (tVal i).isLt hW)⟩)
        by_cases hut : u = tVal
        · rw [(tupleEq_eq_true u tVal).mpr hut] at hEq
          exact ⟨_, u, cCur, ⟨fun _ => ⟨0, Nat.zero_lt_succ r, hut⟩, fun _ => hut⟩,
            dtmRuns_while_stop (dtmRuns_ite hEq (dtmRuns_const false w Sp st hS))⟩
        · have hteqF : tupleEq u tVal = false := by
            cases h : tupleEq u tVal with
            | false => rfl | true => exact absurd ((tupleEq_eq_true u tVal).mp h) hut
          rw [hteqF] at hEq
          obtain ⟨_, vCand, hFdet, hF⟩ := dtmTupleFind_runs nT candT M_det w Sp W w.length st hn
            (detEdge E u) hW (fun _ h => by simp [nT, candT, Fin.ext_iff] at h; omega) hcandI hS hSp
            (hI.2.1 nT) (hB.1 ▸ valTape_spec hW)
            (fun i => ⟨hI.2.1 _, hB.2.2.2.2.2.2.1 i ▸ tapeBlank_ready blankTape_spec W⟩)
            (hDet u cCur)
          cases hAny : tupleAny w.length k (detEdge E u) with
          | false =>
            rw [hAny] at hF
            obtain ⟨_, _, hE⟩ := dtmTupleErase_runs candT w Sp W (setTuple st W candT vCand) _
              hcandI hS hSp (fun i => ⟨hI.2.1 _, by
                rw [setTuple_at hcandI]; exact (valTape_spec (Nat.lt_trans (vCand i).isLt hW)).2⟩)
            rw [eraseTuple_setTuple st W vCand hB.2.2.2.2.2.2.1] at hE
            have hnoP : ¬ ∃ d < r + 1, ExactPath (fun a b => detEdge E a b = true) d u tVal := by
              rintro ⟨d, _, hd⟩; cases d with
              | zero => exact hut hd
              | succ _ =>
                obtain ⟨z, huz, _⟩ := hd
                have := (tupleAny_eq_true w.length k (detEdge E u)).mpr ⟨z, huz⟩
                rw [hAny] at this; cases this
            exact ⟨_, u, cCur, ⟨fun h => absurd h hut, fun h => absurd h hnoP⟩,
              dtmRuns_while_stop (dtmRuns_ite hEq
                (dtmRuns_ite hF (dtmRuns_seq hE (dtmRuns_const false w Sp st hS))))⟩
          | true =>
            rw [hAny] at hF hFdet
            let sF := setTuple st W candT vCand
            obtain ⟨_, _, hInc⟩ := dtmTupleInc_runs nT cntT w Sp W w.length sF hn cCur
              (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega) hcntI hS hSp (hI.2.1 nT)
              (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, candT, Fin.ext_iff] at h; omega),
                    hB.1]
                  exact valTape_spec hW)
              (fun i => ⟨hI.2.1 _, by
                rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, candT, Fin.ext_iff] at h; omega),
                  hB.2.2.2.2.2.1 i]
                exact valTape_spec (Nat.lt_trans (cCur i).isLt hW)⟩)
            have hpow : 0 < w.length ^ k := Nat.pow_pos hn
            rw [lexIdx_ofLexIdx hn (show w.length ^ k - (r + 1) < w.length ^ k by omega)] at hInc
            have hComm : ∀ c', setTuple sF W cntT c' = setTuple (stOf u c') W candT vCand :=
              fun c' => by
                simp only [sF, st, stOf]
                rw [setTuple_comm (fun _ _ h => by simp [candT, cntT, Fin.ext_iff] at h; omega),
                  setTuple_setTuple]
            rw [hComm] at hInc
            cases r with
            | zero =>
              have hovf : w.length ^ k - (0 + 1) + 1 = w.length ^ k := by omega
              rw [hovf, decide_eq_true rfl, Nat.mod_self] at hInc
              let c0 := ofLexIdx w.length hn k 0
              obtain ⟨_, _, hE⟩ :=
                dtmTupleErase_runs candT w Sp W (setTuple (stOf u c0) W candT vCand) _ hcandI hS hSp
                  (fun i => ⟨hI.2.1 _, by
                    rw [setTuple_at hcandI]
                    exact (valTape_spec (Nat.lt_trans (vCand i).isLt hW)).2⟩)
              rw [eraseTuple_setTuple (stOf u c0) W vCand (hst_base u c0).2.2.2.2.2.2.1] at hE
              have hnoP : ¬ ∃ d < 1, ExactPath (fun a b => detEdge E a b = true) d u tVal := by
                rintro ⟨d, hd1, hd⟩; cases d with | zero => exact hut hd | succ _ => omega
              exact ⟨_, u, c0, ⟨fun h => absurd h hut, fun h => absurd h hnoP⟩,
                dtmRuns_while_stop (dtmRuns_ite hEq (dtmRuns_ite hF (dtmRuns_ite hInc
                  (dtmRuns_seq hE (dtmRuns_const false w Sp _ hS)))))⟩
            | succ r' =>
              have hsub : (w.length ^ k - (r' + 1 + 1) + 1) % w.length ^ k =
                  w.length ^ k - (r' + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [decide_eq_false (show w.length ^ k - (r' + 1 + 1) + 1 ≠ w.length ^ k by omega),
                hsub] at hInc
              let cN := ofLexIdx w.length hn k (w.length ^ k - (r' + 1))
              have hCond : dtmRuns M_stepCond w Sp _ st (setTuple (stOf u cN) W candT vCand) true :=
                dtmRuns_ite hEq (dtmRuns_ite hF (dtmRuns_ite hInc (dtmRuns_const true w Sp _ hS)))
              obtain ⟨_, _, hCp⟩ := dtmTupleCopy_runs candT curT w Sp W w.length
                (setTuple (stOf u cN) W candT vCand) vCand
                (fun _ _ h => by simp [candT, curT, Fin.ext_iff] at h; omega) hcurI hS hSp
                (fun i => ⟨hI.2.1 _, by
                  rw [setTuple_at hcandI]; exact valTape_spec (Nat.lt_trans (vCand i).isLt hW)⟩)
                (fun i => ⟨hI.2.1 _, by
                  rw [setTuple_other _ _ _ (fun _ h => by simp [curT, candT, Fin.ext_iff] at h; omega),
                    (hst_base u cN).2.2.2.1 i]
                  exact tapeBits_ready (valTape_spec (Nat.lt_trans (u i).isLt hW)).2⟩)
              have hCpEq : setTuple (setTuple (stOf u cN) W candT vCand) W curT vCand =
                  setTuple (stOf vCand cN) W candT vCand := by
                dsimp only [stOf]
                rw [setTuple_comm (fun _ _ h => by simp [candT, curT, Fin.ext_iff] at h; omega)]
                congr 1
                rw [setTuple_comm (fun _ _ h => by simp [cntT, curT, Fin.ext_iff] at h; omega)]
                congr 1
                rw [setTuple_comm (fun _ _ h => by simp [tgtT, curT, Fin.ext_iff] at h; omega),
                  setTuple_setTuple]
              rw [hCpEq] at hCp
              obtain ⟨_, _, hE⟩ :=
                dtmTupleErase_runs candT w Sp W (setTuple (stOf vCand cN) W candT vCand) _
                  hcandI hS hSp (fun i => ⟨hI.2.1 _, by
                    rw [setTuple_at hcandI]
                    exact (valTape_spec (Nat.lt_trans (vCand i).isLt hW)).2⟩)
              rw [eraseTuple_setTuple (stOf vCand cN) W vCand
                (hst_base vCand cN).2.2.2.2.2.2.1] at hE
              obtain ⟨_, uEnd, cEnd, hEndIff, hRest⟩ := ihr vCand (by omega) (Nat.zero_lt_succ _)
              have hStepIff :
                  (∃ d < r' + 1, ExactPath (fun a b => detEdge E a b = true) d vCand tVal) ↔
                  (∃ d < r' + 2, ExactPath (fun a b => detEdge E a b = true) d u tVal) := by
                constructor
                · rintro ⟨d, hd, hp⟩; exact ⟨d + 1, by omega, vCand, hFdet, hp⟩
                · rintro ⟨d, hd, hp⟩; cases d with
                  | zero => exact absurd hp hut
                  | succ d' =>
                    obtain ⟨z, huz, hzt⟩ := hp
                    have hzEq : z = vCand :=
                      ((detEdge_eq_true E u vCand).mp hFdet).2 z ((detEdge_eq_true E u z).mp huz).1
                    subst hzEq; exact ⟨d', by omega, hzt⟩
              exact ⟨_, uEnd, cEnd, hEndIff.trans hStepIff,
                dtmRuns_while_step hCond (dtmRuns_seq hCp hE) hRest⟩
    obtain ⟨_, _, hC1⟩ := dtmTupleCopy_runs (fun i => ⟨1 + (sArg i).val, by omega⟩) curT w Sp W
      w.length s sVal (fun i _ h => by simp [curT, Fin.ext_iff] at h; have := (sArg i).isLt; omega)
      hcurI hS hSp
      (fun i => ⟨hI.2.1 _, hI.2.2.2.1 (sArg i) ▸ valTape_spec (Nat.lt_trans (sVal i).isLt hW)⟩)
      (fun i => ⟨hI.2.1 _, hI.2.2.2.2 ⟨i.val, by omega⟩ ▸ tapeBlank_ready blankTape_spec W⟩)
    obtain ⟨_, _, hC2⟩ := dtmTupleCopy_runs (fun i => ⟨1 + (tArg i).val, by omega⟩) tgtT w Sp W
      w.length (setTuple s W curT sVal) tVal
      (fun i _ h => by simp [tgtT, Fin.ext_iff] at h; have := (tArg i).isLt; omega) htgtI hS hSp
      (fun i => ⟨hI.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by
          simp [curT, Fin.ext_iff] at h; have := (tArg i).isLt; omega), hI.2.2.2.1 (tArg i)]
        exact valTape_spec (Nat.lt_trans (tVal i).isLt hW)⟩)
      (fun i => ⟨hI.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [tgtT, curT, Fin.ext_iff] at h; omega)]
        have hb : s.workTape (tgtT i) = blankTape := by
          simpa only [tgtT, Nat.add_assoc] using hI.2.2.2.2 ⟨3 * k + i.val, by omega⟩
        rw [hb]; exact tapeBlank_ready blankTape_spec W⟩)
    obtain ⟨_, _, hZ⟩ := dtmTupleZero_runs nT cntT w Sp W w.length
      (setTuple (setTuple s W curT sVal) W tgtT tVal) hn
      (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega) hcntI hS hSp (hI.2.1 nT)
      (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, tgtT, Fin.ext_iff] at h; omega),
            setTuple_other _ _ _ (fun _ h => by simp [nT, curT, Fin.ext_iff] at h; omega), hI.2.2.1]
          exact valTape_spec hW)
      (fun i => ⟨hI.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, tgtT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [cntT, curT, Fin.ext_iff] at h; omega)]
        have hb : s.workTape (cntT i) = blankTape := by
          simpa only [cntT, Nat.add_assoc] using hI.2.2.2.2 ⟨4 * k + i.val, by omega⟩
        rw [hb]; exact tapeBlank_ready blankTape_spec W⟩)
    obtain ⟨_, uEnd, cEnd, hEndIff, hWrun⟩ :=
      hLoop (w.length ^ k) sVal (Nat.le_refl _) (Nat.pow_pos hn)
    rw [Nat.sub_self] at hWrun
    have hBend := hst_base uEnd cEnd
    obtain ⟨_, _, hOut⟩ := dtmTupleEq_runs curT tgtT w Sp W w.length (stOf uEnd cEnd) uEnd tVal
      (fun i h => by simp [curT, tgtT, Fin.ext_iff] at h; have := i.isLt; omega) hS hSp
      (fun i => ⟨hI.2.1 _, hBend.2.2.2.1 i ▸ valTape_spec (Nat.lt_trans (uEnd i).isLt hW)⟩)
      (fun i => ⟨hI.2.1 _, hBend.2.2.2.2.1 i ▸ valTape_spec (Nat.lt_trans (tVal i).isLt hW)⟩)
    obtain ⟨_, _, he1⟩ := dtmTupleErase_runs curT w Sp W (stOf uEnd cEnd) _ hcurI hS hSp
      (fun i => ⟨hI.2.1 _, hBend.2.2.2.1 i ▸ (valTape_spec (Nat.lt_trans (uEnd i).isLt hW)).2⟩)
    obtain ⟨_, _, he2⟩ :=
      dtmTupleErase_runs tgtT w Sp W (eraseTuple (stOf uEnd cEnd) curT) _ htgtI hS hSp
        (fun i => ⟨hI.2.1 _, by
          rw [eraseTuple_other _ (fun _ h => by simp [tgtT, curT, Fin.ext_iff] at h; omega),
            hBend.2.2.2.2.1 i]
          exact (valTape_spec (Nat.lt_trans (tVal i).isLt hW)).2⟩)
    obtain ⟨_, _, he3⟩ :=
      dtmTupleErase_runs cntT w Sp W (eraseTuple (eraseTuple (stOf uEnd cEnd) curT) tgtT) _
        hcntI hS hSp (fun i => ⟨hI.2.1 _, by
          rw [eraseTuple_other _ (fun _ h => by simp [cntT, tgtT, Fin.ext_iff] at h; omega),
            eraseTuple_other _ (fun _ h => by simp [cntT, curT, Fin.ext_iff] at h; omega),
            hBend.2.2.2.2.2.1 i]
          exact (valTape_spec (Nat.lt_trans (cEnd i).isLt hW)).2⟩)
    have hRestS : eraseTuple (eraseTuple (eraseTuple (stOf uEnd cEnd) curT) tgtT) cntT = s := by
      dsimp only [stOf]
      rw [eraseTuple_setTuple_comm (ts₁ := cntT) (ts₂ := curT)
            (fun _ _ h => by simp [cntT, curT, Fin.ext_iff] at h; omega),
        eraseTuple_setTuple_comm (ts₁ := cntT) (ts₂ := tgtT)
            (fun _ _ h => by simp [cntT, tgtT, Fin.ext_iff] at h; omega),
        eraseTuple_setTuple_comm (ts₁ := tgtT) (ts₂ := curT)
            (fun _ _ h => by simp [tgtT, curT, Fin.ext_iff] at h; omega),
        eraseTuple_setTuple (ts := curT) _ _ _ (fun i => hI.2.2.2.2 ⟨i.val, by omega⟩),
        eraseTuple_setTuple (ts := tgtT) _ _ _ (fun i => by
          simpa only [tgtT, Nat.add_assoc] using hI.2.2.2.2 ⟨3 * k + i.val, by omega⟩)]
      exact eraseTuple_setTuple (ts := cntT) _ _ _ (fun i => by
        simpa only [cntT, Nat.add_assoc] using hI.2.2.2.2 ⟨4 * k + i.val, by omega⟩)
    rw [hRestS] at he3
    have hEqRes : tupleEq uEnd tVal = dtcReach E sVal tVal := by
      apply Bool.eq_iff_iff.mpr
      rw [tupleEq_eq_true, dtcReach_eq_true, reach_short]; exact hEndIff
    rw [hEqRes] at hOut
    exact ⟨_, dtmRuns_seq (dtmRuns_seq hC1 (dtmRuns_seq hC2 hZ))
      (dtmRuns_seq hWrun (dtmRuns_saveOut hS hOut (dtmRuns_seq he1 (dtmRuns_seq he2 he3))))⟩

/-- **`FO(DTC) ⊆ L` (Immerman 1987):** every `FO(DTC)`-definable binary language is decided by a
deterministic multi-tape Turing machine in `O(log n)` work space. -/
theorem imm87_fodtc_subset_L {L : Lang} (h : InFODTC L) : InL L := by
  obtain ⟨φ, hφ⟩ := h
  let bEmpty := evalFODTC (WordStruct.ofList []) Fin.elim0 φ
  let tTot := 1 + 0 + fodtcExtra φ
  let hFull := finGuardEmpty (finSeq finComputeLen (compileFODTC φ).2.1)
  let Mfull :=
    dtmGuardEmpty bEmpty (dtmSeq (dtmLift1 ⟨0, by omega⟩ dtmComputeLen) (compileFODTC φ).2.2)
  refine ⟨_, hFull, tTot, Mfull, 2, fun w => ?_⟩
  have hSp : lenWidth w.length + 1 ≤ 2 * Nat.log2 (w.length + 1) + 2 := by
    have := nat_log2_mono (show w.length ≤ w.length + 1 by omega); unfold lenWidth; omega
  obtain ⟨k, s', hrun⟩ := dtmGuardEmpty_spec bEmpty w (2 * Nat.log2 (w.length + 1) + 2) (L w)
    (fun h0 => by have hw : w = [] := List.eq_nil_of_length_eq_zero h0; subst hw; exact hφ [])
    (fun hn => by
      obtain ⟨_, _, tN, htN, hLen⟩ := dtmComputeLen_lift (⟨0, by omega⟩ : Fin tTot) w
        (2 * Nat.log2 (w.length + 1) + 2) (initTMState tTot) hn (fun _ => Nat.zero_le _) hSp rfl rfl
        (initTMState_tapeBlank tTot _)
      rw [tapeVal_eq htN] at hLen
      let s1 := (initTMState tTot).setTape ⟨0, by omega⟩ (valTape (lenWidth w.length) w.length)
      have hInv : FODTCInv s1 (lenWidth w.length) (Fin.elim0 : Fin 0 → Fin w.length) :=
        ⟨rfl, fun _ => rfl, by simp [s1, TMState.setTape], fun i => i.elim0, fun j => by
          have hne : (⟨1 + 0 + j.val, by omega⟩ : Fin tTot) ≠ ⟨0, by omega⟩ := by
            intro h; simp [Fin.ext_iff] at h
          simp [s1, TMState.setTape, hne, tapeBlank_eq (initTMState_tapeBlank tTot _)]⟩
      obtain ⟨_, hEv⟩ :=
        compileFODTC_runs φ w (2 * Nat.log2 (w.length + 1) + 2) hn Fin.elim0 s1 hSp hInv
      rw [hφ w] at hEv; exact ⟨_, s1, dtmRuns_seq hLen hEv⟩)
  obtain ⟨qe, he⟩ := hrun; exact ⟨k, s'.withState qe, he⟩

/-! ## Section 2: `FO(TC) ⊆ NL` via Immerman–Szelepcsényi Inductive Counting -/

/-- Lifts a `dtmRuns` proof directly into `ntmRuns` on `M.toNTM`. -/
theorem dtmRuns_toNTM {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool} {S k : Nat}
    {s₁ s₂ : TMState t} {b : Bool} (h : dtmRuns M w S k s₁ s₂ b) :
    ntmRuns M.toNTM w S k s₁ s₂ b :=
  let ⟨qe, he⟩ := h; ⟨qe, (M.toNTM_exec_iff w S k _ _ b).mpr he⟩

/-- Nondeterministic coin-flip `NTM` returning either `true` or `false` without changing tapes. -/
def ntmFlip (t : Nat) := ntmChoose (dtmConst t true).toNTM (dtmConst t false).toNTM

/-- Introduction for `ntmFlip`. -/
theorem ntmRuns_flip {t : Nat} (b : Bool) (w : List Bool) (Sp : Nat) (s : TMState t)
    (hS : ∀ r, s.workHead r ≤ Sp) : ntmRuns (ntmFlip t) w Sp 1 s s b := by
  cases b with
  | true => exact ntmRuns_choose_left hS (dtmRuns_toNTM (dtmRuns_const true w Sp s hS))
  | false => exact ntmRuns_choose_right hS (dtmRuns_toNTM (dtmRuns_const false w Sp s hS))

private theorem ntmExec_head_le {Q : Type} {t : Nat} {M : NTM Q t} {w : List Bool} {Sp k : Nat}
    {c₁ c₂ : TMConfig Q t} {b : Bool} (h : M.Exec w Sp k c₁ c₂ b) : ∀ r, c₁.workHead r ≤ Sp := by
  cases h with | halt hS _ => exact hS | step hS _ _ => exact hS

private theorem fin1_fn_inj {α : Type} (f : Fin 1 → α) : ∀ i j : Fin 1, f i = f j → i = j :=
  fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega)

/-- Elimination for `ntmFlip`: preserves tape state identically. -/
theorem ntmRuns_flip_elim {t : Nat} {w : List Bool} {Sp k : Nat} {s₁ s₂ : TMState t} {b : Bool}
    (h : ntmRuns (ntmFlip t) w Sp k s₁ s₂ b) : s₁ = s₂ := by
  rcases ntmRuns_choose_elim h with ⟨k', h1⟩ | ⟨k', h2⟩
  · have hS : ∀ r, s₁.workHead r ≤ Sp := let ⟨_, hex⟩ := h1; ntmExec_head_le hex
    exact ((dtmRuns_toNTM_computes (dtmRuns_const true w Sp s₁ hS)).2 k' s₂ b h1).1.symm
  · have hS : ∀ r, s₁.workHead r ≤ Sp := let ⟨_, hex⟩ := h2; ntmExec_head_le hex
    exact ((dtmRuns_toNTM_computes (dtmRuns_const false w Sp s₁ hS)).2 k' s₂ b h2).1.symm

/-- Nondeterministic `k`-tuple existential search (two-sided `ntmComputes`). -/
def ntmTupleFind {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t) (M : NTM Q t) :=
  ntmSeq (dtmTupleZero nT ts).2.2.toNTM
    (ntmSeq
      (ntmWhile (ntmIte M (dtmConst t false).toNTM (ntmNeg (dtmTupleInc nT ts).2.2.toNTM))
        (dtmConst t true).toNTM)
      M)

/-- Runs `ntmTupleFind` then erases `ts`, returning `tupleAny n k P` and restoring `s`. -/
def ntmTupleExists {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t) (M : NTM Q t) :=
  ntmSaveOut (ntmTupleFind nT ts M) (dtmTupleErase ts).2.2.toNTM

/-- Nondeterministically guesses an arbitrary `k`-tuple onto `ts` (returning `false`). -/
def ntmGuessTuple {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t) :=
  ntmSeq (dtmTupleZero nT ts).2.2.toNTM (ntmWhile (ntmFlip t) (dtmTupleInc nT ts).2.2.toNTM)

/-- Explicit `FinStates` witness for `ntmGuessTuple`. -/
@[instance_reducible] def finGuessTuple {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t) :=
  finSeq (dtmTupleZero nT ts).2.1
    (finWhile (inferInstance : FinStates (Option (Unit ⊕ Unit))) (dtmTupleInc nT ts).2.1)

/-- Runs `B` once for each `u ∈ (Fin n)^k` in `lexIdx` order, resetting `ts` to `ofLexIdx 0`. -/
def ntmForAllTuples {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t) (B : NTM Q t) :=
  ntmSeq (dtmTupleZero nT ts).2.2.toNTM
    (ntmWhile (ntmSeq B (ntmNeg (dtmTupleInc nT ts).2.2.toNTM)) (dtmConst t true).toNTM)

/-- Explicit `FinStates` witness for `ntmForAllTuples`. -/
@[instance_reducible] def finForAllTuples {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (hB : FinStates Q) :=
  finSeq (dtmTupleZero nT ts).2.1
    (finWhile (finSeq hB (finNeg (dtmTupleInc nT ts).2.1)) (inferInstance : FinStates Unit))

/-- Two-sided correctness of `ntmTupleFind`. -/
theorem ntmTupleFind_computes {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (M : NTM Q t) (w : List Bool) (Sp W n : Nat) (s : TMState t) (hn : 0 < n)
    (P : Tuple n k → Bool) (hW : n < 2 ^ W)
    (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nT = 0) (htN : TapeVal (s.workTape nT) W n)
    (hpre : ∀ i, s.workHead (ts i) = 0 ∧ TapeReady (s.workTape (ts i)) W)
    (hM : ∀ u : Tuple n k, ntmComputes M w Sp (setTuple s W ts u) (setTuple s W ts u) (P u)) :
    ∃ u', P u' = tupleAny n k P ∧
      ntmComputes (ntmTupleFind nT ts M) w Sp s (setTuple s W ts u') (tupleAny n k P) := by
  obtain ⟨_, _, hz⟩ := dtmTupleZero_runs nT ts w Sp W n s hn hneN hinj hS hSp hN0 htN hpre
  let C := ntmIte M (dtmConst t false).toNTM (ntmNeg (dtmTupleInc nT ts).2.2.toNTM)
  have hloop : ∀ (rem : Nat), rem ≤ n ^ k → 0 < rem →
      (∀ idx < n ^ k - rem, P (ofLexIdx n hn k idx) = false) →
      ∃ u', P u' = tupleAny n k P ∧
        ntmComputes (ntmWhile C (dtmConst t true).toNTM) w Sp
          (setTuple s W ts (ofLexIdx n hn k (n ^ k - rem))) (setTuple s W ts u') false := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _ hprev
      let uCur := ofLexIdx n hn k (n ^ k - (r + 1))
      have hlex_cur : lexIdx uCur = n ^ k - (r + 1) := lexIdx_ofLexIdx hn (by omega)
      have hMu := hM uCur
      cases hPu : P uCur with
      | true =>
        rw [hPu] at hMu
        have hany : tupleAny n k P = true := (tupleAny_eq_true n k P).mpr ⟨uCur, hPu⟩
        exact ⟨uCur, hPu.trans hany.symm, ntmComputes_while_stop
          (ntmComputes_ite hMu (dtmRuns_toNTM_computes (dtmRuns_const false w Sp _ hS)))⟩
      | false =>
        rw [hPu] at hMu
        obtain ⟨_, _, hinc⟩ := dtmTupleInc_runs nT ts w Sp W n (setTuple s W ts uCur) hn uCur
          hneN hinj hS hSp hN0 (by rw [setTuple_other s W uCur (fun i => hneN i)]; exact htN)
          (fun i => ⟨(hpre i).1, by
            rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
        rw [setTuple_setTuple, hlex_cur] at hinc
        have hneg := ntmComputes_neg (s₂ := setTuple s W ts _) hS (dtmRuns_toNTM_computes hinc)
        cases r with
        | zero =>
          have hpow : 0 < n ^ k := Nat.pow_pos hn
          have hovf : n ^ k - (0 + 1) + 1 = n ^ k := by omega
          rw [hovf, decide_eq_true rfl, Bool.not_true, Nat.mod_self] at hneg
          have hall : ∀ idx < n ^ k, P (ofLexIdx n hn k idx) = false := fun idx hlt =>
            if heq : idx = n ^ k - 1 then heq ▸ hPu else hprev idx (by omega)
          have hany : tupleAny n k P = false := by
            cases ha : tupleAny n k P with
            | false => rfl
            | true =>
              obtain ⟨u, hu⟩ := (tupleAny_eq_true n k P).mp ha
              have hf := hall (lexIdx u) (lexIdx_lt u); rw [ofLexIdx_lexIdx hn u, hu] at hf; cases hf
          exact ⟨ofLexIdx n hn k 0, (hall 0 hpow).trans hany.symm,
            ntmComputes_while_stop (ntmComputes_ite hMu hneg)⟩
        | succ r' =>
          have hsub : (n ^ k - (r' + 1 + 1) + 1) % n ^ k = n ^ k - (r' + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [decide_eq_false (show n ^ k - (r' + 1 + 1) + 1 ≠ n ^ k by omega),
            Bool.not_false, hsub] at hneg
          obtain ⟨u', hP', hrest⟩ := ihr (by omega) (Nat.zero_lt_succ _) (fun idx hlt =>
            if heq : idx = n ^ k - (r' + 1 + 1) then heq ▸ hPu else hprev idx (by omega))
          exact ⟨u', hP', ntmComputes_while_step (ntmComputes_ite hMu hneg)
            (dtmRuns_toNTM_computes (dtmRuns_const true w Sp _ hS)) hrest⟩
  obtain ⟨u', hP', hL⟩ := hloop (n ^ k) (Nat.le_refl _) (Nat.pow_pos hn) (fun _ h => by omega)
  rw [Nat.sub_self] at hL
  have hMu' := hM u'; rw [hP'] at hMu'
  exact ⟨u', hP', ntmComputes_seq (dtmRuns_toNTM_computes hz) (ntmComputes_seq hL hMu')⟩

/-- Two-sided correctness of `ntmTupleExists`. -/
theorem ntmTupleExists_computes {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (M : NTM Q t) (w : List Bool) (Sp W n : Nat) (s : TMState t) (hn : 0 < n)
    (P : Tuple n k → Bool) (hW : n < 2 ^ W)
    (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nT = 0) (htN : TapeVal (s.workTape nT) W n)
    (hblk : ∀ i, s.workHead (ts i) = 0 ∧ s.workTape (ts i) = blankTape)
    (hM : ∀ u : Tuple n k, ntmComputes M w Sp (setTuple s W ts u) (setTuple s W ts u) (P u)) :
    ntmComputes (ntmTupleExists nT ts M) w Sp s s (tupleAny n k P) := by
  obtain ⟨u', _, hF⟩ := ntmTupleFind_computes nT ts M w Sp W n s hn P hW hneN hinj hS hSp hN0 htN
    (fun i => ⟨(hblk i).1, (hblk i).2 ▸ tapeBlank_ready blankTape_spec W⟩) hM
  obtain ⟨_, _, hE⟩ := dtmTupleErase_runs ts w Sp W (setTuple s W ts u')
    (fun i j => decide (((u' i).val / 2 ^ j.val) % 2 = 1)) hinj hS hSp
    (fun i => ⟨(hblk i).1, by
      rw [setTuple_at hinj]; exact (valTape_spec (Nat.lt_trans (u' i).isLt hW)).2⟩)
  rw [eraseTuple_setTuple s W u' (fun i => (hblk i).2)] at hE
  exact ntmComputes_saveOut hS hF (dtmRuns_toNTM_computes hE)

/-- Completeness of `ntmGuessTuple`: every `u ∈ (Fin n)^k` can be guessed. -/
theorem ntmGuessTuple_complete {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (w : List Bool) (Sp W n : Nat) (s : TMState t) (hn : 0 < n) (hW : n < 2 ^ W)
    (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nT = 0) (htN : TapeVal (s.workTape nT) W n)
    (hpre : ∀ i, s.workHead (ts i) = 0 ∧ TapeReady (s.workTape (ts i)) W) (u : Tuple n k) :
    ∃ steps, ntmRuns (ntmGuessTuple nT ts) w Sp steps s (setTuple s W ts u) false := by
  obtain ⟨_, _, hz⟩ := dtmTupleZero_runs nT ts w Sp W n s hn hneN hinj hS hSp hN0 htN hpre
  have hsteps : ∀ (m : Nat) (cur : Tuple n k),
      ∃ st, ntmRuns (ntmWhile (ntmFlip t) (dtmTupleInc nT ts).2.2.toNTM) w Sp st
        (setTuple s W ts cur) (setTuple s W ts (ofLexIdx n hn k ((lexIdx cur + m) % n ^ k)))
        false := by
    intro m; induction m with
    | zero =>
      intro cur
      rw [Nat.add_zero, Nat.mod_eq_of_lt (lexIdx_lt cur), ofLexIdx_lexIdx hn cur]
      exact ⟨_, ntmRuns_while_stop (ntmRuns_flip false w Sp _ hS)⟩
    | succ m ihm =>
      intro cur
      obtain ⟨_, _, hinc⟩ := dtmTupleInc_runs nT ts w Sp W n (setTuple s W ts cur) hn cur
        hneN hinj hS hSp hN0 (by rw [setTuple_other s W cur (fun i => hneN i)]; exact htN)
        (fun i => ⟨(hpre i).1, by
          rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (cur i).isLt hW)⟩)
      rw [setTuple_setTuple] at hinc
      let next := ofLexIdx n hn k ((lexIdx cur + 1) % n ^ k)
      obtain ⟨stR, hR⟩ := ihm next
      have hidx : (lexIdx next + m) % n ^ k = (lexIdx cur + (m + 1)) % n ^ k := by
        have h1 : lexIdx next = (lexIdx cur + 1) % n ^ k :=
          lexIdx_ofLexIdx hn (Nat.mod_lt _ (Nat.pow_pos hn))
        rw [h1, Nat.mod_add_mod, show lexIdx cur + 1 + m = lexIdx cur + (m + 1) by omega]
      rw [hidx] at hR
      exact ⟨_, ntmRuns_while_step (ntmRuns_flip true w Sp _ hS) (dtmRuns_toNTM hinc) hR⟩
  obtain ⟨stW, hWrun⟩ := hsteps (lexIdx u) (ofLexIdx n hn k 0)
  rw [lexIdx_ofLexIdx hn (Nat.pow_pos hn), Nat.zero_add, Nat.mod_eq_of_lt (lexIdx_lt u),
    ofLexIdx_lexIdx hn u] at hWrun
  exact ⟨_, ntmRuns_ite (dtmRuns_toNTM hz) hWrun⟩

/-- Soundness of `ntmGuessTuple`: every halting run produces some valid `u ∈ (Fin n)^k` and `false`. -/
theorem ntmGuessTuple_sound {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (w : List Bool) (Sp W n : Nat) (s s' : TMState t) (steps : Nat) (b : Bool) (hn : 0 < n)
    (hW : n < 2 ^ W) (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nT = 0) (htN : TapeVal (s.workTape nT) W n)
    (hpre : ∀ i, s.workHead (ts i) = 0 ∧ TapeReady (s.workTape (ts i)) W)
    (hrun : ntmRuns (ntmGuessTuple nT ts) w Sp steps s s' b) :
    b = false ∧ ∃ u : Tuple n k, s' = setTuple s W ts u := by
  obtain ⟨_, _, hz⟩ := dtmTupleZero_runs nT ts w Sp W n s hn hneN hinj hS hSp hN0 htN hpre
  obtain ⟨k1, k2, sm, bm, r1, r2⟩ := ntmRuns_ite_elim hrun
  have ⟨hsm, hbm⟩ := (dtmRuns_toNTM_computes hz).2 k1 sm bm r1; subst hsm; subst hbm
  have haux : ∀ (st : Nat) (u : Tuple n k),
      ntmRuns (ntmWhile (ntmFlip t) (dtmTupleInc nT ts).2.2.toNTM) w Sp st
        (setTuple s W ts u) s' b → b = false ∧ ∃ u' : Tuple n k, s' = setTuple s W ts u' := by
    intro st; induction st using Nat.strongRecOn with
    | ind st ih =>
      intro u hr
      rcases ntmRuns_while_elim hr with ⟨hb, hC⟩ | ⟨kC, kB, kR, s2, s3, bB, hC, hB, hR, hlt⟩
      · have hs2 := ntmRuns_flip_elim hC; exact ⟨hb, u, hs2.symm⟩
      · have hs2 := ntmRuns_flip_elim hC; subst hs2
        obtain ⟨_, _, hinc⟩ := dtmTupleInc_runs nT ts w Sp W n (setTuple s W ts u) hn u
          hneN hinj hS hSp hN0 (by rw [setTuple_other s W u (fun i => hneN i)]; exact htN)
          (fun i => ⟨(hpre i).1, by
            rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (u i).isLt hW)⟩)
        rw [setTuple_setTuple] at hinc
        have ⟨hs3, _⟩ := (dtmRuns_toNTM_computes hinc).2 kB s3 bB hB; subst hs3
        exact ih kR hlt _ hR
  exact haux k2 (ofLexIdx n hn k 0) r2

/-- Completeness of `ntmForAllTuples` along a deterministic witness trajectory `f : Nat → TMState t`. -/
theorem ntmForAllTuples_complete {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (B : NTM Q t) (w : List Bool) (Sp W n : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j) (hSp : W + 1 ≤ Sp)
    (f : Nat → TMState t)
    (hS : ∀ idx ≤ n ^ k, ∀ r, (f idx).workHead r ≤ Sp)
    (hN : ∀ idx ≤ n ^ k, (f idx).workHead nT = 0 ∧ TapeVal ((f idx).workTape nT) W n)
    (hts : ∀ idx ≤ n ^ k, ∀ i, (f idx).workHead (ts i) = 0)
    (hpre0 : ∀ i, TapeReady ((f 0).workTape (ts i)) W)
    (hB : ∀ idx < n ^ k, ∃ st b,
      ntmRuns B w Sp st (setTuple (f idx) W ts (ofLexIdx n hn k idx))
        (setTuple (f (idx + 1)) W ts (ofLexIdx n hn k idx)) b) :
    ∃ steps, ntmRuns (ntmForAllTuples nT ts B) w Sp steps (f 0)
      (setTuple (f (n ^ k)) W ts (ofLexIdx n hn k 0)) false := by
  obtain ⟨_, _, hz⟩ := dtmTupleZero_runs nT ts w Sp W n (f 0) hn hneN hinj (hS 0 (Nat.zero_le _))
    hSp (hN 0 (Nat.zero_le _)).1 (hN 0 (Nat.zero_le _)).2 (fun i => ⟨hts 0 (Nat.zero_le _) i, hpre0 i⟩)
  let C := ntmSeq B (ntmNeg (dtmTupleInc nT ts).2.2.toNTM)
  have hloop : ∀ (rem : Nat), rem ≤ n ^ k → 0 < rem →
      ∃ st, ntmRuns (ntmWhile C (dtmConst t true).toNTM) w Sp st
        (setTuple (f (n ^ k - rem)) W ts (ofLexIdx n hn k (n ^ k - rem)))
        (setTuple (f (n ^ k)) W ts (ofLexIdx n hn k 0)) false := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _
      let idx := n ^ k - (r + 1)
      have hidx_lt : idx < n ^ k := by omega
      let uCur := ofLexIdx n hn k idx
      obtain ⟨stB, bB, hBr⟩ := hB idx hidx_lt
      obtain ⟨_, _, hinc⟩ := dtmTupleInc_runs nT ts w Sp W n (setTuple (f (idx + 1)) W ts uCur)
        hn uCur hneN hinj (hS (idx + 1) (by omega)) hSp (hN (idx + 1) (by omega)).1
        (by rw [setTuple_other _ _ _ (fun i => hneN i)]; exact (hN (idx + 1) (by omega)).2)
        (fun i => ⟨hts (idx + 1) (by omega) i, by
          rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
      rw [setTuple_setTuple, lexIdx_ofLexIdx hn hidx_lt] at hinc
      have hneg := (ntmComputes_neg (s₂ := setTuple (f (idx + 1)) W ts _)
        (hS (idx + 1) (by omega)) (dtmRuns_toNTM_computes hinc)).1
      obtain ⟨stN, hNr⟩ := hneg
      have hCr := ntmRuns_ite hBr (by cases bB <;> exact hNr)
      cases r with
      | zero =>
        have hpow : 0 < n ^ k := Nat.pow_pos hn
        have hovf : idx + 1 = n ^ k := by omega
        rw [hovf, decide_eq_true rfl, Bool.not_true, Nat.mod_self] at hCr
        exact ⟨_, ntmRuns_while_stop hCr⟩
      | succ r' =>
        have hsub : idx + 1 = n ^ k - (r' + 1) := by omega
        have hmod : (idx + 1) % n ^ k = n ^ k - (r' + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [decide_eq_false (show idx + 1 ≠ n ^ k by omega), Bool.not_false, hmod, hsub] at hCr
        obtain ⟨stR, hRr⟩ := ihr (by omega) (Nat.zero_lt_succ _)
        exact ⟨_, ntmRuns_while_step hCr
          (dtmRuns_toNTM (dtmRuns_const true w Sp _ (hS (n ^ k - (r' + 1)) (by omega)))) hRr⟩
  obtain ⟨stW, hWr⟩ := hloop (n ^ k) (Nat.le_refl _) (Nat.pow_pos hn)
  rw [Nat.sub_self] at hWr
  exact ⟨_, ntmRuns_ite (dtmRuns_toNTM hz) hWr⟩

/-- Soundness of `ntmForAllTuples` preserving an arbitrary step invariant `Inv : Nat → TMState t → Prop`. -/
theorem ntmForAllTuples_sound {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (B : NTM Q t) (w : List Bool) (Sp W n : Nat) (s₀ sEnd : TMState t) (steps : Nat) (out : Bool)
    (hn : 0 < n) (hW : n < 2 ^ W) (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hSp : W + 1 ≤ Sp) (Inv : Nat → TMState t → Prop) (hInv0 : Inv 0 s₀)
    (hInvSt : ∀ idx s, idx ≤ n ^ k → Inv idx s →
      (∀ r, s.workHead r ≤ Sp) ∧ s.workHead nT = 0 ∧ TapeVal (s.workTape nT) W n ∧
      (∀ i, s.workHead (ts i) = 0))
    (hpre0 : ∀ i, TapeReady (s₀.workTape (ts i)) W)
    (hB : ∀ idx < n ^ k, ∀ st s1 s2 b, Inv idx s1 →
      ntmRuns B w Sp st (setTuple s1 W ts (ofLexIdx n hn k idx)) s2 b →
      ∃ s1', s2 = setTuple s1' W ts (ofLexIdx n hn k idx) ∧ Inv (idx + 1) s1')
    (hrun : ntmRuns (ntmForAllTuples nT ts B) w Sp steps s₀ sEnd out) :
    out = false ∧ ∃ s1', sEnd = setTuple s1' W ts (ofLexIdx n hn k 0) ∧ Inv (n ^ k) s1' := by
  have h0 := hInvSt 0 s₀ (Nat.zero_le _) hInv0
  obtain ⟨_, _, hz⟩ := dtmTupleZero_runs nT ts w Sp W n s₀ hn hneN hinj h0.1 hSp h0.2.1 h0.2.2.1
    (fun i => ⟨h0.2.2.2 i, hpre0 i⟩)
  obtain ⟨k1, k2, sm, bm, r1, r2⟩ := ntmRuns_ite_elim hrun
  have ⟨hsm, hbm⟩ := (dtmRuns_toNTM_computes hz).2 k1 sm bm r1; subst hsm; subst hbm
  let C := ntmSeq B (ntmNeg (dtmTupleInc nT ts).2.2.toNTM)
  have hloop : ∀ (rem : Nat), rem ≤ n ^ k → 0 < rem → ∀ (st : Nat) (s1 : TMState t),
      Inv (n ^ k - rem) s1 →
      ntmRuns (ntmWhile C (dtmConst t true).toNTM) w Sp st
        (setTuple s1 W ts (ofLexIdx n hn k (n ^ k - rem))) sEnd out →
      out = false ∧ ∃ s1', sEnd = setTuple s1' W ts (ofLexIdx n hn k 0) ∧ Inv (n ^ k) s1' := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _ st s1 hI1 hWrun
      let idx := n ^ k - (r + 1)
      have hidx_lt : idx < n ^ k := by omega
      let uCur := ofLexIdx n hn k idx
      have hstepCond : ∀ kC s2 bC, ntmRuns C w Sp kC (setTuple s1 W ts uCur) s2 bC →
          ∃ s1', Inv (idx + 1) s1' ∧
            s2 = setTuple s1' W ts (ofLexIdx n hn k ((idx + 1) % n ^ k)) ∧
            bC = !decide (idx + 1 = n ^ k) := by
        intro kC s2 bC hCr
        obtain ⟨kB, kN, sB, bB, rB, rN⟩ := ntmRuns_ite_elim hCr
        obtain ⟨s1', hsB, hI1'⟩ := hB idx hidx_lt kB s1 sB bB hI1 rB; subst hsB
        have hSt1' := hInvSt (idx + 1) s1' (by omega) hI1'
        obtain ⟨_, _, hinc⟩ := dtmTupleInc_runs nT ts w Sp W n (setTuple s1' W ts uCur) hn uCur
          hneN hinj hSt1'.1 hSp hSt1'.2.1
          (by rw [setTuple_other _ _ _ (fun i => hneN i)]; exact hSt1'.2.2.1)
          (fun i => ⟨hSt1'.2.2.2 i, by
            rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
        rw [setTuple_setTuple, lexIdx_ofLexIdx hn hidx_lt] at hinc
        have hnegC := ntmComputes_neg (s₂ := setTuple s1' W ts _) hSt1'.1 (dtmRuns_toNTM_computes hinc)
        have ⟨hs2, hbC⟩ := hnegC.2 kN s2 bC (by cases bB <;> exact rN)
        exact ⟨s1', hI1', hs2, hbC⟩
      rcases ntmRuns_while_elim hWrun with ⟨hout, hCr⟩ | ⟨kC, kB, kR, s2, s3, bB, hCr, hBr, hRr, _⟩
      · obtain ⟨s1', hI1', hs2, hbF⟩ := hstepCond st sEnd false hCr
        cases r with
        | zero =>
          have hpow : 0 < n ^ k := Nat.pow_pos hn
          have hovf : idx + 1 = n ^ k := by omega
          rw [hovf, Nat.mod_self] at hs2; rw [hovf] at hI1'
          exact ⟨hout, s1', hs2, hI1'⟩
        | succ r' =>
          rw [decide_eq_false (show idx + 1 ≠ n ^ k by omega), Bool.not_false] at hbF; cases hbF
      · obtain ⟨s1', hI1', hs2, hbT⟩ := hstepCond kC s2 true hCr; subst hs2
        cases r with
        | zero =>
          have hpow : 0 < n ^ k := Nat.pow_pos hn
          have hovf : idx + 1 = n ^ k := by omega
          rw [hovf, decide_eq_true rfl, Bool.not_true] at hbT; cases hbT
        | succ r' =>
          have hSt1' := hInvSt (idx + 1) s1' (by omega) hI1'
          have ⟨hs3, _⟩ :=
            (dtmRuns_toNTM_computes (dtmRuns_const true w Sp
              (setTuple s1' W ts (ofLexIdx n hn k ((idx + 1) % n ^ k))) hSt1'.1)).2 kB s3 bB hBr
          subst hs3
          have hsub : idx + 1 = n ^ k - (r' + 1) := by omega
          have hmod : (idx + 1) % n ^ k = n ^ k - (r' + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod] at hRr; rw [hsub] at hI1'
          exact ihr (by omega) (Nat.zero_lt_succ _) kR s1' hI1' hRr
  have hres := hloop (n ^ k) (Nat.le_refl _) (Nat.pow_pos hn) k2 s₀ (by simpa using hInv0)
    (by simpa [Nat.sub_self] using r2)
  exact hres

/-- Two-sided deterministic-state specialization of `ntmForAllTuples`. -/
theorem ntmForAllTuples_computes {Q : Type} {t k : Nat} (nT : Fin t) (ts : Fin k → Fin t)
    (B : NTM Q t) (w : List Bool) (Sp W n : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (hneN : ∀ i, nT ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j) (hSp : W + 1 ≤ Sp)
    (f : Nat → TMState t) (bOut : Nat → Bool)
    (hS : ∀ idx ≤ n ^ k, ∀ r, (f idx).workHead r ≤ Sp)
    (hN : ∀ idx ≤ n ^ k, (f idx).workHead nT = 0 ∧ TapeVal ((f idx).workTape nT) W n)
    (hts : ∀ idx ≤ n ^ k, ∀ i, (f idx).workHead (ts i) = 0)
    (hpre0 : ∀ i, TapeReady ((f 0).workTape (ts i)) W)
    (hB : ∀ idx < n ^ k, ntmComputes B w Sp (setTuple (f idx) W ts (ofLexIdx n hn k idx))
      (setTuple (f (idx + 1)) W ts (ofLexIdx n hn k idx)) (bOut idx)) :
    ntmComputes (ntmForAllTuples nT ts B) w Sp (f 0)
      (setTuple (f (n ^ k)) W ts (ofLexIdx n hn k 0)) false := by
  refine ⟨ntmForAllTuples_complete nT ts B w Sp W n hn hW hneN hinj hSp f hS hN hts hpre0
    (fun idx hlt => let ⟨st, hr⟩ := (hB idx hlt).1; ⟨st, bOut idx, hr⟩), ?_⟩
  intro st sEnd out hrun
  obtain ⟨hout, s1', hsEnd, hEq⟩ := ntmForAllTuples_sound nT ts B w Sp W n (f 0) sEnd st out hn hW
    hneN hinj hSp (fun idx s => s = f idx) rfl
    (fun idx s hle heq => heq ▸ ⟨hS idx hle, (hN idx hle).1, (hN idx hle).2, hts idx hle⟩) hpre0
    (fun idx hlt stB s1 s2 b h1 rB => by
      subst h1; have ⟨hs2, _⟩ := (hB idx hlt).2 stB s2 b rB; exact ⟨f (idx + 1), hs2, rfl⟩)
    hrun
  subst hEq; exact ⟨hsEnd, hout⟩

/-- Decidable bounded-distance reachability `reachLeB E d s v`. -/
def reachLeB {n k : Nat} (E : Tuple n k → Tuple n k → Bool) :
    Nat → Tuple n k → Tuple n k → Bool
  | 0, s, v => tupleEq s v
  | d + 1, s, v => reachLeB E d s v || tupleAny n k (fun u => reachLeB E d s u && E u v)

/-- `reachLeB E d s v = true ↔ ReachLe (fun a b => E a b = true) d s v`. -/
theorem reachLeB_eq_true {n k : Nat} (E : Tuple n k → Tuple n k → Bool) :
    ∀ (d : Nat) (s v : Tuple n k),
      reachLeB E d s v = true ↔ ReachLe (fun a b => E a b = true) d s v
  | 0, s, v => tupleEq_eq_true s v
  | d + 1, s, v => by
    simp only [reachLeB, ReachLe, Bool.or_eq_true, tupleAny_eq_true, Bool.and_eq_true,
      reachLeB_eq_true E d]

/-- `ReachLe` in `≤ d` steps coincides with existence of an `ExactPath` of length `j ≤ d`. -/
theorem reachLe_iff_exists_exactPath {α : Type} {E : α → α → Prop} :
    ∀ {d : Nat} {s v : α}, ReachLe E d s v ↔ ∃ j ≤ d, ExactPath E j s v
  | 0, s, v => ⟨fun h => ⟨0, Nat.le_refl 0, h⟩, fun ⟨j, hj, h⟩ => by
      cases j with | zero => exact h | succ _ => omega⟩
  | d + 1, s, v => by
    constructor
    · rintro (h | ⟨z, hz, hzv⟩)
      · obtain ⟨j, hj, hp⟩ := (reachLe_iff_exists_exactPath (d := d)).mp h
        exact ⟨j, by omega, hp⟩
      · obtain ⟨j, hj, hp⟩ := (reachLe_iff_exists_exactPath (d := d)).mp hz
        have hsnoc : ∀ {m : Nat} {a b c : α}, ExactPath E m a b → E b c → ExactPath E (m + 1) a c := by
          intro m; induction m with
          | zero => intro a b c hab hbc; exact ⟨c, hab ▸ hbc, rfl⟩
          | succ m ihm => intro a b c ⟨w, haw, hwb⟩ hbc; exact ⟨w, haw, ihm hwb hbc⟩
        exact ⟨j + 1, by omega, hsnoc hp hzv⟩
    · rintro ⟨j, hj, hp⟩
      by_cases hle : j ≤ d
      · exact Or.inl ((reachLe_iff_exists_exactPath (d := d)).mpr ⟨j, hle, hp⟩)
      · have hjeq : j = d + 1 := by omega
        subst hjeq
        have hsplit : ∀ {m : Nat} {a b : α}, ExactPath E (m + 1) a b →
            ∃ c, ExactPath E m a c ∧ E c b := by
          intro m; induction m with
          | zero => intro a b ⟨c, hac, hcb⟩; exact ⟨a, rfl, hcb ▸ hac⟩
          | succ m ihm =>
            intro a b ⟨w, haw, hwb⟩; obtain ⟨c, hwc, hcb⟩ := ihm hwb; exact ⟨c, ⟨w, haw, hwc⟩, hcb⟩
        obtain ⟨c, hac, hcb⟩ := hsplit hp
        exact Or.inr ⟨c, (reachLe_iff_exists_exactPath (d := d)).mpr ⟨d, Nat.le_refl d, hac⟩, hcb⟩

/-- Number of tuples `u` with `lexIdx u < m` satisfying `P u = true`. -/
def prefixCount {n k : Nat} (hn : 0 < n) (P : Tuple n k → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => prefixCount hn P m + if P (ofLexIdx n hn k m) then 1 else 0

/-- `prefixCount` is bounded by `m`. -/
theorem prefixCount_le {n k : Nat} (hn : 0 < n) (P : Tuple n k → Bool) :
    ∀ m, prefixCount hn P m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    unfold prefixCount; have := prefixCount_le hn P m
    cases P (ofLexIdx n hn k m) <;> simp <;> omega

/-- Total number of `k`-tuples reachable from `s` in `≤ d` `E`-steps. -/
def reachLeCount {n k : Nat} (hn : 0 < n) (E : Tuple n k → Tuple n k → Bool) (d : Nat)
    (s : Tuple n k) : Nat :=
  prefixCount hn (reachLeB E d s) (n ^ k)

/-- At distance `0`, `reachLeCount = 1` (only `s` itself is reachable). -/
theorem reachLeCount_zero {n k : Nat} (hn : 0 < n) (E : Tuple n k → Tuple n k → Bool)
    (s : Tuple n k) : reachLeCount hn E 0 s = 1 := by
  have haux : ∀ m ≤ n ^ k,
      prefixCount hn (reachLeB E 0 s) m = if lexIdx s < m then 1 else 0 := by
    intro m; induction m with
    | zero => intro _; simp [prefixCount]
    | succ m ihm =>
      intro hm
      have hprev := ihm (by omega)
      unfold prefixCount; rw [hprev]
      by_cases heq : lexIdx s = m
      · have htrue : reachLeB E 0 s (ofLexIdx n hn k m) = true := by
          rw [reachLeB_eq_true, ReachLe, ← heq, ofLexIdx_lexIdx hn s]
        simp [htrue, heq]
      · have hfalse : reachLeB E 0 s (ofLexIdx n hn k m) = false := by
          cases h : reachLeB E 0 s (ofLexIdx n hn k m) with
          | false => rfl
          | true =>
            have hs : s = ofLexIdx n hn k m := (reachLeB_eq_true E 0 s _).mp h
            have hlex := congrArg lexIdx hs
            rw [lexIdx_ofLexIdx hn (by omega)] at hlex; exact absurd hlex heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hlt : lexIdx s < m
        · simp [hlt, show lexIdx s < m + 1 by omega]
        · simp [hlt, show ¬(lexIdx s < m + 1) by omega]
  unfold reachLeCount; rw [haux (n ^ k) (Nat.le_refl _), ite_eq_left_of_eq_true _ _ (eq_true (lexIdx_lt s))]

/-- Scratch-tape count required by `compileFOTC φ`. -/
@[reducible] def fotcExtra : ∀ {m : Nat}, FOTCForm m → Nat
  | _, .tt => 0
  | _, .ff => 0
  | _, .input _ => 1
  | _, .eq _ _ => 0
  | _, .lt _ _ => 0
  | _, .not φ => fotcExtra φ
  | _, .and φ ψ => max (fotcExtra φ) (fotcExtra ψ)
  | _, .or φ ψ => max (fotcExtra φ) (fotcExtra ψ)
  | _, .ex φ => 1 + fotcExtra φ
  | _, .all φ => 1 + fotcExtra φ
  | _, .tc k φ _ _ => 11 * k + 6 + fotcExtra φ

/-! ### Section 2.2: Modular Immerman–Szelepcsényi `TC` Subroutines -/

private abbrev tcTot (m k e : Nat) : Nat := 1 + m + (11 * k + 6 + e)
private abbrev tcNT (m k e : Nat) : Fin (tcTot m k e) := ⟨0, by unfold tcTot; omega⟩
private abbrev tcCurT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + i.val, by unfold tcTot; omega⟩
private abbrev tcTgtT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + k + i.val, by unfold tcTot; omega⟩
private abbrev tcDistT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + 2 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcVT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + 3 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcUT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + 4 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcWalkT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + 5 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcNextT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + 6 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcStepT (m k e : Nat) (i : Fin k) : Fin (tcTot m k e) := ⟨1 + m + 7 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcCntT (m k e : Nat) (i : Fin (k + 1)) : Fin (tcTot m k e) :=
  ⟨1 + m + 8 * k + i.val, by unfold tcTot; omega⟩
private abbrev tcCntNextT (m k e : Nat) (i : Fin (k + 1)) : Fin (tcTot m k e) :=
  ⟨1 + m + 9 * k + 1 + i.val, by unfold tcTot; omega⟩
private abbrev tcSeenT (m k e : Nat) (i : Fin (k + 1)) : Fin (tcTot m k e) :=
  ⟨1 + m + 10 * k + 2 + i.val, by unfold tcTot; omega⟩
private abbrev tcFoundT (m k e : Nat) (_ : Fin 1) : Fin (tcTot m k e) := ⟨1 + m + 11 * k + 3, by unfold tcTot; omega⟩
private abbrev tcAnsT (m k e : Nat) (_ : Fin 1) : Fin (tcTot m k e) := ⟨1 + m + 11 * k + 4, by unfold tcTot; omega⟩
private abbrev tcZeroT (m k e : Nat) (_ : Fin 1) : Fin (tcTot m k e) := ⟨1 + m + 11 * k + 5, by unfold tcTot; omega⟩

private def tcFEdgeWN (m k ex : Nat) : Fin (1 + (m + k + k) + ex) → Fin (tcTot m k ex) := fun i =>
  if h1 : i.val < 1 + m then ⟨i.val, by unfold tcTot; omega⟩
  else if h2 : i.val < 1 + m + k then ⟨1 + m + 5 * k + (i.val - (1 + m)), by unfold tcTot; omega⟩
  else if h3 : i.val < 1 + m + k + k then ⟨1 + m + 6 * k + (i.val - (1 + m + k)), by unfold tcTot; omega⟩
  else ⟨1 + m + 11 * k + 6 + (i.val - (1 + m + k + k)), by unfold tcTot; omega⟩

private def tcFEdgeUV (m k ex : Nat) : Fin (1 + (m + k + k) + ex) → Fin (tcTot m k ex) := fun i =>
  if h1 : i.val < 1 + m then ⟨i.val, by unfold tcTot; omega⟩
  else if h2 : i.val < 1 + m + k then ⟨1 + m + 4 * k + (i.val - (1 + m)), by unfold tcTot; omega⟩
  else if h3 : i.val < 1 + m + k + k then ⟨1 + m + 3 * k + (i.val - (1 + m + k)), by unfold tcTot; omega⟩
  else ⟨1 + m + 11 * k + 6 + (i.val - (1 + m + k + k)), by unfold tcTot; omega⟩

private theorem tcFEdgeWN_inj (m k ex : Nat) :
    ∀ a b, tcFEdgeWN m k ex a = tcFEdgeWN m k ex b → a = b := fun ⟨a, _⟩ ⟨b, _⟩ h => by
  simp only [tcFEdgeWN] at h
  by_cases a1 : a < 1 + m <;> by_cases b1 : b < 1 + m <;>
  by_cases a2 : a < 1 + m + k <;> by_cases b2 : b < 1 + m + k <;>
  by_cases a3 : a < 1 + m + k + k <;> by_cases b3 : b < 1 + m + k + k <;>
    simp [a1, b1, a2, b2, a3, b3, Fin.ext_iff] at h ⊢ <;> omega

private theorem tcFEdgeUV_inj (m k ex : Nat) :
    ∀ a b, tcFEdgeUV m k ex a = tcFEdgeUV m k ex b → a = b := fun ⟨a, _⟩ ⟨b, _⟩ h => by
  simp only [tcFEdgeUV] at h
  by_cases a1 : a < 1 + m <;> by_cases b1 : b < 1 + m <;>
  by_cases a2 : a < 1 + m + k <;> by_cases b2 : b < 1 + m + k <;>
  by_cases a3 : a < 1 + m + k + k <;> by_cases b3 : b < 1 + m + k + k <;>
    simp [a1, b1, a2, b2, a3, b3, Fin.ext_iff] at h ⊢ <;> omega

private def tcSetFlag (m k ex : Nat) (flT : Fin 1 → Fin (tcTot m k ex)) :=
  ntmSeq (dtmTupleZero (tcNT m k ex) flT).2.2.toNTM (dtmTupleInc (tcNT m k ex) flT).2.2.toNTM

@[instance_reducible] private def finTCSetFlag (m k ex : Nat) (flT : Fin 1 → Fin (tcTot m k ex)) :=
  finSeq (dtmTupleZero (tcNT m k ex) flT).2.1 (dtmTupleInc (tcNT m k ex) flT).2.1

private def tcVerifyM {Q : Type} (m k ex : Nat) (M_wn : NTM Q (tcTot m k ex)) :=
  let nT := tcNT m k ex; let curT := tcCurT m k ex; let distT := tcDistT m k ex
  let uT := tcUT m k ex; let walkT := tcWalkT m k ex; let nextT := tcNextT m k ex
  let stepT := tcStepT m k ex; let tTot := tcTot m k ex
  let M_vCond := ntmIte (dtmTupleEq walkT uT).2.2.toNTM (dtmConst tTot false).toNTM
    (ntmNeg (dtmTupleEq stepT distT).2.2.toNTM)
  let M_vBody := ntmSeq (ntmGuessTuple nT nextT)
    (ntmIte M_wn
      (ntmSeq (dtmTupleCopy nextT walkT).2.2.toNTM
        (ntmSeq (dtmTupleErase nextT).2.2.toNTM (dtmTupleInc nT stepT).2.2.toNTM))
      (ntmAbort tTot))
  ntmSeq (dtmTupleCopy curT walkT).2.2.toNTM
    (ntmSeq (dtmTupleZero nT stepT).2.2.toNTM
      (ntmSeq (ntmWhile M_vCond M_vBody)
        (ntmIte (dtmTupleEq walkT uT).2.2.toNTM
          (ntmSeq (dtmTupleErase walkT).2.2.toNTM (dtmTupleErase stepT).2.2.toNTM)
          (ntmAbort tTot))))

@[instance_reducible] private def finTCVerify {Q : Type} (m k ex : Nat) (hQ : FinStates Q) :=
  let nT := tcNT m k ex; let curT := tcCurT m k ex; let distT := tcDistT m k ex
  let uT := tcUT m k ex; let walkT := tcWalkT m k ex; let nextT := tcNextT m k ex
  let stepT := tcStepT m k ex
  let h_vCond := finIte (dtmTupleEq walkT uT).2.1 (inferInstance : FinStates Unit)
    (finNeg (dtmTupleEq stepT distT).2.1)
  let h_vBody := finSeq (finGuessTuple nT nextT)
    (finIte hQ (finSeq (dtmTupleCopy nextT walkT).2.1
      (finSeq (dtmTupleErase nextT).2.1 (dtmTupleInc nT stepT).2.1))
      (inferInstance : FinStates Unit))
  finSeq (dtmTupleCopy curT walkT).2.1
    (finSeq (dtmTupleZero nT stepT).2.1
      (finSeq (finWhile h_vCond h_vBody)
        (finIte (dtmTupleEq walkT uT).2.1
          (finSeq (dtmTupleErase walkT).2.1 (dtmTupleErase stepT).2.1)
          (inferInstance : FinStates Unit))))

private def tcStepTestM {Q : Type} (m k ex : Nat)
    (M_wn M_uv : NTM Q (tcTot m k ex)) :=
  let nT := tcNT m k ex; let vT := tcVT m k ex; let uT := tcUT m k ex
  let cntT := tcCntT m k ex; let seenT := tcSeenT m k ex; let foundT := tcFoundT m k ex
  let zeroT := tcZeroT m k ex; let tTot := tcTot m k ex
  let M_uStep := ntmIte (ntmFlip tTot)
    (ntmSeq (tcVerifyM m k ex M_wn)
      (ntmIte (dtmTupleInc nT seenT).2.2.toNTM (ntmAbort tTot)
        (ntmIte (dtmTupleEq uT vT).2.2.toNTM (tcSetFlag m k ex foundT)
          (ntmIte M_uv (tcSetFlag m k ex foundT) (dtmConst tTot true).toNTM))))
    (dtmConst tTot true).toNTM
  ntmSeq (dtmTupleZero nT seenT).2.2.toNTM
    (ntmSeq (dtmTupleZero nT foundT).2.2.toNTM
      (ntmSeq (ntmForAllTuples nT uT M_uStep)
        (ntmIte (dtmTupleEq seenT cntT).2.2.toNTM
          (ntmSaveOut (ntmNeg (dtmTupleEq foundT zeroT).2.2.toNTM)
            (ntmSeq (dtmTupleErase uT).2.2.toNTM
              (ntmSeq (dtmTupleErase seenT).2.2.toNTM (dtmTupleErase foundT).2.2.toNTM)))
          (ntmAbort tTot))))

@[instance_reducible] private def finTCStepTest {Q : Type} (m k ex : Nat) (hQ : FinStates Q) :=
  let nT := tcNT m k ex; let vT := tcVT m k ex; let uT := tcUT m k ex
  let cntT := tcCntT m k ex; let seenT := tcSeenT m k ex; let foundT := tcFoundT m k ex
  let zeroT := tcZeroT m k ex
  let h_uStep := finIte (inferInstance : FinStates (Option (Unit ⊕ Unit)))
    (finSeq (finTCVerify m k ex hQ)
      (finIte (dtmTupleInc nT seenT).2.1 (inferInstance : FinStates Unit)
        (finIte (dtmTupleEq uT vT).2.1 (finTCSetFlag m k ex foundT)
          (finIte hQ (finTCSetFlag m k ex foundT) (inferInstance : FinStates Unit)))))
    (inferInstance : FinStates Unit)
  finSeq (dtmTupleZero nT seenT).2.1
    (finSeq (dtmTupleZero nT foundT).2.1
      (finSeq (finForAllTuples nT uT h_uStep)
        (finIte (dtmTupleEq seenT cntT).2.1
          (finSaveOut (finNeg (dtmTupleEq foundT zeroT).2.1)
            (finSeq (dtmTupleErase uT).2.1
              (finSeq (dtmTupleErase seenT).2.1 (dtmTupleErase foundT).2.1)))
          (inferInstance : FinStates Unit))))

private def tcDStepCleanM (m k ex : Nat) :=
  ntmSeq (ntmSeq (dtmTupleCopy (tcCntNextT m k ex) (tcCntT m k ex)).2.2.toNTM
    (dtmTupleErase (tcCntNextT m k ex)).2.2.toNTM) (dtmTupleErase (tcVT m k ex)).2.2.toNTM

@[instance_reducible] private def finTCDStepClean (m k ex : Nat) :=
  finSeq (finSeq (dtmTupleCopy (tcCntNextT m k ex) (tcCntT m k ex)).2.1
    (dtmTupleErase (tcCntNextT m k ex)).2.1) (dtmTupleErase (tcVT m k ex)).2.1

private def tcDStepM {Q_test : Type} (m k ex : Nat) (M_test : NTM Q_test (tcTot m k ex)) :=
  let nT := tcNT m k ex; let tgtT := tcTgtT m k ex; let vT := tcVT m k ex
  let cntNextT := tcCntNextT m k ex; let ansT := tcAnsT m k ex; let tTot := tcTot m k ex
  let M_vStep := ntmIte M_test
    (ntmSeq (dtmTupleInc nT cntNextT).2.2.toNTM
      (ntmIte (dtmTupleEq vT tgtT).2.2.toNTM (tcSetFlag m k ex ansT) (dtmConst tTot true).toNTM))
    (dtmConst tTot true).toNTM
  ntmSeq (ntmSeq (dtmTupleZero nT cntNextT).2.2.toNTM (ntmForAllTuples nT vT M_vStep))
    (tcDStepCleanM m k ex)

@[instance_reducible] private def finTCDStep {Q_test : Type} (m k ex : Nat)
    (hTest : FinStates Q_test) :=
  let nT := tcNT m k ex; let tgtT := tcTgtT m k ex; let vT := tcVT m k ex
  let cntNextT := tcCntNextT m k ex; let ansT := tcAnsT m k ex
  let h_vStep := finIte hTest
    (finSeq (dtmTupleInc nT cntNextT).2.1
      (finIte (dtmTupleEq vT tgtT).2.1 (finTCSetFlag m k ex ansT) (inferInstance : FinStates Unit)))
    (inferInstance : FinStates Unit)
  finSeq (finSeq (dtmTupleZero nT cntNextT).2.1 (finForAllTuples nT vT h_vStep))
    (finTCDStepClean m k ex)

private def tcMainInitM (m k ex : Nat) (sArg tArg : Fin k → Fin m) :=
  let nT := tcNT m k ex; let curT := tcCurT m k ex; let tgtT := tcTgtT m k ex
  let cntT := tcCntT m k ex; let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  ntmSeq (ntmSeq (ntmSeq (ntmSeq (ntmSeq
    (dtmTupleCopy (fun i => ⟨1 + (sArg i).val, by unfold tcTot; omega⟩) curT).2.2.toNTM
    (dtmTupleCopy (fun i => ⟨1 + (tArg i).val, by unfold tcTot; omega⟩) tgtT).2.2.toNTM)
    (dtmTupleZero nT cntT).2.2.toNTM) (dtmTupleInc nT cntT).2.2.toNTM)
    (dtmTupleZero nT ansT).2.2.toNTM) (dtmTupleZero nT zeroT).2.2.toNTM

@[instance_reducible] private def finTCMainInit (m k ex : Nat) (sArg tArg : Fin k → Fin m) :=
  let nT := tcNT m k ex; let curT := tcCurT m k ex; let tgtT := tcTgtT m k ex
  let cntT := tcCntT m k ex; let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  finSeq (finSeq (finSeq (finSeq (finSeq
    (dtmTupleCopy (fun i => ⟨1 + (sArg i).val, by unfold tcTot; omega⟩) curT).2.1
    (dtmTupleCopy (fun i => ⟨1 + (tArg i).val, by unfold tcTot; omega⟩) tgtT).2.1)
    (dtmTupleZero nT cntT).2.1) (dtmTupleInc nT cntT).2.1)
    (dtmTupleZero nT ansT).2.1) (dtmTupleZero nT zeroT).2.1

private def tcMainCleanM (m k ex : Nat) :=
  let curT := tcCurT m k ex; let tgtT := tcTgtT m k ex; let distT := tcDistT m k ex
  let cntT := tcCntT m k ex; let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  ntmSeq (ntmSeq (ntmSeq (ntmSeq (ntmSeq
    (dtmTupleErase distT).2.2.toNTM (dtmTupleErase zeroT).2.2.toNTM)
    (dtmTupleErase ansT).2.2.toNTM) (dtmTupleErase cntT).2.2.toNTM)
    (dtmTupleErase tgtT).2.2.toNTM) (dtmTupleErase curT).2.2.toNTM

@[instance_reducible] private def finTCMainClean (m k ex : Nat) :=
  let curT := tcCurT m k ex; let tgtT := tcTgtT m k ex; let distT := tcDistT m k ex
  let cntT := tcCntT m k ex; let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  finSeq (finSeq (finSeq (finSeq (finSeq
    (dtmTupleErase distT).2.1 (dtmTupleErase zeroT).2.1)
    (dtmTupleErase ansT).2.1) (dtmTupleErase cntT).2.1)
    (dtmTupleErase tgtT).2.1) (dtmTupleErase curT).2.1

private def tcMainM {Q_dstep : Type} (m k ex : Nat) (sArg tArg : Fin k → Fin m)
    (M_dstep : NTM Q_dstep (tcTot m k ex)) :=
  ntmSeq (ntmSeq (tcMainInitM m k ex sArg tArg) (ntmForAllTuples (tcNT m k ex) (tcDistT m k ex) M_dstep))
    (ntmSaveOut (ntmNeg (dtmTupleEq (tcAnsT m k ex) (tcZeroT m k ex)).2.2.toNTM) (tcMainCleanM m k ex))

@[instance_reducible] private def finTCMain {Q_dstep : Type} (m k ex : Nat)
    (sArg tArg : Fin k → Fin m) (hDStep : FinStates Q_dstep) :=
  finSeq (finSeq (finTCMainInit m k ex sArg tArg) (finForAllTuples (tcNT m k ex) (tcDistT m k ex) hDStep))
    (finSaveOut (finNeg (dtmTupleEq (tcAnsT m k ex) (tcZeroT m k ex)).2.1) (finTCMainClean m k ex))

private def tcFlagTup {n : Nat} (hge2 : 2 ≤ n) (b : Bool) : Tuple n 1 :=
  fun _ => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem tcFlagTup_eq {n : Nat} (hge2 : 2 ≤ n) (b : Bool) :
    tupleEq (tcFlagTup hge2 b) (tcFlagTup hge2 false) = !b := by
  cases b
  · exact (tupleEq_eq_true _ _).mpr rfl
  · cases h : tupleEq (tcFlagTup hge2 true) (tcFlagTup hge2 false) with
    | false => rfl
    | true =>
      have h0 := congrArg Fin.val (congrFun ((tupleEq_eq_true _ _).mp h) 0)
      simp [tcFlagTup] at h0

private theorem tcSetFlag_computes {m k ex : Nat} (flT : Fin 1 → Fin (tcTot m k ex))
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (st : TMState (tcTot m k ex))
    (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (hne : tcNT m k ex ≠ flT 0) (hSt : ∀ r, st.workHead r ≤ Sp)
    (hN0 : st.workHead (tcNT m k ex) = 0) (htN : TapeVal (st.workTape (tcNT m k ex)) W w.length)
    (hfl : st.workHead (flT 0) = 0 ∧ TapeReady (st.workTape (flT 0)) W) :
    ntmComputes (tcSetFlag m k ex flT) w Sp st (setTuple st W flT (tcFlagTup hge2 true)) false := by
  have hn : 0 < w.length := by omega
  have hne' : ∀ i : Fin 1, tcNT m k ex ≠ flT i := fun i => by
    have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; exact hne
  obtain ⟨_, _, hz⟩ := dtmTupleZero_runs (tcNT m k ex) flT w Sp W w.length st hn hne'
    (fin1_fn_inj flT) hSt hSp hN0 htN
    (fun i => by have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; exact hfl)
  obtain ⟨_, _, hi⟩ := dtmTupleInc_runs (tcNT m k ex) flT w Sp W w.length
    (setTuple st W flT (ofLexIdx w.length hn 1 0)) hn (ofLexIdx w.length hn 1 0) hne'
    (fin1_fn_inj flT) hSt hSp hN0 (by rw [setTuple_other _ _ _ hne']; exact htN)
    (fun i => ⟨by have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; exact hfl.1,
      by rw [setTuple_at (fin1_fn_inj flT)]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
  rw [setTuple_setTuple, lexIdx_ofLexIdx hn (by simp [hn])] at hi
  have h1eq : ofLexIdx w.length hn 1 ((0 + 1) % w.length ^ 1) = tcFlagTup hge2 true := by
    funext i; have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega); rw [hi0]; ext
    simp [ofLexIdx, consTuple, tcFlagTup, Nat.mod_eq_of_lt (show 1 < w.length by omega)]
  rw [h1eq, decide_eq_false (show 0 + 1 ≠ w.length ^ 1 by simp; omega)] at hi
  exact ntmComputes_seq (dtmRuns_toNTM_computes hz) (dtmRuns_toNTM_computes hi)

private def TCOuterOk {m k ex n : Nat} (env : Fin m → Fin n) (sVal tVal : Tuple n k) (W : Nat)
    (st : TMState (tcTot m k ex)) : Prop :=
  st.inHead = 0 ∧ (∀ r, st.workHead r = 0) ∧
  st.workTape (tcNT m k ex) = valTape W n ∧
  (∀ i : Fin m, st.workTape ⟨1 + i.val, by unfold tcTot; omega⟩ = valTape W (env i).val) ∧
  (∀ i, st.workTape (tcCurT m k ex i) = valTape W (sVal i).val) ∧
  (∀ i, st.workTape (tcTgtT m k ex i) = valTape W (tVal i).val) ∧
  st.workTape (tcZeroT m k ex 0) = valTape W 0 ∧
  (∀ j : Fin ex, st.workTape ⟨1 + m + 11 * k + 6 + j.val, by unfold tcTot; omega⟩ = blankTape)

private theorem tcVerify_spec {Q : Type} {m k ex : Nat} (M_wn : NTM Q (tcTot m k ex))
    (w : List Bool) (Sp W : Nat) (hn : 0 < w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (sVal tVal : Tuple w.length k)
    (E : Tuple w.length k → Tuple w.length k → Bool)
    (hEdgeWN : ∀ (st : TMState (tcTot m k ex)) (wk z : Tuple w.length k),
      TCOuterOk env sVal tVal W st →
      (∀ i, st.workTape (tcWalkT m k ex i) = valTape W (wk i).val) →
      (∀ i, st.workTape (tcNextT m k ex i) = valTape W (z i).val) →
      ntmComputes M_wn w Sp st st (E wk z))
    (st : TMState (tcTot m k ex)) (d : Nat) (hd : d < w.length ^ k) (u : Tuple w.length k)
    (hOk : TCOuterOk env sVal tVal W st)
    (hDist : ∀ i, st.workTape (tcDistT m k ex i) = valTape W (ofLexIdx w.length hn k d i).val)
    (hU : ∀ i, st.workTape (tcUT m k ex i) = valTape W (u i).val)
    (hBlkW : ∀ i, st.workTape (tcWalkT m k ex i) = blankTape)
    (hBlkN : ∀ i, st.workTape (tcNextT m k ex i) = blankTape)
    (hBlkS : ∀ i, st.workTape (tcStepT m k ex i) = blankTape) :
    (ReachLe (fun a b => E a b = true) d sVal u →
      ∃ steps, ntmRuns (tcVerifyM m k ex M_wn) w Sp steps st st true) ∧
    (∀ steps s' b, ntmRuns (tcVerifyM m k ex M_wn) w Sp steps st s' b →
      s' = st ∧ b = true ∧ ReachLe (fun a b => E a b = true) d sVal u) := by
  let nT := tcNT m k ex; let curT := tcCurT m k ex; let distT := tcDistT m k ex
  let uT := tcUT m k ex; let walkT := tcWalkT m k ex; let nextT := tcNextT m k ex
  let stepT := tcStepT m k ex; let tTot := tcTot m k ex
  have hwalkI : ∀ i j, walkT i = walkT j → i = j :=
    fun _ _ h => Fin.ext (by simp [walkT, tcWalkT, Fin.ext_iff] at h; omega)
  have hnextI : ∀ i j, nextT i = nextT j → i = j :=
    fun _ _ h => Fin.ext (by simp [nextT, tcNextT, Fin.ext_iff] at h; omega)
  have hstepI : ∀ i j, stepT i = stepT j → i = j :=
    fun _ _ h => Fin.ext (by simp [stepT, tcStepT, Fin.ext_iff] at h; omega)
  have hStS : ∀ r, st.workHead r ≤ Sp := fun r => by rw [hOk.2.1 r]; exact Nat.zero_le Sp
  let dTup := ofLexIdx w.length hn k d
  let wSt (wk : Tuple w.length k) (j : Nat) : TMState tTot :=
    setTuple (setTuple st W walkT wk) W stepT (ofLexIdx w.length hn k j)
  have hWst_wk : ∀ wk j i, (wSt wk j).workTape (walkT i) = valTape W (wk i).val := fun wk j i => by
    dsimp only [wSt]
    rw [setTuple_other _ _ _ (fun _ h => by simp [walkT, stepT, Fin.ext_iff] at h; omega),
      setTuple_at hwalkI]
  have hWst_st : ∀ wk j i, (wSt wk j).workTape (stepT i) = valTape W (ofLexIdx w.length hn k j i).val :=
    fun wk j i => by dsimp only [wSt]; rw [setTuple_at hstepI]
  have hWst_other : ∀ wk j r, (∀ i, r ≠ walkT i) → (∀ i, r ≠ stepT i) →
      (wSt wk j).workTape r = st.workTape r := fun wk j r h1 h2 => by
    dsimp only [wSt]; rw [setTuple_other _ _ _ h2, setTuple_other _ _ _ h1]
  have hWst_ok : ∀ wk j (z : Tuple w.length k),
      TCOuterOk env sVal tVal W (setTuple (wSt wk j) W nextT z) := fun wk j z => by
    refine ⟨hOk.1, hOk.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [setTuple_other _ _ _ (fun _ h => by simp [nextT, Fin.ext_iff] at h; omega),
        hWst_other wk j _ (fun _ h => by simp [walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [stepT, Fin.ext_iff] at h; omega), hOk.2.2.1]
    · intro i
      rw [setTuple_other _ _ _ (fun _ h => by simp [nextT, Fin.ext_iff] at h; omega),
        hWst_other wk j _ (fun _ h => by simp [walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [stepT, Fin.ext_iff] at h; omega), hOk.2.2.2.1 i]
    · intro i
      rw [setTuple_other _ _ _ (fun _ h => by simp [nextT, Fin.ext_iff] at h; omega),
        hWst_other wk j _ (fun _ h => by simp [walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [stepT, Fin.ext_iff] at h; omega), hOk.2.2.2.2.1 i]
    · intro i
      rw [setTuple_other _ _ _ (fun _ h => by simp [tcTgtT, nextT, Fin.ext_iff] at h; omega),
        hWst_other wk j _ (fun _ h => by simp [tcTgtT, walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [tcTgtT, stepT, Fin.ext_iff] at h; omega), hOk.2.2.2.2.2.1 i]
    · rw [setTuple_other _ _ _ (fun _ h => by simp [tcZeroT, nextT, Fin.ext_iff] at h; omega),
        hWst_other wk j _ (fun _ h => by simp [tcZeroT, walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [tcZeroT, stepT, Fin.ext_iff] at h; omega), hOk.2.2.2.2.2.2.1]
    · intro j'
      rw [setTuple_other _ _ _ (fun _ h => by simp [nextT, Fin.ext_iff] at h; omega),
        hWst_other wk j _ (fun _ h => by simp [walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [stepT, Fin.ext_iff] at h; omega), hOk.2.2.2.2.2.2.2 j']
  let M_vCond := ntmIte (dtmTupleEq walkT uT).2.2.toNTM (dtmConst tTot false).toNTM
    (ntmNeg (dtmTupleEq stepT distT).2.2.toNTM)
  let M_vBody := ntmSeq (ntmGuessTuple nT nextT)
    (ntmIte M_wn
      (ntmSeq (dtmTupleCopy nextT walkT).2.2.toNTM
        (ntmSeq (dtmTupleErase nextT).2.2.toNTM (dtmTupleInc nT stepT).2.2.toNTM))
      (ntmAbort tTot))
  have hCondC : ∀ wk j, j ≤ d →
      ntmComputes M_vCond w Sp (wSt wk j) (wSt wk j) ((!tupleEq wk u) && decide (j ≠ d)) := by
    intro wk j hj
    obtain ⟨_, _, hq1⟩ := dtmTupleEq_runs walkT uT w Sp W w.length (wSt wk j) wk u
      (fun i h => by simp [walkT, uT, Fin.ext_iff] at h; have := i.isLt; omega) hStS hSp
      (fun i => ⟨hOk.2.1 _, hWst_wk wk j i ▸ valTape_spec (Nat.lt_trans (wk i).isLt hW)⟩)
      (fun i => ⟨hOk.2.1 _, by
        rw [hWst_other wk j _ (fun _ h => by simp [uT, walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [uT, stepT, Fin.ext_iff] at h; omega), hU i]
        exact valTape_spec (Nat.lt_trans (u i).isLt hW)⟩)
    obtain ⟨_, _, hq2⟩ := dtmTupleEq_runs stepT distT w Sp W w.length (wSt wk j)
      (ofLexIdx w.length hn k j) dTup
      (fun i h => by simp [stepT, distT, Fin.ext_iff] at h; have := i.isLt; omega) hStS hSp
      (fun i => ⟨hOk.2.1 _, hWst_st wk j i ▸ valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
      (fun i => ⟨hOk.2.1 _, by
        rw [hWst_other wk j _ (fun _ h => by simp [distT, walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [distT, stepT, Fin.ext_iff] at h; omega), hDist i]
        exact valTape_spec (Nat.lt_trans (dTup i).isLt hW)⟩)
    have hEqD : tupleEq (ofLexIdx w.length hn k j) dTup = decide (j = d) := by
      apply Bool.eq_iff_iff.mpr; rw [tupleEq_eq_true, decide_eq_true_eq]
      exact ⟨fun h => by
        have := congrArg lexIdx h
        rw [lexIdx_ofLexIdx hn (by omega), lexIdx_ofLexIdx hn hd] at this; exact this,
        fun h => by subst h; rfl⟩
    rw [hEqD] at hq2
    cases hwu : tupleEq wk u with
    | true =>
      rw [hwu] at hq1; simp only [Bool.not_true, Bool.false_and]
      exact ntmComputes_ite (dtmRuns_toNTM_computes hq1)
        (dtmRuns_toNTM_computes (dtmRuns_const false w Sp _ hStS))
    | false =>
      rw [hwu] at hq1; simp only [Bool.not_false, Bool.true_and]
      have hneg := ntmComputes_neg (s₂ := wSt wk j) hStS (dtmRuns_toNTM_computes hq2)
      have hnd : (!decide (j = d)) = decide (j ≠ d) := by by_cases h : j = d <;> simp [h]
      rw [hnd] at hneg
      exact ntmComputes_ite (dtmRuns_toNTM_computes hq1) hneg
  have hBodyEdge : ∀ wk j z, j < d →
      (E wk z = true → ∃ stB, ntmRuns M_vBody w Sp stB (wSt wk j) (wSt z (j + 1)) false) ∧
      (∀ stB s2 bB, ntmRuns M_vBody w Sp stB (wSt wk j) s2 bB →
        ∃ z', E wk z' = true ∧ s2 = wSt z' (j + 1)) := by
    intro wk j z hj
    have hNG : ∀ z', ntmComputes M_wn w Sp
        (setTuple (wSt wk j) W nextT z') (setTuple (wSt wk j) W nextT z') (E wk z') := fun z' =>
      hEdgeWN _ wk z' (hWst_ok wk j z')
        (fun i => by
          rw [setTuple_other _ _ _ (fun _ h => by simp [nextT, Fin.ext_iff] at h; omega),
            hWst_wk wk j i])
        (fun i => setTuple_at hnextI _ _ _ _)
    have hStepZ : ∀ z', ntmComputes
        (ntmSeq (dtmTupleCopy nextT walkT).2.2.toNTM
          (ntmSeq (dtmTupleErase nextT).2.2.toNTM (dtmTupleInc nT stepT).2.2.toNTM))
        w Sp (setTuple (wSt wk j) W nextT z') (wSt z' (j + 1)) false := by
      intro z'
      obtain ⟨_, _, hCp⟩ := dtmTupleCopy_runs nextT walkT w Sp W w.length
        (setTuple (wSt wk j) W nextT z') z'
        (fun _ _ h => by simp [nextT, walkT, Fin.ext_iff] at h; omega) hwalkI hStS hSp
        (fun i => ⟨hOk.2.1 _, by
          rw [setTuple_at hnextI]; exact valTape_spec (Nat.lt_trans (z' i).isLt hW)⟩)
        (fun i => ⟨hOk.2.1 _, by
          rw [setTuple_other _ _ _ (fun _ h => by simp [walkT, nextT, Fin.ext_iff] at h; omega),
            hWst_wk wk j i]
          exact tapeBits_ready (valTape_spec (Nat.lt_trans (wk i).isLt hW)).2⟩)
      have hCpEq : setTuple (setTuple (wSt wk j) W nextT z') W walkT z' =
          setTuple (wSt z' j) W nextT z' := by
        dsimp only [wSt]
        rw [setTuple_comm (fun _ _ h => by simp [nextT, walkT, Fin.ext_iff] at h; omega)]
        congr 1
        rw [setTuple_comm (fun _ _ h => by simp [stepT, walkT, Fin.ext_iff] at h; omega),
          setTuple_setTuple]
      rw [hCpEq] at hCp
      obtain ⟨_, _, hEr⟩ := dtmTupleErase_runs nextT w Sp W (setTuple (wSt z' j) W nextT z') _
        hnextI hStS hSp (fun i => ⟨hOk.2.1 _, by
          rw [setTuple_at hnextI]; exact (valTape_spec (Nat.lt_trans (z' i).isLt hW)).2⟩)
      rw [eraseTuple_setTuple (wSt z' j) W z' (fun i => by
        rw [hWst_other z' j _ (fun _ h => by simp [nextT, walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [nextT, stepT, Fin.ext_iff] at h; omega)]; exact hBlkN i)] at hEr
      obtain ⟨_, _, hInc⟩ := dtmTupleInc_runs nT stepT w Sp W w.length (wSt z' j) hn
        (ofLexIdx w.length hn k j) (fun _ h => by simp [nT, stepT, Fin.ext_iff] at h; omega)
        hstepI hStS hSp (hOk.2.1 nT)
        (by rw [hWst_other z' j _ (fun _ h => by simp [nT, walkT, Fin.ext_iff] at h; omega)
              (fun _ h => by simp [nT, stepT, Fin.ext_iff] at h; omega), hOk.2.2.1]; exact valTape_spec hW)
        (fun i => ⟨hOk.2.1 _, hWst_st z' j i ▸ valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
      rw [lexIdx_ofLexIdx hn (by omega), Nat.mod_eq_of_lt (show j + 1 < w.length ^ k by omega),
        decide_eq_false (show j + 1 ≠ w.length ^ k by omega)] at hInc
      have hIncEq : setTuple (wSt z' j) W stepT (ofLexIdx w.length hn k (j + 1)) = wSt z' (j + 1) := by
        dsimp only [wSt]; rw [setTuple_setTuple]
      rw [hIncEq] at hInc
      exact ntmComputes_seq (dtmRuns_toNTM_computes hCp)
        (ntmComputes_seq (dtmRuns_toNTM_computes hEr) (dtmRuns_toNTM_computes hInc))
    have hNpre : ∀ i, (wSt wk j).workHead (nextT i) = 0 ∧
        TapeReady ((wSt wk j).workTape (nextT i)) W := fun i => ⟨hOk.2.1 _, by
      rw [hWst_other wk j _ (fun _ h => by simp [nextT, walkT, Fin.ext_iff] at h; omega)
        (fun _ h => by simp [nextT, stepT, Fin.ext_iff] at h; omega), hBlkN i]
      exact tapeBlank_ready blankTape_spec W⟩
    have hNval : TapeVal ((wSt wk j).workTape nT) W w.length := by
      rw [hWst_other wk j _ (fun _ h => by simp [nT, walkT, Fin.ext_iff] at h; omega)
        (fun _ h => by simp [nT, stepT, Fin.ext_iff] at h; omega), hOk.2.2.1]
      exact valTape_spec hW
    constructor
    · intro hEz
      obtain ⟨_, hGr⟩ := ntmGuessTuple_complete nT nextT w Sp W w.length (wSt wk j) hn hW
        (fun _ h => by simp [nT, nextT, Fin.ext_iff] at h; omega) hnextI hStS hSp (hOk.2.1 nT)
        hNval hNpre z
      have hE' := hNG z; rw [hEz] at hE'
      obtain ⟨_, hIr⟩ := (ntmComputes_ite (E := ntmAbort tTot) hE' (hStepZ z)).1
      exact ⟨_, ntmRuns_ite hGr hIr⟩
    · intro stB s2 bB hrB
      obtain ⟨k1, k2, sm, bm, r1, r2⟩ := ntmRuns_ite_elim hrB
      obtain ⟨hbm, z', hsm⟩ := ntmGuessTuple_sound nT nextT w Sp W w.length (wSt wk j) sm k1 bm
        hn hW (fun _ h => by simp [nT, nextT, Fin.ext_iff] at h; omega) hnextI hStS hSp
        (hOk.2.1 nT) hNval hNpre r1
      subst hbm; subst hsm
      obtain ⟨kE, kR, sE, bE, rE, rR⟩ := ntmRuns_ite_elim r2
      have ⟨hsE, hbE⟩ := (hNG z').2 kE sE bE rE; subst hsE; subst hbE
      cases hEz : E wk z' with
      | false => rw [hEz] at rR; exact absurd rR (not_ntmRuns_abort w Sp _ _ _ _)
      | true =>
        rw [hEz] at rR
        have ⟨hs2, _⟩ := (hStepZ z').2 kR s2 bB rR
        exact ⟨z', hEz, hs2⟩
  obtain ⟨_, _, hCp0⟩ := dtmTupleCopy_runs curT walkT w Sp W w.length st sVal
    (fun _ _ h => by simp [curT, walkT, Fin.ext_iff] at h; omega) hwalkI hStS hSp
    (fun i => ⟨hOk.2.1 _, hOk.2.2.2.2.1 i ▸ valTape_spec (Nat.lt_trans (sVal i).isLt hW)⟩)
    (fun i => ⟨hOk.2.1 _, hBlkW i ▸ tapeBlank_ready blankTape_spec W⟩)
  obtain ⟨_, _, hZ0⟩ := dtmTupleZero_runs nT stepT w Sp W w.length (setTuple st W walkT sVal) hn
    (fun _ h => by simp [nT, stepT, Fin.ext_iff] at h; omega) hstepI hStS hSp (hOk.2.1 nT)
    (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, walkT, Fin.ext_iff] at h; omega), hOk.2.2.1]
        exact valTape_spec hW)
    (fun i => ⟨hOk.2.1 _, by
      rw [setTuple_other _ _ _ (fun _ h => by simp [stepT, walkT, Fin.ext_iff] at h; omega), hBlkS i]
      exact tapeBlank_ready blankTape_spec W⟩)
  have hClean : ∀ wk j, ntmComputes
      (ntmSeq (dtmTupleErase walkT).2.2.toNTM (dtmTupleErase stepT).2.2.toNTM) w Sp
      (wSt wk j) st true := fun wk j => by
    obtain ⟨_, _, he1⟩ := dtmTupleErase_runs walkT w Sp W (wSt wk j) _ hwalkI hStS hSp
      (fun i => ⟨hOk.2.1 _, hWst_wk wk j i ▸ (valTape_spec (Nat.lt_trans (wk i).isLt hW)).2⟩)
    obtain ⟨_, _, he2⟩ := dtmTupleErase_runs stepT w Sp W (eraseTuple (wSt wk j) walkT) _
      hstepI hStS hSp (fun i => ⟨hOk.2.1 _, by
        rw [eraseTuple_other _ (fun _ h => by simp [stepT, walkT, Fin.ext_iff] at h; omega),
          hWst_st wk j i]
        exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
    have hEqS : eraseTuple (eraseTuple (wSt wk j) walkT) stepT = st := by
      dsimp only [wSt]
      rw [eraseTuple_setTuple_comm (ts₁ := stepT) (ts₂ := walkT)
            (fun _ _ h => by simp [stepT, walkT, Fin.ext_iff] at h; omega),
        eraseTuple_setTuple (ts := walkT) _ _ _ hBlkW,
        eraseTuple_setTuple (ts := stepT) _ _ _ hBlkS]
    rw [hEqS] at he2
    exact ntmComputes_seq (dtmRuns_toNTM_computes he1) (dtmRuns_toNTM_computes he2)
  have hEqEnd : ∀ wk j, ntmComputes (dtmTupleEq walkT uT).2.2.toNTM w Sp
      (wSt wk j) (wSt wk j) (tupleEq wk u) := fun wk j => by
    obtain ⟨_, _, hq⟩ := dtmTupleEq_runs walkT uT w Sp W w.length (wSt wk j) wk u
      (fun i h => by simp [walkT, uT, Fin.ext_iff] at h; have := i.isLt; omega) hStS hSp
      (fun i => ⟨hOk.2.1 _, hWst_wk wk j i ▸ valTape_spec (Nat.lt_trans (wk i).isLt hW)⟩)
      (fun i => ⟨hOk.2.1 _, by
        rw [hWst_other wk j _ (fun _ h => by simp [uT, walkT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [uT, stepT, Fin.ext_iff] at h; omega), hU i]
        exact valTape_spec (Nat.lt_trans (u i).isLt hW)⟩)
    exact dtmRuns_toNTM_computes hq
  constructor
  · intro hReach
    obtain ⟨len, hlen, hpath⟩ := reachLe_iff_exists_exactPath.mp hReach
    have hWalk : ∀ (rem : Nat) (j : Nat) (wk : Tuple w.length k),
        j + rem ≤ d → ExactPath (fun a b => E a b = true) rem wk u →
        ∃ stW jEnd, jEnd ≤ d ∧
          ntmRuns (ntmWhile M_vCond M_vBody) w Sp stW (wSt wk j) (wSt u jEnd) false := by
      intro rem; induction rem with
      | zero =>
        intro j wk hj hp; subst hp
        have hC := hCondC wk j (by omega)
        rw [(tupleEq_eq_true wk wk).mpr rfl, Bool.not_true, Bool.false_and] at hC
        obtain ⟨stC, hCr⟩ := hC.1; exact ⟨stC, j, by omega, ntmRuns_while_stop hCr⟩
      | succ r ihr =>
        intro j wk hj ⟨z, hwz, hzu⟩
        cases hwu : tupleEq wk u with
        | true =>
          have heq := (tupleEq_eq_true wk u).mp hwu; subst heq
          have hC := hCondC wk j (by omega)
          rw [hwu, Bool.not_true, Bool.false_and] at hC
          obtain ⟨stC, hCr⟩ := hC.1; exact ⟨stC, j, by omega, ntmRuns_while_stop hCr⟩
        | false =>
          have hC := hCondC wk j (by omega)
          rw [hwu, Bool.not_false, Bool.true_and, decide_eq_true (show j ≠ d by omega)] at hC
          obtain ⟨_, hCr⟩ := hC.1
          obtain ⟨_, hBr⟩ := (hBodyEdge wk j z (by omega)).1 hwz
          obtain ⟨_, jEnd, hjEnd, hRr⟩ := ihr (j + 1) z (by omega) hzu
          exact ⟨_, jEnd, hjEnd, ntmRuns_while_step hCr hBr hRr⟩
    obtain ⟨_, jEnd, _, hWr⟩ := hWalk len 0 sVal (by omega) hpath
    have hq := hEqEnd u jEnd; rw [(tupleEq_eq_true u u).mpr rfl] at hq
    obtain ⟨_, hEr⟩ := (ntmComputes_ite (E := ntmAbort tTot) hq (hClean u jEnd)).1
    exact ⟨_, ntmRuns_ite (dtmRuns_toNTM hCp0)
      (ntmRuns_ite (dtmRuns_toNTM hZ0) (ntmRuns_ite hWr hEr))⟩
  · intro steps s' b hrun
    obtain ⟨k1, k2, s1, b1, r1, r2⟩ := ntmRuns_ite_elim hrun
    have ⟨hs1, hb1⟩ := (dtmRuns_toNTM_computes hCp0).2 k1 s1 b1 r1; subst hs1; subst hb1
    obtain ⟨k3, k4, s2, b2, r3, r4⟩ := ntmRuns_ite_elim r2
    have ⟨hs2, hb2⟩ := (dtmRuns_toNTM_computes hZ0).2 k3 s2 b2 r3; subst hs2; subst hb2
    obtain ⟨k5, k6, s3, b3, r5, r6⟩ := ntmRuns_ite_elim r4
    have hSoundW : ∀ (stW : Nat) (j : Nat) (wk : Tuple w.length k),
        j ≤ d → ReachLe (fun a b => E a b = true) j sVal wk →
        ntmRuns (ntmWhile M_vCond M_vBody) w Sp stW (wSt wk j) s3 b3 →
        ∃ wk' j', j' ≤ d ∧ ReachLe (fun a b => E a b = true) j' sVal wk' ∧ s3 = wSt wk' j' := by
      intro stW; induction stW using Nat.strongRecOn with
      | ind stW ih =>
        intro j wk hj hRwk hWr
        rcases ntmRuns_while_elim hWr with ⟨_, hCr⟩ | ⟨kC, kB, kR, sm, sm', bB, hCr, hBr, hRr, hlt⟩
        · have ⟨hs3, _⟩ := (hCondC wk j hj).2 stW s3 false hCr
          exact ⟨wk, j, hj, hRwk, hs3⟩
        · have ⟨hsm, hT⟩ := (hCondC wk j hj).2 kC sm true hCr; subst hsm
          have ⟨_, hjd⟩ := Bool.and_eq_true _ _ |>.mp hT.symm
          have hjne : j ≠ d := of_decide_eq_true hjd
          obtain ⟨z', hEz', hsm'⟩ := (hBodyEdge wk j wk (by omega)).2 kB sm' bB hBr; subst hsm'
          exact ih kR hlt (j + 1) z' (by omega) (Or.inr ⟨wk, hRwk, hEz'⟩) hRr
    obtain ⟨wk', j', hj', hRwk', hs3⟩ := hSoundW k5 0 sVal (Nat.zero_le d) rfl r5; subst hs3
    have r6' : ntmRuns (ntmIte (dtmTupleEq walkT uT).2.2.toNTM
        (ntmSeq (dtmTupleErase walkT).2.2.toNTM (dtmTupleErase stepT).2.2.toNTM) (ntmAbort tTot))
        w Sp k6 (wSt wk' j') s' b := by cases b3 <;> exact r6
    obtain ⟨kQ, kC, sQ, bQ, rQ, rC⟩ := ntmRuns_ite_elim r6'
    have ⟨hsQ, hbQ⟩ := (hEqEnd wk' j').2 kQ sQ bQ rQ; subst hsQ; subst hbQ
    cases hq : tupleEq wk' u with
    | false => rw [hq] at rC; exact absurd rC (not_ntmRuns_abort w Sp _ _ _ _)
    | true =>
      rw [hq] at rC
      have ⟨hs', hb'⟩ := (hClean wk' j').2 kC s' b rC
      have hwu : wk' = u := (tupleEq_eq_true wk' u).mp hq
      subst hwu
      exact ⟨hs', hb', reachLe_mono hj' hRwk'⟩

private theorem tcStepTest_computes {Q : Type} {m k ex : Nat}
    (M_wn M_uv : NTM Q (tcTot m k ex))
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (sVal tVal : Tuple w.length k)
    (E : Tuple w.length k → Tuple w.length k → Bool)
    (hEdgeWN : ∀ (st : TMState (tcTot m k ex)) (wk z : Tuple w.length k),
      TCOuterOk env sVal tVal W st →
      (∀ i, st.workTape (tcWalkT m k ex i) = valTape W (wk i).val) →
      (∀ i, st.workTape (tcNextT m k ex i) = valTape W (z i).val) →
      ntmComputes M_wn w Sp st st (E wk z))
    (hEdgeUV : ∀ (st : TMState (tcTot m k ex)) (u v : Tuple w.length k),
      TCOuterOk env sVal tVal W st →
      (∀ i, st.workTape (tcUT m k ex i) = valTape W (u i).val) →
      (∀ i, st.workTape (tcVT m k ex i) = valTape W (v i).val) →
      ntmComputes M_uv w Sp st st (E u v))
    (st : TMState (tcTot m k ex)) (d : Nat) (hd : d < w.length ^ k) (v : Tuple w.length k)
    (hOk : TCOuterOk env sVal tVal W st)
    (hDist : ∀ i, st.workTape (tcDistT m k ex i) =
      valTape W (ofLexIdx w.length (by omega) k d i).val)
    (hCnt : ∀ i, st.workTape (tcCntT m k ex i) =
      valTape W (ofLexIdx w.length (by omega) (k + 1) (reachLeCount (by omega) E d sVal) i).val)
    (hV : ∀ i, st.workTape (tcVT m k ex i) = valTape W (v i).val)
    (hBlkU : ∀ i, st.workTape (tcUT m k ex i) = blankTape)
    (hBlkW : ∀ i, st.workTape (tcWalkT m k ex i) = blankTape)
    (hBlkN : ∀ i, st.workTape (tcNextT m k ex i) = blankTape)
    (hBlkS : ∀ i, st.workTape (tcStepT m k ex i) = blankTape)
    (hBlkSeen : ∀ i, st.workTape (tcSeenT m k ex i) = blankTape)
    (hBlkF : st.workTape (tcFoundT m k ex 0) = blankTape) :
    ntmComputes (tcStepTestM m k ex M_wn M_uv) w Sp st st (reachLeB E (d + 1) sVal v) := by
  have hn : 0 < w.length := by omega
  have hpow_lt : w.length ^ k < w.length ^ (k + 1) := by
    rw [Nat.pow_succ]; have : w.length ^ k * 2 ≤ w.length ^ k * w.length := Nat.mul_le_mul_left _ hge2
    have := Nat.pow_pos (a := w.length) (n := k) hn; omega
  let nT := tcNT m k ex; let vT := tcVT m k ex; let uT := tcUT m k ex
  let cntT := tcCntT m k ex; let seenT := tcSeenT m k ex; let foundT := tcFoundT m k ex
  let zeroT := tcZeroT m k ex; let tTot := tcTot m k ex
  have huI : ∀ i j, uT i = uT j → i = j :=
    fun _ _ h => Fin.ext (by simp [uT, tcUT, Fin.ext_iff] at h; omega)
  have hseenI : ∀ i j, seenT i = seenT j → i = j :=
    fun _ _ h => Fin.ext (by simp [seenT, tcSeenT, Fin.ext_iff] at h; omega)
  have hStS : ∀ r, st.workHead r ≤ Sp := fun r => by rw [hOk.2.1 r]; exact Nat.zero_le Sp
  let stSF (sc : Nat) (fd : Bool) : TMState tTot :=
    setTuple (setTuple st W seenT (ofLexIdx w.length hn (k + 1) sc)) W foundT (tcFlagTup hge2 fd)
  have hSF_seen : ∀ sc fd i, (stSF sc fd).workTape (seenT i) =
      valTape W (ofLexIdx w.length hn (k + 1) sc i).val := fun sc fd i => by
    dsimp only [stSF]
    rw [setTuple_other _ _ _ (fun _ h => by simp [seenT, foundT, Fin.ext_iff] at h; omega),
      setTuple_at hseenI]
  have hSF_fd : ∀ sc fd, (stSF sc fd).workTape (foundT 0) = valTape W (tcFlagTup hge2 fd 0).val :=
    fun sc fd => by dsimp only [stSF]; rw [setTuple_at (fin1_fn_inj foundT)]
  have hSF_other : ∀ sc fd r, (∀ i, r ≠ seenT i) → r ≠ foundT 0 →
      (stSF sc fd).workTape r = st.workTape r := fun sc fd r h1 h2 => by
    dsimp only [stSF]
    rw [setTuple_other _ _ _ (fun i h => by
          have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this] at h; exact h2 h),
      setTuple_other _ _ _ h1]
  have hSF_ok : ∀ sc fd (u : Tuple w.length k),
      TCOuterOk env sVal tVal W (setTuple (stSF sc fd) W uT u) := fun sc fd u => by
    refine ⟨hOk.1, hOk.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
        hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
          (by simp [foundT, Fin.ext_iff]), hOk.2.2.1]
    · intro i
      rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
        hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
          (by simp [foundT, Fin.ext_iff]; omega), hOk.2.2.2.1 i]
    · intro i
      rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
        hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
          (by simp [foundT, Fin.ext_iff]; omega), hOk.2.2.2.2.1 i]
    · intro i
      rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
        hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
          (by simp [foundT, Fin.ext_iff]; omega), hOk.2.2.2.2.2.1 i]
    · rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
        hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
          (by simp [foundT, Fin.ext_iff]), hOk.2.2.2.2.2.2.1]
    · intro j
      rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
        hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
          (by simp [foundT, Fin.ext_iff]; omega), hOk.2.2.2.2.2.2.2 j]
  have hHit : ∀ sc fd (u : Tuple w.length k),
      ntmComputes
        (ntmIte (dtmTupleEq uT vT).2.2.toNTM (tcSetFlag m k ex foundT)
          (ntmIte M_uv (tcSetFlag m k ex foundT) (dtmConst tTot true).toNTM))
        w Sp (setTuple (stSF sc fd) W uT u)
        (setTuple (stSF sc (fd || (tupleEq u v || E u v))) W uT u)
        (if tupleEq u v || E u v then false else true) := by
    intro sc fd u
    let su := setTuple (stSF sc fd) W uT u
    have hSFset : setTuple su W foundT (tcFlagTup hge2 true) = setTuple (stSF sc true) W uT u := by
      dsimp only [su, stSF]
      rw [setTuple_comm (fun _ _ h => by simp [uT, foundT, Fin.ext_iff] at h; omega),
        setTuple_setTuple]
    have hFlag : ntmComputes (tcSetFlag m k ex foundT) w Sp su (setTuple (stSF sc true) W uT u) false := by
      rw [← hSFset]
      exact tcSetFlag_computes foundT w Sp W hge2 su hW hSp (by simp [foundT, Fin.ext_iff])
        hStS (hOk.2.1 nT)
        (by rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
              hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
                (by simp [foundT, Fin.ext_iff]), hOk.2.2.1]; exact valTape_spec hW)
        ⟨hOk.2.1 _, by
          rw [setTuple_other _ _ _ (fun _ h => by simp [foundT, uT, Fin.ext_iff] at h; omega),
            hSF_fd sc fd]
          exact tapeBits_ready (valTape_spec (Nat.lt_trans (tcFlagTup hge2 fd 0).isLt hW)).2⟩
    obtain ⟨_, _, hq⟩ := dtmTupleEq_runs uT vT w Sp W w.length su u v
      (fun i h => by simp [uT, vT, Fin.ext_iff] at h; have := i.isLt; omega) hStS hSp
      (fun i => ⟨hOk.2.1 _, by rw [setTuple_at huI]; exact valTape_spec (Nat.lt_trans (u i).isLt hW)⟩)
      (fun i => ⟨hOk.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [vT, uT, Fin.ext_iff] at h; omega),
          hSF_other _ _ _ (fun _ h => by simp [vT, seenT, Fin.ext_iff] at h; omega)
            (by simp [vT, foundT, Fin.ext_iff]; omega), hV i]
        exact valTape_spec (Nat.lt_trans (v i).isLt hW)⟩)
    have hEvUV : ntmComputes M_uv w Sp su su (E u v) :=
      hEdgeUV su u v (hSF_ok sc fd u) (fun i => setTuple_at huI _ _ _ _)
        (fun i => by
          rw [setTuple_other _ _ _ (fun _ h => by simp [uT, Fin.ext_iff] at h; omega),
            hSF_other _ _ _ (fun _ h => by simp [seenT, Fin.ext_iff] at h; omega)
              (by simp [foundT, Fin.ext_iff]; omega), hV i])
    cases hqu : tupleEq u v with
    | true =>
      rw [hqu] at hq; simp only [Bool.true_or, Bool.or_true, ↓reduceIte]
      exact ntmComputes_ite (dtmRuns_toNTM_computes hq) hFlag
    | false =>
      rw [hqu] at hq
      cases hEuv : E u v with
      | true =>
        rw [hEuv] at hEvUV; simp only [Bool.or_true, ↓reduceIte]
        exact ntmComputes_ite (dtmRuns_toNTM_computes hq) (ntmComputes_ite hEvUV hFlag)
      | false =>
        rw [hEuv] at hEvUV; simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact ntmComputes_ite (dtmRuns_toNTM_computes hq)
          (ntmComputes_ite hEvUV (dtmRuns_toNTM_computes (dtmRuns_const true w Sp su hStS)))
  let prefFound (idx : Nat) : Bool :=
    (List.range idx).any fun j =>
      if h : j < w.length ^ k then
        let u := ofLexIdx w.length hn k j
        reachLeB E d sVal u && (tupleEq u v || E u v)
      else false
  have hPrefFound_succ : ∀ idx < w.length ^ k,
      prefFound (idx + 1) =
        (prefFound idx ||
          (reachLeB E d sVal (ofLexIdx w.length hn k idx) &&
            (tupleEq (ofLexIdx w.length hn k idx) v || E (ofLexIdx w.length hn k idx) v))) := by
    intro idx hlt; simp only [prefFound, List.range_succ, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, hlt, ↓reduceDIte]
  have hPrefFound_full : prefFound (w.length ^ k) = reachLeB E (d + 1) sVal v := by
    apply Bool.eq_iff_iff.mpr
    simp only [prefFound, List.any_eq_true, List.mem_range, reachLeB, Bool.or_eq_true,
      tupleAny_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨j, hj, h⟩; simp only [hj, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.2 with heq | hedge
      · rw [(tupleEq_eq_true _ _).mp heq] at h; exact Or.inl h.1
      · exact Or.inr ⟨ofLexIdx w.length hn k j, h.1, hedge⟩
    · rintro (hr | ⟨u, hu, huv⟩)
      · refine ⟨lexIdx v, lexIdx_lt v, ?_⟩
        simp only [lexIdx_lt v, ↓reduceDIte, ofLexIdx_lexIdx hn v, hr,
          (tupleEq_eq_true v v).mpr rfl, Bool.true_or, Bool.and_true]
      · refine ⟨lexIdx u, lexIdx_lt u, ?_⟩
        simp only [lexIdx_lt u, ↓reduceDIte, ofLexIdx_lexIdx hn u, hu, huv, Bool.or_true,
          Bool.and_true]
  obtain ⟨_, _, hZs⟩ := dtmTupleZero_runs nT seenT w Sp W w.length st hn
    (fun _ h => by simp [nT, seenT, Fin.ext_iff] at h; omega) hseenI hStS hSp (hOk.2.1 nT)
    (hOk.2.2.1 ▸ valTape_spec hW)
    (fun i => ⟨hOk.2.1 _, hBlkSeen i ▸ tapeBlank_ready blankTape_spec W⟩)
  obtain ⟨_, _, hZf⟩ := dtmTupleZero_runs nT foundT w Sp W w.length
    (setTuple st W seenT (ofLexIdx w.length hn (k + 1) 0)) hn
    (fun _ h => by simp [nT, foundT, Fin.ext_iff] at h) (fin1_fn_inj foundT) hStS hSp (hOk.2.1 nT)
    (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, seenT, Fin.ext_iff] at h; omega), hOk.2.2.1]
        exact valTape_spec hW)
    (fun i => ⟨hOk.2.1 _, by
      have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]
      rw [setTuple_other _ _ _ (fun _ h => by simp [foundT, seenT, Fin.ext_iff] at h; omega), hBlkF]
      exact tapeBlank_ready blankTape_spec W⟩)
  have hZf_eq : setTuple (setTuple st W seenT (ofLexIdx w.length hn (k + 1) 0)) W foundT
      (ofLexIdx w.length hn 1 0) = stSF 0 false := by
    congr 1; funext i; have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega); rw [hi0]; ext
    simp [ofLexIdx, consTuple, tcFlagTup]
  rw [hZf_eq] at hZf
  have hVerAt : ∀ sc fd (u : Tuple w.length k),
      (ReachLe (fun a b => E a b = true) d sVal u →
        ∃ stV, ntmRuns (tcVerifyM m k ex M_wn) w Sp stV (setTuple (stSF sc fd) W uT u)
          (setTuple (stSF sc fd) W uT u) true) ∧
      (∀ stV s' b, ntmRuns (tcVerifyM m k ex M_wn) w Sp stV (setTuple (stSF sc fd) W uT u) s' b →
        s' = setTuple (stSF sc fd) W uT u ∧ b = true ∧ ReachLe (fun a b => E a b = true) d sVal u) :=
    fun sc fd u => tcVerify_spec M_wn w Sp W hn hW hSp env sVal tVal E hEdgeWN _ d hd u
      (hSF_ok sc fd u)
      (fun i => by
        rw [setTuple_other _ _ _ (fun _ h => by simp [tcDistT, uT, Fin.ext_iff] at h; omega),
          hSF_other _ _ _ (fun _ h => by simp [tcDistT, seenT, Fin.ext_iff] at h; omega)
            (by simp [tcDistT, foundT, Fin.ext_iff]; omega), hDist i])
      (fun i => setTuple_at huI _ _ _ _)
      (fun i => by
        rw [setTuple_other _ _ _ (fun _ h => by simp [tcWalkT, uT, Fin.ext_iff] at h; omega),
          hSF_other _ _ _ (fun _ h => by simp [tcWalkT, seenT, Fin.ext_iff] at h; omega)
            (by simp [tcWalkT, foundT, Fin.ext_iff]; omega), hBlkW i])
      (fun i => by
        rw [setTuple_other _ _ _ (fun _ h => by simp [tcNextT, uT, Fin.ext_iff] at h; omega),
          hSF_other _ _ _ (fun _ h => by simp [tcNextT, seenT, Fin.ext_iff] at h; omega)
            (by simp [tcNextT, foundT, Fin.ext_iff]; omega), hBlkN i])
      (fun i => by
        rw [setTuple_other _ _ _ (fun _ h => by simp [tcStepT, uT, Fin.ext_iff] at h; omega),
          hSF_other _ _ _ (fun _ h => by simp [tcStepT, seenT, Fin.ext_iff] at h; omega)
            (by simp [tcStepT, foundT, Fin.ext_iff]; omega), hBlkS i])
  have hIncSeen : ∀ sc fd (u : Tuple w.length k), sc < w.length ^ k →
      ntmComputes (dtmTupleInc nT seenT).2.2.toNTM w Sp
        (setTuple (stSF sc fd) W uT u) (setTuple (stSF (sc + 1) fd) W uT u) false := by
    intro sc fd u hsc
    obtain ⟨_, _, hi⟩ := dtmTupleInc_runs nT seenT w Sp W w.length (setTuple (stSF sc fd) W uT u)
      hn (ofLexIdx w.length hn (k + 1) sc)
      (fun _ h => by simp [nT, seenT, Fin.ext_iff] at h; omega) hseenI hStS hSp (hOk.2.1 nT)
      (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, uT, Fin.ext_iff] at h; omega),
            hSF_other _ _ _ (fun _ h => by simp [nT, seenT, Fin.ext_iff] at h; omega)
              (by simp [nT, foundT, Fin.ext_iff]), hOk.2.2.1]; exact valTape_spec hW)
      (fun i => ⟨hOk.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [seenT, uT, Fin.ext_iff] at h; omega),
          hSF_seen sc fd i]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
    rw [lexIdx_ofLexIdx hn (by omega), Nat.mod_eq_of_lt (show sc + 1 < w.length ^ (k + 1) by omega),
      decide_eq_false (show sc + 1 ≠ w.length ^ (k + 1) by omega)] at hi
    have hEq : setTuple (setTuple (stSF sc fd) W uT u) W seenT
        (ofLexIdx w.length hn (k + 1) (sc + 1)) = setTuple (stSF (sc + 1) fd) W uT u := by
      dsimp only [stSF]
      rw [setTuple_comm (fun _ _ h => by simp [uT, seenT, Fin.ext_iff] at h; omega)]
      congr 1
      rw [setTuple_comm (fun _ _ h => by simp [foundT, seenT, Fin.ext_iff] at h; omega),
        setTuple_setTuple]
    rw [hEq] at hi; exact dtmRuns_toNTM_computes hi
  have hFinalCheck : ∀ sc fd, sc ≤ w.length ^ k →
      (sc = reachLeCount hn E d sVal →
        ntmComputes
          (ntmIte (dtmTupleEq seenT cntT).2.2.toNTM
            (ntmSaveOut (ntmNeg (dtmTupleEq foundT zeroT).2.2.toNTM)
              (ntmSeq (dtmTupleErase uT).2.2.toNTM
                (ntmSeq (dtmTupleErase seenT).2.2.toNTM (dtmTupleErase foundT).2.2.toNTM)))
            (ntmAbort tTot))
          w Sp (setTuple (stSF sc fd) W uT (ofLexIdx w.length hn k 0)) st fd) ∧
      (sc ≠ reachLeCount hn E d sVal →
        ∀ kF s' bF, ¬ ntmRuns
          (ntmIte (dtmTupleEq seenT cntT).2.2.toNTM
            (ntmSaveOut (ntmNeg (dtmTupleEq foundT zeroT).2.2.toNTM)
              (ntmSeq (dtmTupleErase uT).2.2.toNTM
                (ntmSeq (dtmTupleErase seenT).2.2.toNTM (dtmTupleErase foundT).2.2.toNTM)))
            (ntmAbort tTot))
          w Sp kF (setTuple (stSF sc fd) W uT (ofLexIdx w.length hn k 0)) s' bF) := by
    intro sc fd hsc
    let sFin := setTuple (stSF sc fd) W uT (ofLexIdx w.length hn k 0)
    obtain ⟨_, _, hqSC⟩ := dtmTupleEq_runs seenT cntT w Sp W w.length sFin
      (ofLexIdx w.length hn (k + 1) sc) (ofLexIdx w.length hn (k + 1) (reachLeCount hn E d sVal))
      (fun i h => by simp [seenT, cntT, Fin.ext_iff] at h; have := i.isLt; omega) hStS hSp
      (fun i => ⟨hOk.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [seenT, uT, Fin.ext_iff] at h; omega),
          hSF_seen sc fd i]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
      (fun i => ⟨hOk.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, uT, Fin.ext_iff] at h; omega),
          hSF_other _ _ _ (fun _ h => by simp [cntT, seenT, Fin.ext_iff] at h; omega)
            (by simp [cntT, foundT, Fin.ext_iff]; omega), hCnt i]
        exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
    have hrc_le : reachLeCount hn E d sVal ≤ w.length ^ k := prefixCount_le hn _ _
    have hqSC_eq : tupleEq (ofLexIdx w.length hn (k + 1) sc)
        (ofLexIdx w.length hn (k + 1) (reachLeCount hn E d sVal)) =
        decide (sc = reachLeCount hn E d sVal) := by
      apply Bool.eq_iff_iff.mpr; rw [tupleEq_eq_true, decide_eq_true_eq]
      exact ⟨fun h => by
        have := congrArg lexIdx h
        rw [lexIdx_ofLexIdx hn (by omega), lexIdx_ofLexIdx hn (by omega)] at this; exact this,
        fun h => by rw [h]⟩
    rw [hqSC_eq] at hqSC
    constructor
    · intro heq; rw [decide_eq_true heq] at hqSC
      obtain ⟨_, _, hqFZ⟩ := dtmTupleEq_runs foundT zeroT w Sp W w.length sFin
        (tcFlagTup hge2 fd) (tcFlagTup hge2 false)
        (fun _ h => by simp [foundT, zeroT, Fin.ext_iff] at h) hStS hSp
        (fun i => ⟨hOk.2.1 _, by
          have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]
          rw [setTuple_other _ _ _ (fun _ h => by simp [foundT, uT, Fin.ext_iff] at h; omega),
            hSF_fd sc fd]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
        (fun i => ⟨hOk.2.1 _, by
          have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]
          rw [setTuple_other _ _ _ (fun _ h => by simp [zeroT, uT, Fin.ext_iff] at h; omega),
            hSF_other _ _ _ (fun _ h => by simp [zeroT, seenT, Fin.ext_iff] at h; omega)
              (by simp [zeroT, foundT, Fin.ext_iff]), hOk.2.2.2.2.2.2.1]
          exact valTape_spec (Nat.lt_trans hn hW)⟩)
      rw [tcFlagTup_eq hge2 fd] at hqFZ
      have hnegF := ntmComputes_neg (s₂ := sFin) hStS (dtmRuns_toNTM_computes hqFZ)
      rw [Bool.not_not] at hnegF
      obtain ⟨_, _, heU⟩ := dtmTupleErase_runs uT w Sp W sFin _ huI hStS hSp
        (fun i => ⟨hOk.2.1 _, by
          rw [setTuple_at huI]; exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
      rw [eraseTuple_setTuple (stSF sc fd) W _ (fun i => by
        rw [hSF_other _ _ _ (fun _ h => by simp [uT, seenT, Fin.ext_iff] at h; omega)
          (by simp [uT, foundT, Fin.ext_iff]; omega)]; exact hBlkU i)] at heU
      obtain ⟨_, _, heS⟩ := dtmTupleErase_runs seenT w Sp W (stSF sc fd) _ hseenI hStS hSp
        (fun i => ⟨hOk.2.1 _, hSF_seen sc fd i ▸ (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
      obtain ⟨_, _, heF⟩ := dtmTupleErase_runs foundT w Sp W (eraseTuple (stSF sc fd) seenT)
        (fun _ j => decide ((tcFlagTup hge2 fd 0).val / 2 ^ j.val % 2 = 1))
        (fin1_fn_inj foundT) hStS hSp (fun i => ⟨hOk.2.1 _, by
          have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]
          rw [eraseTuple_other _ (fun _ h => by simp [foundT, seenT, Fin.ext_iff] at h; omega),
            hSF_fd sc fd]; exact (valTape_spec (Nat.lt_trans (tcFlagTup hge2 fd 0).isLt hW)).2⟩)
      have hRest : eraseTuple (eraseTuple (stSF sc fd) seenT) foundT = st := by
        dsimp only [stSF]
        rw [eraseTuple_setTuple_comm (ts₁ := foundT) (ts₂ := seenT)
              (fun _ _ h => by simp [foundT, seenT, Fin.ext_iff] at h; omega),
          eraseTuple_setTuple (ts := seenT) _ _ _ hBlkSeen,
          eraseTuple_setTuple (ts := foundT) _ _ _ (fun i => by
            have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; exact hBlkF)]
      rw [hRest] at heF
      exact ntmComputes_ite (dtmRuns_toNTM_computes hqSC)
        (ntmComputes_saveOut hStS hnegF
          (ntmComputes_seq (dtmRuns_toNTM_computes heU)
            (ntmComputes_seq (dtmRuns_toNTM_computes heS) (dtmRuns_toNTM_computes heF))))
    · intro hne kF s' bF hrF
      rw [decide_eq_false hne] at hqSC
      obtain ⟨kQ, kR, sQ, bQ, rQ, rR⟩ := ntmRuns_ite_elim hrF
      have ⟨_, hbQ⟩ := (dtmRuns_toNTM_computes hqSC).2 kQ sQ bQ rQ; subst hbQ
      exact not_ntmRuns_abort w Sp _ _ _ _ rR
  let M_uStep := ntmIte (ntmFlip tTot)
    (ntmSeq (tcVerifyM m k ex M_wn)
      (ntmIte (dtmTupleInc nT seenT).2.2.toNTM (ntmAbort tTot)
        (ntmIte (dtmTupleEq uT vT).2.2.toNTM (tcSetFlag m k ex foundT)
          (ntmIte M_uv (tcSetFlag m k ex foundT) (dtmConst tTot true).toNTM))))
    (dtmConst tTot true).toNTM
  refine ⟨?_, ?_⟩
  · let fC : Nat → TMState tTot := fun idx =>
      stSF (prefixCount hn (reachLeB E d sVal) idx) (prefFound idx)
    obtain ⟨_, hLoop⟩ := ntmForAllTuples_complete nT uT M_uStep w Sp W w.length hn hW
      (fun _ h => by simp [nT, uT, Fin.ext_iff] at h; omega) huI hSp fC (fun _ _ => hStS)
      (fun _ _ => ⟨hOk.2.1 nT, by
        rw [hSF_other _ _ _ (fun _ h => by simp [nT, seenT, Fin.ext_iff] at h; omega)
          (by simp [nT, foundT, Fin.ext_iff]), hOk.2.2.1]; exact valTape_spec hW⟩)
      (fun _ _ _ => hOk.2.1 _)
      (fun i => by
        rw [hSF_other _ _ _ (fun _ h => by simp [uT, seenT, Fin.ext_iff] at h; omega)
          (by simp [uT, foundT, Fin.ext_iff]; omega), hBlkU i]
        exact tapeBlank_ready blankTape_spec W)
      (fun idx hlt => by
        let uCur := ofLexIdx w.length hn k idx
        have hpc_le : prefixCount hn (reachLeB E d sVal) idx ≤ idx := prefixCount_le hn _ _
        cases hR : reachLeB E d sVal uCur with
        | false =>
          have hEqF : fC (idx + 1) = fC idx := by
            dsimp only [fC]; rw [prefixCount, hPrefFound_succ idx hlt, hR]; simp
          rw [hEqF]
          exact ⟨_, _, ntmRuns_ite (ntmRuns_flip false w Sp _ hStS)
            (dtmRuns_toNTM (dtmRuns_const true w Sp _ hStS))⟩
        | true =>
          obtain ⟨_, hVr⟩ := (hVerAt _ _ uCur).1 ((reachLeB_eq_true E d sVal uCur).mp hR)
          have hInc := hIncSeen (prefixCount hn (reachLeB E d sVal) idx) (prefFound idx) uCur
            (by omega)
          have hH := hHit (prefixCount hn (reachLeB E d sVal) idx + 1) (prefFound idx) uCur
          obtain ⟨_, hRest⟩ := (ntmComputes_ite (T := ntmAbort tTot) hInc hH).1
          have hEqF : fC (idx + 1) =
              stSF (prefixCount hn (reachLeB E d sVal) idx + 1)
                (prefFound idx || (tupleEq uCur v || E uCur v)) := by
            dsimp only [fC]; rw [prefixCount, hPrefFound_succ idx hlt, hR]; simp [uCur]
          rw [hEqF]
          exact ⟨_, _, ntmRuns_ite (ntmRuns_flip true w Sp _ hStS) (ntmRuns_ite hVr hRest)⟩)
    obtain ⟨kFr, hFr⟩ := (hFinalCheck (reachLeCount hn E d sVal) (prefFound (w.length ^ k))
      (prefixCount_le hn _ _)).1 rfl |>.1
    have hFr' : ntmRuns
        (ntmIte (dtmTupleEq seenT cntT).2.2.toNTM
          (ntmSaveOut (ntmNeg (dtmTupleEq foundT zeroT).2.2.toNTM)
            (ntmSeq (dtmTupleErase uT).2.2.toNTM
              (ntmSeq (dtmTupleErase seenT).2.2.toNTM (dtmTupleErase foundT).2.2.toNTM)))
          (ntmAbort tTot))
        w Sp kFr (setTuple (fC (w.length ^ k)) W uT (ofLexIdx w.length hn k 0)) st
        (reachLeB E (d + 1) sVal v) := by
      simpa only [fC, reachLeCount, hPrefFound_full] using hFr
    exact ⟨_, ntmRuns_ite (dtmRuns_toNTM hZs)
      (ntmRuns_ite (dtmRuns_toNTM hZf)
        (ntmRuns_ite hLoop (show if false = true then _ else _ from hFr')))⟩
  · intro steps s' out hrun
    obtain ⟨k1, k2, s1, b1, r1, r2⟩ := ntmRuns_ite_elim hrun
    have ⟨hs1, hb1⟩ := (dtmRuns_toNTM_computes hZs).2 k1 s1 b1 r1; subst hs1; subst hb1
    obtain ⟨k3, k4, s2, b2, r3, r4⟩ := ntmRuns_ite_elim r2
    have ⟨hs2, hb2⟩ := (dtmRuns_toNTM_computes hZf).2 k3 s2 b2 r3; subst hs2; subst hb2
    obtain ⟨k5, k6, s3, b3, r5, r6⟩ := ntmRuns_ite_elim r4
    let Inv (idx : Nat) (sCur : TMState tTot) : Prop :=
      ∃ sc fd, sCur = stSF sc fd ∧ sc ≤ prefixCount hn (reachLeB E d sVal) idx ∧
        (fd = true → prefFound idx = true) ∧
        (sc = prefixCount hn (reachLeB E d sVal) idx → fd = prefFound idx)
    obtain ⟨hb3, sEnd, hs3, sc, fd, hsEnd, hsc_le, hfd_imp, hfd_eq⟩ :=
      ntmForAllTuples_sound nT uT M_uStep w Sp W w.length (stSF 0 false) s3 k5 b3 hn hW
        (fun _ h => by simp [nT, uT, Fin.ext_iff] at h; omega) huI hSp Inv
        ⟨0, false, rfl, Nat.le_refl 0, (fun h => by cases h), fun _ => rfl⟩
        (fun _ _ _ ⟨_, _, heq, _⟩ => by
          subst heq; refine ⟨hStS, hOk.2.1 nT, ?_, fun _ => hOk.2.1 _⟩
          rw [hSF_other _ _ _ (fun _ h => by simp [nT, seenT, Fin.ext_iff] at h; omega)
            (by simp [nT, foundT, Fin.ext_iff]), hOk.2.2.1]; exact valTape_spec hW)
        (fun i => by
          rw [hSF_other _ _ _ (fun _ h => by simp [uT, seenT, Fin.ext_iff] at h; omega)
            (by simp [uT, foundT, Fin.ext_iff]; omega), hBlkU i]
          exact tapeBlank_ready blankTape_spec W)
        (fun idx hlt stU sU1 sU2 bU ⟨sc, fd, hsU1, hle, himp, heqF⟩ hrU => by
          subst hsU1
          let uCur := ofLexIdx w.length hn k idx
          have hpc_le : prefixCount hn (reachLeB E d sVal) idx ≤ idx := prefixCount_le hn _ _
          obtain ⟨kC, kB, sC, bC, rC, rB⟩ := ntmRuns_ite_elim hrU
          have hsC := ntmRuns_flip_elim rC; subst hsC
          cases bC with
          | false =>
            have ⟨hsU2, _⟩ := (dtmRuns_toNTM_computes
              (dtmRuns_const true w Sp (setTuple (stSF sc fd) W uT uCur) hStS)).2 kB sU2 bU
              (by simpa only [Bool.false_eq_true, ↓reduceIte] using rB)
            refine ⟨stSF sc fd, hsU2, sc, fd, rfl, ?_, ?_, ?_⟩
            · unfold prefixCount; omega
            · intro hfd; rw [hPrefFound_succ idx hlt, himp hfd]; rfl
            · intro hscEq
              have hRfalse : reachLeB E d sVal uCur = false := by
                cases hR : reachLeB E d sVal uCur with
                | false => rfl
                | true =>
                  unfold prefixCount at hscEq; rw [hR] at hscEq; simp at hscEq; omega
              have hscOld : sc = prefixCount hn (reachLeB E d sVal) idx := by
                unfold prefixCount at hscEq; rw [hRfalse] at hscEq; simp at hscEq; exact hscEq
              rw [hPrefFound_succ idx hlt, hRfalse, Bool.false_and, Bool.or_false]; exact heqF hscOld
          | true =>
            obtain ⟨kV, kI, sV, bV, rV, rI⟩ := ntmRuns_ite_elim rB
            have ⟨hsV, hbV, hReach⟩ := (hVerAt sc fd uCur).2 kV sV bV rV; subst hsV; subst hbV
            have hRtrue : reachLeB E d sVal uCur = true :=
              (reachLeB_eq_true E d sVal uCur).mpr hReach
            obtain ⟨kInc, kH, sInc, bInc, rInc, rH⟩ := ntmRuns_ite_elim rI
            have ⟨hsInc, hbInc⟩ := (hIncSeen sc fd uCur (by omega)).2 kInc sInc bInc rInc
            subst hsInc; subst hbInc
            have ⟨hsU2, _⟩ := (hHit (sc + 1) fd uCur).2 kH sU2 bU rH
            refine ⟨stSF (sc + 1) (fd || (tupleEq uCur v || E uCur v)), hsU2,
              sc + 1, fd || (tupleEq uCur v || E uCur v), rfl, ?_, ?_, ?_⟩
            · unfold prefixCount; rw [hRtrue]; simp; omega
            · intro hfd; rw [hPrefFound_succ idx hlt, hRtrue, Bool.true_and]
              rcases Bool.or_eq_true _ _ |>.mp hfd with h1 | h2
              · rw [himp h1]; rfl
              · rw [h2]; simp
            · intro hscEq
              have hscOld : sc = prefixCount hn (reachLeB E d sVal) idx := by
                unfold prefixCount at hscEq; rw [hRtrue] at hscEq; simp at hscEq; omega
              rw [hPrefFound_succ idx hlt, hRtrue, Bool.true_and, heqF hscOld])
        r5
    subst hb3; subst hs3; subst hsEnd
    have hsc_pow : sc ≤ w.length ^ k := Nat.le_trans hsc_le (prefixCount_le hn _ _)
    by_cases hEqRC : sc = reachLeCount hn E d sVal
    · have hF := (hFinalCheck sc fd hsc_pow).1 hEqRC
      have hfd_res : fd = reachLeB E (d + 1) sVal v := (hfd_eq hEqRC).trans hPrefFound_full
      have hRes := hF.2 k6 s' out (by simpa only [Bool.false_eq_true, ↓reduceIte] using r6)
      rwa [hfd_res] at hRes
    · exact absurd (by simpa only [Bool.false_eq_true, ↓reduceIte] using r6)
        ((hFinalCheck sc fd hsc_pow).2 hEqRC k6 s' out)

private def tcOuterSt {m k ex n : Nat} (hge2 : 2 ≤ n) (s : TMState (tcTot m k ex)) (W : Nat)
    (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (d : Nat) (ans : Bool) :
    TMState (tcTot m k ex) :=
  setTuple (setTuple (setTuple (setTuple (setTuple s W (tcCurT m k ex) sVal) W (tcTgtT m k ex) tVal)
    W (tcCntT m k ex) (ofLexIdx n (by omega) (k + 1) (reachLeCount (by omega) E d sVal)))
    W (tcAnsT m k ex) (tcFlagTup hge2 ans)) W (tcZeroT m k ex) (tcFlagTup hge2 false)

private def tcAnyReached {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (sVal tVal : Tuple n k)
    (d : Nat) : Bool :=
  (List.range d).any fun j => reachLeB E (j + 1) sVal tVal

private theorem tcOuterSt_ok {m k ex n : Nat} (hge2 : 2 ≤ n) (env : Fin m → Fin n)
    (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (W : Nat)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env) (d : Nat) (ans : Bool) :
    TCOuterOk env sVal tVal W (tcOuterSt hge2 s W sVal tVal E d ans) := by
  have hcurI : ∀ i j, tcCurT m k ex i = tcCurT m k ex j → i = j :=
    fun _ _ h => Fin.ext (by simp [tcCurT, Fin.ext_iff] at h; omega)
  have htgtI : ∀ i j, tcTgtT m k ex i = tcTgtT m k ex j → i = j :=
    fun _ _ h => Fin.ext (by simp [tcTgtT, Fin.ext_iff] at h; omega)
  have hSkip : ∀ (r : Fin (tcTot m k ex)),
      (∀ i, r ≠ tcCurT m k ex i) → (∀ i, r ≠ tcTgtT m k ex i) → (∀ i, r ≠ tcCntT m k ex i) →
      (∀ i, r ≠ tcAnsT m k ex i) → (∀ i, r ≠ tcZeroT m k ex i) →
      (tcOuterSt hge2 s W sVal tVal E d ans).workTape r = s.workTape r := fun r h1 h2 h3 h4 h5 => by
    dsimp only [tcOuterSt]
    rw [setTuple_other _ _ _ h5, setTuple_other _ _ _ h4, setTuple_other _ _ _ h3,
      setTuple_other _ _ _ h2, setTuple_other _ _ _ h1]
  refine ⟨hI.1, hI.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSkip _ (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h; omega)
      (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h)
      (fun _ h => by simp [Fin.ext_iff] at h), hI.2.2.1]
  · intro i
    rw [hSkip _ (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h; omega)
      (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h; omega)
      (fun _ h => by simp [Fin.ext_iff] at h; omega), hI.2.2.2.1 i]
  · intro i; dsimp only [tcOuterSt]
    rw [setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega), setTuple_at hcurI]
  · intro i; dsimp only [tcOuterSt]
    rw [setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega), setTuple_at htgtI]
  · dsimp only [tcOuterSt]; rw [setTuple_at (fin1_fn_inj (tcZeroT m k ex))]; rfl
  · intro j
    rw [hSkip _ (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h; omega)
      (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h; omega)
      (fun _ h => by simp [Fin.ext_iff] at h; omega)]
    simpa only [Nat.add_assoc] using hI.2.2.2.2 ⟨11 * k + 6 + j.val, by omega⟩

private theorem tcOuterSt_other {m k ex n : Nat} (hge2 : 2 ≤ n) (s : TMState (tcTot m k ex))
    (W : Nat) (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (d : Nat) (ans : Bool)
    (r : Fin (tcTot m k ex))
    (h1 : ∀ i, r ≠ tcCurT m k ex i) (h2 : ∀ i, r ≠ tcTgtT m k ex i)
    (h3 : ∀ i, r ≠ tcCntT m k ex i) (h4 : r ≠ tcAnsT m k ex 0) (h5 : r ≠ tcZeroT m k ex 0) :
    (tcOuterSt hge2 s W sVal tVal E d ans).workTape r = s.workTape r := by
  dsimp only [tcOuterSt]
  rw [setTuple_other _ _ _ (fun i h => by
        have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this] at h; exact h5 h),
    setTuple_other _ _ _ (fun i h => by
        have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this] at h; exact h4 h),
    setTuple_other _ _ _ h3, setTuple_other _ _ _ h2, setTuple_other _ _ _ h1]

private theorem tcOuterSt_cnt {m k ex n : Nat} (hge2 : 2 ≤ n) (s : TMState (tcTot m k ex))
    (W : Nat) (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (d : Nat) (ans : Bool)
    (i : Fin (k + 1)) :
    (tcOuterSt hge2 s W sVal tVal E d ans).workTape (tcCntT m k ex i) =
      valTape W (ofLexIdx n (by omega) (k + 1) (reachLeCount (by omega) E d sVal) i).val := by
  have hcntI : ∀ a b, tcCntT m k ex a = tcCntT m k ex b → a = b :=
    fun _ _ h => Fin.ext (by simp [tcCntT, Fin.ext_iff] at h; omega)
  dsimp only [tcOuterSt]
  rw [setTuple_other _ _ _ (fun _ h => by simp [tcCntT, tcZeroT, Fin.ext_iff] at h; omega),
    setTuple_other _ _ _ (fun _ h => by simp [tcCntT, tcAnsT, Fin.ext_iff] at h; omega),
    setTuple_at hcntI]

private theorem tcOuterSt_ans {m k ex n : Nat} (hge2 : 2 ≤ n) (s : TMState (tcTot m k ex))
    (W : Nat) (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (d : Nat) (ans : Bool) :
    (tcOuterSt hge2 s W sVal tVal E d ans).workTape (tcAnsT m k ex 0) =
      valTape W (tcFlagTup hge2 ans 0).val := by
  dsimp only [tcOuterSt]
  rw [setTuple_other _ _ _ (fun _ h => by simp [tcAnsT, tcZeroT, Fin.ext_iff] at h),
    setTuple_at (fin1_fn_inj (tcAnsT m k ex))]

private abbrev tcVSt {m k ex n : Nat} (hge2 : 2 ≤ n) (s : TMState (tcTot m k ex)) (W : Nat)
    (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (d idx : Nat) :
    TMState (tcTot m k ex) :=
  setTuple (setTuple (tcOuterSt hge2 s W sVal tVal E d (tcAnyReached E sVal tVal d ||
      (decide (lexIdx tVal < idx) && reachLeB E (d + 1) sVal tVal))) W
    (tcDistT m k ex) (ofLexIdx n (by omega) k d)) W (tcCntNextT m k ex)
    (ofLexIdx n (by omega) (k + 1) (prefixCount (by omega) (reachLeB E (d + 1) sVal) idx))

private theorem tcVSt_eqNext {m k ex n : Nat} (hge2 : 2 ≤ n) (s : TMState (tcTot m k ex)) (W : Nat)
    (sVal tVal : Tuple n k) (E : Tuple n k → Tuple n k → Bool) (d idx : Nat)
    (hlt : idx < n ^ k) (hRv : reachLeB E (d + 1) sVal (ofLexIdx n (by omega) k idx) = true)
    (hvt : ofLexIdx n (by omega) k idx = tVal) :
    let hn : 0 < n := by omega
    let vCur := ofLexIdx n hn k idx
    setTuple (setTuple (setTuple (tcVSt hge2 s W sVal tVal E d idx) W (tcVT m k ex) vCur) W
      (tcCntNextT m k ex) (ofLexIdx n hn (k + 1) (prefixCount hn (reachLeB E (d + 1) sVal) idx + 1)))
      W (tcAnsT m k ex) (tcFlagTup hge2 true) =
    setTuple (tcVSt hge2 s W sVal tVal E d (idx + 1)) W (tcVT m k ex) vCur := by
  have hn : 0 < n := by omega
  have hltT : lexIdx tVal = idx := by rw [← hvt, lexIdx_ofLexIdx hn hlt]
  have hRtv : reachLeB E (d + 1) sVal tVal = true := hvt ▸ hRv
  have hvI : ∀ i j, tcVT m k ex i = tcVT m k ex j → i = j :=
    fun _ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega)
  have hdistI : ∀ i j, tcDistT m k ex i = tcDistT m k ex j → i = j :=
    fun _ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega)
  have hcntNI : ∀ i j, tcCntNextT m k ex i = tcCntNextT m k ex j → i = j :=
    fun _ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega)
  ext
  · rfl
  · next r => rfl
  · next r p =>
    dsimp only [tcVSt]
    rw [prefixCount, hRv, hRtv, decide_eq_true (show lexIdx tVal < idx + 1 by omega)]
    simp only [↓reduceIte, Bool.and_true, Bool.or_true]
    by_cases h1 : r = tcAnsT m k ex 0
    · subst h1
      rw [setTuple_at (fin1_fn_inj (tcAnsT m k ex)),
        setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
        setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
        setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega), tcOuterSt_ans]
    · have h1' : ∀ i : Fin 1, r ≠ tcAnsT m k ex i := fun i h =>
        h1 (by have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [← this]; exact h)
      rw [setTuple_other _ _ _ h1']
      by_cases h2 : ∃ i, r = tcCntNextT m k ex i
      · obtain ⟨i, rfl⟩ := h2
        rw [setTuple_at hcntNI, setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega),
          setTuple_at hcntNI]
      · rw [setTuple_other _ _ _ (fun i h => h2 ⟨i, h⟩)]
        by_cases h3 : ∃ i, r = tcVT m k ex i
        · obtain ⟨i, rfl⟩ := h3; rw [setTuple_at hvI, setTuple_at hvI]
        · rw [setTuple_other _ _ _ (fun i h => h3 ⟨i, h⟩),
            setTuple_other _ _ _ (fun i h => h3 ⟨i, h⟩),
            setTuple_other _ _ _ (fun i h => h2 ⟨i, h⟩),
            setTuple_other _ _ _ (fun i h => h2 ⟨i, h⟩)]
          by_cases h4 : ∃ i, r = tcDistT m k ex i
          · obtain ⟨i, rfl⟩ := h4; rw [setTuple_at hdistI, setTuple_at hdistI]
          · rw [setTuple_other _ _ _ (fun i h => h4 ⟨i, h⟩),
              setTuple_other _ _ _ (fun i h => h4 ⟨i, h⟩)]
            dsimp only [tcOuterSt]
            by_cases h5 : r = tcZeroT m k ex 0
            · subst h5; rw [setTuple_at (fin1_fn_inj (tcZeroT m k ex)),
                setTuple_at (fin1_fn_inj (tcZeroT m k ex))]
            · have h5' : ∀ i : Fin 1, r ≠ tcZeroT m k ex i := fun i h =>
                h5 (by have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [← this]; exact h)
              rw [setTuple_other _ _ _ h5', setTuple_other _ _ _ h5',
                setTuple_other _ _ _ h1', setTuple_other _ _ _ h1']

private theorem tcDStepClean_computes {m k ex : Nat}
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (sVal tVal : Tuple w.length k)
    (E : Tuple w.length k → Tuple w.length k → Bool)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env) (d : Nat) :
    let hn : 0 < w.length := by omega
    ntmComputes (tcDStepCleanM m k ex)
      w Sp (setTuple (tcVSt hge2 s W sVal tVal E d (w.length ^ k)) W (tcVT m k ex)
        (ofLexIdx w.length hn k 0))
      (setTuple (tcOuterSt hge2 s W sVal tVal E (d + 1) (tcAnyReached E sVal tVal (d + 1))) W
        (tcDistT m k ex) (ofLexIdx w.length hn k d))
      true := by
  have hn : 0 < w.length := by omega
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
  let distT := tcDistT m k ex; let vT := tcVT m k ex; let cntT := tcCntT m k ex
  let cntNextT := tcCntNextT m k ex; let ansT := tcAnsT m k ex
  have hvI : ∀ i j, vT i = vT j → i = j := fun _ _ h => Fin.ext (by simp [vT, Fin.ext_iff] at h; omega)
  have hcntI : ∀ i j, cntT i = cntT j → i = j := fun _ _ h => Fin.ext (by simp [cntT, Fin.ext_iff] at h; omega)
  have hcntNI : ∀ i j, cntNextT i = cntNextT j → i = j :=
    fun _ _ h => Fin.ext (by simp [cntNextT, Fin.ext_iff] at h; omega)
  have hAnySucc : (tcAnyReached E sVal tVal d || (decide (lexIdx tVal < w.length ^ k) &&
      reachLeB E (d + 1) sVal tVal)) = tcAnyReached E sVal tVal (d + 1) := by
    simp only [tcAnyReached, List.range_succ, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, decide_eq_true (lexIdx_lt tVal), Bool.true_and]
  let sAfterV := setTuple (tcVSt hge2 s W sVal tVal E d (w.length ^ k)) W vT (ofLexIdx w.length hn k 0)
  obtain ⟨_, _, hCpC⟩ := dtmTupleCopy_runs cntNextT cntT w Sp W w.length sAfterV
    (ofLexIdx w.length hn (k + 1) (reachLeCount hn E (d + 1) sVal))
    (fun _ _ h => by simp [cntNextT, cntT, Fin.ext_iff] at h; omega) hcntI hS hSp
    (fun i => ⟨hI.2.1 _, by
      dsimp only [sAfterV, tcVSt]
      rw [setTuple_other _ _ _ (fun _ h => by simp [cntNextT, vT, Fin.ext_iff] at h; omega),
        setTuple_at hcntNI]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
    (fun i => ⟨hI.2.1 _, by
      dsimp only [sAfterV, tcVSt]
      rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, vT, Fin.ext_iff] at h; omega),
        setTuple_other _ _ _ (fun _ h => by simp [cntT, Fin.ext_iff] at h; omega),
        setTuple_other _ _ _ (fun _ h => by simp [cntT, Fin.ext_iff] at h; omega),
        tcOuterSt_cnt hge2 s W sVal tVal E d _ i]
      exact tapeBits_ready (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
  let sCp := setTuple (setTuple (setTuple (tcOuterSt hge2 s W sVal tVal E (d + 1)
    (tcAnyReached E sVal tVal (d + 1))) W distT (ofLexIdx w.length hn k d)) W
    cntNextT (ofLexIdx w.length hn (k + 1) (reachLeCount hn E (d + 1) sVal))) W
    vT (ofLexIdx w.length hn k 0)
  have hCpCEq : setTuple sAfterV W cntT
      (ofLexIdx w.length hn (k + 1) (reachLeCount hn E (d + 1) sVal)) = sCp := by
    dsimp only [sAfterV, sCp, tcVSt, tcOuterSt]; rw [hAnySucc]
    rw [setTuple_comm (fun _ _ h => by simp [vT, cntT, Fin.ext_iff] at h; omega)]; congr 1
    rw [setTuple_comm (fun _ _ h => by simp [cntT, Fin.ext_iff] at h; omega)]; congr 1
    rw [setTuple_comm (fun _ _ h => by simp [cntT, Fin.ext_iff] at h; omega)]; congr 1
    rw [setTuple_comm (fun _ _ h => by simp [tcZeroT, cntT, Fin.ext_iff] at h; omega)]; congr 1
    rw [setTuple_comm (fun _ _ h => by simp [cntT, Fin.ext_iff] at h; omega), setTuple_setTuple]
  rw [hCpCEq] at hCpC
  obtain ⟨_, _, hErCN⟩ := dtmTupleErase_runs cntNextT w Sp W sCp _ hcntNI hS hSp
    (fun i => ⟨hI.2.1 _, by
      dsimp only [sCp]
      rw [setTuple_other _ _ _ (fun _ h => by simp [cntNextT, vT, Fin.ext_iff] at h; omega),
        setTuple_at hcntNI]; exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
  let sAfterCN := setTuple (setTuple (tcOuterSt hge2 s W sVal tVal E (d + 1)
    (tcAnyReached E sVal tVal (d + 1))) W distT (ofLexIdx w.length hn k d)) W
    vT (ofLexIdx w.length hn k 0)
  have hErCNEq : eraseTuple sCp cntNextT = sAfterCN := by
    dsimp only [sCp, sAfterCN]
    rw [eraseTuple_setTuple_comm (ts₁ := vT) (ts₂ := cntNextT)
          (fun _ _ h => by simp [vT, cntNextT, Fin.ext_iff] at h; omega),
      eraseTuple_setTuple (ts := cntNextT) _ _ _ (fun i => by
        rw [setTuple_other _ _ _ (fun _ h => by simp [cntNextT, distT, Fin.ext_iff] at h; omega),
          tcOuterSt_other hge2 s W sVal tVal E _ _ _
            (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
            (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
            (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
            (by simp [cntNextT, Fin.ext_iff]; omega) (by simp [cntNextT, Fin.ext_iff]; omega)]
        simpa only [cntNextT, tcCntNextT, Nat.add_assoc] using hI.2.2.2.2 ⟨9 * k + 1 + i.val, by omega⟩)]
  rw [hErCNEq] at hErCN
  obtain ⟨_, _, hErV⟩ := dtmTupleErase_runs vT w Sp W sAfterCN _ hvI hS hSp
    (fun i => ⟨hI.2.1 _, by dsimp only [sAfterCN]; rw [setTuple_at hvI]
                            exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
  rw [show eraseTuple sAfterCN vT = setTuple (tcOuterSt hge2 s W sVal tVal E (d + 1)
      (tcAnyReached E sVal tVal (d + 1))) W distT (ofLexIdx w.length hn k d) from
    eraseTuple_setTuple (ts := vT) _ _ _ (fun i => by
      rw [setTuple_other _ _ _ (fun _ h => by simp [vT, distT, Fin.ext_iff] at h; omega),
        tcOuterSt_other hge2 s W sVal tVal E _ _ _
          (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
          (by simp [vT, Fin.ext_iff]; omega) (by simp [vT, Fin.ext_iff]; omega)]
      simpa only [vT, tcVT, Nat.add_assoc] using hI.2.2.2.2 ⟨3 * k + i.val, by omega⟩)] at hErV
  exact ntmComputes_seq (ntmComputes_seq (dtmRuns_toNTM_computes hCpC)
    (dtmRuns_toNTM_computes hErCN)) (dtmRuns_toNTM_computes hErV)

private theorem tcVStep_computes {Q_test : Type} {m k ex : Nat}
    (M_test : NTM Q_test (tcTot m k ex))
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (sVal tVal : Tuple w.length k)
    (E : Tuple w.length k → Tuple w.length k → Bool)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env) (d idx : Nat) (hlt : idx < w.length ^ k)
    (hTest : ∀ (st : TMState (tcTot m k ex)) (v : Tuple w.length k),
      TCOuterOk env sVal tVal W st →
      (∀ i, st.workTape (tcDistT m k ex i) = valTape W (ofLexIdx w.length (by omega) k d i).val) →
      (∀ i, st.workTape (tcCntT m k ex i) =
        valTape W (ofLexIdx w.length (by omega) (k + 1) (reachLeCount (by omega) E d sVal) i).val) →
      (∀ i, st.workTape (tcVT m k ex i) = valTape W (v i).val) →
      (∀ i, st.workTape (tcUT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcWalkT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcNextT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcStepT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcSeenT m k ex i) = blankTape) →
      st.workTape (tcFoundT m k ex 0) = blankTape →
      ntmComputes M_test w Sp st st (reachLeB E (d + 1) sVal v)) :
    ntmComputes
      (ntmIte M_test
        (ntmSeq (dtmTupleInc (tcNT m k ex) (tcCntNextT m k ex)).2.2.toNTM
          (ntmIte (dtmTupleEq (tcVT m k ex) (tcTgtT m k ex)).2.2.toNTM
            (tcSetFlag m k ex (tcAnsT m k ex)) (dtmConst (tcTot m k ex) true).toNTM))
        (dtmConst (tcTot m k ex) true).toNTM)
      w Sp
      (setTuple (tcVSt hge2 s W sVal tVal E d idx) W (tcVT m k ex) (ofLexIdx w.length (by omega) k idx))
      (setTuple (tcVSt hge2 s W sVal tVal E d (idx + 1)) W (tcVT m k ex) (ofLexIdx w.length (by omega) k idx))
      (!(reachLeB E (d + 1) sVal (ofLexIdx w.length (by omega) k idx) &&
        tupleEq (ofLexIdx w.length (by omega) k idx) tVal)) := by
  have hn : 0 < w.length := by omega
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
  have hpow_lt : w.length ^ k < w.length ^ (k + 1) := by
    rw [Nat.pow_succ]; have : w.length ^ k * 2 ≤ w.length ^ k * w.length := Nat.mul_le_mul_left _ hge2
    have := Nat.pow_pos (a := w.length) (n := k) hn; omega
  let nT := tcNT m k ex; let tgtT := tcTgtT m k ex; let distT := tcDistT m k ex
  let vT := tcVT m k ex; let cntNextT := tcCntNextT m k ex; let ansT := tcAnsT m k ex
  have hdistI : ∀ i j, distT i = distT j → i = j := fun _ _ h => Fin.ext (by simp [distT, Fin.ext_iff] at h; omega)
  have hvI : ∀ i j, vT i = vT j → i = j := fun _ _ h => Fin.ext (by simp [vT, Fin.ext_iff] at h; omega)
  have hcntNI : ∀ i j, cntNextT i = cntNextT j → i = j :=
    fun _ _ h => Fin.ext (by simp [cntNextT, Fin.ext_iff] at h; omega)
  let vCur := ofLexIdx w.length hn k idx
  let sv := setTuple (tcVSt hge2 s W sVal tVal E d idx) W vT vCur
  let ansIdx := tcAnyReached E sVal tVal d || (decide (lexIdx tVal < idx) && reachLeB E (d + 1) sVal tVal)
  have hO := tcOuterSt_ok hge2 env sVal tVal E W s hI d ansIdx
  have hKeep : ∀ r : Fin (tcTot m k ex), (∀ i, r ≠ vT i) → (∀ i, r ≠ cntNextT i) → (∀ i, r ≠ distT i) →
      sv.workTape r = (tcOuterSt hge2 s W sVal tVal E d ansIdx).workTape r := fun r h1 h2 h3 => by
    dsimp only [sv, tcVSt, ansIdx]; rw [setTuple_other _ _ _ h1, setTuple_other _ _ _ h2, setTuple_other _ _ _ h3]
  have hKeepO : ∀ r : Fin (tcTot m k ex),
      (r.val < 1 + m + 2 * k ∨ (1 + m + 4 * k ≤ r.val ∧ r.val < 1 + m + 9 * k + 1) ∨
        1 + m + 10 * k + 2 ≤ r.val) →
      sv.workTape r = (tcOuterSt hge2 s W sVal tVal E d ansIdx).workTape r := fun r hr =>
    hKeep r (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
      (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
      (fun _ h => by simp [distT, Fin.ext_iff] at h; omega)
  have hBlk : ∀ (r : Fin (tcTot m k ex)), 1 + m + 4 * k ≤ r.val →
      (r.val < 1 + m + 8 * k ∨ (1 + m + 10 * k + 2 ≤ r.val ∧ r.val ≤ 1 + m + 11 * k + 3)) →
      sv.workTape r = blankTape := fun r hlo hhi => by
    rw [hKeepO r (by rcases hhi with h | h <;> omega),
      tcOuterSt_other hge2 s W sVal tVal E _ _ _
        (fun _ h => by simp [Fin.ext_iff] at h; omega) (fun _ h => by simp [Fin.ext_iff] at h; omega)
        (fun _ h => by simp [Fin.ext_iff] at h; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]
    have hr : r = ⟨1 + m + (r.val - (1 + m)), by unfold tcTot; omega⟩ := Fin.ext (by simp; omega)
    rw [hr]; exact hI.2.2.2.2 ⟨r.val - (1 + m), by omega⟩
  have hST : ntmComputes M_test w Sp sv sv (reachLeB E (d + 1) sVal vCur) :=
    hTest sv vCur
      ⟨hI.1, hI.2.1,
        by rw [hKeepO _ (Or.inl (by simp; omega))]; exact hO.2.2.1,
        fun i => by rw [hKeepO _ (Or.inl (by simp; omega))]; exact hO.2.2.2.1 i,
        fun i => by rw [hKeepO _ (Or.inl (by simp; omega))]; exact hO.2.2.2.2.1 i,
        fun i => by rw [hKeepO _ (Or.inl (by simp; omega))]; exact hO.2.2.2.2.2.1 i,
        by rw [hKeepO _ (Or.inr (Or.inr (by simp; omega)))]; exact hO.2.2.2.2.2.2.1,
        fun j => by rw [hKeepO _ (Or.inr (Or.inr (by simp; omega)))]; exact hO.2.2.2.2.2.2.2 j⟩
      (fun i => by
        rw [setTuple_other _ _ _ (fun _ h => by simp [vT, Fin.ext_iff] at h; omega),
          setTuple_other _ _ _ (fun _ h => by simp [Fin.ext_iff] at h; omega), setTuple_at hdistI])
      (fun i => by rw [hKeepO _ (Or.inr (Or.inl (by simp; omega))), tcOuterSt_cnt])
      (fun i => setTuple_at hvI _ _ _ _)
      (fun i => hBlk (tcUT m k ex i) (by simp) (Or.inl (by simp; omega)))
      (fun i => hBlk (tcWalkT m k ex i) (by simp; omega) (Or.inl (by simp; omega)))
      (fun i => hBlk (tcNextT m k ex i) (by simp; omega) (Or.inl (by simp; omega)))
      (fun i => hBlk (tcStepT m k ex i) (by simp; omega) (Or.inl (by simp; omega)))
      (fun i => hBlk (tcSeenT m k ex i) (by simp; omega) (Or.inr (by simp; omega)))
      (hBlk (tcFoundT m k ex 0) (by simp; omega) (Or.inr ⟨by simp; omega, by simp⟩))
  cases hRv : reachLeB E (d + 1) sVal vCur with
  | false =>
    rw [hRv] at hST
    have hvEq : tcVSt hge2 s W sVal tVal E d (idx + 1) = tcVSt hge2 s W sVal tVal E d idx := by
      dsimp only [tcVSt]; rw [prefixCount, hRv]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hlt' : lexIdx tVal = idx
      · have htEq : tVal = vCur := by have := ofLexIdx_lexIdx hn tVal; rw [hlt'] at this; exact this.symm
        rw [htEq, hRv]; simp
      · have hiff : decide (lexIdx tVal < idx + 1) = decide (lexIdx tVal < idx) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        rw [hiff]
    rw [hvEq]; simp only [Bool.false_and, Bool.not_false]
    exact ntmComputes_ite hST (dtmRuns_toNTM_computes (dtmRuns_const true w Sp sv hS))
  | true =>
    rw [hRv] at hST
    have hpc_le := prefixCount_le hn (reachLeB E (d + 1) sVal) idx
    obtain ⟨_, _, hiCN⟩ := dtmTupleInc_runs nT cntNextT w Sp W w.length sv hn
      (ofLexIdx w.length hn (k + 1) (prefixCount hn (reachLeB E (d + 1) sVal) idx))
      (fun _ h => by simp [nT, cntNextT, Fin.ext_iff] at h; omega) hcntNI hS hSp (hI.2.1 nT)
      (by rw [hKeepO _ (Or.inl (by simp [nT]; omega)), hO.2.2.1]; exact valTape_spec hW)
      (fun i => ⟨hI.2.1 _, by
        dsimp only [sv, tcVSt]
        rw [setTuple_other _ _ _ (fun _ h => by simp [cntNextT, vT, Fin.ext_iff] at h; omega),
          setTuple_at hcntNI]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
    rw [lexIdx_ofLexIdx hn (by omega),
      Nat.mod_eq_of_lt (show prefixCount hn (reachLeB E (d + 1) sVal) idx + 1 < w.length ^ (k + 1) by omega)] at hiCN
    let sv' := setTuple sv W cntNextT
      (ofLexIdx w.length hn (k + 1) (prefixCount hn (reachLeB E (d + 1) sVal) idx + 1))
    obtain ⟨_, _, hqVT⟩ := dtmTupleEq_runs vT tgtT w Sp W w.length sv' vCur tVal
      (fun i h => by simp [vT, tgtT, Fin.ext_iff] at h; have := i.isLt; omega) hS hSp
      (fun i => ⟨hI.2.1 _, by
        dsimp only [sv', sv]
        rw [setTuple_other _ _ _ (fun _ h => by simp [vT, cntNextT, Fin.ext_iff] at h; omega),
          setTuple_at hvI]; exact valTape_spec (Nat.lt_trans (vCur i).isLt hW)⟩)
      (fun i => ⟨hI.2.1 _, by
        rw [setTuple_other _ _ _ (fun _ h => by simp [tgtT, cntNextT, Fin.ext_iff] at h; omega),
          hKeepO _ (Or.inl (by simp [tgtT]; omega)), hO.2.2.2.2.2.1 i]
        exact valTape_spec (Nat.lt_trans (tVal i).isLt hW)⟩)
    by_cases hvt : vCur = tVal
    · have hteqT : tupleEq vCur tVal = true := (tupleEq_eq_true vCur tVal).mpr hvt
      rw [hteqT] at hqVT
      have hSetA := tcSetFlag_computes ansT w Sp W hge2 sv' hW hSp (by simp [ansT, Fin.ext_iff]) hS (hI.2.1 nT)
        (by rw [setTuple_other _ _ _ (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega),
              hKeepO _ (Or.inl (by simp; omega)), hO.2.2.1]; exact valTape_spec hW)
        ⟨hI.2.1 _, by
          rw [setTuple_other _ _ _ (fun _ h => by simp [ansT, cntNextT, Fin.ext_iff] at h; omega),
            hKeepO _ (Or.inr (Or.inr (by simp [ansT]; omega))), tcOuterSt_ans]
          exact tapeBits_ready (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩
      rw [tcVSt_eqNext hge2 s W sVal tVal E d idx hlt hRv hvt] at hSetA
      rw [show tupleEq (ofLexIdx w.length (by omega) k idx) tVal = true from hteqT]
      simp only [Bool.true_and, Bool.not_true]
      exact ntmComputes_ite hST (ntmComputes_seq (dtmRuns_toNTM_computes hiCN)
        (ntmComputes_ite (dtmRuns_toNTM_computes hqVT) hSetA))
    · have hqF : tupleEq vCur tVal = false := by
        cases h : tupleEq vCur tVal with
        | false => rfl | true => exact absurd ((tupleEq_eq_true _ _).mp h) hvt
      rw [hqF] at hqVT
      have hEqNext : sv' = setTuple (tcVSt hge2 s W sVal tVal E d (idx + 1)) W vT vCur := by
        have hneT : lexIdx tVal ≠ idx := fun h => hvt (by
          have := ofLexIdx_lexIdx hn tVal; rw [h] at this; exact this)
        have hiff : decide (lexIdx tVal < idx + 1) = decide (lexIdx tVal < idx) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        dsimp only [sv', sv, tcVSt]; rw [prefixCount, hRv, hiff]; simp only [↓reduceIte]
        rw [setTuple_comm (fun _ _ h => by simp [vT, cntNextT, Fin.ext_iff] at h; omega), setTuple_setTuple]
      change dtmRuns _ w Sp _ sv sv' _ at hiCN
      rw [hEqNext] at hiCN hqVT
      rw [show tupleEq (ofLexIdx w.length (by omega) k idx) tVal = false from hqF]
      simp only [Bool.true_and, Bool.not_false]
      exact ntmComputes_ite hST (ntmComputes_seq (dtmRuns_toNTM_computes hiCN)
        (ntmComputes_ite (dtmRuns_toNTM_computes hqVT)
          (dtmRuns_toNTM_computes (dtmRuns_const true w Sp _ hS))))

private theorem tcDStep_computes {Q_test : Type} {m k ex : Nat}
    (M_test : NTM Q_test (tcTot m k ex))
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (sVal tVal : Tuple w.length k)
    (E : Tuple w.length k → Tuple w.length k → Bool)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env) (d : Nat)
    (hTest : ∀ (st : TMState (tcTot m k ex)) (v : Tuple w.length k),
      TCOuterOk env sVal tVal W st →
      (∀ i, st.workTape (tcDistT m k ex i) = valTape W (ofLexIdx w.length (by omega) k d i).val) →
      (∀ i, st.workTape (tcCntT m k ex i) =
        valTape W (ofLexIdx w.length (by omega) (k + 1) (reachLeCount (by omega) E d sVal) i).val) →
      (∀ i, st.workTape (tcVT m k ex i) = valTape W (v i).val) →
      (∀ i, st.workTape (tcUT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcWalkT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcNextT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcStepT m k ex i) = blankTape) →
      (∀ i, st.workTape (tcSeenT m k ex i) = blankTape) →
      st.workTape (tcFoundT m k ex 0) = blankTape →
      ntmComputes M_test w Sp st st (reachLeB E (d + 1) sVal v)) :
    ntmComputes (tcDStepM m k ex M_test) w Sp
      (setTuple (tcOuterSt hge2 s W sVal tVal E d (tcAnyReached E sVal tVal d)) W
        (tcDistT m k ex) (ofLexIdx w.length (by omega) k d))
      (setTuple (tcOuterSt hge2 s W sVal tVal E (d + 1) (tcAnyReached E sVal tVal (d + 1))) W
        (tcDistT m k ex) (ofLexIdx w.length (by omega) k d))
      true := by
  have hn : 0 < w.length := by omega
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
  let nT := tcNT m k ex; let distT := tcDistT m k ex; let vT := tcVT m k ex; let cntNextT := tcCntNextT m k ex
  have hvI : ∀ i j, vT i = vT j → i = j := fun _ _ h => Fin.ext (by simp [vT, Fin.ext_iff] at h; omega)
  have hcntNI : ∀ i j, cntNextT i = cntNextT j → i = j :=
    fun _ _ h => Fin.ext (by simp [cntNextT, Fin.ext_iff] at h; omega)
  obtain ⟨_, _, hZcN⟩ := dtmTupleZero_runs nT cntNextT w Sp W w.length
    (setTuple (tcOuterSt hge2 s W sVal tVal E d (tcAnyReached E sVal tVal d)) W distT (ofLexIdx w.length hn k d)) hn
    (fun _ h => by simp [nT, cntNextT, Fin.ext_iff] at h; omega) hcntNI hS hSp (hI.2.1 nT)
    (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, distT, Fin.ext_iff] at h; omega),
          (tcOuterSt_ok hge2 env sVal tVal E W s hI d _).2.2.1]; exact valTape_spec hW)
    (fun i => ⟨hI.2.1 _, by
      rw [setTuple_other _ _ _ (fun _ h => by simp [cntNextT, distT, Fin.ext_iff] at h; omega),
        tcOuterSt_other hge2 s W sVal tVal E _ _ _
          (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [cntNextT, Fin.ext_iff] at h; omega)
          (by simp [cntNextT, Fin.ext_iff]; omega) (by simp [cntNextT, Fin.ext_iff]; omega)]
      have hb : s.workTape (cntNextT i) = blankTape := by
        simpa only [cntNextT, tcCntNextT, Nat.add_assoc] using hI.2.2.2.2 ⟨9 * k + 1 + i.val, by omega⟩
      rw [hb]; exact tapeBlank_ready blankTape_spec W⟩)
  have hvSt0 : setTuple (setTuple (tcOuterSt hge2 s W sVal tVal E d (tcAnyReached E sVal tVal d)) W
      distT (ofLexIdx w.length hn k d)) W cntNextT (ofLexIdx w.length hn (k + 1) 0) =
      tcVSt hge2 s W sVal tVal E d 0 := by
    dsimp only [tcVSt, distT, cntNextT]; simp [prefixCount]
  rw [hvSt0] at hZcN
  have hVloop := ntmForAllTuples_computes nT vT
    (ntmIte M_test (ntmSeq (dtmTupleInc nT cntNextT).2.2.toNTM
      (ntmIte (dtmTupleEq vT (tcTgtT m k ex)).2.2.toNTM (tcSetFlag m k ex (tcAnsT m k ex))
        (dtmConst (tcTot m k ex) true).toNTM)) (dtmConst (tcTot m k ex) true).toNTM)
    w Sp W w.length hn hW (fun _ h => by simp [nT, vT, Fin.ext_iff] at h; omega) hvI hSp
    (tcVSt hge2 s W sVal tVal E d)
    (fun idx => !(reachLeB E (d + 1) sVal (ofLexIdx w.length hn k idx) &&
      tupleEq (ofLexIdx w.length hn k idx) tVal))
    (fun _ _ => hS)
    (fun idx _ => ⟨hI.2.1 nT, by
      dsimp only [tcVSt]
      rw [setTuple_other _ _ _ (fun _ h => by simp [nT, Fin.ext_iff] at h; omega),
        setTuple_other _ _ _ (fun _ h => by simp [nT, Fin.ext_iff] at h; omega),
        (tcOuterSt_ok hge2 env sVal tVal E W s hI d _).2.2.1]; exact valTape_spec hW⟩)
    (fun _ _ _ => hI.2.1 _)
    (fun i => by
      dsimp only [tcVSt]
      rw [setTuple_other _ _ _ (fun _ h => by simp [vT, Fin.ext_iff] at h; omega),
        setTuple_other _ _ _ (fun _ h => by simp [vT, Fin.ext_iff] at h; omega),
        tcOuterSt_other hge2 s W sVal tVal E _ _ _
          (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [vT, Fin.ext_iff] at h; omega)
          (by simp [vT, Fin.ext_iff]; omega) (by simp [vT, Fin.ext_iff]; omega)]
      have hb : s.workTape (vT i) = blankTape := by
        simpa only [vT, tcVT, Nat.add_assoc] using hI.2.2.2.2 ⟨3 * k + i.val, by omega⟩
      rw [hb]; exact tapeBlank_ready blankTape_spec W)
    (fun idx hlt => tcVStep_computes M_test w Sp W hge2 hW hSp env sVal tVal E s hI d idx hlt hTest)
  exact ntmComputes_seq (ntmComputes_seq (dtmRuns_toNTM_computes hZcN) hVloop)
    (tcDStepClean_computes w Sp W hge2 hW hSp env sVal tVal E s hI d)

private theorem tcMainInit_computes {m k ex : Nat} (sArg tArg : Fin k → Fin m)
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (E : Tuple w.length k → Tuple w.length k → Bool)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env) :
    ntmComputes (tcMainInitM m k ex sArg tArg) w Sp s
      (tcOuterSt hge2 s W (fun i => env (sArg i)) (fun i => env (tArg i)) E 0
        (tcAnyReached E (fun i => env (sArg i)) (fun i => env (tArg i)) 0)) true := by
  have hn : 0 < w.length := by omega
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
  have hpow_lt : w.length ^ k < w.length ^ (k + 1) := by
    rw [Nat.pow_succ]; have : w.length ^ k * 2 ≤ w.length ^ k * w.length := Nat.mul_le_mul_left _ hge2
    have := Nat.pow_pos (a := w.length) (n := k) hn; omega
  let nT := tcNT m k ex; let curT := tcCurT m k ex; let tgtT := tcTgtT m k ex
  let cntT := tcCntT m k ex; let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  have hcurI : ∀ i j, curT i = curT j → i = j := fun _ _ h => Fin.ext (by simp [curT, Fin.ext_iff] at h; omega)
  have htgtI : ∀ i j, tgtT i = tgtT j → i = j := fun _ _ h => Fin.ext (by simp [tgtT, Fin.ext_iff] at h; omega)
  have hcntI : ∀ i j, cntT i = cntT j → i = j := fun _ _ h => Fin.ext (by simp [cntT, Fin.ext_iff] at h; omega)
  let sVal : Tuple w.length k := fun i => env (sArg i)
  let tVal : Tuple w.length k := fun i => env (tArg i)
  let s1 := setTuple s W curT sVal; let s2 := setTuple s1 W tgtT tVal
  obtain ⟨_, _, hC1⟩ := dtmTupleCopy_runs (fun i => ⟨1 + (sArg i).val, by unfold tcTot; omega⟩) curT w Sp W
    w.length s sVal (fun i _ h => by simp [curT, Fin.ext_iff] at h; have := (sArg i).isLt; omega) hcurI hS hSp
    (fun i => ⟨hI.2.1 _, hI.2.2.2.1 (sArg i) ▸ valTape_spec (Nat.lt_trans (sVal i).isLt hW)⟩)
    (fun i => ⟨hI.2.1 _, hI.2.2.2.2 ⟨i.val, by omega⟩ ▸ tapeBlank_ready blankTape_spec W⟩)
  obtain ⟨_, _, hC2⟩ := dtmTupleCopy_runs (fun i => ⟨1 + (tArg i).val, by unfold tcTot; omega⟩) tgtT w Sp W
    w.length s1 tVal (fun i _ h => by simp [tgtT, Fin.ext_iff] at h; have := (tArg i).isLt; omega) htgtI hS hSp
    (fun i => ⟨hI.2.1 _, by
      rw [setTuple_other _ _ _ (fun _ h => by simp [curT, Fin.ext_iff] at h; have := (tArg i).isLt; omega),
        hI.2.2.2.1 (tArg i)]; exact valTape_spec (Nat.lt_trans (tVal i).isLt hW)⟩)
    (fun i => ⟨hI.2.1 _, by
      rw [setTuple_other _ _ _ (fun _ h => by simp [tgtT, curT, Fin.ext_iff] at h; omega)]
      rw [show s.workTape (tgtT i) = blankTape from by
        simpa only [tgtT, tcTgtT, Nat.add_assoc] using hI.2.2.2.2 ⟨k + i.val, by omega⟩]
      exact tapeBlank_ready blankTape_spec W⟩)
  have hS2 : ∀ r : Fin (tcTot m k ex), (∀ i, r ≠ curT i) → (∀ i, r ≠ tgtT i) → s2.workTape r = s.workTape r :=
    fun r h1 h2 => by dsimp only [s2, s1]; rw [setTuple_other _ _ _ h2, setTuple_other _ _ _ h1]
  obtain ⟨_, _, hZc⟩ := dtmTupleZero_runs nT cntT w Sp W w.length s2 hn
    (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega) hcntI hS hSp (hI.2.1 nT)
    (by rw [hS2 _ (fun _ h => by simp [nT, curT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [nT, tgtT, Fin.ext_iff] at h; omega), hI.2.2.1]; exact valTape_spec hW)
    (fun i => ⟨hI.2.1 _, by
      rw [hS2 _ (fun _ h => by simp [cntT, curT, Fin.ext_iff] at h; omega)
        (fun _ h => by simp [cntT, tgtT, Fin.ext_iff] at h; omega)]
      rw [show s.workTape (cntT i) = blankTape from by
        simpa only [cntT, tcCntT, Nat.add_assoc] using hI.2.2.2.2 ⟨8 * k + i.val, by omega⟩]
      exact tapeBlank_ready blankTape_spec W⟩)
  let sZc := setTuple s2 W cntT (ofLexIdx w.length hn (k + 1) 0)
  have hN_s2 : s2.workTape nT = valTape W w.length := by
    rw [hS2 _ (fun _ h => by simp [nT, curT, Fin.ext_iff] at h; omega)
      (fun _ h => by simp [nT, tgtT, Fin.ext_iff] at h; omega), hI.2.2.1]
  obtain ⟨_, _, hIc⟩ := dtmTupleInc_runs nT cntT w Sp W w.length sZc hn (ofLexIdx w.length hn (k + 1) 0)
    (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega) hcntI hS hSp (hI.2.1 nT)
    (by dsimp only [sZc]; rw [setTuple_other _ _ _ (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega),
          hN_s2]; exact valTape_spec hW)
    (fun i => ⟨hI.2.1 _, by dsimp only [sZc]; rw [setTuple_at hcntI]
                            exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
  rw [setTuple_setTuple, lexIdx_ofLexIdx hn (Nat.pow_pos hn), Nat.zero_add,
    Nat.mod_eq_of_lt (show 1 < w.length ^ (k + 1) by have := Nat.pow_pos (a := w.length) (n := k) hn; omega),
    show ofLexIdx w.length hn (k + 1) 1 = ofLexIdx w.length hn (k + 1) (reachLeCount hn E 0 sVal) from
      congrArg _ (reachLeCount_zero hn E sVal).symm] at hIc
  let sIc := setTuple s2 W cntT (ofLexIdx w.length hn (k + 1) (reachLeCount hn E 0 sVal))
  have hN_sIc : sIc.workTape nT = valTape W w.length := by
    dsimp only [sIc]; rw [setTuple_other _ _ _ (fun _ h => by simp [nT, cntT, Fin.ext_iff] at h; omega), hN_s2]
  obtain ⟨_, _, hZa⟩ := dtmTupleZero_runs nT ansT w Sp W w.length sIc hn
    (fun _ h => by simp [nT, ansT, Fin.ext_iff] at h) (fin1_fn_inj ansT) hS hSp (hI.2.1 nT)
    (hN_sIc ▸ valTape_spec hW)
    (fun i => ⟨hI.2.1 _, by
      have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; dsimp only [sIc]
      rw [setTuple_other _ _ _ (fun _ h => by simp [ansT, cntT, Fin.ext_iff] at h; omega),
        hS2 _ (fun _ h => by simp [ansT, curT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [ansT, tgtT, Fin.ext_iff] at h; omega)]
      rw [show s.workTape (ansT 0) = blankTape from by
        simpa only [ansT, tcAnsT, Nat.add_assoc] using hI.2.2.2.2 ⟨11 * k + 4, by omega⟩]
      exact tapeBlank_ready blankTape_spec W⟩)
  obtain ⟨_, _, hZz⟩ := dtmTupleZero_runs nT zeroT w Sp W w.length
    (setTuple sIc W ansT (ofLexIdx w.length hn 1 0)) hn
    (fun _ h => by simp [nT, zeroT, Fin.ext_iff] at h) (fin1_fn_inj zeroT) hS hSp (hI.2.1 nT)
    (by rw [setTuple_other _ _ _ (fun _ h => by simp [nT, ansT, Fin.ext_iff] at h), hN_sIc]
        exact valTape_spec hW)
    (fun i => ⟨hI.2.1 _, by
      have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; dsimp only [sIc]
      rw [setTuple_other _ _ _ (fun _ h => by simp [zeroT, ansT, Fin.ext_iff] at h),
        setTuple_other _ _ _ (fun _ h => by simp [zeroT, cntT, Fin.ext_iff] at h; omega),
        hS2 _ (fun _ h => by simp [zeroT, curT, Fin.ext_iff] at h; omega)
          (fun _ h => by simp [zeroT, tgtT, Fin.ext_iff] at h; omega)]
      rw [show s.workTape (zeroT 0) = blankTape from by
        simpa only [zeroT, tcZeroT, Nat.add_assoc] using hI.2.2.2.2 ⟨11 * k + 5, by omega⟩]
      exact tapeBlank_ready blankTape_spec W⟩)
  have hInitEq : setTuple (setTuple sIc W ansT (ofLexIdx w.length hn 1 0)) W zeroT
      (ofLexIdx w.length hn 1 0) = tcOuterSt hge2 s W sVal tVal E 0 (tcAnyReached E sVal tVal 0) := by
    have h0 : ofLexIdx w.length hn 1 0 = tcFlagTup hge2 false := by
      funext i; have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega); rw [hi0]; ext
      simp [ofLexIdx, consTuple, tcFlagTup]
    dsimp only [sIc, tcOuterSt, tcAnyReached]; simp only [List.range_zero, List.any_nil]; congr 1; congr 1
  rw [hInitEq] at hZz
  exact ntmComputes_seq (ntmComputes_seq (ntmComputes_seq (ntmComputes_seq (ntmComputes_seq
    (dtmRuns_toNTM_computes hC1) (dtmRuns_toNTM_computes hC2))
    (dtmRuns_toNTM_computes hZc)) (dtmRuns_toNTM_computes hIc))
    (dtmRuns_toNTM_computes hZa)) (dtmRuns_toNTM_computes hZz)

private theorem tcMainClean_computes {m k ex : Nat}
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (sVal tVal : Tuple w.length k)
    (E : Tuple w.length k → Tuple w.length k → Bool)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env) :
    let hn : 0 < w.length := by omega
    ntmComputes (tcMainCleanM m k ex) w Sp
      (setTuple (tcOuterSt hge2 s W sVal tVal E (w.length ^ k)
        (tcAnyReached E sVal tVal (w.length ^ k))) W (tcDistT m k ex) (ofLexIdx w.length hn k 0))
      s true := by
  have hn : 0 < w.length := by omega
  let curT := tcCurT m k ex; let tgtT := tcTgtT m k ex; let distT := tcDistT m k ex
  let cntT := tcCntT m k ex; let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  have hcurI : ∀ i j, curT i = curT j → i = j := fun _ _ h => Fin.ext (by simp [curT, Fin.ext_iff] at h; omega)
  have htgtI : ∀ i j, tgtT i = tgtT j → i = j := fun _ _ h => Fin.ext (by simp [tgtT, Fin.ext_iff] at h; omega)
  have hdistI : ∀ i j, distT i = distT j → i = j := fun _ _ h => Fin.ext (by simp [distT, Fin.ext_iff] at h; omega)
  have hcntI : ∀ i j, cntT i = cntT j → i = j := fun _ _ h => Fin.ext (by simp [cntT, Fin.ext_iff] at h; omega)
  let s1 := setTuple s W curT sVal; let s2 := setTuple s1 W tgtT tVal
  let s3 := setTuple s2 W cntT (ofLexIdx w.length hn (k + 1) (reachLeCount hn E (w.length ^ k) sVal))
  let s4 := setTuple s3 W ansT (tcFlagTup hge2 (tcAnyReached E sVal tVal (w.length ^ k)))
  let s5 := setTuple s4 W zeroT (tcFlagTup hge2 false)
  have hEr : ∀ {d : Nat} (ts : Fin d → Fin (tcTot m k ex)) (st : TMState (tcTot m k ex)) (u : Tuple w.length d),
      (∀ r, st.workHead r = 0) → (∀ i j, ts i = ts j → i = j) → (∀ i, st.workTape (ts i) = blankTape) →
      ntmComputes (dtmTupleErase ts).2.2.toNTM w Sp (setTuple st W ts u) st true :=
    fun ts st u hhead hinj hblk => by
      obtain ⟨_, _, hr⟩ := dtmTupleErase_runs ts w Sp W (setTuple st W ts u)
        (fun i j => decide ((u i).val / 2 ^ j.val % 2 = 1)) hinj
        (fun r => by dsimp [setTuple]; rw [hhead]; exact Nat.zero_le Sp) hSp
        (fun i => ⟨hhead _, by rw [setTuple_at hinj]; exact (valTape_spec (Nat.lt_trans (u i).isLt hW)).2⟩)
      rw [eraseTuple_setTuple (ts := ts) st W u hblk] at hr; exact dtmRuns_toNTM_computes hr
  have hd := hEr distT s5 (ofLexIdx w.length hn k 0) hI.2.1 hdistI (fun i => by
    change (tcOuterSt hge2 s W sVal tVal E (w.length ^ k)
      (tcAnyReached E sVal tVal (w.length ^ k))).workTape (distT i) = blankTape
    rw [tcOuterSt_other hge2 s W sVal tVal E _ _ _ (fun _ h => by simp [distT, Fin.ext_iff] at h; omega)
      (fun _ h => by simp [distT, Fin.ext_iff] at h; omega) (fun _ h => by simp [distT, Fin.ext_iff] at h; omega)
      (by simp [distT, Fin.ext_iff]; omega) (by simp [distT, Fin.ext_iff]; omega)]
    simpa only [distT, tcDistT, Nat.add_assoc] using hI.2.2.2.2 ⟨2 * k + i.val, by omega⟩)
  have hz := hEr zeroT s4 (tcFlagTup hge2 false) hI.2.1 (fin1_fn_inj zeroT) (fun i => by
    have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; dsimp only [s4, s3, s2, s1]
    rw [setTuple_other _ _ _ (fun _ h => by simp [zeroT, ansT, Fin.ext_iff] at h),
      setTuple_other _ _ _ (fun _ h => by simp [zeroT, cntT, Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [zeroT, tgtT, Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [zeroT, curT, Fin.ext_iff] at h; omega)]
    simpa only [zeroT, tcZeroT, Nat.add_assoc] using hI.2.2.2.2 ⟨11 * k + 5, by omega⟩)
  have ha := hEr ansT s3 (tcFlagTup hge2 (tcAnyReached E sVal tVal (w.length ^ k)))
    hI.2.1 (fin1_fn_inj ansT) (fun i => by
    have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; dsimp only [s3, s2, s1]
    rw [setTuple_other _ _ _ (fun _ h => by simp [ansT, cntT, Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [ansT, tgtT, Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [ansT, curT, Fin.ext_iff] at h; omega)]
    simpa only [ansT, tcAnsT, Nat.add_assoc] using hI.2.2.2.2 ⟨11 * k + 4, by omega⟩)
  have hc := hEr cntT s2 (ofLexIdx w.length hn (k + 1) (reachLeCount hn E (w.length ^ k) sVal))
    hI.2.1 hcntI (fun i => by
    dsimp only [s2, s1]; rw [setTuple_other _ _ _ (fun _ h => by simp [cntT, tgtT, Fin.ext_iff] at h; omega),
      setTuple_other _ _ _ (fun _ h => by simp [cntT, curT, Fin.ext_iff] at h; omega)]
    simpa only [cntT, tcCntT, Nat.add_assoc] using hI.2.2.2.2 ⟨8 * k + i.val, by omega⟩)
  have ht := hEr tgtT s1 tVal hI.2.1 htgtI (fun i => by
    dsimp only [s1]; rw [setTuple_other _ _ _ (fun _ h => by simp [tgtT, curT, Fin.ext_iff] at h; omega)]
    simpa only [tgtT, tcTgtT, Nat.add_assoc] using hI.2.2.2.2 ⟨k + i.val, by omega⟩)
  have hu := hEr curT s sVal hI.2.1 hcurI (fun i => hI.2.2.2.2 ⟨i.val, by omega⟩)
  exact ntmComputes_seq (ntmComputes_seq (ntmComputes_seq (ntmComputes_seq (ntmComputes_seq hd hz) ha) hc) ht) hu

private theorem tcMain_computes {Q_dstep : Type} {m k ex : Nat} (sArg tArg : Fin k → Fin m)
    (M_dstep : NTM Q_dstep (tcTot m k ex))
    (w : List Bool) (Sp W : Nat) (hge2 : 2 ≤ w.length) (hW : w.length < 2 ^ W) (hSp : W + 1 ≤ Sp)
    (env : Fin m → Fin w.length) (E : Tuple w.length k → Tuple w.length k → Bool)
    (s : TMState (tcTot m k ex)) (hI : FODTCInv s W env)
    (hDStep : ∀ (d : Nat), d < w.length ^ k →
      ntmComputes M_dstep w Sp
        (setTuple (tcOuterSt hge2 s W (fun i => env (sArg i)) (fun i => env (tArg i)) E d
          (tcAnyReached E (fun i => env (sArg i)) (fun i => env (tArg i)) d)) W
          (tcDistT m k ex) (ofLexIdx w.length (by omega) k d))
        (setTuple (tcOuterSt hge2 s W (fun i => env (sArg i)) (fun i => env (tArg i)) E (d + 1)
          (tcAnyReached E (fun i => env (sArg i)) (fun i => env (tArg i)) (d + 1))) W
          (tcDistT m k ex) (ofLexIdx w.length (by omega) k d))
        true) :
    ntmComputes (tcMainM m k ex sArg tArg M_dstep) w Sp s s
      (tcReach E (fun i => env (sArg i)) (fun i => env (tArg i))) := by
  have hn : 0 < w.length := by omega
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
  let nT := tcNT m k ex; let distT := tcDistT m k ex
  let ansT := tcAnsT m k ex; let zeroT := tcZeroT m k ex
  have hdistI : ∀ i j, distT i = distT j → i = j := fun _ _ h => Fin.ext (by simp [distT, Fin.ext_iff] at h; omega)
  let sVal : Tuple w.length k := fun i => env (sArg i)
  let tVal : Tuple w.length k := fun i => env (tArg i)
  have hInit := tcMainInit_computes sArg tArg w Sp W hge2 hW hSp env E s hI
  have hDloop := ntmForAllTuples_computes nT distT M_dstep w Sp W w.length hn hW
    (fun _ h => by simp [nT, distT, Fin.ext_iff] at h; omega) hdistI hSp
    (fun d => tcOuterSt hge2 s W sVal tVal E d (tcAnyReached E sVal tVal d)) (fun _ => true)
    (fun _ _ => hS)
    (fun d _ => ⟨hI.2.1 nT, (tcOuterSt_ok hge2 env sVal tVal E W s hI d _).2.2.1 ▸ valTape_spec hW⟩)
    (fun _ _ _ => hI.2.1 _)
    (fun i => by
      rw [tcOuterSt_other hge2 s W sVal tVal E _ _ _
        (fun _ h => by simp [distT, Fin.ext_iff] at h; omega)
        (fun _ h => by simp [distT, Fin.ext_iff] at h; omega)
        (fun _ h => by simp [distT, Fin.ext_iff] at h; omega)
        (by simp [distT, Fin.ext_iff]; omega) (by simp [distT, Fin.ext_iff]; omega)]
      have hb : s.workTape (distT i) = blankTape := by
        simpa only [distT, tcDistT, Nat.add_assoc] using hI.2.2.2.2 ⟨2 * k + i.val, by omega⟩
      rw [hb]; exact tapeBlank_ready blankTape_spec W)
    hDStep
  let sDone := setTuple (tcOuterSt hge2 s W sVal tVal E (w.length ^ k)
    (tcAnyReached E sVal tVal (w.length ^ k))) W distT (ofLexIdx w.length hn k 0)
  obtain ⟨_, _, hqAns⟩ := dtmTupleEq_runs ansT zeroT w Sp W w.length sDone
    (tcFlagTup hge2 (tcAnyReached E sVal tVal (w.length ^ k))) (tcFlagTup hge2 false)
    (fun _ h => by simp [ansT, zeroT, Fin.ext_iff] at h) hS hSp
    (fun i => ⟨hI.2.1 _, by
      have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]
      rw [setTuple_other _ _ _ (fun _ h => by simp [ansT, distT, Fin.ext_iff] at h; omega),
        tcOuterSt_ans hge2 s W sVal tVal E _ _]; exact valTape_spec (Nat.lt_trans (Fin.isLt _) hW)⟩)
    (fun i => ⟨hI.2.1 _, by
      have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]
      rw [setTuple_other _ _ _ (fun _ h => by simp [zeroT, distT, Fin.ext_iff] at h; omega),
        (tcOuterSt_ok hge2 env sVal tVal E W s hI _ _).2.2.2.2.2.2.1]
      exact valTape_spec (Nat.lt_trans hn hW)⟩)
  rw [tcFlagTup_eq hge2 _] at hqAns
  have hNegAns := ntmComputes_neg (s₂ := sDone) hS (dtmRuns_toNTM_computes hqAns)
  rw [Bool.not_not] at hNegAns
  have hAnyEqTC : tcAnyReached E sVal tVal (w.length ^ k) = tcReach E sVal tVal := by
    apply Bool.eq_iff_iff.mpr
    simp only [tcAnyReached, List.any_eq_true, List.mem_range, reachLeB_eq_true,
      tcReach_eq_true, reach_short]
    constructor
    · rintro ⟨j, _, hR⟩; exact (reach_short _ _ _).mp (reach_of_reachLe hR)
    · rintro ⟨d, hd, hp⟩; exact ⟨d, hd, reachLe_iff_exists_exactPath.mpr ⟨d, by omega, hp⟩⟩
  rw [hAnyEqTC] at hNegAns
  exact ntmComputes_seq (ntmComputes_seq hInit hDloop)
    (ntmComputes_saveOut hS hNegAns (tcMainClean_computes w Sp W hge2 hW hSp env sVal tVal E s hI))

/-- `FO(TC)` two-sided nondeterministic logspace compiler (valid for `w.length ≥ 2`). -/
def compileFOTC : ∀ {m : Nat} (φ : FOTCForm m),
    Σ Q : Type, FinStates Q × NTM Q (1 + m + fotcExtra φ)
  | m, .tt => ⟨Unit, inferInstance, (dtmConst (1 + m + 0) true).toNTM⟩
  | m, .ff => ⟨Unit, inferInstance, (dtmConst (1 + m + 0) false).toNTM⟩
  | m, .input x =>
    ⟨_, finReadInputBit,
      (dtmLift2 (t := 1 + m + 1) ⟨1 + x.val, by omega⟩ ⟨1 + m, by omega⟩ dtmReadInputBit).toNTM⟩
  | m, .eq x y =>
    if x = y then ⟨Unit, inferInstance, (dtmConst (1 + m + 0) true).toNTM⟩
    else ⟨_, inferInstance,
      (dtmLift2 (t := 1 + m + 0) ⟨1 + x.val, by omega⟩ ⟨1 + y.val, by omega⟩ dtmEq).toNTM⟩
  | m, .lt x y =>
    if x = y then ⟨Unit, inferInstance, (dtmConst (1 + m + 0) false).toNTM⟩
    else ⟨_, inferInstance,
      (dtmLift2 (t := 1 + m + 0) ⟨1 + x.val, by omega⟩ ⟨1 + y.val, by omega⟩ dtmLt).toNTM⟩
  | _, .not φ => let ⟨_, hQ, M⟩ := compileFOTC φ; ⟨_, finNeg hQ, ntmNeg M⟩
  | m, .and φ ψ =>
    let ⟨_, hQ1, M1⟩ := compileFOTC φ; let ⟨_, hQ2, M2⟩ := compileFOTC ψ
    ⟨_, finIte hQ1 hQ2 (inferInstance : FinStates Unit),
      ntmIte (ntmWiden (by simp [fotcExtra]; omega) M1)
        (ntmWiden (by simp [fotcExtra]; omega) M2) (dtmConst _ false).toNTM⟩
  | m, .or φ ψ =>
    let ⟨_, hQ1, M1⟩ := compileFOTC φ; let ⟨_, hQ2, M2⟩ := compileFOTC ψ
    ⟨_, finIte hQ1 (inferInstance : FinStates Unit) hQ2,
      ntmIte (ntmWiden (by simp [fotcExtra]; omega) M1)
        (dtmConst _ true).toNTM (ntmWiden (by simp [fotcExtra]; omega) M2)⟩
  | m, .ex φ =>
    let ⟨_, hQ, M⟩ := compileFOTC φ
    let tTot := 1 + m + (1 + fotcExtra φ)
    let M' := ntmLiftTape (t₂ := tTot)
      (fun i : Fin (1 + (m + 1) + fotcExtra φ) => ⟨i.val, by omega⟩) M
    ⟨_, finTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩) hQ,
      ntmTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩) M'⟩
  | m, .all φ =>
    let ⟨_, hQ, M⟩ := compileFOTC φ
    let tTot := 1 + m + (1 + fotcExtra φ)
    let M' := ntmLiftTape (t₂ := tTot)
      (fun i : Fin (1 + (m + 1) + fotcExtra φ) => ⟨i.val, by omega⟩) M
    ⟨_, finNeg (finTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩)
          (finNeg hQ)),
      ntmNeg (ntmTupleExists (t := tTot) ⟨0, by omega⟩ (fun (_ : Fin 1) => ⟨1 + m, by omega⟩)
        (ntmNeg M'))⟩
  | m, .tc k φ sArg tArg =>
    let ⟨_, hQ, Mφ⟩ := compileFOTC φ
    let ex := fotcExtra φ
    let M_test := tcStepTestM m k ex (ntmLiftTape (tcFEdgeWN m k ex) Mφ)
      (ntmLiftTape (tcFEdgeUV m k ex) Mφ)
    ⟨_, finTCMain m k ex sArg tArg (finTCDStep m k ex (finTCStepTest m k ex hQ)),
      tcMainM m k ex sArg tArg (tcDStepM m k ex M_test)⟩

/-- Main two-sided correctness theorem for `compileFOTC` (for `w.length ≥ 2`, space `lenWidth n + 1`). -/
theorem compileFOTC_computes : ∀ {m : Nat} (φ : FOTCForm m) (w : List Bool) (Sp : Nat)
    (_ : 2 ≤ w.length) (env : Fin m → Fin w.length) (s : TMState (1 + m + fotcExtra φ)),
    lenWidth w.length + 1 ≤ Sp → FODTCInv s (lenWidth w.length) env →
    ntmComputes (compileFOTC φ).2.2 w Sp s s (evalFOTC (WordStruct.ofList w) env φ)
  | _, .tt, w, Sp, _, _, s, _, hI => by
    simpa [compileFOTC, evalFOTC] using
      dtmRuns_toNTM_computes (dtmRuns_const true w Sp s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp))
  | _, .ff, w, Sp, _, _, s, _, hI => by
    simpa [compileFOTC, evalFOTC] using
      dtmRuns_toNTM_computes (dtmRuns_const false w Sp s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp))
  | m, .input x, w, Sp, hge2, env, s, hSp, hI => by
    dsimp only [fotcExtra] at s hI ⊢
    have hn : 0 < w.length := by omega
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + 1)) ≠ ⟨1 + m, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; have := x.isLt; omega
    obtain ⟨_, _, hrun⟩ := dtmReadInputBit_lift hne w Sp (lenWidth w.length) (env x).val s
      (env x).isLt hS hSp hI.1 (hI.2.1 _) (hI.2.1 _)
      (by rw [hI.2.2.2.1 x]; exact valTape_spec (Nat.lt_trans (env x).isLt (lt_two_pow_lenWidth hn).1))
      (by have hb : s.workTape ⟨1 + m, by omega⟩ = blankTape := by
            simpa using hI.2.2.2.2 ⟨0, Nat.zero_lt_one⟩
          rw [hb]; exact blankTape_spec)
    simpa [compileFOTC, evalFOTC, WordStruct.ofList] using dtmRuns_toNTM_computes hrun
  | m, .eq x y, w, Sp, hge2, env, s, hSp, hI => by
    dsimp only [fotcExtra] at s hI ⊢
    have hn : 0 < w.length := by omega
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    simp only [compileFOTC, evalFOTC]
    by_cases hxy : x = y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]; subst hxy; simp only [decide_true]
      exact dtmRuns_toNTM_computes (dtmRuns_const true w Sp s hS)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + 0)) ≠ ⟨1 + y.val, by omega⟩ := by
        intro h; exact hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      have hx : TapeVal (s.workTape ⟨1 + x.val, by omega⟩) (lenWidth w.length) (env x).val := by
        rw [hI.2.2.2.1 x]; exact valTape_spec (Nat.lt_trans (env x).isLt (lt_two_pow_lenWidth hn).1)
      have hy : TapeVal (s.workTape ⟨1 + y.val, by omega⟩) (lenWidth w.length) (env y).val := by
        rw [hI.2.2.2.1 y]; exact valTape_spec (Nat.lt_trans (env y).isLt (lt_two_pow_lenWidth hn).1)
      have hrun :=
        dtmEq_lift hne w Sp (lenWidth w.length) s _ _ hS hSp (hI.2.1 _) (hI.2.1 _) hx.2 hy.2
      rw [bitsToNat_of_val hx.1, bitsToNat_of_val hy.1] at hrun
      have heq : decide ((env x).val = (env y).val) = decide (env x = env y) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      rw [heq] at hrun; exact dtmRuns_toNTM_computes hrun
  | m, .lt x y, w, Sp, hge2, env, s, hSp, hI => by
    dsimp only [fotcExtra] at s hI ⊢
    have hn : 0 < w.length := by omega
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    simp only [compileFOTC, evalFOTC]
    by_cases hxy : x = y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]; subst hxy; simp only [Nat.lt_irrefl, decide_false]
      exact dtmRuns_toNTM_computes (dtmRuns_const false w Sp s hS)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + 0)) ≠ ⟨1 + y.val, by omega⟩ := by
        intro h; exact hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      have hx : TapeVal (s.workTape ⟨1 + x.val, by omega⟩) (lenWidth w.length) (env x).val := by
        rw [hI.2.2.2.1 x]; exact valTape_spec (Nat.lt_trans (env x).isLt (lt_two_pow_lenWidth hn).1)
      have hy : TapeVal (s.workTape ⟨1 + y.val, by omega⟩) (lenWidth w.length) (env y).val := by
        rw [hI.2.2.2.1 y]; exact valTape_spec (Nat.lt_trans (env y).isLt (lt_two_pow_lenWidth hn).1)
      have hrun :=
        dtmLt_lift hne w Sp (lenWidth w.length) s _ _ hS hSp (hI.2.1 _) (hI.2.1 _) hx.2 hy.2
      rw [bitsToNat_of_val hx.1, bitsToNat_of_val hy.1] at hrun; exact dtmRuns_toNTM_computes hrun
  | _, .not φ, w, Sp, hge2, env, s, hSp, hI => by
    simpa [compileFOTC, evalFOTC] using
      ntmComputes_neg (fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp)
        (compileFOTC_computes φ w Sp hge2 env s hSp hI)
  | m, .and φ ψ, w, Sp, hge2, env, s, hSp, hI => by
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have h1 : 1 + m + fotcExtra φ ≤ 1 + m + max (fotcExtra φ) (fotcExtra ψ) := by omega
    have h2 : 1 + m + fotcExtra ψ ≤ 1 + m + max (fotcExtra φ) (fotcExtra ψ) := by omega
    have hr1 := ntmComputes_widen_keep h1 hS (compileFOTC_computes φ w Sp hge2 env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h1⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_left _ _)⟩⟩)
    have hr2 := ntmComputes_widen_keep h2 hS (compileFOTC_computes ψ w Sp hge2 env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h2⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _)⟩⟩)
    cases hb : evalFOTC (WordStruct.ofList w) env φ with
    | true => rw [hb] at hr1; simpa [compileFOTC, evalFOTC, hb] using ntmComputes_ite hr1 hr2
    | false =>
      rw [hb] at hr1
      simpa [compileFOTC, evalFOTC, hb] using
        ntmComputes_ite hr1 (dtmRuns_toNTM_computes (dtmRuns_const false w Sp s hS))
  | m, .or φ ψ, w, Sp, hge2, env, s, hSp, hI => by
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    have h1 : 1 + m + fotcExtra φ ≤ 1 + m + max (fotcExtra φ) (fotcExtra ψ) := by omega
    have h2 : 1 + m + fotcExtra ψ ≤ 1 + m + max (fotcExtra φ) (fotcExtra ψ) := by omega
    have hr1 := ntmComputes_widen_keep h1 hS (compileFOTC_computes φ w Sp hge2 env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h1⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_left _ _)⟩⟩)
    have hr2 := ntmComputes_widen_keep h2 hS (compileFOTC_computes ψ w Sp hge2 env
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h2⟩)) hSp
      ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i,
       fun j => hI.2.2.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _)⟩⟩)
    cases hb : evalFOTC (WordStruct.ofList w) env φ with
    | true =>
      rw [hb] at hr1
      simpa [compileFOTC, evalFOTC, hb] using
        ntmComputes_ite hr1 (dtmRuns_toNTM_computes (dtmRuns_const true w Sp s hS))
    | false => rw [hb] at hr1; simpa [compileFOTC, evalFOTC, hb] using ntmComputes_ite hr1 hr2
  | m, .ex φ, w, Sp, hge2, env, s, hSp, hI => by
    dsimp only [fotcExtra] at s hI ⊢
    have hn : 0 < w.length := by omega
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    let tTot := 1 + m + (1 + fotcExtra φ)
    let f : Fin (1 + (m + 1) + fotcExtra φ) → Fin tTot := fun i => ⟨i.val, by omega⟩
    let ts : Fin 1 → Fin tTot := fun _ => ⟨1 + m, by omega⟩
    let P : Tuple w.length 1 → Bool :=
      fun u => evalFOTC (WordStruct.ofList w) (snocEnv env (u 0)) φ
    have hrun := ntmTupleExists_computes (t := tTot) ⟨0, by omega⟩ ts
      (ntmLiftTape f (compileFOTC φ).2.2) w Sp (lenWidth w.length) w.length s hn P
      (lt_two_pow_lenWidth hn).1 (fun _ h => by simp [ts, Fin.ext_iff] at h; omega) (fin1_fn_inj ts)
      hS hSp (hI.2.1 _) (by rw [hI.2.2.1]; exact valTape_spec (lt_two_pow_lenWidth hn).1)
      (fun _ => ⟨hI.2.1 _, by simpa using hI.2.2.2.2 ⟨0, by omega⟩⟩) (fun u =>
        ntmComputes_liftTape_keep (f := f) (s₂ := setTuple s (lenWidth w.length) ts u)
          (fun _ _ h => Fin.ext (by simpa [f, Fin.ext_iff] using h)) hS
          (compileFOTC_computes φ w Sp hge2 _ _ hSp (fodtcInv_snoc hI u)))
    have hOut : tupleAny w.length 1 P = evalFOTC (WordStruct.ofList w) env (.ex φ) := by
      apply Bool.eq_iff_iff.mpr; simp only [tupleAny_eq_true, evalFOTC, finAny_eq_true, P]
      exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu⟩, fun ⟨v, hv⟩ => ⟨fun _ => v, hv⟩⟩
    rwa [hOut] at hrun
  | m, .all φ, w, Sp, hge2, env, s, hSp, hI => by
    dsimp only [fotcExtra] at s hI ⊢
    have hn : 0 < w.length := by omega
    have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
    let tTot := 1 + m + (1 + fotcExtra φ)
    let f : Fin (1 + (m + 1) + fotcExtra φ) → Fin tTot := fun i => ⟨i.val, by omega⟩
    let ts : Fin 1 → Fin tTot := fun _ => ⟨1 + m, by omega⟩
    let P : Tuple w.length 1 → Bool :=
      fun u => !evalFOTC (WordStruct.ofList w) (snocEnv env (u 0)) φ
    have hrun := ntmTupleExists_computes (t := tTot) ⟨0, by omega⟩ ts
      (ntmNeg (ntmLiftTape f (compileFOTC φ).2.2)) w Sp (lenWidth w.length) w.length s hn P
      (lt_two_pow_lenWidth hn).1 (fun _ h => by simp [ts, Fin.ext_iff] at h; omega) (fin1_fn_inj ts)
      hS hSp (hI.2.1 _) (by rw [hI.2.2.1]; exact valTape_spec (lt_two_pow_lenWidth hn).1)
      (fun _ => ⟨hI.2.1 _, by simpa using hI.2.2.2.2 ⟨0, by omega⟩⟩) (fun u =>
        ntmComputes_neg (s₂ := setTuple s (lenWidth w.length) ts u) hS
          (ntmComputes_liftTape_keep (f := f) (s₂ := setTuple s (lenWidth w.length) ts u)
            (fun _ _ h => Fin.ext (by simpa [f, Fin.ext_iff] using h)) hS
            (compileFOTC_computes φ w Sp hge2 _ _ hSp (fodtcInv_snoc hI u))))
    have hneg := ntmComputes_neg hS hrun
    have hOut : (!tupleAny w.length 1 P) = evalFOTC (WordStruct.ofList w) env (.all φ) := by
      cases ha : tupleAny w.length 1 P with
      | false =>
        symm; simp only [Bool.not_false, evalFOTC, finAll_eq_true]; intro v
        cases hv : evalFOTC (WordStruct.ofList w) (snocEnv env v) φ with
        | true => rfl
        | false =>
          have := (tupleAny_eq_true w.length 1 P).mpr ⟨fun _ => v, by simp [P, hv]⟩
          rw [ha] at this; cases this
      | true =>
        obtain ⟨u, hu⟩ := (tupleAny_eq_true w.length 1 P).mp ha
        cases hb : evalFOTC (WordStruct.ofList w) env (.all φ) with
        | false => rfl
        | true => simp only [evalFOTC, finAll_eq_true] at hb; simp [P, hb (u 0)] at hu
    rwa [hOut] at hneg
  | m, .tc k φ sArg tArg, w, Sp, hge2, env, s, hSp, hI => by
    dsimp only [fotcExtra] at s hI ⊢
    have hn : 0 < w.length := by omega
    have hW := (lt_two_pow_lenWidth hn).1
    let ex := fotcExtra φ
    let E : Tuple w.length k → Tuple w.length k → Bool := fun u v =>
      evalFOTC (WordStruct.ofList w) (appendEnv (appendEnv env u) v) φ
    have hEval : ∀ (st : TMState (tcTot m k ex))
        (f : Fin (1 + (m + k + k) + ex) → Fin (tcTot m k ex))
        (hf : ∀ a b, f a = f b → a = b) (u v : Tuple w.length k),
        st.inHead = 0 → (∀ r, st.workHead r = 0) →
        st.workTape (f ⟨0, by omega⟩) = valTape (lenWidth w.length) w.length →
        (∀ i : Fin m, st.workTape (f ⟨1 + i.val, by omega⟩) = valTape (lenWidth w.length) (env i).val) →
        (∀ i : Fin k, st.workTape (f ⟨1 + m + i.val, by omega⟩) = valTape (lenWidth w.length) (u i).val) →
        (∀ i : Fin k, st.workTape (f ⟨1 + m + k + i.val, by omega⟩) = valTape (lenWidth w.length) (v i).val) →
        (∀ j : Fin ex, st.workTape (f ⟨1 + (m + k + k) + j.val, by omega⟩) = blankTape) →
        ntmComputes (ntmLiftTape f (compileFOTC φ).2.2) w Sp st st (E u v) := by
      intro st f hf u v hin hwh h0 hEnv hU hV hEx
      have hInv : FODTCInv (st.restrict f) (lenWidth w.length) (appendEnv (appendEnv env u) v) := by
        refine ⟨hin, fun _ => hwh _, h0, fun i => ?_, hEx⟩
        unfold appendEnv; by_cases h1 : i.val < m
        · simp only [h1, show i.val < m + k by omega, ↓reduceDIte]; exact hEnv ⟨i.val, h1⟩
        · by_cases h2 : i.val < m + k
          · simp only [h1, h2, ↓reduceDIte]
            have hidx : (⟨1 + i.val, by omega⟩ : Fin (1 + (m + k + k) + ex)) =
                ⟨1 + m + (i.val - m), by omega⟩ := Fin.ext (by simp; omega)
            simp only [TMState.restrict, hidx]; exact hU ⟨i.val - m, by omega⟩
          · simp only [h2, ↓reduceDIte]
            have hidx : (⟨1 + i.val, by omega⟩ : Fin (1 + (m + k + k) + ex)) =
                ⟨1 + m + k + (i.val - (m + k)), by omega⟩ := Fin.ext (by simp; omega)
            simp only [TMState.restrict, hidx]; exact hV ⟨i.val - (m + k), by omega⟩
      exact ntmComputes_liftTape_keep (f := f) (s₂ := st) hf
        (fun r => by rw [hwh r]; exact Nat.zero_le Sp)
        (compileFOTC_computes φ w Sp hge2 _ _ hSp hInv)
    dsimp only [compileFOTC, evalFOTC]
    have hWN : ∀ (st : TMState (tcTot m k ex)) (wk z : Tuple w.length k),
        TCOuterOk env (fun i => env (sArg i)) (fun i => env (tArg i)) (lenWidth w.length) st →
        (∀ i, st.workTape (tcWalkT m k ex i) = valTape (lenWidth w.length) (wk i).val) →
        (∀ i, st.workTape (tcNextT m k ex i) = valTape (lenWidth w.length) (z i).val) →
        ntmComputes (ntmLiftTape (tcFEdgeWN m k ex) (compileFOTC φ).2.2) w Sp st st (E wk z) :=
      fun st wk z hOk hWk hNx =>
      hEval st (tcFEdgeWN m k ex) (tcFEdgeWN_inj m k ex) wk z hOk.1 hOk.2.1
        (by rw [show tcFEdgeWN m k ex ⟨0, by omega⟩ = tcNT m k ex from
              Fin.ext (by simp [tcFEdgeWN, show 0 < 1 + m by omega])]; exact hOk.2.2.1)
        (fun i => by rw [show tcFEdgeWN m k ex ⟨1 + i.val, by omega⟩ = ⟨1 + i.val, by unfold tcTot; omega⟩ from
              Fin.ext (by simp [tcFEdgeWN, show 1 + i.val < 1 + m by omega])]; exact hOk.2.2.2.1 i)
        (fun i => by rw [show tcFEdgeWN m k ex ⟨1 + m + i.val, by omega⟩ = tcWalkT m k ex i from
              Fin.ext (by simp [tcFEdgeWN, show ¬(1 + m + i.val < 1 + m) by omega,
                show 1 + m + i.val < 1 + m + k by omega])]; exact hWk i)
        (fun i => by rw [show tcFEdgeWN m k ex ⟨1 + m + k + i.val, by omega⟩ = tcNextT m k ex i from
              Fin.ext (by simp [tcFEdgeWN, show ¬(1 + m + k + i.val < 1 + m) by omega,
                show ¬(1 + m + k + i.val < 1 + m + k) by omega,
                show 1 + m + k + i.val < 1 + m + k + k by omega])]; exact hNx i)
        (fun j' => by rw [show tcFEdgeWN m k ex ⟨1 + (m + k + k) + j'.val, by omega⟩ =
              ⟨1 + m + 11 * k + 6 + j'.val, by unfold tcTot; omega⟩ from
              Fin.ext (by simp [tcFEdgeWN, show ¬(1 + (m + k + k) + j'.val < 1 + m) by omega,
                show ¬(1 + (m + k + k) + j'.val < 1 + m + k) by omega,
                show ¬(1 + (m + k + k) + j'.val < 1 + m + k + k) by omega]; omega)]; exact hOk.2.2.2.2.2.2.2 j')
    have hUV : ∀ (st : TMState (tcTot m k ex)) (u v : Tuple w.length k),
        TCOuterOk env (fun i => env (sArg i)) (fun i => env (tArg i)) (lenWidth w.length) st →
        (∀ i, st.workTape (tcUT m k ex i) = valTape (lenWidth w.length) (u i).val) →
        (∀ i, st.workTape (tcVT m k ex i) = valTape (lenWidth w.length) (v i).val) →
        ntmComputes (ntmLiftTape (tcFEdgeUV m k ex) (compileFOTC φ).2.2) w Sp st st (E u v) :=
      fun st u v hOk hU hV =>
      hEval st (tcFEdgeUV m k ex) (tcFEdgeUV_inj m k ex) u v hOk.1 hOk.2.1
        (by rw [show tcFEdgeUV m k ex ⟨0, by omega⟩ = tcNT m k ex from
              Fin.ext (by simp [tcFEdgeUV, show 0 < 1 + m by omega])]; exact hOk.2.2.1)
        (fun i => by rw [show tcFEdgeUV m k ex ⟨1 + i.val, by omega⟩ = ⟨1 + i.val, by unfold tcTot; omega⟩ from
              Fin.ext (by simp [tcFEdgeUV, show 1 + i.val < 1 + m by omega])]; exact hOk.2.2.2.1 i)
        (fun i => by rw [show tcFEdgeUV m k ex ⟨1 + m + i.val, by omega⟩ = tcUT m k ex i from
              Fin.ext (by simp [tcFEdgeUV, show ¬(1 + m + i.val < 1 + m) by omega,
                show 1 + m + i.val < 1 + m + k by omega])]; exact hU i)
        (fun i => by rw [show tcFEdgeUV m k ex ⟨1 + m + k + i.val, by omega⟩ = tcVT m k ex i from
              Fin.ext (by simp [tcFEdgeUV, show ¬(1 + m + k + i.val < 1 + m) by omega,
                show ¬(1 + m + k + i.val < 1 + m + k) by omega,
                show 1 + m + k + i.val < 1 + m + k + k by omega])]; exact hV i)
        (fun j' => by rw [show tcFEdgeUV m k ex ⟨1 + (m + k + k) + j'.val, by omega⟩ =
              ⟨1 + m + 11 * k + 6 + j'.val, by unfold tcTot; omega⟩ from
              Fin.ext (by simp [tcFEdgeUV, show ¬(1 + (m + k + k) + j'.val < 1 + m) by omega,
                show ¬(1 + (m + k + k) + j'.val < 1 + m + k) by omega,
                show ¬(1 + (m + k + k) + j'.val < 1 + m + k + k) by omega]; omega)]; exact hOk.2.2.2.2.2.2.2 j')
    exact tcMain_computes sArg tArg _ w Sp (lenWidth w.length) hge2 hW hSp env E s hI fun d hd =>
      tcDStep_computes _ w Sp (lenWidth w.length) hge2 hW hSp env _ _ E s hI d
        fun st v hOk hDist hCnt hV hBU hBW hBN hBS hBSe hBF =>
          tcStepTest_computes _ _ w Sp (lenWidth w.length) hge2 hW hSp env _ _ E hWN hUV
            st d hd v hOk hDist hCnt hV hBU hBW hBN hBS hBSe hBF

/-- **`FO(TC) ⊆ NL` (Immerman 1987 + Immerman–Szelepcsényi):** every `FO(TC)`-definable binary
language is accepted by a nondeterministic multi-tape Turing machine in `O(log n)` work space. -/
theorem imm87_fotc_subset_NL {L : Lang} (h : InFOTC L) : InNL L := by
  obtain ⟨φ, hφ⟩ := h
  let bNil := evalFOTC (WordStruct.ofList []) Fin.elim0 φ
  let bF := evalFOTC (WordStruct.ofList [false]) Fin.elim0 φ
  let bT := evalFOTC (WordStruct.ofList [true]) Fin.elim0 φ
  let tTot := 1 + 0 + fotcExtra φ
  let hFull := finGuardSmall (finSeq finComputeLen (compileFOTC φ).2.1)
  let Mfull := ntmGuardSmall bNil bF bT
    (ntmSeq (dtmLift1 ⟨0, by omega⟩ dtmComputeLen).toNTM (compileFOTC φ).2.2)
  refine ⟨_, hFull, tTot, Mfull, 2, fun w => ?_⟩
  have hSp : lenWidth w.length + 1 ≤ 2 * Nat.log2 (w.length + 1) + 2 := by
    have := nat_log2_mono (show w.length ≤ w.length + 1 by omega); unfold lenWidth; omega
  obtain ⟨s', hcomp⟩ := ntmGuardSmall_spec bNil bF bT w (2 * Nat.log2 (w.length + 1) + 2) (L w)
    (fun h0 => by subst h0; exact hφ []) (fun hF => by subst hF; exact hφ [false])
    (fun hT => by subst hT; exact hφ [true])
    (fun hge2 => by
      have hn : 0 < w.length := by omega
      obtain ⟨_, _, tN, htN, hLen⟩ := dtmComputeLen_lift (⟨0, by omega⟩ : Fin tTot) w
        (2 * Nat.log2 (w.length + 1) + 2) (initTMState tTot) hn (fun _ => Nat.zero_le _) hSp rfl rfl
        (initTMState_tapeBlank tTot _)
      rw [tapeVal_eq htN] at hLen
      let s1 := (initTMState tTot).setTape ⟨0, by omega⟩ (valTape (lenWidth w.length) w.length)
      have hInv : FODTCInv s1 (lenWidth w.length) (Fin.elim0 : Fin 0 → Fin w.length) :=
        ⟨rfl, fun _ => rfl, by simp [s1, TMState.setTape], fun i => i.elim0, fun j => by
          have hne : (⟨1 + 0 + j.val, by omega⟩ : Fin tTot) ≠ ⟨0, by omega⟩ := by
            intro h; simp [Fin.ext_iff] at h
          simp [s1, TMState.setTape, hne, tapeBlank_eq (initTMState_tapeBlank tTot _)]⟩
      have hEv := compileFOTC_computes φ w (2 * Nat.log2 (w.length + 1) + 2) hge2 Fin.elim0 s1 hSp hInv
      rw [hφ w] at hEv
      exact ⟨s1, ntmComputes_seq (dtmRuns_toNTM_computes hLen) hEv⟩)
  constructor
  · intro hLw; rw [hLw] at hcomp; obtain ⟨k, qe, he⟩ := hcomp.1; exact ⟨k, s'.withState qe, he⟩
  · rintro ⟨k, c_end, he⟩
    have ⟨_, hb⟩ := hcomp.2 k (cfgToState c_end) true ⟨c_end.state, he⟩
    exact hb.symm

end PNP.Imm87DataComplexityUpperBoundsTheorems
