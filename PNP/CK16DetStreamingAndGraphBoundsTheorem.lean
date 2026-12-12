/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PNP.CK16StrongFoolingDiscreetCore
import PNP.CK16BinomialPowerSumTailCore
import PNP.CCK10DyckAndPriorityQueueStreamingTheorem

/-!
# Deterministic Multi-Pass Streaming & Graph Stream Bounds (`CK16` §§4–5)

This module formalizes Sections 4 and 5 of Amit Chakrabarti and Sagar Kale, *"Strong Fooling Sets
for Multi-Player Communication with Applications to Deterministic Estimation of Stream
Statistics"*, *FOCS 2016* (`https://doi.org/10.1109/FOCS.2016.14`) and *ECCC TR16-111*
(`https://eccc.weizmann.ac.il/report/2016/111/`), with zero external black-box axioms:

1. **Pure Finite-State Streaming, `CCK10` Bridge, & `2ps` Discreet Compilation (`Section 1`):**
   - `DetMultiPassStreamAlgo`, `ofFiniteState`, bidirectional `CCK10.StreamAlg` bridges, `[CK16-E4]`
     `2 * p * s`-bounded `streamToDiscreetProto`, and `IsAlphaEstimator` gap-separation lemmas.
2. **Warm-Up `F_k` Lower Bounds (`Section 2`, `Theorems 4.1–4.2`, `[CK16-E5]`):**
   - `thm_4_1_fk_warmup_lb` (`0 ≤ k < 1`), `ck16_e5_thm_4_2_t10_refutation`,
     `ck16_e5_thm_4_2_t11_repair`, and `thm_4_2_fk_higher_warmup_lb` (`k > 1`).
3. **Probabilistic-Separating Lower Bounds (`Section 3`, `Theorems 4.6–4.8`):**
   - `thm_4_6_fk_gt1_lb`, `thm_4_7_fk_lt1_lb`, and `thm_4_8_entropy_lb`.
4. **Matching Deterministic Upper Bounds (`Section 4`, `Theorems 4.9–4.10`):**
   - `thm_4_9_fk_upper_bounds` (`F_k` across all four regimes) and `thm_4_10_entropy_upper_bound`
     (2-pass Boyer–Moore `(1 + log₂ n)`-estimator for `ENT` with `f_M = m` guard).
5. **Graph Streams (`Section 5`, `Theorem 5.2` `MMSE`):**
   - `thm_5_2_mmse_lb` (`EQ-DR` reduction) and `mmse_one_pass_two_approx_ub` (1-pass `2`-estimator).
-/

set_option autoImplicit false

namespace PNP.CK16DetStreamingAndGraphBoundsTheorem

open scoped BigOperators
open PNP.CK16StrongFoolingDiscreetCore
open PNP.CK16BinomialPowerSumTailCore

/-! ## Section 1: Pure Finite-State Deterministic Streaming, `CCK10` Bridge & `2ps` Compilation -/

/-- A pure finite-state deterministic `p`-pass `s`-bit streaming algorithm over symbol alphabet
`Sym` producing outputs in `Out`. Each pass scans the input stream left-to-right starting from
the memory state produced by the previous pass (starting at `init` before pass `0`). -/
structure DetMultiPassStreamAlgo (Sym Out : Type) (p s : Nat) : Type where
  -- Initial `s`-bit memory state before pass `0`.
  init : Fin s → Bool
  -- Deterministic transition reading one stream symbol and updating the `s`-bit memory.
  step : Sym → (Fin s → Bool) → (Fin s → Bool)
  -- Final output decoder applied to the `s`-bit state after `p` passes.
  out : (Fin s → Bool) → Out

/-- Run one streaming pass of `A` over `w` starting from state `st`. -/
def DetMultiPassStreamAlgo.runWord {Sym Out : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Out p s) (st : Fin s → Bool) (w : List Sym) : Fin s → Bool :=
  w.foldl (fun acc a => A.step a acc) st

/-- `DetMultiPassStreamAlgo.runWord` distributes over list concatenation. -/
theorem DetMultiPassStreamAlgo.runWord_append {Sym Out : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Out p s) (st : Fin s → Bool) (u v : List Sym) :
    A.runWord st (u ++ v) = A.runWord (A.runWord st u) v :=
  List.foldl_append

/-- Run `r` complete passes of `A` over `w` starting from `A.init`. -/
def DetMultiPassStreamAlgo.runPassesAux {Sym Out : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Out p s) (w : List Sym) : Nat → Fin s → Bool
  | 0 => A.init
  | r + 1 => A.runWord (A.runPassesAux w r) w

/-- Final `s`-bit memory state of `A` after `p` passes on `w`. -/
def DetMultiPassStreamAlgo.runPasses {Sym Out : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Out p s) (w : List Sym) : Fin s → Bool :=
  A.runPassesAux w p

/-- Final output of `A` on stream `w`. -/
def DetMultiPassStreamAlgo.eval {Sym Out : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Out p s) (w : List Sym) : Out :=
  A.out (A.runPasses w)

/-- Run `r` passes of a typed finite-state transition function `(initSt, stepSt)` over `w`. -/
def runTypedPasses {Sym St : Type} (initSt : St) (stepSt : Sym → St → St)
    (w : List Sym) : Nat → St
  | 0 => initSt
  | r + 1 => w.foldl (fun acc a => stepSt a acc) (runTypedPasses initSt stepSt w r)

/-- Pack any finite-state transition system `(St, initSt, stepSt, outSt)` with
`Fintype.card St ≤ 2 ^ s` into a genuine `s`-bit `DetMultiPassStreamAlgo Sym Out p s`. -/
noncomputable def DetMultiPassStreamAlgo.ofFiniteState {Sym Out St : Type} [Fintype St]
    {p s : Nat} (hcard : Fintype.card St ≤ 2 ^ s)
    (initSt : St) (stepSt : Sym → St → St) (outSt : St → Out) :
    DetMultiPassStreamAlgo Sym Out p s :=
  let eSt : St ≃ Fin (Fintype.card St) := Fintype.equivFin St
  let eBits : (Fin s → Bool) ≃ Fin (2 ^ s) :=
    (Fintype.equivFin (Fin s → Bool)).trans (finCongr (by simp))
  let enc : St → (Fin s → Bool) := fun x => eBits.symm ⟨(eSt x).1, lt_of_lt_of_le (eSt x).2 hcard⟩
  let dec : (Fin s → Bool) → St := fun b =>
    if h : (eBits b).1 < Fintype.card St then eSt.symm ⟨(eBits b).1, h⟩ else initSt
  { init := enc initSt
    step := fun a b => enc (stepSt a (dec b))
    out := fun b => outSt (dec b) }

/-- Exact evaluation semantics of `DetMultiPassStreamAlgo.ofFiniteState`. -/
theorem DetMultiPassStreamAlgo.ofFiniteState_eval {Sym Out St : Type} [Fintype St]
    {p s : Nat} (hcard : Fintype.card St ≤ 2 ^ s)
    (initSt : St) (stepSt : Sym → St → St) (outSt : St → Out) (w : List Sym) :
    (DetMultiPassStreamAlgo.ofFiniteState (p := p) hcard initSt stepSt outSt).eval w =
      outSt (runTypedPasses initSt stepSt w p) := by
  let eSt : St ≃ Fin (Fintype.card St) := Fintype.equivFin St
  let eBits : (Fin s → Bool) ≃ Fin (2 ^ s) :=
    (Fintype.equivFin (Fin s → Bool)).trans (finCongr (by simp))
  let enc : St → (Fin s → Bool) := fun x => eBits.symm ⟨(eSt x).1, lt_of_lt_of_le (eSt x).2 hcard⟩
  let dec : (Fin s → Bool) → St := fun b =>
    if h : (eBits b).1 < Fintype.card St then eSt.symm ⟨(eBits b).1, h⟩ else initSt
  have hdec_enc : ∀ x : St, dec (enc x) = x := fun x => by
    dsimp only [dec, enc]
    have hlt : (eBits (eBits.symm ⟨(eSt x).1, lt_of_lt_of_le (eSt x).2 hcard⟩)).1 < Fintype.card St := by
      rw [Equiv.apply_symm_apply]; exact (eSt x).2
    simp only [hlt, ↓reduceDIte]
    have hv := Equiv.apply_symm_apply eBits ⟨(eSt x).1, lt_of_lt_of_le (eSt x).2 hcard⟩
    have hfin : (⟨(eBits (eBits.symm ⟨(eSt x).1, lt_of_lt_of_le (eSt x).2 hcard⟩)).1, hlt⟩ :
        Fin (Fintype.card St)) = eSt x := Fin.ext_iff.mpr (congrArg (Fin.val : Fin (2 ^ s) → Nat) hv)
    rw [hfin, Equiv.symm_apply_apply]
  have hfold : ∀ (u : List Sym) (x : St),
      (DetMultiPassStreamAlgo.ofFiniteState (p := p) hcard initSt stepSt outSt).runWord (enc x) u =
        enc (u.foldl (fun acc a => stepSt a acc) x) := fun u => by
    induction u with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro x
        change (DetMultiPassStreamAlgo.ofFiniteState (p := p) hcard initSt stepSt outSt).runWord
          (enc (stepSt a (dec (enc x)))) rest = _
        rw [hdec_enc x, ih]; rfl
  have hpasses : ∀ r : Nat,
      (DetMultiPassStreamAlgo.ofFiniteState (p := p) hcard initSt stepSt outSt).runPassesAux w r =
        enc (runTypedPasses initSt stepSt w r) := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [DetMultiPassStreamAlgo.runPassesAux, ih, hfold]; rfl
  unfold DetMultiPassStreamAlgo.eval DetMultiPassStreamAlgo.runPasses
  rw [hpasses p]; change outSt (dec (enc (runTypedPasses initSt stepSt w p))) = _; rw [hdec_enc]

/-- Embed any deterministic Boolean streaming algorithm `DetMultiPassStreamAlgo Sym Bool p s`
into `PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg Sym p s` with trivial `Unit`
Dirac randomness (conjugating the memory state by `A.init` so the initial state is all-`false`). -/
noncomputable def DetMultiPassStreamAlgo.toCCK10StreamAlg {Sym : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Bool p s) :
    PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg Sym p s where
  Coin := Unit
  coinDist := PNP.IK10MomentMethodChernoffCore.diracProbDist ()
  step _ a st := fun i => xor (A.step a (fun j => xor (st j) (A.init j)) i) (A.init i)
  out _ st := A.out (fun j => xor (st j) (A.init j))

/-- Exact evaluation agreement between `DetMultiPassStreamAlgo` and its `CCK10.StreamAlg` image. -/
theorem DetMultiPassStreamAlgo.toCCK10StreamAlg_evalOut {Sym : Type} {p s : Nat}
    (A : DetMultiPassStreamAlgo Sym Bool p s) (w : List Sym) :
    A.toCCK10StreamAlg.evalOut w () = A.eval w := by
  let conj : (Fin s → Bool) → (Fin s → Bool) := fun st i => xor (st i) (A.init i)
  have hinv : ∀ st : Fin s → Bool, conj (conj st) = st := fun st => by
    funext i; dsimp only [conj]; cases st i <;> cases A.init i <;> rfl
  have hinit : conj A.init = fun _ => false := by
    funext i; dsimp only [conj]; cases A.init i <;> rfl
  have hword : ∀ (u : List Sym) (st : Fin s → Bool),
      A.toCCK10StreamAlg.runWord () (conj st) u = conj (A.runWord st u) := fun u => by
    induction u with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro st
        change A.toCCK10StreamAlg.runWord () (conj (A.step a (conj (conj st)))) rest = _
        rw [hinv st, ih]; rfl
  have hpass : ∀ r : Nat, A.toCCK10StreamAlg.runPassesAux () w r = conj (A.runPassesAux w r) := fun r => by
    induction r with
    | zero => exact hinit.symm
    | succ r ih =>
        change A.toCCK10StreamAlg.runWord () (A.toCCK10StreamAlg.runPassesAux () w r) w = _
        rw [ih, hword]; rfl
  unfold PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg.evalOut
    PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg.runPasses
    DetMultiPassStreamAlgo.eval DetMultiPassStreamAlgo.runPasses
  rw [hpass p]; change A.out (conj (conj (A.runPassesAux w p))) = _; rw [hinv]

/-- Any deterministic `DetMultiPassStreamAlgo` deciding language `L` on length-`N` words yields a
`0`-error `CCK10.StreamAlg.SolvesLangWithErr L N 0` witness. -/
theorem DetMultiPassStreamAlgo.toCCK10StreamAlg_zero_error {Sym : Type} {p s N : Nat}
    (A : DetMultiPassStreamAlgo Sym Bool p s) (L : List Sym → Prop)
    (hdec : ∀ w : List Sym, w.length = N → A.eval w = open Classical in decide (L w)) :
    A.toCCK10StreamAlg.SolvesLangWithErr L N 0 := fun w hw => by
  open Classical in
  unfold PNP.IK10MomentMethodChernoffCore.probEvent
  have heq : A.toCCK10StreamAlg.evalOut w () = decide (L w) :=
    (A.toCCK10StreamAlg_evalOut w).trans (hdec w hw)
  have hcoin : A.toCCK10StreamAlg.Coin = Unit := rfl
  change (∑ c : Unit, if A.toCCK10StreamAlg.evalOut w c ≠ decide (L w) then
    A.toCCK10StreamAlg.coinDist.p c else 0) ≤ 0
  rw [Fintype.sum_unique]; simp [Unique.default_eq (), heq]

/-- Fix any coin realization `coin` of a `CCK10.StreamAlg` to obtain a deterministic
`DetMultiPassStreamAlgo Sym Bool p s` with identical evaluation. -/
def DetMultiPassStreamAlgo.ofCCK10StreamAlg {Sym : Type} {p s : Nat}
    (A : PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg Sym p s) (coin : A.Coin) :
    DetMultiPassStreamAlgo Sym Bool p s where
  init := fun _ => false
  step := A.step coin
  out := A.out coin

/-- Exact evaluation agreement for `DetMultiPassStreamAlgo.ofCCK10StreamAlg`. -/
theorem DetMultiPassStreamAlgo.ofCCK10StreamAlg_eval {Sym : Type} {p s : Nat}
    (A : PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg Sym p s) (coin : A.Coin)
    (w : List Sym) :
    (DetMultiPassStreamAlgo.ofCCK10StreamAlg A coin).eval w = A.evalOut w coin := by
  have hpass : ∀ r : Nat,
      (DetMultiPassStreamAlgo.ofCCK10StreamAlg A coin).runPassesAux w r = A.runPassesAux coin w r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        change (DetMultiPassStreamAlgo.ofCCK10StreamAlg A coin).runWord
            ((DetMultiPassStreamAlgo.ofCCK10StreamAlg A coin).runPassesAux w r) w =
          A.runWord coin (A.runPassesAux coin w r) w
        rw [ih]; rfl
  unfold DetMultiPassStreamAlgo.eval DetMultiPassStreamAlgo.runPasses
    PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg.evalOut
    PNP.CCK10DyckAndPriorityQueueStreamingTheorem.StreamAlg.runPasses
  rw [hpass p]
  rfl

/-- Concatenate `t` players' encoded stream fragments `enc i (x i)` in player order `0, ..., t - 1`. -/
def concatStream {Sym : Type} {t : Nat} {X : Fin t → Type*}
    (enc : (i : Fin t) → X i → List Sym) (x : (i : Fin t) → X i) : List Sym :=
  (List.finRange t).flatMap fun i => enc i (x i)

-- Read the last `s` bits of `h` as a `Fin s → Bool`, returning `default` if `h.length < s`.
private def lastSBits (s : Nat) (default : Fin s → Bool) (h : List Bool) : Fin s → Bool :=
  if hs : s ≤ h.length then
    fun j : Fin s => h[h.length - s + j.1]'(by omega)
  else
    default

private lemma lastSBits_nil_of_pos {s : Nat} (hs : 1 ≤ s) (default : Fin s → Bool) :
    lastSBits s default [] = default := by
  unfold lastSBits
  have hnot : ¬ (s ≤ ([] : List Bool).length) := by simp; omega
  simp only [hnot, ↓reduceDIte]

private lemma lastSBits_append_ofFn {s : Nat} (default st : Fin s → Bool) (prev : List Bool) :
    lastSBits s default (prev ++ List.ofFn st) = st := by
  unfold lastSBits
  set l := prev ++ List.ofFn st with hl
  have hlen : l.length = prev.length + s := by simp [hl]
  have hge : s ≤ l.length := by omega
  simp only [hge, ↓reduceDIte]
  funext j
  have hidx : l.length - s + j.1 = prev.length + j.1 := by omega
  have hget : l[l.length - s + j.1]'(by omega) = l[prev.length + j.1]'(by rw [hlen]; omega) := by
    congr 1
  rw [hget]
  simp only [hl, List.getElem_append_right (Nat.le_add_right prev.length j.1),
    Nat.add_sub_cancel_left, List.getElem_ofFn]

private lemma fixed_len_prefixFree {k : Nat} {u v : List Bool}
    (hu : u.length = k) (hv : v.length = k) (hp : u <+: v) : u = v := by
  rcases hp with ⟨r, hr⟩
  have hr0 : r.length = 0 := by
    have := congrArg List.length hr
    rw [List.length_append, hu, hv] at this; omega
  cases r with
  | nil => simpa using hr
  | cons _ _ => simp at hr0

-- Forward step sending player `i`'s `s`-bit state to player `i + 1`.
private def streamFwdStep {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s)
    (i : Nat) (hi : i + 1 < t) : DiscreetStep t X where
  sender := ⟨i, by omega⟩
  receiver := ⟨i + 1, hi⟩
  msg h xi := List.ofFn (A.runWord (lastSBits s A.init h) (enc ⟨i, by omega⟩ xi))
  prefixFree _ _ _ _ hp := fixed_len_prefixFree (k := s) (by simp) (by simp) hp

-- Wrap-around step sending player `t - 1`'s `s`-bit state to player `0` between passes.
private def streamWrapStep {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s) :
    DiscreetStep t X where
  sender := ⟨t - 1, by omega⟩
  receiver := ⟨0, by omega⟩
  msg h xi := List.ofFn (A.runWord (lastSBits s A.init h) (enc ⟨t - 1, by omega⟩ xi))
  prefixFree _ _ _ _ hp := fixed_len_prefixFree (k := s) (by simp) (by simp) hp

-- Build the forward chain of steps `0 → 1 → ... → k` (`k < t`).
private def streamFwdChain {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s) :
    (k : Nat) → k < t → List (DiscreetStep t X)
  | 0, _ => []
  | k + 1, hk => streamFwdChain enc A k (by omega) ++ [streamFwdStep enc A k hk]

-- Full `p`-pass step list (for `s ≥ 1`): `p - 1` complete passes with wrap-around, then final forward chain.
private def streamAllInternalSteps {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s) :
    List (DiscreetStep t X) :=
  let fwd := streamFwdChain enc A (t - 1) (by omega)
  let wrap := streamWrapStep ht enc A
  (List.replicate (p - 1) (fwd ++ [wrap])).flatten ++ fwd

/-- **`[CK16-E4]` Deterministic Multi-Pass Streaming to `2ps`-Bounded Discreet Protocol Compilation:**
Given `t ≥ 2` players, `p ≥ 1` passes, `s` bits of memory, stream encoders `enc`, a deterministic
algorithm `A : DetMultiPassStreamAlgo Sym Out p s`, and a Boolean post-decoder `dec : Out → Bool`,
constructs an oblivious `DiscreetProto t X Bool` computing `dec (A.eval (concatStream enc x))`
with every player's local transcript bounded by `2 * p * s` bits and `NoSelfMessages`. -/
def streamToDiscreetProto {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (_hp : 1 ≤ p) (enc : (i : Fin t) → X i → List Sym)
    (A : DetMultiPassStreamAlgo Sym Out p s) (dec : Out → Bool) : DiscreetProto t X Bool :=
  if s = 0 then
    { steps := []
      outSender := ⟨t - 1, by omega⟩
      outReceiver := ⟨0, by omega⟩
      outMsg := fun _ _ => []
      outPrefixFree := fun _ _ _ _ _ => rfl
      decode := fun _ => dec (A.out A.init) }
  else
    { steps := streamAllInternalSteps ht enc A
      outSender := ⟨t - 1, by omega⟩
      outReceiver := ⟨0, by omega⟩
      outMsg := fun h xi => [dec (A.out (A.runWord (lastSBits s A.init h) (enc ⟨t - 1, by omega⟩ xi)))]
      outPrefixFree := fun _ _ _ _ hp => fixed_len_prefixFree (k := 1) rfl rfl hp
      decode := fun l => l.headD false }

private lemma runDiscreetSteps_append_local {t : Nat} {X : Fin t → Type*}
    (l₁ l₂ : List (DiscreetStep t X)) (x : (i : Fin t) → X i) (st : DiscreetState t) :
    runDiscreetSteps (l₁ ++ l₂) x st = runDiscreetSteps l₂ x (runDiscreetSteps l₁ x st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons a rest ih => exact ih (applyDiscreetStep a x st)

private lemma flatMap_take_finRange_succ {Sym : Type} {t : Nat} {X : Fin t → Type*}
    (enc : (i : Fin t) → X i → List Sym) (x : (i : Fin t) → X i) (k : Nat) (hk : k < t) :
    ((List.finRange t).take (k + 1)).flatMap (fun i => enc i (x i)) =
      ((List.finRange t).take k).flatMap (fun i => enc i (x i)) ++ enc ⟨k, hk⟩ (x ⟨k, hk⟩) := by
  have htake : (List.finRange t).take (k + 1) =
      (List.finRange t).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp; exact hk)]
    simp
  rw [htake, List.flatMap_append, List.flatMap_singleton]

private lemma runDiscreetSteps_fwdChain {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 0 < t) (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s)
    (x : (i : Fin t) → X i) (st₀ : Fin s → Bool) (ds : DiscreetState t)
    (h0 : lastSBits s A.init (ds.recv ⟨0, ht⟩) = st₀) :
    ∀ (k : Nat) (hk : k < t),
      lastSBits s A.init ((runDiscreetSteps (streamFwdChain enc A k hk) x ds).recv ⟨k, hk⟩) =
        A.runWord st₀ (((List.finRange t).take k).flatMap fun i => enc i (x i)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp only [streamFwdChain, runDiscreetSteps, List.take_zero, List.flatMap_nil,
        DetMultiPassStreamAlgo.runWord, List.foldl_nil]
      exact h0
  | succ k ih =>
      intro hk
      rw [streamFwdChain, runDiscreetSteps_append_local]
      have hprev := ih (by omega)
      simp only [runDiscreetSteps, applyDiscreetStep, streamFwdStep, ↓reduceIte]
      rw [lastSBits_append_ofFn, hprev, flatMap_take_finRange_succ enc x k (by omega),
        A.runWord_append]

private lemma runDiscreetSteps_onePass {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s)
    (x : (i : Fin t) → X i) (st₀ : Fin s → Bool) (ds : DiscreetState t)
    (h0 : lastSBits s A.init (ds.recv ⟨0, by omega⟩) = st₀) :
    lastSBits s A.init ((runDiscreetSteps
        (streamFwdChain enc A (t - 1) (by omega) ++ [streamWrapStep ht enc A]) x ds).recv
          ⟨0, by omega⟩) =
      A.runWord st₀ (concatStream enc x) := by
  rw [runDiscreetSteps_append_local]
  have hfwd := runDiscreetSteps_fwdChain (by omega) enc A x st₀ ds h0 (t - 1) (by omega)
  simp only [runDiscreetSteps, applyDiscreetStep, streamWrapStep, ↓reduceIte]
  rw [lastSBits_append_ofFn, hfwd]
  have hfull : concatStream enc x =
      ((List.finRange t).take (t - 1)).flatMap (fun i => enc i (x i)) ++
        enc ⟨t - 1, by omega⟩ (x ⟨t - 1, by omega⟩) := by
    have htake := flatMap_take_finRange_succ enc x (t - 1) (by omega)
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1, List.take_of_length_le (by simp)] at htake
    exact htake
  rw [hfull, A.runWord_append]

private lemma runDiscreetSteps_replicate_passes {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s)
    (x : (i : Fin t) → X i) (ds : DiscreetState t)
    (h0 : lastSBits s A.init (ds.recv ⟨0, by omega⟩) = A.init) :
    ∀ r : Nat,
      lastSBits s A.init ((runDiscreetSteps
          (List.replicate r (streamFwdChain enc A (t - 1) (by omega) ++ [streamWrapStep ht enc A])).flatten
          x ds).recv ⟨0, by omega⟩) =
        A.runPassesAux (concatStream enc x) r := by
  intro r
  induction r with
  | zero =>
      simp only [List.replicate_zero, List.flatten_nil, runDiscreetSteps,
        DetMultiPassStreamAlgo.runPassesAux]
      exact h0
  | succ r ih =>
      have hrep : (List.replicate (r + 1)
            (streamFwdChain enc A (t - 1) (by omega) ++ [streamWrapStep ht enc A])).flatten =
          (List.replicate r
            (streamFwdChain enc A (t - 1) (by omega) ++ [streamWrapStep ht enc A])).flatten ++
            (streamFwdChain enc A (t - 1) (by omega) ++ [streamWrapStep ht enc A]) := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hrep, runDiscreetSteps_append_local]
      exact runDiscreetSteps_onePass ht enc A x _ _ ih

/-- Exact semantic correctness of `streamToDiscreetProto`: the compiled protocol evaluates to
`dec (A.eval (concatStream enc x))` on every player input profile `x`. -/
theorem streamToDiscreetProto_eval {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (hp : 1 ≤ p) (enc : (i : Fin t) → X i → List Sym)
    (A : DetMultiPassStreamAlgo Sym Out p s) (dec : Out → Bool) (x : (i : Fin t) → X i) :
    (streamToDiscreetProto ht hp enc A dec).eval x = dec (A.eval (concatStream enc x)) := by
  unfold streamToDiscreetProto
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte, DiscreetProto.eval]
    have hsub : A.runPasses (concatStream enc x) = A.init := by
      funext i; exact Fin.elim0 i
    unfold DetMultiPassStreamAlgo.eval
    rw [hsub]
  · simp only [hs, ↓reduceIte]
    simp only [DiscreetProto.eval, DiscreetProto.finalMsg, streamAllInternalSteps]
    rw [runDiscreetSteps_append_local]
    have hs1 : 1 ≤ s := by omega
    have hinit : lastSBits s A.init ((DiscreetState.init t).recv ⟨0, by omega⟩) = A.init :=
      lastSBits_nil_of_pos hs1 A.init
    have hrep := runDiscreetSteps_replicate_passes ht enc A x (DiscreetState.init t) hinit (p - 1)
    have hfwd := runDiscreetSteps_fwdChain (by omega) enc A x _ _ hrep (t - 1) (by omega)
    rw [hfwd]
    have hfull : concatStream enc x =
        ((List.finRange t).take (t - 1)).flatMap (fun i => enc i (x i)) ++
          enc ⟨t - 1, by omega⟩ (x ⟨t - 1, by omega⟩) := by
      have htake := flatMap_take_finRange_succ enc x (t - 1) (by omega)
      have ht1 : t - 1 + 1 = t := by omega
      rw [ht1, List.take_of_length_le (by simp)] at htake
      exact htake
    have hpass_eq : A.runWord (A.runWord (A.runPassesAux (concatStream enc x) (p - 1))
          (((List.finRange t).take (t - 1)).flatMap fun i => enc i (x i)))
          (enc ⟨t - 1, by omega⟩ (x ⟨t - 1, by omega⟩)) =
        A.runPasses (concatStream enc x) := by
      rw [← A.runWord_append, ← hfull]
      change A.runPassesAux (concatStream enc x) (p - 1 + 1) = A.runPassesAux (concatStream enc x) p
      congr 1; omega
    rw [hpass_eq]; rfl

private lemma runDiscreetSteps_loc_length {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) (x : (i : Fin t) → X i) (ds : DiscreetState t) (i : Fin t)
    (L : Nat) (hlen : ∀ st ∈ steps, ∀ h xi, (st.msg h xi).length = L) :
    ((runDiscreetSteps steps x ds).loc i).length =
      (ds.loc i).length + (steps.countP fun st => decide (i = st.sender ∨ i = st.receiver)) * L := by
  induction steps generalizing ds with
  | nil => simp [runDiscreetSteps]
  | cons st rest ih =>
      rw [runDiscreetSteps, ih (applyDiscreetStep st x ds) (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]
      dsimp only [applyDiscreetStep]
      rw [List.countP_cons]
      have hstL : (st.msg (ds.recv st.sender) (x st.sender)).length = L :=
        hlen st List.mem_cons_self _ _
      by_cases hi : i = st.sender ∨ i = st.receiver
      · simp [hi, hstL]; ring
      · simp [hi]

private lemma countP_streamFwdChain {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (enc : (i : Fin t) → X i → List Sym) (A : DetMultiPassStreamAlgo Sym Out p s) (i : Fin t) :
    ∀ (k : Nat) (hk : k < t),
      ((streamFwdChain enc A k hk).countP fun st => decide (i = st.sender ∨ i = st.receiver)) =
        (if i.1 < k then 1 else 0) + (if 0 < i.1 ∧ i.1 ≤ k then 1 else 0) := by
  intro k
  induction k with
  | zero => intro _; simp only [streamFwdChain, List.countP_nil]; split_ifs <;> omega
  | succ k ih =>
      intro hk
      rw [streamFwdChain, List.countP_append, ih (by omega), List.countP_cons, List.countP_nil]
      simp only [streamFwdStep, decide_eq_true_eq, Fin.ext_iff]
      split_ifs <;> omega

/-- Exact `2 * p * s` per-player local-transcript cost bound for `streamToDiscreetProto`. -/
theorem streamToDiscreetProto_isBounded {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (hp : 1 ≤ p) (enc : (i : Fin t) → X i → List Sym)
    (A : DetMultiPassStreamAlgo Sym Out p s) (dec : Out → Bool) :
    (streamToDiscreetProto ht hp enc A dec).IsBounded (2 * p * s) := by
  intro i x
  unfold streamToDiscreetProto
  by_cases hs : s = 0
  · subst hs
    simp [DiscreetProto.localTranscript, DiscreetProto.allSteps, DiscreetProto.outStep,
      runDiscreetSteps, applyDiscreetStep, DiscreetState.init]
  · simp only [hs, ↓reduceIte]
    simp only [DiscreetProto.localTranscript, DiscreetProto.allSteps,
      DiscreetProto.outStep, streamAllInternalSteps]
    rw [runDiscreetSteps_append_local]
    let fwd := streamFwdChain enc A (t - 1) (by omega)
    let wrap := streamWrapStep ht enc A
    have hfwd_len : ∀ st ∈ fwd, ∀ h xi, (st.msg h xi).length = s := by
      have hgen : ∀ (k : Nat) (hk : k < t) (st : DiscreetStep t X),
          st ∈ streamFwdChain enc A k hk → ∀ h xi, (st.msg h xi).length = s := by
        intro k
        induction k with
        | zero => intro _ _ h; simp [streamFwdChain] at h
        | succ k ih =>
            intro hk st hst
            rw [streamFwdChain, List.mem_append, List.mem_singleton] at hst
            rcases hst with h1 | rfl
            · exact ih (by omega) st h1
            · intro _ _; simp [streamFwdStep]
      exact hgen (t - 1) (by omega)
    have hall_len : ∀ st ∈ (List.replicate (p - 1) (fwd ++ [wrap])).flatten ++ fwd,
        ∀ h xi, (st.msg h xi).length = s := by
      intro st hst; rw [List.mem_append] at hst
      rcases hst with hrep | hfwd
      · rw [List.mem_flatten] at hrep; rcases hrep with ⟨blk, hblk, hst_blk⟩
        rw [List.mem_replicate] at hblk; rw [hblk.2, List.mem_append, List.mem_singleton] at hst_blk
        rcases hst_blk with h1 | rfl
        · exact hfwd_len st h1
        · intro _ _; simp [wrap, streamWrapStep]
      · exact hfwd_len st hfwd
    have hcount_fwd : (fwd.countP fun st => decide (i = st.sender ∨ i = st.receiver)) =
        (if i.1 < t - 1 then 1 else 0) + (if 0 < i.1 then 1 else 0) := by
      have hc := countP_streamFwdChain enc A i (t - 1) (by omega)
      have hle : i.1 ≤ t - 1 := by omega
      simpa [fwd, hle] using hc
    have hcount_wrap : (([wrap]).countP fun st => decide (i = st.sender ∨ i = st.receiver)) =
        if i.1 = t - 1 ∨ i.1 = 0 then 1 else 0 := by
      rw [List.countP_cons, List.countP_nil]
      simp only [wrap, streamWrapStep, decide_eq_true_eq, Fin.ext_iff]
      split_ifs <;> omega
    have hcount_rep : ∀ (r : Nat) (l : List (DiscreetStep t X)) (q : DiscreetStep t X → Bool),
        (List.replicate r l).flatten.countP q = r * l.countP q := by
      intro r l q
      induction r with
      | zero => simp
      | succ r ih => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]; ring
    have hintern := runDiscreetSteps_loc_length
      ((List.replicate (p - 1) (fwd ++ [wrap])).flatten ++ fwd) x (DiscreetState.init t) i s hall_len
    have hinit0 : ((DiscreetState.init t).loc i).length = 0 := rfl
    rw [hinit0, zero_add] at hintern
    simp only [List.countP_append, hcount_rep, hcount_fwd, hcount_wrap] at hintern
    have hblk2 : ((if i.1 < t - 1 then 1 else 0) + (if 0 < i.1 then 1 else 0)) +
        (if i.1 = t - 1 ∨ i.1 = 0 then 1 else 0) = 2 := by split_ifs <;> omega
    rw [hblk2] at hintern
    have hout := runDiscreetSteps_loc_length
      [{ sender := ⟨t - 1, by omega⟩
         receiver := ⟨0, by omega⟩
         msg := fun h xi => [dec (A.out (A.runWord (lastSBits s A.init h) (enc ⟨t - 1, by omega⟩ xi)))]
         prefixFree := fun _ _ _ _ hp => fixed_len_prefixFree (k := 1) rfl rfl hp }]
      x (runDiscreetSteps ((List.replicate (p - 1) (fwd ++ [wrap])).flatten ++ fwd) x (DiscreetState.init t))
      i 1 (fun st hst _ _ => by rw [List.mem_singleton] at hst; subst hst; rfl)
    rw [hout, hintern, List.countP_cons, List.countP_nil]
    simp only [decide_eq_true_eq, Fin.ext_iff]
    have hs1 : 1 ≤ s := by omega
    by_cases hend : i.1 = t - 1 ∨ i.1 = 0
    · simp only [hend, ↓reduceIte]
      have hfwd1 : (if i.1 < t - 1 then 1 else 0) + (if 0 < i.1 then 1 else 0) = 1 := by
        rcases hend with h1 | h0 <;> (split_ifs <;> omega)
      rw [hfwd1]
      have hmul : ((p - 1) * 2 + 1) * s = (2 * p - 1) * s := by congr 1; omega
      have h1 : 2 * p * s = (2 * p - 1) * s + s := by
        calc 2 * p * s = ((2 * p - 1) + 1) * s := by congr 1; omega
          _ = (2 * p - 1) * s + s := by ring
      omega
    · simp only [hend, ↓reduceIte]
      have hfwd2 : (if i.1 < t - 1 then 1 else 0) + (if 0 < i.1 then 1 else 0) = 2 := by
        split_ifs <;> omega
      rw [hfwd2]
      have heq : ((p - 1) * 2 + 2) * s = 2 * p * s := by congr 1; omega
      omega

/-- `streamToDiscreetProto` sends zero self-messages (`NoSelfMessages`). -/
theorem streamToDiscreetProto_noSelfMessages {Sym Out : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (hp : 1 ≤ p) (enc : (i : Fin t) → X i → List Sym)
    (A : DetMultiPassStreamAlgo Sym Out p s) (dec : Out → Bool) :
    (streamToDiscreetProto ht hp enc A dec).NoSelfMessages := fun st hst => by
  unfold streamToDiscreetProto at hst
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, DiscreetProto.allSteps, DiscreetProto.outStep, List.nil_append,
      List.mem_singleton] at hst
    subst hst; intro h; have := congrArg Fin.val h; simp only [hs, ↓reduceIte] at this; omega
  · simp only [hs, ↓reduceIte, DiscreetProto.allSteps, DiscreetProto.outStep,
      streamAllInternalSteps, List.mem_append, List.mem_singleton] at hst
    have hfwd_ns : ∀ (k : Nat) (hk : k < t) (u : DiscreetStep t X),
        u ∈ streamFwdChain enc A k hk → u.sender ≠ u.receiver := fun k => by
      induction k with
      | zero => intro _ _ h; simp [streamFwdChain] at h
      | succ k ih =>
          intro hk u hu; rw [streamFwdChain, List.mem_append, List.mem_singleton] at hu
          rcases hu with h1 | rfl
          · exact ih (by omega) u h1
          · intro h; have := congrArg Fin.val h; dsimp [streamFwdStep] at this; omega
    rcases hst with (hrep | hfwd) | hout
    · rw [List.mem_flatten] at hrep; rcases hrep with ⟨blk, hblk, hst_blk⟩
      rw [List.mem_replicate] at hblk; rw [hblk.2, List.mem_append, List.mem_singleton] at hst_blk
      rcases hst_blk with h1 | rfl
      · exact hfwd_ns (t - 1) (by omega) st h1
      · intro h; have := congrArg Fin.val h; dsimp [streamWrapStep] at this; omega
    · exact hfwd_ns (t - 1) (by omega) st hfwd
    · subst hout; intro h; have := congrArg Fin.val h; simp only [hs, ↓reduceIte] at this; omega

/-- **`CK16 §2` `α`-Estimator:** A deterministic streaming algorithm `A` is an `α`-estimator for a
real-valued stream statistic `stat` (on all streams satisfying predicate `Valid`, defaulting to
`fun _ => True`) if there exist `κ, λ ≥ 1` with `κ * λ ≤ α` such that
`stat w / κ ≤ A.eval w ≤ λ * stat w` for all valid streams `w`. -/
def IsAlphaEstimatorOn {Sym : Type} {p s : Nat} (A : DetMultiPassStreamAlgo Sym ℝ p s)
    (Valid : List Sym → Prop) (stat : List Sym → ℝ) (α : ℝ) : Prop :=
  ∃ κ lam : ℝ, 1 ≤ κ ∧ 1 ≤ lam ∧ κ * lam ≤ α ∧
    ∀ w : List Sym, Valid w → stat w / κ ≤ A.eval w ∧ A.eval w ≤ lam * stat w

/-- Unconstrained `α`-estimator (`Valid = fun _ => True`), matching `CK16 §2`. -/
abbrev IsAlphaEstimator {Sym : Type} {p s : Nat} (A : DetMultiPassStreamAlgo Sym ℝ p s)
    (stat : List Sym → ℝ) (α : ℝ) : Prop :=
  IsAlphaEstimatorOn A (fun _ => True) stat α

/-- Monotonicity of `IsAlphaEstimatorOn` in the approximation factor `α`. -/
theorem IsAlphaEstimatorOn.mono_alpha {Sym : Type} {p s : Nat}
    {A : DetMultiPassStreamAlgo Sym ℝ p s} {Valid : List Sym → Prop} {stat : List Sym → ℝ}
    {α₁ α₂ : ℝ} (h : IsAlphaEstimatorOn A Valid stat α₁) (hle : α₁ ≤ α₂) :
    IsAlphaEstimatorOn A Valid stat α₂ := by
  rcases h with ⟨κ, lam, hκ, hlam, hprod, hbd⟩
  exact ⟨κ, lam, hκ, hlam, hprod.trans hle, hbd⟩

/-- **Gap-Separation Reduction (`High-Yes` Orientation):**
If `A` is an `α`-estimator for `stat`, `f x = some true → L_yes ≤ stat (concat x)`,
`f x = some false → stat (concat x) ≤ U_no`, `0 ≤ U_no`, and `α * U_no < L_yes`, then `A` compiles
to a `2 * p * s`-bounded `DiscreetProto` computing `f`. -/
theorem alphaEstimator_separates_gap_hi {Sym : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (hp : 1 ≤ p) (enc : (i : Fin t) → X i → List Sym)
    (A : DetMultiPassStreamAlgo Sym ℝ p s) (Valid : List Sym → Prop) (stat : List Sym → ℝ)
    {α L_yes U_no : ℝ} (hest : IsAlphaEstimatorOn A Valid stat α)
    (hUno : 0 ≤ U_no) (hgap : α * U_no < L_yes)
    (f : ((i : Fin t) → X i) → Option Bool)
    (hvalid : ∀ x, f x ≠ none → Valid (concatStream enc x))
    (hyes : ∀ x, f x = some true → L_yes ≤ stat (concatStream enc x))
    (hno : ∀ x, f x = some false → stat (concatStream enc x) ≤ U_no) :
    ∃ D : DiscreetProto t X Bool,
      ComputesPartial D.eval f ∧ D.IsBounded (2 * p * s) ∧ D.NoSelfMessages := by
  classical
  rcases hest with ⟨κ, lam, hκ, hlam, hprod, hbd⟩
  let dec : ℝ → Bool := fun y => decide (lam * U_no < y)
  refine ⟨streamToDiscreetProto ht hp enc A dec, ?_,
    streamToDiscreetProto_isBounded ht hp enc A dec,
    streamToDiscreetProto_noSelfMessages ht hp enc A dec⟩
  intro x b hfx
  rw [streamToDiscreetProto_eval ht hp enc A dec x]
  have hval := hbd (concatStream enc x) (hvalid x (by simp [hfx]))
  have hκpos : 0 < κ := by linarith
  cases b with
  | true =>
      have hge := hyes x hfx
      have hmul : κ * lam * U_no ≤ α * U_no := mul_le_mul_of_nonneg_right hprod hUno
      have hstrict : lam * U_no < A.eval (concatStream enc x) := by
        have hdiv : lam * U_no < L_yes / κ := by
          rw [lt_div_iff₀ hκpos]; linarith
        have hdiv2 : L_yes / κ ≤ stat (concatStream enc x) / κ :=
          div_le_div_of_nonneg_right hge (le_of_lt hκpos)
        linarith [hval.1]
      simp [dec, hstrict]
  | false =>
      have hle := hno x hfx
      have hnot : ¬ (lam * U_no < A.eval (concatStream enc x)) := by
        have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ lam)
        linarith [hval.2]
      simp [dec, hnot]

/-- **Gap-Separation Reduction (`Low-Yes` Orientation):**
If `A` is an `α`-estimator for `stat`, `f x = some true → stat (concat x) ≤ U_yes`,
`f x = some false → L_no ≤ stat (concat x)`, `0 ≤ U_yes`, and `α * U_yes < L_no`, then `A`
compiles to a `2 * p * s`-bounded `DiscreetProto` computing `f`. -/
theorem alphaEstimator_separates_gap_lo {Sym : Type} {t p s : Nat} {X : Fin t → Type*}
    (ht : 2 ≤ t) (hp : 1 ≤ p) (enc : (i : Fin t) → X i → List Sym)
    (A : DetMultiPassStreamAlgo Sym ℝ p s) (Valid : List Sym → Prop) (stat : List Sym → ℝ)
    {α U_yes L_no : ℝ} (hest : IsAlphaEstimatorOn A Valid stat α)
    (hUyes : 0 ≤ U_yes) (hgap : α * U_yes < L_no)
    (f : ((i : Fin t) → X i) → Option Bool)
    (hvalid : ∀ x, f x ≠ none → Valid (concatStream enc x))
    (hyes : ∀ x, f x = some true → stat (concatStream enc x) ≤ U_yes)
    (hno : ∀ x, f x = some false → L_no ≤ stat (concatStream enc x)) :
    ∃ D : DiscreetProto t X Bool,
      ComputesPartial D.eval f ∧ D.IsBounded (2 * p * s) ∧ D.NoSelfMessages := by
  classical
  rcases hest with ⟨κ, lam, hκ, hlam, hprod, hbd⟩
  let dec : ℝ → Bool := fun y => decide (y ≤ lam * U_yes)
  refine ⟨streamToDiscreetProto ht hp enc A dec, ?_,
    streamToDiscreetProto_isBounded ht hp enc A dec,
    streamToDiscreetProto_noSelfMessages ht hp enc A dec⟩
  intro x b hfx
  rw [streamToDiscreetProto_eval ht hp enc A dec x]
  have hval := hbd (concatStream enc x) (hvalid x (by simp [hfx]))
  have hκpos : 0 < κ := by linarith
  cases b with
  | true =>
      have hle := hyes x hfx
      have hok : A.eval (concatStream enc x) ≤ lam * U_yes := by
        have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ lam)
        linarith [hval.2]
      simp [dec, hok]
  | false =>
      have hge := hno x hfx
      have hmul : κ * lam * U_yes ≤ α * U_yes := mul_le_mul_of_nonneg_right hprod hUyes
      have hgt : lam * U_yes < A.eval (concatStream enc x) := by
        have hdiv : lam * U_yes < L_no / κ := by
          rw [lt_div_iff₀ hκpos]; linarith
        have hdiv2 : L_no / κ ≤ stat (concatStream enc x) / κ :=
          div_le_div_of_nonneg_right hge (le_of_lt hκpos)
        linarith [hval.1]
      simp [dec, not_le.mpr hgt]

/-! ## Section 2: Warm-Up `F_k` Lower Bounds (`Theorems 4.1–4.2`, `[CK16-E5]`) -/

/-- Exact frequency vector `f_j = count j w` of an insertion-only stream `w : List (Fin n)`. -/
def streamFreq (n : Nat) (w : List (Fin n)) (j : Fin n) : Nat :=
  w.count j

/-- `k`-th frequency moment `F_k(w)` of stream `w : List (Fin n)`. -/
noncomputable def streamFk (n : Nat) (k : ℝ) (w : List (Fin n)) : ℝ :=
  freqMoment k (streamFreq n w)

/-- Empirical entropy `ENT(w)` of stream `w : List (Fin n)`. -/
noncomputable def streamEnt (n : Nat) (w : List (Fin n)) : ℝ :=
  empEntropy (streamFreq n w)

/-- Deterministic duplicate-free stream listing the elements of `S : Finset (Fin n)` in sorted order. -/
def setToStream {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  S.sort (· ≤ ·)

/-- Deterministic duplicate-free stream listing the support `{ j | v j = true }` of `v : Fin n → Bool`. -/
def boolVecToStream {n : Nat} (v : Fin n → Bool) : List (Fin n) :=
  setToStream (Finset.univ.filter fun j : Fin n => v j = true)

private lemma setToStream_count {n : Nat} (S : Finset (Fin n)) (j : Fin n) :
    (setToStream S).count j = if j ∈ S then 1 else 0 := by
  unfold setToStream
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  by_cases hj : j ∈ S
  · have hmem : j ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hj
    rw [List.nodup_iff_count_eq_one.mp hnd j hmem]; simp only [hj, ↓reduceIte]
  · have hnot : j ∉ S.sort (· ≤ ·) := fun h => hj ((Finset.mem_sort (· ≤ ·)).mp h)
    rw [List.count_eq_zero.mpr hnot]; simp only [hj, ↓reduceIte]

private lemma count_flatMap_finRange {n t : Nat} (g : Fin t → List (Fin n)) (j : Fin n) :
    ((List.finRange t).flatMap g).count j = ∑ i : Fin t, (g i).count j := by
  have hgen : ∀ (l : List (Fin t)), (l.flatMap g).count j = (l.map fun i => (g i).count j).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih => simp [List.count_append, ih]
  rw [hgen, ← Fin.sum_univ_def]

/-- Exact frequency vector of concatenated player set-streams. -/
theorem streamFreq_concat_sets {n t : Nat} (x : Fin t → Finset (Fin n)) (j : Fin n) :
    streamFreq n (concatStream (fun _ S => setToStream S) x) j =
      (Finset.univ.filter fun i : Fin t => j ∈ x i).card := by
  unfold streamFreq concatStream
  rw [count_flatMap_finRange]
  simp_rw [setToStream_count]
  rw [Finset.card_filter]

/-- Exact frequency vector of concatenated player Boolean-vector streams. -/
theorem streamFreq_concat_boolVec {n t : Nat} (x : Fin t → (Fin n → Bool)) (j : Fin n) :
    streamFreq n (concatStream (fun _ v => boolVecToStream v) x) j =
      hamming (fun i : Fin t => x i j) := by
  change streamFreq n (concatStream (fun _ S => setToStream S)
    (fun i => Finset.univ.filter fun j' : Fin n => x i j' = true)) j = _
  rw [streamFreq_concat_sets]
  unfold hamming; congr 1; ext i; simp

/-- For `k ≥ 0`, every frequency vector satisfies `F_0(f) ≤ F_k(f)`. -/
theorem freqMoment_ge_f0 {n : Nat} {k : ℝ} (hk : 0 ≤ k) (f : Fin n → Nat) :
    ((Finset.univ.filter fun j : Fin n => f j ≠ 0).card : ℝ) ≤ freqMoment k f := by
  unfold freqMoment
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : f j = 0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ f j by omega) : (1 : ℝ) ≤ (f j : ℝ)) hk

/-- When all `t ≥ 1` players hold the same set `S`, `F_k(concat x) = |S| · t^k`. -/
theorem streamFk_concat_eq_sets {n t : Nat} (ht : 1 ≤ t) {k : ℝ}
    (x : Fin t → Finset (Fin n)) (heq : ∀ i j : Fin t, x i = x j) :
    streamFk n k (concatStream (fun _ S => setToStream S) x) =
      ((x ⟨0, by omega⟩).card : ℝ) * (t : ℝ) ^ k := by
  unfold streamFk freqMoment
  have hfreq : ∀ j : Fin n,
      streamFreq n (concatStream (fun _ S => setToStream S) x) j =
        if j ∈ x ⟨0, by omega⟩ then t else 0 := fun j => by
    rw [streamFreq_concat_sets]
    by_cases hj : j ∈ x ⟨0, by omega⟩
    · have : (Finset.univ.filter fun i : Fin t => j ∈ x i) = Finset.univ := by
        ext i; simp [heq i ⟨0, by omega⟩, hj]
      simp [this, hj]
    · have : (Finset.univ.filter fun i : Fin t => j ∈ x i) = ∅ := by
        ext i; simp [heq i ⟨0, by omega⟩, hj]
      simp [this, hj]
  have ht0 : t ≠ 0 := by omega
  simp_rw [hfreq]
  have hterm : ∀ j : Fin n,
      (if (if j ∈ x ⟨0, by omega⟩ then t else 0) = 0 then (0 : ℝ)
       else ((if j ∈ x ⟨0, by omega⟩ then t else 0 : Nat) : ℝ) ^ k) =
      if j ∈ x ⟨0, by omega⟩ then (t : ℝ) ^ k else 0 := fun j => by
    by_cases hj : j ∈ x ⟨0, by omega⟩ <;> simp [hj, ht0]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun j : Fin n => j ∈ x ⟨0, by omega⟩) = x ⟨0, by omega⟩ by ext j; simp]

/-- When all `t ≥ 1` players hold the same nonzero vector `v`, `ENT(concat x) = log₂ |v|`. -/
theorem streamEnt_concat_eq_boolVec {n t : Nat} (ht : 1 ≤ t)
    (x : Fin t → (Fin n → Bool)) (heq : ∀ i j : Fin t, x i = x j)
    (hpos : 0 < hamming (x ⟨0, by omega⟩)) :
    streamEnt n (concatStream (fun _ v => boolVecToStream v) x) =
      Real.logb 2 (hamming (x ⟨0, by omega⟩) : ℝ) := by
  unfold streamEnt empEntropy
  let v := x ⟨0, by omega⟩
  have hfreq : ∀ j : Fin n,
      streamFreq n (concatStream (fun _ u => boolVecToStream u) x) j =
        if v j = true then t else 0 := by
    intro j
    rw [streamFreq_concat_boolVec]
    unfold hamming
    by_cases hj : v j = true
    · have : (Finset.univ.filter fun i : Fin t => x i j = true) = Finset.univ := by
        ext i; simp [heq i ⟨0, by omega⟩, v, hj]
      simp [this, hj]
    · have : (Finset.univ.filter fun i : Fin t => x i j = true) = ∅ := by
        ext i; simp [heq i ⟨0, by omega⟩, v, hj]
      simp [this, hj]
  have hsum_eq : (∑ j : Fin n, streamFreq n (concatStream (fun _ u => boolVecToStream u) x) j) =
      hamming v * t := by
    simp_rw [hfreq]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]; rfl
  have hM_ne : hamming v * t ≠ 0 := Nat.mul_ne_zero (ne_of_gt hpos) (by omega)
  have ht0 : t ≠ 0 := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hvpos : (0 : ℝ) < (hamming v : ℝ) := by exact_mod_cast hpos
  rw [hsum_eq]; simp only [hM_ne, ↓reduceIte]
  have hterm : ∀ j : Fin n,
      (if streamFreq n (concatStream (fun _ u => boolVecToStream u) x) j = 0 then (0 : ℝ)
       else (streamFreq n (concatStream (fun _ u => boolVecToStream u) x) j : ℝ) *
         Real.logb 2 (((hamming v * t : Nat) : ℝ) /
           (streamFreq n (concatStream (fun _ u => boolVecToStream u) x) j : ℝ))) =
      if v j = true then (t : ℝ) * Real.logb 2 (hamming v : ℝ) else 0 := fun j => by
    rw [hfreq j]
    by_cases hj : v j = true
    · simp only [hj, ↓reduceIte, ht0, Nat.cast_mul]; rw [mul_div_cancel_right₀ _ (ne_of_gt htpos)]
    · simp [hj]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin n => v j = true).card = hamming v := rfl
  rw [hcard, Nat.cast_mul]; field_simp [ne_of_gt hvpos, ne_of_gt htpos]; rfl

-- Part (a) of `CK16 Theorem 4.1`: `ps ≥ c₁ * n^{1 - k} / α` via `Theorem 3.3`.
private lemma thm_4_1_part_a {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    let c₁ : ℝ := 1 / (16 * (2 * Real.exp 1) ^ (1 - k))
    ∀ α : ℝ, 1 ≤ α → ∃ n₀ : Nat, ∀ (n p s : Nat), n₀ ≤ n → 1 ≤ p →
      ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
        IsAlphaEstimator A (streamFk n k) α → c₁ * (n : ℝ) ^ (1 - k) / α ≤ (p * s : ℝ) := by
  intro c₁ α hα
  have h1k_pos : 0 < 1 - k := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hαpos : 0 < α := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2e_gt1 : (1 : ℝ) < Real.logb 2 (Real.exp 1) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) he_pos, Real.rpow_one]; exact he_gt2
  let logConst : ℝ := 2 / ((1 - k) * Real.log 2)
  let N_a1 : Nat := ⌈2 * Real.exp 1 * ((8 * α) ^ (1 / (1 - k)) + 4)⌉₊ + 1
  let N_a2 : Nat := ⌈(8 * α * (2 * Real.exp 1) ^ (1 - k) * logConst) ^ (2 / (1 - k))⌉₊ + 1
  refine ⟨max N_a1 N_a2, fun n p s hn hp A hest => ?_⟩
  have hna1 : N_a1 ≤ n := (le_max_left _ _).trans hn
  have hna2 : N_a2 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by omega : 1 ≤ N_a1) hna1; exact_mod_cast (show 0 < n by omega)
  let g : Nat := ⌊(n : ℝ) / Real.exp 1⌋₊
  have hg_le_ne : (g : ℝ) ≤ (n : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
  have hg_ge_ne : (n : ℝ) / Real.exp 1 - 1 < (g : ℝ) := Nat.sub_one_lt_floor _
  have hn_ge_a1 : 2 * Real.exp 1 * ((8 * α) ^ (1 / (1 - k)) + 4) < (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * Real.exp 1 * ((8 * α) ^ (1 / (1 - k)) + 4))
    have h2 : (N_a1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna1
    dsimp only [N_a1] at h2; push_cast at h2; linarith
  have hdiv_ge : (8 * α) ^ (1 / (1 - k)) + 4 < (n : ℝ) / (2 * Real.exp 1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hpow_nn : (0 : ℝ) ≤ (8 * α) ^ (1 / (1 - k)) := Real.rpow_nonneg (by positivity) _
  have hg_ge_half : (n : ℝ) / (2 * Real.exp 1) ≤ (g : ℝ) := by
    linarith [show (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / (2 * Real.exp 1)) by ring]
  have hg_ge_pow : (8 * α) ^ (1 / (1 - k)) ≤ (g : ℝ) := by linarith
  have hg_ge4 : 4 ≤ g := by exact_mod_cast (show (4 : ℝ) ≤ (g : ℝ) by linarith)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hgn : g ≤ n := by exact_mod_cast (hg_le_ne.trans (div_le_self (le_of_lt hnpos) (by linarith)))
  let w : Nat := ⌊(g : ℝ) ^ (1 - k) / (2 * α)⌋₊
  have hg_pow_ge : 8 * α ≤ (g : ℝ) ^ (1 - k) := by
    have hpow := Real.rpow_le_rpow hpow_nn hg_ge_pow (le_of_lt h1k_pos)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt h1k_pos), Real.rpow_one] at hpow
  have hw_ge_half : (g : ℝ) ^ (1 - k) / (4 * α) ≤ (w : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((g : ℝ) ^ (1 - k) / (2 * α))
    have hge1 : (1 : ℝ) ≤ (g : ℝ) ^ (1 - k) / (4 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [show (g : ℝ) ^ (1 - k) / (2 * α) = 2 * ((g : ℝ) ^ (1 - k) / (4 * α)) by ring]
  have hw_pos : 0 < w := by
    have : (2 : ℝ) ≤ (g : ℝ) ^ (1 - k) / (4 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast (show (0 : ℝ) < (w : ℝ) by linarith)
  have hw_le : (w : ℝ) ≤ (g : ℝ) ^ (1 - k) / (2 * α) := Nat.floor_le (by positivity)
  have hwg : w < g := by
    have hgk : (g : ℝ) ^ (1 - k) ≤ (g : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (x := (g : ℝ))
        (by exact_mod_cast (show 1 ≤ g by omega)) (show 1 - k ≤ 1 by linarith)
    have hdiv : (g : ℝ) ^ (1 - k) / (2 * α) ≤ (g : ℝ) / 2 :=
      div_le_div₀ (by positivity) hgk (by norm_num) (by linarith)
    exact_mod_cast (show (w : ℝ) < (g : ℝ) by linarith)
  have hgap : α * ((w : ℝ) * (g : ℝ) ^ k) < (g : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hw_le (Real.rpow_nonneg (le_of_lt hg_pos) k)
    rw [div_mul_eq_mul_div, ← Real.rpow_add hg_pos, sub_add_cancel, Real.rpow_one] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hαpos)
    have hcancel : α * ((g : ℝ) / (2 * α)) = (g : ℝ) / 2 := by field_simp [ne_of_gt hαpos]
    linarith
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_lo
    (ht := (by omega : 2 ≤ g)) hp (fun _ S => setToStream S) A (fun _ => True) (streamFk n k)
    hest (by positivity) hgap (eqSprdFn n g w g) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqSprdFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      rw [streamFk_concat_eq_sets (by omega) x h1.2, h1.1 ⟨0, by omega⟩])
    (fun x hx => by
      unfold eqSprdFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      have hf0 := freqMoment_ge_f0 hk0 (streamFreq n (concatStream (fun _ S => setToStream S) x))
      have hsupp : (Finset.univ.biUnion x) =
          Finset.univ.filter fun j : Fin n =>
            streamFreq n (concatStream (fun _ S => setToStream S) x) j ≠ 0 := by
        ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          streamFreq_concat_sets, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          not_forall, not_not, exists_prop]
      exact (show (g : ℝ) ≤ _ by rw [← hsupp]; exact_mod_cast h2.2).trans hf0)
  have hlb := (thm_3_3_eqSprd_nat_lb n g w g (2 * p * s) hw_pos hwg hgn le_rfl D hcomp hB).2
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / ((g - 1 : Nat) : ℝ)) := by
    have hg1_pos : (0 : ℝ) < ((g - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < g - 1 by omega)
    have hge_e : Real.exp 1 ≤ (n : ℝ) / ((g - 1 : Nat) : ℝ) := by
      rw [le_div_iff₀ hg1_pos]
      have hg1_lt : ((g - 1 : Nat) : ℝ) < (g : ℝ) := by exact_mod_cast (show g - 1 < g by omega)
      nlinarith [(le_div_iff₀ he_pos).mp hg_le_ne]
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) he_pos hge_e]
  have hlogg_le : Real.logb 2 (g : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hg_pos (by exact_mod_cast hgn)
  have hlogn_le_pow : Real.logb 2 (n : ℝ) ≤ logConst * (n : ℝ) ^ ((1 - k) / 2) := by
    have hu : (0 : ℝ) < (n : ℝ) ^ ((1 - k) / 2) := Real.rpow_pos_of_pos hnpos _
    have hln : Real.log ((n : ℝ) ^ ((1 - k) / 2)) ≤ (n : ℝ) ^ ((1 - k) / 2) := by
      linarith [Real.log_le_sub_one_of_pos hu]
    rw [Real.log_rpow hnpos] at hln; rw [Real.logb]
    have h1 : Real.log (n : ℝ) ≤ (2 / (1 - k)) * (n : ℝ) ^ ((1 - k) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hln (by positivity : 0 ≤ 2 / (1 - k))
      have hcancel : (2 / (1 - k)) * (((1 - k) / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [ne_of_gt h1k_pos]
      linarith
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hlog2_pos)
    have hrew : (2 / (1 - k)) * (n : ℝ) ^ ((1 - k) / 2) / Real.log 2 =
        logConst * (n : ℝ) ^ ((1 - k) / 2) := by
      dsimp only [logConst]; field_simp [ne_of_gt h1k_pos, ne_of_gt hlog2_pos]
    linarith
  have hw_ge_n : (n : ℝ) ^ (1 - k) / (4 * α * (2 * Real.exp 1) ^ (1 - k)) ≤ (w : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hg_ge_half (le_of_lt h1k_pos)
    rw [Real.div_rpow (le_of_lt hnpos) (by positivity)] at hpow
    have hdiv := div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ 4 * α)
    linarith [show (n : ℝ) ^ (1 - k) / (2 * Real.exp 1) ^ (1 - k) / (4 * α) =
      (n : ℝ) ^ (1 - k) / (4 * α * (2 * Real.exp 1) ^ (1 - k)) by ring]
  have hlogn_le_half_w : Real.logb 2 (n : ℝ) ≤ (w : ℝ) / 2 := by
    have hn_ge : (8 * α * (2 * Real.exp 1) ^ (1 - k) * logConst) ^ (2 / (1 - k)) ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil ((8 * α * (2 * Real.exp 1) ^ (1 - k) * logConst) ^ (2 / (1 - k)))
      have h2 : (N_a2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna2
      dsimp only [N_a2] at h2; push_cast at h2; linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hn_ge
      (show 0 ≤ (1 - k) / 2 by positivity)
    rw [← Real.rpow_mul (by positivity),
      show 2 / (1 - k) * ((1 - k) / 2) = 1 by field_simp [ne_of_gt h1k_pos], Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hnpos) ((1 - k) / 2))
    rw [show (n : ℝ) ^ ((1 - k) / 2) * (n : ℝ) ^ ((1 - k) / 2) = (n : ℝ) ^ (1 - k) by
      rw [← Real.rpow_add hnpos]; congr 1; ring] at hmul
    have hdiv : logConst * (n : ℝ) ^ ((1 - k) / 2) ≤
        (n : ℝ) ^ (1 - k) / (8 * α * (2 * Real.exp 1) ^ (1 - k)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith [show (n : ℝ) ^ (1 - k) / (8 * α * (2 * Real.exp 1) ^ (1 - k)) =
      ((n : ℝ) ^ (1 - k) / (4 * α * (2 * Real.exp 1) ^ (1 - k))) / 2 by ring]
  have hw_mul : (w : ℝ) ≤ (w : ℝ) * Real.logb 2 ((n : ℝ) / ((g - 1 : Nat) : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hlog_ge1 (Nat.cast_nonneg (α := ℝ) w)]
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  have hc1_eq : c₁ * (n : ℝ) ^ (1 - k) / α =
      ((n : ℝ) ^ (1 - k) / (4 * α * (2 * Real.exp 1) ^ (1 - k))) / 4 := by dsimp only [c₁]; ring
  linarith

-- Part (b) of `CK16 Theorem 4.1`: `ps ≥ c₂ * n / α^{2 / (1 - k)}` via `Theorem 3.4`.
private lemma thm_4_1_part_b {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    let c₂ : ℝ := 1 / (64 * Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k)))
    ∀ α : ℝ, 1 ≤ α → ∃ n₀ : Nat, ∀ (n p s : Nat), n₀ ≤ n → 1 ≤ p →
      ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
        IsAlphaEstimator A (streamFk n k) α → c₂ * (n : ℝ) / α ^ (2 / (1 - k)) ≤ (p * s : ℝ) := by
  intro c₂ α hα
  have h1k_pos : 0 < 1 - k := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hαpos : 0 < α := by linarith
  let t₂ : Nat := max 2 (⌈(4 * α) ^ (1 / (1 - k))⌉₊ + 1)
  have ht₂_ge2 : 2 ≤ t₂ := le_max_left 2 _
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (show 0 < t₂ by omega)
  have ht2r : (2 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_ge2
  have ht₂_pow : 4 * α < (t₂ : ℝ) ^ (1 - k) := by
    have h1 : (4 * α) ^ (1 / (1 - k)) < (t₂ : ℝ) := by
      have hceil := Nat.le_ceil ((4 * α) ^ (1 / (1 - k)))
      have hle : (⌈(4 * α) ^ (1 / (1 - k))⌉₊ : ℝ) + 1 ≤ (t₂ : ℝ) := by
        exact_mod_cast le_max_right 2 (⌈(4 * α) ^ (1 / (1 - k))⌉₊ + 1)
      linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h1 h1k_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt h1k_pos), Real.rpow_one] at hpow
    exact hpow
  let β : ℝ := 1 / (2 * Real.exp 1 * (t₂ : ℝ))
  have hβ_pos : 0 < β := by positivity
  have heβ_eq : Real.exp 1 * β = 1 / (2 * (t₂ : ℝ)) := by
    dsimp only [β]; field_simp [ne_of_gt he_pos, ne_of_gt ht₂_pos]
  have heβt : Real.exp 1 * β * (t₂ : ℝ) = 1 / 2 := by
    dsimp only [β]; field_simp [ne_of_gt he_pos, ne_of_gt ht₂_pos]
  let N_b1 : Nat := ⌈(4 * (t₂ : ℝ) ^ 2 + 16) / β⌉₊ + 1
  let N_b2 : Nat := ⌈(2 * Real.logb 2 (t₂ : ℝ) + 10) / (Real.exp 1 * β ^ 2)⌉₊ + 1
  refine ⟨max N_b1 N_b2, fun n p s hn hp A hest => ?_⟩
  have hnb1 : N_b1 ≤ n := (le_max_left _ _).trans hn
  have hnb2 : N_b2 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by omega : 1 ≤ N_b1) hnb1; exact_mod_cast (show 0 < n by omega)
  have hβn_ge : 4 * (t₂ : ℝ) ^ 2 + 16 < β * (n : ℝ) := by
    have h1 := Nat.le_ceil ((4 * (t₂ : ℝ) ^ 2 + 16) / β)
    have h2 : (N_b1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnb1
    dsimp only [N_b1] at h2; push_cast at h2
    linarith [(div_lt_iff₀ hβ_pos).mp (show (4 * (t₂ : ℝ) ^ 2 + 16) / β < (n : ℝ) by linarith)]
  have hβn1 : 1 ≤ β * (n : ℝ) := by nlinarith
  let sC : Nat := ⌈β * (n : ℝ)⌉₊
  have hs_ge : β * (n : ℝ) ≤ (sC : ℝ) := Nat.le_ceil _
  have hs_lt : (sC : ℝ) < β * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hβ_lt_quarter : β < 1 / 4 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hs_le_n : sC ≤ n := by exact_mod_cast (show (sC : ℝ) ≤ (n : ℝ) by nlinarith)
  have hr_le_s : 2 * ⌈Real.exp 1 * β * (sC : ℝ)⌉₊ ≤ sC := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp 1 * β * (sC : ℝ))
    have h2 : Real.exp 1 * β * (sC : ℝ) ≤ (sC : ℝ) / 4 := by
      rw [heβ_eq]
      have hinv : 1 / (2 * (t₂ : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) sC)]
    have hs16 : (16 : ℝ) < (sC : ℝ) := by nlinarith
    exact_mod_cast (show (2 * ⌈Real.exp 1 * β * (sC : ℝ)⌉₊ : ℝ) ≤ (sC : ℝ) by linarith)
  have h_slack : ((t₂ * (t₂ - 1) : Nat) : ℝ) * (⌈Real.exp 1 * β * (sC : ℝ)⌉₊ : ℝ) ≤
      (t₂ : ℝ) ^ 2 * Real.exp 1 * β * (sC : ℝ) := by
    have hceil_le : (⌈Real.exp 1 * β * (sC : ℝ)⌉₊ : ℝ) ≤ Real.exp 1 * β * (sC : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t₂), Nat.cast_one]
    have hge_t : (t₂ : ℝ) ≤ Real.exp 1 * β * (sC : ℝ) := by
      rw [heβ_eq]
      have h1 : 2 * (t₂ : ℝ) ^ 2 ≤ (sC : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * (t₂ : ℝ)))
      have hcancel : 1 / (2 * (t₂ : ℝ)) * (2 * (t₂ : ℝ) ^ 2) = (t₂ : ℝ) := by field_simp [ne_of_gt ht₂_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hceil_le (show 0 ≤ (t₂ : ℝ) * ((t₂ : ℝ) - 1) by nlinarith)
    nlinarith
  let γ : ℝ := β * (t₂ : ℝ) * (1 - Real.exp 1 * β * (t₂ : ℝ))
  have hγ_eq : γ = β * (t₂ : ℝ) / 2 := by dsimp only [γ]; rw [heβt]; ring
  have hgap : α * ((sC : ℝ) * (t₂ : ℝ) ^ k) < γ * (n : ℝ) := by
    have hβn2 : (2 : ℝ) < β * (n : ℝ) := by linarith [sq_nonneg (t₂ : ℝ)]
    have h1 := mul_le_mul_of_nonneg_right (show (sC : ℝ) ≤ (3 / 2) * (β * (n : ℝ)) by linarith)
      (Real.rpow_nonneg (le_of_lt ht₂_pos) k)
    have hpow_eq : (t₂ : ℝ) = (t₂ : ℝ) ^ (1 - k) * (t₂ : ℝ) ^ k := by
      rw [← Real.rpow_add ht₂_pos, sub_add_cancel, Real.rpow_one]
    have hmul := mul_lt_mul_of_pos_right ht₂_pow (show 0 < β * (n : ℝ) * (t₂ : ℝ) ^ k by positivity)
    have hrhs : (t₂ : ℝ) ^ (1 - k) * (β * (n : ℝ) * (t₂ : ℝ) ^ k) = β * (t₂ : ℝ) * (n : ℝ) := by
      calc (t₂ : ℝ) ^ (1 - k) * (β * (n : ℝ) * (t₂ : ℝ) ^ k)
          = β * ((t₂ : ℝ) ^ (1 - k) * (t₂ : ℝ) ^ k) * (n : ℝ) := by ring
        _ = β * (t₂ : ℝ) * (n : ℝ) := by rw [← hpow_eq]
    have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hαpos)
    rw [hγ_eq]; nlinarith [show 0 < α * (β * (n : ℝ) * (t₂ : ℝ) ^ k) by positivity]
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_lo
    ht₂_ge2 hp (fun _ S => setToStream S) A (fun _ => True) (streamFk n k)
    hest (by positivity) hgap (eqSprdRealFn n t₂ β γ) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqSprdRealFn eqSprdFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      rw [streamFk_concat_eq_sets (by omega) x h1.2, h1.1 ⟨0, by omega⟩])
    (fun x hx => by
      unfold eqSprdRealFn eqSprdFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      have hf0 := freqMoment_ge_f0 hk0 (streamFreq n (concatStream (fun _ S => setToStream S) x))
      have hsupp : (Finset.univ.biUnion x) =
          Finset.univ.filter fun j : Fin n =>
            streamFreq n (concatStream (fun _ S => setToStream S) x) j ≠ 0 := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          streamFreq_concat_sets, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          not_forall, not_not, exists_prop]
      have hceil : γ * (n : ℝ) ≤ ((⌈γ * (n : ℝ)⌉₊ : Nat) : ℝ) := Nat.le_ceil _
      have hcard : ((⌈γ * (n : ℝ)⌉₊ : Nat) : ℝ) ≤ ((Finset.univ.filter fun j : Fin n =>
          streamFreq n (concatStream (fun _ S => setToStream S) x) j ≠ 0).card : ℝ) := by
        rw [← hsupp]; exact_mod_cast h2.2
      exact (hceil.trans hcard).trans hf0)
  have hlb := thm_3_4_eqSprd_small_t_lb n t₂ (2 * p * s) β ht₂_ge2 hβ_pos hβn1
    (by linarith : Real.exp 1 * β * (t₂ : ℝ) < 1) hs_le_n hr_le_s h_slack D hcomp hB
  have habs : 2 * Real.logb 2 (t₂ : ℝ) + 9 < Real.exp 1 * β ^ 2 * (n : ℝ) := by
    have h1 := Nat.le_ceil ((2 * Real.logb 2 (t₂ : ℝ) + 10) / (Real.exp 1 * β ^ 2))
    have h2 : (N_b2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnb2
    dsimp only [N_b2] at h2; push_cast at h2
    linarith [(div_lt_iff₀ (by positivity : 0 < Real.exp 1 * β ^ 2)).mp
      (show (2 * Real.logb 2 (t₂ : ℝ) + 10) / (Real.exp 1 * β ^ 2) < (n : ℝ) by linarith)]
  have h2ps : Real.exp 1 * β ^ 2 * (n : ℝ) ≤ ((2 * p * s : Nat) : ℝ) := by linarith
  have ht₂_ub : (t₂ : ℝ) ≤ (8 * α) ^ (1 / (1 - k)) := by
    have hexp : (1 : ℝ) ≤ 1 / (1 - k) := (one_le_div h1k_pos).mpr (by linarith)
    have h4_ge4 : (4 : ℝ) ≤ (4 * α) ^ (1 / (1 - k)) := by
      calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (4 * α) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; linarith
        _ ≤ (4 * α) ^ (1 / (1 - k)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / (1 - k)) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 : ℝ) ^ (1 / (1 - k)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h2_le_8 : (2 : ℝ) * (4 * α) ^ (1 / (1 - k)) ≤ (8 * α) ^ (1 / (1 - k)) := by
      have hmul := mul_le_mul_of_nonneg_right h2pow
        (Real.rpow_nonneg (show 0 ≤ 4 * α by positivity) (1 / (1 - k)))
      rw [← Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) * (4 * α) = 8 * α by ring] at hmul
      exact hmul
    have hcl := Nat.ceil_lt_add_one (by linarith : 0 ≤ (4 * α) ^ (1 / (1 - k)))
    have hge2 : 2 ≤ ⌈(4 * α) ^ (1 / (1 - k))⌉₊ + 1 := by
      have : 1 ≤ ⌈(4 * α) ^ (1 / (1 - k))⌉₊ := Nat.ceil_pos.mpr (by positivity); omega
    have hmax_le : (t₂ : ℝ) ≤ (⌈(4 * α) ^ (1 / (1 - k))⌉₊ : ℝ) + 1 := by
      dsimp only [t₂]; rw [max_eq_right hge2]; push_cast; rfl
    linarith
  have htsq : (t₂ : ℝ) ^ 2 ≤ (8 : ℝ) ^ (2 / (1 - k)) * α ^ (2 / (1 - k)) := by
    have hsq := pow_le_pow_left₀ (le_of_lt ht₂_pos) ht₂_ub 2
    have hrhs : ((8 * α) ^ (1 / (1 - k))) ^ 2 = (8 : ℝ) ^ (2 / (1 - k)) * α ^ (2 / (1 - k)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        Real.mul_rpow (by norm_num) (le_of_lt hαpos)]
      congr 2 <;> ring
    linarith
  have heβsq : Real.exp 1 * β ^ 2 = 1 / (4 * Real.exp 1 * (t₂ : ℝ) ^ 2) := by
    dsimp only [β]; field_simp [ne_of_gt he_pos, ne_of_gt ht₂_pos]; ring
  have hlow : 1 / (4 * Real.exp 1 * ((8 : ℝ) ^ (2 / (1 - k)) * α ^ (2 / (1 - k)))) ≤
      Real.exp 1 * β ^ 2 := by
    rw [heβsq]; exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left htsq (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt hnpos)
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  have hc2_le : 2 * (c₂ * (n : ℝ) / α ^ (2 / (1 - k))) ≤
      1 / (4 * Real.exp 1 * ((8 : ℝ) ^ (2 / (1 - k)) * α ^ (2 / (1 - k)))) * (n : ℝ) := by
    have heq1 : 1 / (4 * Real.exp 1 * ((8 : ℝ) ^ (2 / (1 - k)) * α ^ (2 / (1 - k)))) * (n : ℝ) =
        (1 / (4 * Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k)))) * (n : ℝ) / α ^ (2 / (1 - k)) := by ring
    have heq2 : 2 * (c₂ * (n : ℝ) / α ^ (2 / (1 - k))) =
        (1 / (32 * Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k)))) * (n : ℝ) / α ^ (2 / (1 - k)) := by
      dsimp only [c₂]; ring
    rw [heq1, heq2]
    have hcoeff : 1 / (32 * Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k))) ≤
        1 / (4 * Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k))) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [show 0 < Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k)) by positivity])
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hnpos)) (by positivity)
  linarith

/-- **`CK16 Theorem 4.1` (Warm-Up Lower Bound for `F_k`, `0 ≤ k < 1`):**
For every `k ∈ [0, 1)`, there exist constants `c₁, c₂ > 0` such that for every `α ≥ 1`, there
exists `n₀` such that for all `n ≥ n₀` and every deterministic `p`-pass `s`-space (`p ≥ 1`)
`α`-estimator for `F_k` on `[n]`:
`max (c₁ * n^{1 - k} / α) (c₂ * n / α^{2 / (1 - k)}) ≤ p * s`.
In particular, at `k = 0`, `c₁ * n / α ≤ p * s`. -/
theorem thm_4_1_fk_warmup_lb {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ α : ℝ, 1 ≤ α →
        ∃ n₀ : Nat, ∀ (n p s : Nat), n₀ ≤ n → 1 ≤ p →
          ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
            IsAlphaEstimator A (streamFk n k) α →
            c₁ * (n : ℝ) ^ (1 - k) / α ≤ (p * s : ℝ) ∧
            c₂ * (n : ℝ) / α ^ (2 / (1 - k)) ≤ (p * s : ℝ) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  refine ⟨1 / (16 * (2 * Real.exp 1) ^ (1 - k)),
    1 / (64 * Real.exp 1 * (8 : ℝ) ^ (2 / (1 - k))), by positivity, by positivity, fun α hα => ?_⟩
  obtain ⟨na, ha⟩ := thm_4_1_part_a hk0 hk1 α hα
  obtain ⟨nb, hb⟩ := thm_4_1_part_b hk0 hk1 α hα
  exact ⟨max na nb, fun n p s hn hp A hest =>
    ⟨ha n p s ((le_max_left _ _).trans hn) hp A hest,
     hb n p s ((le_max_right _ _).trans hn) hp A hest⟩⟩

/-- **`[CK16-E5]` Exact Refutation of `e · t / (t - 1) ≤ 3` at `t = 10`:**
In `CK16 Theorem 4.2`, the bound `⌈e β^2 t^2 n / (t - 1)⌉ ≤ 3 β^2 t n` fails for all `t ≤ 10`
because `e · 10 / 9 > 3.02 > 3`. -/
theorem ck16_e5_thm_4_2_t10_refutation : (3 : ℝ) < Real.exp 1 * 10 / 9 := by
  have he := Real.exp_one_gt_d9
  linarith

/-- **`[CK16-E5]` Exact Repair of `Theorem 4.2` Threshold (`t ≥ 11`) + Ceiling Slack (`102 / (β^2 t)`):**
For every integer `t ≥ 11`, `e · t / (t - 1) < 2.99012 < 3`, and whenever `102 / (β^2 t) ≤ n`
we have `e β^2 t^2 n / (t - 1) + 1 ≤ 3 β^2 t n`. -/
theorem ck16_e5_thm_4_2_t11_repair {t : Nat} (ht : 11 ≤ t) :
    Real.exp 1 * (t : ℝ) / ((t - 1 : Nat) : ℝ) < 2.99012 ∧
    ∀ {β n : ℝ}, 0 < β → 102 / (β ^ 2 * (t : ℝ)) ≤ n →
      Real.exp 1 * β ^ 2 * (t : ℝ) ^ 2 * n / ((t - 1 : Nat) : ℝ) + 1 ≤ 3 * β ^ 2 * (t : ℝ) * n := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht1_pos : (0 : ℝ) < ((t - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
  have ht1_eq : ((t - 1 : Nat) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have ht11 : (11 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hfrac : (t : ℝ) / ((t - 1 : Nat) : ℝ) ≤ 11 / 10 := by
    rw [div_le_div_iff₀ ht1_pos (by norm_num), ht1_eq]; linarith
  have he := Real.exp_one_lt_d9
  have hlt : Real.exp 1 * (t : ℝ) / ((t - 1 : Nat) : ℝ) < 2.99012 := by
    have hmul := mul_le_mul_of_nonneg_left hfrac (le_of_lt (Real.exp_pos 1))
    rw [← mul_div_assoc] at hmul; linarith
  refine ⟨hlt, fun {β n} hβ hslack => ?_⟩
  have h102 : 102 ≤ β ^ 2 * (t : ℝ) * n := by
    linarith [(div_le_iff₀ (by positivity : 0 < β ^ 2 * (t : ℝ))).mp hslack]
  have hrew : Real.exp 1 * β ^ 2 * (t : ℝ) ^ 2 * n / ((t - 1 : Nat) : ℝ) =
      (Real.exp 1 * (t : ℝ) / ((t - 1 : Nat) : ℝ)) * (β ^ 2 * (t : ℝ) * n) := by ring
  have h3 : 3 * β ^ 2 * (t : ℝ) * n = 3 * (β ^ 2 * (t : ℝ) * n) := by ring
  rw [hrew, h3]
  linarith [mul_lt_mul_of_pos_right hlt (show 0 < β ^ 2 * (t : ℝ) * n by positivity)]

-- Factored no-case upper bound for `Theorem 4.2` to keep proof checking fast and modular.
private lemma thm_4_2_no_case_bound {k : ℝ} (hk : 1 < k) {n t : Nat} (ht11 : 11 ≤ t)
    {β : ℝ} (hβ_pos : 0 < β) (heβt_le : Real.exp 1 * β * (t : ℝ) ≤ 1 / 4)
    (h3βtk : 3 * β * (t : ℝ) ^ k ≤ 1 / 2)
    (hβn_ge16 : 16 < β * (n : ℝ)) (h310_ge : 310 ≤ β ^ 2 * (t : ℝ) * (n : ℝ))
    (x : Fin t → Finset (Fin n))
    (hcard : ∀ i : Fin t, (x i).card = ⌈β * (n : ℝ)⌉₊)
    (hun : ⌈(β * (t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ))) * (n : ℝ)⌉₊ ≤
      (Finset.univ.biUnion x).card) :
    streamFk n k (concatStream (fun _ S => setToStream S) x) ≤ 2 * β * (t : ℝ) * (n : ℝ) := by
  let γ : ℝ := β * (t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ))
  let sC : Nat := ⌈β * (n : ℝ)⌉₊
  let rC : Nat := ⌈γ * (n : ℝ)⌉₊
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht11r : (11 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht11
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : β * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hβ_pos) hle
    linarith
  have hs_lt : (sC : ℝ) < β * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hγ_le : γ ≤ β * (t : ℝ) := by
    dsimp only [γ]; nlinarith [show 0 < Real.exp 1 * β * (t : ℝ) by positivity,
      show 0 < β * (t : ℝ) by positivity]
  let f := streamFreq n (concatStream (fun _ S => setToStream S) x)
  have hf_le : ∀ j : Fin n, f j ≤ t := fun j => by
    dsimp only [f]; rw [streamFreq_concat_sets]
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun i => j ∈ x i)
  have hf_sum : ∑ j : Fin n, f j = sC * t := by
    dsimp only [f]; simp_rw [streamFreq_concat_sets, Finset.card_filter]; rw [Finset.sum_comm]
    have hrow : ∀ i : Fin t, (∑ j : Fin n, if j ∈ x i then 1 else 0) = sC := fun i => by
      rw [← Finset.card_filter]
      have hfilt : (Finset.univ.filter fun j : Fin n => j ∈ x i) = x i := by ext j; simp
      rw [hfilt]; exact hcard i
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  have hsupp : (Finset.univ.biUnion x) = Finset.univ.filter fun j : Fin n => f j ≠ 0 := by
    ext j
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      streamFreq_concat_sets, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      not_forall, not_not, exists_prop]
  have hr_le : rC ≤ (Finset.univ.filter fun j : Fin n => f j ≠ 0).card := by
    rw [← hsupp]; exact hun
  have hmr_le : sC * t ≤ rC * t := by
    have hr_ge : γ * (n : ℝ) ≤ (rC : ℝ) := Nat.le_ceil _
    have hγ_ge : (3 / 4) * β * (t : ℝ) ≤ γ := by
      dsimp only [γ]; nlinarith [show 0 < β * (t : ℝ) by positivity]
    have hle_r : (sC : ℝ) ≤ (rC : ℝ) := by nlinarith [show 0 < β * (n : ℝ) by positivity]
    exact Nat.mul_le_mul_right t (by exact_mod_cast hle_r)
  have hg_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => y ^ k) := convexOn_rpow (le_of_lt hk)
  have hg_mono : MonotoneOn (fun y : ℝ => y ^ k) (Set.Ici (0 : ℝ)) := fun u hu _ _ huv =>
    Real.rpow_le_rpow (Set.mem_Ici.mp hu) huv (by linarith)
  have hg0 : (0 : ℝ) ^ k = 0 := Real.zero_rpow (by linarith)
  have hshift := (lem_6_5_convex_shift hg_conv hg_mono hg0 ht2 f hf_le hf_sum hr_le hmr_le).2
  have hfk_eq : streamFk n k (concatStream (fun _ S => setToStream S) x) =
      ∑ j : Fin n, (f j : ℝ) ^ k := by
    unfold streamFk freqMoment
    refine Finset.sum_congr rfl fun j _ => by by_cases hj : f j = 0 <;> simp [f, hj, hg0]
  rw [hfk_eq]
  let ℓ : Nat := (sC * t - rC + (t - 2)) / (t - 1)
  have hrep11 := ck16_e5_thm_4_2_t11_repair ht11
  have hℓ_le : (ℓ : ℝ) ≤ 3 * β ^ 2 * (t : ℝ) * (n : ℝ) := by
    have hpos1 : (0 : ℝ) < ((t - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
    have hdiv_le : (ℓ : ℝ) ≤ (((sC * t - rC : Nat) : ℝ) + ((t - 2 : Nat) : ℝ)) /
        ((t - 1 : Nat) : ℝ) := by
      have hcast : ((ℓ * (t - 1) : Nat) : ℝ) ≤ ((sC * t - rC + (t - 2) : Nat) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (sC * t - rC + (t - 2)) (t - 1)
      rw [Nat.cast_mul, Nat.cast_add] at hcast
      exact (le_div_iff₀ hpos1).mpr hcast
    have hdiff_le : ((sC * t - rC : Nat) : ℝ) ≤
        Real.exp 1 * β ^ 2 * (t : ℝ) ^ 2 * (n : ℝ) + (t : ℝ) := by
      by_cases hle_sr : sC * t ≤ rC
      · rw [Nat.sub_eq_zero_of_le hle_sr, Nat.cast_zero]; positivity
      · rw [Nat.cast_sub (by omega), Nat.cast_mul]
        have hr_ge : γ * (n : ℝ) ≤ (rC : ℝ) := Nat.le_ceil _
        have hγ_exp : β * (t : ℝ) * (n : ℝ) - γ * (n : ℝ) =
            Real.exp 1 * β ^ 2 * (t : ℝ) ^ 2 * (n : ℝ) := by dsimp only [γ]; ring
        nlinarith
    have ht2_le : ((t - 2 : Nat) : ℝ) / ((t - 1 : Nat) : ℝ) ≤ 1 := by
      rw [div_le_one hpos1]; exact_mod_cast (show t - 2 ≤ t - 1 by omega)
    have htt1_le : (t : ℝ) / ((t - 1 : Nat) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hpos1, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; linarith
    have hnum := div_le_div_of_nonneg_right hdiff_le (le_of_lt hpos1)
    rw [add_div] at hnum
    have hstep1 : (((sC * t - rC : Nat) : ℝ) + ((t - 2 : Nat) : ℝ)) / ((t - 1 : Nat) : ℝ) ≤
        Real.exp 1 * β ^ 2 * (t : ℝ) ^ 2 * (n : ℝ) / ((t - 1 : Nat) : ℝ) + 3 := by
      rw [add_div]; linarith
    have hrew : Real.exp 1 * β ^ 2 * (t : ℝ) ^ 2 * (n : ℝ) / ((t - 1 : Nat) : ℝ) =
        (Real.exp 1 * (t : ℝ) / ((t - 1 : Nat) : ℝ)) * (β ^ 2 * (t : ℝ) * (n : ℝ)) := by ring
    have hgap3 : (Real.exp 1 * (t : ℝ) / ((t - 1 : Nat) : ℝ)) * (β ^ 2 * (t : ℝ) * (n : ℝ)) + 3 ≤
        3 * (β ^ 2 * (t : ℝ) * (n : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right hrep11.1 (show 0 < β ^ 2 * (t : ℝ) * (n : ℝ) by positivity)
      linarith
    linarith
  have hr_sub_le : ((rC - ℓ : Nat) : ℝ) ≤ (rC : ℝ) := by exact_mod_cast Nat.sub_le rC ℓ
  have hr_ub : (rC : ℝ) ≤ β * (t : ℝ) * (n : ℝ) + 1 := by
    have hγ_nn : 0 ≤ γ := by
      dsimp only [γ]; exact mul_nonneg (mul_nonneg (le_of_lt hβ_pos) (le_of_lt ht_pos)) (by linarith)
    have := Nat.ceil_lt_add_one (mul_nonneg hγ_nn (le_of_lt hnpos))
    have := mul_le_mul_of_nonneg_right hγ_le (le_of_lt hnpos)
    linarith
  have hcomb : (ℓ : ℝ) * (t : ℝ) ^ k + ((rC - ℓ : Nat) : ℝ) * (1 : ℝ) ^ k ≤
      2 * β * (t : ℝ) * (n : ℝ) := by
    rw [Real.one_rpow, mul_one]
    have h1 : (ℓ : ℝ) * (t : ℝ) ^ k ≤ (3 * β * (t : ℝ) ^ k) * (β * (t : ℝ) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hℓ_le (Real.rpow_nonneg (le_of_lt ht_pos) k)
      linarith
    have h2 : (3 * β * (t : ℝ) ^ k) * (β * (t : ℝ) * (n : ℝ)) ≤
        (1 / 2) * (β * (t : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h3βtk (by positivity)
    have h3 : (1 : ℝ) ≤ (1 / 2) * (β * (t : ℝ) * (n : ℝ)) := by nlinarith
    linarith
  exact hshift.trans hcomb

/-- **`CK16 Theorem 4.2` (Warm-Up Lower Bound for Higher Moments `F_k`, `k > 1`, Repaired `[CK16-E5]`):**
For every `k > 1`, there exists `c_k > 0` such that for every `α ≥ 1`, there exists `n₀` such that
for all `n ≥ n₀` and every deterministic `p`-pass `s`-space (`p ≥ 1`) `α`-estimator for `F_k`:
`c_k * n / α^{2k / (k - 1)} ≤ p * s`.
Enforces `t ≥ 11` (`ck16_e5_thm_4_2_t11_repair`) and explicit ceiling slack alongside `lem_6_5_convex_shift`. -/
theorem thm_4_2_fk_higher_warmup_lb {k : ℝ} (hk : 1 < k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : ℝ, 1 ≤ α →
        ∃ n₀ : Nat, ∀ (n p s : Nat), n₀ ≤ n → 1 ≤ p →
          ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
            IsAlphaEstimator A (streamFk n k) α →
            c * (n : ℝ) / α ^ (2 * k / (k - 1)) ≤ (p * s : ℝ) := by
  have hk1_pos : 0 < k - 1 := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  let K : ℝ := (14 : ℝ) ^ (2 * k)
  let c : ℝ := 1 / (64 * Real.exp 1 * K * (4 : ℝ) ^ (2 * k / (k - 1)))
  refine ⟨c, by positivity, fun α hα => ?_⟩
  have hαpos : 0 < α := by linarith
  let t : Nat := max 11 (⌈(4 * α) ^ (1 / (k - 1))⌉₊ + 1)
  have ht11 : 11 ≤ t := le_max_left 11 _
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht11r : (11 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht11
  have ht_pow : 4 * α < (t : ℝ) ^ (k - 1) := by
    have h1 : (4 * α) ^ (1 / (k - 1)) < (t : ℝ) := by
      have hceil := Nat.le_ceil ((4 * α) ^ (1 / (k - 1)))
      have hle : (⌈(4 * α) ^ (1 / (k - 1))⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by
        exact_mod_cast le_max_right 11 (⌈(4 * α) ^ (1 / (k - 1))⌉₊ + 1)
      linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h1 hk1_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hk1_pos), Real.rpow_one] at hpow
    exact hpow
  let β : ℝ := 1 / (4 * Real.exp 1 * (t : ℝ) ^ k)
  have hβ_pos : 0 < β := by positivity
  have htk_ge_t : (t : ℝ) ≤ (t : ℝ) ^ k := by
    calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (t : ℝ) ^ k := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hk)
  have heβt_le : Real.exp 1 * β * (t : ℝ) ≤ 1 / 4 := by
    have heq : Real.exp 1 * β * (t : ℝ) = (t : ℝ) / (4 * (t : ℝ) ^ k) := by
      dsimp only [β]; field_simp [ne_of_gt he_pos]
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3βtk : 3 * β * (t : ℝ) ^ k ≤ 1 / 2 := by
    have heq : 3 * β * (t : ℝ) ^ k = 3 / (4 * Real.exp 1) := by
      dsimp only [β]; field_simp [ne_of_gt he_pos]
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsmall : Real.exp 1 * β * (t : ℝ) < 1 := by linarith
  let N1 : Nat := ⌈(4 * (t : ℝ) ^ 2 / (Real.exp 1 * β) + 16 / β)⌉₊ + 1
  let N2 : Nat := ⌈(310 * (t : ℝ)) / β ^ 2⌉₊ + 1
  let N3 : Nat := ⌈(2 * Real.logb 2 (t : ℝ) + 10) / (Real.exp 1 * β ^ 2)⌉₊ + 1
  let n₀ : Nat := max (max N1 N2) N3
  refine ⟨n₀, fun n p s hn hp A hest => ?_⟩
  have hn1 : N1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : N3 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by omega : 1 ≤ N1) hn1
    exact_mod_cast (show 0 < n by omega)
  have hβn_ge16 : 16 < β * (n : ℝ) := by
    have h1 := Nat.le_ceil (4 * (t : ℝ) ^ 2 / (Real.exp 1 * β) + 16 / β)
    have h2 : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    dsimp only [N1] at h2; push_cast at h2
    have hgt : 16 / β < (n : ℝ) := by linarith [show 0 ≤ 4 * (t : ℝ) ^ 2 / (Real.exp 1 * β) by positivity]
    linarith [(div_lt_iff₀ hβ_pos).mp hgt]
  have hβn1 : 1 ≤ β * (n : ℝ) := by linarith
  have h310t : 310 * (t : ℝ) < β ^ 2 * (n : ℝ) := by
    have ha := Nat.le_ceil ((310 * (t : ℝ)) / β ^ 2)
    have hb : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    dsimp only [N2] at hb; push_cast at hb
    linarith [(div_lt_iff₀ (by positivity : 0 < β ^ 2)).mp (show 310 * (t : ℝ) / β ^ 2 < (n : ℝ) by linarith)]
  have h310_ge : 310 ≤ β ^ 2 * (t : ℝ) * (n : ℝ) := by
    have hm1 := mul_le_mul_of_nonneg_left (le_of_lt h310t) (le_of_lt ht_pos)
    have hrew : (t : ℝ) * (β ^ 2 * (n : ℝ)) = β ^ 2 * (t : ℝ) * (n : ℝ) := by ring
    have htsq1 : (1 : ℝ) ≤ (t : ℝ) * (t : ℝ) := by
      have := mul_le_mul ht11r ht11r (by norm_num) (by linarith); linarith
    have hm2 := mul_le_mul_of_nonneg_left htsq1 (by norm_num : (0 : ℝ) ≤ 310)
    have hrew2 : (t : ℝ) * (310 * (t : ℝ)) = 310 * ((t : ℝ) * (t : ℝ)) := by ring
    linarith
  let sC : Nat := ⌈β * (n : ℝ)⌉₊
  have hs_ge : β * (n : ℝ) ≤ (sC : ℝ) := Nat.le_ceil _
  have hs_lt : (sC : ℝ) < β * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hβ_lt_quarter : β < 1 / 4 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left htk_ge_t (by positivity : 0 ≤ Real.exp 1)
    have hm2 := mul_le_mul_of_nonneg_left ht11r (by positivity : 0 ≤ Real.exp 1)
    linarith
  have hs_le_n : sC ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hβ_lt_quarter) (le_of_lt hnpos)
    have hn4 : (4 : ℝ) < (n : ℝ) := by
      have := mul_lt_mul_of_pos_right hβ_lt_quarter hnpos; linarith
    exact_mod_cast (show (sC : ℝ) ≤ (n : ℝ) by linarith)
  have hr_le_s : 2 * ⌈Real.exp 1 * β * (sC : ℝ)⌉₊ ≤ sC := by
    have heβ_le : Real.exp 1 * β ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (t : ℝ) by linarith)
        (by positivity : 0 ≤ Real.exp 1 * β)
      linarith
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp 1 * β * (sC : ℝ))
    have h2 := mul_le_mul_of_nonneg_right heβ_le (Nat.cast_nonneg (α := ℝ) sC)
    exact_mod_cast (show (2 * ⌈Real.exp 1 * β * (sC : ℝ)⌉₊ : ℝ) ≤ (sC : ℝ) by linarith)
  have h_slack : ((t * (t - 1) : Nat) : ℝ) * (⌈Real.exp 1 * β * (sC : ℝ)⌉₊ : ℝ) ≤
      (t : ℝ) ^ 2 * Real.exp 1 * β * (sC : ℝ) := by
    have hge_t : (t : ℝ) ≤ Real.exp 1 * β * (sC : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ Real.exp 1 * β)
      have hrew : Real.exp 1 * (β ^ 2 * (n : ℝ)) = Real.exp 1 * β * (β * (n : ℝ)) := by ring
      have he310 := mul_lt_mul_of_pos_left h310t he_pos
      have hm2 := mul_le_mul_of_nonneg_right (le_of_lt he_gt2) (show 0 ≤ 310 * (t : ℝ) by positivity)
      linarith
    have hceil_le : (⌈Real.exp 1 * β * (sC : ℝ)⌉₊ : ℝ) ≤ Real.exp 1 * β * (sC : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_left hceil_le
      (show 0 ≤ (t : ℝ) * ((t : ℝ) - 1) from mul_nonneg (le_of_lt ht_pos) (by linarith))
    have hsub := mul_le_mul_of_nonneg_left hge_t (le_of_lt ht_pos)
    have hexp1 : (t : ℝ) * ((t : ℝ) - 1) * (Real.exp 1 * β * (sC : ℝ) + 1) =
        (t : ℝ) ^ 2 * Real.exp 1 * β * (sC : ℝ) +
          ((t : ℝ) * (t : ℝ) - (t : ℝ) * (Real.exp 1 * β * (sC : ℝ))) - (t : ℝ) := by ring
    linarith
  let γ : ℝ := β * (t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ))
  have hgap : α * (2 * β * (t : ℝ) * (n : ℝ)) < (sC : ℝ) * (t : ℝ) ^ k := by
    have hpow_eq : (t : ℝ) ^ k = (t : ℝ) * (t : ℝ) ^ (k - 1) := by
      calc (t : ℝ) ^ k = (t : ℝ) ^ (1 + (k - 1)) := by congr 1; ring
        _ = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (k - 1) := Real.rpow_add ht_pos _ _
        _ = (t : ℝ) * (t : ℝ) ^ (k - 1) := by rw [Real.rpow_one]
    have h1 : α * (2 * β * (t : ℝ) * (n : ℝ)) < β * (n : ℝ) * (t : ℝ) ^ k := by
      rw [hpow_eq]
      have hmul := mul_lt_mul_of_pos_left ht_pow (show 0 < β * (t : ℝ) * (n : ℝ) by positivity)
      have hpos_a : 0 < α * (β * (t : ℝ) * (n : ℝ)) := by positivity
      have hrew1 : β * (t : ℝ) * (n : ℝ) * (4 * α) = 4 * (α * (β * (t : ℝ) * (n : ℝ))) := by ring
      have hrew2 : α * (2 * β * (t : ℝ) * (n : ℝ)) = 2 * (α * (β * (t : ℝ) * (n : ℝ))) := by ring
      have hrew3 : β * (t : ℝ) * (n : ℝ) * (t : ℝ) ^ (k - 1) = β * (n : ℝ) * ((t : ℝ) * (t : ℝ) ^ (k - 1)) := by ring
      linarith
    have h2 : β * (n : ℝ) * (t : ℝ) ^ k ≤ (sC : ℝ) * (t : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hs_ge (Real.rpow_nonneg (le_of_lt ht_pos) k)
    linarith
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_hi
    ht2 hp (fun _ S => setToStream S) A (fun _ => True) (streamFk n k)
    hest (by positivity) hgap (eqSprdRealFn n t β γ) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqSprdRealFn eqSprdFn at hx
      split_ifs at hx with h1 h2 <;> try simp at hx
      rw [streamFk_concat_eq_sets (by omega) x h1.2, h1.1 ⟨0, by omega⟩])
    (fun x hx => by
      unfold eqSprdRealFn eqSprdFn at hx
      split_ifs at hx with h1 h2 <;> try simp at hx
      exact thm_4_2_no_case_bound hk ht11 hβ_pos heβt_le h3βtk hβn_ge16 h310_ge x h2.1 h2.2)
  have hlb := thm_3_4_eqSprd_small_t_lb n t (2 * p * s) β ht2 hβ_pos hβn1 hsmall
    hs_le_n hr_le_s h_slack D hcomp hB
  have habs : 2 * Real.logb 2 (t : ℝ) + 9 < Real.exp 1 * β ^ 2 * (n : ℝ) := by
    have ha := Nat.le_ceil ((2 * Real.logb 2 (t : ℝ) + 10) / (Real.exp 1 * β ^ 2))
    have hb : (N3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    dsimp only [N3] at hb; push_cast at hb
    have := (div_lt_iff₀ (by positivity : 0 < Real.exp 1 * β ^ 2)).mp
      (show (2 * Real.logb 2 (t : ℝ) + 10) / (Real.exp 1 * β ^ 2) < (n : ℝ) by linarith)
    linarith
  have h2ps : Real.exp 1 * β ^ 2 * (n : ℝ) ≤ ((2 * p * s : Nat) : ℝ) := by linarith
  have ht_ub : (t : ℝ) ≤ 14 * (4 * α) ^ (1 / (k - 1)) := by
    have h4_ge1 : (1 : ℝ) ≤ (4 * α) ^ (1 / (k - 1)) := Real.one_le_rpow (by linarith) (by positivity)
    have hcl := Nat.ceil_lt_add_one (by linarith : 0 ≤ (4 * α) ^ (1 / (k - 1)))
    dsimp only [t]
    rcases le_total 11 (⌈(4 * α) ^ (1 / (k - 1))⌉₊ + 1) with hle | hge
    · rw [max_eq_right hle]; push_cast; linarith
    · rw [max_eq_left hge]; push_cast; linarith
  have ht2k : ((t : ℝ) ^ k) ^ 2 ≤ K * (4 : ℝ) ^ (2 * k / (k - 1)) * α ^ (2 * k / (k - 1)) := by
    have hpow := Real.rpow_le_rpow (le_of_lt ht_pos) ht_ub (show 0 ≤ 2 * k by linarith)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) (le_of_lt hαpos)] at hpow
    have hlhs : ((t : ℝ) ^ k) ^ 2 = (t : ℝ) ^ (2 * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos), Nat.cast_ofNat]; congr 1; ring
    have hexp : 1 / (k - 1) * (2 * k) = 2 * k / (k - 1) := by ring
    rw [← hlhs, hexp] at hpow; dsimp only [K]; linarith
  have heβsq : Real.exp 1 * β ^ 2 = 1 / (16 * Real.exp 1 * ((t : ℝ) ^ k) ^ 2) := by
    dsimp only [β]; field_simp [ne_of_gt he_pos]; ring
  have hlow : 1 / (16 * Real.exp 1 * (K * (4 : ℝ) ^ (2 * k / (k - 1)) * α ^ (2 * k / (k - 1)))) ≤
      Real.exp 1 * β ^ 2 := by
    rw [heβsq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht2k (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt hnpos)
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  have hc_le : 2 * (c * (n : ℝ) / α ^ (2 * k / (k - 1))) ≤
      1 / (16 * Real.exp 1 * (K * (4 : ℝ) ^ (2 * k / (k - 1)) * α ^ (2 * k / (k - 1)))) * (n : ℝ) := by
    have heq1 : 1 / (16 * Real.exp 1 * (K * (4 : ℝ) ^ (2 * k / (k - 1)) * α ^ (2 * k / (k - 1)))) * (n : ℝ) =
        (1 / (16 * Real.exp 1 * K * (4 : ℝ) ^ (2 * k / (k - 1)))) * (n : ℝ) / α ^ (2 * k / (k - 1)) := by ring
    have heq2 : 2 * (c * (n : ℝ) / α ^ (2 * k / (k - 1))) =
        (1 / (32 * Real.exp 1 * K * (4 : ℝ) ^ (2 * k / (k - 1)))) * (n : ℝ) / α ^ (2 * k / (k - 1)) := by
      dsimp only [c]; ring
    rw [heq1, heq2]
    have hcoeff : 1 / (32 * Real.exp 1 * K * (4 : ℝ) ^ (2 * k / (k - 1))) ≤
        1 / (16 * Real.exp 1 * K * (4 : ℝ) ^ (2 * k / (k - 1))) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [show 0 < Real.exp 1 * K * (4 : ℝ) ^ (2 * k / (k - 1)) by positivity])
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hnpos)) (by positivity)
  linarith

/-! ## Section 3: Probabilistic-Separating Lower Bounds (`Theorems 4.6, 4.7, 4.8`) -/

-- Helper: `Fintype.card (Fin N → Bool) = 2 ^ N`, giving an equiv `Fin (2 ^ N) ≃ (Fin N → Bool)`.
private noncomputable def finTwoPowEquivBits (N : Nat) : Fin (2 ^ N) ≃ (Fin N → Bool) :=
  ((Fintype.equivFin (Fin N → Bool)).trans (finCongr (by simp))).symm

-- Helper: `2 log₂ n ≤ c * n` whenever `(4 / (c * ln 2)) ^ 2 < n`.
private lemma two_logb_le_of_sqrt_bound {n : Nat} {c : ℝ} (hnpos : (0 : ℝ) < (n : ℝ)) (hc : 0 < c)
    (hsq : (4 / (c * Real.log 2)) ^ 2 < (n : ℝ)) :
    2 * Real.logb 2 (n : ℝ) ≤ c * (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hln : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_sqrt (le_of_lt hnpos)]; ring
    linarith
  have hlog2n : 2 * Real.logb 2 (n : ℝ) ≤ (4 / Real.log 2) * Real.sqrt (n : ℝ) := by
    rw [Real.logb]
    have h1 := div_le_div_of_nonneg_right hln (le_of_lt hlog2_pos)
    have h2 : 2 * (2 * Real.sqrt (n : ℝ) / Real.log 2) = (4 / Real.log 2) * Real.sqrt (n : ℝ) := by ring
    linarith
  have hrt : 4 / (c * Real.log 2) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / (c * Real.log 2))]
    exact Real.sqrt_le_sqrt (le_of_lt hsq)
  have hmul := mul_le_mul_of_nonneg_right hrt (le_of_lt hsqrt_pos)
  rw [Real.mul_self_sqrt (le_of_lt hnpos)] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hc)
  have hcancel : c * (4 / (c * Real.log 2) * Real.sqrt (n : ℝ)) =
      (4 / Real.log 2) * Real.sqrt (n : ℝ) := by
    field_simp [ne_of_gt hc, ne_of_gt hlog2_pos]
  linarith

-- Helper: final algebraic scaling step for `Theorem 4.6` (isolated to keep heartbeats low).
private lemma thm_4_6_final_scaling {k α c₁ Bk Lfac q : ℝ}
    (hαpos : 0 < α) (hc₁ : 0 < c₁) (hBk_pos : 0 < Bk) (hLfac : 0 < Lfac)
    (hLLα_pos : 0 < Real.logb 2 (Real.logb 2 α))
    (hq : q = (Bk * α) ^ (-(1 / (k - 1))))
    (hLq_pos : 0 < Real.logb 2 (Real.logb 2 (1 / q)))
    (hLq_le : Real.logb 2 (Real.logb 2 (1 / q)) ≤ Lfac * Real.logb 2 (Real.logb 2 α))
    {n p s : Nat} (hnpos : (0 : ℝ) < (n : ℝ))
    (h2ps : min (c₁ / 2) (1 / 16) * q ^ k / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 * (n : ℝ) / 4 ≤
      ((2 * p * s : Nat) : ℝ)) :
    min (c₁ / (16 * Bk ^ (k / (k - 1)) * Lfac ^ 2)) (1 / (128 * Bk ^ (k / (k - 1)) * Lfac ^ 2)) *
      (n : ℝ) / (α ^ (k / (k - 1)) * (Real.logb 2 (Real.logb 2 α)) ^ 2) ≤ (p * s : ℝ) := by
  let c := min (c₁ / (16 * Bk ^ (k / (k - 1)) * Lfac ^ 2)) (1 / (128 * Bk ^ (k / (k - 1)) * Lfac ^ 2))
  have hBkp : 0 < Bk ^ (k / (k - 1)) := Real.rpow_pos_of_pos hBk_pos _
  have hαp : 0 < α ^ (k / (k - 1)) := Real.rpow_pos_of_pos hαpos _
  have hqk_eq : q ^ k = 1 / (Bk ^ (k / (k - 1)) * α ^ (k / (k - 1))) := by
    rw [hq, ← Real.rpow_mul (by positivity), neg_mul, show 1 / (k - 1) * k = k / (k - 1) by ring,
      Real.rpow_neg (by positivity), Real.mul_rpow (le_of_lt hBk_pos) (le_of_lt hαpos), ← one_div]
  have hLsq_le : (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 ≤
      Lfac ^ 2 * (Real.logb 2 (Real.logb 2 α)) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (le_of_lt hLq_pos) hLq_le 2
  have hmin_ge : 8 * c * (Bk ^ (k / (k - 1)) * Lfac ^ 2) ≤ min (c₁ / 2) (1 / 16) := by
    rw [le_min_iff]
    constructor
    · have hm := mul_le_mul_of_nonneg_right (min_le_left _ _ : c ≤ c₁ / (16 * Bk ^ (k / (k - 1)) * Lfac ^ 2))
        (show 0 ≤ 8 * (Bk ^ (k / (k - 1)) * Lfac ^ 2) by positivity)
      have hcan : c₁ / (16 * Bk ^ (k / (k - 1)) * Lfac ^ 2) * (8 * (Bk ^ (k / (k - 1)) * Lfac ^ 2)) = c₁ / 2 := by
        field_simp [ne_of_gt hBkp, ne_of_gt hLfac]; ring
      linarith
    · have hm := mul_le_mul_of_nonneg_right (min_le_right _ _ : c ≤ 1 / (128 * Bk ^ (k / (k - 1)) * Lfac ^ 2))
        (show 0 ≤ 8 * (Bk ^ (k / (k - 1)) * Lfac ^ 2) by positivity)
      have hcan : 1 / (128 * Bk ^ (k / (k - 1)) * Lfac ^ 2) * (8 * (Bk ^ (k / (k - 1)) * Lfac ^ 2)) = 1 / 16 := by
        field_simp [ne_of_gt hBkp, ne_of_gt hLfac]; ring
      linarith
  have hdiv := div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right hmin_ge (show 0 ≤ 1 / (Bk ^ (k / (k - 1)) * α ^ (k / (k - 1))) by positivity))
    (show 0 < (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 by positivity) hLsq_le
  have hlhs : 8 * c * (Bk ^ (k / (k - 1)) * Lfac ^ 2) *
      (1 / (Bk ^ (k / (k - 1)) * α ^ (k / (k - 1)))) /
      (Lfac ^ 2 * (Real.logb 2 (Real.logb 2 α)) ^ 2) =
      8 * c / (α ^ (k / (k - 1)) * (Real.logb 2 (Real.logb 2 α)) ^ 2) := by
    field_simp [ne_of_gt hBkp, ne_of_gt hLfac, ne_of_gt hαp, ne_of_gt hLLα_pos]
  rw [hqk_eq] at h2ps
  have hγq_ge : 8 * c / (α ^ (k / (k - 1)) * (Real.logb 2 (Real.logb 2 α)) ^ 2) ≤
      min (c₁ / 2) (1 / 16) * (1 / (Bk ^ (k / (k - 1)) * α ^ (k / (k - 1)))) /
        (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 := by linarith
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  have hmul := mul_le_mul_of_nonneg_right hγq_ge (le_of_lt hnpos)
  have hrew : 8 * c / (α ^ (k / (k - 1)) * (Real.logb 2 (Real.logb 2 α)) ^ 2) * (n : ℝ) =
      8 * (c * (n : ℝ) / (α ^ (k / (k - 1)) * (Real.logb 2 (Real.logb 2 α)) ^ 2)) := by ring
  linarith

/-- **`CK16 Theorem 4.6` (Improved Higher-Moment Lower Bound `k > 1`):**
For every `k > 1`, there exists `c > 0` such that for every `α ≥ 4`, there exists `n₀` such that
for all `n ≥ n₀` and every deterministic `p`-pass `s`-space (`p ≥ 1`) `α`-estimator for `F_k`:
`c * n / (α^{k / (k - 1)} * (log₂ log₂ α)^2) ≤ p * s`.
Uses `thm_6_1_power_sum_upper_tail` (`[CK16-E1]`), random `F_k`-separating matrix existence,
`t = max n (max 2 t₀)` (Cold-P2 `t₀` guard), and `thm_3_2_eqDist_lb`. -/
theorem thm_4_6_fk_gt1_lb {k : ℝ} (hk : 1 < k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : ℝ, 4 ≤ α →
        ∃ n₀ : Nat, ∀ (n p s : Nat), n₀ ≤ n → 1 ≤ p →
          ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
            IsAlphaEstimator A (streamFk n k) α →
            c * (n : ℝ) / (α ^ (k / (k - 1)) * (Real.logb 2 (Real.logb 2 α)) ^ 2) ≤ (p * s : ℝ) := by
  obtain ⟨b, c₁, hb_pos, hc₁_pos, hthm61⟩ := thm_6_1_power_sum_upper_tail k hk
  have hk1_pos : 0 < k - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Set `B_k = max (4 * b) (4 * e^{2(k-1)})` so `q = (B_k * α)^{-1/(k-1)}` satisfies BOTH
  -- `q < 1 / (2 e^2)` AND `1 / (2 b q^{k-1}) = B_k * α / (2 b) ≥ 2 α > α`!
  let Bk : ℝ := max (4 * b) (4 * (2 * Real.exp 1 ^ 2) ^ (k - 1))
  have hBk_pos : 0 < Bk := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Also upper bound `log₂(log₂(1 / q)) ≤ C_log * log₂(log₂ α)` for all `α ≥ 4`.
  -- Note `1 / q = (Bk * α)^{1/(k-1)}`, so `log₂(1/q) = (1/(k-1)) * (log₂ Bk + log₂ α)`.
  -- For `α ≥ 4`, `log₂ α ≥ 2` and `log₂(log₂ α) ≥ 1`, so `log₂(1/q) ≤ M_k * log₂ α` with
  -- `M_k = (|log₂ Bk| + 1) / (k - 1) + 1`, hence `log₂(log₂(1/q)) ≤ (log₂ M_k + 1) * log₂(log₂ α)`!
  let Mk : ℝ := (|Real.logb 2 Bk| + 1) / (k - 1) + 1
  have hMk_ge1 : 1 ≤ Mk := by
    dsimp only [Mk]; linarith [show 0 ≤ (|Real.logb 2 Bk| + 1) / (k - 1) by positivity]
  let Lfac : ℝ := Real.logb 2 Mk + 1
  have hLfac_ge1 : 1 ≤ Lfac := by
    dsimp only [Lfac]; linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hMk_ge1]
  let c : ℝ := min (c₁ / (16 * Bk ^ (k / (k - 1)) * Lfac ^ 2))
    (1 / (128 * Bk ^ (k / (k - 1)) * Lfac ^ 2))
  refine ⟨c, lt_min (by positivity) (by positivity), fun α hα => ?_⟩
  have hαpos : 0 < α := by linarith
  let q : ℝ := (Bk * α) ^ (-(1 / (k - 1)))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hinv_q : 1 / q = (Bk * α) ^ (1 / (k - 1)) := by
    dsimp only [q]; rw [one_div, ← Real.rpow_neg (by positivity), neg_neg]
  have hqk1 : q ^ (k - 1) = 1 / (Bk * α) := by
    dsimp only [q]
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel (ne_of_gt hk1_pos),
      Real.rpow_neg_one, one_div]
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2_gt8 : (8 : ℝ) < 2 * Real.exp 1 ^ 2 := by
    have h4 := mul_lt_mul he_gt2 (le_of_lt he_gt2) (by norm_num) (le_of_lt he_pos)
    linarith [show Real.exp 1 ^ 2 = Real.exp 1 * Real.exp 1 from sq _]
  have hqhi : q < 1 / (2 * Real.exp 1 ^ 2) := by
    have hpow : (2 * Real.exp 1 ^ 2) ^ (k - 1) < Bk * α := by
      have h1 : 4 * (2 * Real.exp 1 ^ 2) ^ (k - 1) ≤ Bk := le_max_right _ _
      have hpos : 0 < (2 * Real.exp 1 ^ 2) ^ (k - 1) := by positivity
      have hm1 := mul_le_mul_of_nonneg_right h1 (le_of_lt hαpos)
      have hm2 := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ α by exact hα)
        (show 0 ≤ 4 * (2 * Real.exp 1 ^ 2) ^ (k - 1) by positivity)
      linarith
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (by positivity : 0 < 1 / (k - 1))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hk1_pos), Real.rpow_one,
      ← hinv_q] at h1
    simpa [one_div, inv_inv] using one_div_lt_one_div_of_lt (by positivity) h1
  have hq_lt1 : q < 1 := lt_trans hqhi ((div_lt_one (by positivity)).mpr (by linarith))
  have hq1 : q ≤ 1 := le_of_lt hq_lt1
  have hlogα_ge2 : (2 : ℝ) ≤ Real.logb 2 α := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hαpos]; norm_num; linarith
  have hLα_ge1 : 1 ≤ Real.logb 2 (Real.logb 2 α) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith), Real.rpow_one]
    exact hlogα_ge2
  have hLq_gt1 : (1 : ℝ) < Real.logb 2 (Real.logb 2 (1 / q)) := by
    have h4lt : (4 : ℝ) < 1 / q := by
      have h2e : 2 * Real.exp 1 ^ 2 < 1 / q := by
        rw [lt_div_iff₀ hq0]
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1 ^ 2)).mp hqhi]
      linarith
    have h2lt : (2 : ℝ) < Real.logb 2 (1 / q) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h22]; exact h4lt
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith), Real.rpow_one]
    exact h2lt
  have hLq_pos : 0 < Real.logb 2 (Real.logb 2 (1 / q)) := by linarith
  have hLq_le : Real.logb 2 (Real.logb 2 (1 / q)) ≤ Lfac * Real.logb 2 (Real.logb 2 α) := by
    have h1 : Real.logb 2 (1 / q) = (1 / (k - 1)) * (Real.logb 2 Bk + Real.logb 2 α) := by
      rw [hinv_q, Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
        Real.logb_mul (ne_of_gt hBk_pos) (ne_of_gt hαpos)]
    have h2 : Real.logb 2 (1 / q) ≤ Mk * Real.logb 2 α := by
      rw [h1]
      have habs_mul : |Real.logb 2 Bk| ≤ |Real.logb 2 Bk| * Real.logb 2 α := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.logb 2 α by linarith) (abs_nonneg (Real.logb 2 Bk))
        linarith
      have hsum : Real.logb 2 Bk + Real.logb 2 α ≤ (|Real.logb 2 Bk| + 1) * Real.logb 2 α := by
        have : (|Real.logb 2 Bk| + 1) * Real.logb 2 α = |Real.logb 2 Bk| * Real.logb 2 α + Real.logb 2 α := by ring
        linarith [le_abs_self (Real.logb 2 Bk)]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (k - 1))
      have hrew : (1 / (k - 1)) * ((|Real.logb 2 Bk| + 1) * Real.logb 2 α) =
          ((|Real.logb 2 Bk| + 1) / (k - 1)) * Real.logb 2 α := by ring
      have h4 : ((|Real.logb 2 Bk| + 1) / (k - 1)) * Real.logb 2 α ≤ Mk * Real.logb 2 α :=
        mul_le_mul_of_nonneg_right (by dsimp only [Mk]; linarith) (by linarith)
      linarith
    have hlogq_pos : 0 < Real.logb 2 (1 / q) := Real.logb_pos (by norm_num) ((one_lt_div hq0).mpr hq_lt1)
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlogq_pos h2
    rw [Real.logb_mul (by positivity) (by linarith)] at h3
    have hM_mul : Real.logb 2 Mk ≤ Real.logb 2 Mk * Real.logb 2 (Real.logb 2 α) := by
      have := mul_le_mul_of_nonneg_left hLα_ge1 (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hMk_ge1)
      linarith
    have hexpL : Lfac * Real.logb 2 (Real.logb 2 α) =
        Real.logb 2 Mk * Real.logb 2 (Real.logb 2 α) + Real.logb 2 (Real.logb 2 α) := by
      dsimp only [Lfac]; ring
    linarith
  obtain ⟨t₀, ht₀⟩ := hthm61 q hq0 hqhi
  let γq : ℝ := min (c₁ / 2) (1 / 16) * q ^ k / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2
  have hγq_pos : 0 < γq := by dsimp only [γq]; positivity
  let N_a : Nat := max 2 t₀
  let N_b : Nat := ⌈8 / γq⌉₊ + 1
  let N_c : Nat := ⌈(4 / ((γq / 4) * Real.log 2)) ^ 2⌉₊ + 1
  let n₀ : Nat := max (max N_a N_b) N_c
  refine ⟨n₀, fun n p s hn hp A hest => ?_⟩
  have hna : N_a ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnb : N_b ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnc : N_c ≤ n := (le_max_right _ _).trans hn
  have hn_ge2 : 2 ≤ n := (le_max_left 2 t₀).trans hna
  have hn_ge_t0 : t₀ ≤ n := (le_max_right 2 t₀).trans hna
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : Nat := n
  let N : Nat := ⌊γq * (n : ℝ)⌋₊
  have hγn_ge8 : 8 < γq * (n : ℝ) := by
    have h1 := Nat.le_ceil (8 / γq)
    have h2 : (N_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnb
    dsimp only [N_b] at h2; push_cast at h2
    linarith [(div_lt_iff₀ hγq_pos).mp (show 8 / γq < (n : ℝ) by linarith)]
  have hN_le : (N : ℝ) ≤ γq * (n : ℝ) := Nat.floor_le (by positivity)
  have hN_ge : γq * (n : ℝ) / 2 ≤ (N : ℝ) := by linarith [Nat.sub_one_lt_floor (γq * (n : ℝ))]
  let M : Nat := 2 ^ N
  have hP₁ : probEvent (prodBernProb q) (fun v : Fin n → Bool => (hamming v : ℝ) < q * (n : ℝ) / 2) ≤
      Real.exp (-(q * (n : ℝ) / 8)) := by
    have h1 := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) hq1)
      (P := fun v : Fin n → Bool => (hamming v : ℝ) < q * (n : ℝ) / 2)
      (Q := fun v : Fin n → Bool => (hamming v : ℝ) ≤ (1 - 1 / 2) * q * (n : ℝ)) (fun _ h => by linarith)
    have h2 := chernoff_lower_tail (t := n) hq0 hq1 (δ := 1 / 2) (by norm_num) (by norm_num)
    have hexp : -(1 / 2 : ℝ) ^ 2 * q * (n : ℝ) / 2 = -(q * (n : ℝ) / 8) := by ring
    rw [hexp] at h2; exact h1.trans h2
  have hP₂ : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool => b * q ^ k * (t : ℝ) ^ k * (n : ℝ) < binPowerSum k ω) ≤
      Real.exp (-(c₁ * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2)) := by
    have hrew : -c₁ * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 =
        -(c₁ * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2) := by ring
    rw [← hrew]; exact ht₀ n t (by omega) hn_ge_t0
  have ha₁ : ((N + 1 : Nat) : ℝ) * Real.log 2 < q * (n : ℝ) / 8 := by
    have hγ_le_q : γq ≤ q / 16 := by
      have hqk_le_q : q ^ k ≤ q := by
        calc q ^ k ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (le_of_lt hk)
          _ = q := Real.rpow_one q
      dsimp only [γq]
      have h1 : min (c₁ / 2) (1 / 16) * q ^ k ≤ (1 / 16) * q :=
        mul_le_mul (min_le_right _ _) hqk_le_q (by positivity) (by norm_num)
      have h2 := div_le_self (by positivity : 0 ≤ min (c₁ / 2) (1 / 16) * q ^ k)
        (show (1 : ℝ) ≤ (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 by nlinarith)
      linarith
    have hln2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hln2_lt) (Nat.cast_nonneg (α := ℝ) (N + 1))
    have h2 : (9 / 8) * (γq * (n : ℝ)) ≤ (9 / 8) * (q / 16 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ_le_q (le_of_lt hnpos)) (by norm_num)
    push_cast at h1 ⊢; nlinarith [mul_pos hq0 hnpos]
  have ha₂ : ((N * t + 1 : Nat) : ℝ) * Real.log 2 <
      c₁ * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 := by
    have hln2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hγ_le_c : γq ≤ (c₁ / 2) * q ^ k / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        (by positivity)
    have h1 : (N : ℝ) * (t : ℝ) ≤ γq * (n : ℝ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hN_le (Nat.cast_nonneg t)
    have h16 : (8 : ℝ) < γq * (n : ℝ) * (t : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
      have := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ γq * (n : ℝ) by positivity)
      linarith
    have hNt1 : ((N * t + 1 : Nat) : ℝ) ≤ (9 / 8) * (γq * (n : ℝ) * (t : ℝ)) := by
      push_cast; linarith
    have h2 : γq * (n : ℝ) * (t : ℝ) ≤
        (c₁ / 2) * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hγ_le_c (by positivity : 0 ≤ (n : ℝ) * (t : ℝ))
      have hrew : (c₁ / 2) * q ^ k / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 * ((n : ℝ) * (t : ℝ)) =
          (c₁ / 2) * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 := by ring
      linarith
    set R := c₁ * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2
    have hRpos : 0 < R := by dsimp only [R]; positivity
    have hhalf : (c₁ / 2) * q ^ k * (t : ℝ) * (n : ℝ) /
        (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 = R / 2 := by dsimp only [R]; ring
    have hmul := mul_lt_mul_of_pos_left hln2_lt (by positivity : (0 : ℝ) < ((N * t + 1 : Nat) : ℝ))
    linarith
  obtain ⟨R, hGood1, hGood2⟩ := exists_separating_matrix_of_tails (le_of_lt hq0) hq1 _ _ hP₁ hP₂ ha₁ ha₂
  push Not at hGood1 hGood2
  let Rmap : (Fin N → Bool) → (Fin n → Bool) := fun v => R ((finTwoPowEquivBits N).symm v)
  have hgap : α * (b * q ^ k * (t : ℝ) ^ k * (n : ℝ)) < q * (t : ℝ) ^ k * (n : ℝ) / 2 := by
    have h4b : 4 * b ≤ Bk := le_max_left _ _
    have h1 : α * (b * q ^ k) = α * b * (q * q ^ (k - 1)) := by
      have hqadd : q ^ k = q * q ^ (k - 1) := by
        calc q ^ k = q ^ (1 + (k - 1)) := by ring_nf
          _ = q ^ (1 : ℝ) * q ^ (k - 1) := Real.rpow_add hq0 _ _
          _ = q * q ^ (k - 1) := by rw [Real.rpow_one]
      rw [hqadd]; ring
    have h2 : α * (b * q ^ k) ≤ q / 4 := by
      rw [h1, hqk1]
      have hrew : α * b * (q * (1 / (Bk * α))) = (b / Bk) * q := by
        field_simp [ne_of_gt hBk_pos, ne_of_gt hαpos]
      rw [hrew]
      have hb_le : b / Bk ≤ 1 / 4 := by rw [div_le_div_iff₀ hBk_pos (by norm_num)]; linarith
      linarith [mul_le_mul_of_nonneg_right hb_le (le_of_lt hq0)]
    have hfac : 0 < (t : ℝ) ^ k * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hfac)
    have hqfac : 0 < q * ((t : ℝ) ^ k * (n : ℝ)) := mul_pos hq0 hfac
    have hrew1 : α * (b * q ^ k * (t : ℝ) ^ k * (n : ℝ)) = (α * (b * q ^ k)) * ((t : ℝ) ^ k * (n : ℝ)) := by ring
    have hrew2 : q * (t : ℝ) ^ k * (n : ℝ) / 2 = (q / 2) * ((t : ℝ) ^ k * (n : ℝ)) := by ring
    linarith
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_hi
    hn_ge2 hp (fun _ v => boolVecToStream (Rmap v)) A (fun _ => True) (streamFk n k)
    hest (by positivity) hgap (eqDistFn N t) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqDistFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      have hsets : concatStream (fun _ v => boolVecToStream (Rmap v)) x =
          concatStream (fun _ S => setToStream S)
            (fun i => Finset.univ.filter fun j : Fin n => Rmap (x i) j = true) := rfl
      rw [hsets, streamFk_concat_eq_sets (by omega) _ (fun i j => by rw [h1 i j])]
      have hcard : (Finset.univ.filter fun j : Fin n => Rmap (x ⟨0, by omega⟩) j = true).card =
          hamming (Rmap (x ⟨0, by omega⟩)) := rfl
      rw [hcard]
      have hge := hGood1 ((finTwoPowEquivBits N).symm (x ⟨0, by omega⟩))
      linarith [mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg (Nat.cast_nonneg t) k)])
    (fun x hx => by
      unfold eqDistFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      let idx : Fin t → Fin M := fun i => (finTwoPowEquivBits N).symm (x i)
      have hinj : Function.Injective idx := fun i j hij => by
        by_contra hne; exact h2 i j hne ((finTwoPowEquivBits N).symm.injective hij)
      have heq : streamFk n k (concatStream (fun _ v => boolVecToStream (Rmap v)) x) =
          binPowerSum k (fun j i => R (idx i) j) := by
        unfold streamFk binPowerSum; congr 1; funext j
        exact streamFreq_concat_boolVec (fun i => Rmap (x i)) j
      rw [heq]; exact hGood2 idx hinj)
  have hlb := (thm_3_2_eqDist_lb N t (2 * p * s) hn_ge2 D hcomp hB).2
  have hlogn_le : 2 * Real.logb 2 (n : ℝ) ≤ (γq / 4) * (n : ℝ) := by
    apply two_logb_le_of_sqrt_bound hnpos (by positivity)
    have ha := Nat.le_ceil ((4 / ((γq / 4) * Real.log 2)) ^ 2)
    have hb : (N_c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnc
    dsimp only [N_c] at hb; push_cast at hb; linarith
  have h2ps : γq * (n : ℝ) / 4 ≤ ((2 * p * s : Nat) : ℝ) := by linarith
  exact thm_4_6_final_scaling hαpos hc₁_pos hBk_pos (by linarith) (by linarith) rfl hLq_pos hLq_le hnpos h2ps

/-- **`CK16 Theorem 4.7` (Improved Lower-Moment Lower Bound `k ∈ [0, 1)`):**
For every `k ∈ [0, 1)`, there exists `c > 0` such that for every `α ≥ 1`, there exists `n₀` such
that for all `n ≥ n₀` and every deterministic `p`-pass `s`-space (`p ≥ 1`) `α`-estimator for `F_k`:
`c * n / α^{1 / (1 - k)} ≤ p * s`.
Uses `lem_6_3_power_sum_lower_tail` and random `F_k`-separating matrix existence with `thm_3_2_eqDist_lb`. -/
theorem thm_4_7_fk_lt1_lb {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : ℝ, 1 ≤ α →
        ∃ n₀ : Nat, ∀ (n p s : Nat), n₀ ≤ n → 1 ≤ p →
          ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
            IsAlphaEstimator A (streamFk n k) α →
            c * (n : ℝ) / α ^ (1 / (1 - k)) ≤ (p * s : ℝ) := by
  have h1k_pos : 0 < 1 - k := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Bk : ℝ := (2 : ℝ) ^ (k + 3)
  have hBk_gt1 : 1 < Bk := by
    dsimp only [Bk]
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ (k + 3) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hBk_pos : 0 < Bk := by linarith
  let c : ℝ := 1 / (512 * Bk ^ (1 / (1 - k)))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun α hα => ?_⟩
  have hαpos : 0 < α := by linarith
  let q : ℝ := (Bk * α) ^ (-(1 / (1 - k)))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hq1 : q < 1 := by
    dsimp only [q]
    have hgt1 : 1 < Bk * α := by nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by linarith [show 0 < 1 / (1 - k) by positivity])
  have hq1k : q ^ (1 - k) = 1 / (Bk * α) := by
    dsimp only [q]
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel (ne_of_gt h1k_pos),
      Real.rpow_neg_one, one_div]
  let N_a : Nat := max 2 (⌈32 / q⌉₊ + 1)
  let N_b : Nat := ⌈512 / q⌉₊ + 1
  let N_c : Nat := ⌈(4 / ((q / 256) * Real.log 2)) ^ 2⌉₊ + 1
  let n₀ : Nat := max (max N_a N_b) N_c
  refine ⟨n₀, fun n p s hn hp A hest => ?_⟩
  have hna : N_a ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnb : N_b ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnc : N_c ≤ n := (le_max_right _ _).trans hn
  have hn_ge2 : 2 ≤ n := (le_max_left 2 _).trans hna
  have ht_ge32 : 32 / q ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (32 / q)
    have h2 : (⌈32 / q⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_right 2 _).trans hna
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : Nat := n
  let N : Nat := ⌊q * (n : ℝ) / 64⌋₊
  have hqn_ge512 : 512 < q * (n : ℝ) := by
    have h1 := Nat.le_ceil (512 / q)
    have h2 : (N_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnb
    dsimp only [N_b] at h2; push_cast at h2
    linarith [(div_lt_iff₀ hq0).mp (show 512 / q < (n : ℝ) by linarith)]
  have hN_le : (N : ℝ) ≤ q * (n : ℝ) / 64 := Nat.floor_le (by positivity)
  have hN_ge : q * (n : ℝ) / 128 ≤ (N : ℝ) := by linarith [Nat.sub_one_lt_floor (q * (n : ℝ) / 64)]
  let M : Nat := 2 ^ N
  have hP₁ : probEvent (prodBernProb q) (fun v : Fin n → Bool => 2 * q * (n : ℝ) < (hamming v : ℝ)) ≤
      Real.exp (-(q * (n : ℝ) / 3)) := by
    have h1 := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
      (P := fun v : Fin n → Bool => 2 * q * (n : ℝ) < (hamming v : ℝ))
      (Q := fun v : Fin n → Bool => (1 + 1) * q * (n : ℝ) ≤ (hamming v : ℝ)) (fun _ h => by linarith)
    have h2 := chernoff_upper_tail (t := n) hq0 (le_of_lt hq1) (δ := 1) (by norm_num) le_rfl
    have hexp : -(1 : ℝ) ^ 2 * q * (n : ℝ) / 3 = -(q * (n : ℝ) / 3) := by ring
    rw [hexp] at h2; exact h1.trans h2
  have hP₂ : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool => binPowerSum k ω < q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
      Real.exp (-(q * (t : ℝ) * (n : ℝ) / 32)) := by
    have hrew : -q * (t : ℝ) * (n : ℝ) / 32 = -(q * (t : ℝ) * (n : ℝ) / 32) := by ring
    rw [← hrew]; exact lem_6_3_power_sum_lower_tail hk0 hq0 hq1 ht_ge32
  have ha₁ : ((N + 1 : Nat) : ℝ) * Real.log 2 < q * (n : ℝ) / 3 := by
    have hln2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hln2_lt) (Nat.cast_nonneg (α := ℝ) (N + 1))
    push_cast at h1 ⊢; linarith
  have ha₂ : ((N * t + 1 : Nat) : ℝ) * Real.log 2 < q * (t : ℝ) * (n : ℝ) / 32 := by
    have hln2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hln2_lt) (Nat.cast_nonneg (α := ℝ) (N * t + 1))
    have h2 := mul_le_mul_of_nonneg_right hN_le (Nat.cast_nonneg t)
    have ht2r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hn_ge2
    push_cast at h1 ⊢; nlinarith
  obtain ⟨R, hGood1, hGood2⟩ := exists_separating_matrix_of_tails (le_of_lt hq0) (le_of_lt hq1)
    _ _ hP₁ hP₂ ha₁ ha₂
  push Not at hGood1 hGood2
  let Rmap : (Fin N → Bool) → (Fin n → Bool) := fun v => R ((finTwoPowEquivBits N).symm v)
  have hgap : α * (2 * q * (t : ℝ) ^ k * (n : ℝ)) <
      q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1) := by
    have hq_split : q = q ^ k * q ^ (1 - k) := by
      calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ = q ^ (k + (1 - k)) := by ring_nf
        _ = q ^ k * q ^ (1 - k) := Real.rpow_add hq0 _ _
    have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (k + 1) * 2 = Bk := by
      dsimp only [Bk]
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (k + 1) * 2 = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (k + 1) := by
        norm_num; ring
      rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hq_lhs : α * (2 * q) = (q ^ k / (2 : ℝ) ^ (k + 1)) / 2 := by
      conv_lhs => rw [hq_split]
      rw [hq1k, ← hpow2]
      field_simp [ne_of_gt hαpos, ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k + 1))]
    have hlhs : α * (2 * q * (t : ℝ) ^ k * (n : ℝ)) =
        (q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1)) / 2 := by
      calc α * (2 * q * (t : ℝ) ^ k * (n : ℝ)) = (α * (2 * q)) * ((t : ℝ) ^ k * (n : ℝ)) := by ring
        _ = (q ^ k / (2 : ℝ) ^ (k + 1)) / 2 * ((t : ℝ) ^ k * (n : ℝ)) := by rw [hq_lhs]
        _ = (q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1)) / 2 := by ring
    linarith [show 0 < q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1) by positivity]
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_lo
    hn_ge2 hp (fun _ v => boolVecToStream (Rmap v)) A (fun _ => True) (streamFk n k)
    hest (by positivity) hgap (eqDistFn N t) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqDistFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      have hsets : concatStream (fun _ v => boolVecToStream (Rmap v)) x =
          concatStream (fun _ S => setToStream S)
            (fun i => Finset.univ.filter fun j : Fin n => Rmap (x i) j = true) := rfl
      rw [hsets, streamFk_concat_eq_sets (by omega) _ (fun i j => by rw [h1 i j])]
      have hcard : (Finset.univ.filter fun j : Fin n => Rmap (x ⟨0, by omega⟩) j = true).card =
          hamming (Rmap (x ⟨0, by omega⟩)) := rfl
      rw [hcard]
      have hle := hGood1 ((finTwoPowEquivBits N).symm (x ⟨0, by omega⟩))
      linarith [mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg t) k)])
    (fun x hx => by
      unfold eqDistFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      let idx : Fin t → Fin M := fun i => (finTwoPowEquivBits N).symm (x i)
      have hinj : Function.Injective idx := fun i j hij => by
        by_contra hne; exact h2 i j hne ((finTwoPowEquivBits N).symm.injective hij)
      have heq : streamFk n k (concatStream (fun _ v => boolVecToStream (Rmap v)) x) =
          binPowerSum k (fun j i => R (idx i) j) := by
        unfold streamFk binPowerSum; congr 1; funext j
        exact streamFreq_concat_boolVec (fun i => Rmap (x i)) j
      rw [heq]; exact hGood2 idx hinj)
  have hlb := (thm_3_2_eqDist_lb N t (2 * p * s) hn_ge2 D hcomp hB).2
  have hlogn_le : 2 * Real.logb 2 (n : ℝ) ≤ (q / 256) * (n : ℝ) := by
    apply two_logb_le_of_sqrt_bound hnpos (by positivity)
    have ha := Nat.le_ceil ((4 / ((q / 256) * Real.log 2)) ^ 2)
    have hb : (N_c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnc
    dsimp only [N_c] at hb; push_cast at hb; linarith
  have h2ps : q * (n : ℝ) / 256 ≤ ((2 * p * s : Nat) : ℝ) := by linarith
  have hq_eq : q = 1 / (Bk ^ (1 / (1 - k)) * α ^ (1 / (1 - k))) := by
    dsimp only [q]
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (le_of_lt hBk_pos) (le_of_lt hαpos), ← one_div]
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  rw [hq_eq] at h2ps
  have hrew : 1 / (Bk ^ (1 / (1 - k)) * α ^ (1 / (1 - k))) * (n : ℝ) / 256 =
      2 * (c * (n : ℝ) / α ^ (1 / (1 - k))) := by
    dsimp only [c]; ring
  linarith

/-- **`CK16 Theorem 4.8` (Deterministic Multi-Pass Lower Bound for Empirical Entropy `ENT`):**
For every `ε > 0`, there exist constants `c_ε, C_ε > 0` and `n₀ ≥ 4` such that for all `n ≥ n₀`
and every `α ≥ 1` with `α ≤ log₂(n) / ((1 + ε) * (log₂(log₂(n)) + C_ε))` (so `n^{1 / ((1+ε)α)}`
dominates `2 log₂ t`), every deterministic `p`-pass `s`-space (`p ≥ 1`) `α`-estimator for `ENT`
satisfies `c_ε * n^{1 / ((1 + ε) α)} ≤ p * s`.
Uses the `(1 ± δ)`-parameterized `lem_6_4_entropy_tail` (`[CK16-E3]`) with `ε / 2` and explicit
`T_ε / q ≤ t` threshold, plus random `ENT`-separating matrix existence with `thm_3_2_eqDist_lb`. -/
theorem thm_4_8_entropy_lb {ε : ℝ} (hε : 0 < ε) :
    ∃ (c C : ℝ) (n₀ : Nat), 0 < c ∧ 0 < C ∧ 4 ≤ n₀ ∧
      ∀ (n : Nat) (α : ℝ), n₀ ≤ n → 1 ≤ α →
        α ≤ Real.logb 2 (n : ℝ) / ((1 + ε) * (Real.logb 2 (Real.logb 2 (n : ℝ)) + C)) →
        ∀ (p s : Nat), 1 ≤ p →
          ∀ A : DetMultiPassStreamAlgo (Fin n) ℝ p s,
            IsAlphaEstimator A (streamEnt n) α →
            c * (n : ℝ) ^ (1 / ((1 + ε) * α)) ≤ (p * s : ℝ) := by
  obtain ⟨c_ent, T_ent, n_ent, hc_ent, hT_ent, hn_ent2, hlem64⟩ :=
    lem_6_4_entropy_tail (ε := ε / 2) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γc : ℝ := min (c_ent / 2) (1 / 12)
  have hγc_pos : 0 < γc := lt_min (by positivity) (by norm_num)
  let c : ℝ := γc / 8
  -- Choose `C > 0` large enough that `2^C ≥ max (16 / γc * (2 + 2 * log₂(T_ent + 3))) (2 * (1 + ε) / ε + 4)`.
  let L_T : ℝ := max 1 (Real.logb 2 (T_ent + 3))
  have hLT_ge1 : 1 ≤ L_T := le_max_left 1 _
  let K_abs : ℝ := max (16 / γc * (2 + 2 * L_T)) (8 / γc + 4)
  have hKabs_ge4 : 4 ≤ K_abs := le_trans (by linarith [show 0 < 8 / γc by positivity]) (le_max_right _ _)
  let C : ℝ := max (Real.logb 2 K_abs + 1) (2 * (1 + ε / 2) / ε + 1)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 : 0 < 2 * (1 + ε / 2) / ε + 1 := by positivity
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  let n₀ : Nat := max 4 n_ent
  refine ⟨c, C, n₀, by positivity, hC_pos, le_max_left 4 _, fun n α hn hα hα_ub p s hp A hest => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 _).trans hn
  have hn_ent : n_ent ≤ n := (le_max_right 4 _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hnpos]
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h4]; exact_mod_cast hn4
  have hloglogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith), Real.rpow_one]
    exact hlogn_ge2
  have hden_pos : 0 < (1 + ε) * (Real.logb 2 (Real.logb 2 (n : ℝ)) + C) := by positivity
  -- From `α ≤ log₂ n / ((1 + ε) * (log₂ log₂ n + C))`, we get
  -- `log₂(n) / ((1 + ε) * α) ≥ log₂(log₂ n) + C`, hence `q * n = n^{1/((1+ε)α)} ≥ 2^C * log₂ n ≥ K_abs * log₂ n`.
  have hexp_ge : Real.logb 2 (Real.logb 2 (n : ℝ)) + C ≤ Real.logb 2 (n : ℝ) / ((1 + ε) * α) := by
    rw [le_div_iff₀ (by positivity : 0 < (1 + ε) * α)]
    have h1 := (le_div_iff₀ hden_pos).mp hα_ub
    linarith
  let q : ℝ := (n : ℝ) ^ (-1 + 1 / ((1 + ε) * α))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hnpos _
  have hq1 : q < 1 := by
    dsimp only [q]
    have hneg : -1 + 1 / ((1 + ε) * α) < 0 := by
      have hgt1 : 1 < (1 + ε) * α := by nlinarith
      have hlt1 : 1 / ((1 + ε) * α) < 1 := (div_lt_one (by positivity)).mpr hgt1
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) hneg
  have hqn_eq : q * (n : ℝ) = (n : ℝ) ^ (1 / ((1 + ε) * α)) := by
    dsimp only [q]
    calc
      (n : ℝ) ^ (-1 + 1 / ((1 + ε) * α)) * (n : ℝ)
          = (n : ℝ) ^ (-1 + 1 / ((1 + ε) * α)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((-1 + 1 / ((1 + ε) * α)) + 1) := (Real.rpow_add hnpos _ _).symm
      _ = (n : ℝ) ^ (1 / ((1 + ε) * α)) := by ring_nf
  have hqn_ge_Klog : K_abs * Real.logb 2 (n : ℝ) ≤ q * (n : ℝ) := by
    have hlog_qn : Real.logb 2 (q * (n : ℝ)) = Real.logb 2 (n : ℝ) / ((1 + ε) * α) := by
      rw [hqn_eq, Real.logb_rpow_eq_mul_logb_of_pos hnpos]; ring
    have hlog_lhs : Real.logb 2 (K_abs * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (q * (n : ℝ)) := by
      rw [Real.logb_mul (by positivity) (by linarith), hlog_qn]
      have hC_ge : Real.logb 2 K_abs ≤ C := le_trans (by linarith) (le_max_left _ _)
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_lhs
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
    exact hpow
  have hqn_ge8 : 8 / γc < q * (n : ℝ) := by
    have h1 : 8 / γc + 4 ≤ K_abs := le_max_right _ _
    have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.logb 2 (n : ℝ) by linarith)
    have hm2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.logb 2 (n : ℝ) by linarith)
      (show 0 ≤ 8 / γc + 4 by positivity)
    linarith
  have hγqn_ge8 : 8 < γc * (q * (n : ℝ)) := by
    have := (div_lt_iff₀ hγc_pos).mp hqn_ge8
    linarith
  -- Choose `t = max n (⌈T_ent / q⌉₊ + 1)` so `t ≥ max 2 (T_ent / q)` AND `t ≤ (T_ent + 3) * n`.
  let t : Nat := max n (⌈T_ent / q⌉₊ + 1)
  have ht_ge2 : 2 ≤ t := le_trans (by omega : 2 ≤ n) (le_max_left n _)
  have ht_ge_Tq : T_ent / q ≤ (t : ℝ) := by
    have h1 := Nat.le_ceil (T_ent / q)
    have h2 : (⌈T_ent / q⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by
      have : ⌈T_ent / q⌉₊ + 1 ≤ t := le_max_right n _
      exact_mod_cast this
    linarith
  have ht_le_Tn : (t : ℝ) ≤ (T_ent + 3) * (n : ℝ) := by
    have hinvq_le : 1 / q ≤ (n : ℝ) := by
      have hm := mul_le_mul hKabs_ge4 hlogn_ge2 (by norm_num) (by linarith)
      rw [div_le_iff₀ hq0]; linarith
    have hTq_le : T_ent / q ≤ T_ent * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinvq_le (le_of_lt hT_ent)
      rw [div_eq_mul_inv]; simpa [one_div] using this
    have hceil_lt : (⌈T_ent / q⌉₊ : ℝ) + 1 ≤ T_ent * (n : ℝ) + 2 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ T_ent / q)]
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have h1 : (n : ℝ) ≤ (T_ent + 3) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ T_ent + 3 by linarith) (le_of_lt hnpos); linarith
    have h2 : (⌈T_ent / q⌉₊ : ℝ) + 1 ≤ (T_ent + 3) * (n : ℝ) := by
      have : (T_ent + 3) * (n : ℝ) = T_ent * (n : ℝ) + 3 * (n : ℝ) := by ring
      linarith
    dsimp only [t]
    rcases le_total n (⌈T_ent / q⌉₊ + 1) with hle | hge
    · rw [max_eq_right hle]; push_cast; exact h2
    · rw [max_eq_left hge]; exact h1
  let N : Nat := ⌊γc * q * (n : ℝ)⌋₊
  have hN_le : (N : ℝ) ≤ γc * q * (n : ℝ) := Nat.floor_le (by positivity)
  have hN_ge : γc * q * (n : ℝ) / 2 ≤ (N : ℝ) := by
    have := Nat.sub_one_lt_floor (γc * q * (n : ℝ)); linarith
  let M : Nat := 2 ^ N
  have hP₁ : probEvent (prodBernProb q) (fun v : Fin n → Bool => 2 * q * (n : ℝ) < (hamming v : ℝ)) ≤
      Real.exp (-(q * (n : ℝ) / 3)) := by
    have h1 := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
      (P := fun v : Fin n → Bool => 2 * q * (n : ℝ) < (hamming v : ℝ))
      (Q := fun v : Fin n → Bool => (1 + 1) * q * (n : ℝ) ≤ (hamming v : ℝ)) (fun _ h => by linarith)
    have h2 := chernoff_upper_tail (t := n) hq0 (le_of_lt hq1) (δ := 1) (by norm_num) le_rfl
    have hexp : -(1 : ℝ) ^ 2 * q * (n : ℝ) / 3 = -(q * (n : ℝ) / 3) := by ring
    rw [hexp] at h2; exact h1.trans h2
  have hP₂ : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        empEntropy (fun j => hamming (ω j)) < Real.logb 2 (n : ℝ) / (1 + ε / 2)) ≤
      Real.exp (-(c_ent * q * (t : ℝ) * (n : ℝ))) := by
    have hrew : -c_ent * q * (t : ℝ) * (n : ℝ) = -(c_ent * q * (t : ℝ) * (n : ℝ)) := by ring
    rw [← hrew]; exact hlem64 q n t hq0 hq1 hn_ent ht_ge_Tq
  have ha₁ : ((N + 1 : Nat) : ℝ) * Real.log 2 < q * (n : ℝ) / 3 := by
    have hln2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hln2_lt) (Nat.cast_nonneg (α := ℝ) (N + 1))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (c_ent / 2) (1 / 12))
      (by positivity : 0 ≤ q * (n : ℝ))
    push_cast at h1 ⊢; linarith
  have ha₂ : ((N * t + 1 : Nat) : ℝ) * Real.log 2 < c_ent * q * (t : ℝ) * (n : ℝ) := by
    have hln2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hγc_le : γc ≤ c_ent / 2 := min_le_left _ _
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have h1 : (N : ℝ) * (t : ℝ) ≤ (γc * q * (n : ℝ)) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hN_le (Nat.cast_nonneg t)
    have h2 : (γc * q * (n : ℝ)) * (t : ℝ) ≤ (c_ent / 2) * q * (t : ℝ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hγc_le (by positivity : 0 ≤ q * (t : ℝ) * (n : ℝ))
      linarith
    have h16 : (8 : ℝ) < (c_ent / 2) * q * (t : ℝ) * (n : ℝ) := by
      have h8c : (8 : ℝ) < (c_ent / 2) * q * (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hγc_le (by positivity : 0 ≤ q * (n : ℝ))]
      have hmt := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (c_ent / 2) * q * (n : ℝ) by positivity)
      have hrew : (c_ent / 2) * q * (n : ℝ) * (t : ℝ) = (c_ent / 2) * q * (t : ℝ) * (n : ℝ) := by ring
      linarith
    have hNt1 : ((N * t + 1 : Nat) : ℝ) ≤ (9 / 8) * ((c_ent / 2) * q * (t : ℝ) * (n : ℝ)) := by
      push_cast; linarith
    have hmul := mul_lt_mul_of_pos_left hln2_lt (by positivity : (0 : ℝ) < ((N * t + 1 : Nat) : ℝ))
    have hpos_rhs : 0 < c_ent * q * (t : ℝ) * (n : ℝ) := by positivity
    linarith
  obtain ⟨R, hGood1, hGood2⟩ := exists_separating_matrix_of_tails (le_of_lt hq0) (le_of_lt hq1)
    _ _ hP₁ hP₂ ha₁ ha₂
  push Not at hGood1 hGood2
  let Rmap : (Fin N → Bool) → (Fin n → Bool) := fun v => R ((finTwoPowEquivBits N).symm v)
  have h2qn_ge2 : (2 : ℝ) ≤ 2 * q * (n : ℝ) := by
    have hm := mul_le_mul hKabs_ge4 hlogn_ge2 (by norm_num) (by linarith); linarith
  have hlog2qn_nn : 0 ≤ Real.logb 2 (2 * q * (n : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have hgap : α * Real.logb 2 (2 * q * (n : ℝ)) < Real.logb 2 (n : ℝ) / (1 + ε / 2) := by
    have hlog_eq : Real.logb 2 (2 * q * (n : ℝ)) = 1 + Real.logb 2 (n : ℝ) / ((1 + ε) * α) := by
      rw [mul_assoc, hqn_eq, Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hnpos]
      ring
    rw [hlog_eq]
    have hC_ge : 2 * (1 + ε / 2) / ε < C := by
      dsimp only [C]; linarith [le_max_right (Real.logb 2 K_abs + 1) (2 * (1 + ε / 2) / ε + 1)]
    have hmul : 2 * (1 + ε / 2) / ε * ((1 + ε) * α) < Real.logb 2 (n : ℝ) :=
      (lt_div_iff₀ (by positivity : 0 < (1 + ε) * α)).mp (by linarith)
    have hdiff : Real.logb 2 (n : ℝ) / (1 + ε / 2) - α * (Real.logb 2 (n : ℝ) / ((1 + ε) * α)) =
        (ε / (2 * (1 + ε / 2) * (1 + ε))) * Real.logb 2 (n : ℝ) := by
      field_simp [ne_of_gt (show 0 < 1 + ε / 2 by linarith), ne_of_gt (show 0 < 1 + ε by linarith),
        ne_of_gt (show 0 < α by linarith)]; ring
    have hstep := mul_lt_mul_of_pos_left hmul (show 0 < ε / (2 * (1 + ε / 2) * (1 + ε)) by positivity)
    have hcancel : ε / (2 * (1 + ε / 2) * (1 + ε)) * (2 * (1 + ε / 2) / ε * ((1 + ε) * α)) = α := by
      field_simp [ne_of_gt hε, ne_of_gt (show 0 < 1 + ε / 2 by linarith),
        ne_of_gt (show 0 < 1 + ε by linarith)]
    have hexpand : α * (1 + Real.logb 2 (n : ℝ) / ((1 + ε) * α)) =
        α + α * (Real.logb 2 (n : ℝ) / ((1 + ε) * α)) := by ring
    linarith
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_lo
    ht_ge2 hp (fun _ v => boolVecToStream (Rmap v)) A (fun _ => True) (streamEnt n)
    hest hlog2qn_nn hgap (eqDistFn N t) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqDistFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      let v := Rmap (x ⟨0, by omega⟩)
      by_cases hv0 : hamming v = 0
      · have hall0 : ∀ j : Fin n,
            streamFreq n (concatStream (fun _ u => boolVecToStream (Rmap u)) x) j = 0 := fun j => by
          change streamFreq n (concatStream (fun _ u => boolVecToStream u) (fun i => Rmap (x i))) j = 0
          rw [streamFreq_concat_boolVec]
          have hvj : v j = false := by
            by_contra hne
            have ht_j : v j = true := by cases h : v j <;> simp_all
            have hpos : 0 < hamming v :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_j⟩⟩
            omega
          unfold hamming; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; dsimp only; rw [h1 i ⟨0, by omega⟩]; change v j ≠ true; simp [hvj]
        have hent0 : streamEnt n (concatStream (fun _ u => boolVecToStream (Rmap u)) x) = 0 := by
          unfold streamEnt empEntropy
          rw [Finset.sum_eq_zero fun j _ => hall0 j]; simp
        rw [hent0]; exact hlog2qn_nn
      · have hvpos : 0 < hamming v := Nat.pos_of_ne_zero hv0
        change streamEnt n (concatStream (fun _ u => boolVecToStream u) (fun i => Rmap (x i))) ≤ _
        rw [streamEnt_concat_eq_boolVec (by omega) (fun i => Rmap (x i))
          (fun i j => by rw [h1 i j]) hvpos]
        exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hvpos)
          (hGood1 ((finTwoPowEquivBits N).symm (x ⟨0, by omega⟩))))
    (fun x hx => by
      unfold eqDistFn at hx; split_ifs at hx with h1 h2 <;> try simp at hx
      let idx : Fin t → Fin M := fun i => (finTwoPowEquivBits N).symm (x i)
      have hinj : Function.Injective idx := fun i j hij => by
        by_contra hne; exact h2 i j hne ((finTwoPowEquivBits N).symm.injective hij)
      have heq : streamEnt n (concatStream (fun _ u => boolVecToStream (Rmap u)) x) =
          empEntropy (fun j => hamming (fun i => R (idx i) j)) := by
        unfold streamEnt; congr 1; funext j
        exact streamFreq_concat_boolVec (fun i => Rmap (x i)) j
      rw [heq]; exact hGood2 idx hinj)
  have hlb := (thm_3_2_eqDist_lb N t (2 * p * s) ht_ge2 D hcomp hB).2
  -- Absorb `2 * log₂ t ≤ γc * q * n / 4`.
  have hlogt_le : 2 * Real.logb 2 (t : ℝ) ≤ γc * q * (n : ℝ) / 4 := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hlogt := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht_pos ht_le_Tn
    rw [Real.logb_mul (by positivity) (ne_of_gt hnpos)] at hlogt
    have h1 : 2 * Real.logb 2 (t : ℝ) ≤ (2 + 2 * L_T) * Real.logb 2 (n : ℝ) := by
      have hLT_ge : Real.logb 2 (T_ent + 3) ≤ L_T := le_max_right _ _
      have hLT_mul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.logb 2 (n : ℝ) by linarith)
        (show 0 ≤ L_T by linarith)
      have hrew : (2 + 2 * L_T) * Real.logb 2 (n : ℝ) =
          2 * Real.logb 2 (n : ℝ) + 2 * (L_T * Real.logb 2 (n : ℝ)) := by ring
      linarith
    have hK1 : 16 / γc * (2 + 2 * L_T) ≤ K_abs := le_max_left _ _
    have h2 : (2 + 2 * L_T) * Real.logb 2 (n : ℝ) ≤ γc / 16 * (K_abs * Real.logb 2 (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hK1 (by linarith : 0 ≤ Real.logb 2 (n : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ γc / 16)
      have hcancel : (γc / 16) * (16 / γc * (2 + 2 * L_T) * Real.logb 2 (n : ℝ)) =
          (2 + 2 * L_T) * Real.logb 2 (n : ℝ) := by field_simp [ne_of_gt hγc_pos]
      linarith
    have h3 : γc / 16 * (K_abs * Real.logb 2 (n : ℝ)) ≤ γc * q * (n : ℝ) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hqn_ge_Klog (by positivity : 0 ≤ γc / 16)
      have hrew : γc / 16 * (q * (n : ℝ)) = γc * q * (n : ℝ) / 16 := by ring
      have hpos_g : 0 ≤ γc * q * (n : ℝ) := by positivity
      linarith
    linarith
  have h2ps : γc * q * (n : ℝ) / 4 ≤ ((2 * p * s : Nat) : ℝ) := by linarith
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  have hrew : γc * q * (n : ℝ) / 4 = 2 * (c * (n : ℝ) ^ (1 / ((1 + ε) * α))) := by
    rw [mul_assoc, hqn_eq]; dsimp only [c]; ring
  linarith

/-! ## Section 4: Matching Deterministic Upper Bounds (`Theorems 4.9–4.10`) -/

-- Bucket partition helpers for `Theorem 4.9`: assign universe index `j : Fin n` to bucket `j / β`.
private def bucketOf (n β : Nat) (hβ : 1 ≤ β) (j : Fin n) : Fin ((n + β - 1) / β) :=
  ⟨j.1 / β, by
    have h1 : j.1 < n := j.2
    have h2 : j.1 / β * β ≤ j.1 := Nat.div_mul_le_self j.1 β
    have h3 : j.1 / β < (n + β - 1) / β := by
      rw [Nat.lt_div_iff_mul_lt (by omega : 0 < β)]
      have hmul : (j.1 / β + 1) * β ≤ j.1 + β := by
        have hdm := Nat.div_add_mod j.1 β
        have hmod := Nat.mod_lt j.1 (by omega : 0 < β)
        rw [Nat.mul_comm] at hdm
        have : (j.1 / β + 1) * β = j.1 / β * β + β := by ring
        omega
      omega
    exact h3⟩

private def bucketFinset (n β : Nat) (hβ : 1 ≤ β) (b : Fin ((n + β - 1) / β)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => bucketOf n β hβ j = b

private lemma bucketFinset_card_le (n β : Nat) (hβ : 1 ≤ β) (b : Fin ((n + β - 1) / β)) :
    (bucketFinset n β hβ b).card ≤ β := by
  let e : { j : Fin n // j ∈ bucketFinset n β hβ b } → Fin β := fun j => ⟨j.1.1 % β, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective e := fun x y hxy => by
    have hmod : (e x).1 = (e y).1 := congrArg Fin.val hxy
    change x.1.1 % β = y.1.1 % β at hmod
    have hdivx : x.1.1 / β = b.1 := congrArg Fin.val (Finset.mem_filter.mp x.2).2
    have hdivy : y.1.1 / β = b.1 := congrArg Fin.val (Finset.mem_filter.mp y.2).2
    have hdx := Nat.div_add_mod x.1.1 β; have hdy := Nat.div_add_mod y.1.1 β
    rw [hdivx] at hdx; rw [hdivy] at hdy
    exact Subtype.ext (Fin.ext (by omega))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective e hinj

private lemma bucketFinset_nonempty (n β : Nat) (hβ : 1 ≤ β) (b : Fin ((n + β - 1) / β)) :
    (bucketFinset n β hβ b).Nonempty := by
  have hb_lt : b.1 * β < n := by
    have h2 := (Nat.lt_div_iff_mul_lt (by omega : 0 < β)).mp b.2
    have : (b.1 + 1) * β = b.1 * β + β := by ring
    omega
  refine ⟨⟨b.1 * β, hb_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩⟩
  simp [bucketOf, Nat.mul_div_cancel _ (by omega : 0 < β)]

private lemma sum_over_buckets {α : Type*} [AddCommMonoid α] (n β : Nat) (hβ : 1 ≤ β) (g : Fin n → α) :
    ∑ b : Fin ((n + β - 1) / β), ∑ j ∈ bucketFinset n β hβ b, g j = ∑ j : Fin n, g j :=
  Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (bucketOf n β hβ j)) g

-- Helper: bounded counter increment saturating at `m` (exact whenever total stream length ≤ `m`).
private def satInc {m : Nat} (c : Fin (m + 1)) : Fin (m + 1) :=
  if h : c.1 + 1 ≤ m then ⟨c.1 + 1, by omega⟩ else c

private lemma foldl_satInc_eq_count {Sym : Type} {m : Nat}
    (pred : Sym → Bool) (u : List Sym) (c : Fin (m + 1)) (hlen : u.length + c.1 ≤ m) :
    (u.foldl (fun acc a => if pred a then satInc acc else acc) c).1 = c.1 + (u.countP pred) := by
  induction u generalizing c with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons, List.countP_cons, List.length_cons] at hlen ⊢
      by_cases hp : pred a = true
      · simp only [hp, ↓reduceIte]
        have hstep : (satInc c).1 = c.1 + 1 := by
          unfold satInc; split_ifs with hlt
          · rfl
          · omega
        rw [ih (satInc c) (by rw [hstep]; omega), hstep]; omega
      · have hpf : pred a = false := by cases h : pred a <;> simp_all
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [ih c (by omega)]

private lemma list_eq_append_singleton_of_ne_nil {α : Type*} {w : List α} (h : w ≠ []) :
    ∃ u a, w = u ++ [a] := by
  cases w using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton u a _ => exact ⟨u, a, rfl⟩

private lemma sum_list_count_eq_length {n : Nat} (w : List (Fin n)) :
    ∑ j : Fin n, w.count j = w.length := by
  induction w with
  | nil => simp
  | cons a rest ih =>
      simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
      have h1 : (∑ j : Fin n, if a == j then 1 else 0) = 1 := by
        have hrew : (∑ j : Fin n, if a == j then 1 else 0) = ∑ j : Fin n, if j = a then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases h : j = a
            · subst h; simp
            · have hne : (a == j) = false := beq_false_of_ne (Ne.symm h)
              simp only [hne, Bool.false_eq_true, h, ↓reduceIte]
        rw [hrew, Finset.sum_ite_eq']; simp
      omega

private lemma bucketCounter_eval {n m β : Nat} (hβ1 : 1 ≤ β) (w : List (Fin n)) (hw : w.length ≤ m) :
    let B : Nat := (n + β - 1) / β
    ∀ b : Fin B,
      (runTypedPasses (fun _ : Fin B => (0 : Fin (m + 1)))
        (fun a st b' => if bucketOf n β hβ1 a = b' then satInc (st b') else st b') w 1 b).1 =
      ∑ j ∈ bucketFinset n β hβ1 b, streamFreq n w j := by
  intro B b
  have hfold : ∀ (u : List (Fin n)) (st : Fin B → Fin (m + 1)),
      (u.foldl (fun acc a b' => if bucketOf n β hβ1 a = b' then satInc (acc b') else acc b') st) b =
      u.foldl (fun acc a => if decide (bucketOf n β hβ1 a = b) then satInc acc else acc) (st b) := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro st; simp only [List.foldl_cons, ih]; by_cases h : bucketOf n β hβ1 a = b <;> simp [h]
  change ((w.foldl (fun acc a b' => if bucketOf n β hβ1 a = b' then satInc (acc b') else acc b')
    (fun _ => (0 : Fin (m + 1)))) b).1 = _
  rw [hfold w (fun _ => 0)]
  have hsat := foldl_satInc_eq_count (m := m) (fun a => decide (bucketOf n β hβ1 a = b)) w 0 (by simp [hw])
  rw [hsat, Fin.val_zero, zero_add]
  unfold streamFreq
  have hcnt : ∀ u : List (Fin n),
      u.countP (fun a => decide (bucketOf n β hβ1 a = b)) = ∑ j ∈ bucketFinset n β hβ1 b, u.count j := by
    intro u
    induction u with
    | nil => simp
    | cons a rest ih =>
        simp only [List.countP_cons, List.count_cons, Finset.sum_add_distrib, ih]
        have h1 : (∑ j ∈ bucketFinset n β hβ1 b, if a == j then 1 else 0) =
            if decide (bucketOf n β hβ1 a = b) then 1 else 0 := by
          have hrew : (∑ j ∈ bucketFinset n β hβ1 b, if a == j then 1 else 0) =
              ∑ j ∈ bucketFinset n β hβ1 b, if j = a then 1 else 0 :=
            Finset.sum_congr rfl fun j _ => by
              by_cases h : j = a
              · subst h; simp
              · simp [beq_false_of_ne (Ne.symm h), h]
          rw [hrew, Finset.sum_ite_eq']
          by_cases h : bucketOf n β hβ1 a = b
          · have hm : a ∈ bucketFinset n β hβ1 b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            simp only [h, hm, decide_true, ↓reduceIte]
          · have hm : a ∉ bucketFinset n β hβ1 b := fun h' => h (Finset.mem_filter.mp h').2
            simp only [h, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  exact hcnt w

private lemma card_bucketCounters_le (B m : Nat) :
    Fintype.card (Fin B → Fin (m + 1)) ≤ 2 ^ (B * Nat.clog 2 (m + 1)) := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)) B

private lemma max_one_floor_rpow_le {α e : ℝ} (hα : 1 ≤ α) (he : 0 < e) :
    ((max 1 ⌊α ^ (1 / e)⌋₊ : Nat) : ℝ) ^ e ≤ α := by
  have hle : ((max 1 ⌊α ^ (1 / e)⌋₊ : Nat) : ℝ) ≤ α ^ (1 / e) := by
    have h1 : (1 : ℝ) ≤ α ^ (1 / e) := Real.one_le_rpow hα (by positivity)
    have hfl : (⌊α ^ (1 / e)⌋₊ : ℝ) ≤ α ^ (1 / e) := Nat.floor_le (by positivity)
    rcases le_total 1 ⌊α ^ (1 / e)⌋₊ with h | h
    · rw [max_eq_right h]; exact hfl
    · rw [max_eq_left h]; simpa using h1
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (le_of_lt he)
  rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt he), Real.rpow_one] at hpow

private lemma f0_bucket_approx {n β₀ : Nat} (hβ₀_pos : 1 ≤ β₀) {α : ℝ} (hα : 1 ≤ α)
    (hβ₀_le : (β₀ : ℝ) ≤ α) (w : List (Fin n)) :
    let B₀ : Nat := (n + β₀ - 1) / β₀
    let est : ℝ := ((Finset.univ.filter fun b : Fin B₀ =>
      (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) ≠ 0).card : ℝ)
    streamFk n 0 w / α ≤ est ∧ est ≤ 1 * streamFk n 0 w := by
  intro B₀ est
  have hfk0 : streamFk n 0 w =
      ∑ b : Fin B₀, (((bucketFinset n β₀ hβ₀_pos b).filter fun j => streamFreq n w j ≠ 0).card : ℝ) := by
    unfold streamFk freqMoment
    have hterm : ∀ j : Fin n,
        (if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ (0 : ℝ)) =
        if streamFreq n w j ≠ 0 then (1 : ℝ) else 0 := fun j => by
      by_cases hj : streamFreq n w j = 0 <;> simp [hj]
    simp_rw [hterm]
    rw [← sum_over_buckets n β₀ hβ₀_pos]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]; push_cast; rfl
  have hcard_sum : est =
      ∑ b : Fin B₀, (if (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) = 0 then (0 : ℝ) else 1) := by
    dsimp only [est]; rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp_all
  rw [hcard_sum, hfk0, one_mul, div_le_iff₀ (by linarith : 0 < α)]
  constructor
  · rw [mul_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hbd := (bucket_f0_bounds (bucketFinset n β₀ hβ₀_pos b) (streamFreq n w)).2
    have hcard_le : ((bucketFinset n β₀ hβ₀_pos b).card : ℝ) ≤ α :=
      le_trans (by exact_mod_cast bucketFinset_card_le n β₀ hβ₀_pos b) hβ₀_le
    have hcast : (((bucketFinset n β₀ hβ₀_pos b).filter fun j => streamFreq n w j ≠ 0).card : ℝ) ≤
        ((bucketFinset n β₀ hβ₀_pos b).card : ℝ) *
          (if (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) = 0 then (0 : ℝ) else 1) := by
      split_ifs at hbd ⊢ <;> exact_mod_cast hbd
    exact hcast.trans (mul_le_mul_of_nonneg_right hcard_le (by split_ifs <;> norm_num))
  · refine Finset.sum_le_sum fun b _ => ?_
    have hbd := (bucket_f0_bounds (bucketFinset n β₀ hβ₀_pos b) (streamFreq n w)).1
    split_ifs at hbd ⊢ <;> exact_mod_cast hbd

/-- **`CK16 Theorem 4.9` (Matching Deterministic Upper Bounds for `F_k` across All 4 Regimes):**
For every `n, m, p ≥ 1` and `α ≥ 1`, on insertion-only streams `w : List (Fin n)` (`w.length ≤ m`):
1. `k = 0` (`1`-pass `⌈n / ⌊α⌋⌉` bits) and (`p`-pass `⌈B / p⌉ + O(log(p m n))` bits on `|w| = m`);
2. `k = 1` (`1`-pass exact `Nat.clog 2 (m + 1)` bits);
3. `0 < k < 1` (`1`-pass `⌈n / max 1 ⌊α^{1/(1-k)}⌋⌉ * Nat.clog 2 (m + 1)` bits);
4. `k > 1` (`1`-pass `⌈n / max 1 ⌊α^{1/(k-1)}⌋⌉ * Nat.clog 2 (m + 1)` bits). -/
theorem thm_4_9_fk_upper_bounds (n m p : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p)
    {α : ℝ} (hα : 1 ≤ α) :
    -- (1) `k = 0`: `1`-pass exact `⌈n / ⌊α⌋⌉`-bit `α`-estimator for `F_0`.
    (let β₀ : Nat := ⌊α⌋₊
     let B₀ : Nat := (n + β₀ - 1) / β₀
     ∃ A₀ : DetMultiPassStreamAlgo (Fin n) ℝ 1 B₀,
       IsAlphaEstimatorOn A₀ (fun w => w.length ≤ m) (streamFk n 0) α) ∧
    -- (2) `k = 1`: `1`-pass exact `Nat.clog 2 (m + 1)`-bit `1`-estimator for `F_1`.
    (∃ A₁ : DetMultiPassStreamAlgo (Fin n) ℝ 1 (Nat.clog 2 (m + 1)),
       IsAlphaEstimatorOn A₁ (fun w => w.length ≤ m) (streamFk n 1) 1) ∧
    -- (3) `0 < k < 1`: `1`-pass `B * Nat.clog 2 (m + 1)`-bit `α`-estimator for `F_k`.
    (∀ k : ℝ, 0 < k → k < 1 →
      let β : Nat := max 1 ⌊α ^ (1 / (1 - k))⌋₊
      let B : Nat := (n + β - 1) / β
      ∃ A : DetMultiPassStreamAlgo (Fin n) ℝ 1 (B * Nat.clog 2 (m + 1)),
        IsAlphaEstimatorOn A (fun w => w.length ≤ m) (streamFk n k) α) ∧
    -- (4) `k > 1`: `1`-pass `B * Nat.clog 2 (m + 1)`-bit `α`-estimator for `F_k`.
    (∀ k : ℝ, 1 < k →
      let β : Nat := max 1 ⌊α ^ (1 / (k - 1))⌋₊
      let B : Nat := (n + β - 1) / β
      ∃ A : DetMultiPassStreamAlgo (Fin n) ℝ 1 (B * Nat.clog 2 (m + 1)),
        IsAlphaEstimatorOn A (fun w => w.length ≤ m) (streamFk n k) α) ∧
    -- (5) Multi-pass (`p ≥ 1`) `k = 0` range-split estimator on fixed length-`m` streams.
    (let β₀ : Nat := ⌊α⌋₊
     let B₀ : Nat := (n + β₀ - 1) / β₀
     let perP : Nat := (B₀ + p - 1) / p
     let sP : Nat := perP + Nat.clog 2 (p + 1) + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1) + 4
     ∃ Ap : DetMultiPassStreamAlgo (Fin n) ℝ p sP,
       IsAlphaEstimatorOn Ap (fun w => w.length = m) (streamFk n 0) α) := by
  have hβ₀_pos : 1 ≤ ⌊α⌋₊ := Nat.le_floor (by exact_mod_cast hα)
  have hβ₀_le : (⌊α⌋₊ : ℝ) ≤ α := Nat.floor_le (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `k = 0`, `1`-pass `B₀` presence bits.
    let β₀ : Nat := ⌊α⌋₊
    let B₀ : Nat := (n + β₀ - 1) / β₀
    let A₀ : DetMultiPassStreamAlgo (Fin n) ℝ 1 B₀ :=
      { init := fun _ => false
        step := fun a st b => st b || decide (bucketOf n β₀ hβ₀_pos a = b)
        out := fun st => ((Finset.univ.filter fun b : Fin B₀ => st b = true).card : ℝ) }
    refine ⟨A₀, α, 1, hα, le_rfl, by linarith, fun w _ => ?_⟩
    have hrun : ∀ (u : List (Fin n)) (st : Fin B₀ → Bool) (b : Fin B₀),
        A₀.runWord st u b = (st b || decide (∃ a ∈ u, bucketOf n β₀ hβ₀_pos a = b)) := by
      intro u
      induction u with
      | nil => intro st b; simp [DetMultiPassStreamAlgo.runWord]
      | cons a rest ih =>
          intro st b
          simp only [DetMultiPassStreamAlgo.runWord, List.foldl_cons]
          rw [show rest.foldl (fun acc x => A₀.step x acc) (A₀.step a st) =
            A₀.runWord (A₀.step a st) rest from rfl, ih]
          dsimp only [A₀]
          by_cases h1 : st b = true <;> by_cases h2 : bucketOf n β₀ hβ₀_pos a = b <;>
            by_cases h3 : ∃ x ∈ rest, bucketOf n β₀ hβ₀_pos x = b <;> simp_all
    have heval : A₀.eval w =
        ((Finset.univ.filter fun b : Fin B₀ =>
          (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) ≠ 0).card : ℝ) := by
      change ((Finset.univ.filter fun b : Fin B₀ => A₀.runWord A₀.init w b = true).card : ℝ) = _
      congr 1; congr 1; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hrun w A₀.init b]
      simp only [A₀, Bool.false_or, decide_eq_true_eq, ne_eq, Finset.sum_eq_zero_iff]
      push Not
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr ha)⟩
      · rintro ⟨a, haB, hne⟩
        exact ⟨a, List.count_pos_iff.mp (Nat.pos_of_ne_zero hne), (Finset.mem_filter.mp haB).2⟩
    rw [heval]
    exact f0_bucket_approx hβ₀_pos hα hβ₀_le w
  · -- (2) `k = 1`: exact length counter in `Nat.clog 2 (m + 1)` bits.
    let s₁ := Nat.clog 2 (m + 1)
    have hcard : Fintype.card (Fin (m + 1)) ≤ 2 ^ s₁ := by
      rw [Fintype.card_fin]; exact Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
    let A₁ : DetMultiPassStreamAlgo (Fin n) ℝ 1 s₁ :=
      DetMultiPassStreamAlgo.ofFiniteState hcard (0 : Fin (m + 1)) (fun _ c => satInc c) (fun c => (c.1 : ℝ))
    refine ⟨A₁, 1, 1, le_rfl, le_rfl, by norm_num, fun w hw => ?_⟩
    rw [DetMultiPassStreamAlgo.ofFiniteState_eval]
    have hrun : (runTypedPasses (0 : Fin (m + 1)) (fun _ c => satInc c) w 1).1 = w.length := by
      have h := foldl_satInc_eq_count (m := m) (fun _ : Fin n => true) w 0 (by simp [hw])
      simpa [runTypedPasses] using h
    have hfk1 : streamFk n 1 w = (w.length : ℝ) := by
      unfold streamFk freqMoment
      have hterm : ∀ j : Fin n,
          (if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ (1 : ℝ)) =
          (streamFreq n w j : ℝ) := fun j => by
        by_cases hj : streamFreq n w j = 0 <;> simp [hj]
      simp_rw [hterm]; rw [← Nat.cast_sum]; congr 1
      exact sum_list_count_eq_length w
    rw [hrun, hfk1]; simp
  · -- (3) `0 < k < 1`: `1`-pass bucket-counter estimator `∑ Q_b^k`.
    intro k hk0 hk1
    let β : Nat := max 1 ⌊α ^ (1 / (1 - k))⌋₊
    have hβ1 : 1 ≤ β := le_max_left 1 _
    let B : Nat := (n + β - 1) / β
    let A : DetMultiPassStreamAlgo (Fin n) ℝ 1 (B * Nat.clog 2 (m + 1)) :=
      DetMultiPassStreamAlgo.ofFiniteState (card_bucketCounters_le B m) (fun _ => (0 : Fin (m + 1)))
        (fun a st b => if bucketOf n β hβ1 a = b then satInc (st b) else st b)
        (fun st => ∑ b : Fin B, ((st b).1 : ℝ) ^ k)
    refine ⟨A, α, 1, hα, le_rfl, by linarith, fun w hw => ?_⟩
    dsimp only [A]; rw [DetMultiPassStreamAlgo.ofFiniteState_eval]
    have hcoord := bucketCounter_eval hβ1 w hw
    dsimp only at hcoord
    have hβ_pow : (β : ℝ) ^ (1 - k) ≤ α := max_one_floor_rpow_le hα (by linarith)
    have hfk_split : streamFk n k w =
        ∑ b : Fin B, ∑ j ∈ bucketFinset n β hβ1 b,
          if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ k :=
      (sum_over_buckets n β hβ1 _).symm
    have hterm_b : ∀ b : Fin B,
        ((∑ j ∈ bucketFinset n β hβ1 b, streamFreq n w j : Nat) : ℝ) ^ k ≤
          (∑ j ∈ bucketFinset n β hβ1 b, if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ k) ∧
        (∑ j ∈ bucketFinset n β hβ1 b, if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ k) ≤
          α * ((∑ j ∈ bucketFinset n β hβ1 b, streamFreq n w j : Nat) : ℝ) ^ k := fun b => by
      have hbd := bucket_rpow_lt1_bounds (bucketFinset n β hβ1 b) (bucketFinset_nonempty n β hβ1 b)
        (streamFreq n w) hk0 hk1
      refine ⟨hbd.1, hbd.2.trans ?_⟩
      have hcard_le : ((bucketFinset n β hβ1 b).card : ℝ) ^ (1 - k) ≤ α :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast bucketFinset_card_le n β hβ1 b)
          (by linarith)).trans hβ_pow
      rw [mul_comm α]; exact mul_le_mul_of_nonneg_left hcard_le (Real.rpow_nonneg (Nat.cast_nonneg _) k)
    have hest_eq : (∑ b : Fin B, ((runTypedPasses (fun _ : Fin B => (0 : Fin (m + 1)))
          (fun a st b' => if bucketOf n β hβ1 a = b' then satInc (st b') else st b') w 1 b).1 : ℝ) ^ k) =
        ∑ b : Fin B, ((∑ j ∈ bucketFinset n β hβ1 b, streamFreq n w j : Nat) : ℝ) ^ k :=
      Finset.sum_congr rfl fun b _ => by rw [hcoord b]
    change streamFk n k w / α ≤ _ ∧ _ ≤ _; rw [hest_eq, hfk_split, one_mul, div_le_iff₀ (by linarith)]
    exact ⟨by rw [mul_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => (hterm_b b).2,
      Finset.sum_le_sum fun b _ => (hterm_b b).1⟩
  · -- (4) `k > 1`: `1`-pass bucket-counter estimator `∑ |B_b| * (Q_b / |B_b|)^k`.
    intro k hk
    let β : Nat := max 1 ⌊α ^ (1 / (k - 1))⌋₊
    have hβ1 : 1 ≤ β := le_max_left 1 _
    let B : Nat := (n + β - 1) / β
    let A : DetMultiPassStreamAlgo (Fin n) ℝ 1 (B * Nat.clog 2 (m + 1)) :=
      DetMultiPassStreamAlgo.ofFiniteState (card_bucketCounters_le B m) (fun _ => (0 : Fin (m + 1)))
        (fun a st b => if bucketOf n β hβ1 a = b then satInc (st b) else st b)
        (fun st => ∑ b : Fin B,
          ((bucketFinset n β hβ1 b).card : ℝ) * (((st b).1 : ℝ) / ((bucketFinset n β hβ1 b).card : ℝ)) ^ k)
    refine ⟨A, α, 1, hα, le_rfl, by linarith, fun w hw => ?_⟩
    dsimp only [A]; rw [DetMultiPassStreamAlgo.ofFiniteState_eval]
    have hcoord := bucketCounter_eval hβ1 w hw
    dsimp only at hcoord
    have hβ_pow : (β : ℝ) ^ (k - 1) ≤ α := max_one_floor_rpow_le hα (by linarith)
    have hfk_split : streamFk n k w =
        ∑ b : Fin B, ∑ j ∈ bucketFinset n β hβ1 b,
          if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ k :=
      (sum_over_buckets n β hβ1 _).symm
    have hterm_b : ∀ b : Fin B,
        let cB := ((bucketFinset n β hβ1 b).card : ℝ)
        let Q := ((∑ j ∈ bucketFinset n β hβ1 b, streamFreq n w j : Nat) : ℝ)
        cB * (Q / cB) ^ k ≤
          (∑ j ∈ bucketFinset n β hβ1 b, if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ k) ∧
        (∑ j ∈ bucketFinset n β hβ1 b, if streamFreq n w j = 0 then (0 : ℝ) else (streamFreq n w j : ℝ) ^ k) ≤
          α * (cB * (Q / cB) ^ k) := fun b => by
      dsimp only
      have hbd := bucket_rpow_gt1_bounds (bucketFinset n β hβ1 b) (bucketFinset_nonempty n β hβ1 b)
        (streamFreq n w) hk
      refine ⟨hbd.1, hbd.2.trans ?_⟩
      have hcard_le : ((bucketFinset n β hβ1 b).card : ℝ) ^ (k - 1) ≤ α :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast bucketFinset_card_le n β hβ1 b)
          (by linarith)).trans hβ_pow
      rw [mul_comm α]; exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
    have hest_eq : (∑ b : Fin B, ((bucketFinset n β hβ1 b).card : ℝ) *
          (((runTypedPasses (fun _ : Fin B => (0 : Fin (m + 1)))
            (fun a st b' => if bucketOf n β hβ1 a = b' then satInc (st b') else st b') w 1 b).1 : ℝ) /
            ((bucketFinset n β hβ1 b).card : ℝ)) ^ k) =
        ∑ b : Fin B, ((bucketFinset n β hβ1 b).card : ℝ) *
          (((∑ j ∈ bucketFinset n β hβ1 b, streamFreq n w j : Nat) : ℝ) /
            ((bucketFinset n β hβ1 b).card : ℝ)) ^ k :=
      Finset.sum_congr rfl fun b _ => by rw [hcoord b]
    change streamFk n k w / α ≤ _ ∧ _ ≤ _; rw [hest_eq, hfk_split, one_mul, div_le_iff₀ (by linarith)]
    exact ⟨by rw [mul_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => (hterm_b b).2,
      Finset.sum_le_sum fun b _ => (hterm_b b).1⟩
  · -- (5) Multi-pass (`p ≥ 1`) range-split `F_0` estimator on length-`m` streams.
    let β₀ : Nat := ⌊α⌋₊
    let B₀ : Nat := (n + β₀ - 1) / β₀
    let perP : Nat := (B₀ + p - 1) / p
    let sP : Nat := perP + Nat.clog 2 (p + 1) + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1) + 4
    let St := Fin (p + 1) × Fin m × Fin (n + 1) × (Fin perP → Bool)
    have hcard : Fintype.card St ≤ 2 ^ sP := by
      simp only [St, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ]
      have h1 : p + 1 ≤ 2 ^ Nat.clog 2 (p + 1) := Nat.le_pow_clog (by norm_num) (p + 1)
      have h2 : m ≤ 2 ^ Nat.clog 2 (m + 1) := le_trans (Nat.le_succ m) (Nat.le_pow_clog (by norm_num) (m + 1))
      have h3 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
      calc (p + 1) * (m * ((n + 1) * 2 ^ perP))
          ≤ 2 ^ Nat.clog 2 (p + 1) * (2 ^ Nat.clog 2 (m + 1) * (2 ^ Nat.clog 2 (n + 1) * 2 ^ perP)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 le_rfl))
        _ = 2 ^ (perP + Nat.clog 2 (p + 1) + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ sP := Nat.pow_le_pow_right (by norm_num) (by dsimp only [sP]; omega)
    let stepSt : Fin n → St → St := fun a st =>
      let bits' : Fin perP → Bool := fun j =>
        st.2.2.2 j || decide ((bucketOf n β₀ hβ₀_pos a).1 = st.1.1 * perP + j.1)
      if hlast : st.2.1.1 + 1 = m then
        let added := (Finset.univ.filter fun j : Fin perP => bits' j = true).card
        (⟨min p (st.1.1 + 1), by omega⟩, ⟨0, hm⟩, ⟨min n (st.2.2.1.1 + added), by omega⟩, fun _ => false)
      else (st.1, ⟨st.2.1.1 + 1, by omega⟩, st.2.2.1, bits')
    let initSt : St := (⟨0, by omega⟩, ⟨0, hm⟩, ⟨0, by omega⟩, fun _ => false)
    let Ap : DetMultiPassStreamAlgo (Fin n) ℝ p sP :=
      DetMultiPassStreamAlgo.ofFiniteState hcard initSt stepSt (fun st => (st.2.2.1.1 : ℝ))
    refine ⟨Ap, α, 1, hα, le_rfl, by linarith, fun w hw => ?_⟩
    rw [DetMultiPassStreamAlgo.ofFiniteState_eval]
    let occ : Nat → Finset (Fin B₀) := fun k =>
      Finset.univ.filter fun b : Fin B₀ => b.1 < k ∧ (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) ≠ 0
    let band : Nat → Finset (Fin B₀) := fun r =>
      Finset.univ.filter fun b : Fin B₀ => r * perP ≤ b.1 ∧ b.1 < (r + 1) * perP ∧
        (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) ≠ 0
    have hpass_inv : ∀ r : Nat, r ≤ p →
        let st := runTypedPasses initSt stepSt w r
        st.1.1 = r ∧ st.2.1.1 = 0 ∧ st.2.2.2 = (fun _ => false) ∧ st.2.2.1.1 = (occ (r * perP)).card := by
      intro r
      induction r with
      | zero => intro _; refine ⟨rfl, rfl, rfl, by simp [runTypedPasses, initSt, occ]⟩
      | succ r ih =>
          intro hrp
          obtain ⟨hr1, hpos0, hbits0, hacc⟩ := ih (by omega)
          let st₀ := runTypedPasses initSt stepSt w r
          have hmid : ∀ (u : List (Fin n)) (hu : u.length < m),
              let s := u.foldl (fun acc a => stepSt a acc) st₀
              s.1 = st₀.1 ∧ s.2.1.1 = u.length ∧ s.2.2.1 = st₀.2.2.1 ∧
              ∀ j : Fin perP, s.2.2.2 j = decide (∃ a ∈ u, (bucketOf n β₀ hβ₀_pos a).1 = r * perP + j.1) := by
            intro u
            induction u using List.reverseRecOn with
            | nil => intro _; exact ⟨rfl, by simpa using hpos0, rfl, fun j => by simp [st₀, hbits0]⟩
            | append_singleton u a ihu =>
                intro hu
                rw [List.length_append, List.length_singleton] at hu
                obtain ⟨h1, h2, h3, h4⟩ := ihu (by omega)
                rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                set cur := u.foldl (fun acc a => stepSt a acc) st₀
                have hnotlast : ¬ (cur.2.1.1 + 1 = m) := by omega
                dsimp only [stepSt]; simp only [hnotlast, ↓reduceDIte]
                refine ⟨h1, by simp [h2], h3, fun j => ?_⟩
                rw [h4 j, h1, hr1]
                by_cases ha : (bucketOf n β₀ hβ₀_pos a).1 = r * perP + j.1 <;>
                  by_cases hu' : ∃ x ∈ u, (bucketOf n β₀ hβ₀_pos x).1 = r * perP + j.1 <;> simp_all
          have hne : w ≠ [] := by intro h0; rw [h0] at hw; simp at hw; omega
          obtain ⟨u, a, hwa⟩ := list_eq_append_singleton_of_ne_nil hne
          have hulen : u.length + 1 = m := by rw [hwa, List.length_append, List.length_singleton] at hw; exact hw
          obtain ⟨h1, h2, h3, h4⟩ := hmid u (by omega)
          have hstep_end : runTypedPasses initSt stepSt w (r + 1) =
              stepSt a (u.foldl (fun acc x => stepSt x acc) st₀) := by
            change w.foldl (fun acc x => stepSt x acc) st₀ = _
            rw [hwa, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstep_end]
          set cur := u.foldl (fun acc x => stepSt x acc) st₀
          have hlast : cur.2.1.1 + 1 = m := by omega
          dsimp only [stepSt]; simp only [hlast, ↓reduceDIte]
          have hbits_all : ∀ j : Fin perP,
              (cur.2.2.2 j || decide ((bucketOf n β₀ hβ₀_pos a).1 = cur.1.1 * perP + j.1)) =
              decide (∃ x ∈ w, (bucketOf n β₀ hβ₀_pos x).1 = r * perP + j.1) := fun j => by
            rw [h4 j, h1, hr1, hwa]
            by_cases ha' : (bucketOf n β₀ hβ₀_pos a).1 = r * perP + j.1 <;>
              by_cases hu' : ∃ x ∈ u, (bucketOf n β₀ hβ₀_pos x).1 = r * perP + j.1 <;> simp_all
          have hmul : (r + 1) * perP = r * perP + perP := by ring
          have hadded : (Finset.univ.filter fun j : Fin perP =>
                (cur.2.2.2 j || decide ((bucketOf n β₀ hβ₀_pos a).1 = cur.1.1 * perP + j.1)) = true).card =
              (band r).card := by
            have hstep1 : (Finset.univ.filter fun j : Fin perP =>
                (cur.2.2.2 j || decide ((bucketOf n β₀ hβ₀_pos a).1 = cur.1.1 * perP + j.1)) = true) =
                Finset.univ.filter fun j : Fin perP => ∃ x ∈ w, (bucketOf n β₀ hβ₀_pos x).1 = r * perP + j.1 := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbits_all j, decide_eq_true_eq]
            rw [hstep1]
            refine Finset.card_bij (fun j hj => ⟨r * perP + j.1, ?_⟩) ?_ ?_ ?_
            · rcases (Finset.mem_filter.mp hj).2 with ⟨x, _, hx⟩; rw [← hx]; exact (bucketOf n β₀ hβ₀_pos x).2
            · intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨x, hxw, hx⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; rw [hmul]; omega, ?_⟩
              rw [ne_eq, Finset.sum_eq_zero_iff]; push Not
              exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hx⟩,
                Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr hxw)⟩
            · intro j₁ _ j₂ _ h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
            · intro b hb
              rcases (Finset.mem_filter.mp hb).2 with ⟨hlo, hhi, hne⟩
              refine ⟨⟨b.1 - r * perP, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Fin.ext (by dsimp; omega)⟩
              rw [ne_eq, Finset.sum_eq_zero_iff] at hne; push Not at hne
              rcases hne with ⟨x, hxB, hcnt⟩
              have hbx : (bucketOf n β₀ hβ₀_pos x).1 = b.1 := congrArg Fin.val (Finset.mem_filter.mp hxB).2
              exact ⟨x, List.count_pos_iff.mp (Nat.pos_of_ne_zero hcnt), by dsimp; omega⟩
          have hdisj : Disjoint (occ (r * perP)) (band r) := by
            rw [Finset.disjoint_left]; intro b hA hB
            have := (Finset.mem_filter.mp hA).2.1; have := (Finset.mem_filter.mp hB).2.1; omega
          have hun : occ (r * perP) ∪ band r = occ ((r + 1) * perP) := by
            ext b; simp only [occ, band, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨h1', h2'⟩ | ⟨_, h1', h2'⟩)
              · exact ⟨lt_of_lt_of_le h1' (Nat.mul_le_mul_right perP (Nat.le_succ r)), h2'⟩
              · exact ⟨h1', h2'⟩
            · rintro ⟨h1', h2'⟩; by_cases hlt : b.1 < r * perP
              · exact Or.inl ⟨hlt, h2'⟩
              · exact Or.inr ⟨Nat.not_lt.mp hlt, h1', h2'⟩
          have hsum_card : (occ (r * perP)).card + (band r).card = (occ ((r + 1) * perP)).card := by
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have hle_n : (occ ((r + 1) * perP)).card ≤ n := by
            have hB0_le : B₀ ≤ n := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < β₀)).mpr (by
              have : n ≤ β₀ * n := Nat.le_mul_of_pos_left n (by omega); omega)
            exact (Finset.card_le_univ _).trans (by simp [hB0_le])
          dsimp only [st₀] at h1 h3
          refine ⟨by rw [h1, hr1]; exact Nat.min_eq_right (by omega), trivial, trivial, ?_⟩
          rw [h3, hacc, hadded, hsum_card]; exact Nat.min_eq_right hle_n
    have hfin := (hpass_inv p le_rfl).2.2.2
    have hcov : B₀ ≤ p * perP := by
      dsimp only [perP]
      have := Nat.div_add_mod (B₀ + p - 1) p; have := Nat.mod_lt (B₀ + p - 1) (by omega : 0 < p); omega
    have hall : occ (p * perP) = Finset.univ.filter fun b : Fin B₀ =>
        (∑ j ∈ bucketFinset n β₀ hβ₀_pos b, streamFreq n w j) ≠ 0 := by
      ext b; simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le b.2 hcov, h⟩⟩
    rw [hall] at hfin; rw [hfin]
    exact f0_bucket_approx hβ₀_pos hα hβ₀_le w

/-- Boyer–Moore / Misra–Gries single-counter majority-finding step on `Fin n`. -/
def bmStep {n : Nat} (st : Option (Fin n) × Nat) (a : Fin n) : Option (Fin n) × Nat :=
  match st with
  | (_, 0) => (some a, 1)
  | (some c, k + 1) => if a = c then (some c, k + 2) else if k = 0 then (none, 0) else (some c, k)
  | (none, _ + 1) => (some a, 1)

/-- Run Boyer–Moore majority scan across stream `w : List (Fin n)`. -/
def bmRun {n : Nat} (w : List (Fin n)) : Option (Fin n) × Nat :=
  w.foldl bmStep (none, 0)

/-- **Boyer–Moore / Misra–Gries Majority Invariant:**
After scanning any stream `w`, for every `x : Fin n`:
`2 * w.count x ≤ w.length + (if (bmRun w).1 = some x then (bmRun w).2 else 0)`, and
`(bmRun w).2 ≤ w.length`. Any strict majority (`w.length < 2 * w.count x`) must be `(bmRun w).1`. -/
theorem bmRun_majority_invariant {n : Nat} (w : List (Fin n)) :
    (bmRun w).2 ≤ w.length ∧
    ∀ x : Fin n, 2 * w.count x ≤ w.length + (if (bmRun w).1 = some x then (bmRun w).2 else 0) := by
  suffices h : (bmRun w).2 ≤ w.length ∧ ((bmRun w).1 = none → (bmRun w).2 = 0) ∧
      (∀ x : Fin n, (bmRun w).1 = some x → 2 * w.count x ≤ w.length + (bmRun w).2) ∧
      (∀ x : Fin n, (bmRun w).1 ≠ some x → 2 * w.count x + (bmRun w).2 ≤ w.length) by
    refine ⟨h.1, fun x => ?_⟩
    by_cases hx : (bmRun w).1 = some x
    · simp only [hx, ↓reduceIte]; exact h.2.2.1 x hx
    · simp only [hx, ↓reduceIte, add_zero]; have := h.2.2.2 x hx; omega
  induction w using List.reverseRecOn with
  | nil => exact ⟨le_rfl, fun _ => rfl, fun _ h => by simp [bmRun] at h, fun _ _ => by simp [bmRun]⟩
  | append_singleton u a ih =>
      obtain ⟨hlen, hnone, hhit, hmiss⟩ := ih
      have hstep : bmRun (u ++ [a]) = bmStep (bmRun u) a := by
        unfold bmRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep, List.length_append, List.length_singleton]
      rcases hst : bmRun u with ⟨cand, cnt⟩
      rw [hst] at hlen hnone hhit hmiss
      dsimp only at hlen hnone hhit hmiss
      have hadd : ∀ x : Fin n, (u ++ [a]).count x = u.count x + (if x = a then 1 else 0) := fun x => by
        rw [List.count_append, List.count_singleton]
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [beq_false_of_ne (Ne.symm hxa), hxa]
      cases cnt with
      | zero =>
          simp only [bmStep]
          have hall : ∀ x : Fin n, 2 * u.count x ≤ u.length := fun x => by
            by_cases hx : cand = some x
            · have := hhit x hx; omega
            · have := hmiss x hx; omega
          refine ⟨by omega, by simp, fun x hx => ?_, fun x hx => ?_⟩
          · rw [hadd x]; have := hall x; split_ifs <;> omega
          · rw [hadd x]; have := hall x
            have hxa : x ≠ a := fun h => hx (by rw [h])
            simp only [hxa, ↓reduceIte, add_zero]; omega
      | succ k =>
          cases cand with
          | none => have := hnone rfl; omega
          | some c =>
              simp only [bmStep]
              by_cases hac : a = c
              · subst hac; simp only [↓reduceIte]
                refine ⟨by omega, by simp, fun x hx => ?_, fun x hx => ?_⟩
                · rw [hadd x]; have := hhit x hx; split_ifs <;> omega
                · rw [hadd x]; have := hmiss x hx
                  have hxa : x ≠ a := fun h => hx (by rw [h])
                  simp only [hxa, ↓reduceIte, add_zero]; omega
              · simp only [hac, ↓reduceIte]
                by_cases hk0 : k = 0
                · subst hk0; simp only [↓reduceIte]
                  refine ⟨by omega, by simp, fun _ h => by simp at h, fun x _ => ?_⟩
                  rw [hadd x]
                  by_cases hxa : x = a
                  · subst hxa; have := hmiss x (fun h => hac (Option.some.inj h).symm); simp; omega
                  · simp only [hxa, ↓reduceIte, add_zero]
                    by_cases hxc : some c = some x
                    · have := hhit x hxc; omega
                    · have := hmiss x hxc; omega
                · simp only [hk0, ↓reduceIte]
                  refine ⟨by omega, by simp, fun x hx => ?_, fun x hx => ?_⟩
                  · rw [hadd x]; have := hhit x hx
                    have hxa : x ≠ a := fun h => hac (h.symm.trans (Option.some.inj hx).symm)
                    simp only [hxa, ↓reduceIte, add_zero]; omega
                  · rw [hadd x]; have := hmiss x hx; split_ifs <;> omega

/-- **`CK16 Theorem 4.10` (Matching 2-Pass Deterministic `(1 + log₂ n)`-Estimator for `ENT`):**
For every `n ≥ 2` and stream length `m ≥ 1`, there exists a deterministic `2`-pass streaming
algorithm `A : DetMultiPassStreamAlgo (Fin n) ℝ 2 s` with
`s = Nat.clog 2 (2 * m * (n + 1) * (m + 1) ^ 2)` (`O(log(n m))` bits, hence `O(log m)` when
`n ≤ m`) that is a `(1 + log₂ n)`-estimator for `streamEnt n` on all streams of length `m`.
Explicitly branches on `f_M = m` (`γ = 1` Cold-P2 guard, outputting `0 = ENT(f)` with zero `0/0`). -/
theorem thm_4_10_entropy_upper_bound (n m : Nat) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let s : Nat := Nat.clog 2 (2 * m * (n + 1) * (m + 1) ^ 2)
    ∃ A : DetMultiPassStreamAlgo (Fin n) ℝ 2 s,
      IsAlphaEstimatorOn A (fun w => w.length = m) (streamEnt n) (1 + Real.logb 2 (n : ℝ)) := by
  let s : Nat := Nat.clog 2 (2 * m * (n + 1) * (m + 1) ^ 2)
  -- State: `(pass2 : Bool, pos : Fin m, cand : Option (Fin n), bmCnt : Fin (m + 1), fM : Fin (m + 1))`.
  let St := Bool × Fin m × Option (Fin n) × Fin (m + 1) × Fin (m + 1)
  have hcard : Fintype.card St ≤ 2 ^ s := by
    have hst : Fintype.card St = 2 * m * (n + 1) * (m + 1) ^ 2 := by
      simp only [St, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_option]
      ring
    rw [hst]
    exact Nat.le_pow_clog (by norm_num) _
  let initSt : St := (false, ⟨0, hm⟩, none, ⟨0, by omega⟩, ⟨0, by omega⟩)
  let stepSt : Fin n → St → St := fun a st =>
    let pass2 := st.1
    let pos := st.2.1
    let cand := st.2.2.1
    let bmCnt := st.2.2.2.1
    let fM := st.2.2.2.2
    if pass2 = false then
      let nxt := bmStep (cand, bmCnt.1) a
      let bmCnt' : Fin (m + 1) := ⟨min m nxt.2, by omega⟩
      if hlast : pos.1 + 1 = m then
        (true, ⟨0, hm⟩, nxt.1, bmCnt', fM)
      else
        (false, ⟨pos.1 + 1, by omega⟩, nxt.1, bmCnt', fM)
    else
      let fM' : Fin (m + 1) := if cand = some a then satInc fM else fM
      let pos' : Fin m := if hlast : pos.1 + 1 = m then ⟨0, hm⟩ else ⟨pos.1 + 1, by omega⟩
      (true, pos', cand, bmCnt, fM')
  let outSt : St → ℝ := fun st =>
    let fM := st.2.2.2.2.1
    if 2 * fM ≤ m then 1
    else if fM = m then 0
    else binEntropy ((fM : ℝ) / (m : ℝ))
  let A : DetMultiPassStreamAlgo (Fin n) ℝ 2 s :=
    DetMultiPassStreamAlgo.ofFiniteState hcard initSt stepSt outSt
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (show 0 < n by omega)),
      Real.rpow_one]
    exact_mod_cast hn
  refine ⟨A, 1 + Real.logb 2 (n : ℝ), 1, by linarith, le_rfl, by linarith, fun w hw => ?_⟩
  rw [DetMultiPassStreamAlgo.ofFiniteState_eval]
  -- Pass 1 computes `bmRun w`; Pass 2 counts exact `w.count M` for `cand = (bmRun w).1`.
  have hp1_mid : ∀ (u : List (Fin n)) (hu : u.length < m),
      let st := u.foldl (fun acc a => stepSt a acc) initSt
      st.1 = false ∧ st.2.1.1 = u.length ∧ (st.2.2.1, st.2.2.2.1.1) = bmRun u ∧ st.2.2.2.2.1 = 0 := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    | append_singleton u a ih =>
        intro hu
        rw [List.length_append, List.length_singleton] at hu
        obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := u.foldl (fun acc a => stepSt a acc) initSt
        have hnotlast : ¬ (cur.2.1.1 + 1 = m) := by omega
        dsimp only [stepSt]
        simp only [h1, hnotlast, ↓reduceIte, ↓reduceDIte]
        have hbm : bmRun (u ++ [a]) = bmStep (bmRun u) a := by
          unfold bmRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hbm_le : (bmRun (u ++ [a])).2 ≤ m := by
          have := (bmRun_majority_invariant (u ++ [a])).1
          rw [List.length_append, List.length_singleton] at this; omega
        rw [h3]
        refine ⟨trivial, by simp [h2], ?_, h4⟩
        rw [hbm]
        have hmin : min m (bmStep (bmRun u) a).2 = (bmStep (bmRun u) a).2 :=
          Nat.min_eq_right (by rwa [← hbm])
        simp [hmin]
  have hp1 : let st1 := runTypedPasses initSt stepSt w 1
      st1.1 = true ∧ st1.2.2.1 = (bmRun w).1 ∧ st1.2.2.2.2.1 = 0 := by
    have hne : w ≠ [] := by intro h0; rw [h0] at hw; simp at hw; omega
    obtain ⟨u, a, hwa⟩ := list_eq_append_singleton_of_ne_nil hne
    have hulen : u.length + 1 = m := by rw [hwa, List.length_append, List.length_singleton] at hw; exact hw
    obtain ⟨h1, h2, h3, h4⟩ := hp1_mid u (by omega)
    have hfold : runTypedPasses initSt stepSt w 1 = stepSt a (u.foldl (fun acc x => stepSt x acc) initSt) := by
      change w.foldl (fun acc x => stepSt x acc) initSt = _
      rw [hwa, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    set cur := u.foldl (fun acc x => stepSt x acc) initSt
    have hlast : cur.2.1.1 + 1 = m := by omega
    dsimp only [stepSt]
    simp only [h1, hlast, ↓reduceIte, ↓reduceDIte, h3]
    have hbm : bmRun w = bmStep (bmRun u) a := by
      unfold bmRun; rw [hwa, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hbm]; exact ⟨trivial, rfl, h4⟩
  obtain ⟨hp1_b, hp1_cand, hp1_f0⟩ := hp1
  have hp2 : (runTypedPasses initSt stepSt w 2).2.2.2.2.1 =
      match (bmRun w).1 with | none => 0 | some c => w.count c := by
    let st1 := runTypedPasses initSt stepSt w 1
    have hfold2 : ∀ (u : List (Fin n)) (st : St), st.1 = true → u.length + st.2.2.2.2.1 ≤ m →
        (u.foldl (fun acc a => stepSt a acc) st).1 = true ∧
        (u.foldl (fun acc a => stepSt a acc) st).2.2.1 = st.2.2.1 ∧
        (u.foldl (fun acc a => stepSt a acc) st).2.2.2.2.1 =
          st.2.2.2.2.1 + (u.countP fun a => decide (st.2.2.1 = some a)) := by
      intro u
      induction u with
      | nil => intro st htrue _; exact ⟨htrue, rfl, by simp⟩
      | cons a rest ih =>
          intro st htrue hlen
          rw [List.foldl_cons, List.countP_cons]
          have hstep_b : (stepSt a st).1 = true := by dsimp only [stepSt]; simp [htrue]
          have hstep_c : (stepSt a st).2.2.1 = st.2.2.1 := by dsimp only [stepSt]; simp [htrue]
          have hstep_f : (stepSt a st).2.2.2.2.1 =
              st.2.2.2.2.1 + (if decide (st.2.2.1 = some a) then 1 else 0) := by
            dsimp only [stepSt]; simp only [htrue, Bool.true_eq_false, ↓reduceIte]
            by_cases hca : st.2.2.1 = some a
            · have hlt : st.2.2.2.2.1 + 1 ≤ m := by simp at hlen; omega
              simp only [hca, ↓reduceIte, satInc, hlt, ↓reduceDIte, decide_true]
            · simp [hca]
          have hrest := ih (stepSt a st) hstep_b (by simp at hlen; rw [hstep_f]; split_ifs <;> omega)
          refine ⟨hrest.1, hrest.2.1.trans hstep_c, ?_⟩
          rw [hrest.2.2, hstep_c, hstep_f]; split_ifs <;> omega
    have hres := (hfold2 w st1 hp1_b (by rw [hw, hp1_f0]; simp)).2.2
    change (w.foldl (fun acc a => stepSt a acc) st1).2.2.2.2.1 = _
    rw [hres, hp1_f0, zero_add, hp1_cand]
    cases hc : (bmRun w).1 with
    | none => simp
    | some c =>
        dsimp only; rw [List.count_eq_countP]
        congr 1; funext a
        by_cases h : a = c
        · subst h; simp
        · simp [beq_false_of_ne h, show ¬ (some c = some a) from fun h' => h (Option.some.inj h').symm]
  have hsum_freq : ∑ j : Fin n, streamFreq n w j = m := by rw [← hw]; exact sum_list_count_eq_length w
  have hent_bd := empEntropy_le_logb (by omega : 1 ≤ n) (streamFreq n w)
  have hα_pos : 0 < 1 + Real.logb 2 (n : ℝ) := by linarith
  change streamEnt n w / (1 + Real.logb 2 (n : ℝ)) ≤ outSt (runTypedPasses initSt stepSt w 2) ∧
    outSt (runTypedPasses initSt stepSt w 2) ≤ 1 * streamEnt n w
  dsimp only [outSt]
  set fM := (runTypedPasses initSt stepSt w 2).2.2.2.2.1
  rw [one_mul, div_le_iff₀ hα_pos]
  by_cases hnomaj : 2 * fM ≤ m
  · simp only [hnomaj, ↓reduceIte]
    have hall_le : ∀ j : Fin n, 2 * streamFreq n w j ≤ m := by
      intro j
      by_contra hgt; push Not at hgt
      have hbm_inv := (bmRun_majority_invariant w).2 j
      rw [hw] at hbm_inv
      have hcand : (bmRun w).1 = some j := by
        by_contra hne
        simp only [hne, ↓reduceIte, add_zero] at hbm_inv
        change m < 2 * w.count j at hgt; omega
      rw [hcand] at hp2
      change fM = w.count j at hp2; change m < 2 * w.count j at hgt; omega
    have hent_ge1 : (1 : ℝ) ≤ streamEnt n w := by
      unfold streamEnt empEntropy
      have hm0 : m ≠ 0 := by omega
      rw [hsum_freq]; simp only [hm0, ↓reduceIte]
      have hterm : ∀ j : Fin n, (streamFreq n w j : ℝ) ≤
          if streamFreq n w j = 0 then (0 : ℝ)
          else (streamFreq n w j : ℝ) * Real.logb 2 ((m : ℝ) / (streamFreq n w j : ℝ)) := by
        intro j
        by_cases hj : streamFreq n w j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hjpos : (0 : ℝ) < (streamFreq n w j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
          have hge2 : (2 : ℝ) ≤ (m : ℝ) / (streamFreq n w j : ℝ) := by
            rw [le_div_iff₀ hjpos]; exact_mod_cast hall_le j
          have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((m : ℝ) / (streamFreq n w j : ℝ)) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
            exact hge2
          linarith [mul_le_mul_of_nonneg_left hlog1 (le_of_lt hjpos)]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      have hcast : (∑ j : Fin n, (streamFreq n w j : ℝ)) = (m : ℝ) := by rw [← Nat.cast_sum, hsum_freq]
      rw [hcast] at hsum
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (m : ℝ))
      have hcancel : (1 / (m : ℝ)) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hmpos)
      linarith
    exact ⟨by unfold streamEnt; linarith [hent_bd.2], hent_ge1⟩
  · simp only [hnomaj, ↓reduceIte]
    cases hc : (bmRun w).1 with
    | none => rw [hc] at hp2; dsimp only at hp2; omega
    | some M₀ =>
        rw [hc] at hp2
        have hfM_eq : fM = streamFreq n w M₀ := hp2
        by_cases hfull : fM = m
        · simp only [hfull, ↓reduceIte]
          have hent0 : streamEnt n w = 0 := by
            unfold streamEnt empEntropy
            have hm0 : m ≠ 0 := by omega
            rw [hsum_freq]; simp only [hm0, ↓reduceIte]
            have hother0 : ∀ j : Fin n, j ≠ M₀ → streamFreq n w j = 0 := by
              intro j hne; by_contra hpos
              have hle := Finset.add_le_sum (f := streamFreq n w)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ M₀) (Finset.mem_univ j) (Ne.symm hne)
              omega
            have hsum0 : ∑ j : Fin n,
                (if streamFreq n w j = 0 then (0 : ℝ)
                 else (streamFreq n w j : ℝ) * Real.logb 2 ((m : ℝ) / (streamFreq n w j : ℝ))) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              by_cases hj : j = M₀
              · subst hj
                have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
                rw [← hfM_eq, hfull]; simp only [hm0, ↓reduceIte, div_self (ne_of_gt hmpos),
                  Real.logb_one, mul_zero]
              · simp [hother0 j hj]
            rw [hsum0, mul_zero]
          rw [hent0]; simp
        · simp only [hfull, ↓reduceIte]
          have hfM_le : fM ≤ m := by
            rw [hfM_eq, ← hsum_freq]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ M₀)
          have hfM_pos : 0 < streamFreq n w M₀ := by omega
          have hfM_lt : streamFreq n w M₀ < ∑ j : Fin n, streamFreq n w j := by omega
          have hchain := empEntropy_chain_rule (streamFreq n w) M₀ hfM_pos hfM_lt
          rw [hsum_freq, ← hfM_eq] at hchain
          let γ : ℝ := (fM : ℝ) / (m : ℝ)
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          have hγ_half : 1 / 2 < γ := by
            dsimp only [γ]; rw [div_lt_div_iff₀ (by norm_num) hmpos]
            have hlt_m : (m : ℝ) < 2 * (fM : ℝ) := by exact_mod_cast (show m < 2 * fM by omega)
            linarith
          have hγ_lt1 : γ < 1 := by
            dsimp only [γ]; rw [div_lt_one hmpos]; exact_mod_cast (show fM < m by omega)
          have h1γ_pos : 0 < 1 - γ := by linarith
          have hbin_ge : 1 - γ ≤ binEntropy γ := by
            unfold binEntropy
            have hnot : ¬ (γ ≤ 0 ∨ 1 ≤ γ) := by push Not; exact ⟨by linarith, hγ_lt1⟩
            simp only [hnot, ↓reduceIte]
            have hterm1 : 0 ≤ -γ * Real.logb 2 γ := by
              nlinarith [Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith) (le_of_lt hγ_lt1)]
            have hterm2 : 1 - γ ≤ -(1 - γ) * Real.logb 2 (1 - γ) := by
              have hinv_ge2 : (2 : ℝ) ≤ 1 / (1 - γ) := by rw [le_div_iff₀ h1γ_pos]; linarith
              have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / (1 - γ)) := by
                rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
                exact hinv_ge2
              rw [Real.logb_div one_ne_zero (ne_of_gt h1γ_pos), Real.logb_one, zero_sub] at hlog_ge1
              nlinarith
            linarith
          have hf'_bd := empEntropy_le_logb (by omega : 1 ≤ n) (fun j => if j = M₀ then 0 else streamFreq n w j)
          change streamEnt n w ≤ binEntropy γ * (1 + Real.logb 2 (n : ℝ)) ∧
            binEntropy γ ≤ streamEnt n w
          change streamEnt n w =
            binEntropy γ + (1 - γ) * empEntropy (fun j => if j = M₀ then 0 else streamFreq n w j) at hchain
          rw [hchain]
          exact ⟨by linarith [mul_le_mul hbin_ge hf'_bd.2 hf'_bd.1 (by linarith)],
            by linarith [mul_nonneg (le_of_lt h1γ_pos) hf'_bd.1]⟩

/-! ## Section 5: Graph Streams (`Theorem 5.2` `MMSE` & `§5.2` `XCONN` + Gilbert–Varshamov) -/

/-- A bipartite graph `G` with left vertices `Fin t` and right vertices `Fin n`, represented in
the vertex-arrival model by the right-neighborhood `G i ⊆ Fin n` of each left vertex `i`. -/
abbrev BipGraph (t n : Nat) : Type := Fin t → Finset (Fin n)

/-- `M` is a valid matching in bipartite graph `G` if every edge `(i, j) ∈ M` satisfies `j ∈ G i`
and no two distinct edges in `M` share a left or right endpoint. -/
def IsBipMatching {t n : Nat} (G : BipGraph t n) (M : Finset (Fin t × Fin n)) : Prop :=
  (∀ e ∈ M, e.2 ∈ G e.1) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Maximum cardinality of a matching in bipartite graph `G`. -/
noncomputable def bipMaxMatchingSize {t n : Nat} (G : BipGraph t n) : Nat :=
  open Classical in
  ((Finset.univ : Finset (Finset (Fin t × Fin n))).filter (IsBipMatching G)).sup Finset.card

/-- Vertex-arrival stream encoding of bipartite graph `G`: lists `(i, G i)` for `i = 0, ..., t - 1`. -/
def bipVertexStream {t n : Nat} (G : BipGraph t n) : List (Fin t × Finset (Fin n)) :=
  concatStream (fun i (S : Finset (Fin n)) => [(i, S)]) G

/-- Reconstruct a bipartite graph from an arbitrary vertex-arrival stream by taking the union of
received neighborhoods for each left vertex `i`. -/
def bipGraphOfStream {t n : Nat} (w : List (Fin t × Finset (Fin n))) : BipGraph t n :=
  fun i => (w.filter fun e => decide (e.1 = i)).foldr (fun e acc => e.2 ∪ acc) ∅

/-- `bipGraphOfStream (bipVertexStream G) = G`. -/
theorem bipGraphOfStream_bipVertexStream {t n : Nat} (G : BipGraph t n) :
    bipGraphOfStream (bipVertexStream G) = G := funext fun i => by
  unfold bipGraphOfStream bipVertexStream concatStream
  have hflat : ((List.finRange t).flatMap fun j => [(j, G j)]) = (List.finRange t).map fun j => (j, G j) := by
    induction List.finRange t with | nil => rfl | cons a rest ih => simp [ih]
  rw [hflat, List.filter_map]
  have hsub : ∀ l : List (Fin t), l.Nodup → i ∈ l → l.filter (fun j => decide (j = i)) = [i] := fun l => by
    induction l with
    | nil => intro _ h; simp at h
    | cons a rest ih =>
        intro hnd hmem; rw [List.nodup_cons] at hnd; rw [List.filter_cons]
        by_cases ha : a = i
        · subst ha; simp only [decide_true, ↓reduceIte]; congr 1
          rw [List.filter_eq_nil_iff]; intro b hb; simp only [decide_eq_true_eq]
          intro hbi; subst hbi; exact hnd.1 hb
        · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha))
  change (((List.finRange t).filter fun j : Fin t => decide (j = i)).map fun j => (j, G j)).foldr
    (fun e acc => e.2 ∪ acc) ∅ = G i
  rw [hsub (List.finRange t) (List.nodup_finRange t) (List.mem_finRange i)]; simp

/-- Stream statistic `MMSE(w)` = maximum matching size of the vertex-arrival bipartite graph. -/
noncomputable def streamMMSE (t n : Nat) (w : List (Fin t × Finset (Fin n))) : ℝ :=
  (bipMaxMatchingSize (bipGraphOfStream w) : ℝ)

/-- When every left vertex has neighborhood `S`, `bipMaxMatchingSize G ≤ S.card`. -/
theorem bipMaxMatchingSize_le_of_const {t n : Nat} (G : BipGraph t n) (S : Finset (Fin n))
    (hconst : ∀ i : Fin t, G i = S) : bipMaxMatchingSize G ≤ S.card := by
  classical
  unfold bipMaxMatchingSize
  apply Finset.sup_le
  intro M hM
  have hmatch : IsBipMatching G M := (Finset.mem_filter.mp hM).2
  have hsub : M.image Prod.snd ⊆ S := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨e, heM, rfl⟩
    rw [← hconst e.1]
    exact hmatch.1 e heM
  have hinj : Set.InjOn Prod.snd (M : Set (Fin t × Fin n)) := fun e₁ h₁ e₂ h₂ heq =>
    hmatch.2.2 e₁ h₁ e₂ h₂ heq
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- When there exists an injective system of distinct representatives `g : Fin t → Fin n` with
`∀ i, g i ∈ G i`, then `t ≤ bipMaxMatchingSize G`. -/
theorem le_bipMaxMatchingSize_of_dr {t n : Nat} (G : BipGraph t n)
    (g : Fin t → Fin n) (hinj : Function.Injective g) (hmem : ∀ i, g i ∈ G i) :
    t ≤ bipMaxMatchingSize G := by
  classical
  let M : Finset (Fin t × Fin n) := Finset.univ.image fun i : Fin t => (i, g i)
  have hM : IsBipMatching G M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hmem i
    · intro e₁ h₁ e₂ h₂ heq
      rcases Finset.mem_image.mp h₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨i₂, _, rfl⟩
      dsimp at heq; subst heq; rfl
    · intro e₁ h₁ e₂ h₂ heq
      rcases Finset.mem_image.mp h₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨i₂, _, rfl⟩
      dsimp at heq; have := hinj heq; subst this; rfl
  have hcard : M.card = t := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]
  calc t = M.card := hcard.symm
    _ ≤ bipMaxMatchingSize G := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)

/-- **`CK16 Theorem 5.2` (Deterministic Multi-Pass Lower Bound for `MMSE` in Vertex-Arrival Model):**
For every `α ≥ 1`, `n ≥ ⌈4 e α⌉₊`, setting `t = ⌊n / e⌋₊`, every deterministic `p`-pass `s`-space
(`p ≥ 1`) `α`-estimator for `MMSE` on `(Fin t, Fin n)` bipartite vertex-arrival streams satisfies:
`((n / (e α) - 2) * log₂(e) - log₂ n) / 2 ≤ p * s`.
Reduces directly from `thm_5_1_eqDR_nat_lb` (`EQ-DR`)! -/
theorem thm_5_2_mmse_lb (n p s : Nat) {α : ℝ} (hα : 1 ≤ α) (hp : 1 ≤ p)
    (hn : 4 * ⌈Real.exp 1 * α⌉₊ + 8 ≤ n) :
    let t : Nat := ⌊(n : ℝ) / Real.exp 1⌋₊
    ∀ A : DetMultiPassStreamAlgo (Fin t × Finset (Fin n)) ℝ p s,
      IsAlphaEstimator A (streamMMSE t n) α →
      (((n : ℝ) / (Real.exp 1 * α) - 2) * Real.logb 2 (Real.exp 1) - Real.logb 2 (n : ℝ)) / 2 ≤
        (p * s : ℝ) := by
  intro t A hest
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hα_pos : 0 < α := by linarith
  have hn_ge : 4 * (Real.exp 1 * α) + 8 ≤ (n : ℝ) := by
    have h1 : Real.exp 1 * α ≤ (⌈Real.exp 1 * α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 4 * (⌈Real.exp 1 * α⌉₊ : ℝ) + 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith [show 0 < Real.exp 1 * α by positivity]
  have ht_le_ne : (t : ℝ) ≤ (n : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
  have ht_ge_ne : (n : ℝ) / Real.exp 1 - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have ht_ge4α : 4 * α + 1 < (t : ℝ) := by
    have h1 : 4 * α + 2 < (n : ℝ) / Real.exp 1 := by
      rw [lt_div_iff₀ he_pos]
      have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    linarith
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have htn : t ≤ n := by
    have hle : (t : ℝ) ≤ (n : ℝ) := by
      have : (n : ℝ) / Real.exp 1 ≤ (n : ℝ) := div_le_self (le_of_lt hnpos) (by linarith)
      linarith
    exact_mod_cast hle
  -- Choose `w = ⌊(t - 1) / α⌋₊`? Even better: `w = ⌈(t : ℝ) / α⌉₊ - 1`, so `w < t / α`, hence `α * w < t`,
  -- AND `w ≥ t / α - 1 ≥ (n / e - 1) / α - 1 ≥ n / (e α) - 2`!
  let w : Nat := ⌈(t : ℝ) / α⌉₊ - 1
  have hw_lt : (w : ℝ) < (t : ℝ) / α := by
    have ht_div_pos : 0 < (t : ℝ) / α := by positivity
    have hceil_pos : 1 ≤ ⌈(t : ℝ) / α⌉₊ := Nat.ceil_pos.mpr ht_div_pos
    have h1 := Nat.ceil_lt_add_one (le_of_lt ht_div_pos)
    dsimp only [w]
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  have hw_ge : (n : ℝ) / (Real.exp 1 * α) - 2 ≤ (w : ℝ) := by
    have ht_div_pos : 0 < (t : ℝ) / α := by positivity
    have hceil_pos : 1 ≤ ⌈(t : ℝ) / α⌉₊ := Nat.ceil_pos.mpr ht_div_pos
    have hceil_ge : (t : ℝ) / α ≤ (⌈(t : ℝ) / α⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [w]
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hdiv : ((n : ℝ) / Real.exp 1 - 1) / α < (t : ℝ) / α := div_lt_div_of_pos_right ht_ge_ne hα_pos
    have h1α : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα
    have hrew : ((n : ℝ) / Real.exp 1 - 1) / α = (n : ℝ) / (Real.exp 1 * α) - 1 / α := by ring
    linarith
  have hw_pos : 0 < w := by
    have h1 : (2 : ℝ) ≤ (w : ℝ) := by
      have hdiv : (4 : ℝ) ≤ (n : ℝ) / (Real.exp 1 * α) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast (show (0 : ℝ) < (w : ℝ) by linarith)
  have hwt : w < t := by
    have hle : (t : ℝ) / α ≤ (t : ℝ) := div_le_self (Nat.cast_nonneg t) hα
    exact_mod_cast (lt_of_lt_of_le hw_lt hle)
  have hgap : α * (w : ℝ) < (t : ℝ) := by
    have := (lt_div_iff₀ hα_pos).mp hw_lt; linarith
  obtain ⟨D, hcomp, hB, _⟩ := alphaEstimator_separates_gap_lo
    ht2 hp (fun i (S : Finset (Fin n)) => [(i, S)]) A (fun _ => True) (streamMMSE t n)
    hest (Nat.cast_nonneg w) hgap (eqDRFn n t w) (fun _ _ => trivial)
    (fun x hx => by
      unfold eqDRFn at hx
      split_ifs at hx with h1 h2 <;> try simp at hx
      unfold streamMMSE
      change (bipMaxMatchingSize (bipGraphOfStream (bipVertexStream x)) : ℝ) ≤ (w : ℝ)
      rw [bipGraphOfStream_bipVertexStream]
      have hle := bipMaxMatchingSize_le_of_const x (x ⟨0, by omega⟩) (fun i => h1.2 i ⟨0, by omega⟩)
      rw [h1.1 ⟨0, by omega⟩] at hle; exact_mod_cast hle)
    (fun x hx => by
      unfold eqDRFn at hx
      split_ifs at hx with h1 h2 <;> try simp at hx
      rcases h2.2 with ⟨g, hinj, hmem⟩
      unfold streamMMSE
      change (t : ℝ) ≤ (bipMaxMatchingSize (bipGraphOfStream (bipVertexStream x)) : ℝ)
      rw [bipGraphOfStream_bipVertexStream]
      exact_mod_cast le_bipMaxMatchingSize_of_dr x g hinj hmem)
  have hlb := (thm_5_1_eqDR_nat_lb n t w (2 * p * s) hw_pos hwt htn D hcomp hB).2
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlog_ge_e : Real.logb 2 (Real.exp 1) ≤ Real.logb 2 ((n : ℝ) / (t : ℝ)) := by
    apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) he_pos
    rw [le_div_iff₀ htpos]
    have := (le_div_iff₀ he_pos).mp ht_le_ne
    linarith
  have hlogt_le : Real.logb 2 (t : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) htpos (by exact_mod_cast htn)
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := Real.logb_pos (by norm_num) (by linarith)
  have hmul1 : ((n : ℝ) / (Real.exp 1 * α) - 2) * Real.logb 2 (Real.exp 1) ≤
      (w : ℝ) * Real.logb 2 (Real.exp 1) :=
    mul_le_mul_of_nonneg_right hw_ge (le_of_lt hloge_pos)
  have hmul2 : (w : ℝ) * Real.logb 2 (Real.exp 1) ≤ (w : ℝ) * Real.logb 2 ((n : ℝ) / (t : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_ge_e (Nat.cast_nonneg w)
  have hcast : ((2 * p * s : Nat) : ℝ) = 2 * (p * s : ℝ) := by push_cast; ring
  linarith

/-- **Maximal-Matching `2`-Approximation Lemma:**
If `M` is a matching in bipartite graph `G` such that no unmatched left vertex `i` has an
unmatched neighbor `j ∈ G i`, then `M.card ≤ bipMaxMatchingSize G ≤ 2 * M.card`. -/
theorem maximal_bipMatching_two_approx {t n : Nat} (G : BipGraph t n)
    (M : Finset (Fin t × Fin n)) (hM : IsBipMatching G M)
    (hmax : ∀ (i : Fin t) (j : Fin n), j ∈ G i →
      (∃ e ∈ M, e.1 = i) ∨ (∃ e ∈ M, e.2 = j)) :
    M.card ≤ bipMaxMatchingSize G ∧ bipMaxMatchingSize G ≤ 2 * M.card := by
  classical
  constructor
  · exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  · unfold bipMaxMatchingSize
    apply Finset.sup_le
    intro M' hM'
    have hmatch' : IsBipMatching G M' := (Finset.mem_filter.mp hM').2
    -- Every edge `e' ∈ M'` hits either a left endpoint of `M` or a right endpoint of `M`.
    have hsub : M' ⊆ (M'.filter fun e' => ∃ e ∈ M, e.1 = e'.1) ∪
        (M'.filter fun e' => ∃ e ∈ M, e.2 = e'.2) := by
      intro e' he'
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hmax e'.1 e'.2 (hmatch'.1 e' he') with hL | hR
      · exact Or.inl ⟨he', hL⟩
      · exact Or.inr ⟨he', hR⟩
    have hcardL : (M'.filter fun e' => ∃ e ∈ M, e.1 = e'.1).card ≤ M.card := by
      have hsubL : (M'.filter fun e' => ∃ e ∈ M, e.1 = e'.1).image Prod.fst ⊆ M.image Prod.fst := fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨e', he', rfl⟩
        rcases (Finset.mem_filter.mp he').2 with ⟨e, heM, hei⟩; exact Finset.mem_image.mpr ⟨e, heM, hei⟩
      rw [← Finset.card_image_of_injOn (f := Prod.fst) fun e₁ h₁ e₂ h₂ heq =>
        hmatch'.2.1 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 heq]
      exact (Finset.card_le_card hsubL).trans Finset.card_image_le
    have hcardR : (M'.filter fun e' => ∃ e ∈ M, e.2 = e'.2).card ≤ M.card := by
      have hsubR : (M'.filter fun e' => ∃ e ∈ M, e.2 = e'.2).image Prod.snd ⊆ M.image Prod.snd := fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨e', he', rfl⟩
        rcases (Finset.mem_filter.mp he').2 with ⟨e, heM, hej⟩; exact Finset.mem_image.mpr ⟨e, heM, hej⟩
      rw [← Finset.card_image_of_injOn (f := Prod.snd) fun e₁ h₁ e₂ h₂ heq =>
        hmatch'.2.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 heq]
      exact (Finset.card_le_card hsubR).trans Finset.card_image_le
    calc M'.card ≤ ((M'.filter fun e' => ∃ e ∈ M, e.1 = e'.1) ∪ (M'.filter fun e' => ∃ e ∈ M, e.2 = e'.2)).card :=
          Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ M.card + M.card := Nat.add_le_add hcardL hcardR
      _ = 2 * M.card := by omega

/-- **Matching 1-Pass Deterministic `2`-Estimator Upper Bound for `MMSE` (`CK16 §5.1`):**
In the bipartite vertex-arrival model (`V₁ = Fin t`, `V₂ = Fin n`), maintaining the matched
right-vertex bitvector `Fin n → Bool` gives a `1`-pass deterministic `n`-bit `2`-estimator for
`MMSE` across all vertex-arrival streams `bipVertexStream G`. -/
theorem mmse_one_pass_two_approx_ub (t n : Nat) :
    ∃ A : DetMultiPassStreamAlgo (Fin t × Finset (Fin n)) ℝ 1 n,
      IsAlphaEstimatorOn A (fun w => ∃ G : BipGraph t n, w = bipVertexStream G) (streamMMSE t n) 2 := by
  classical
  -- Greedy vertex-arrival matching: if `S` has an unmatched right vertex `j`, mark the first one matched!
  let stepBit : (Fin t × Finset (Fin n)) → (Fin n → Bool) → (Fin n → Bool) := fun e matched =>
    match (List.finRange n).find? (fun j : Fin n => decide (j ∈ e.2 ∧ matched j = false)) with
    | none => matched
    | some j₀ => fun j => if j = j₀ then true else matched j
  let A : DetMultiPassStreamAlgo (Fin t × Finset (Fin n)) ℝ 1 n :=
    { init := fun _ => false
      step := stepBit
      out := fun matched => ((Finset.univ.filter fun j : Fin n => matched j = true).card : ℝ) }
  refine ⟨A, 2, 1, by norm_num, le_rfl, by norm_num, fun w ⟨G, hG⟩ => ?_⟩
  subst hG
  -- Ghost-matching induction over prefixes of `List.finRange t`!
  have hinv : ∀ (l : List (Fin t)), l.Nodup →
      ∃ M : Finset (Fin t × Fin n),
        IsBipMatching G M ∧
        (∀ e ∈ M, e.1 ∈ l) ∧
        (∀ j : Fin n, A.runWord (fun _ => false) (l.map fun i => (i, G i)) j = true ↔
          ∃ e ∈ M, e.2 = j) ∧
        (∀ i ∈ l, ∀ j ∈ G i, (∃ e ∈ M, e.1 = i) ∨ (∃ e ∈ M, e.2 = j)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
        intro _
        exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp, fun _ => by simp [DetMultiPassStreamAlgo.runWord, A],
          fun _ h => by simp at h⟩
    | append_singleton u i ih =>
        intro hnd
        have hnd_u : u.Nodup := by
          have := (List.nodup_append.mp hnd).1; exact this
        have hi_not_u : i ∉ u := by
          intro hmem
          exact (List.nodup_append.mp hnd).2.2 i hmem i (List.mem_singleton_self i) rfl
        obtain ⟨M, hM, hM_u, hmatch_iff, hmax_u⟩ := ih hnd_u
        let st := A.runWord (fun _ => false) (u.map fun r => (r, G r))
        have hrun_eq : A.runWord (fun _ => false) ((u ++ [i]).map fun r => (r, G r)) = stepBit (i, G i) st := by
          rw [List.map_append, List.map_singleton, A.runWord_append]; rfl
        rw [hrun_eq]
        dsimp only [stepBit]
        cases hfind : (List.finRange n).find? (fun j : Fin n => decide (j ∈ G i ∧ st j = false)) with
        | none =>
            refine ⟨M, hM, fun e he => List.mem_append_left _ (hM_u e he), hmatch_iff, ?_⟩
            intro r hr j hj
            rw [List.mem_append, List.mem_singleton] at hr
            rcases hr with hru | rfl
            · exact hmax_u r hru j hj
            · right
              have hnot := List.find?_eq_none.mp hfind j (List.mem_finRange j)
              simp only [decide_eq_true_eq, not_and] at hnot
              have hst_true : st j = true := by
                cases h : st j
                · exact absurd h (hnot hj)
                · rfl
              exact (hmatch_iff j).mp hst_true
        | some j₀ =>
            have hspec := List.find?_some hfind
            simp only [decide_eq_true_eq] at hspec
            have hj₀G : j₀ ∈ G i := hspec.1
            have hj₀_free : st j₀ = false := hspec.2
            have hj₀_notM : ∀ e ∈ M, e.2 ≠ j₀ := fun e he hEq => by
              have ht : st j₀ = true := (hmatch_iff j₀).mpr ⟨e, he, hEq⟩
              rw [hj₀_free] at ht; simp at ht
            have hi_notM : ∀ e ∈ M, e.1 ≠ i := fun e he hEq => hi_not_u (hEq ▸ hM_u e he)
            let M' := insert (i, j₀) M
            refine ⟨M', ?_, ?_, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_⟩
              · intro e he
                rcases Finset.mem_insert.mp he with rfl | heM
                · exact hj₀G
                · exact hM.1 e heM
              · intro e₁ h₁ e₂ h₂ hEq
                rcases Finset.mem_insert.mp h₁ with rfl | h₁M <;>
                rcases Finset.mem_insert.mp h₂ with rfl | h₂M
                · rfl
                · exact absurd hEq.symm (hi_notM e₂ h₂M)
                · exact absurd hEq (hi_notM e₁ h₁M)
                · exact hM.2.1 e₁ h₁M e₂ h₂M hEq
              · intro e₁ h₁ e₂ h₂ hEq
                rcases Finset.mem_insert.mp h₁ with rfl | h₁M <;>
                rcases Finset.mem_insert.mp h₂ with rfl | h₂M
                · rfl
                · exact absurd hEq.symm (hj₀_notM e₂ h₂M)
                · exact absurd hEq (hj₀_notM e₁ h₁M)
                · exact hM.2.2 e₁ h₁M e₂ h₂M hEq
            · intro e he
              rcases Finset.mem_insert.mp he with rfl | heM
              · exact List.mem_append_right _ (List.mem_singleton_self i)
              · exact List.mem_append_left _ (hM_u e heM)
            · intro j
              by_cases hj : j = j₀
              · subst hj
                simp only [↓reduceIte, true_iff]
                exact ⟨(i, j), Finset.mem_insert_self _ _, rfl⟩
              · simp only [hj, ↓reduceIte]
                dsimp only [st]; rw [hmatch_iff j]
                constructor
                · rintro ⟨e, heM, hEq⟩; exact ⟨e, Finset.mem_insert_of_mem heM, hEq⟩
                · rintro ⟨e, heM', hEq⟩
                  rcases Finset.mem_insert.mp heM' with hEq' | heM
                  · exact absurd (by rw [hEq'] at hEq; exact hEq.symm) hj
                  · exact ⟨e, heM, hEq⟩
            · intro r hr j hj
              rw [List.mem_append, List.mem_singleton] at hr
              rcases hr with hru | rfl
              · rcases hmax_u r hru j hj with ⟨e, heM, h1⟩ | ⟨e, heM, h2⟩
                · exact Or.inl ⟨e, Finset.mem_insert_of_mem heM, h1⟩
                · exact Or.inr ⟨e, Finset.mem_insert_of_mem heM, h2⟩
              · exact Or.inl ⟨(r, j₀), Finset.mem_insert_self _ _, rfl⟩
  obtain ⟨M, hM, _, hmatch_iff, hmax⟩ := hinv (List.finRange t) (List.nodup_finRange t)
  have hflat : bipVertexStream G = (List.finRange t).map fun i => (i, G i) := by
    unfold bipVertexStream concatStream
    induction List.finRange t with
    | nil => rfl
    | cons a rest ih => simp [ih]
  have hcard_eq : (Finset.univ.filter fun j : Fin n =>
        A.runWord (fun _ => false) (bipVertexStream G) j = true).card = M.card := by
    rw [hflat]
    have hfilt_eq : (Finset.univ.filter fun j : Fin n =>
          A.runWord (fun _ => false) ((List.finRange t).map fun i => (i, G i)) j = true) =
        M.image Prod.snd := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmatch_iff j]
    rw [hfilt_eq]
    exact Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ hEq => hM.2.2 e₁ h₁ e₂ h₂ hEq
  have happrox := maximal_bipMatching_two_approx G M hM (fun i j hj => hmax i (List.mem_finRange i) j hj)
  unfold streamMMSE
  rw [bipGraphOfStream_bipVertexStream]
  have heval : A.eval (bipVertexStream G) = (M.card : ℝ) := by
    change ((Finset.univ.filter fun j : Fin n =>
      A.runWord (fun _ => false) (bipVertexStream G) j = true).card : ℝ) = (M.card : ℝ)
    rw [hcard_eq]
  rw [heval, one_mul, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact ⟨by exact_mod_cast (show bipMaxMatchingSize G ≤ M.card * 2 by omega), by exact_mod_cast happrox.1⟩

end PNP.CK16DetStreamingAndGraphBoundsTheorem
