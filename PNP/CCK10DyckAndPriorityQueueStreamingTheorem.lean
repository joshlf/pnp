/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import PNP.CCK10MultiAIDirectSumCore
import PNP.CS63DyckAndCFGCore

/-!
# Streaming Lower and Upper Bounds for Dyck(2), Priority Queues, and Stacks (`CCK10` §4, `MMN10` §4)

This module formalizes Section 4 of Amit Chakrabarti, Graham Cormode, Ranganath Kondapally,
and Andrew McGregor, *"Information Cost Tradeoffs for Augmented Index and Streaming Language
Recognition"*, *FOCS 2010* (`https://doi.org/10.1109/focs.2010.44`), *SICOMP 2013*
(`https://doi.org/10.1137/100816481`), `https://arxiv.org/abs/1004.3304v1`, together with the
inline Section 4 Dyck embedding of Frédéric Magniez, Claire Mathieu, and Ashwin Nayak,
*"Recognizing well-parenthesized expressions in the streaming model"*, *STOC 2010*
(`https://doi.org/10.1145/1806689.1806727`), *SICOMP* (`https://doi.org/10.1137/130926122`),
`https://arxiv.org/abs/0911.3291v1`:

1. **Streaming Recognizers & Segmented Reduction (`Section 1`):**
   - Defines randomized `p`-pass `s`-bit streaming algorithms `StreamAlg Sym p s` over finite
     alphabets and proves a generic zero-overhead reduction `segmentedStreamToMultiAI` turning
     any `MULTI-AI_{m,n}` segment encoding into a public-coin `MultiAIPubProto m n p s` protocol.
2. **Inline `MMN10 §4` Embedding into `Dyck 2` (`Section 2`):**
   - Formalizes `mmn10SegA`, `mmn10SegB`, `mmn10BackA`, and `mmn10Word` on
     `CS63DyckAndCFGCore.Bracket 2`, proving exact length `4 * m * n` and
     `Dyck 2 (mmn10Word x k c) ↔ multiAIFn x k c = false`.
3. **Online `Dyck 2 → PQ` (`Lemma 4.3`), `Theorem 4.4`, & `Theorem 4.11` (`Section 3`):**
   - Defines `PQOp`, `ValidPQ`, `ValidPQBounded`, and `pqKey N h tag := 2 * N - 2 * h - tag.1`,
     proving `Lemma 4.3` (`lem_4_3_dyck_to_pq`: `Dyck 2 w ↔ ValidPQBounded (4 * N) (dyckToPQ N w)`
     for `w.length ≤ N`), `Theorem 4.4` (`p * s = Ω(√N)` for both `DYCK(2)` and `PQ(N)`), and
     `Theorem 4.11` (`p * s = Ω(√N)` for `STACK(2)`).

*(The companion exact `PQ-CHECK`/`SUB-CHECK` equivalence and `ZMod p` randomized streaming
upper bound `Theorem 4.5` are formalized in `PNP.CCK10PQStreamingCheckTheorem`.)*
-/

set_option autoImplicit false

namespace PNP.CCK10DyckAndPriorityQueueStreamingTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.CCK10AugmentedIndexInfoCostCore
open PNP.CCK10MultiAIDirectSumCore
open PNP.CS63DyckAndCFGCore

private theorem ite_tt {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [eq_true h, ↓reduceIte]

private theorem ite_ff {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [eq_false h, ↓reduceIte]

/-! ## Section 1: Streaming Recognizers & Segmented `MULTI-AI` Reduction -/

section StreamingCore

/-- A randomized `p`-pass `s`-bit streaming algorithm over symbol alphabet `Sym`. Each pass
scans the input word left-to-right starting from the previous pass's `s`-bit memory state
(initialized to all `false` before pass `0`). -/
structure StreamAlg (Sym : Type) (p s : Nat) : Type 1 where
  -- Randomness space.
  Coin : Type
  -- Fintype witness for `Coin`.
  [coinFintype : Fintype Coin]
  -- Nonemptiness witness for `Coin`.
  [coinNe : Nonempty Coin]
  -- Coin probability distribution.
  coinDist : ProbDist Coin
  -- Transition function reading one stream symbol and updating `s`-bit memory.
  step : Coin → Sym → (Fin s → Bool) → (Fin s → Bool)
  -- Final decision function applied after `p` passes.
  out : Coin → (Fin s → Bool) → Bool

attribute [instance] StreamAlg.coinFintype StreamAlg.coinNe

/-- Runs a single streaming pass over word `w` from state `st` under randomness `coin`. -/
def StreamAlg.runWord {Sym : Type} {p s : Nat} (A : StreamAlg Sym p s) (coin : A.Coin)
    (st : Fin s → Bool) (w : List Sym) : Fin s → Bool :=
  w.foldl (fun acc σ => A.step coin σ acc) st

/-- `StreamAlg.runWord` distributes over word concatenation. -/
theorem StreamAlg.runWord_append {Sym : Type} {p s : Nat} (A : StreamAlg Sym p s) (coin : A.Coin)
    (st : Fin s → Bool) (u v : List Sym) :
    A.runWord coin st (u ++ v) = A.runWord coin (A.runWord coin st u) v :=
  List.foldl_append

/-- Runs `t` full passes over word `w` starting from the all-`false` memory state. -/
def StreamAlg.runPassesAux {Sym : Type} {p s : Nat} (A : StreamAlg Sym p s) (coin : A.Coin)
    (w : List Sym) : Nat → Fin s → Bool
  | 0 => fun _ => false
  | t + 1 => A.runWord coin (A.runPassesAux coin w t) w

/-- Memory state of `A` after `p` passes on `w` under randomness `coin`. -/
def StreamAlg.runPasses {Sym : Type} {p s : Nat} (A : StreamAlg Sym p s) (coin : A.Coin)
    (w : List Sym) : Fin s → Bool :=
  A.runPassesAux coin w p

/-- Final Boolean output of `A` on word `w` under randomness `coin`. -/
def StreamAlg.evalOut {Sym : Type} {p s : Nat} (A : StreamAlg Sym p s) (w : List Sym)
    (coin : A.Coin) : Bool :=
  A.out coin (A.runPasses coin w)

/-- Worst-case error at most `ε` for `A` recognizing language `L` on streams of length `N`. -/
noncomputable def StreamAlg.SolvesLangWithErr {Sym : Type} {p s : Nat} (A : StreamAlg Sym p s)
    (L : List Sym → Prop) (N : Nat) (ε : ℝ) : Prop :=
  open Classical in
  ∀ w : List Sym, w.length = N →
    probEvent A.coinDist (fun coin => A.evalOut w coin ≠ decide (L w)) ≤ ε

/-- A segmented `MULTI-AI_{m,n}` reduction embeds `(x, y)` into an `m`-block forward sweep
followed by a reverse-ordered `m`-block backward sweep of stream symbols. -/
def segFwdWord {Sym : Type} {m n : Nat}
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) : List Sym :=
  (List.finRange m).flatMap fun i => segAFwd i (x i) ++ segBFwd i (y i)

/-- Backward sweep over segments `m - 1, m - 2, ..., 0`. -/
def segBackWord {Sym : Type} {m n : Nat}
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (x : Fin m → Fin n → Bool) : List Sym :=
  (List.finRange m).reverse.flatMap fun i => segABack i (x i)

/-- Full streaming input generated by a segmented `MULTI-AI_{m,n}` reduction. -/
def segFullWord {Sym : Type} {m n : Nat}
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) : List Sym :=
  segFwdWord segAFwd segBFwd x y ++ segBackWord segABack x

/-- Public-coin `MultiAIPubProto m n p s` simulating a `p`-pass `s`-bit streaming algorithm `A`
on `segFullWord segAFwd segBFwd segABack x y` (optionally flipping final output bit when the
target language accepts iff `multiAIFn = false`). -/
def segmentedStreamToMultiAI {Sym : Type} {m n p s : Nat}
    (A : StreamAlg Sym p s)
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (flipOut : Bool) : MultiAIPubProto m n p s where
  Coin := A.Coin
  coinDist := A.coinDist
  stepAFwd _ i x_i coin st := A.runWord coin st (segAFwd i x_i)
  stepBFwd _ i y_i coin st := A.runWord coin st (segBFwd i y_i)
  stepABack _ i x_i coin st := A.runWord coin st (segABack i x_i)
  outA0 _ coin st := xor flipOut (A.out coin st)

private theorem runFwdRange_segmented_aux {Sym : Type} {m n p s : Nat}
    (A : StreamAlg Sym p s)
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (flipOut : Bool) (r : Fin p)
    (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : A.Coin) :
    ∀ (k : Nat) (_hk : k ≤ m) (lo : Nat) (_hlo : lo + k = m) (st : Fin s → Bool),
      runFwdRange (segmentedStreamToMultiAI A segAFwd segBFwd segABack flipOut) r x y coin lo k st =
        A.runWord coin st
          (((List.finRange m).drop lo |>.take k).flatMap fun i =>
            segAFwd i (x i) ++ segBFwd i (y i)) := by
  intro k
  induction k with
  | zero =>
    intro _ lo _ st
    simp [runFwdRange, StreamAlg.runWord]
  | succ k' ih =>
    intro hk lo hlo st
    have hlt : lo < m := by omega
    dsimp only [runFwdRange]
    simp only [hlt, ↓reduceDIte]
    have hstep := ih (by omega) (lo + 1) (by omega)
      ((segmentedStreamToMultiAI A segAFwd segBFwd segABack flipOut).stepBFwd r ⟨lo, hlt⟩
        (y ⟨lo, hlt⟩) coin
        ((segmentedStreamToMultiAI A segAFwd segBFwd segABack flipOut).stepAFwd r ⟨lo, hlt⟩
          (x ⟨lo, hlt⟩) coin st))
    rw [hstep]
    have hdrop : (List.finRange m).drop lo = ⟨lo, hlt⟩ :: (List.finRange m).drop (lo + 1) := by
      have hlen : lo < (List.finRange m).length := by simp [hlt]
      rw [← List.getElem_cons_drop hlen]
      simp [List.getElem_finRange]
    rw [hdrop, List.take_succ_cons, List.flatMap_cons, StreamAlg.runWord_append]
    dsimp only [segmentedStreamToMultiAI]
    simp only [← StreamAlg.runWord_append, List.append_assoc]

private theorem runBackDown_segmented_aux {Sym : Type} {m n p s : Nat}
    (A : StreamAlg Sym p s)
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (flipOut : Bool) (r : Fin p)
    (x : Fin m → Fin n → Bool) (coin : A.Coin) :
    ∀ (len : Nat) (_hlen : len ≤ m) (st : Fin s → Bool),
      runBackDown (segmentedStreamToMultiAI A segAFwd segBFwd segABack flipOut) r x coin len st =
        A.runWord coin st
          (((List.finRange m).take len).reverse.flatMap fun i => segABack i (x i)) := by
  intro len
  induction len with
  | zero =>
    intro _ st
    simp [runBackDown, StreamAlg.runWord]
  | succ len' ih =>
    intro hlen st
    have hlt : len' < m := by omega
    dsimp only [runBackDown]
    simp only [hlt, ↓reduceDIte]
    rw [ih (by omega)]
    have htake : (List.finRange m).take (len' + 1) =
        (List.finRange m).take len' ++ [⟨len', hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlt])]
      simp [List.getElem_finRange]
    rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, StreamAlg.runWord_append]
    rfl

/-- Exact simulation theorem: `segmentedStreamToMultiAI` executes `A` on `segFullWord` pass by
pass and matches `xor flipOut (A.evalOut ... coin)`. -/
theorem segmentedStreamToMultiAI_evalOut {Sym : Type} {m n p s : Nat} [NeZero m]
    (A : StreamAlg Sym p s)
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (flipOut : Bool) (x : Fin m → Fin n → Bool) (y : Fin m → BobView n) (coin : A.Coin) :
    (segmentedStreamToMultiAI A segAFwd segBFwd segABack flipOut).evalOut x y coin =
      xor flipOut (A.evalOut (segFullWord segAFwd segBFwd segABack x y) coin) := by
  let Q := segmentedStreamToMultiAI A segAFwd segBFwd segABack flipOut
  have htake_m : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  have hst : ∀ (t : Nat) (ht : t ≤ p),
      (runRoundsAux Q x y coin t).2 =
        A.runPassesAux coin (segFullWord segAFwd segBFwd segABack x y) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t' ih =>
      intro ht
      have hlt : t' < p := by omega
      dsimp only [runRoundsAux, StreamAlg.runPassesAux]
      simp only [hlt, ↓reduceDIte]
      rw [ih (by omega)]
      have hfwd : runFwdRange Q ⟨t', hlt⟩ x y coin 0 m
          (A.runPassesAux coin (segFullWord segAFwd segBFwd segABack x y) t') =
          A.runWord coin (A.runPassesAux coin (segFullWord segAFwd segBFwd segABack x y) t')
            (segFwdWord segAFwd segBFwd x y) := by
        simpa [segFwdWord, htake_m] using runFwdRange_segmented_aux A segAFwd segBFwd segABack flipOut
          ⟨t', hlt⟩ x y coin m (le_refl m) 0 (by omega)
          (A.runPassesAux coin (segFullWord segAFwd segBFwd segABack x y) t')
      have hback : runBackDown Q ⟨t', hlt⟩ x coin m
          (A.runWord coin (A.runPassesAux coin (segFullWord segAFwd segBFwd segABack x y) t')
            (segFwdWord segAFwd segBFwd x y)) =
          A.runWord coin
            (A.runWord coin (A.runPassesAux coin (segFullWord segAFwd segBFwd segABack x y) t')
              (segFwdWord segAFwd segBFwd x y))
            (segBackWord segABack x) := by
        simpa [segBackWord, htake_m] using runBackDown_segmented_aux A segAFwd segBFwd segABack flipOut
          ⟨t', hlt⟩ x coin m (le_refl m) _
      rw [hfwd, hback, ← StreamAlg.runWord_append]
      rfl
  unfold MultiAIPubProto.evalOut StreamAlg.evalOut StreamAlg.runPasses
  rw [hst p (le_refl p)]
  rfl

/-- Master streaming lower bound from any segmented `MULTI-AI_{m,n}` reduction into language `L`
whose YES-instances correspond to `multiAIFn x k c = false`. -/
theorem segmentedStream_multiAI_lb {Sym : Type} {m n p s N : Nat} [NeZero m] [NeZero n]
    (hm_le : n ≤ m) (hn_ge : 2 ^ 9600 ≤ n) (hnN : n ≤ N)
    (L : List Sym → Prop)
    (segAFwd : Fin m → (Fin n → Bool) → List Sym)
    (segBFwd : Fin m → BobView n → List Sym)
    (segABack : Fin m → (Fin n → Bool) → List Sym)
    (hlen : ∀ (x : Fin m → Fin n → Bool) (k : Fin m → Fin n) (c : Fin m → Bool),
      (segFullWord segAFwd segBFwd segABack x
        (fun i => bobView (x i) (k i) (c i))).length = N)
    (hiff : ∀ (x : Fin m → Fin n → Bool) (k : Fin m → Fin n) (c : Fin m → Bool),
      L (segFullWord segAFwd segBFwd segABack x
        (fun i => bobView (x i) (k i) (c i))) ↔ multiAIFn x k c = false)
    (A : StreamAlg Sym p s)
    (hA : A.SolvesLangWithErr L N (1 / (Real.logb 2 N) ^ 2)) :
    (1 / 4800 : ℝ) * (n : ℝ) ≤ (p * s : ℝ) := by
  classical
  let Q := segmentedStreamToMultiAI A segAFwd segBFwd segABack true
  let Qpriv : MultiAIPrivProto m n p s :=
    { PubCoin := Q.Coin
      pubDist := Q.coinDist
      PrivA := fun _ => Unit
      distA := fun _ => diracProbDist ()
      PrivB := fun _ => Unit
      distB := fun _ => diracProbDist ()
      stepAFwd := fun r i x_i c _ st => Q.stepAFwd r i x_i c st
      stepBFwd := fun r i y_i c _ st => Q.stepBFwd r i y_i c st
      stepABack := fun r i x_i c _ st => Q.stepABack r i x_i c st
      outA0 := fun x0 c _ st => Q.outA0 x0 c st }
  have hQ_err : Qpriv.SolvesWithErr (1 / (Real.logb 2 n) ^ 2) := by
    intro x k c
    let y : Fin m → BobView n := fun i => bobView (x i) (k i) (c i)
    let w := segFullWord segAFwd segBFwd segABack x y
    have hw_err : probEvent A.coinDist (fun coin => A.evalOut w coin ≠ decide (L w)) ≤
        1 / (Real.logb 2 N) ^ 2 := by
      simpa [StreamAlg.SolvesLangWithErr] using hA w (hlen x k c)
    have hL_dec : decide (L w) = !(multiAIFn x k c) := by
      cases hma : multiAIFn x k c
      · simp only [Bool.not_false, decide_eq_true_eq]
        exact (hiff x k c).mpr hma
      · simp only [Bool.not_true, decide_eq_false_iff_not]
        intro hL
        have h1 := (hiff x k c).mp hL
        rw [h1] at hma; cases hma
    have hproj_eq : probEvent Qpriv.toPub.coinDist (fun coin =>
        Qpriv.toPub.evalOut x y coin ≠ multiAIFn x k c) =
        probEvent A.coinDist (fun coin => A.evalOut w coin ≠ decide (L w)) := by
      unfold probEvent
      let eUnit : (A.Coin × ((Fin m → Unit) × (Fin m → Unit))) ≃ A.Coin :=
        { toFun := fun z => z.1
          invFun := fun c => (c, (fun _ => (), fun _ => ()))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun _ => rfl }
      change (∑ ω : A.Coin × ((Fin m → Unit) × (Fin m → Unit)),
          if Qpriv.toPub.evalOut x y ω ≠ multiAIFn x k c then Qpriv.toPub.coinDist.p ω else 0) = _
      rw [← eUnit.symm.sum_comp]
      refine Finset.sum_congr rfl fun coin _ => ?_
      change (if Qpriv.toPub.evalOut x y (coin, (fun _ => (), fun _ => ())) ≠ multiAIFn x k c then
          Qpriv.toPub.coinDist.p (coin, (fun _ => (), fun _ => ())) else 0) = _
      have hp_eq : Qpriv.toPub.coinDist.p (coin, (fun _ => (), fun _ => ())) = A.coinDist.p coin := by
        simp [Qpriv, MultiAIPrivProto.toPub, prodProbDist, piProbDist, diracProbDist, Q]
        rfl
      have hout_eq : Qpriv.toPub.evalOut x y (coin, (fun _ => (), fun _ => ())) =
          Q.evalOut x y coin := by
        have haux : ∀ t : Nat,
            (runRoundsAux Qpriv.toPub x y (coin, (fun _ => (), fun _ => ())) t).2 =
              (runRoundsAux Q x y coin t).2 := by
          intro t
          induction t with
          | zero => rfl
          | succ t' ih =>
            dsimp only [runRoundsAux]
            by_cases ht : t' < p
            · simp only [ht, ↓reduceDIte]
              have hfwd : ∀ (a b : Nat) (st : Fin s → Bool),
                  runFwdRange Qpriv.toPub ⟨t', ht⟩ x y (coin, (fun _ => (), fun _ => ())) a b st =
                    runFwdRange Q ⟨t', ht⟩ x y coin a b st := by
                intro a b st
                induction b generalizing a st with
                | zero => rfl
                | succ b' ihb =>
                  dsimp only [runFwdRange]
                  split_ifs <;> [exact ihb _ _; rfl]
              have hback : ∀ (l : Nat) (st : Fin s → Bool),
                  runBackDown Qpriv.toPub ⟨t', ht⟩ x (coin, (fun _ => (), fun _ => ())) l st =
                    runBackDown Q ⟨t', ht⟩ x coin l st := by
                intro l st
                induction l generalizing st with
                | zero => rfl
                | succ l' ihl =>
                  dsimp only [runBackDown]
                  split_ifs <;> exact ihl _
              rw [ih, hfwd, hback]
            · simp only [ht, ↓reduceDIte]
              exact ih
        unfold MultiAIPubProto.evalOut
        rw [haux p]
        rfl
      have hne_iff : (Qpriv.toPub.evalOut x y (coin, (fun _ => (), fun _ => ())) ≠ multiAIFn x k c) ↔
          (A.evalOut w coin ≠ decide (L w)) := by
        rw [hout_eq, segmentedStreamToMultiAI_evalOut, hL_dec]
        cases A.evalOut w coin <;> cases multiAIFn x k c <;> decide
      by_cases hcond : A.evalOut w coin ≠ decide (L w)
      · have hcond' := hne_iff.mpr hcond
        simp only [eq_true hcond', eq_true hcond, ↓reduceIte, hp_eq]
      · have hcond' : ¬ (Qpriv.toPub.evalOut x y (coin, (fun _ => (), fun _ => ())) ≠
            multiAIFn x k c) := fun h => hcond (hne_iff.mp h)
        simp only [eq_false hcond', eq_false hcond, ↓reduceIte]
    have hlog_pos : 0 < Real.logb 2 n := by
      have hn_ge_real : (2 : ℝ) ^ 9600 ≤ (n : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hn_ge
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have h1 : (2 : ℝ) ≤ (n : ℝ) :=
        le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1)
          (le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 9600)) hn_ge_real)
      have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h1
      calc (0 : ℝ) < Real.log 2 / Real.log 2 := div_pos h2pos h2pos
        _ ≤ Real.log n / Real.log 2 := div_le_div_of_nonneg_right hle h2pos.le
        _ = Real.logb 2 n := rfl
    have hlog_le : Real.logb 2 n ≤ Real.logb 2 N := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hN_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      exact div_le_div_of_nonneg_right (Real.log_le_log hn_pos hN_le) (Real.log_pos (by norm_num)).le
    have hinv_le : 1 / (Real.logb 2 N) ^ 2 ≤ 1 / (Real.logb 2 n) ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hlog_pos)
      exact pow_le_pow_left₀ hlog_pos.le hlog_le 2
    rw [hproj_eq]
    exact le_trans hw_err hinv_le
  have hlb := thm_3_1_multi_ai_lb hn_ge Qpriv hQ_err
  have hmin : min (m : ℝ) (n : ℝ) = (n : ℝ) := min_eq_right (by exact_mod_cast hm_le)
  rwa [hmin] at hlb

end StreamingCore

/-! ## Section 2: Inline `MMN10 §4` Embedding into `CS63DyckAndCFGCore.Dyck 2` -/

section MMN10Embedding

/-- Encodes Boolean bits `false ↦ 0`, `true ↦ 1` into `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0

/-- `boolToFin2` is injective. -/
theorem boolToFin2_inj : Function.Injective boolToFin2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [boolToFin2]

/-- Encodes a bit vector `x : Fin n → Bool` as a Dyck stack fragment `[x(0), ..., x(n-1)]`. -/
def encodeVec {n : Nat} (x : Fin n → Bool) : List (Fin 2) :=
  (List.finRange n).map fun t => boolToFin2 (x t)

/-- Forward segment of Alice `A_i` in `MMN10 §4`: opens brackets `x(n-1), ..., x(0)`, pushing
`encodeVec x` on top of the current stack. -/
def mmn10SegA {n : Nat} (x : Fin n → Bool) : List (Bracket 2) :=
  (List.finRange n).reverse.map fun t => openB (boolToFin2 (x t))

/-- Backward segment of Alice `A_i` in `MMN10 §4`: closes brackets `x(0), ..., x(n-1)`. -/
def mmn10BackA {n : Nat} (x : Fin n → Bool) : List (Bracket 2) :=
  (List.finRange n).map fun t => closeB (boolToFin2 (x t))

/-- Forward segment of Bob `B_i` in `MMN10 §4`: pops `x(0..k-1)` using Bob's view prefix,
checks `x(k) = c` via `closeB c`, re-pushes `c` and `x(k-1..0)`, and appends `(n - 1 - k)`
canceling `[openB 0, closeB 0]` pairs so every `y` produces constant length `2 * n`. -/
def mmn10SegB {n : Nat} (y : BobView n) : List (Bracket 2) :=
  let prefClose := (List.finRange y.1.1).map fun t => closeB (boolToFin2 (y.2.1 t))
  let midCheck := [closeB (boolToFin2 y.2.2), openB (boolToFin2 y.2.2)]
  let prefOpen := (List.finRange y.1.1).reverse.map fun t => openB (boolToFin2 (y.2.1 t))
  let pad := (List.replicate (n - 1 - y.1.1) [openB (0 : Fin 2), closeB (0 : Fin 2)]).flatten
  prefClose ++ midCheck ++ prefOpen ++ pad

/-- Complete `MMN10 §4` word on `Bracket 2` for `(x, k, c)` (`m` forward blocks + `m` backward
blocks). -/
def mmn10Word {m n : Nat} (x : Fin m → Fin n → Bool) (k : Fin m → Fin n)
    (c : Fin m → Bool) : List (Bracket 2) :=
  segFullWord (fun _ x_i => mmn10SegA x_i) (fun _ y_i => mmn10SegB y_i)
    (fun _ x_i => mmn10BackA x_i) x (fun i => bobView (x i) (k i) (c i))

/-- Length of `mmn10SegA x` equals `n`. -/
@[simp] theorem mmn10SegA_length {n : Nat} (x : Fin n → Bool) :
    (mmn10SegA x).length = n := by
  simp [mmn10SegA]

/-- Length of `mmn10BackA x` equals `n`. -/
@[simp] theorem mmn10BackA_length {n : Nat} (x : Fin n → Bool) :
    (mmn10BackA x).length = n := by
  simp [mmn10BackA]

/-- Length of `mmn10SegB y` is constant `2 * n`, independent of `y`. -/
@[simp] theorem mmn10SegB_length {n : Nat} (y : BobView n) :
    (mmn10SegB y).length = 2 * n := by
  have hk : y.1.1 < n := y.1.isLt
  have hflat : ((List.replicate (n - 1 - y.1.1) [openB (0 : Fin 2), closeB (0 : Fin 2)]).flatten).length =
      2 * (n - 1 - y.1.1) := by
    induction (n - 1 - y.1.1) with
    | zero => simp
    | succ d ih => simp [List.replicate_succ, ih]; ring
  simp only [mmn10SegB, List.length_append, List.length_map, List.length_reverse,
    List.length_finRange, List.length_cons, List.length_nil, hflat]
  omega

/-- Length of `mmn10Word x k c` equals `4 * m * n`. -/
theorem mmn10Word_length {m n : Nat} (x : Fin m → Fin n → Bool) (k : Fin m → Fin n)
    (c : Fin m → Bool) :
    (mmn10Word x k c).length = 4 * m * n := by
  unfold mmn10Word segFullWord segFwdWord segBackWord
  have h1 : ((List.finRange m).flatMap fun i =>
      mmn10SegA (x i) ++ mmn10SegB (bobView (x i) (k i) (c i))).length = 3 * m * n := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange m).map fun i =>
        (mmn10SegA (x i) ++ mmn10SegB (bobView (x i) (k i) (c i))).length) =
        List.replicate m (3 * n) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.length_append, mmn10SegA_length, mmn10SegB_length,
        List.getElem_replicate]
      ring
    rw [hmap, List.sum_replicate, smul_eq_mul]; ring
  have h2 : ((List.finRange m).reverse.flatMap fun i => mmn10BackA (x i)).length = m * n := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange m).reverse.map fun i => (mmn10BackA (x i)).length) =
        List.replicate m n :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [List.length_append, h1, h2]; ring

private theorem dyckRun_map_openB (l : List (Fin 2)) (s : List (Fin 2)) :
    dyckRun (some s) (l.map openB) = some (l.reverse ++ s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, dyckRun, List.foldl_cons, dyckStep, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact ih (a :: s)

private theorem dyckRun_map_closeB_exact (l base : List (Fin 2)) :
    dyckRun (some (l ++ base)) (l.map closeB) = some base := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, List.map_cons, dyckRun, List.foldl_cons, dyckStep, ↓reduceIte]
    exact ih

/-- Operational stack behavior of `mmn10SegA x`: pushes `encodeVec x` onto `base`. -/
theorem dyckRun_mmn10SegA {n : Nat} (x : Fin n → Bool) (base : List (Fin 2)) :
    dyckRun (some base) (mmn10SegA x) = some (encodeVec x ++ base) := by
  unfold mmn10SegA encodeVec
  have hmap : ((List.finRange n).reverse.map fun t => openB (boolToFin2 (x t))) =
      ((List.finRange n).reverse.map fun t => boolToFin2 (x t)).map openB := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, dyckRun_map_openB, ← List.map_reverse, List.reverse_reverse]

/-- Operational stack behavior of `mmn10BackA x`: pops `encodeVec x` off `base`. -/
theorem dyckRun_mmn10BackA {n : Nat} (x : Fin n → Bool) (base : List (Fin 2)) :
    dyckRun (some (encodeVec x ++ base)) (mmn10BackA x) = some base := by
  unfold mmn10BackA encodeVec
  have hmap : ((List.finRange n).map fun t => closeB (boolToFin2 (x t))) =
      ((List.finRange n).map fun t => boolToFin2 (x t)).map closeB := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, dyckRun_map_closeB_exact]

private theorem dyckRun_replicate_zero_pair (d : Nat) (s : List (Fin 2)) :
    dyckRun (some s) (List.replicate d [openB (0 : Fin 2), closeB (0 : Fin 2)]).flatten = some s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, dyckRun_append]
    have hpair : dyckRun (some s) [openB (0 : Fin 2), closeB (0 : Fin 2)] = some s := by
      simp [dyckRun, dyckStep]
    rw [hpair, ih]

/-- Operational stack behavior of `(mmn10SegA x ++ mmn10SegB (bobView x k c))`: restores
`encodeVec x ++ base` iff `x k = c`, and enters error state `none` iff `x k ≠ c`. -/
theorem dyckRun_mmn10SegAB {n : Nat} (x : Fin n → Bool) (k : Fin n) (c : Bool)
    (base : List (Fin 2)) :
    dyckRun (some base) (mmn10SegA x ++ mmn10SegB (bobView x k c)) =
      if x k = c then some (encodeVec x ++ base) else none := by
  rw [dyckRun_append, dyckRun_mmn10SegA]
  let prefFin : List (Fin k.1) := List.finRange k.1
  let prefBits : List (Fin 2) := prefFin.map fun t => boolToFin2 (x ⟨t.1, Nat.lt_trans t.2 k.isLt⟩)
  let tailBits : List (Fin 2) :=
    ((List.finRange n).drop (k.1 + 1)).map fun t => boolToFin2 (x t)
  have hsplit : encodeVec x = prefBits ++ (boolToFin2 (x k) :: tailBits) := by
    unfold encodeVec
    have h1 : List.finRange n =
        (List.finRange n).take k.1 ++ k :: (List.finRange n).drop (k.1 + 1) := by
      have hk := k.isLt
      conv_lhs => rw [← List.take_append_drop k.1 (List.finRange n)]
      congr 1
      have hlen : k.1 < (List.finRange n).length := by simp [hk]
      rw [← List.getElem_cons_drop hlen]
      simp [List.getElem_finRange]
    have htake : ((List.finRange n).take k.1).map (fun t => boolToFin2 (x t)) = prefBits := by
      refine List.ext_getElem (by simp [prefBits, prefFin, k.isLt.le]) fun i hi1 hi2 => ?_
      simp [prefBits, prefFin]
    rw [h1, List.map_append, List.map_cons, htake]
  unfold mmn10SegB
  simp only [bobView, dyckRun_append]
  have hp1 : ((List.finRange k.1).map fun t => closeB (boolToFin2 (x ⟨t.1, Nat.lt_trans t.2 k.isLt⟩))) =
      prefBits.map closeB := by
    simp [prefBits, prefFin, List.map_map, Function.comp_def]
  rw [hsplit, List.append_assoc, hp1, dyckRun_map_closeB_exact]
  by_cases hkc : x k = c
  · simp only [eq_true hkc, ↓reduceIte]
    have hmid : dyckRun (some (boolToFin2 (x k) :: tailBits ++ base))
        [closeB (boolToFin2 c), openB (boolToFin2 c)] =
        some (boolToFin2 (x k) :: tailBits ++ base) := by
      simp [dyckRun, dyckStep, hkc]
    rw [hmid]
    have hp2 : ((List.finRange k.1).reverse.map fun t =>
        openB (boolToFin2 (x ⟨t.1, Nat.lt_trans t.2 k.isLt⟩))) =
        prefBits.reverse.map openB := by
      simp [prefBits, prefFin, List.map_map, Function.comp_def, List.map_reverse]
    rw [hp2, dyckRun_map_openB, List.reverse_reverse, dyckRun_replicate_zero_pair]
  · simp only [eq_false hkc, ↓reduceIte]
    have hne : boolToFin2 (x k) ≠ boolToFin2 c := fun h => hkc (boolToFin2_inj h)
    have hmid : dyckRun (some (boolToFin2 (x k) :: tailBits ++ base))
        [closeB (boolToFin2 c), openB (boolToFin2 c)] = none := by
      simp [dyckRun, dyckStep, hne]
    rw [hmid, dyckRun_none, dyckRun_none]

/-- **Inline `MMN10 §4` Correctness Theorem (`dyck_mmn10Word_iff`):**
`mmn10Word x k c` is in `Dyck 2` if and only if `MULTI-AI_{m,n}(x, k, c) = false`. -/
theorem dyck_mmn10Word_iff {m n : Nat} (x : Fin m → Fin n → Bool) (k : Fin m → Fin n)
    (c : Fin m → Bool) :
    Dyck 2 (mmn10Word x k c) ↔ multiAIFn x k c = false := by
  rw [dyck_grammar_iff_stack]
  unfold dyckReduce mmn10Word segFullWord
  rw [dyckRun_append]
  let encList : List (Fin m) → List (Fin 2) := fun l => l.reverse.flatMap fun i => encodeVec (x i)
  have hfwd_run : ∀ (l : List (Fin m)) (base : List (Fin 2)),
      dyckRun (some base)
          (l.flatMap fun i => mmn10SegA (x i) ++ mmn10SegB (bobView (x i) (k i) (c i))) =
        if ∀ i ∈ l, x i (k i) = c i then some (encList l ++ base) else none := by
    intro l
    induction l with
    | nil => intro base; simp [encList]; rfl
    | cons i ls ih =>
      intro base
      rw [List.flatMap_cons, dyckRun_append, dyckRun_mmn10SegAB]
      by_cases hi : x i (k i) = c i
      · simp only [eq_true hi, ↓reduceIte]
        rw [ih (encodeVec (x i) ++ base)]
        by_cases hls : ∀ j ∈ ls, x j (k j) = c j
        · simp only [eq_true hls, ↓reduceIte, List.forall_mem_cons, eq_true hi, and_self,
            encList, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
            List.append_assoc]
        · simp [eq_false hls, eq_true hi]
      · simp only [eq_false hi, ↓reduceIte, dyckRun_none, List.forall_mem_cons, false_and]
  have hback_run : ∀ (l : List (Fin m)) (base : List (Fin 2)),
      dyckRun (some (encList l ++ base)) (l.reverse.flatMap fun i => mmn10BackA (x i)) =
        some base := by
    intro l
    induction l with
    | nil => intro base; simp [encList]; rfl
    | cons i ls ih =>
      intro base
      simp only [encList, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc, dyckRun_append]
      rw [ih (encodeVec (x i) ++ base), dyckRun_mmn10BackA]
  have hfwd := hfwd_run (List.finRange m) []
  dsimp only [segFwdWord, segBackWord]
  rw [hfwd]
  by_cases hall : ∀ i : Fin m, x i (k i) = c i
  · have hmem : ∀ i ∈ List.finRange m, x i (k i) = c i := fun i _ => hall i
    rw [ite_tt hmem]
    have hback := hback_run (List.finRange m) []
    rw [hback]
    have hma : multiAIFn x k c = false := by
      simp [multiAIFn, aiFn, hall]
    simp [hma]
  · have hmem : ¬ (∀ i ∈ List.finRange m, x i (k i) = c i) := fun h =>
      hall fun i => h i (List.mem_finRange i)
    rw [ite_ff hmem, dyckRun_none]
    have hma : multiAIFn x k c = true := by
      cases hm : multiAIFn x k c with
      | true => rfl
      | false =>
        exfalso; apply hall; intro i
        have hxi : ¬ (x i (k i) ^^ c i) = true := by
          have := not_exists.mp (of_decide_eq_false hm)
          exact this i
        cases h1 : x i (k i) <;> cases h2 : c i <;> simp_all
    simp [hma]

end MMN10Embedding

/-! ## Section 3: Online `Dyck 2 → PQ` (`Lemma 4.3`), `Theorem 4.4`, & `Theorem 4.11` -/

section DyckToPQAndLowerBounds

/-- Priority queue stream operation: `ins u` inserts integer priority `u` and `ext u` extracts
the current minimum priority claiming it equals `u`. -/
inductive PQOp : Type
  | ins (u : Nat)
  | ext (u : Nat)
  deriving DecidableEq, Repr

/-- Key value carried by a `PQOp`. -/
def PQOp.val : PQOp → Nat
  | .ins u => u
  | .ext u => u

/-- Deterministic priority-queue transition over an optional live multiset (`none` on error). -/
noncomputable def pqStep : Option (Multiset Nat) → PQOp → Option (Multiset Nat)
  | none, _ => none
  | some M, .ins u => if 0 < u then some (u ::ₘ M) else none
  | some M, .ext u =>
      @ite _ (u ∈ M ∧ ∀ v ∈ M, u ≤ v) (Classical.propDecidable _)
        (some (M.erase u)) none

/-- Sound single-step extraction reduction for `pqStep` when `u` is a minimum element of `M`. -/
theorem pqStep_ext_some {M : Multiset Nat} {u : Nat} (hm : u ∈ M)
    (hle : ∀ v ∈ M, u ≤ v) :
    pqStep (some M) (.ext u) = some (M.erase u) := by
  change (@ite _ (u ∈ M ∧ ∀ v ∈ M, u ≤ v) (Classical.propDecidable _)
    (some (M.erase u)) none) = some (M.erase u)
  exact @ite_tt _ _ (Classical.propDecidable _) _ _ ⟨hm, hle⟩

/-- Failure single-step extraction reduction for `pqStep` when `u` is not a minimum element. -/
theorem pqStep_ext_none {M : Multiset Nat} {u : Nat}
    (hbad : ¬ (u ∈ M ∧ ∀ v ∈ M, u ≤ v)) :
    pqStep (some M) (.ext u) = none := by
  change (@ite _ (u ∈ M ∧ ∀ v ∈ M, u ≤ v) (Classical.propDecidable _)
    (some (M.erase u)) none) = none
  exact @ite_ff _ _ (Classical.propDecidable _) _ _ hbad

/-- Runs `pqStep` across a `PQOp` stream starting from optional multiset `s`. -/
noncomputable def pqRun (s : Option (Multiset Nat)) (σ : List PQOp) : Option (Multiset Nat) :=
  σ.foldl pqStep s

/-- Error state `none` persists across remaining `PQOp` operations. -/
@[simp] theorem pqRun_none (σ : List PQOp) : pqRun none σ = none := by
  induction σ with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- `pqRun` distributes over list concatenation. -/
theorem pqRun_append (s : Option (Multiset Nat)) (u v : List PQOp) :
    pqRun s (u ++ v) = pqRun (pqRun s u) v :=
  List.foldl_append

/-- A `PQOp` stream belongs to `PQ` iff starting empty and running `pqStep` ends with an empty
multiset without ever encountering an error. -/
def ValidPQ (σ : List PQOp) : Prop :=
  pqRun (some 0) σ = some 0

/-- Bounded-universe `PQ(U)` language: all keys lie in `1..U` and `ValidPQ σ`. -/
def ValidPQBounded (U : Nat) (σ : List PQOp) : Prop :=
  (∀ op ∈ σ, 1 ≤ op.val ∧ op.val ≤ U) ∧ ValidPQ σ

/-- `[CCK10-E1]` key assignment `pqKey N h tag := 2 * N - 2 * h - tag.1` for stack height `h`
and bracket color `tag : Fin 2`. -/
def pqKey (N h : Nat) (tag : Fin 2) : Nat :=
  2 * N - 2 * h - tag.1

/-- Encodes a `Dyck 2` stack `s : List (Fin 2)` into the multiset of `pqKey`s corresponding to
each open bracket at its base stack depth. -/
def encodeStack (N : Nat) : List (Fin 2) → Multiset Nat
  | [] => 0
  | j :: s => pqKey N s.length j ::ₘ encodeStack N s

/-- `encodeStack` has cardinality equal to the underlying stack length. -/
@[simp] theorem encodeStack_card (N : Nat) (s : List (Fin 2)) :
    (encodeStack N s).card = s.length := by
  induction s with
  | nil => simp [encodeStack]
  | cons j s ih => simp [encodeStack, ih]

/-- Exact online `Dyck 2 → PQ` translation tracking current formal stack height `h`. -/
def dyckToPQAux (N : Nat) : Nat → List (Bracket 2) → List PQOp
  | _, [] => []
  | h, Sum.inl i :: w => PQOp.ins (pqKey N h i) :: dyckToPQAux N (h + 1) w
  | 0, Sum.inr _ :: w => PQOp.ext 1 :: dyckToPQAux N 0 w
  | h + 1, Sum.inr i :: w => PQOp.ext (pqKey N h i) :: dyckToPQAux N h w

/-- Formal stack height reached after scanning `w` from initial height `h` (clamping `0`). -/
def dyckHeight : Nat → List (Bracket 2) → Nat
  | h, [] => h
  | h, Sum.inl _ :: w => dyckHeight (h + 1) w
  | 0, Sum.inr _ :: w => dyckHeight 0 w
  | h + 1, Sum.inr _ :: w => dyckHeight h w

/-- `dyckToPQAux` distributes over concatenation while advancing formal stack height via `dyckHeight`. -/
theorem dyckToPQAux_append (N h : Nat) (u v : List (Bracket 2)) :
    dyckToPQAux N h (u ++ v) = dyckToPQAux N h u ++ dyckToPQAux N (dyckHeight h u) v := by
  induction u generalizing h with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | inl i => exact congrArg (PQOp.ins (pqKey N h i) :: ·) (ih (h + 1))
    | inr i =>
      cases h with
      | zero => exact congrArg (PQOp.ext 1 :: ·) (ih 0)
      | succ h' => exact congrArg (PQOp.ext (pqKey N h' i) :: ·) (ih h')

/-- `dyckHeight` is compositional across list concatenation. -/
theorem dyckHeight_append (h : Nat) (u v : List (Bracket 2)) :
    dyckHeight h (u ++ v) = dyckHeight (dyckHeight h u) v := by
  induction u generalizing h with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | inl _ => exact ih (h + 1)
    | inr _ => cases h <;> exact ih _

/-- Online `[CCK10-E1]` `Lemma 4.3` translation starting at height `0`. -/
def dyckToPQ (N : Nat) (w : List (Bracket 2)) : List PQOp :=
  dyckToPQAux N 0 w

/-- `dyckToPQAux` preserves word length one-for-one. -/
@[simp] theorem dyckToPQ_length (N h : Nat) (w : List (Bracket 2)) :
    (dyckToPQAux N h w).length = w.length := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | inl _ => simp [dyckToPQAux, ih]
    | inr _ => cases h <;> simp [dyckToPQAux, ih]

private theorem encodeStack_strict_gt {N : Nat} :
    ∀ (s : List (Fin 2)) (d : Nat) (t : Fin 2), s.length ≤ d → d + 1 ≤ N →
      ∀ v ∈ encodeStack N s, pqKey N d t < v := by
  intro s
  induction s with
  | nil => intro _ _ _ _ v hv; simp [encodeStack] at hv
  | cons j s' ih =>
    intro d t hlen hN v hv
    simp only [encodeStack, Multiset.mem_cons] at hv
    rcases hv with rfl | hv'
    · have hs' : s'.length < d := by simpa using hlen
      have hj : j.1 ≤ 1 := Nat.le_of_lt_succ j.isLt
      have ht : t.1 ≤ 1 := Nat.le_of_lt_succ t.isLt
      unfold pqKey; omega
    · exact ih d t (le_trans (Nat.le_succ s'.length) hlen) hN v hv'

private theorem dyckToPQ_keys_le {N : Nat} (hN : 1 ≤ N) :
    ∀ (h : Nat) (w : List (Bracket 2)), h + w.length ≤ N →
      ∀ op ∈ dyckToPQAux N h w, 1 ≤ op.val ∧ op.val ≤ 2 * N := by
  intro h w hlen op hop
  induction w generalizing h with
  | nil => simp [dyckToPQAux] at hop
  | cons b w ih =>
    cases b with
    | inl i =>
      simp only [dyckToPQAux, List.mem_cons] at hop
      rcases hop with rfl | hop'
      · have hi : i.1 ≤ 1 := Nat.le_of_lt_succ i.isLt
        have hlt : h < N := by simp only [List.length_cons] at hlen; omega
        refine ⟨?_, ?_⟩ <;> [simp [PQOp.val, pqKey]; simp [PQOp.val, pqKey]] <;> omega
      · exact ih (h + 1) (by simp only [List.length_cons] at hlen; omega) hop'
    | inr i =>
      cases h with
      | zero =>
        simp only [dyckToPQAux, List.mem_cons] at hop
        rcases hop with rfl | hop'
        · refine ⟨le_rfl, ?_⟩; simp [PQOp.val]; omega
        · exact ih 0 (by simp only [List.length_cons] at hlen; omega) hop'
      | succ h' =>
        simp only [dyckToPQAux, List.mem_cons] at hop
        rcases hop with rfl | hop'
        · have hi : i.1 ≤ 1 := Nat.le_of_lt_succ i.isLt
          have hlt : h' < N := by simp only [List.length_cons] at hlen; omega
          refine ⟨?_, ?_⟩ <;> [simp [PQOp.val, pqKey]; simp [PQOp.val, pqKey]] <;> omega
        · exact ih h' (by simp only [List.length_cons] at hlen; omega) hop'

private theorem dyckToPQ_sim_aux {N : Nat} :
    ∀ (w : List (Bracket 2)) (s : List (Fin 2)),
      s.length + w.length ≤ N →
      match dyckRun (some s) w with
      | some s' => pqRun (some (encodeStack N s)) (dyckToPQAux N s.length w) = some (encodeStack N s')
      | none => pqRun (some (encodeStack N s)) (dyckToPQAux N s.length w) = none := by
  intro w
  induction w with
  | nil => intro s _; rfl
  | cons b w ih =>
    intro s hN
    cases b with
    | inl i =>
      have hpos : 0 < pqKey N s.length i := by
        have hi : i.1 ≤ 1 := Nat.le_of_lt_succ i.isLt
        have hlt : s.length < N := by simp only [List.length_cons] at hN; omega
        unfold pqKey; omega
      have hstep : pqStep (some (encodeStack N s)) (PQOp.ins (pqKey N s.length i)) =
          some (encodeStack N (i :: s)) := by
        simp [pqStep, hpos, encodeStack]
      simpa [dyckToPQAux, dyckRun, List.foldl_cons, dyckStep, pqRun, hstep] using
        ih (i :: s) (by simp only [List.length_cons] at hN ⊢; omega)
    | inr i =>
      cases s with
      | nil =>
        have h0 : pqStep (some (encodeStack N [])) (.ext 1) = none :=
          pqStep_ext_none (fun h => by simp [encodeStack] at h)
        simp only [List.length_nil, dyckToPQAux, dyckRun, List.foldl_cons, dyckStep]
        rw [← show dyckRun none w = List.foldl dyckStep none w from rfl, dyckRun_none]
        dsimp only
        rw [pqRun, List.foldl_cons, h0]
        exact pqRun_none _
      | cons j s' =>
        simp only [List.length_cons] at hN ⊢
        have hmin_deep : ∀ v ∈ encodeStack N s', pqKey N s'.length i < v :=
          encodeStack_strict_gt s' s'.length i (le_refl _) (by omega)
        by_cases hij : j = i
        · subst hij
          have hmem : pqKey N s'.length j ∈ encodeStack N (j :: s') := by simp [encodeStack]
          have hle_all : ∀ v ∈ encodeStack N (j :: s'), pqKey N s'.length j ≤ v := by
            intro v hv
            simp only [encodeStack, Multiset.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact le_rfl
            · exact (hmin_deep v hv').le
          have hstep : pqStep (some (encodeStack N (j :: s'))) (PQOp.ext (pqKey N s'.length j)) =
              some (encodeStack N s') := by
            rw [pqStep_ext_some hmem hle_all]
            simp [encodeStack]
          simpa [dyckToPQAux, dyckRun, List.foldl_cons, dyckStep, pqRun, hstep] using
            ih s' (by omega)
        · have hkey_ne : pqKey N s'.length i ≠ pqKey N s'.length j := by
            have hj1 : j.1 ≤ 1 := Nat.le_of_lt_succ j.isLt
            have hi1 : i.1 ≤ 1 := Nat.le_of_lt_succ i.isLt
            have hne1 : j.1 ≠ i.1 := fun h => hij (Fin.ext h)
            have hltN : s'.length < N := by omega
            unfold pqKey; omega
          have hnmem : pqKey N s'.length i ∉ encodeStack N (j :: s') := by
            simp only [encodeStack, Multiset.mem_cons, not_or]
            exact ⟨hkey_ne, fun hv => Nat.lt_irrefl _ (hmin_deep _ hv)⟩
          have hstep : pqStep (some (encodeStack N (j :: s'))) (PQOp.ext (pqKey N s'.length i)) =
              none :=
            pqStep_ext_none (fun h => hnmem h.1)
          rw [dyckToPQAux, dyckRun, List.foldl_cons, dyckStep, ite_ff hij]
          rw [← show dyckRun none w = List.foldl dyckStep none w from rfl, dyckRun_none]
          dsimp only
          rw [pqRun, List.foldl_cons, hstep]
          exact pqRun_none _

/-- **`CCK10 Lemma 4.3` (`[CCK10-E1]`):** For every `w : List (Bracket 2)` of length `≤ N`
(`N ≥ 1`), `dyckToPQ N w` maps all symbols into `PQOp` keys in `1..4*N` and preserves language
membership exactly: `Dyck 2 w ↔ ValidPQBounded (4 * N) (dyckToPQ N w)`. -/
theorem lem_4_3_dyck_to_pq {N : Nat} (hN : 1 ≤ N) (w : List (Bracket 2)) (hw : w.length ≤ N) :
    Dyck 2 w ↔ ValidPQBounded (4 * N) (dyckToPQ N w) := by
  have hkeys : ∀ op ∈ dyckToPQ N w, 1 ≤ op.val ∧ op.val ≤ 4 * N := fun op hop => by
    have hk := dyckToPQ_keys_le hN 0 w (by simpa using hw) op hop
    exact ⟨hk.1, le_trans hk.2 (by omega)⟩
  have hsim := dyckToPQ_sim_aux (N := N) w [] (by simpa using hw)
  rw [dyck_grammar_iff_stack]
  unfold ValidPQBounded ValidPQ dyckReduce
  simp only [List.length_nil, encodeStack, dyckToPQ] at hsim ⊢
  constructor
  · intro h
    refine ⟨hkeys, ?_⟩
    rw [h] at hsim
    exact hsim
  · rintro ⟨_, hpq⟩
    cases hrun : dyckRun (some []) w with
    | none =>
      rw [hrun] at hsim
      rw [hsim] at hpq
      cases hpq
    | some s' =>
      rw [hrun] at hsim
      rw [hsim] at hpq
      have hq := Option.some.inj hpq
      have hcard : s'.length = 0 := by rw [← encodeStack_card N s', hq]; simp
      cases s' with
      | nil => rfl
      | cons _ _ => simp at hcard

/-- Local `PQ` forward segment for Alice `A_i` in the `MULTI-AI_{m,n} → PQ` reduction. -/
def mmn10PQSegA {m n : Nat} (N : Nat) (i : Fin m) (x : Fin n → Bool) : List PQOp :=
  dyckToPQAux N (i.1 * n) (mmn10SegA x)

/-- Local `PQ` forward segment for Bob `B_i` in the `MULTI-AI_{m,n} → PQ` reduction. -/
def mmn10PQSegB {m n : Nat} (N : Nat) (i : Fin m) (y : BobView n) : List PQOp :=
  dyckToPQAux N ((i.1 + 1) * n) (mmn10SegB y)

/-- Local `PQ` backward segment for Alice `A_i` (with `(4 * n^2)` unit-pair padding on `A_0`
so `PQ(8 * n^2)` has matching stream length and key universe `8 * n^2`). -/
def mmn10PQBackA {m n : Nat} (N : Nat) (padPairs : Nat) (i : Fin m) (x : Fin n → Bool) :
    List PQOp :=
  let core := dyckToPQAux N ((i.1 + 1) * n) (mmn10BackA x)
  if i.1 = 0 then core ++ (List.replicate padPairs [PQOp.ins 1, PQOp.ext 1]).flatten else core

private theorem dyckHeight_openB_list (h : Nat) (l : List (Fin 2)) :
    dyckHeight h (l.map openB) = h + l.length := by
  induction l generalizing h with
  | nil => simp [dyckHeight]
  | cons _ _ ih => simp [dyckHeight, ih]; omega

private theorem dyckHeight_closeB_list (h : Nat) (l : List (Fin 2)) (hl : l.length ≤ h) :
    dyckHeight h (l.map closeB) = h - l.length := by
  induction l generalizing h with
  | nil => simp [dyckHeight]
  | cons a l ih =>
    cases h with
    | zero => simp at hl
    | succ h' =>
      simp only [List.length_cons] at hl
      simp only [List.map_cons, dyckHeight]
      rw [ih h' (by omega), List.length_cons]
      omega

private theorem dyckHeight_replicate_zero_pair (d h : Nat) :
    dyckHeight h (List.replicate d [openB (0 : Fin 2), closeB (0 : Fin 2)]).flatten = h := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, dyckHeight_append]
    have hp : dyckHeight h [openB (0 : Fin 2), closeB (0 : Fin 2)] = h := rfl
    rw [hp, ih]

private theorem dyckHeight_mmn10SegA {n : Nat} (h : Nat) (x : Fin n → Bool) :
    dyckHeight h (mmn10SegA x) = h + n := by
  unfold mmn10SegA
  have hmap : ((List.finRange n).reverse.map fun t => openB (boolToFin2 (x t))) =
      ((List.finRange n).reverse.map fun t => boolToFin2 (x t)).map openB := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, dyckHeight_openB_list]
  simp

private theorem dyckHeight_mmn10SegB {n : Nat} (h : Nat) (y : BobView n) (hy : y.1.1 + 1 ≤ h) :
    dyckHeight h (mmn10SegB y) = h := by
  unfold mmn10SegB
  simp only [dyckHeight_append]
  have hp1 : ((List.finRange y.1.1).map fun t => closeB (boolToFin2 (y.2.1 t))) =
      ((List.finRange y.1.1).map fun t => boolToFin2 (y.2.1 t)).map closeB := by
    simp [List.map_map, Function.comp_def]
  rw [hp1, dyckHeight_closeB_list _ _ (by simp; omega)]
  have hsub : h - y.1.1 = (h - (y.1.1 + 1)) + 1 := by omega
  have hmid : dyckHeight (h - y.1.1) [closeB (boolToFin2 y.2.2), openB (boolToFin2 y.2.2)] =
      h - y.1.1 := by
    rw [hsub]; rfl
  simp only [List.length_map, List.length_finRange]
  rw [hmid]
  have hp2 : ((List.finRange y.1.1).reverse.map fun t => openB (boolToFin2 (y.2.1 t))) =
      ((List.finRange y.1.1).reverse.map fun t => boolToFin2 (y.2.1 t)).map openB := by
    simp [List.map_map, Function.comp_def, List.map_reverse]
  rw [hp2, dyckHeight_openB_list, List.length_map, List.length_reverse, List.length_finRange]
  rw [dyckHeight_replicate_zero_pair]
  omega

private theorem dyckHeight_mmn10BackA {n : Nat} (h : Nat) (x : Fin n → Bool) (hn : n ≤ h) :
    dyckHeight h (mmn10BackA x) = h - n := by
  unfold mmn10BackA
  have hmap : ((List.finRange n).map fun t => closeB (boolToFin2 (x t))) =
      ((List.finRange n).map fun t => boolToFin2 (x t)).map closeB := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, dyckHeight_closeB_list _ _ (by simp; exact hn)]
  simp

private theorem pqRun_replicate_ins1_ext1 (d : Nat) (s : Option (Multiset Nat))
    (hs : ∀ M, s = some M → ∀ v ∈ M, 1 ≤ v) :
    pqRun s (List.replicate d [PQOp.ins 1, PQOp.ext 1]).flatten = s := by
  induction d with
  | zero => simp [pqRun]
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, pqRun_append]
    have hpair : pqRun s [PQOp.ins 1, PQOp.ext 1] = s := by
      cases s with
      | none => rfl
      | some M =>
        have hM := hs M rfl
        have h1 : pqStep (some M) (.ins 1) = some (1 ::ₘ M) := by simp [pqStep]
        have hall : ∀ v ∈ (1 ::ₘ M), 1 ≤ v := by
          intro v hv
          simp only [Multiset.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact le_rfl
          · exact hM v hv'
        have h2 : pqStep (some (1 ::ₘ M)) (.ext 1) = some M := by
          rw [pqStep_ext_some (Multiset.mem_cons_self _ _) hall]
          simp
        simp only [pqRun, List.foldl_cons, List.foldl_nil, h1, h2]
    rw [hpair, ih]

/-- Any successful `pqRun` starting from positive keys preserves key positivity across live states. -/
theorem pqRun_pos_invariant :
    ∀ (σ : List PQOp) (_ : ∀ op ∈ σ, 1 ≤ op.val) (M : Multiset Nat)
      (_ : ∀ v ∈ M, 1 ≤ v) (M' : Multiset Nat),
      pqRun (some M) σ = some M' → ∀ v ∈ M', 1 ≤ v := by
  intro σ
  induction σ with
  | nil => intro _ M hM M' h; cases h; exact hM
  | cons op σ ih =>
    intro hσ M hM M' h
    have hop : 1 ≤ op.val := hσ op (List.mem_cons_self ..)
    have htail : ∀ op' ∈ σ, 1 ≤ op'.val := fun op' ho => hσ op' (List.mem_cons_of_mem _ ho)
    cases op with
    | ins u =>
      have hpos : 0 < u := Nat.lt_of_lt_of_le Nat.zero_lt_one hop
      simp only [pqRun, List.foldl_cons, pqStep, hpos, ↓reduceIte] at h
      exact ih htail (u ::ₘ M) (fun v hv => by
        rcases Multiset.mem_cons.mp hv with rfl | hv' <;> [exact hpos; exact hM v hv']) M' h
    | ext u =>
      simp only [pqRun, List.foldl_cons, pqStep] at h
      split_ifs at h with hcond
      · exact ih htail (M.erase u) (fun v hv => hM v (Multiset.mem_of_mem_erase hv)) M' h
      · rw [← show pqRun none σ = List.foldl pqStep none σ from rfl, pqRun_none] at h
        cases h

private theorem dyckToPQ_mmn10Word_eq {m n : Nat} [NeZero m] (N padPairs : Nat)
    (x : Fin m → Fin n → Bool) (k : Fin m → Fin n) (c : Fin m → Bool) :
    segFullWord (mmn10PQSegA N) (mmn10PQSegB N) (mmn10PQBackA N padPairs) x
        (fun i => bobView (x i) (k i) (c i)) =
      dyckToPQ N (mmn10Word x k c) ++
        (List.replicate padPairs [PQOp.ins 1, PQOp.ext 1]).flatten := by
  let y : Fin m → BobView n := fun i => bobView (x i) (k i) (c i)
  have hfwd_eq : ∀ (l : Nat) (hl : l ≤ m),
      ((List.finRange m).take l |>.flatMap fun i => mmn10PQSegA N i (x i) ++ mmn10PQSegB N i (y i)) =
        dyckToPQAux N 0
          ((List.finRange m).take l |>.flatMap fun i => mmn10SegA (x i) ++ mmn10SegB (y i)) ∧
      dyckHeight 0
          ((List.finRange m).take l |>.flatMap fun i => mmn10SegA (x i) ++ mmn10SegB (y i)) =
        l * n := by
    intro l
    induction l with
    | zero => intro _; simp [dyckToPQAux, dyckHeight]
    | succ l' ih =>
      intro hl
      obtain ⟨ihPQ, ihH⟩ := ih (by omega)
      have htake : (List.finRange m).take (l' + 1) =
          (List.finRange m).take l' ++ [⟨l', Nat.lt_of_succ_le hl⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, dyckToPQAux_append, dyckHeight_append, ihPQ, ihH]
      have hseg := dyckToPQAux_append N (l' * n) (mmn10SegA (x ⟨l', Nat.lt_of_succ_le hl⟩))
        (mmn10SegB (y ⟨l', Nat.lt_of_succ_le hl⟩))
      rw [dyckHeight_mmn10SegA, show l' * n + n = (l' + 1) * n by ring] at hseg
      have hbh := dyckHeight_mmn10SegB (l' * n + n) (y ⟨l', Nat.lt_of_succ_le hl⟩) (by
        have hk := (y ⟨l', Nat.lt_of_succ_le hl⟩).1.isLt; nlinarith)
      rw [dyckHeight_append, dyckHeight_mmn10SegA, hbh]
      exact ⟨by simp only [mmn10PQSegA, mmn10PQSegB]; rw [← hseg], by ring⟩
  have hfwd := hfwd_eq m (le_refl m)
  rw [List.take_of_length_le (by simp)] at hfwd
  -- Induct downward via prefix `revIdx`: process `(m - 1) .. (m - len)` from height `m * n`.
  have hback_down : ∀ (len : Nat) (hlen : len ≤ m),
      (((List.finRange m).reverse.take len).flatMap fun i =>
          dyckToPQAux N ((i.1 + 1) * n) (mmn10BackA (x i))) =
        dyckToPQAux N (m * n)
          (((List.finRange m).reverse.take len).flatMap fun i => mmn10BackA (x i)) ∧
      dyckHeight (m * n)
          (((List.finRange m).reverse.take len).flatMap fun i => mmn10BackA (x i)) =
        (m - len) * n := by
    intro len
    induction len with
    | zero => intro _; simp [dyckToPQAux, dyckHeight]
    | succ len' ih =>
      intro hlen
      obtain ⟨ihPQ, ihH⟩ := ih (by omega)
      have hidx : len' < (List.finRange m).reverse.length := by simp; omega
      have htake : (List.finRange m).reverse.take (len' + 1) =
          (List.finRange m).reverse.take len' ++ [⟨m - 1 - len', by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx]
        congr 1
        simp [List.getElem_reverse, List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, dyckToPQAux_append, dyckHeight_append, ihPQ, ihH]
      have hcur : (m - len') * n = (m - 1 - len' + 1) * n := by congr 1; omega
      have hsub : (m - len') * n - n = (m - (len' + 1)) * n := by
        conv_lhs => rhs; rw [← one_mul n]
        rw [← Nat.sub_mul, ← Nat.sub_add_eq]
      rw [dyckHeight_mmn10BackA _ _ (by rw [hcur]; exact Nat.le_mul_of_pos_left n (by omega)), hsub,
        hcur]
      exact ⟨rfl, rfl⟩
  have hback := hback_down m (le_refl m)
  rw [show (List.finRange m).reverse.take m = (List.finRange m).reverse from
    List.take_of_length_le (by simp)] at hback
  have hpad : ((List.finRange m).reverse.flatMap fun i => mmn10PQBackA N padPairs i (x i)) =
      ((List.finRange m).reverse.flatMap fun i =>
        dyckToPQAux N ((i.1 + 1) * n) (mmn10BackA (x i))) ++
      (List.replicate padPairs [PQOp.ins 1, PQOp.ext 1]).flatten := by
    have hm_pos : 0 < m := NeZero.pos m
    have hsplit_rev : (List.finRange m).reverse =
        ((List.finRange m).drop 1).reverse ++ [⟨0, hm_pos⟩] := by
      have hcons : List.finRange m = ⟨0, hm_pos⟩ :: (List.finRange m).drop 1 := by
        refine List.ext_getElem (by simp; omega) fun idx _ _ => ?_
        cases idx with
        | zero => simp [List.getElem_finRange]
        | succ idx' => simp [List.getElem_finRange]
      conv_lhs => rw [hcons, List.reverse_cons]
    have hno0 : ∀ i ∈ ((List.finRange m).drop 1).reverse, i.1 ≠ 0 := by
      intro i hi h0
      rw [List.mem_reverse, List.mem_iff_getElem] at hi
      rcases hi with ⟨t, ht, rfl⟩
      simp [List.getElem_finRange] at h0
    rw [hsplit_rev, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
      List.flatMap_singleton]
    have hhead : (((List.finRange m).drop 1).reverse.flatMap fun i =>
          mmn10PQBackA N padPairs i (x i)) =
        (((List.finRange m).drop 1).reverse.flatMap fun i =>
          dyckToPQAux N ((i.1 + 1) * n) (mmn10BackA (x i))) := by
      refine List.flatMap_congr fun i hi => ?_
      simp [mmn10PQBackA, hno0 i hi]
    rw [hhead, show mmn10PQBackA N padPairs ⟨0, hm_pos⟩ (x ⟨0, hm_pos⟩) =
      dyckToPQAux N ((0 + 1) * n) (mmn10BackA (x ⟨0, hm_pos⟩)) ++
        (List.replicate padPairs [PQOp.ins 1, PQOp.ext 1]).flatten from by
      simp [mmn10PQBackA]]
    simp [List.append_assoc]
  unfold mmn10Word segFullWord segFwdWord segBackWord
  rw [hfwd.1, hpad, hback.1]
  rw [dyckToPQ, dyckToPQAux_append, hfwd.2, ← List.append_assoc]

/-- **`CCK10 Theorem 4.4` (Dyck(2) Multi-Pass Streaming Lower Bound, `thm_4_4_dyck2_lb`):**
Every `p`-pass `s`-bit streaming algorithm recognizing `Dyck 2` on streams of length
`N = 4 * n ^ 2` (`n ≥ 2 ^ 9600`) with error `≤ 1 / (log₂ N) ^ 2` satisfies
`p * s ≥ (1 / 9600) * √N`. -/
theorem thm_4_4_dyck2_lb {n p s : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (A : StreamAlg (Bracket 2) p s)
    (hA : A.SolvesLangWithErr (Dyck 2) (4 * n ^ 2) (1 / (Real.logb 2 (4 * n ^ 2)) ^ 2)) :
    (1 / 9600 : ℝ) * Real.sqrt (4 * n ^ 2 : ℝ) ≤ (p * s : ℝ) := by
  let N := 4 * n ^ 2
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hnN : n ≤ N := calc
    n ≤ n * n := Nat.le_mul_self n
    _ ≤ 4 * (n * n) := Nat.le_mul_of_pos_left _ (by decide)
    _ = N := by dsimp [N]; ring
  have hlb := segmentedStream_multiAI_lb (m := n) (n := n) (N := N) (le_refl n) hn_ge hnN
    (Dyck 2) (fun _ x_i => mmn10SegA x_i) (fun _ y_i => mmn10SegB y_i)
    (fun _ x_i => mmn10BackA x_i)
    (fun x k c => by
      change (mmn10Word x k c).length = N
      rw [mmn10Word_length]; dsimp [N]; ring)
    (fun x k c => by
      change Dyck 2 (mmn10Word x k c) ↔ multiAIFn x k c = false
      exact dyck_mmn10Word_iff x k c)
    A (by dsimp [N]; simpa [Nat.cast_mul, Nat.cast_pow] using hA)
  have hsqrt : Real.sqrt (4 * n ^ 2 : ℝ) = 2 * (n : ℝ) := by
    rw [show (4 * (n : ℝ) ^ 2 : ℝ) = (2 * (n : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  linarith

/-- **`CCK10 Theorem 4.4` (Priority Queue Multi-Pass Streaming Lower Bound, `thm_4_4_pq_lb`):**
Every `p`-pass `s`-bit streaming algorithm recognizing `ValidPQBounded N` on streams of length
`N = 8 * n ^ 2` (`n ≥ 2 ^ 9600`) with error `≤ 1 / (log₂ N) ^ 2` satisfies
`p * s ≥ (1 / 14000) * √N`. -/
theorem thm_4_4_pq_lb {n p s : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (A : StreamAlg PQOp p s)
    (hA : A.SolvesLangWithErr (ValidPQBounded (8 * n ^ 2)) (8 * n ^ 2)
      (1 / (Real.logb 2 (8 * n ^ 2)) ^ 2)) :
    (1 / 14000 : ℝ) * Real.sqrt (8 * n ^ 2 : ℝ) ≤ (p * s : ℝ) := by
  let N0 := 4 * n ^ 2
  let N := 8 * n ^ 2
  let padPairs := 2 * n ^ 2
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hnN : n ≤ N := calc
    n ≤ n * n := Nat.le_mul_self n
    _ ≤ 8 * (n * n) := Nat.le_mul_of_pos_left _ (by decide)
    _ = N := by dsimp [N]; ring
  have hN0_pos : 1 ≤ N0 := Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.pow_pos (NeZero.pos n)))
  have hpad_len : ((List.replicate padPairs [PQOp.ins 1, PQOp.ext 1]).flatten).length =
      2 * padPairs := by
    induction padPairs with
    | zero => simp
    | succ d ih => simp [List.replicate_succ, ih]; ring
  have hpad_keys : ∀ op ∈ (List.replicate padPairs [PQOp.ins 1, PQOp.ext 1]).flatten,
      1 ≤ op.val ∧ op.val ≤ N := by
    intro op hop
    rw [List.mem_flatten] at hop
    rcases hop with ⟨l, hl, hopl⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hopl
    have h1N : 1 ≤ N := le_trans hn_pos hnN
    rcases hopl with rfl | rfl <;> exact ⟨le_rfl, h1N⟩
  have hlb := segmentedStream_multiAI_lb (m := n) (n := n) (N := N) (le_refl n) hn_ge hnN
    (ValidPQBounded N) (mmn10PQSegA N0) (mmn10PQSegB N0) (mmn10PQBackA N0 padPairs)
    (fun x k c => by
      rw [dyckToPQ_mmn10Word_eq]
      simp only [List.length_append, dyckToPQ, dyckToPQ_length, hpad_len]
      rw [mmn10Word_length]
      dsimp [N, padPairs]; ring)
    (fun x k c => by
      rw [dyckToPQ_mmn10Word_eq]
      have hwl : (mmn10Word x k c).length ≤ N0 := by
        rw [mmn10Word_length]; dsimp [N0]; exact le_of_eq (by ring)
      have hlem := lem_4_3_dyck_to_pq hN0_pos (mmn10Word x k c) hwl
      have hdyck := dyck_mmn10Word_iff x k c
      have hbase_keys : ∀ op ∈ dyckToPQ N0 (mmn10Word x k c), 1 ≤ op.val ∧ op.val ≤ N := by
        intro op hop
        have hk := dyckToPQ_keys_le hN0_pos 0 (mmn10Word x k c) (by simpa using hwl) op hop
        exact ⟨hk.1, le_trans hk.2 (by dsimp [N0, N]; omega)⟩
      constructor
      · rintro ⟨_, hpq⟩
        unfold ValidPQ at hpq
        rw [pqRun_append] at hpq
        cases hrun : pqRun (some 0) (dyckToPQ N0 (mmn10Word x k c)) with
        | none => rw [hrun, pqRun_none] at hpq; cases hpq
        | some M =>
          have hMpos : ∀ v ∈ M, 1 ≤ v :=
            pqRun_pos_invariant _ (fun op ho => (hbase_keys op ho).1) 0 (fun _ hv => by simp at hv)
              M hrun
          rw [hrun, pqRun_replicate_ins1_ext1 padPairs (some M) (fun _ h => by cases h; exact hMpos)]
            at hpq
          have hM0 : M = 0 := by cases hpq; rfl
          subst hM0
          have hvpq : ValidPQBounded (4 * N0) (dyckToPQ N0 (mmn10Word x k c)) := by
            refine ⟨fun op ho => ⟨(hbase_keys op ho).1, le_trans (hbase_keys op ho).2
              (by dsimp [N0, N]; omega)⟩, hrun⟩
          exact hdyck.mp (hlem.mpr hvpq)
      · intro hma
        have hvpq := hlem.mp (hdyck.mpr hma)
        refine ⟨fun op hop => ?_, ?_⟩
        · rcases List.mem_append.mp hop with hop1 | hop2
          · exact hbase_keys op hop1
          · exact hpad_keys op hop2
        · unfold ValidPQ at hvpq ⊢
          rw [pqRun_append, hvpq.2,
            pqRun_replicate_ins1_ext1 padPairs (some 0) (fun _ h v hv => by cases h; simp at hv)])
    A (by dsimp [N]; simpa [Nat.cast_mul, Nat.cast_pow] using hA)
  have hsqrt : Real.sqrt (8 * n ^ 2 : ℝ) ≤ (29 / 10 : ℝ) * (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  have h14000 : (1 / 14000 : ℝ) * Real.sqrt (8 * n ^ 2 : ℝ) ≤ (1 / 4800 : ℝ) * (n : ℝ) := by
    calc (1 / 14000 : ℝ) * Real.sqrt (8 * n ^ 2 : ℝ)
        ≤ (1 / 14000 : ℝ) * ((29 / 10 : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ ≤ (1 / 4800 : ℝ) * (n : ℝ) := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
  exact le_trans h14000 hlb

/-- Deterministic stack transition over `Stack k` (identical to `dyckStep`, written over
explicit `Bracket k` alphabet). -/
abbrev StackOp (k : Nat) : Type :=
  Bracket k

/-- Stack language `STACK(k)` of balanced push/pop traces over `k` symbols. -/
def ValidStack (k : Nat) (σ : List (StackOp k)) : Prop :=
  Dyck k σ

/-- **`CCK10 Theorem 4.11` (Stack Lower Bound, `thm_4_11_stack_lb`):**
Every `p`-pass `s`-bit streaming algorithm recognizing `STACK(2)` on streams of length
`N = 4 * n ^ 2` (`n ≥ 2 ^ 9600`) with error `≤ 1 / (log₂ N) ^ 2` satisfies
`p * s ≥ (1 / 9600) * √N`. -/
theorem thm_4_11_stack_lb {n p s : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (A : StreamAlg (StackOp 2) p s)
    (hA : A.SolvesLangWithErr (ValidStack 2) (4 * n ^ 2) (1 / (Real.logb 2 (4 * n ^ 2)) ^ 2)) :
    (1 / 9600 : ℝ) * Real.sqrt (4 * n ^ 2 : ℝ) ≤ (p * s : ℝ) :=
  thm_4_4_dyck2_lb hn_ge A hA

end DyckToPQAndLowerBounds

end PNP.CCK10DyckAndPriorityQueueStreamingTheorem
