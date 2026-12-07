/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvMRSS00BPPVsEXPZeroOneLawCore

/-!
# Buhrman–van Melkebeek–Regan–Sivakumar–Strauss (2000): Good-Randomness Betting Game & Zero-One Law

This module completes the `BPP` vs. `EXP` betting-game construction of Harry Buhrman,
Dieter van Melkebeek, Kenneth W. Regan, D. Sivakumar, and Martin Strauss,
*"A Generalization of Resource-Bounded Measure, with Application to the BPP vs. EXP Problem"*,
*SIAM Journal on Computing* **30**(2):576–601, 2000 (`doi:10.1137/s0097539798343891`; extended
abstract in *15th STACS '98*, LNCS 1373, pp. 161–171, 1998, `doi:10.1007/bfb0028558`).

## Contents

1. **Good-Randomness `EXP` Non-Monotonic Betting Game (`X₂`):**
   - Interleaved multi-account non-monotonic `P2BettingGame` querying coin blocks before target
     words, witnessing `HasBetMeasureZero (GoodRandExpSet p m T)` unconditionally
     (`bvmrss00_good_rand_exp_has_bet_measure_zero`).
2. **Two-Game Cover of `EXP` under `EXP ⊆ BPP` and Zero-One Dichotomy:**
   - `bvmrss00_bpp_eq_exp_implies_exp_two_game_cover`: under `EXP ⊆ BPP`, `InEXP ⊆ X₁ ∪ X₂`
     with `HasLutzMeasureZero X₁` and `HasBetMeasureZero X₂`.
   - `bvmrss00_finite_union_implies_bpp_ne_exp`: binary-union closure of non-monotonic
     `p₂`-betting-game measure zero implies `BPP ≠ EXP`.
   - `bvmrss00_martingale_on_good_rand_implies_bpp_ne_exp`: lifting `GoodRandExpSet` to Lutz
     `p₂`-measure zero implies `BPP ≠ EXP`.
   - `bvmrss00_bpp_vs_exp_betting_dichotomy`: unified zero-one dichotomy theorem.
-/

set_option autoImplicit false

namespace PNP.BvMRSS00

open scoped BigOperators

private theorem pow_succ_le_two_mul_pow (d m : ℕ) (hm : 2 * d ≤ m) :
    (m + 1) ^ d ≤ 2 * m ^ d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have haux : ∀ k ≤ d, (m + 1) ^ k * (2 * d - k) ≤ 2 * d * m ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hlin : (m + 1) * (2 * d - (k + 1)) ≤ m * (2 * d - k) := by
          have h1 : 2 * d - k = (2 * d - (k + 1)) + 1 := by omega
          have hsub : 2 * d - (k + 1) ≤ m := by omega
          rw [h1]; nlinarith
        calc (m + 1) ^ (k + 1) * (2 * d - (k + 1))
            = (m + 1) ^ k * ((m + 1) * (2 * d - (k + 1))) := by rw [Nat.pow_succ]; ring
          _ ≤ (m + 1) ^ k * (m * (2 * d - k)) := Nat.mul_le_mul_left _ hlin
          _ = ((m + 1) ^ k * (2 * d - k)) * m := by ring
          _ ≤ (2 * d * m ^ k) * m := Nat.mul_le_mul_right _ hih
          _ = 2 * d * m ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hfin := haux d (le_refl d)
    have hsub : 2 * d - d = d := by omega
    rw [hsub] at hfin
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc, Nat.mul_comm d (m ^ d)] using hfin)
      (by omega : 0 < d)

/-- Eventual exponential dominance: for every polynomial `p : PolyBound`, there exists `N₀` such
that `p.eval n ≤ 2 ^ n` for all `n ≥ N₀`. -/
theorem exists_forall_poly_le_two_pow (p : PolyBound) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, p.eval n ≤ 2 ^ n := by
  obtain ⟨n₀, hn₀⟩ := two_pow_dominates_poly p.c p.k (2 ^ (2 * p.k))
  have hge : 2 * p.k ≤ n₀ := by
    by_contra hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : n₀ + 1 ≤ 2 * p.k)
    have := Nat.one_le_two_pow (n := n₀); rw [Nat.pow_succ] at *; omega
  refine ⟨n₀, fun n hn => ?_⟩
  have hpos_d : 1 ≤ 2 ^ (2 * p.k) := Nat.one_le_two_pow
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => simp only [Nat.add_zero, PolyBound.eval]; omega
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 : ((n₀ + r) + 2) ^ p.k ≤ 2 * ((n₀ + r) + 1) ^ p.k :=
      pow_succ_le_two_mul_pow p.k ((n₀ + r) + 1) (by omega)
    simp only [PolyBound.eval] at h1 ⊢
    rw [show n₀ + (r + 1) = (n₀ + r) + 1 by omega, Nat.pow_succ]
    calc p.c * ((n₀ + r) + 1 + 1) ^ p.k
        ≤ p.c * (2 * ((n₀ + r) + 1) ^ p.k) := Nat.mul_le_mul_left _ h2
      _ = 2 * (p.c * ((n₀ + r) + 1) ^ p.k) := by ring
      _ ≤ 2 * 2 ^ (n₀ + r) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (n₀ + r) * 2 := Nat.mul_comm _ _

/-- The good-randomness `EXP` class `X₂` for `(p, m, T)` on `kExpLang`. -/
def GoodRandExpSet (p : PNP.BinaryMachine.Program) (m T : PolyBound) : Set Lang :=
  {A | InEXP A ∧ ∃ N₁ : ℕ, ∀ y : Word, N₁ ≤ y.length → ampEvalNat p m T y (oracleCoins A m y) = kExpLang y}

/-- Target word at stage `idx`: `false :: natToWord idx` (disjoint from all coin queries). -/
def stageTarget (idx : ℕ) : Word := false :: natToWord idx

/-- Account identifier `a = (Nat.unpair idx).1` (encoding `(e, N₀)`) owning stage `idx`. -/
def stageAcct (idx : ℕ) : ℕ := (Nat.unpair idx).1

/-- `kExpLang` instance associated with stage `idx`. -/
def stageInst (idx : ℕ) : Word :=
  encodeExpInstance (Nat.unpair (stageAcct idx)).1 (stageTarget idx) (2 ^ (stageTarget idx).length)

/-- Number of betting-game steps in stage `idx`: `ampR m |stageInst idx|` coin queries plus `1` target query. -/
def stageLen (m : PolyBound) (idx : ℕ) : ℕ := ampR m (stageInst idx).length + 1

/-- Cumulative step index where stage `idx` begins. -/
def stageStart (m : PolyBound) (idx : ℕ) : ℕ := ∑ i ∈ Finset.range idx, stageLen m i

/-- Bounded loop decoding step `t` into `(idx, sub)` with `t = stageStart m idx + sub`. -/
def stageOfStepAux (m : PolyBound) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, curIdx, rem => (curIdx, rem)
  | fuel + 1, curIdx, rem =>
    let sz := stageLen m curIdx
    if rem < sz then (curIdx, rem) else stageOfStepAux m fuel (curIdx + 1) (rem - sz)

/-- Stage and sub-step `(idx, sub)` of step `t` in the non-monotonic schedule. -/
def stageOfStep (m : PolyBound) (t : ℕ) : ℕ × ℕ := stageOfStepAux m t 0 t

private theorem stageOfStepAux_spec (m : PolyBound) :
    ∀ fuel curIdx rem, rem ≤ fuel →
      let res := stageOfStepAux m fuel curIdx rem
      res.2 < stageLen m res.1 ∧
      curIdx ≤ res.1 ∧
      rem = (∑ i ∈ Finset.Ico curIdx res.1, stageLen m i) + res.2
  | 0, curIdx, rem, hrem => by
    have hr0 : rem = 0 := by omega
    subst hr0; simp [stageOfStepAux, stageLen]
  | fuel + 1, curIdx, rem, hrem => by
    unfold stageOfStepAux; dsimp only
    split_ifs with hlt
    · simp [hlt]
    · have hsz : 1 ≤ stageLen m curIdx := by unfold stageLen; omega
      have ih := stageOfStepAux_spec m fuel (curIdx + 1) (rem - stageLen m curIdx) (by omega)
      dsimp only at ih
      refine ⟨ih.1, by omega, ?_⟩
      have hsplit : ∑ i ∈ Finset.Ico curIdx (stageOfStepAux m fuel (curIdx + 1) (rem - stageLen m curIdx)).1,
          stageLen m i = stageLen m curIdx +
          ∑ i ∈ Finset.Ico (curIdx + 1) (stageOfStepAux m fuel (curIdx + 1) (rem - stageLen m curIdx)).1,
          stageLen m i := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot
          (by omega : curIdx < (stageOfStepAux m fuel (curIdx + 1) (rem - stageLen m curIdx)).1)]
      omega

private theorem stageOfStep_spec (m : PolyBound) (t : ℕ) :
    (stageOfStep m t).2 < stageLen m (stageOfStep m t).1 ∧
    t = stageStart m (stageOfStep m t).1 + (stageOfStep m t).2 := by
  have h := stageOfStepAux_spec m t 0 t (le_refl t)
  dsimp only at h
  refine ⟨h.1, ?_⟩
  unfold stageOfStep stageStart
  simpa only [Nat.Ico_zero_eq_range] using h.2.2

private theorem stageStart_mono (m : PolyBound) {a b : ℕ} (h : a ≤ b) :
    stageStart m a ≤ stageStart m b := by
  unfold stageStart
  exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) h))

private theorem stageOfStep_eq_iff (m : PolyBound) (t idx sub : ℕ) :
    stageOfStep m t = (idx, sub) ↔ sub < stageLen m idx ∧ t = stageStart m idx + sub := by
  constructor
  · intro h; have hs := stageOfStep_spec m t; rw [h] at hs; exact hs
  · rintro ⟨hsub, ht⟩
    have hs := stageOfStep_spec m t
    set res := stageOfStep m t
    have hidx : res.1 = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : stageStart m (res.1 + 1) ≤ stageStart m idx := stageStart_mono m hlt
        have h2 : stageStart m (res.1 + 1) = stageStart m res.1 + stageLen m res.1 :=
          Finset.sum_range_succ _ _
        omega
      · have h1 : stageStart m (idx + 1) ≤ stageStart m res.1 := stageStart_mono m hgt
        have h2 : stageStart m (idx + 1) = stageStart m idx + stageLen m idx :=
          Finset.sum_range_succ _ _
        omega
    have hsub_eq : res.2 = sub := by rw [hidx] at hs; omega
    exact Prod.ext hidx hsub_eq

/-- Fixed non-monotonic query schedule for `goodRandExpGame`: queries all `ampR m |stageInst idx|`
long coin words before jumping back to the shorter `stageTarget idx`. -/
def schedWord (m : PolyBound) (t : ℕ) : Word :=
  let (idx, sub) := stageOfStep m t
  if sub < ampR m (stageInst idx).length then natToWord (coinBase m (stageInst idx) + sub)
  else stageTarget idx

private theorem stageTarget_injective : Function.Injective stageTarget := by
  intro a b h
  unfold stageTarget at h
  exact natToWord_injective (List.cons.inj h).2

private theorem stageInst_injective : Function.Injective stageInst := by
  intro a b h
  have hd := congrArg decodeExpInstance h
  simp only [stageInst, decodeExpInstance_encodeExpInstance] at hd
  exact stageTarget_injective (Prod.mk.inj (Prod.mk.inj hd).2).1

/-- Every step in `schedWord m` queries a distinct binary word (global no-repeat invariant). -/
theorem schedWord_injective (m : PolyBound) : Function.Injective (schedWord m) := by
  intro t₁ t₂ heq
  have hs1 := stageOfStep_spec m t₁; have hs2 := stageOfStep_spec m t₂
  set p1 := stageOfStep m t₁; set p2 := stageOfStep m t₂
  have hp : p1 = p2 := by
    unfold schedWord at heq
    change (if p1.2 < ampR m (stageInst p1.1).length then _ else _) =
      (if p2.2 < ampR m (stageInst p2.1).length then _ else _) at heq
    split_ifs at heq with h1 h2 h2
    · have hcb := coinBase_injective m h1 h2 (natToWord_injective heq)
      exact Prod.ext (stageInst_injective hcb.1) hcb.2
    · exact False.elim (coinWord_ne_cons_false m (stageInst p1.1) p1.2 h1 (natToWord p2.1) heq)
    · exact False.elim (coinWord_ne_cons_false m (stageInst p2.1) p2.2 h2 (natToWord p1.1) heq.symm)
    · have h1eq : p1.2 = ampR m (stageInst p1.1).length := by unfold stageLen at hs1; omega
      have h2eq : p2.2 = ampR m (stageInst p2.1).length := by unfold stageLen at hs2; omega
      have hidx : p1.1 = p2.1 := stageTarget_injective heq
      exact Prod.ext hidx (by rw [h1eq, h2eq, hidx])
  rw [hs1.2, hs2.2, hp]

/-- Look up the Boolean answer recorded for `q` in history `h` (defaulting to `false`). -/
def histBit (h : History) (q : Word) : Bool :=
  match h.find? (fun p => decide (p.1 = q)) with
  | some (_, b) => b
  | none => false

/-- Auxiliary coin packing extracted from history `h` for word `y`. -/
def histCoinsAux (m : PolyBound) (h : History) (y : Word) : ℕ → ℕ
  | 0 => 0
  | r + 1 => histCoinsAux m h y r + if histBit h (natToWord (coinBase m y + r)) then 2 ^ r else 0

/-- Full coin integer extracted from history `h` for word `y`. -/
def histCoins (m : PolyBound) (h : History) (y : Word) : ℕ :=
  histCoinsAux m h y (ampR m y.length)

/-- Replay account `a` across its earlier stages `k < mIdx` from history `h`, returning `(alive, wins)`. -/
def acctReplay (p : PNP.BinaryMachine.Program) (m T : PolyBound) (h : History) (a N₀ : ℕ) :
    ℕ → Bool × ℕ
  | 0 => (true, 0)
  | k + 1 =>
    let (al, w) := acctReplay p m T h a N₀ k
    let idx' := Nat.pair a k
    if N₀ ≤ (stageTarget idx').length then
      let pred' := ampEvalNat p m T (stageInst idx') (histCoins m h (stageInst idx'))
      let act' := histBit h (stageTarget idx')
      (al && (pred' == act'), w + 1)
    else (al, w)

/-- Non-monotonic betting game `goodRandExpGame` defeating `GoodRandExpSet p m T`. -/
def goodRandExpGame (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BettingGame where
  initCap := 1
  nextQuery h := schedWord m h.length
  bet h :=
    let (idx, sub) := stageOfStep m h.length
    if sub < ampR m (stageInst idx).length then 0
    else
      let a := (Nat.unpair idx).1
      let mIdx := (Nat.unpair idx).2
      let N₀ := (Nat.unpair a).2
      if N₀ ≤ (stageTarget idx).length then
        let (al, w) := acctReplay p m T h a N₀ mIdx
        if al then
          let pred := ampEvalNat p m T (stageInst idx) (histCoins m h (stageInst idx))
          let stake : ℚ := (2 : ℚ) ^ w / (2 : ℚ) ^ (a + 1)
          if pred then stake else -stake
        else 0
      else 0

private theorem goodRandExpGame_history_find (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (σ : List Bool) (j : ℕ) (hj : j < σ.length) :
    ((goodRandExpGame p m T).runOnBits σ).history.find? (fun pr => decide (pr.1 = schedWord m j)) =
      some (schedWord m j, σ[j]'hj) := by
  induction σ using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton σ b ih =>
    rw [(goodRandExpGame p m T).runOnBits_append_singleton, BettingGame.step, List.find?_cons]
    have hq : (goodRandExpGame p m T).nextQuery ((goodRandExpGame p m T).runOnBits σ).history =
        schedWord m σ.length := by
      change schedWord m ((goodRandExpGame p m T).runOnBits σ).history.length = _
      rw [(goodRandExpGame p m T).runOnBits_history_length]
    rw [hq]
    by_cases hlt : j < σ.length
    · have hne : schedWord m σ.length ≠ schedWord m j := fun h => by
        have := schedWord_injective m h; omega
      simp only [decide_eq_false hne, List.getElem_append_left hlt]
      exact ih hlt
    · have hjeq : j = σ.length := by simp at hj; omega
      subst hjeq; simp

private theorem goodRandExpGame_histBit_stable (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (σ : List Bool) (b : Bool) (j : ℕ) (hj : j < σ.length) :
    histBit ((goodRandExpGame p m T).runOnBits (σ ++ [b])).history (schedWord m j) =
      histBit ((goodRandExpGame p m T).runOnBits σ).history (schedWord m j) := by
  unfold histBit
  rw [goodRandExpGame_history_find p m T (σ ++ [b]) j (by simp; omega),
    goodRandExpGame_history_find p m T σ j hj, List.getElem_append_left hj]

private theorem goodRandExpGame_histCoins_stable (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (σ : List Bool) (b : Bool) (idx : ℕ) (hdone : stageStart m idx + ampR m (stageInst idx).length ≤ σ.length) :
    histCoins m ((goodRandExpGame p m T).runOnBits (σ ++ [b])).history (stageInst idx) =
      histCoins m ((goodRandExpGame p m T).runOnBits σ).history (stageInst idx) := by
  have haux : ∀ r ≤ ampR m (stageInst idx).length,
      histCoinsAux m ((goodRandExpGame p m T).runOnBits (σ ++ [b])).history (stageInst idx) r =
        histCoinsAux m ((goodRandExpGame p m T).runOnBits σ).history (stageInst idx) r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hj : stageStart m idx + r < σ.length := by omega
      have hst : stageOfStep m (stageStart m idx + r) = (idx, r) :=
        (stageOfStep_eq_iff m _ idx r).mpr ⟨by unfold stageLen; omega, rfl⟩
      have hq : schedWord m (stageStart m idx + r) = natToWord (coinBase m (stageInst idx) + r) := by
        unfold schedWord; rw [hst]; simp [show r < ampR m (stageInst idx).length by omega]
      have hbit := goodRandExpGame_histBit_stable p m T σ b (stageStart m idx + r) hj
      rw [hq] at hbit
      simp only [histCoinsAux, ih (by omega), hbit]
  exact haux _ (le_refl _)

private theorem pair_lt_pair_of_lt (a k₁ k₂ : ℕ) (h : k₁ < k₂) :
    Nat.pair a k₁ < Nat.pair a k₂ := by
  unfold Nat.pair
  split_ifs with h1 h2 h2 <;> nlinarith

private theorem goodRandExpGame_acctReplay_stable (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (σ : List Bool) (b : Bool) (a N₀ k : ℕ)
    (hdone : ∀ j < k, stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) ≤ σ.length) :
    acctReplay p m T ((goodRandExpGame p m T).runOnBits (σ ++ [b])).history a N₀ k =
      acctReplay p m T ((goodRandExpGame p m T).runOnBits σ).history a N₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hdk := hdone k (Nat.lt_succ_self k)
    have hst : stageOfStep m (stageStart m (Nat.pair a k) + ampR m (stageInst (Nat.pair a k)).length) =
        (Nat.pair a k, ampR m (stageInst (Nat.pair a k)).length) :=
      (stageOfStep_eq_iff m _ _ _).mpr ⟨by unfold stageLen; omega, rfl⟩
    have hq : schedWord m (stageStart m (Nat.pair a k) + ampR m (stageInst (Nat.pair a k)).length) =
        stageTarget (Nat.pair a k) := by
      unfold schedWord; rw [hst]; simp
    have hbit := goodRandExpGame_histBit_stable p m T σ b
      (stageStart m (Nat.pair a k) + ampR m (stageInst (Nat.pair a k)).length)
      (by unfold stageLen at hdk; omega)
    rw [hq] at hbit
    have hc := goodRandExpGame_histCoins_stable p m T σ b (Nat.pair a k)
      (by unfold stageLen at hdk; omega)
    simp only [acctReplay, ih (fun j hj => hdone j (by omega)), hc, hbit]

/-- Tracked balance of account `a` after oracle-answer prefix `σ`. -/
private def acctBal (p : PNP.BinaryMachine.Program) (m T : PolyBound) (a : ℕ) : List Bool → ℚ
  | [] => (1 : ℚ) / (2 : ℚ) ^ (a + 1)
  | x :: xs =>
    let σ := x :: xs
    let last := σ.getLastD false
    let prev := σ.dropLast
    let h := ((goodRandExpGame p m T).runOnBits prev).history
    let (idx, sub) := stageOfStep m prev.length
    if sub = ampR m (stageInst idx).length ∧ (Nat.unpair idx).1 = a ∧
        (Nat.unpair a).2 ≤ (stageTarget idx).length then
      let (al, w) := acctReplay p m T h a (Nat.unpair a).2 (Nat.unpair idx).2
      if al then
        let pred := ampEvalNat p m T (stageInst idx) (histCoins m h (stageInst idx))
        if pred = last then (2 : ℚ) ^ (w + 1) / (2 : ℚ) ^ (a + 1) else 0
      else 0
    else acctBal p m T a prev
termination_by σ => σ.length
decreasing_by simp

private theorem acctBal_append (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (a : ℕ) (σ : List Bool) (b : Bool) :
    acctBal p m T a (σ ++ [b]) =
      let h := ((goodRandExpGame p m T).runOnBits σ).history
      let (idx, sub) := stageOfStep m σ.length
      if sub = ampR m (stageInst idx).length ∧ (Nat.unpair idx).1 = a ∧
          (Nat.unpair a).2 ≤ (stageTarget idx).length then
        let (al, w) := acctReplay p m T h a (Nat.unpair a).2 (Nat.unpair idx).2
        if al then
          let pred := ampEvalNat p m T (stageInst idx) (histCoins m h (stageInst idx))
          if pred = b then (2 : ℚ) ^ (w + 1) / (2 : ℚ) ^ (a + 1) else 0
        else 0
      else acctBal p m T a σ := by
  have hne : σ ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  conv_lhs => unfold acctBal
  cases h : σ ++ [b] with
  | nil => exact False.elim (hne h)
  | cons x xs =>
    have hlast : (x :: xs).getLastD false = b := by rw [← h]; simp
    have hdrop : (x :: xs).dropLast = σ := by rw [← h]; simp
    simp only [hlast, hdrop]

private theorem stageTarget_prev_bounds (m : PolyBound) (t a mIdx : ℕ)
    (hidx : (stageOfStep m t).1 = Nat.pair a mIdx)
    (hsub : (stageOfStep m t).2 = ampR m (stageInst (stageOfStep m t).1).length) :
    (∀ j < mIdx, stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) ≤ t) ∧
    (∀ j ≥ mIdx, t ≤ stageStart m (Nat.pair a j) + ampR m (stageInst (Nat.pair a j)).length) := by
  have hres := stageOfStep_spec m t
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h1 : stageStart m (Nat.pair a j + 1) ≤ stageStart m (Nat.pair a mIdx) :=
      stageStart_mono m (pair_lt_pair_of_lt a j mIdx hj)
    have h2 : stageStart m (Nat.pair a j + 1) =
        stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) := Finset.sum_range_succ _ _
    have ht : t = stageStart m (Nat.pair a mIdx) + (stageOfStep m t).2 := by rw [← hidx]; exact hres.2
    omega
  · by_cases hje : j = mIdx
    · subst hje; rw [hres.2, hsub, hidx]
    · have h1 : stageStart m (Nat.pair a mIdx + 1) ≤ stageStart m (Nat.pair a j) :=
        stageStart_mono m (pair_lt_pair_of_lt a mIdx j (by omega))
      have h2 : stageStart m (Nat.pair a mIdx + 1) =
          stageStart m (Nat.pair a mIdx) + stageLen m (Nat.pair a mIdx) := Finset.sum_range_succ _ _
      unfold stageLen at h2
      have ht : t = stageStart m (Nat.pair a mIdx) + ampR m (stageInst (Nat.pair a mIdx)).length := by
        rw [hres.2, hsub, hidx]
      omega

/-- Exact invariant linking `acctBal` with `acctReplay` and total capital `capitalOnBits`. -/
private theorem goodRandExpGame_balance_invariant (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (σ : List Bool) :
    (∀ a, 0 ≤ acctBal p m T a σ) ∧
    (∀ a k, (∀ j < k, stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) ≤ σ.length) →
      (∀ j ≥ k, σ.length ≤ stageStart m (Nat.pair a j) + ampR m (stageInst (Nat.pair a j)).length) →
      let (al, w) := acctReplay p m T ((goodRandExpGame p m T).runOnBits σ).history a (Nat.unpair a).2 k
      acctBal p m T a σ = if al then (2 : ℚ) ^ w / (2 : ℚ) ^ (a + 1) else 0) ∧
    (∀ M, (∀ t < σ.length, (Nat.unpair (stageOfStep m t).1).1 < M) →
      (goodRandExpGame p m T).capitalOnBits σ =
        (1 - ∑ a ∈ Finset.range M, (1 : ℚ) / (2 : ℚ) ^ (a + 1)) +
        ∑ a ∈ Finset.range M, acctBal p m T a σ) := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine ⟨fun a => by simp [acctBal], ?_, ?_⟩
    · intro a k hlt _
      have hk0 : k = 0 := by
        by_contra hne
        have h0 := hlt 0 (by omega); simp [stageLen] at h0
      subst hk0; simp [acctReplay, acctBal]
    · intro M _
      have h1 : (goodRandExpGame p m T).capitalOnBits [] = 1 := rfl
      have h2 : ∀ a, acctBal p m T a [] = (1 : ℚ) / (2 : ℚ) ^ (a + 1) := fun a => by unfold acctBal; rfl
      simp only [h1, h2]; ring
  | append_singleton σ b ih =>
    rcases ih with ⟨hnonneg, hrep, hcap⟩
    set h := ((goodRandExpGame p m T).runOnBits σ).history
    have hlen : h.length = σ.length := (goodRandExpGame p m T).runOnBits_history_length σ
    set res := stageOfStep m σ.length
    have hres : res.2 < stageLen m res.1 ∧ σ.length = stageStart m res.1 + res.2 :=
      stageOfStep_spec m σ.length
    have hnonneg' : ∀ a, 0 ≤ acctBal p m T a (σ ++ [b]) := by
      intro a; rw [acctBal_append]; dsimp only
      split_ifs <;> first | positivity | exact hnonneg a
    have hrep' : ∀ a k,
        (∀ j < k, stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) ≤ (σ ++ [b]).length) →
        (∀ j ≥ k, (σ ++ [b]).length ≤ stageStart m (Nat.pair a j) + ampR m (stageInst (Nat.pair a j)).length) →
        let (al, w) := acctReplay p m T ((goodRandExpGame p m T).runOnBits (σ ++ [b])).history a (Nat.unpair a).2 k
        acctBal p m T a (σ ++ [b]) = if al then (2 : ℚ) ^ w / (2 : ℚ) ^ (a + 1) else 0 := by
      intro a k hlt hge
      by_cases hhit : res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a
      · rcases hhit with ⟨hsub_eq, ha_eq⟩
        set mIdx := (Nat.unpair res.1).2
        have hidx_eq : res.1 = Nat.pair a mIdx := by rw [← ha_eq, Nat.pair_unpair]
        have hk_eq : k = mIdx + 1 := by
          have h1 : stageStart m (Nat.pair a mIdx) + stageLen m (Nat.pair a mIdx) = (σ ++ [b]).length := by
            simp only [List.length_append, List.length_singleton, stageLen]
            rw [← hidx_eq, hres.2, hsub_eq]; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hkl | hkg
          · have := hge mIdx (by omega); simp only [List.length_append, List.length_singleton] at this
            rw [← hidx_eq, hres.2, hsub_eq] at this; omega
          · have hprev := hlt (mIdx + 1) hkg
            have hst_mono : stageStart m (Nat.pair a mIdx + 1) ≤ stageStart m (Nat.pair a (mIdx + 1)) :=
              stageStart_mono m (pair_lt_pair_of_lt a mIdx (mIdx + 1) (Nat.lt_succ_self _))
            have hst_succ : stageStart m (Nat.pair a mIdx + 1) =
                stageStart m (Nat.pair a mIdx) + stageLen m (Nat.pair a mIdx) := Finset.sum_range_succ _ _
            have hlen_pos : 1 ≤ stageLen m (Nat.pair a (mIdx + 1)) := by unfold stageLen; omega
            omega
        subst hk_eq
        rcases stageTarget_prev_bounds m σ.length a mIdx hidx_eq hsub_eq with ⟨hprev_done, hprev_ge⟩
        have hstab := goodRandExpGame_acctReplay_stable p m T σ b a (Nat.unpair a).2 mIdx hprev_done
        have hcstab := goodRandExpGame_histCoins_stable p m T σ b (Nat.pair a mIdx) (by rw [hres.2, hsub_eq, hidx_eq])
        have hact : histBit ((goodRandExpGame p m T).runOnBits (σ ++ [b])).history
            (stageTarget (Nat.pair a mIdx)) = b := by
          unfold histBit
          have hq : schedWord m σ.length = stageTarget (Nat.pair a mIdx) := by
            unfold schedWord
            change (if res.2 < ampR m (stageInst res.1).length then _ else stageTarget res.1) = _
            rw [hsub_eq, hidx_eq]; simp
          rw [← hq, goodRandExpGame_history_find p m T (σ ++ [b]) σ.length (by simp)]
          simp
        rw [acctBal_append]; dsimp only
        change (if res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
            (Nat.unpair a).2 ≤ (stageTarget res.1).length then _ else _) = _
        rw [hsub_eq, ha_eq, hidx_eq]
        simp only [true_and, Nat.unpair_pair, acctReplay, hstab]
        by_cases hN0 : (Nat.unpair a).2 ≤ (stageTarget (Nat.pair a mIdx)).length
        · simp only [hN0, ↓reduceIte, hcstab, hact]
          rcases hpair : acctReplay p m T h a (Nat.unpair a).2 mIdx with ⟨al, w⟩
          cases al <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases hpe : ampEvalNat p m T (stageInst (Nat.pair a mIdx)) (histCoins m h (stageInst (Nat.pair a mIdx))) <;>
            cases b <;> simp
        · simp only [hN0, ↓reduceIte]
          exact hrep a mIdx hprev_done hprev_ge
      · have hnot : ¬ (res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
            (Nat.unpair a).2 ≤ (stageTarget res.1).length) := fun hc => hhit ⟨hc.1, hc.2.1⟩
        have hprev_done : ∀ j < k, stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) ≤ σ.length := by
          intro j hj
          have h1 := hlt j hj; simp only [List.length_append, List.length_singleton] at h1
          by_contra hgt
          have heq : stageStart m (Nat.pair a j) + ampR m (stageInst (Nat.pair a j)).length = σ.length := by
            unfold stageLen at h1 hgt; omega
          have hst : res = (Nat.pair a j, ampR m (stageInst (Nat.pair a j)).length) :=
            (stageOfStep_eq_iff m σ.length _ _).mpr ⟨by unfold stageLen; omega, heq.symm⟩
          exact hhit ⟨by rw [hst], by rw [hst]; simp⟩
        have hprev_ge : ∀ j ≥ k, σ.length ≤ stageStart m (Nat.pair a j) + ampR m (stageInst (Nat.pair a j)).length := by
          intro j hj; have := hge j hj; simp only [List.length_append, List.length_singleton] at this; omega
        rw [acctBal_append]; dsimp only
        change (if res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
            (Nat.unpair a).2 ≤ (stageTarget res.1).length then _ else _) = _
        simp only [hnot, ↓reduceIte]
        rw [goodRandExpGame_acctReplay_stable p m T σ b a (Nat.unpair a).2 k hprev_done]
        exact hrep a k hprev_done hprev_ge
    refine ⟨hnonneg', hrep', fun M hM => ?_⟩
    have hMprev : ∀ t < σ.length, (Nat.unpair (stageOfStep m t).1).1 < M :=
      fun t ht => hM t (by simp; omega)
    have hstep_cap : (goodRandExpGame p m T).capitalOnBits (σ ++ [b]) =
        (goodRandExpGame p m T).capitalOnBits σ +
        (if b then (goodRandExpGame p m T).bet h else -(goodRandExpGame p m T).bet h) := by
      rw [BettingGame.capitalOnBits, (goodRandExpGame p m T).runOnBits_append_singleton, BettingGame.step]
      rfl
    rw [hstep_cap, hcap M hMprev]
    by_cases hact_step : res.2 = ampR m (stageInst res.1).length ∧
        (Nat.unpair (Nat.unpair res.1).1).2 ≤ (stageTarget res.1).length
    · set a₀ := (Nat.unpair res.1).1
      set mIdx := (Nat.unpair res.1).2
      have ha₀_lt : a₀ < M := hM σ.length (by simp)
      have hidx_eq : res.1 = Nat.pair a₀ mIdx := (Nat.pair_unpair res.1).symm
      rcases stageTarget_prev_bounds m σ.length a₀ mIdx hidx_eq hact_step.1 with ⟨hprev_done, hprev_ge⟩
      have hbal_a₀ := hrep a₀ mIdx hprev_done hprev_ge
      have hsum_diff : ∑ a ∈ Finset.range M, acctBal p m T a (σ ++ [b]) =
          (∑ a ∈ Finset.range M, acctBal p m T a σ) + (acctBal p m T a₀ (σ ++ [b]) - acctBal p m T a₀ σ) := by
        have hmem : a₀ ∈ Finset.range M := Finset.mem_range.mpr ha₀_lt
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun a => acctBal p m T a σ) hmem]
        have heq_other : ∑ a ∈ (Finset.range M).erase a₀, acctBal p m T a (σ ++ [b]) =
            ∑ a ∈ (Finset.range M).erase a₀, acctBal p m T a σ := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          rw [acctBal_append]; dsimp only
          have hf : ¬ (res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
              (Nat.unpair a).2 ≤ (stageTarget res.1).length) := fun hc => hne hc.2.1.symm
          change (if res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
              (Nat.unpair a).2 ≤ (stageTarget res.1).length then _ else _) = _
          simp only [hf, ↓reduceIte]
        rw [heq_other]; ring
      rw [hsum_diff]
      have hdelta : (if b then (goodRandExpGame p m T).bet h else -(goodRandExpGame p m T).bet h) =
          acctBal p m T a₀ (σ ++ [b]) - acctBal p m T a₀ σ := by
        have hbal_next : acctBal p m T a₀ (σ ++ [b]) =
            let (al, w) := acctReplay p m T h a₀ (Nat.unpair a₀).2 mIdx
            if al then
              let pred := ampEvalNat p m T (stageInst res.1) (histCoins m h (stageInst res.1))
              if pred = b then (2 : ℚ) ^ (w + 1) / (2 : ℚ) ^ (a₀ + 1) else 0
            else 0 := by
          rw [acctBal_append]; dsimp only
          have hcond : res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a₀ ∧
              (Nat.unpair a₀).2 ≤ (stageTarget res.1).length := ⟨hact_step.1, rfl, hact_step.2⟩
          exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
        have hbet_eq : (goodRandExpGame p m T).bet h =
            let (al, w) := acctReplay p m T h a₀ (Nat.unpair a₀).2 mIdx
            if al then
              let pred := ampEvalNat p m T (stageInst res.1) (histCoins m h (stageInst res.1))
              let stake : ℚ := (2 : ℚ) ^ w / (2 : ℚ) ^ (a₀ + 1)
              if pred then stake else -stake
            else 0 := by
          unfold goodRandExpGame; dsimp only; rw [hlen]
          have hnotlt : ¬ res.2 < ampR m (stageInst res.1).length := by omega
          exact (ite_eq_right_of_eq_false _ _ (eq_false hnotlt)).trans
            (ite_eq_left_of_eq_true _ _ (eq_true hact_step.2))
        rw [hbal_next, hbet_eq]
        rcases hr : acctReplay p m T h a₀ (Nat.unpair a₀).2 mIdx with ⟨al, w⟩
        rw [hr] at hbal_a₀
        cases al
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbal_a₀ ⊢
          rw [hbal_a₀]; cases b <;> simp
        · simp only [↓reduceIte] at hbal_a₀ ⊢
          rw [hbal_a₀, pow_succ]
          cases ampEvalNat p m T (stageInst res.1) (histCoins m h (stageInst res.1)) <;> cases b <;> simp <;> ring
      linarith
    · have hbet0 : (goodRandExpGame p m T).bet h = 0 := by
        unfold goodRandExpGame; dsimp only; rw [hlen]
        by_cases hlt : res.2 < ampR m (stageInst res.1).length
        · exact ite_eq_left_of_eq_true _ _ (eq_true hlt)
        · have hsub_eq : res.2 = ampR m (stageInst res.1).length := by unfold stageLen at hres; omega
          have hnotN : ¬ (Nat.unpair (Nat.unpair res.1).1).2 ≤ (stageTarget res.1).length :=
            fun hN => hact_step ⟨hsub_eq, hN⟩
          exact (ite_eq_right_of_eq_false _ _ (eq_false hlt)).trans
            (ite_eq_right_of_eq_false _ _ (eq_false hnotN))
      have hsame : ∑ a ∈ Finset.range M, acctBal p m T a (σ ++ [b]) =
          ∑ a ∈ Finset.range M, acctBal p m T a σ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [acctBal_append]; dsimp only
        have hnot : ¬ (res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
            (Nat.unpair a).2 ≤ (stageTarget res.1).length) := fun hc => hact_step ⟨hc.1, hc.2.1 ▸ hc.2.2⟩
        change (if res.2 = ampR m (stageInst res.1).length ∧ (Nat.unpair res.1).1 = a ∧
            (Nat.unpair a).2 ≤ (stageTarget res.1).length then _ else _) = _
        simp only [hnot, ↓reduceIte]
      rw [hbet0, hsame]; cases b <;> simp

/-- `goodRandExpGame p m T` is a valid (non-negative, non-repeating, solvent) betting game. -/
theorem goodRandExpGame_valid (p : PNP.BinaryMachine.Program) (m T : PolyBound) :
    (goodRandExpGame p m T).Valid := by
  refine ⟨by norm_num [goodRandExpGame], ?_, ?_⟩
  · intro σ hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨pr, hpr, hq⟩
    have hfind : ∃ j < σ.length, pr.1 = schedWord m j := by
      clear hq
      induction σ using List.reverseRecOn with
      | nil => simp [BettingGame.runOnBits] at hpr
      | append_singleton σ b ih =>
        rw [(goodRandExpGame p m T).runOnBits_append_singleton, BettingGame.step, List.mem_cons] at hpr
        rcases hpr with rfl | htail
        · refine ⟨σ.length, by simp, ?_⟩
          change schedWord m ((goodRandExpGame p m T).runOnBits σ).history.length = _
          rw [(goodRandExpGame p m T).runOnBits_history_length]
        · rcases ih htail with ⟨j, hj, hje⟩
          exact ⟨j, by simp; omega, hje⟩
    rcases hfind with ⟨j, hj, hje⟩
    have hnq : (goodRandExpGame p m T).nextQuery ((goodRandExpGame p m T).runOnBits σ).history =
        schedWord m σ.length := by
      change schedWord m ((goodRandExpGame p m T).runOnBits σ).history.length = _
      rw [(goodRandExpGame p m T).runOnBits_history_length]
    rw [hnq, hje] at hq
    have := schedWord_injective m hq; omega
  · intro σ
    rcases goodRandExpGame_balance_invariant p m T σ with ⟨hnonneg, hrep, hcap⟩
    set h := ((goodRandExpGame p m T).runOnBits σ).history
    have hlen : h.length = σ.length := (goodRandExpGame p m T).runOnBits_history_length σ
    set res := stageOfStep m σ.length
    have hres : res.2 < stageLen m res.1 ∧ σ.length = stageStart m res.1 + res.2 :=
      stageOfStep_spec m σ.length
    set M := max ((Nat.unpair res.1).1 + 1) (σ.length + 1)
    have hM : ∀ t < σ.length, (Nat.unpair (stageOfStep m t).1).1 < M := by
      intro t ht
      have hst := stageOfStep_spec m t
      have hle1 : (stageOfStep m t).1 ≤ stageStart m (stageOfStep m t).1 := by
        unfold stageStart
        have : ∀ k, k ≤ ∑ i ∈ Finset.range k, stageLen m i := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have h1 : 1 ≤ stageLen m k := by unfold stageLen; omega
            omega
        exact this _
      have hle2 : (Nat.unpair (stageOfStep m t).1).1 ≤ (stageOfStep m t).1 := Nat.unpair_left_le _
      omega
    have hcapM := hcap M hM
    have hgeo : 0 ≤ 1 - ∑ a ∈ Finset.range M, (1 : ℚ) / (2 : ℚ) ^ (a + 1) := by
      linarith [geo_sum_half_le M]
    have hsum_nonneg : 0 ≤ ∑ a ∈ Finset.range M, acctBal p m T a σ :=
      Finset.sum_nonneg fun a _ => hnonneg a
    change |(goodRandExpGame p m T).bet h| ≤ (goodRandExpGame p m T).capitalOnBits σ
    by_cases hlt : res.2 < ampR m (stageInst res.1).length
    · have hb0 : (goodRandExpGame p m T).bet h = 0 := by
        unfold goodRandExpGame; dsimp only; rw [hlen]; exact ite_eq_left_of_eq_true _ _ (eq_true hlt)
      rw [hb0, abs_zero, hcapM]; linarith
    · set a₀ := (Nat.unpair res.1).1; set mIdx := (Nat.unpair res.1).2
      have hsub_eq : res.2 = ampR m (stageInst res.1).length := by unfold stageLen at hres; omega
      by_cases hN0 : (Nat.unpair a₀).2 ≤ (stageTarget res.1).length
      · have hidx_eq : res.1 = Nat.pair a₀ mIdx := (Nat.pair_unpair res.1).symm
        rcases stageTarget_prev_bounds m σ.length a₀ mIdx hidx_eq hsub_eq with ⟨hprev_done, hprev_ge⟩
        have hbal := hrep a₀ mIdx hprev_done hprev_ge
        have hterm := Finset.single_le_sum (f := fun a => acctBal p m T a σ) (fun a _ => hnonneg a)
          (Finset.mem_range.mpr (by omega : a₀ < M))
        have hbet_eq : (goodRandExpGame p m T).bet h =
            let (al, w) := acctReplay p m T h a₀ (Nat.unpair a₀).2 mIdx
            if al then
              let pred := ampEvalNat p m T (stageInst res.1) (histCoins m h (stageInst res.1))
              let stake : ℚ := (2 : ℚ) ^ w / (2 : ℚ) ^ (a₀ + 1)
              if pred then stake else -stake
            else 0 := by
          unfold goodRandExpGame; dsimp only; rw [hlen]
          exact (ite_eq_right_of_eq_false _ _ (eq_false hlt)).trans (ite_eq_left_of_eq_true _ _ (eq_true hN0))
        rw [hbet_eq]
        rcases hr : acctReplay p m T h a₀ (Nat.unpair a₀).2 mIdx with ⟨al, w⟩
        rw [hr] at hbal
        cases al
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero] at hbal ⊢
          linarith
        · simp only [↓reduceIte] at hbal ⊢
          have hst_pos : (0 : ℚ) ≤ (2 : ℚ) ^ w / (2 : ℚ) ^ (a₀ + 1) := by positivity
          have habs : |if ampEvalNat p m T (stageInst res.1) (histCoins m h (stageInst res.1)) = true
              then (2 : ℚ) ^ w / (2 : ℚ) ^ (a₀ + 1) else -((2 : ℚ) ^ w / (2 : ℚ) ^ (a₀ + 1))| =
              (2 : ℚ) ^ w / (2 : ℚ) ^ (a₀ + 1) := by
            cases ampEvalNat p m T (stageInst res.1) (histCoins m h (stageInst res.1)) <;>
              simp [abs_of_nonneg hst_pos]
          rw [habs, ← hbal, hcapM]; linarith
      · have hb0 : (goodRandExpGame p m T).bet h = 0 := by
          unfold goodRandExpGame; dsimp only; rw [hlen]
          exact (ite_eq_right_of_eq_false _ _ (eq_false hlt)).trans (ite_eq_right_of_eq_false _ _ (eq_false hN0))
        rw [hb0, abs_zero, hcapM]; linarith

/-- `goodRandExpGame p m T` succeeds on every oracle `A ∈ GoodRandExpSet p m T`. -/
theorem goodRandExpGame_succeeds (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (A : Lang) (hA : A ∈ GoodRandExpSet p m T) : (goodRandExpGame p m T).Succeeds A := by
  rcases hA with ⟨⟨P, pA, hP⟩, N₁, hGood⟩
  obtain ⟨N₂, hN₂⟩ := exists_forall_poly_le_two_pow pA
  set e := encodeProg P; set N₀ := max N₁ N₂; set a := Nat.pair e N₀
  intro M
  obtain ⟨B, hB⟩ := rat_exists_nat_ge (M + 2)
  set K := a + B + 2 ^ N₀ + 4
  set t := stageStart m (Nat.pair a K)
  refine ⟨t, ?_⟩
  set σ := (goodRandExpGame p m T).oracleAnswers A t
  have hσ_len : σ.length = t := (goodRandExpGame p m T).oracleAnswers_length A t
  have hrun_eq : (goodRandExpGame p m T).runState A t = (goodRandExpGame p m T).runOnBits σ :=
    (goodRandExpGame p m T).runState_eq_runOnBits A t
  have hbit_A : ∀ j < t, histBit ((goodRandExpGame p m T).runOnBits σ).history (schedWord m j) =
      A (schedWord m j) := by
    intro j hj
    unfold histBit
    have hfind := goodRandExpGame_history_find p m T σ j (by omega)
    rw [hfind]
    have hmem : (schedWord m j, σ[j]'(by omega)) ∈ ((goodRandExpGame p m T).runState A t).history := by
      rw [hrun_eq]; exact List.mem_of_find?_eq_some hfind
    exact (goodRandExpGame p m T).runState_history_sound A t _ hmem
  have hcoins_A : ∀ idx, stageStart m idx + ampR m (stageInst idx).length ≤ t →
      histCoins m ((goodRandExpGame p m T).runOnBits σ).history (stageInst idx) =
        oracleCoins A m (stageInst idx) := by
    intro idx hdone
    have haux : ∀ r ≤ ampR m (stageInst idx).length,
        histCoinsAux m ((goodRandExpGame p m T).runOnBits σ).history (stageInst idx) r =
          oracleCoinsAux A m (stageInst idx) r := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hst : stageOfStep m (stageStart m idx + r) = (idx, r) :=
          (stageOfStep_eq_iff m _ idx r).mpr ⟨by unfold stageLen; omega, rfl⟩
        have hq : schedWord m (stageStart m idx + r) = natToWord (coinBase m (stageInst idx) + r) := by
          unfold schedWord; rw [hst]; simp [show r < ampR m (stageInst idx).length by omega]
        have hb := hbit_A (stageStart m idx + r) (by omega)
        rw [hq] at hb
        simp only [histCoinsAux, oracleCoinsAux, ih (by omega), hb]
    exact haux _ (le_refl _)
  have hdone_K : ∀ j < K, stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) ≤ σ.length := by
    intro j hj
    rw [hσ_len]
    have h1 : stageStart m (Nat.pair a j + 1) ≤ stageStart m (Nat.pair a K) :=
      stageStart_mono m (pair_lt_pair_of_lt a j K hj)
    have h2 : stageStart m (Nat.pair a j + 1) = stageStart m (Nat.pair a j) + stageLen m (Nat.pair a j) :=
      Finset.sum_range_succ _ _
    omega
  have hge_K : ∀ j ≥ K, σ.length ≤ stageStart m (Nat.pair a j) + ampR m (stageInst (Nat.pair a j)).length := by
    intro j hj
    rw [hσ_len]
    have h1 : stageStart m (Nat.pair a K) ≤ stageStart m (Nat.pair a j) := by
      by_cases hje : j = K
      · subst hje; exact le_refl _
      · exact stageStart_mono m (le_of_lt (pair_lt_pair_of_lt a K j (by omega)))
    omega
  have hal_wins : ∀ k ≤ K,
      let r := acctReplay p m T ((goodRandExpGame p m T).runOnBits σ).history a N₀ k
      r.1 = true ∧ (k - 2 ^ N₀) ≤ r.2 := by
    intro k; induction k with
    | zero => intro _; simp [acctReplay]
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hal, hwins⟩
      set idx' := Nat.pair a k
      have hd := hdone_K k (by omega)
      simp only [acctReplay]
      rcases hr : acctReplay p m T ((goodRandExpGame p m T).runOnBits σ).history a N₀ k with ⟨al', w'⟩
      rw [hr] at hal hwins; dsimp only at hal hwins; subst hal
      by_cases hN : N₀ ≤ (stageTarget (Nat.pair a k)).length
      · simp only [hN, ↓reduceIte, Bool.true_and]
        have hlen_inst : N₁ ≤ (stageInst idx').length := by
          have h1 : (stageTarget idx').length ≤ (stageInst idx').length := by
            unfold stageInst encodeExpInstance; simp; have := nat_le_two_pow (stageTarget idx').length; omega
          have h2 : N₁ ≤ N₀ := le_max_left N₁ N₂
          have h3 : N₀ ≤ (stageTarget idx').length := hN
          omega
        have hdone_lt : stageStart m idx' + ampR m (stageInst idx').length < t := by
          have hd' : stageStart m idx' + (ampR m (stageInst idx').length + 1) ≤ t := by
            simpa only [stageLen, hσ_len] using hd
          omega
        have hhc := hcoins_A idx' (le_of_lt hdone_lt)
        have hgood_k := hGood (stageInst idx') hlen_inst
        have hkexp_eq : kExpLang (stageInst idx') = A (stageTarget idx') := by
          unfold kExpLang stageInst stageAcct
          simp only [decodeExpInstance_encodeExpInstance, show idx' = Nat.pair a k from rfl,
            Nat.unpair_pair, show a = Nat.pair e N₀ from rfl, e, decodeProg_encodeProg]
          have hN2_le : N₂ ≤ (stageTarget (Nat.pair (Nat.pair (encodeProg P) N₀) k)).length := by
            have h1 : N₂ ≤ N₀ := le_max_right N₁ N₂
            change N₀ ≤ (stageTarget (Nat.pair (Nat.pair (encodeProg P) N₀) k)).length at hN
            omega
          have hfuel_le : 2 ^ pA.eval (stageTarget (Nat.pair (Nat.pair (encodeProg P) N₀) k)).length ≤
              2 ^ 2 ^ (stageTarget (Nat.pair (Nat.pair (encodeProg P) N₀) k)).length :=
            Nat.pow_le_pow_right (by omega) (hN₂ _ hN2_le)
          rw [evalProg_mono hfuel_le (hP _)]
        have hact_k : histBit ((goodRandExpGame p m T).runOnBits σ).history (stageTarget idx') =
            A (stageTarget idx') := by
          have hst : stageOfStep m (stageStart m idx' + ampR m (stageInst idx').length) =
              (idx', ampR m (stageInst idx').length) :=
            (stageOfStep_eq_iff m _ _ _).mpr ⟨by unfold stageLen; omega, rfl⟩
          have hq : schedWord m (stageStart m idx' + ampR m (stageInst idx').length) = stageTarget idx' := by
            unfold schedWord; rw [hst]; simp
          have hb := hbit_A (stageStart m idx' + ampR m (stageInst idx').length) hdone_lt
          rwa [hq] at hb
        change (ampEvalNat p m T (stageInst idx')
            (histCoins m ((goodRandExpGame p m T).runOnBits σ).history (stageInst idx')) ==
            histBit ((goodRandExpGame p m T).runOnBits σ).history (stageTarget idx')) = true ∧ _
        rw [hhc, hgood_k, hkexp_eq, hact_k, beq_self_eq_true]
        exact ⟨rfl, by omega⟩
      · simp only [hN, ↓reduceIte]
        have hk_lt : k < 2 ^ N₀ := by
          have hhi := wordToNat_succ_lt_two_pow_succ (natToWord idx')
          rw [wordToNat_natToWord] at hhi
          have hk_le : k ≤ idx' := Nat.right_le_pair a k
          have hlen_lt : (natToWord idx').length + 1 ≤ N₀ := by
            unfold stageTarget at hN; simp only [List.length_cons] at hN; dsimp only [idx']; omega
          have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hlen_lt
          omega
        exact ⟨trivial, by omega⟩
  rcases goodRandExpGame_balance_invariant p m T σ with ⟨hnonneg, hrep, hcap⟩
  set M_cap := max (a + 1) (t + 1)
  have hMcap : ∀ j < σ.length, (Nat.unpair (stageOfStep m j).1).1 < M_cap := by
    intro j hj
    have hst := stageOfStep_spec m j
    have hle1 : (stageOfStep m j).1 ≤ stageStart m (stageOfStep m j).1 := by
      unfold stageStart
      have : ∀ r, r ≤ ∑ i ∈ Finset.range r, stageLen m i := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have h1 : 1 ≤ stageLen m r := by unfold stageLen; omega
          omega
      exact this _
    have hle2 : (Nat.unpair (stageOfStep m j).1).1 ≤ (stageOfStep m j).1 := Nat.unpair_left_le _
    omega
  have hcap_eq : (goodRandExpGame p m T).capital A t = (goodRandExpGame p m T).capitalOnBits σ := by
    unfold BettingGame.capital BettingGame.capitalOnBits; rw [hrun_eq]
  rw [hcap_eq, hcap M_cap hMcap]
  have hgeo : 0 ≤ 1 - ∑ j ∈ Finset.range M_cap, (1 : ℚ) / (2 : ℚ) ^ (j + 1) := by
    linarith [geo_sum_half_le M_cap]
  have hterm := Finset.single_le_sum (f := fun j => acctBal p m T j σ) (fun j _ => hnonneg j)
    (Finset.mem_range.mpr (by omega : a < M_cap))
  have hbal := hrep a K hdone_K hge_K
  rcases hal_wins K (le_refl K) with ⟨halK, hwinsK⟩
  have hN0_eq : (Nat.unpair a).2 = N₀ := by simp [a]
  rw [hN0_eq] at hbal
  rcases hrK : acctReplay p m T ((goodRandExpGame p m T).runOnBits σ).history a N₀ K with ⟨alK, wK⟩
  rw [hrK] at halK hwinsK hbal
  dsimp only at halK hwinsK hbal
  simp only [halK, ↓reduceIte] at hbal
  have hw_ge : a + 1 + B ≤ wK := by omega
  have hdiv_ge : (2 : ℚ) ^ B ≤ (2 : ℚ) ^ wK / (2 : ℚ) ^ (a + 1) := by
    have hden : (0 : ℚ) < (2 : ℚ) ^ (a + 1) := by positivity
    rw [le_div_iff₀ hden, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
  have hBpow : (B : ℚ) ≤ (2 : ℚ) ^ B := by exact_mod_cast nat_le_two_pow B
  linarith

private theorem bitsOfNat_two_pow_sub_one (k : ℕ) :
    bitsOfNat k (2 ^ k - 1) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    simp only [bitsOfNat, hmod, decide_true, hdiv, ih, List.replicate_succ]

private theorem stageInst_length_le (idx : ℕ) :
    (stageInst idx).length ≤ 6 * 2 ^ (stageTarget idx).length := by
  set Lx := (stageTarget idx).length
  set e := (Nat.unpair (stageAcct idx)).1
  have he_le : e ≤ idx := le_trans (Nat.unpair_left_le _) (Nat.unpair_left_le _)
  have hidx_lt : idx < 2 ^ Lx := by
    have h := wordToNat_succ_lt_two_pow_succ (natToWord idx)
    rw [wordToNat_natToWord] at h
    have hLx : (natToWord idx).length + 1 = Lx := rfl
    rw [hLx] at h; omega
  have hwt_lt : wordToNat (stageTarget idx) < 2 ^ (Lx + 1) := by
    have h := wordToNat_succ_lt_two_pow_succ (stageTarget idx)
    change wordToNat (stageTarget idx) + 1 < 2 ^ (Lx + 1) at h
    omega
  have hmax : max e (wordToNat (stageTarget idx)) < 2 ^ (Lx + 1) := by
    rw [max_lt_iff]
    exact ⟨lt_of_lt_of_le (by omega : e < 2 ^ Lx) (Nat.pow_le_pow_right (by omega) (by omega : Lx ≤ Lx + 1)), hwt_lt⟩
  have hpair_lt : Nat.pair e (wordToNat (stageTarget idx)) < 2 ^ (2 * Lx + 2) := by
    have hle : Nat.pair e (wordToNat (stageTarget idx)) < (max e (wordToNat (stageTarget idx)) + 1) ^ 2 := by
      unfold Nat.pair; split_ifs with hlt
      · rw [max_eq_right (le_of_lt hlt)]; nlinarith
      · rw [max_eq_left (not_lt.mp hlt)]; nlinarith
    calc Nat.pair e (wordToNat (stageTarget idx))
        < (max e (wordToNat (stageTarget idx)) + 1) ^ 2 := hle
      _ ≤ (2 ^ (Lx + 1)) ^ 2 := Nat.pow_le_pow_left hmax 2
      _ = 2 ^ (2 * Lx + 2) := by rw [← Nat.pow_mul]; congr 1; ring
  have hhdr_le : (natToWord (Nat.pair e (wordToNat (stageTarget idx)))).length ≤ 2 * Lx + 2 := by
    by_contra hgt
    have hlo := two_pow_sub_one_le_wordToNat (natToWord (Nat.pair e (wordToNat (stageTarget idx))))
    rw [wordToNat_natToWord] at hlo
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega)
      (by omega : 2 * Lx + 3 ≤ (natToWord (Nat.pair e (wordToNat (stageTarget idx)))).length)
    have h2 : 2 ^ (2 * Lx + 3) = 2 * 2 ^ (2 * Lx + 2) := by rw [Nat.pow_succ]; ring
    have hp := Nat.one_le_two_pow (n := 2 * Lx + 2)
    omega
  have hLx_pow : Lx ≤ 2 ^ Lx := nat_le_two_pow Lx
  have h1_pow : 1 ≤ 2 ^ Lx := Nat.one_le_two_pow
  unfold stageInst encodeExpInstance; simp only [List.length_append, List.length_replicate, List.length_singleton]
  change 2 ^ Lx + 1 + (natToWord (Nat.pair e (wordToNat (stageTarget idx)))).length ≤ 6 * 2 ^ Lx
  omega

/-- Concrete `BvProg` computing `stageInst idx` from `.nat idx`. -/
def stageInstProg : BvProg :=
  let tgtP := bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord .id)
  let padP := bvUn .natPow2 (bvUn .wordLen tgtP)
  let onesP := bvBin .bitsOfNat padP (bvBin .natSub (bvUn .natPow2 padP) (.constVal (.nat 1)))
  let eP := bvUn .unpairNat1 (bvUn .unpairNat1 .id)
  let hdrP := bvUn .natToWord (bvBin .pairNat eP (bvUn .wordToNat tgtP))
  bvBin .wordAppend onesP (bvBin .wordCons (.constVal (.bool false)) hdrP)

private theorem stageInstProg_spec (idx : ℕ) :
    evalProg (2 ^ (stageTarget idx).length + 20) stageInstProg (.nat idx) =
      some (.word (stageInst idx)) := by
  set v := BvVal.nat idx
  have hpos_t : 1 ≤ 2 ^ (stageTarget idx).length := Nat.one_le_two_pow
  have hid : evalProg 1 .id v = some (.nat idx) := by simp [evalProg, v]
  have htgt := evalProg_bvBin (evalProg_const' (.bool false) v (le_refl 1))
    (evalProg_bvUn hid (op := .natToWord) rfl (fuel := 2) (le_refl _)) (op := .wordCons) rfl
    (fuel := 4) (by omega) (by omega)
  have hpad := evalProg_bvUn (evalProg_bvUn htgt (op := .wordLen) rfl (fuel := 5) (le_refl _))
    (op := .natPow2) rfl (fuel := 6) (le_refl _)
  have hmask := evalProg_bvBin (evalProg_bvUn hpad (op := .natPow2) rfl (fuel := 7) (le_refl _))
    (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natSub) rfl (fuel := 9) (by omega) (by omega)
  have hones : evalProg (2 ^ (stageTarget idx).length + 12)
      (bvBin .bitsOfNat
        (bvUn .natPow2 (bvUn .wordLen (bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord .id))))
        (bvBin .natSub (bvUn .natPow2 (bvUn .natPow2 (bvUn .wordLen (bvBin .wordCons (.constVal (.bool false))
          (bvUn .natToWord .id))))) (.constVal (.nat 1)))) v =
      some (.word (List.replicate (2 ^ (stageTarget idx).length) true)) :=
    evalProg_comp' (evalProg_mkPair' hpad hmask (fuel := 10) (by omega) (by omega))
      (by simp [evalProg, evalPrim, bitsOfNat_two_pow_sub_one] :
        evalProg (2 ^ (stageTarget idx).length + 1) (.prim .bitsOfNat)
          (.pair (.nat (2 ^ (stageTarget idx).length)) (.nat (2 ^ 2 ^ (stageTarget idx).length - 1))) =
          some (.word (List.replicate (2 ^ (stageTarget idx).length) true)))
      (by omega) (by omega)
  have he := evalProg_bvUn (evalProg_bvUn hid (op := .unpairNat1) rfl (fuel := 2) (le_refl _))
    (op := .unpairNat1) rfl (fuel := 3) (le_refl _)
  have hhdr := evalProg_bvUn (evalProg_bvBin he (evalProg_bvUn htgt (op := .wordToNat) rfl (fuel := 5) (le_refl _))
    (op := .pairNat) rfl (fuel := 7) (by omega) (by omega)) (op := .natToWord) rfl (fuel := 8) (le_refl _)
  have hrhs := evalProg_bvBin (evalProg_const' (.bool false) v (le_refl 1)) hhdr (op := .wordCons) rfl
    (fuel := 10) (by omega) (by omega)
  have happ := evalProg_bvBin hones hrhs (op := .wordAppend) rfl (fuel := 2 ^ (stageTarget idx).length + 20)
    (by omega) (by omega)
  have hword : List.replicate (2 ^ (stageTarget idx).length) true ++
      (false :: natToWord (Nat.pair (Nat.unpair (Nat.unpair idx).1).1 (wordToNat (false :: natToWord idx)))) =
      stageInst idx := by
    simp only [stageInst, stageAcct, stageTarget, encodeExpInstance, List.append_assoc, List.singleton_append]
  rw [hword] at happ
  exact happ

private def stageLenProg (m : PolyBound) : BvProg :=
  bvBin .natAdd (.comp (bvUn .wordLen stageInstProg) (ampRProg m)) (.constVal (.nat 1))

private theorem stageLenProg_spec (m : PolyBound) (idx : ℕ) :
    evalProg (2 ^ (stageTarget idx).length + 2 * m.k + 36) (stageLenProg m) (.nat idx) =
      some (.nat (stageLen m idx)) := by
  have hpos : 1 ≤ 2 ^ (stageTarget idx).length := Nat.one_le_two_pow
  have hinst := stageInstProg_spec idx
  have hlen := evalProg_bvUn hinst (op := .wordLen) rfl (fuel := 2 ^ (stageTarget idx).length + 21) (le_refl _)
  have hr := evalProg_comp' hlen (ampRProg_spec m (stageInst idx).length)
    (fuel := 2 ^ (stageTarget idx).length + 2 * m.k + 32) (by omega) (by omega)
  exact evalProg_bvBin hr (evalProg_const' (.nat 1) _ (le_refl 1)) (op := .natAdd) rfl (by omega) (by omega)

private def stageStepOne (m : PolyBound) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < stageLen m p.1 then p else (p.1 + 1, p.2 - stageLen m p.1)

private theorem stageStepOne_iter_eq (m : PolyBound) :
    ∀ fuel p, (stageStepOne m)^[fuel] p = stageOfStepAux m fuel p.1 p.2
  | 0, _ => rfl
  | fuel + 1, (c, r) => by
    rw [Function.iterate_succ_apply, stageStepOne, stageOfStepAux]
    dsimp only
    split_ifs with hlt
    · induction fuel with
      | zero => rfl
      | succ f ih => rw [Function.iterate_succ_apply, stageStepOne]; dsimp only; simp [hlt, ih]
    · exact stageStepOne_iter_eq m fuel (c + 1, r - stageLen m c)

private def stageOfStepProg (m : PolyBound) : BvProg :=
  let cP := BvProg.prim .fst; let rP := BvProg.prim .snd
  let szP := .comp cP (stageLenProg m)
  let stepP := .ite (bvBin .natLt rP szP) .id
    (.mkPair (bvBin .natAdd cP (.constVal (.nat 1))) (bvBin .natSub rP szP))
  .comp (.mkPair (.constVal (.nat 0)) .id) (.iter (.prim .snd) stepP)

private theorem stageOfStepProg_spec (m : PolyBound) (t : ℕ) :
    evalProg (t + 2 ^ (Nat.log2 (t + 1) + 2) + 2 * m.k + 55) (stageOfStepProg m) (.nat t) =
      some (.pair (.nat (stageOfStep m t).1) (.nat (stageOfStep m t).2)) := by
  set L := Nat.log2 (t + 1)
  have hposL2 : 1 ≤ 2 ^ (L + 2) := Nat.one_le_two_pow
  have hle_c : ∀ k, ((stageStepOne m)^[k] (0, t)).1 ≤ k ∧ ((stageStepOne m)^[k] (0, t)).1 ≤ t := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', stageStepOne]
      split_ifs with hlt
      · exact ⟨by omega, ih.2⟩
      · have hsz : 1 ≤ stageLen m ((stageStepOne m)^[k] (0, t)).1 := by unfold stageLen; omega
        have hrem : ((stageStepOne m)^[k] (0, t)).1 + ((stageStepOne m)^[k] (0, t)).2 ≤ t := by
          clear hlt hsz ih
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Function.iterate_succ_apply', stageStepOne]
            split_ifs with h2
            · exact ihk
            · have : 1 ≤ stageLen m ((stageStepOne m)^[k] (0, t)).1 := by unfold stageLen; omega
              dsimp only; omega
        dsimp only; omega
  have hstep : ∀ k < t,
      evalProg (2 ^ (L + 2) + 2 * m.k + 48)
        (.ite (bvBin .natLt (.prim .snd) (.comp (.prim .fst) (stageLenProg m))) .id
          (.mkPair (bvBin .natAdd (.prim .fst) (.constVal (.nat 1)))
            (bvBin .natSub (.prim .snd) (.comp (.prim .fst) (stageLenProg m)))))
        (.pair (.nat ((stageStepOne m)^[k] (0, t)).1) (.nat ((stageStepOne m)^[k] (0, t)).2)) =
        some (.pair (.nat ((stageStepOne m)^[k + 1] (0, t)).1) (.nat ((stageStepOne m)^[k + 1] (0, t)).2)) := by
    intro k hk
    set p := (stageStepOne m)^[k] (0, t); set v := BvVal.pair (.nat p.1) (.nat p.2)
    have hlt_L : (stageTarget p.1).length ≤ L + 2 := by
      have hp1 : p.1 ≤ t := (hle_c k).2
      have hlo := two_pow_sub_one_le_wordToNat (natToWord p.1); rw [wordToNat_natToWord] at hlo
      have hlog : t + 1 < 2 ^ (L + 1) := Nat.lt_log2_self
      have hlen_le : (natToWord p.1).length ≤ L + 1 := by
        by_contra hgt
        have h1 := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : L + 2 ≤ (natToWord p.1).length)
        have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
        have hp := Nat.one_le_two_pow (n := L + 1); omega
      unfold stageTarget; simp; omega
    have hpow_le : 2 ^ (stageTarget p.1).length ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by omega) hlt_L
    have hc : evalProg 1 (.prim .fst) v = some (.nat p.1) := by simp [evalProg, evalPrim, v]
    have hr : evalProg 1 (.prim .snd) v = some (.nat p.2) := by simp [evalProg, evalPrim, v]
    have hsz := evalProg_comp' hc (stageLenProg_spec m p.1) (fuel := 2 ^ (L + 2) + 2 * m.k + 38)
      (by omega) (by omega)
    have hcond := evalProg_bvBin hr hsz (op := .natLt) rfl (fuel := 2 ^ (L + 2) + 2 * m.k + 41)
      (by omega) (by omega)
    have hstep_eq : (stageStepOne m)^[k + 1] (0, t) =
        if p.2 < stageLen m p.1 then p else (p.1 + 1, p.2 - stageLen m p.1) := by
      rw [Function.iterate_succ_apply', stageStepOne]
    rw [hstep_eq]
    apply evalProg_ite' hcond (fB := 2 ^ (L + 2) + 2 * m.k + 44) _ (by omega) (by omega)
    by_cases hlt : p.2 < stageLen m p.1
    · simp only [hlt, ↓reduceIte]
      exact evalProg_mono (by omega) (by simp [evalProg, v] : evalProg 1 .id v = some v)
    · simp only [hlt, ↓reduceIte]
      have h1 := evalProg_bvBin hc (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
        (fuel := 3) (by omega) (by omega)
      have h2 := evalProg_bvBin hr hsz (op := .natSub) rfl (fuel := 2 ^ (L + 2) + 2 * m.k + 41)
        (by omega) (by omega)
      exact evalProg_mkPair' h1 h2 (by omega) (by omega)
  have hit := evalProg_iter'
    (f := fun k => .pair (.nat ((stageStepOne m)^[k] (0, t)).1) (.nat ((stageStepOne m)^[k] (0, t)).2))
    (by simp [evalProg, evalPrim] : evalProg 1 (.prim .snd) _ = some (.nat t)) hstep
    (fuel := t + 2 ^ (L + 2) + 2 * m.k + 50) (by omega) (by omega)
  rw [stageStepOne_iter_eq m t (0, t)] at hit
  have hinit : evalProg 2 (.mkPair (.constVal (.nat 0)) .id) (.nat t) = some (.pair (.nat 0) (.nat t)) := by
    simp [evalProg]
  exact evalProg_comp' hinit hit (by omega) (by omega)

private def histCoinsStep : BvProg :=
  let ctx := BvProg.prim .fst
  let hP := bvUn .fst ctx; let baseP := bvUn .snd ctx
  let jP := bvUn .fst (.prim .snd); let accP := bvUn .snd (.prim .snd)
  let qP := bvUn .natToWord (bvBin .natAdd baseP jP)
  let bitB := bvUn .snd (bvBin .historyLookup qP hP)
  let nextAcc := .ite bitB (bvBin .natAdd accP (bvUn .natPow2 jP)) accP
  .mkPair ctx (.mkPair (bvBin .natAdd jP (.constVal (.nat 1))) nextAcc)

private def histCoinsProg (m : PolyBound) : BvProg :=
  let hP := BvProg.prim .fst; let yP := BvProg.prim .snd
  let rP := .comp (bvUn .wordLen yP) (ampRProg m)
  let baseP := .comp yP (coinBaseProg m)
  let init := .mkPair rP (.mkPair (.mkPair hP baseP) (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0))))
  let wrap := .mkPair (.prim .fst) (.comp (.prim .snd) histCoinsStep)
  .comp init (.comp (.iter (.prim .fst) wrap) (.comp (.prim .snd) (bvUn .snd (.prim .snd))))

private theorem histCoinsProg_spec (m : PolyBound) (h : History) (y : Word) :
    evalProg (ampR m y.length + 2 * m.k + 35) (histCoinsProg m) (.pair (encHistory h) (.word y)) =
      some (.nat (histCoins m h y)) := by
  set R := ampR m y.length; set base := coinBase m y
  set ctxV := BvVal.pair (encHistory h) (.nat base)
  have hstep : ∀ j < R, evalProg 14 histCoinsStep
      (.pair ctxV (.pair (.nat j) (.nat (histCoinsAux m h y j)))) =
      some (.pair ctxV (.pair (.nat (j + 1)) (.nat (histCoinsAux m h y (j + 1))))) := by
    intro j _
    set v := BvVal.pair ctxV (.pair (.nat j) (.nat (histCoinsAux m h y j)))
    have hctx : evalProg 1 (.prim .fst) v = some ctxV := by simp [evalProg, evalPrim, v]
    have hsnd : evalProg 1 (.prim .snd) v = some (.pair (.nat j) (.nat (histCoinsAux m h y j))) := by
      simp [evalProg, evalPrim, v]
    have hhP := evalProg_bvUn hctx (op := .fst) rfl (fuel := 2) (le_refl _)
    have hbP := evalProg_bvUn hctx (op := .snd) rfl (fuel := 2) (le_refl _)
    have hjP := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
    have haP := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
    have hqP := evalProg_bvUn (evalProg_bvBin hbP hjP (op := .natAdd) rfl (fuel := 4) (by omega) (by omega))
      (op := .natToWord) rfl (fuel := 5) (le_refl _)
    have hbit : evalProg 8 (bvUn .snd (bvBin .historyLookup (bvUn .natToWord
        (bvBin .natAdd (bvUn .snd (.prim .fst)) (bvUn .fst (.prim .snd)))) (bvUn .fst (.prim .fst)))) v =
        some (.bool (histBit h (natToWord (base + j)))) := by
      have hlu := evalProg_bvBin hqP hhP (op := .historyLookup)
        (r := lookupHistoryVal (natToWord (base + j)) (h.map fun p => .pair (.word p.1) (.bool p.2)))
        (by simp [evalPrim, encHistory]) (fuel := 7) (by omega) (by omega)
      refine evalProg_bvUn hlu ?_ (le_refl 8)
      rw [lookupHistoryVal_encHistory]
      unfold histBit; cases h.find? (fun p => decide (p.1 = natToWord (base + j))) <;> rfl
    have hnextA : evalProg 10 (.ite (bvUn .snd (bvBin .historyLookup (bvUn .natToWord
        (bvBin .natAdd (bvUn .snd (.prim .fst)) (bvUn .fst (.prim .snd)))) (bvUn .fst (.prim .fst))))
        (bvBin .natAdd (bvUn .snd (.prim .snd)) (bvUn .natPow2 (bvUn .fst (.prim .snd))))
        (bvUn .snd (.prim .snd))) v = some (.nat (histCoinsAux m h y (j + 1))) := by
      rw [histCoinsAux]
      apply evalProg_ite' hbit (fB := 6) _ (by omega) (by omega)
      cases histBit h (natToWord (base + j))
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact evalProg_mono (by omega) haP
      · simp only [↓reduceIte]
        exact evalProg_bvBin haP (evalProg_bvUn hjP (op := .natPow2) rfl (fuel := 3) (le_refl _))
          (op := .natAdd) rfl (by omega) (by omega)
    have hnextJ := evalProg_bvBin hjP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
      (fuel := 4) (by omega) (by omega)
    exact evalProg_mkPair' hctx (evalProg_mkPair' hnextJ hnextA (fuel := 12) (by omega) (by omega))
      (by omega) (by omega)
  have hwrap : ∀ j < R, evalProg 17 (.mkPair (.prim .fst) (.comp (.prim .snd) histCoinsStep))
      (.pair (.nat R) (.pair ctxV (.pair (.nat j) (.nat (histCoinsAux m h y j))))) =
      some (.pair (.nat R) (.pair ctxV (.pair (.nat (j + 1)) (.nat (histCoinsAux m h y (j + 1)))))) := by
    intro j hj
    exact evalProg_mkPair' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat R))
      (evalProg_comp' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .snd) _ = _)
        (hstep j hj) (fuel := 15) (by omega) (by omega)) (by omega) (by omega)
  have hit := evalProg_iter' (f := fun j => .pair (.nat R) (.pair ctxV (.pair (.nat j) (.nat (histCoinsAux m h y j)))))
    (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat R)) hwrap
    (fuel := R + 19) (by omega) (by omega)
  set v0 := BvVal.pair (encHistory h) (.word y)
  have hh0 : evalProg 1 (.prim .fst) v0 = some (encHistory h) := by simp [evalProg, evalPrim, v0]
  have hy0 : evalProg 1 (.prim .snd) v0 = some (.word y) := by simp [evalProg, evalPrim, v0]
  have hr0 := evalProg_comp' (evalProg_bvUn hy0 (op := .wordLen) rfl (fuel := 2) (le_refl _))
    (ampRProg_spec m y.length) (fuel := 2 * m.k + 12) (by omega) (by omega)
  have hb0 := evalProg_comp' hy0 (coinBaseProg_spec m y) (fuel := 2 * m.k + 22) (by omega) (by omega)
  have hinit := evalProg_mkPair' hr0 (evalProg_mkPair' (evalProg_mkPair' hh0 hb0 (fuel := 2 * m.k + 24)
    (by omega) (by omega)) (evalProg_mkPair' (evalProg_const' (.nat 0) v0 (le_refl 1))
    (evalProg_const' (.nat 0) v0 (le_refl 1)) (fuel := 2) (by omega) (by omega))
    (fuel := 2 * m.k + 26) (by omega) (by omega)) (fuel := 2 * m.k + 28) (by omega) (by omega)
  have hout : evalProg 4 (.comp (.prim .snd) (bvUn .snd (.prim .snd)))
      (.pair (.nat R) (.pair ctxV (.pair (.nat R) (.nat (histCoinsAux m h y R))))) =
      some (.nat (histCoinsAux m h y R)) := by simp [evalProg, evalPrim, bvUn]
  exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := R + 22) (by omega) (by omega))
    (by omega) (by omega)

private def acctReplayStep (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let ctx := BvProg.prim .fst
  let hP := bvUn .fst ctx; let aP := bvUn .fst (bvUn .snd ctx); let n0P := bvUn .snd (bvUn .snd ctx)
  let kP := bvUn .fst (.prim .snd); let alP := bvUn .fst (bvUn .snd (.prim .snd))
  let wP := bvUn .snd (bvUn .snd (.prim .snd))
  let idxP := bvBin .pairNat aP kP
  let tgtP := bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord idxP)
  let instP := .comp idxP stageInstProg
  let coinsP := .comp (.mkPair hP instP) (histCoinsProg m)
  let predP := .comp (.mkPair instP coinsP) (ampEvalProg p m T)
  let actP := bvUn .snd (bvBin .historyLookup tgtP hP)
  let nextAw := .ite (bvBin .natLt (bvUn .wordLen tgtP) n0P) (.mkPair alP wP)
    (.mkPair (bvBin .boolAnd alP (bvBoolEq predP actP)) (bvBin .natAdd wP (.constVal (.nat 1))))
  .mkPair ctx (.mkPair (bvBin .natAdd kP (.constVal (.nat 1))) nextAw)

private def acctReplayProg (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let hP := BvProg.prim .fst
  let aP := bvUn .fst (.prim .snd)
  let n0P := bvUn .fst (bvUn .snd (.prim .snd))
  let mIdxP := bvUn .snd (bvUn .snd (.prim .snd))
  let init := .mkPair mIdxP (.mkPair (.mkPair hP (.mkPair aP n0P))
    (.mkPair (.constVal (.nat 0)) (.mkPair (.constVal (.bool true)) (.constVal (.nat 0)))))
  let wrap := .mkPair (.prim .fst) (.comp (.prim .snd) (acctReplayStep p m T))
  .comp init (.comp (.iter (.prim .fst) wrap) (.comp (.prim .snd) (bvUn .snd (.prim .snd))))

private theorem acctReplayProg_spec (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (h : History) (a N₀ mIdx B : ℕ)
    (hB : ∀ k < mIdx, (stageInst (Nat.pair a k)).length ≤ B)
    (hLx : ∀ k < mIdx, 2 ^ (stageTarget (Nat.pair a k)).length ≤ B) :
    evalProg (mIdx + B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 125)
      (acctReplayProg p m T)
      (.pair (encHistory h) (.pair (.nat a) (.pair (.nat N₀) (.nat mIdx)))) =
      some (.pair (.bool (acctReplay p m T h a N₀ mIdx).1) (.nat (acctReplay p m T h a N₀ mIdx).2)) := by
  set stepF := B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 110
  set ctxV := BvVal.pair (encHistory h) (.pair (.nat a) (.nat N₀))
  have hstep : ∀ k < mIdx, evalProg stepF (acctReplayStep p m T)
      (.pair ctxV (.pair (.nat k) (.pair (.bool (acctReplay p m T h a N₀ k).1)
        (.nat (acctReplay p m T h a N₀ k).2)))) =
      some (.pair ctxV (.pair (.nat (k + 1)) (.pair (.bool (acctReplay p m T h a N₀ (k + 1)).1)
        (.nat (acctReplay p m T h a N₀ (k + 1)).2)))) := by
    intro k hk
    set idx' := Nat.pair a k; set r := acctReplay p m T h a N₀ k
    set v := BvVal.pair ctxV (.pair (.nat k) (.pair (.bool r.1) (.nat r.2)))
    have hBi : (stageInst idx').length ≤ B := hB k hk
    have hLi : 2 ^ (stageTarget idx').length ≤ B := hLx k hk
    have hampR_le : ampR m (stageInst idx').length ≤ ampR m B := by
      unfold ampR ampT; exact Nat.mul_le_mul (by omega) (PolyBound.eval_mono m hBi)
    have hampT_le : ampT (stageInst idx').length ≤ ampT B := by unfold ampT; omega
    have hm_le : m.eval (stageInst idx').length ≤ m.eval B := PolyBound.eval_mono m hBi
    have hT_le : T.eval (stageInst idx').length ≤ T.eval B := PolyBound.eval_mono T hBi
    have hctx : evalProg 1 (.prim .fst) v = some ctxV := by simp [evalProg, evalPrim, v]
    have hsnd : evalProg 1 (.prim .snd) v = some (.pair (.nat k) (.pair (.bool r.1) (.nat r.2))) := by
      simp [evalProg, evalPrim, v]
    have hhP := evalProg_bvUn hctx (op := .fst) rfl (fuel := 2) (le_refl _)
    have han := evalProg_bvUn hctx (op := .snd) rfl (fuel := 2) (le_refl _)
    have haP := evalProg_bvUn han (op := .fst) rfl (fuel := 3) (le_refl _)
    have hn0P := evalProg_bvUn han (op := .snd) rfl (fuel := 3) (le_refl _)
    have hkP := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
    have haw := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
    have halP := evalProg_bvUn haw (op := .fst) rfl (fuel := 3) (le_refl _)
    have hwP := evalProg_bvUn haw (op := .snd) rfl (fuel := 3) (le_refl _)
    have hidxP := evalProg_bvBin haP hkP (op := .pairNat) rfl (fuel := 5) (by omega) (by omega)
    have htgtP := evalProg_bvBin (evalProg_const' (.bool false) v (le_refl 1))
      (evalProg_bvUn hidxP (op := .natToWord) rfl (fuel := 6) (le_refl _)) (op := .wordCons) rfl
      (fuel := 8) (by omega) (by omega)
    have hinstP := evalProg_comp' hidxP (stageInstProg_spec idx') (fuel := B + 22) (by omega) (by omega)
    have hcoinsP := evalProg_comp' (evalProg_mkPair' hhP hinstP (fuel := B + 24) (by omega) (by omega))
      (histCoinsProg_spec m h (stageInst idx')) (fuel := B + ampR m B + 2 * m.k + 40) (by omega) (by omega)
    have hpredP := evalProg_comp' (evalProg_mkPair' hinstP hcoinsP (fuel := B + ampR m B + 2 * m.k + 42)
      (by omega) (by omega)) (ampEvalProg_spec p m T (stageInst idx') (histCoins m h (stageInst idx')))
      (fuel := B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 85) (by omega) (by omega)
    have hactP : evalProg 12 (bvUn .snd (bvBin .historyLookup
        (bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord
          (bvBin .pairNat (bvUn .fst (bvUn .snd (.prim .fst))) (bvUn .fst (.prim .snd)))))
        (bvUn .fst (.prim .fst)))) v = some (.bool (histBit h (stageTarget idx'))) := by
      have hlu := evalProg_bvBin htgtP hhP (op := .historyLookup)
        (r := lookupHistoryVal (stageTarget idx') (h.map fun p => .pair (.word p.1) (.bool p.2)))
        (by simp [evalPrim, encHistory, stageTarget, idx']) (fuel := 11) (by omega) (by omega)
      refine evalProg_bvUn hlu ?_ (le_refl 12)
      rw [lookupHistoryVal_encHistory]
      unfold histBit; cases h.find? (fun pr => decide (pr.1 = stageTarget idx')) <;> rfl
    have hcond := evalProg_bvBin (evalProg_bvUn htgtP (op := .wordLen) rfl (fuel := 9) (le_refl _))
      hn0P (op := .natLt) rfl (fuel := 11) (by omega) (by omega)
    let ctx' := BvProg.prim .fst
    let hP' := bvUn .fst ctx'; let aP' := bvUn .fst (bvUn .snd ctx'); let n0P' := bvUn .snd (bvUn .snd ctx')
    let kP' := bvUn .fst (.prim .snd); let alP' := bvUn .fst (bvUn .snd (.prim .snd))
    let wP' := bvUn .snd (bvUn .snd (.prim .snd))
    let idxP' := bvBin .pairNat aP' kP'
    let tgtP' := bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord idxP')
    let instP' := BvProg.comp idxP' stageInstProg
    let predP' := BvProg.comp (.mkPair instP' (.comp (.mkPair hP' instP') (histCoinsProg m))) (ampEvalProg p m T)
    let actP' := bvUn .snd (bvBin .historyLookup tgtP' hP')
    let nextAw' := BvProg.ite (bvBin .natLt (bvUn .wordLen tgtP') n0P') (.mkPair alP' wP')
      (.mkPair (bvBin .boolAnd alP' (bvBoolEq predP' actP')) (bvBin .natAdd wP' (.constVal (.nat 1))))
    have hnextAw : evalProg (B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 100) nextAw' v =
        some (.pair (.bool (acctReplay p m T h a N₀ (k + 1)).1) (.nat (acctReplay p m T h a N₀ (k + 1)).2)) := by
      refine evalProg_ite' hcond
        (fB := B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 98) ?_ (by omega) (by omega)
      change evalProg (B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 98)
        (if decide ((stageTarget idx').length < N₀) then _ else _) v = _
      by_cases hlt : (stageTarget idx').length < N₀
      · have hnot : ¬ N₀ ≤ (stageTarget idx').length := by omega
        simp only [hlt, ↓reduceIte, acctReplay, idx', hnot]
        exact evalProg_mkPair' halP hwP (by omega) (by omega)
      · have hle : N₀ ≤ (stageTarget idx').length := by omega
        simp only [hlt, ↓reduceIte, acctReplay, idx', hle]
        have h1 := evalProg_bvBin halP (evalProg_bvBoolEq hpredP hactP
          (fuel := B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 92) (by omega) (by omega))
          (op := .boolAnd) rfl (fuel := B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 95)
          (by omega) (by omega)
        have h2 := evalProg_bvBin hwP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
          (fuel := 5) (by omega) (by omega)
        exact evalProg_mkPair' h1 h2 (by omega) (by omega)
    have hnextK := evalProg_bvBin hkP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
      (fuel := 4) (by omega) (by omega)
    exact evalProg_mkPair' hctx (evalProg_mkPair' hnextK hnextAw
      (fuel := B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 104)
      (by omega) (by omega)) (by omega) (by omega)
  have hwrap : ∀ k < mIdx, evalProg (stepF + 4)
      (.mkPair (.prim .fst) (.comp (.prim .snd) (acctReplayStep p m T)))
      (.pair (.nat mIdx) (.pair ctxV (.pair (.nat k) (.pair (.bool (acctReplay p m T h a N₀ k).1)
        (.nat (acctReplay p m T h a N₀ k).2))))) =
      some (.pair (.nat mIdx) (.pair ctxV (.pair (.nat (k + 1)) (.pair (.bool (acctReplay p m T h a N₀ (k + 1)).1)
        (.nat (acctReplay p m T h a N₀ (k + 1)).2))))) := by
    intro k hk
    exact evalProg_mkPair' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat mIdx))
      (evalProg_comp' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .snd) _ = _)
        (hstep k hk) (fuel := stepF + 2) (by omega) (by omega)) (by omega) (by omega)
  have hit := evalProg_iter' (f := fun k => .pair (.nat mIdx) (.pair ctxV (.pair (.nat k)
      (.pair (.bool (acctReplay p m T h a N₀ k).1) (.nat (acctReplay p m T h a N₀ k).2)))))
    (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat mIdx)) hwrap
    (fuel := mIdx + stepF + 6) (by omega) (by omega)
  have hinit : evalProg 8 (.mkPair (bvUn .snd (bvUn .snd (.prim .snd)))
      (.mkPair (.mkPair (.prim .fst) (.mkPair (bvUn .fst (.prim .snd)) (bvUn .fst (bvUn .snd (.prim .snd)))))
        (.mkPair (.constVal (.nat 0)) (.mkPair (.constVal (.bool true)) (.constVal (.nat 0))))))
      (.pair (encHistory h) (.pair (.nat a) (.pair (.nat N₀) (.nat mIdx)))) =
      some (.pair (.nat mIdx) (.pair ctxV (.pair (.nat 0) (.pair (.bool true) (.nat 0))))) := by
    simp [evalProg, evalPrim, bvUn, ctxV]
  have hout : evalProg 4 (.comp (.prim .snd) (bvUn .snd (.prim .snd)))
      (.pair (.nat mIdx) (.pair ctxV (.pair (.nat mIdx) (.pair (.bool (acctReplay p m T h a N₀ mIdx).1)
        (.nat (acctReplay p m T h a N₀ mIdx).2))))) =
      some (.pair (.bool (acctReplay p m T h a N₀ mIdx).1) (.nat (acctReplay p m T h a N₀ mIdx).2)) := by
    simp [evalProg, evalPrim, bvUn]
  exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := mIdx + stepF + 10) (by omega) (by omega))
    (by omega) (by omega)

private def goodRandExpQueryProg (m : PolyBound) : BvProg :=
  let stP := .comp (bvUn .listLen .id) (stageOfStepProg m)
  let idxP := bvUn .fst stP; let subP := bvUn .snd stP; let instP := .comp idxP stageInstProg
  .ite (bvBin .natLt subP (.comp (bvUn .wordLen instP) (ampRProg m)))
    (bvUn .natToWord (bvBin .natAdd (.comp instP (coinBaseProg m)) subP))
    (bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord idxP))

private def goodRandExpBetProg (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let stP := .comp (bvUn .listLen .id) (stageOfStepProg m)
  let idxP := bvUn .fst stP; let subP := bvUn .snd stP; let instP := .comp idxP stageInstProg
  let rP := .comp (bvUn .wordLen instP) (ampRProg m)
  let tgtP := bvBin .wordCons (.constVal (.bool false)) (bvUn .natToWord idxP)
  let aP := bvUn .unpairNat1 idxP; let mIdxP := bvUn .unpairNat2 idxP; let n0P := bvUn .unpairNat2 aP
  let repP := .comp (.mkPair .id (.mkPair aP (.mkPair n0P mIdxP))) (acctReplayProg p m T)
  let predP := .comp (.mkPair instP (.comp (.mkPair .id instP) (histCoinsProg m))) (ampEvalProg p m T)
  let stakeP := bvBin .ratDiv (bvUn .ratOfNat (bvUn .natPow2 (bvUn .snd repP)))
    (bvUn .ratOfNat (bvUn .natPow2 (bvBin .natAdd aP (.constVal (.nat 1)))))
  .ite (bvBin .natLt subP rP) (.constVal (.rat 0))
    (.ite (bvBin .natLt (bvUn .wordLen tgtP) n0P) (.constVal (.rat 0))
      (.ite (bvUn .fst repP) (.ite predP stakeP (bvUn .ratNeg stakeP)) (.constVal (.rat 0))))

/-- Concrete `BvProg` computing `goodRandExpGame p m T`'s `(nextQuery h, bet h)` from `encHistory h`. -/
def goodRandExpStepProg (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  .mkPair (goodRandExpQueryProg m) (goodRandExpBetProg p m T)

/-- Concrete `P2BettingGame` witnessing `HasBetMeasureZero (GoodRandExpSet p m T)`. -/
def goodRandExpP2Game (p : PNP.BinaryMachine.Program) (m T : PolyBound) : P2BettingGame where
  game := goodRandExpGame p m T
  valid := goodRandExpGame_valid p m T
  stepProg := goodRandExpStepProg p m T
  stepTime := ⟨10 * m.k + 8 * T.k + 85 * m.c + T.c + 600, 1⟩
  stepBound := ⟨m.k + 85 * m.c + 7 ^ (m.k + 1) + 40, 1⟩
  stepProg_spec σ := by
    set h := ((goodRandExpGame p m T).runOnBits σ).history
    have hlen : h.length = σ.length := (goodRandExpGame p m T).runOnBits_history_length σ
    set t := σ.length; set L := Nat.log2 (t + 1)
    set res := stageOfStep m t; set idx := res.1; set sub := res.2
    have hres : sub < stageLen m idx ∧ t = stageStart m idx + sub := stageOfStep_spec m t
    have hposL2 : 1 ≤ 2 ^ (L + 2) := Nat.one_le_two_pow
    have hidx_le : idx ≤ t := by
      have : ∀ k, k ≤ stageStart m k := fun k => by
        induction k with
        | zero => simp [stageStart]
        | succ k ih =>
          have h1 : 1 ≤ stageLen m k := by unfold stageLen; omega
          unfold stageStart at ih ⊢; rw [Finset.sum_range_succ]; omega
      have := this idx; omega
    have hLt_le : ∀ j ≤ idx, (stageTarget j).length ≤ L + 2 := fun j hj => by
      have hlo := two_pow_sub_one_le_wordToNat (natToWord j); rw [wordToNat_natToWord] at hlo
      have hlog : t + 1 < 2 ^ (L + 1) := Nat.lt_log2_self
      have hlen_le : (natToWord j).length ≤ L + 1 := by
        by_contra hgt
        have h1 := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : L + 2 ≤ (natToWord j).length)
        have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
        have hp := Nat.one_le_two_pow (n := L + 1); omega
      unfold stageTarget; simp; omega
    set B := 6 * 2 ^ (L + 2)
    have hB_inst : ∀ j ≤ idx, (stageInst j).length ≤ B := fun j hj =>
      le_trans (stageInst_length_le j) (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by omega) (hLt_le j hj)))
    have hB_pow : ∀ j ≤ idx, 2 ^ (stageTarget j).length ≤ B := fun j hj =>
      le_trans (Nat.pow_le_pow_right (by omega) (hLt_le j hj)) (by dsimp [B]; omega)
    set F := t + B + ampR m B + ampT B + m.eval B + T.eval B + 4 * m.k + 2 * T.k + 170
    have hfuel : F + 40 ≤ 2 ^ ((⟨10 * m.k + 8 * T.k + 85 * m.c + T.c + 600, 1⟩ : PolyBound).eval L) := by
      have hpowB : B + 1 ≤ 2 ^ (L + 5) := by
        have h2 : 2 ^ (L + 5) = 8 * 2 ^ (L + 2) := by
          rw [show L + 5 = (L + 2) + 3 by omega, Nat.pow_add]; norm_num; ring
        dsimp [B]; omega
      have hpow_m : m.eval B ≤ m.c * 2 ^ (m.k * (L + 5)) :=
        calc m.c * (B + 1) ^ m.k ≤ m.c * (2 ^ (L + 5)) ^ m.k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpowB _)
          _ = m.c * 2 ^ (m.k * (L + 5)) := by rw [← Nat.pow_mul, Nat.mul_comm (L + 5)]
      have hpow_T : T.eval B ≤ T.c * 2 ^ (T.k * (L + 5)) :=
        calc T.c * (B + 1) ^ T.k ≤ T.c * (2 ^ (L + 5)) ^ T.k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpowB _)
          _ = T.c * 2 ^ (T.k * (L + 5)) := by rw [← Nat.pow_mul, Nat.mul_comm (L + 5)]
      have hampT_B : ampT B ≤ 85 * 2 ^ (L + 5) := by unfold ampT; omega
      have hampR_B : ampR m B ≤ 85 * m.c * 2 ^ ((m.k + 1) * (L + 5)) :=
        calc ampT B * m.eval B ≤ (85 * 2 ^ (L + 5)) * (m.c * 2 ^ (m.k * (L + 5))) := Nat.mul_le_mul hampT_B hpow_m
          _ = 85 * m.c * (2 ^ (L + 5) * 2 ^ (m.k * (L + 5))) := by ring
          _ = 85 * m.c * 2 ^ ((m.k + 1) * (L + 5)) := by rw [← Nat.pow_add]; congr 2; ring
      set E1 := (m.k + 1) * (L + 5) + T.k * (L + 5)
      set E2 := 85 * m.c + T.c + 20
      set E3 := 4 * m.k + 2 * T.k + 300
      have hE : E1 + E2 + E3 ≤ (⟨10 * m.k + 8 * T.k + 85 * m.c + T.c + 600, 1⟩ : PolyBound).eval L := by
        simp only [PolyBound.eval, pow_one, E1, E2, E3]; nlinarith
      have hpowE := Nat.pow_le_pow_right (n := 2) (by omega) hE
      have hsp : 2 ^ (E1 + E2 + E3) = 2 ^ E1 * 2 ^ E2 * 2 ^ E3 := by rw [Nat.pow_add, Nat.pow_add]
      have hp1 : 1 ≤ 2 ^ E1 := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ E2 := Nat.one_le_two_pow
      have hE3_half : 4 * m.k + 2 * T.k + 210 ≤ 2 ^ (E3 - 1) :=
        le_trans (by dsimp [E3]; omega) (nat_le_two_pow (E3 - 1))
      have hE2_le : 85 * m.c + T.c + 20 ≤ 2 ^ E2 := nat_le_two_pow E2
      have hE1_ge : 2 ^ ((m.k + 1) * (L + 5)) ≤ 2 ^ E1 ∧ 2 ^ (T.k * (L + 5)) ≤ 2 ^ E1 ∧ 2 ^ (L + 5) ≤ 2 ^ E1 :=
        ⟨Nat.pow_le_pow_right (by omega) (by dsimp [E1]; omega),
         Nat.pow_le_pow_right (by omega) (by dsimp [E1]; omega),
         Nat.pow_le_pow_right (by omega) (by dsimp [E1]; nlinarith)⟩
      have ht_le : t ≤ 2 ^ (L + 5) := by
        have h1 : t + 1 < 2 ^ (L + 1) := Nat.lt_log2_self
        have h2 := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : L + 1 ≤ L + 5); omega
      set X := 2 ^ E1 * 2 ^ E2
      have hprod_le : F + 40 ≤ 20 * X + 2 ^ (E3 - 1) := by
        have hm1 : 85 * m.c * 2 ^ ((m.k + 1) * (L + 5)) ≤ X := by
          rw [Nat.mul_comm (85 * m.c)]; exact Nat.mul_le_mul hE1_ge.1 (by omega : 85 * m.c ≤ 2 ^ E2)
        have hT1 : T.c * 2 ^ (T.k * (L + 5)) ≤ X := by
          rw [Nat.mul_comm T.c]; exact Nat.mul_le_mul hE1_ge.2.1 (by omega : T.c ≤ 2 ^ E2)
        have hm2 : m.eval B ≤ ampR m B := by unfold ampR ampT; exact Nat.le_mul_of_pos_left _ (by omega)
        have h85 : ampT B ≤ 5 * X := by
          calc ampT B ≤ 85 * 2 ^ (L + 5) := hampT_B
            _ ≤ 85 * 2 ^ E1 := Nat.mul_le_mul_left 85 hE1_ge.2.2
            _ ≤ 5 * 2 ^ E2 * 2 ^ E1 := Nat.mul_le_mul_right _ (by omega : 85 ≤ 5 * 2 ^ E2)
            _ = 5 * X := by dsimp [X]; ring
        have h1_le : 2 ^ E1 ≤ X := Nat.le_mul_of_pos_right _ hp2
        have ht1 : t ≤ X := le_trans (le_trans ht_le hE1_ge.2.2) h1_le
        have hB1 : B ≤ X := le_trans (le_trans (by omega : B ≤ 2 ^ (L + 5)) hE1_ge.2.2) h1_le
        have har : ampR m B ≤ X := le_trans hampR_B hm1
        have hTe : T.eval B ≤ X := le_trans hpow_T hT1
        clear hpowB hpow_m hpow_T hampT_B hampR_B hE hpowE hsp hp1 hp2 hE2_le hE1_ge ht_le hm1 hT1 h1_le
        dsimp only [F]; omega
      have hX1 : 1 ≤ X := Nat.mul_pos hp1 hp2
      have h512 : 512 ≤ 2 ^ (E3 - 1) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by dsimp [E3]; omega : 9 ≤ E3 - 1)
      have hhalf : 2 ^ E3 = 2 ^ (E3 - 1) + 2 ^ (E3 - 1) := by
        have hE3_eq : E3 = (E3 - 1) + 1 := rfl
        conv_lhs => rw [hE3_eq, Nat.pow_succ]
        ring
      calc F + 40 ≤ 20 * X + 2 ^ (E3 - 1) := hprod_le
        _ ≤ X * 2 ^ (E3 - 1) + X * 2 ^ (E3 - 1) := Nat.add_le_add
            (by rw [Nat.mul_comm 20 X]; exact Nat.mul_le_mul_left X (by omega))
            (Nat.le_mul_of_pos_left _ hX1)
        _ = X * 2 ^ E3 := by rw [hhalf, Nat.mul_add]
        _ = 2 ^ (E1 + E2 + E3) := by dsimp [X]; exact hsp.symm
        _ ≤ 2 ^ ((⟨10 * m.k + 8 * T.k + 85 * m.c + T.c + 600, 1⟩ : PolyBound).eval L) := hpowE
    set v := encHistory h
    have hid : evalProg 1 .id v = some v := by simp [evalProg]
    have hlenP : evalProg 2 (bvUn .listLen .id) v = some (.nat t) := by
      simp [evalProg, evalPrim, bvUn, v, encHistory, hlen, t]
    have hstP := evalProg_comp' hlenP (stageOfStepProg_spec m t) (fuel := t + 2 ^ (L + 2) + 2 * m.k + 58)
      (by omega) (by dsimp [L]; omega)
    have hidxP := evalProg_bvUn hstP (op := .fst) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 59) (le_refl _)
    have hsubP := evalProg_bvUn hstP (op := .snd) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 59) (le_refl _)
    have hinstP := evalProg_comp' hidxP (stageInstProg_spec idx) (fuel := t + B + 2 * m.k + 65)
      (by have := hB_pow idx (le_refl _); omega) (by have := hB_pow idx (le_refl _); omega)
    have hrP := evalProg_comp' (evalProg_bvUn hinstP (op := .wordLen) rfl (fuel := t + B + 2 * m.k + 66) (le_refl _))
      (ampRProg_spec m (stageInst idx).length) (fuel := t + B + 4 * m.k + 70) (by omega) (by omega)
    have htgtP := evalProg_bvBin (evalProg_const' (.bool false) v (le_refl 1))
      (evalProg_bvUn hidxP (op := .natToWord) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 60) (le_refl _))
      (op := .wordCons) rfl (fuel := t + B + 2 * m.k + 65) (by dsimp [B]; omega) (by dsimp [B]; omega)
    have hsubLtR := evalProg_bvBin hsubP hrP (op := .natLt) rfl (fuel := t + B + 4 * m.k + 73)
      (by omega) (by omega)
    have hqP : evalProg (F + 20) (goodRandExpQueryProg m) v =
        some (.word ((goodRandExpGame p m T).nextQuery h)) := by
      change evalProg (F + 20) (goodRandExpQueryProg m) v =
        some (.word (schedWord m h.length))
      rw [hlen]
      change evalProg (F + 20) (goodRandExpQueryProg m) v =
        some (.word (if sub < ampR m (stageInst idx).length then
          natToWord (coinBase m (stageInst idx) + sub) else stageTarget idx))
      unfold goodRandExpQueryProg
      refine evalProg_ite' hsubLtR (fB := F + 18) ?_ (by omega) (by omega)
      change evalProg (F + 18) (if decide (sub < ampR m (stageInst idx).length) then _ else _) v = _
      by_cases hlt : sub < ampR m (stageInst idx).length
      · simp only [hlt, ↓reduceIte]
        have hcb := evalProg_comp' hinstP (coinBaseProg_spec m (stageInst idx))
          (fuel := t + B + 4 * m.k + 75) (by omega) (by omega)
        have hadd := evalProg_bvBin hcb hsubP (op := .natAdd) rfl (fuel := t + B + 4 * m.k + 78)
          (by omega) (by omega)
        exact evalProg_bvUn hadd (op := .natToWord) rfl (fuel := F + 18) (by dsimp [F]; omega)
      · simp only [hlt, ↓reduceIte]
        exact evalProg_mono (f₂ := F + 18) (by dsimp [F]; omega) htgtP
    set a := (Nat.unpair idx).1; set mIdx := (Nat.unpair idx).2; set N₀ := (Nat.unpair a).2
    have haP := evalProg_bvUn hidxP (op := .unpairNat1) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 60) (le_refl _)
    have hmIdxP := evalProg_bvUn hidxP (op := .unpairNat2) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 60) (le_refl _)
    have hn0P := evalProg_bvUn haP (op := .unpairNat2) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 61) (le_refl _)
    have hmIdx_le : mIdx ≤ t := le_trans (Nat.unpair_right_le idx) hidx_le
    have hB_prev : ∀ k < mIdx, (stageInst (Nat.pair a k)).length ≤ B := fun k hk =>
      hB_inst (Nat.pair a k) (le_of_lt (by
        rw [show idx = Nat.pair a mIdx from (Nat.pair_unpair idx).symm]
        exact pair_lt_pair_of_lt a k mIdx hk))
    have hLx_prev : ∀ k < mIdx, 2 ^ (stageTarget (Nat.pair a k)).length ≤ B := fun k hk =>
      hB_pow (Nat.pair a k) (le_of_lt (by
        rw [show idx = Nat.pair a mIdx from (Nat.pair_unpair idx).symm]
        exact pair_lt_pair_of_lt a k mIdx hk))
    have hrepP := evalProg_comp' (evalProg_mkPair' hid (evalProg_mkPair' haP (evalProg_mkPair' hn0P hmIdxP
      (fuel := t + 2 ^ (L + 2) + 2 * m.k + 63) (by omega) (by omega))
      (fuel := t + 2 ^ (L + 2) + 2 * m.k + 64) (by omega) (by omega))
      (fuel := t + 2 ^ (L + 2) + 2 * m.k + 65) (by omega) (by omega))
      (acctReplayProg_spec p m T h a N₀ mIdx B hB_prev hLx_prev) (fuel := F + 2)
      (by dsimp [F, B]; omega) (by dsimp [F]; omega)
    have halP := evalProg_bvUn hrepP (op := .fst) rfl (fuel := F + 3) (le_refl _)
    have hwP := evalProg_bvUn hrepP (op := .snd) rfl (fuel := F + 3) (le_refl _)
    have hcoinsP := evalProg_comp' (evalProg_mkPair' hid hinstP (fuel := t + B + 2 * m.k + 67) (by omega) (by omega))
      (histCoinsProg_spec m h (stageInst idx)) (fuel := t + B + ampR m B + 4 * m.k + 72)
      (by have := hB_inst idx (le_refl _); have : ampR m (stageInst idx).length ≤ ampR m B := by
            unfold ampR ampT; exact Nat.mul_le_mul (by omega) (PolyBound.eval_mono m this)
          omega)
      (by have := hB_inst idx (le_refl _); have : ampR m (stageInst idx).length ≤ ampR m B := by
            unfold ampR ampT; exact Nat.mul_le_mul (by omega) (PolyBound.eval_mono m this)
          omega)
    have hpredP := evalProg_comp' (evalProg_mkPair' hinstP hcoinsP (fuel := t + B + ampR m B + 4 * m.k + 74)
      (by omega) (by omega)) (ampEvalProg_spec p m T (stageInst idx) (histCoins m h (stageInst idx)))
      (fuel := F + 2) (by dsimp [F]; omega) (by
        have hBi := hB_inst idx (le_refl _)
        have h1 : ampT (stageInst idx).length ≤ ampT B := by unfold ampT; omega
        have h2 := PolyBound.eval_mono m hBi; have h3 := PolyBound.eval_mono T hBi
        dsimp [F]; omega)
    set wVal := (acctReplay p m T h a N₀ mIdx).2
    have hbetP : evalProg (F + 20) (goodRandExpBetProg p m T) v =
        some (.rat ((goodRandExpGame p m T).bet h)) := by
      have hnum := evalProg_bvUn (evalProg_bvUn hwP (op := .natPow2) rfl (fuel := F + 4) (le_refl _))
        (op := .ratOfNat) rfl (fuel := F + 5) (le_refl _)
      have hden := evalProg_bvUn (evalProg_bvUn (evalProg_bvBin haP (evalProg_const' (.nat 1) v (le_refl 1))
        (op := .natAdd) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 63) (by omega) (by omega))
        (op := .natPow2) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 64) (le_refl _))
        (op := .ratOfNat) rfl (fuel := t + 2 ^ (L + 2) + 2 * m.k + 65) (le_refl _)
      have hdiv := evalProg_bvBin hnum hden (op := .ratDiv) rfl (fuel := F + 10)
        (by omega) (by dsimp [F, B]; omega)
      have hc1 : ((2 ^ wVal : ℕ) : ℚ) = (2 : ℚ) ^ wVal := by push_cast; rfl
      have hc2 : ((2 ^ ((Nat.unpair (stageOfStep m t).1).1 + 1) : ℕ) : ℚ) = (2 : ℚ) ^ (a + 1) := by
        push_cast; rfl
      rw [hc1, hc2] at hdiv
      change evalProg (F + 20) (goodRandExpBetProg p m T) v = some (.rat
        (let st := stageOfStep m h.length
         if st.2 < ampR m (stageInst st.1).length then 0
         else
           let a' := (Nat.unpair st.1).1
           let mIdx' := (Nat.unpair st.1).2
           let N₀' := (Nat.unpair a').2
           if N₀' ≤ (stageTarget st.1).length then
             if (acctReplay p m T h a' N₀' mIdx').1 then
               let stake : ℚ := (2 : ℚ) ^ (acctReplay p m T h a' N₀' mIdx').2 / (2 : ℚ) ^ (a' + 1)
               if ampEvalNat p m T (stageInst st.1) (histCoins m h (stageInst st.1)) then stake else -stake
             else 0
           else 0))
      rw [hlen]
      change evalProg (F + 20) (goodRandExpBetProg p m T) v = some (.rat
        (if sub < ampR m (stageInst idx).length then 0
         else if N₀ ≤ (stageTarget idx).length then
           if (acctReplay p m T h a N₀ mIdx).1 then
             let stake : ℚ := (2 : ℚ) ^ wVal / (2 : ℚ) ^ (a + 1)
             if ampEvalNat p m T (stageInst idx) (histCoins m h (stageInst idx)) then stake else -stake
           else 0
         else 0))
      unfold goodRandExpBetProg
      refine evalProg_ite' hsubLtR (fB := F + 18) ?_ (by omega) (by omega)
      change evalProg (F + 18) (if decide (sub < ampR m (stageInst idx).length) then _ else _) v = _
      by_cases hlt : sub < ampR m (stageInst idx).length
      · simp only [hlt, ↓reduceIte]; exact evalProg_const' _ _ (by omega)
      · simp only [hlt, ↓reduceIte]
        have hcondN := evalProg_bvBin
          (evalProg_bvUn htgtP (op := .wordLen) rfl (fuel := t + B + 2 * m.k + 66) (le_refl _))
          hn0P (op := .natLt) rfl (fuel := t + B + 2 * m.k + 69) (by omega) (by dsimp [B]; omega)
        refine evalProg_ite' hcondN (fB := F + 16) ?_ (by dsimp [F]; omega) (by omega)
        change evalProg (F + 16) (if decide ((stageTarget idx).length < N₀) then _ else _) v = _
        by_cases hNlt : (stageTarget idx).length < N₀
        · have hnot : ¬ N₀ ≤ (stageTarget idx).length := by omega
          simp only [hNlt, hnot, ↓reduceIte]; exact evalProg_const' _ _ (by omega)
        · have hNle : N₀ ≤ (stageTarget idx).length := by omega
          simp only [hNlt, hNle, ↓reduceIte]
          refine evalProg_ite' halP (fB := F + 14) ?_ (by omega) (by omega)
          cases hal : (acctReplay p m T h a N₀ mIdx).1
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact evalProg_const' _ _ (by omega)
          · simp only [↓reduceIte]
            refine evalProg_ite' hpredP (fB := F + 12) ?_ (by omega) (by omega)
            cases ampEvalNat p m T (stageInst idx) (histCoins m h (stageInst idx))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact evalProg_bvUn hdiv (op := .ratNeg) rfl (fuel := F + 12) (by omega)
            · simp only [↓reduceIte]; exact evalProg_mono (f₂ := F + 12) (by omega) hdiv
    exact evalProg_mkPair' hqP hbetP (by omega) (by omega)
  step_le_exp_len σ := by
    have hlen : ((goodRandExpGame p m T).runOnBits σ).history.length = σ.length :=
      (goodRandExpGame p m T).runOnBits_history_length σ
    set t := σ.length; set res := stageOfStep m t; set idx := res.1; set sub := res.2
    have hres : sub < stageLen m idx ∧ t = stageStart m idx + sub := stageOfStep_spec m t
    set Lx := (stageTarget idx).length
    have hq_ge : Lx ≤ ((goodRandExpGame p m T).nextQuery ((goodRandExpGame p m T).runOnBits σ).history).length := by
      change Lx ≤ (schedWord m ((goodRandExpGame p m T).runOnBits σ).history.length).length
      rw [hlen]
      change Lx ≤ (if sub < ampR m (stageInst idx).length then natToWord (coinBase m (stageInst idx) + sub)
        else stageTarget idx).length
      split_ifs with hlt
      · have hb := coinBase_bounds m (stageInst idx) sub hlt
        have hcw := (natToWord_length_eq_iff _ _).mpr
          ⟨by have := Nat.one_le_two_pow (n := coinWordLen m (stageInst idx).length - 1); omega, hb.2⟩
        rw [hcw]
        have h1 : Lx ≤ (stageInst idx).length := by
          unfold stageInst encodeExpInstance; simp
          have := nat_le_two_pow (stageTarget idx).length
          dsimp only [Lx]; omega
        unfold coinWordLen; nlinarith
      · exact le_refl Lx
    have ht_le : t ≤ (idx + 1) * (ampR m (6 * 2 ^ Lx) + 1) := by
      have hsum_le : stageStart m (idx + 1) ≤ (idx + 1) * (ampR m (6 * 2 ^ Lx) + 1) := by
        unfold stageStart
        calc ∑ i ∈ Finset.range (idx + 1), stageLen m i
            ≤ ∑ _i ∈ Finset.range (idx + 1), (ampR m (6 * 2 ^ Lx) + 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ idx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hLi : (stageTarget i).length ≤ Lx := by
                have h := length_le_of_wordToNat_le (u := natToWord i) (v := natToWord idx) (by simp [hi_le])
                dsimp only [Lx]; unfold stageTarget; simp; omega
              have hinst_i : (stageInst i).length ≤ 6 * 2 ^ Lx :=
                le_trans (stageInst_length_le i) (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by omega) hLi))
              unfold stageLen ampR ampT
              have := Nat.mul_le_mul
                (by omega : 12 * (3 * (stageInst i).length + 4) + 1 ≤ 12 * (3 * (6 * 2 ^ Lx) + 4) + 1)
                (PolyBound.eval_mono m hinst_i)
              omega
          _ = (idx + 1) * (ampR m (6 * 2 ^ Lx) + 1) := by simp
      have hsucc : stageStart m (idx + 1) = stageStart m idx + stageLen m idx := Finset.sum_range_succ _ _
      omega
    have hidx1 : idx + 1 ≤ 2 ^ Lx := by
      have h := wordToNat_succ_lt_two_pow_succ (natToWord idx); rw [wordToNat_natToWord] at h
      have hLx : (natToWord idx).length + 1 = Lx := rfl
      rw [hLx] at h; omega
    have hamp_le : ampR m (6 * 2 ^ Lx) + 1 ≤ (85 * m.c + 1) * 7 ^ (m.k + 1) * 2 ^ ((m.k + 1) * Lx) := by
      have h1 : 6 * 2 ^ Lx + 1 ≤ 7 * 2 ^ Lx := by have := Nat.one_le_two_pow (n := Lx); omega
      have h2 : ampT (6 * 2 ^ Lx) ≤ 85 * (6 * 2 ^ Lx + 1) := by unfold ampT; omega
      have h3 : ampR m (6 * 2 ^ Lx) ≤ (85 * m.c) * (7 * 2 ^ Lx) ^ (m.k + 1) :=
        calc ampT (6 * 2 ^ Lx) * (m.c * (6 * 2 ^ Lx + 1) ^ m.k)
            ≤ (85 * (6 * 2 ^ Lx + 1)) * (m.c * (6 * 2 ^ Lx + 1) ^ m.k) := Nat.mul_le_mul_right _ h2
          _ = 85 * m.c * (6 * 2 ^ Lx + 1) ^ (m.k + 1) := by rw [Nat.pow_succ]; ring
          _ ≤ 85 * m.c * (7 * 2 ^ Lx) ^ (m.k + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      have h4 : (7 * 2 ^ Lx) ^ (m.k + 1) = 7 ^ (m.k + 1) * 2 ^ ((m.k + 1) * Lx) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm Lx (m.k + 1)]
      have hpos : 1 ≤ 7 ^ (m.k + 1) * 2 ^ ((m.k + 1) * Lx) := Nat.mul_pos (Nat.pow_pos (by omega)) Nat.one_le_two_pow
      rw [h4] at h3; nlinarith
    have hcoeff : (85 * m.c + 1) * 7 ^ (m.k + 1) ≤ 2 ^ (85 * m.c + 7 ^ (m.k + 1) + 4) := by
      have h1 := nat_le_two_pow (85 * m.c + 1)
      have h2 := nat_le_two_pow (7 ^ (m.k + 1))
      calc (85 * m.c + 1) * 7 ^ (m.k + 1) ≤ 2 ^ (85 * m.c + 1) * 2 ^ (7 ^ (m.k + 1)) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (85 * m.c + 1 + 7 ^ (m.k + 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (85 * m.c + 7 ^ (m.k + 1) + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    calc t ≤ 2 ^ Lx * ((85 * m.c + 1) * 7 ^ (m.k + 1) * 2 ^ ((m.k + 1) * Lx)) :=
            le_trans ht_le (Nat.mul_le_mul hidx1 hamp_le)
      _ = ((85 * m.c + 1) * 7 ^ (m.k + 1)) * 2 ^ ((m.k + 2) * Lx) := by
            rw [show (m.k + 2) * Lx = Lx + (m.k + 1) * Lx by ring, Nat.pow_add]; ring
      _ ≤ 2 ^ (85 * m.c + 7 ^ (m.k + 1) + 4) * 2 ^ ((m.k + 2) * Lx) := Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ (85 * m.c + 7 ^ (m.k + 1) + 4 + (m.k + 2) * Lx) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ ((⟨m.k + 85 * m.c + 7 ^ (m.k + 1) + 40, 1⟩ : PolyBound).eval
            ((goodRandExpGame p m T).nextQuery ((goodRandExpGame p m T).runOnBits σ).history).length) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          simp only [PolyBound.eval, pow_one]
          set qLen := ((goodRandExpGame p m T).nextQuery ((goodRandExpGame p m T).runOnBits σ).history).length
          have h7 : 1 ≤ 7 ^ (m.k + 1) := Nat.one_le_pow _ _ (by omega)
          have h1 : (m.k + 2) * Lx ≤ (m.k + 2) * qLen := Nat.mul_le_mul_left _ hq_ge
          have h2 : (m.k + 2) * qLen ≤ (m.k + 85 * m.c + 7 ^ (m.k + 1) + 40) * qLen :=
            Nat.mul_le_mul_right qLen (by omega)
          have h3 : (m.k + 85 * m.c + 7 ^ (m.k + 1) + 40) * (qLen + 1) =
              (m.k + 85 * m.c + 7 ^ (m.k + 1) + 40) * qLen + (m.k + 85 * m.c + 7 ^ (m.k + 1) + 40) :=
            Nat.mul_succ _ _
          omega

/-- `GoodRandExpSet p m T` unconditionally has non-monotonic `p₂`-betting-game measure zero. -/
theorem bvmrss00_good_rand_exp_has_bet_measure_zero (p : PNP.BinaryMachine.Program) (m T : PolyBound) :
    HasBetMeasureZero (GoodRandExpSet p m T) :=
  ⟨goodRandExpP2Game p m T, fun A hA => goodRandExpGame_succeeds p m T A hA⟩

/-- **BvMRSS (2000) Two-Game Cover of `EXP` under `EXP = BPP`
(`bvmrss00_bpp_eq_exp_implies_exp_two_game_cover`):**
If `EXP ⊆ BPP`, then `InEXP` is covered by the union of TWO measure-zero sets `X₁ ∪ X₂`, where
`X₁` (`BadRandSet`) has classical Lutz `p₂`-measure zero (hence also betting-game measure zero)
and `X₂` (`GoodRandExpSet`) has non-monotonic `p₂`-betting-game measure zero! -/
theorem bvmrss00_bpp_eq_exp_implies_exp_two_game_cover
    (hEq : ∀ L : Lang, InEXP L → InBPP L) :
    ∃ X₁ X₂ : Set Lang,
      (∀ L : Lang, InEXP L → L ∈ X₁ ∨ L ∈ X₂) ∧ HasLutzMeasureZero X₁ ∧ HasBetMeasureZero X₂ := by
  obtain ⟨p, m, T, hp⟩ := hEq kExpLang kExpLang_inEXP
  refine ⟨BadRandSet p m T, GoodRandExpSet p m T, ?_,
    bvmrss00_bad_rand_has_lutz_measure_zero hp, bvmrss00_good_rand_exp_has_bet_measure_zero p m T⟩
  intro A hA
  by_cases hBad : A ∈ BadRandSet p m T
  · exact Or.inl hBad
  · right
    refine ⟨hA, ?_⟩
    simp only [BadRandSet, Set.mem_ofPred_eq] at hBad
    push Not at hBad
    exact hBad

/-- Finite-union closure property for non-monotonic `p₂`-betting-game measure zero. -/
def BetFiniteUnionProperty : Prop :=
  ∀ X Y : Set Lang, HasBetMeasureZero X → HasBetMeasureZero Y → HasBetMeasureZero (X ∪ Y)

/-- **BvMRSS (2000) Finite-Union Separation (`bvmrss00_finite_union_implies_bpp_ne_exp`):**
If non-monotonic `p₂`-betting-game measure zero is closed under binary unions, then `BPP ≠ EXP`!
Proof: under `EXP ⊆ BPP`, `bvmrss00_bpp_eq_exp_implies_exp_two_game_cover` covers `InEXP ⊆ X₁ ∪ X₂`
with `HasBetMeasureZero X₁` and `HasBetMeasureZero X₂`, contradicting `bvmrss00_exp_not_bet_measure_zero`. -/
theorem bvmrss00_finite_union_implies_bpp_ne_exp (hUnion : BetFiniteUnionProperty) :
    ∃ L : Lang, InEXP L ∧ ¬ InBPP L := by
  by_contra hAll
  push Not at hAll
  obtain ⟨X₁, X₂, hcov, hL1, hB2⟩ := bvmrss00_bpp_eq_exp_implies_exp_two_game_cover hAll
  have hB1 : HasBetMeasureZero X₁ := bvmrss00_monotone_embeds_nonmonotone X₁ hL1
  have hsub : {L : Lang | InEXP L} ⊆ X₁ ∪ X₂ := fun L hL => hcov L hL
  have hExp : HasBetMeasureZero InEXP := hasBetMeasureZero_mono hsub (hUnion X₁ X₂ hB1 hB2)
  exact bvmrss00_exp_not_bet_measure_zero hExp

/-- **Classical-Martingale Lifting Separation (`bvmrss00_martingale_on_good_rand_implies_bpp_ne_exp`):**
If every `GoodRandExpSet p m T` (which already has non-monotonic `p₂`-betting-game measure zero)
also has classical Lutz `p₂`-measure zero, then `BPP ≠ EXP` unconditionally via classical Lutz
binary-union closure (`hasLutzMeasureZero_union`) and `bvmrss00_exp_not_lutz_measure_zero`. -/
theorem bvmrss00_martingale_on_good_rand_implies_bpp_ne_exp
    (hLift : ∀ p m T, HasLutzMeasureZero (GoodRandExpSet p m T)) :
    ∃ L : Lang, InEXP L ∧ ¬ InBPP L := by
  by_contra hAll
  push Not at hAll
  obtain ⟨p, m, T, hp⟩ := hAll kExpLang kExpLang_inEXP
  have hL1 : HasLutzMeasureZero (BadRandSet p m T) := bvmrss00_bad_rand_has_lutz_measure_zero hp
  have hL2 : HasLutzMeasureZero (GoodRandExpSet p m T) := hLift p m T
  have hcov : {L : Lang | InEXP L} ⊆ BadRandSet p m T ∪ GoodRandExpSet p m T := by
    intro A hA
    by_cases hBad : A ∈ BadRandSet p m T
    · exact Or.inl hBad
    · right; refine ⟨hA, ?_⟩; simp only [BadRandSet, Set.mem_ofPred_eq] at hBad; push Not at hBad; exact hBad
  exact bvmrss00_exp_not_lutz_measure_zero
    (hasLutzMeasureZero_mono hcov (hasLutzMeasureZero_union hL1 hL2))

/-- **Flagship BvMRSS (2000) `BPP` vs. `EXP` Betting-Game Dichotomy
(`bvmrss00_bpp_vs_exp_betting_dichotomy`):**
Packages the core BvMRSS (2000) theorem cluster:
1. If `EXP ⊆ BPP`, then `InBPP` does not have betting-game measure zero AND `InEXP` is covered by
   two measure-zero sets `X₁ ∪ X₂` (`HasLutzMeasureZero X₁`, `HasBetMeasureZero X₂`).
2. Binary-union closure of non-monotonic `p₂`-betting-game measure zero implies `BPP ≠ EXP`.
3. Lifting `GoodRandExpSet` from betting-game measure zero to Lutz measure zero implies `BPP ≠ EXP`. -/
theorem bvmrss00_bpp_vs_exp_betting_dichotomy :
    ((∀ L : Lang, InEXP L → InBPP L) →
      ¬ HasBetMeasureZero InBPP ∧
      ∃ X₁ X₂ : Set Lang,
        (∀ L : Lang, InEXP L → L ∈ X₁ ∨ L ∈ X₂) ∧
        HasLutzMeasureZero X₁ ∧ HasBetMeasureZero X₂) ∧
    (BetFiniteUnionProperty → ∃ L : Lang, InEXP L ∧ ¬ InBPP L) ∧
    ((∀ p m T, HasLutzMeasureZero (GoodRandExpSet p m T)) → ∃ L : Lang, InEXP L ∧ ¬ InBPP L) :=
  ⟨fun hEq => ⟨fun hB => bvmrss00_exp_not_bet_measure_zero
      (hasBetMeasureZero_mono (fun L hL => hEq L hL) hB),
      bvmrss00_bpp_eq_exp_implies_exp_two_game_cover hEq⟩,
   bvmrss00_finite_union_implies_bpp_ne_exp,
   bvmrss00_martingale_on_good_rand_implies_bpp_ne_exp⟩

end PNP.BvMRSS00
