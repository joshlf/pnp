/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvMRSS00ZeroOneDichotomyCore
import PNP.ConstructiveKarpLipton

/-!
# Buhrman–van Melkebeek–Regan–Sivakumar–Strauss (2000): Sharpness Contrasts & Executable Witnesses

This module establishes the sharpness boundaries of non-monotonic resource-bounded betting games
(Buhrman, van Melkebeek, Regan, Sivakumar, & Strauss, *SIAM Journal on Computing*
**30**(2):576–601, 2000, `doi:10.1137/s0097539798343891`; *15th STACS '98*, LNCS 1373,
pp. 161–171, 1998, `doi:10.1007/bfb0028558`) together with four kernel-checked `decide` witnesses.

## Contents

1. **Sharpness Contrast 1 (`bvmrss00_nonmonotone_strictly_stronger_than_monotone`):**
   On the arbitrary-offset pointer-pair class `PointerPairClass k = {A | A (natToWord 0) = A (natToWord k)}`
   (`k ≥ 1`), the valid non-monotonic game `pointerPairGame k` queries `natToWord k` first and
   `natToWord 0` second, doubling its capital (`cap = 2`) in `2` queries with zero risk on every
   `A ∈ PointerPairClass k`. In contrast, every fixed-lexicographic `LutzMartingale` normalized to
   `d.val [] = 1` admits at every monotonic horizon `t ≤ k` an oracle `A ∈ PointerPairClass k`
   satisfying `d.val (charPrefix A t) ≤ 1`.
2. **Sharpness Contrast 2 (`bvmrss00_repeat_query_breaks_conservation`):**
   Relaxing the strict distinct-query invariant `BettingGame.Valid.noRepeat` (while preserving
   `0 ≤ initCap` and solvency on every oracle execution) breaks uniform oracle conservation
   (`avg = 2 ≠ 1 = initCap` on `U = {[]}`) and yields `repeatQueryGame`, which wins with capital
   `2 ^ (t - 1)` against every language `A` (including all of `InEXP`).
3. **Sharpness Contrast 3 (`bvmrss00_exp_in_ppoly_blocks_zero_measure`):**
   If `EXP ⊆ P/poly` (`PNP.ConstructiveKarpLipton.InPPoly`), then `P/poly` cannot have
   `p₂`-betting-game measure zero (nor classical Lutz `p₂`-measure zero), because
   `¬ HasBetMeasureZero InEXP`; contrapositively, `HasBetMeasureZero InPPoly` forces
   `EXP ⊄ P/poly`, and likewise `EXP ⊆ BPP` blocks `HasBetMeasureZero InBPP`.
4. **Four Kernel-Checked `decide` Witnesses:**
   - `witness_adaptive_majority_halving_4circuits`: exact surviving-circuit-fraction non-monotonic
     betting game doubling capital to `2` across all `4` circuits on `3` bits with sum `8` across
     all `8` oracles.
   - `witness_nonmonotone_tree_oracle_conservation_8`: exact uniform-average capital conservation
     `= 1` across all `2^3 = 8` oracles for a genuinely adaptive non-monotonic query tree.
   - `witness_pointer_pair_nonmonotone_vs_monotone`: exact `2`-step non-monotonic doubling (`cap = 2`)
     on `PointerPairClass 1` vs. fixed-order martingale downside (`1/2 < 1`) at coordinate `0`.
   - `witness_exp_diagonalizer_step_nonincreasing`: exact `advTrace` diagonalizer steps keeping
     capital `≤ initCap` on both `pointerPairGame 1` and `adaptiveTreeGame`.
-/

set_option autoImplicit false

namespace PNP.BvMRSS00

open scoped BigOperators

/-! ## Section 1: Sharpness Contrast 1 — Non-Monotonic Advantage Over Monotonic Martingales -/

/-- Query-index permutation placing target index `k ≥ 1` at step `0`, index `0` at step `1`,
and visiting every remaining index once in increasing order from step `2` onward. -/
def pointerQueryIdx (k t : ℕ) : ℕ :=
  if t = 0 then k
  else if t = 1 then 0
  else if t ≤ k then t - 1
  else t

/-- For every offset `k ≥ 1`, `pointerQueryIdx k` is injective on `ℕ`. -/
theorem pointerQueryIdx_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (pointerQueryIdx k) := by
  intro a b h
  unfold pointerQueryIdx at h
  split_ifs at h <;> omega

/-- Pointer-pair language class at offset `k`: languages whose bit at `natToWord 0` equals their
bit at `natToWord k`. -/
def PointerPairClass (k : ℕ) : Set Lang :=
  {A : Lang | A (natToWord 0) = A (natToWord k)}

/-- Non-monotonic betting game for `PointerPairClass k`: queries `natToWord k` first with bet `0`,
then queries `natToWord 0` betting its full capital `1` on the observed bit, and places bet `0`
thereafter while scanning all remaining words without repeats. -/
def pointerPairGame (k : ℕ) : BettingGame where
  initCap := 1
  nextQuery h := natToWord (pointerQueryIdx k h.length)
  bet h :=
    match h with
    | [(_, b)] => betOn b 1
    | _ => 0

private theorem pointerPairGame_history_queries (k : ℕ) (σ : List Bool) :
    ∀ q ∈ ((pointerPairGame k).runOnBits σ).history.map Prod.fst,
      ∃ j < σ.length, q = natToWord (pointerQueryIdx k j) := by
  induction σ using List.reverseRecOn with
  | nil =>
    intro q hq
    simp [BettingGame.runOnBits] at hq
  | append_singleton σ b ih =>
    intro q hq
    rw [(pointerPairGame k).runOnBits_append_singleton, BettingGame.step,
      List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | htail
    · refine ⟨σ.length, by simp, ?_⟩
      change natToWord (pointerQueryIdx k ((pointerPairGame k).runOnBits σ).history.length) = _
      rw [(pointerPairGame k).runOnBits_history_length]
    · rcases ih q htail with ⟨j, hj, rfl⟩
      exact ⟨j, by simp; omega, rfl⟩

private theorem pointerPairGame_cap_nonneg (k : ℕ) (σ : List Bool) :
    0 ≤ ((pointerPairGame k).runOnBits σ).cap := by
  match σ with
  | [] => norm_num [BettingGame.runOnBits, pointerPairGame]
  | [b₀] =>
    cases b₀ <;> norm_num [BettingGame.runOnBits, BettingGame.step, pointerPairGame]
  | b₀ :: b₁ :: rest =>
    have hbase : 0 ≤ ((pointerPairGame k).runOnBits [b₀, b₁]).cap := by
      cases b₀ <;> cases b₁ <;>
        norm_num [BettingGame.runOnBits, BettingGame.step, pointerPairGame, betOn]
    have hconst : ∀ rs : List Bool,
        ((pointerPairGame k).runOnBits ([b₀, b₁] ++ rs)).cap =
          ((pointerPairGame k).runOnBits [b₀, b₁]).cap := by
      intro rs
      induction rs using List.reverseRecOn with
      | nil => simp
      | append_singleton rs c ih =>
        rw [← List.append_assoc, (pointerPairGame k).runOnBits_append_singleton, BettingGame.step]
        have hlen : ((pointerPairGame k).runOnBits ([b₀, b₁] ++ rs)).history.length ≥ 2 := by
          rw [(pointerPairGame k).runOnBits_history_length]
          simp
        have hbet0 : (pointerPairGame k).bet ((pointerPairGame k).runOnBits ([b₀, b₁] ++ rs)).history = 0 := by
          cases hh : ((pointerPairGame k).runOnBits ([b₀, b₁] ++ rs)).history with
          | nil => rw [hh] at hlen; simp at hlen
          | cons x xs =>
            cases xs with
            | nil => rw [hh] at hlen; simp at hlen
            | cons y ys => rfl
        rw [hbet0]
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_zero, add_zero, ih]
    simpa [List.cons_append] using hconst rest ▸ hbase

/-- For every offset `k ≥ 1`, `pointerPairGame k` is a valid non-monotonic betting game. -/
theorem pointerPairGame_valid {k : ℕ} (hk : 1 ≤ k) : (pointerPairGame k).Valid := by
  refine ⟨by norm_num [pointerPairGame], ?_, ?_⟩
  · intro σ hmem
    rcases pointerPairGame_history_queries k σ _ hmem with ⟨j, hj, heq⟩
    have hnq : (pointerPairGame k).nextQuery ((pointerPairGame k).runOnBits σ).history =
        natToWord (pointerQueryIdx k σ.length) := by
      change natToWord (pointerQueryIdx k ((pointerPairGame k).runOnBits σ).history.length) = _
      rw [(pointerPairGame k).runOnBits_history_length]
    rw [hnq] at heq
    have hinj := pointerQueryIdx_injective hk (natToWord_injective heq)
    omega
  · intro σ
    match σ with
    | [] =>
      norm_num [BettingGame.runOnBits, pointerPairGame]
    | [b₀] =>
      cases b₀ <;>
        norm_num [BettingGame.runOnBits, BettingGame.step, pointerPairGame, betOn]
    | b₀ :: b₁ :: rest =>
      have hlen : ((pointerPairGame k).runOnBits (b₀ :: b₁ :: rest)).history.length ≥ 2 := by
        rw [(pointerPairGame k).runOnBits_history_length]
        simp
      have hbet0 : (pointerPairGame k).bet ((pointerPairGame k).runOnBits (b₀ :: b₁ :: rest)).history = 0 := by
        cases hh : ((pointerPairGame k).runOnBits (b₀ :: b₁ :: rest)).history with
        | nil => rw [hh] at hlen; simp at hlen
        | cons x xs =>
          cases xs with
          | nil => rw [hh] at hlen; simp at hlen
          | cons y ys => rfl
      rw [hbet0, abs_zero]
      exact pointerPairGame_cap_nonneg k (b₀ :: b₁ :: rest)

/-- On every oracle `A ∈ PointerPairClass k`, `pointerPairGame k` reaches capital `2` in exactly
`2` queries with zero risk. -/
theorem pointerPairGame_doubles_on_class {k : ℕ} (A : Lang) (hA : A ∈ PointerPairClass k) :
    (pointerPairGame k).capital A 2 = 2 := by
  have hEq : A (natToWord 0) = A (natToWord k) := hA
  have h1 : (pointerPairGame k).runState A 1 = ⟨[(natToWord k, A (natToWord k))], 1⟩ := by
    simp [BettingGame.runState, BettingGame.step, pointerPairGame, pointerQueryIdx]
  have h2 : (pointerPairGame k).runState A 2 =
      (pointerPairGame k).step ((pointerPairGame k).runState A 1)
        (A ((pointerPairGame k).nextQuery ((pointerPairGame k).runState A 1).history)) := rfl
  rw [BettingGame.capital, h2, h1]
  simp only [BettingGame.step, pointerPairGame, List.length_singleton, pointerQueryIdx,
    one_ne_zero, ↓reduceIte, hEq]
  cases A (natToWord k) <;> norm_num [betOn]

/-- Every classical `LutzMartingale` admits at every finite horizon `t` a length-`t` bitstring `σ`
whose value does not exceed its initial capital `d.val []`. -/
theorem lutz_martingale_exists_nonincreasing_prefix (d : LutzMartingale) (t : ℕ) :
    ∃ σ : List Bool, σ.length = t ∧ d.val σ ≤ d.val [] := by
  induction t with
  | zero => exact ⟨[], rfl, le_refl _⟩
  | succ t ih =>
    rcases ih with ⟨σ, hlen, hle⟩
    have hfair := d.fair σ
    rcases le_or_gt (d.val (σ ++ [false])) (d.val σ) with hf | hf
    · exact ⟨σ ++ [false], by simp [hlen], le_trans hf hle⟩
    · exact ⟨σ ++ [true], by simp [hlen], by linarith⟩

/-- Any normalized fixed-lexicographic `LutzMartingale` (`d.val [] = 1`) fails to exceed capital
`1` on some oracle `A ∈ PointerPairClass k` at every horizon `t ≤ k`. -/
theorem lutz_martingale_blocked_on_pointerPairClass {k : ℕ} (hk : 1 ≤ k)
    (d : LutzMartingale) (hinit : d.val [] = 1) (t : ℕ) (ht : t ≤ k) :
    ∃ A ∈ PointerPairClass k, d.val (charPrefix A t) ≤ 1 := by
  rcases lutz_martingale_exists_nonincreasing_prefix d t with ⟨σ, hlen, hle⟩
  let A : Lang := fun w =>
    if wordToNat w = k then σ.getD 0 false else σ.getD (wordToNat w) false
  have hmem : A ∈ PointerPairClass k := by
    change A (natToWord 0) = A (natToWord k)
    have hk' : wordToNat (natToWord k) = k := wordToNat_natToWord k
    have hne : (0 : ℕ) ≠ k := by omega
    simp [A, hk', hne]
  have hpref : charPrefix A t = σ := by
    apply List.ext_getElem
    · simp [charPrefix, hlen]
    · intro i hi1 hi2
      have hilt : i < t := by simpa [charPrefix] using hi1
      have hne : i ≠ k := by omega
      simp only [charPrefix, List.getElem_map, List.getElem_range, A, wordToNat_natToWord,
        hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  refine ⟨A, hmem, ?_⟩
  rw [hpref, ← hinit]
  exact hle

/-- **Sharpness Contrast 1 (`bvmrss00_nonmonotone_strictly_stronger_than_monotone`):**
For every target offset `k ≥ 1`, there exists a valid non-monotonic betting game `G` with
`G.initCap = 1` that doubles its capital (`G.capital A 2 = 2`) in just `2` queries on every
language `A ∈ PointerPairClass k`, whereas every fixed-lexicographic `LutzMartingale d` with
`d.val [] = 1` faces an oracle `A ∈ PointerPairClass k` with `d.val (charPrefix A t) ≤ 1` at
every monotonic horizon `t ≤ k`. -/
theorem bvmrss00_nonmonotone_strictly_stronger_than_monotone (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : BettingGame,
      G.Valid ∧
      G.initCap = 1 ∧
      (∀ A ∈ PointerPairClass k, G.capital A 2 = 2) ∧
      (∀ d : LutzMartingale, d.val [] = 1 → ∀ t ≤ k,
        ∃ A ∈ PointerPairClass k, d.val (charPrefix A t) ≤ 1) :=
  ⟨pointerPairGame k,
   pointerPairGame_valid hk,
   rfl,
   fun A hA => pointerPairGame_doubles_on_class A hA,
   fun d hinit t ht => lutz_martingale_blocked_on_pointerPairClass hk d hinit t ht⟩

/-! ## Section 2: Sharpness Contrast 2 — Repeat-Query Prohibition Breaks Conservation -/

/-- Pathological betting game violating `Valid.noRepeat` by repeatedly querying the empty word `[]`
and wagering its entire capital on the already-observed answer `A []`. -/
def repeatQueryGame : BettingGame where
  initCap := 1
  nextQuery _ := []
  bet h :=
    match h with
    | [] => 0
    | (_, b) :: _ => betOn b ((2 : ℚ) ^ (h.length - 1))

/-- Against every oracle `A` and every step `t ≥ 1`, `repeatQueryGame` reaches exact capital
`2 ^ (t - 1)` with history `List.replicate t ([], A [])`. -/
theorem repeatQueryGame_runState (A : Lang) :
    ∀ t : ℕ, 1 ≤ t →
      (repeatQueryGame.runState A t).cap = (2 : ℚ) ^ (t - 1) ∧
      (repeatQueryGame.runState A t).history = List.replicate t ([], A []) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp [BettingGame.runState, BettingGame.step, repeatQueryGame]
    | succ t =>
      rcases ih (by omega) with ⟨hcap, hhist⟩
      rw [BettingGame.runState, BettingGame.step]
      dsimp only
      rw [hcap, hhist]
      refine ⟨?_, ?_⟩
      · simp only [repeatQueryGame, List.replicate_succ, List.length_cons, List.length_replicate,
          Nat.add_sub_cancel]
        cases A [] <;> simp [betOn, pow_succ] <;> ring
      · rfl

/-- `repeatQueryGame` achieves unbounded capital against every language `A` (including all of `EXP`). -/
theorem repeatQueryGame_succeeds_all (A : Lang) : repeatQueryGame.Succeeds A := by
  intro M
  obtain ⟨B, hB⟩ := rat_exists_nat_ge M
  refine ⟨B + 1, ?_⟩
  rw [BettingGame.capital, (repeatQueryGame_runState A (B + 1) (by omega)).1]
  have hpow : (B : ℚ) ≤ (2 : ℚ) ^ B := by exact_mod_cast nat_le_two_pow B
  simpa using le_trans hB hpow

/-- Along every actual oracle execution, `repeatQueryGame` remains solvent (`|β| ≤ cap`), showing
that `Valid.noRepeat` alone prevents trivial success. -/
theorem repeatQueryGame_oracle_solvent (A : Lang) (t : ℕ) :
    |repeatQueryGame.bet (repeatQueryGame.runState A t).history| ≤
      (repeatQueryGame.runState A t).cap := by
  cases t with
  | zero =>
    norm_num [BettingGame.runState, repeatQueryGame]
  | succ t =>
    rcases repeatQueryGame_runState A (t + 1) (by omega) with ⟨hcap, hhist⟩
    rw [hcap, hhist]
    simp only [List.replicate_succ, repeatQueryGame, List.length_cons, List.length_replicate,
      Nat.add_sub_cancel, abs_betOn]
    rw [abs_of_nonneg (by positivity)]

/-- `repeatQueryGame` fails `BettingGame.Valid` solely at the distinct-query invariant `noRepeat`. -/
theorem repeatQueryGame_not_valid : ¬ repeatQueryGame.Valid := by
  intro hV
  have hnr := hV.noRepeat [false]
  simp [repeatQueryGame, BettingGame.runOnBits, BettingGame.step] at hnr

/-- On the single-word universe `U = {[]}`, `repeatQueryGame` breaks uniform oracle capital
conservation at horizon `k = 2`: the average capital across all `2^1 = 2` oracles is `2 ≠ 1`. -/
theorem repeatQueryGame_breaks_oracle_conservation :
    let U : Finset Word := {[]}
    (∑ f : {w // w ∈ U} → Bool, repeatQueryGame.capital (extendFinsetOracle U f) 2) /
        ((2 : ℚ) ^ U.card) = 2 ∧
      (2 : ℚ) ≠ repeatQueryGame.initCap := by
  dsimp only
  have hcap : ∀ f : {w // w ∈ ({[]} : Finset Word)} → Bool,
      repeatQueryGame.capital (extendFinsetOracle {[]} f) 2 = 2 := fun f => by
    rw [BettingGame.capital, (repeatQueryGame_runState _ 2 (by omega)).1]
    norm_num
  have hcard : Fintype.card ({w // w ∈ ({[]} : Finset Word)} → Bool) = 2 := by
    simp
  refine ⟨?_, by norm_num [repeatQueryGame]⟩
  simp_rw [hcap]
  rw [Finset.sum_const, Finset.card_univ, hcard, Finset.card_singleton]
  norm_num

/-- **Sharpness Contrast 2 (`bvmrss00_repeat_query_breaks_conservation`):**
Relaxing `Valid.noRepeat` breaks oracle capital conservation (`avg = 2 ≠ 1 = initCap`) and
produces a game that satisfies `0 ≤ initCap` and oracle-path solvency yet succeeds on every
language `A` (and in particular on all of `InEXP`). -/
theorem bvmrss00_repeat_query_breaks_conservation :
    ∃ G : BettingGame,
      0 ≤ G.initCap ∧
      (∀ A : Lang, ∀ t : ℕ, |G.bet (G.runState A t).history| ≤ (G.runState A t).cap) ∧
      ¬ G.Valid ∧
      (∀ A : Lang, G.Succeeds A) ∧
      (∀ A : Lang, InEXP A → G.Succeeds A) ∧
      (let U : Finset Word := {[]}
       (∑ f : {w // w ∈ U} → Bool, G.capital (extendFinsetOracle U f) 2) /
           ((2 : ℚ) ^ U.card) ≠ G.initCap) :=
  ⟨repeatQueryGame,
   by norm_num [repeatQueryGame],
   repeatQueryGame_oracle_solvent,
   repeatQueryGame_not_valid,
   repeatQueryGame_succeeds_all,
   fun A _ => repeatQueryGame_succeeds_all A,
   by
     have h := repeatQueryGame_breaks_oracle_conservation
     dsimp only at h ⊢
     rw [h.1]
     exact h.2⟩

/-! ## Section 3: Sharpness Contrast 3 — `EXP ⊆ P/poly` and `EXP ⊆ BPP` Block Measure Zero -/

/-- **Sharpness Contrast 3a (`bvmrss00_exp_in_ppoly_blocks_zero_measure`):**
If `EXP ⊆ P/poly` (`PNP.ConstructiveKarpLipton.InPPoly`), then `P/poly` cannot have
`p₂`-betting-game measure zero (nor classical Lutz `p₂`-measure zero), because `EXP` itself does
not have `p₂`-betting-game measure zero (`bvmrss00_exp_not_bet_measure_zero`). -/
theorem bvmrss00_exp_in_ppoly_blocks_zero_measure
    (hExpInPPoly : ∀ L : Lang, InEXP L → PNP.ConstructiveKarpLipton.InPPoly L) :
    ¬ HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly ∧
      ¬ HasLutzMeasureZero PNP.ConstructiveKarpLipton.InPPoly := by
  have hsub : {L : Lang | InEXP L} ⊆ {L : Lang | PNP.ConstructiveKarpLipton.InPPoly L} :=
    fun L hL => hExpInPPoly L hL
  refine ⟨fun hBet => bvmrss00_exp_not_bet_measure_zero (hasBetMeasureZero_mono hsub hBet),
    fun hLutz => bvmrss00_exp_not_lutz_measure_zero (hasLutzMeasureZero_mono hsub hLutz)⟩

/-- Contrapositive of `bvmrss00_exp_in_ppoly_blocks_zero_measure`: proving `HasBetMeasureZero InPPoly`
immediately yields a language in `EXP \ P/poly`. -/
theorem bvmrss00_ppoly_bet_measure_zero_implies_exp_not_in_ppoly
    (hZero : HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly) :
    ∃ L : Lang, InEXP L ∧ ¬ PNP.ConstructiveKarpLipton.InPPoly L := by
  by_contra hAll
  push Not at hAll
  exact (bvmrss00_exp_in_ppoly_blocks_zero_measure hAll).1 hZero

/-- **Sharpness Contrast 3b (`bvmrss00_exp_in_bpp_blocks_zero_measure`):**
Symmetrically, if `EXP ⊆ BPP`, then `InBPP` cannot have `p₂`-betting-game measure zero (nor Lutz
`p₂`-measure zero). -/
theorem bvmrss00_exp_in_bpp_blocks_zero_measure
    (hExpInBPP : ∀ L : Lang, InEXP L → InBPP L) :
    ¬ HasBetMeasureZero InBPP ∧ ¬ HasLutzMeasureZero InBPP := by
  have hsub : {L : Lang | InEXP L} ⊆ {L : Lang | InBPP L} := fun L hL => hExpInBPP L hL
  refine ⟨fun hBet => bvmrss00_exp_not_bet_measure_zero (hasBetMeasureZero_mono hsub hBet),
    fun hLutz => bvmrss00_exp_not_lutz_measure_zero (hasLutzMeasureZero_mono hsub hLutz)⟩

/-! ## Section 4: Four Kernel-Checked Executable `decide` Witnesses -/

/-- Four-circuit truth-table family on `3` bits exhibiting asymmetric majority splits (`3` vs `1`,
`2` vs `1`, `1` vs `0`) under non-monotonic query order `[2, 0, 1]`. -/
def toyCircFamily : List (Fin 3 → Bool) :=
  [![false, false, false], ![false, false, true], ![false, true, false], ![true, false, false]]

/-- Exact integer-scaled (`4×`, so initial capital `1` is `4`) surviving-circuit betting step
returning `(nextCap4, survivingCircuits)` upon observing bit `b` at coordinate `idx`. -/
def toySurviveStep4 (st : ℤ × List (Fin 3 → Bool)) (idx : Fin 3) (b : Bool) :
    ℤ × List (Fin 3 → Bool) :=
  let cap := st.1
  let surv := st.2
  let nT : ℤ := ((surv.filter (fun c => c idx)).length : ℤ)
  let nF : ℤ := ((surv.filter (fun c => !c idx)).length : ℤ)
  let n : ℤ := nT + nF
  let β : ℤ := if n = 0 then 0 else (cap * (nT - nF)) / n
  let nextCap := cap + if b then β else -β
  let nextSurv := surv.filter (fun c => c idx == b)
  (nextCap, nextSurv)

/-- Final `4×`-scaled capital of the non-monotonic `[2, 0, 1]` surviving-circuit betting game over
`toyCircFamily` against a `3`-bit oracle `f : Fin 3 → Bool` (`8` equals exact doubling `2`). -/
def toyCircGameFinalCap4 (f : Fin 3 → Bool) : ℤ :=
  let s1 := toySurviveStep4 (4, toyCircFamily) ⟨2, by omega⟩ (f ⟨2, by omega⟩)
  let s2 := toySurviveStep4 s1 ⟨0, by omega⟩ (f ⟨0, by omega⟩)
  let s3 := toySurviveStep4 s2 ⟨1, by omega⟩ (f ⟨1, by omega⟩)
  s3.1

/-- List of all `2^3 = 8` three-bit truth tables `Fin 3 → Bool`. -/
def all3BitOracles : List (Fin 3 → Bool) :=
  [ ![false, false, false], ![false, false, true],
    ![false, true,  false], ![false, true,  true],
    ![true,  false, false], ![true,  false, true],
    ![true,  true,  false], ![true,  true,  true] ]

/-- **Executable `decide` Witness 1 (`witness_adaptive_majority_halving_4circuits`):**
In `4×`-scaled exact arithmetic (initial capital `4` representing `1`), the non-monotonic
`[2, 0, 1]` surviving-circuit betting game over `toyCircFamily` (`4` circuits on `3` bits) doubles
capital to `8` (`= 2 * 4`) on every circuit in `toyCircFamily` and conserves total capital
`∑ cap4 = 32 = 8 * 4` across all `8` three-bit oracles. -/
theorem witness_adaptive_majority_halving_4circuits :
    toyCircFamily.length = 4 ∧
    (toyCircFamily.all (fun c => decide (toyCircGameFinalCap4 c = 8))) = true ∧
    (all3BitOracles.map toyCircGameFinalCap4).sum = 32 := by
  decide

/-- Three distinct target words used in the adaptive non-monotonic query tree witness. -/
def toyWord0 : Word := [false]

/-- Second target word in the adaptive non-monotonic query tree witness. -/
def toyWord1 : Word := [true]

/-- Third target word in the adaptive non-monotonic query tree witness. -/
def toyWord2 : Word := [false, false]

/-- Exact `60×`-scaled integer execution of a genuinely adaptive non-monotonic query tree on
`{toyWord0, toyWord1, toyWord2}` (initial capital `60` representing `1`): queries `toyWord2` first
with bet `+12` (`+1/5`); if `true`, queries `toyWord0` (`+30`) then `toyWord1` (`-15`); if `false`,
queries `toyWord1` (`-20`) then `toyWord0` (`+24`). -/
def adaptiveTreeStep60 (st : History × ℤ) (ans : Bool) : History × ℤ :=
  let h := st.1
  let q :=
    match h with
    | [] => toyWord2
    | [(_, true)] => toyWord0
    | [(_, false)] => toyWord1
    | [_, (_, true)] => toyWord1
    | [_, (_, false)] => toyWord0
    | _ => natToWord (h.length + 10)
  let β : ℤ :=
    match h with
    | [] => 12
    | [(_, true)] => 30
    | [(_, false)] => -20
    | [_, (_, true)] => -15
    | [_, (_, false)] => 24
    | _ => 0
  ((q, ans) :: h, st.2 + if ans then β else -β)

/-- Run the `60×`-scaled adaptive non-monotonic query tree for `t` steps against oracle `A`. -/
def adaptiveTreeRun60 (A : Lang) : ℕ → History × ℤ
  | 0 => ([], 60)
  | t + 1 =>
    let st := adaptiveTreeRun60 A t
    let q :=
      match st.1 with
      | [] => toyWord2
      | [(_, true)] => toyWord0
      | [(_, false)] => toyWord1
      | [_, (_, true)] => toyWord1
      | [_, (_, false)] => toyWord0
      | _ => natToWord (st.1.length + 10)
    adaptiveTreeStep60 st (A q)

/-- Convert a `3`-bit oracle `f : Fin 3 → Bool` into a `Lang` supported on
`{toyWord0, toyWord1, toyWord2}`. -/
def langOf3Bits (f : Fin 3 → Bool) : Lang := fun w =>
  if w = toyWord0 then f ⟨0, by omega⟩
  else if w = toyWord1 then f ⟨1, by omega⟩
  else if w = toyWord2 then f ⟨2, by omega⟩
  else false

/-- **Executable `decide` Witness 2 (`witness_nonmonotone_tree_oracle_conservation_8`):**
For the genuinely adaptive non-monotonic query tree `adaptiveTreeRun60` (initial capital `60`),
the exact sum of capitals across all `2^3 = 8` oracles equals `480 = 8 * 60` (uniform average
`= 60`), every leaf capital is strictly positive (solvent), and every branch queries pairwise
distinct words. -/
theorem witness_nonmonotone_tree_oracle_conservation_8 :
    (all3BitOracles.map (fun f => (adaptiveTreeRun60 (langOf3Bits f) 3).2)).sum = 480 ∧
    (all3BitOracles.all (fun f => decide (0 < (adaptiveTreeRun60 (langOf3Bits f) 3).2))) = true ∧
    (all3BitOracles.all (fun f =>
      decide ((adaptiveTreeRun60 (langOf3Bits f) 3).1.map Prod.fst).Nodup)) = true := by
  decide

/-- Exact `2×`-scaled integer capital of `pointerPairGame 1` after `2` queries (initial capital
`2` representing `1`; doubling reaches `4`). -/
def toyPointerPairCap2 (b0 b1 : Bool) : ℤ :=
  let cap1 : ℤ := 2
  let β1 : ℤ := if b1 then 2 else -2
  cap1 + if b0 then β1 else -β1

/-- Exact `2×`-scaled integer capital after a `1`-step monotonic bet `β = 1/2` (`+1` scaled) on
coordinate `0` from initial capital `2`. -/
def toyMonotoneStepCap2 (b0 : Bool) : ℤ :=
  2 + if b0 then 1 else -1

/-- **Executable `decide` Witness 3 (`witness_pointer_pair_nonmonotone_vs_monotone`):**
In `2×`-scaled exact arithmetic (initial capital `2`), the non-monotonic pointer-pair strategy
doubles capital to `4` on both constant `2`-bit strings `(false, false)` and `(true, true)`, while
the fixed-order monotonic bet `β = 1/2` at coordinate `0` drops to `1 < 2` on `false` (conserving
sum `1 + 3 = 4 = 2 * 2`). -/
theorem witness_pointer_pair_nonmonotone_vs_monotone :
    toyPointerPairCap2 false false = 4 ∧
    toyPointerPairCap2 true true = 4 ∧
    toyMonotoneStepCap2 false = 1 ∧
    toyMonotoneStepCap2 false < 2 ∧
    toyMonotoneStepCap2 false + toyMonotoneStepCap2 true = 4 := by
  decide

/-- Exact `60×`-scaled adaptive `EXP`-diagonalizer step for `adaptiveTreeStep60`: answers `true`
iff the current wager `β < 0`, ensuring capital never increases. -/
def adaptiveTreeAdvCap60 : ℕ → History × ℤ
  | 0 => ([], 60)
  | t + 1 =>
    let st := adaptiveTreeAdvCap60 t
    let β : ℤ :=
      match st.1 with
      | [] => 12
      | [(_, true)] => 30
      | [(_, false)] => -20
      | [_, (_, true)] => -15
      | [_, (_, false)] => 24
      | _ => 0
    adaptiveTreeStep60 st (decide (β < 0))

/-- **Executable `decide` Witness 4 (`witness_exp_diagonalizer_step_nonincreasing`):**
The adaptive `EXP`-diagonalizer step drives `adaptiveTreeAdvCap60` strictly downward from initial
capital `60` (`60 → 48 → 28 → 4 ≤ 60`) and drives `toyPointerPairCap2` to `0 ≤ 2` when answering
the second bit opposite to the first. -/
theorem witness_exp_diagonalizer_step_nonincreasing :
    (adaptiveTreeAdvCap60 1).2 = 48 ∧
    (adaptiveTreeAdvCap60 2).2 = 28 ∧
    (adaptiveTreeAdvCap60 3).2 = 4 ∧
    (adaptiveTreeAdvCap60 3).2 ≤ 60 ∧
    toyPointerPairCap2 true false = 0 ∧
    toyPointerPairCap2 false true = 0 := by
  decide

/-! ## Section 5: Combined Sharpness & Witness Capstone -/

/-- **Combined BvMRSS (2000) Sharpness & Executable Witnesses Summary
(`bvmrss00_sharpness_and_witnesses`):**
Bundles all three sharpness contrasts (non-monotonic vs. monotonic advantage, repeat-query
conservation breakdown, and `EXP ⊆ P/poly` / `EXP ⊆ BPP` measure-zero obstruction) together with
all four kernel-checked `decide` witnesses. -/
theorem bvmrss00_sharpness_and_witnesses :
    (∀ k : ℕ, 1 ≤ k →
      ∃ G : BettingGame, G.Valid ∧ G.initCap = 1 ∧
        (∀ A ∈ PointerPairClass k, G.capital A 2 = 2) ∧
        (∀ d : LutzMartingale, d.val [] = 1 → ∀ t ≤ k,
          ∃ A ∈ PointerPairClass k, d.val (charPrefix A t) ≤ 1)) ∧
    (∃ G : BettingGame, 0 ≤ G.initCap ∧ ¬ G.Valid ∧
      (∀ A : Lang, G.Succeeds A) ∧
      (let U : Finset Word := {[]}
       (∑ f : {w // w ∈ U} → Bool, G.capital (extendFinsetOracle U f) 2) /
           ((2 : ℚ) ^ U.card) ≠ G.initCap)) ∧
    (((∀ L : Lang, InEXP L → PNP.ConstructiveKarpLipton.InPPoly L) →
        ¬ HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly) ∧
      ((∀ L : Lang, InEXP L → InBPP L) → ¬ HasBetMeasureZero InBPP)) ∧
    ((toyCircFamily.all (fun c => decide (toyCircGameFinalCap4 c = 8))) = true ∧
      ((all3BitOracles.map (fun f => (adaptiveTreeRun60 (langOf3Bits f) 3).2)).sum = 480) ∧
      (toyPointerPairCap2 false false = 4 ∧ toyMonotoneStepCap2 false < 2) ∧
      ((adaptiveTreeAdvCap60 3).2 = 4 ∧ (adaptiveTreeAdvCap60 3).2 ≤ 60)) := by
  obtain ⟨G, h0, _, hnv, hall, _, hbr⟩ := bvmrss00_repeat_query_breaks_conservation
  exact ⟨bvmrss00_nonmonotone_strictly_stronger_than_monotone,
    ⟨G, h0, hnv, hall, hbr⟩,
    ⟨fun h => (bvmrss00_exp_in_ppoly_blocks_zero_measure h).1,
     fun h => (bvmrss00_exp_in_bpp_blocks_zero_measure h).1⟩,
    ⟨witness_adaptive_majority_halving_4circuits.2.1,
     witness_nonmonotone_tree_oracle_conservation_8.1,
     ⟨witness_pointer_pair_nonmonotone_vs_monotone.1,
      witness_pointer_pair_nonmonotone_vs_monotone.2.2.2.1⟩,
     ⟨witness_exp_diagonalizer_step_nonincreasing.2.2.1,
      witness_exp_diagonalizer_step_nonincreasing.2.2.2.1⟩⟩⟩

end PNP.BvMRSS00
