/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LM96CookVsKarpSeparationCore

/-!
# Lutz–Mayordomo (1996) Density Lower Bounds, `P = NP` Sharpness, and Executable Witnesses

This module completes the core complexity-theoretic consequences of Jack H. Lutz and Elvira
Mayordomo, *"Cook versus Karp–Levin: Separating completeness notions if `NP` is not small"*,
*Theoretical Computer Science* **164**(1–2):141–163, 1996 (`doi:10.1016/0304-3975(95)00189-1`):

1. **Sparse Lower Span Has `p`-Measure Zero (`hasPMeasureZero_manyOne_lowerSpan_sparse`)**:
   Combining a uniform family of polynomial-time collision-betting strategies (`collStrategy e`)
   with a fixed low-density bias strategy (`biasStrategy`, betting `3/2` on `false` and `1/2` on
   `true`), we construct a single `p`-computable martingale that succeeds on every language `Y`
   that polynomial-time many-one reduces to any sparse language `S`.
   - Immediate corollary (`np_not_small_implies_no_sparse_manyOne_hard`): if `¬ HasPMeasureZero InNP`,
     then no sparse language is `≤_m^p`-hard for `NP`.
   - Quantitative density lower bound (`np_not_small_implies_manyOne_hard_superpoly_dense`): if
     `¬ HasPMeasureZero InNP`, then every `≤_m^p`-hard language `H` for `NP` has superpolynomial
     density infinitely often (`∃ d ≥ 1, ∀ N, ∃ m ≥ N, ∃ r, m ≤ (r + 1)^d ∧ 2^r ≤ 4 · |H^{≤m}|`).
2. **Sharpness Contrast (`p_eq_np_implies_measure_zero_and_cook_eq_karp`)**:
   Under `P = NP`, `HasPMeasureZero InNP` holds and every nontrivial language in `NP` is
   simultaneously `≤_m^p`-, `≤_{tt}^p`-, and `≤_T^p`-complete, demonstrating why `μ_p(NP) ≠ 0`
   (or at minimum `P ≠ NP`) is indispensable for separating Cook from Karp–Levin completeness.
3. **Executable `decide`-Checked Witnesses**:
   Four finite `decide`-verified witnesses exercising probe-disjunction recovery, exact probe-block
   martingale doubling, exact collision-betting conservation and gain on `Fin 4 → Fin 2`, and
   exact uniform `4/3` gain of the paired `AND` strategy `pairModeMult 2`.
-/

namespace PNP.LM96DensitySharpnessAndWitnessTheorem

open PNP.LM96ResourceMeasureAndMartingaleCore
open PNP.LM96CookVsKarpSeparationCore

/-! ## Section 1: Sparse Languages, Collision-Betting, and Low-Density Bias Martingales -/

/-- A language `S` is sparse if the number of strings of length `≤ m` in `S` grows at most
polynomially in `m`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ c k : Nat, ∀ m : Nat, (wordsOfLenLE m).countP S ≤ c * (m + 1) ^ k

/-- Single-step scan body for the collision-betting strategy `collStrategy e`: given an index
`e`, prefix `σ`, scan cursor `j`, and accumulator `acc`, checks whether program `e` halts
within `σ.length` steps on both `lexWord j` and `lexWord σ.length` with identical outputs. -/
def collScanStep (y : Word) : Word :=
  let e := bitsToNat (fstWord (fstWord y))
  let σ := sndWord (fstWord y)
  let j := bitsToNat (fstWord (sndWord y))
  let acc := sndWord (sndWord y)
  if isTrueHead acc then acc
  else if j < σ.length then
    let simJ := simRun (natToBits e) (lexWord j) σ.length
    let simK := simRun (natToBits e) (lexWord σ.length) σ.length
    if isTrueHead simJ && isTrueHead simK && (simJ.tail == simK.tail) then
      [true, isTrueHead (evalBinOp .nthBit σ (natToBits j))]
    else [false, false]
  else [false, false]

/-- Uniform collision-betting strategy `collStrategy e`: whenever the reduction computed by
program `e` maps `lexWord σ.length` to the same output as some earlier word `lexWord j`
(`j < σ.length`) within `σ.length` simulation steps, bets `2×` on the known bit `σ[j]` and
`0×` on its negation; otherwise plays neutrally (`1×`). -/
def collStrategy (e : Nat) : Strategy where
  mult := fun σ b =>
    let res := iterLoop collScanStep (pairWord (natToBits e) σ) σ.length [false, false]
    if isTrueHead res then
      if b == isTrueHead res.tail then ⟨2, 0⟩ else ⟨0, 0⟩
    else ⟨1, 0⟩
  fair := fun σ => by
    dsimp only
    by_cases h : isTrueHead (iterLoop collScanStep (pairWord (natToBits e) σ) σ.length [false, false]) = true
    · simp only [h, ↓reduceIte]
      cases isTrueHead (iterLoop collScanStep (pairWord (natToBits e) σ) σ.length [false, false]).tail <;>
        simp [RatCode.val]
    · simp [h, RatCode.val]; norm_num
  num_le := fun σ b => by dsimp only; split_ifs <;> decide
  den_le := fun σ b => by dsimp only; split_ifs <;> decide

private theorem collStrategy_poly :
    PolyFn (fun y => encodeRatCode
      ((collStrategy (bitsToNat (fstWord y))).mult (fstWord (sndWord y))
        (isTrueHead (sndWord (sndWord y))))) := by
  have hstepP : PolyFn collScanStep := by
    have he := PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst (PolyFn.fst PolyFn.id))
    have hσ := PolyFn.snd (PolyFn.fst PolyFn.id)
    have hj := PolyFn.fst (PolyFn.snd PolyFn.id)
    have hacc := PolyFn.snd (PolyFn.snd PolyFn.id)
    have hlt := PolyFn.binary .ltNat hj (PolyFn.lenBits hσ)
    have hsimJ := PolyFn.simProg he (PolyFn.unary .lexWordW hj) hσ
    have hsimK := PolyFn.simProg he (PolyFn.unary .lexWordW (PolyFn.lenBits hσ)) hσ
    have hhit := PolyFn.andB (PolyFn.andB hsimJ hsimK)
      (PolyFn.eqW (PolyFn.unary .tailW hsimJ) (PolyFn.unary .tailW hsimK))
    have hbitJ := PolyFn.binary .nthBit hσ hj
    have hbitJ' := PolyFn.ite hbitJ (PolyFn.const [true]) (PolyFn.const [false])
    refine (PolyFn.ite hacc hacc (PolyFn.ite hlt (PolyFn.ite hhit
      (PolyFn.cons true hbitJ') (PolyFn.const [false, false]))
      (PolyFn.const [false, false]))).congr fun y => ?_
    simp only [collScanStep, evalUnaryOp, evalBinOp, bitsToNat, Nat.zero_add, bitsToNat_natToBits,
      isTrueHead_singleton]
    by_cases hacc' : isTrueHead (sndWord (sndWord y)) = true
    · simp only [hacc', ↓reduceIte]
    · simp only [hacc', Bool.false_eq_true, ↓reduceIte]
      by_cases hlt' : bitsToNat (fstWord (sndWord y)) < (sndWord (fstWord y)).length
      · simp only [hlt', decide_true, ↓reduceIte]
        set simJ := simRun (natToBits (bitsToNat (fstWord (fstWord y))))
          (lexWord (bitsToNat (fstWord (sndWord y)))) (sndWord (fstWord y)).length
        set simK := simRun (natToBits (bitsToNat (fstWord (fstWord y))))
          (lexWord (sndWord (fstWord y)).length) (sndWord (fstWord y)).length
        by_cases hhit' : (isTrueHead simJ && isTrueHead simK && (simJ.tail == simK.tail)) = true
        · simp only [hhit', ↓reduceIte]
          split_ifs with hb
          · simp [hb]
          · simp [Bool.eq_false_iff.mpr hb]
        · simp only [hhit', Bool.false_eq_true, ↓reduceIte]
      · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
  have hloopP : PolyFn (fun p =>
      iterLoop collScanStep (pairWord (natToBits (bitsToNat (fstWord p))) (sndWord p))
        (sndWord p).length [false, false]) := by
    have hraw := PolyFn.loopNat (PolyFn.snd PolyFn.id) (PolyFn.const [false, false]) hstepP 2 0
      (fun _ _ _ _ => by
        simp only [collScanStep, fstWord_pairWord, sndWord_pairWord, Nat.pow_zero, Nat.mul_one]
        split_ifs <;> simp)
    refine (hraw.comp (PolyFn.pair (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst PolyFn.id))
      (PolyFn.snd PolyFn.id))).congr fun p => by simp [evalBinOp, bitsToNat]
  have hres := hloopP.comp (PolyFn.pair (PolyFn.fst PolyFn.id) (PolyFn.fst (PolyFn.snd PolyFn.id)))
  have hbit := PolyFn.ite (PolyFn.snd (PolyFn.snd PolyFn.id)) (PolyFn.const [true]) (PolyFn.const [false])
  have hpred := PolyFn.ite (PolyFn.unary .tailW hres) (PolyFn.const [true]) (PolyFn.const [false])
  refine (PolyFn.ite hres (PolyFn.ite (PolyFn.eqW hbit hpred) (PolyFn.const (encodeRatCode ⟨2, 0⟩))
    (PolyFn.const (encodeRatCode ⟨0, 0⟩))) (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr fun y => ?_
  simp only [collStrategy, evalUnaryOp, fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton]
  by_cases hh : isTrueHead (iterLoop collScanStep (pairWord (natToBits (bitsToNat (fstWord y)))
      (fstWord (sndWord y))) (fstWord (sndWord y)).length [false, false]) = true
  · simp only [hh, ↓reduceIte]
    cases isTrueHead (sndWord (sndWord y)) <;>
      cases isTrueHead (iterLoop collScanStep (pairWord (natToBits (bitsToNat (fstWord y)))
        (fstWord (sndWord y))) (fstWord (sndWord y)).length [false, false]).tail <;> simp
  · simp [hh]

private theorem simRun_tail_eq_of_runsIn {p : WordProg} {f : Word → Word} {c k : Nat}
    (hrun : ∀ x, RunsIn p emptyOracle [x] (c * (x.length + 1) ^ k) (f x))
    {w : Word} {b : Nat} (hhalt : isTrueHead (simRun (natToBits (encodeProg p)) w b) = true) :
    (simRun (natToBits (encodeProg p)) w b).tail = f w := by
  unfold simRun at hhalt ⊢
  rw [bitsToNat_natToBits, decodeProg_encodeProg] at hhalt ⊢
  cases h : evalProg b emptyOracle [w] p with
  | none => simp [h, isTrueHead] at hhalt
  | some pr =>
      rcases pr with ⟨res, r⟩
      rcases hrun w with ⟨rf, hrf⟩
      have h1 := evalProg_fuel_mono (fuel₂ := max b (c * (w.length + 1) ^ k)) (Nat.le_max_left _ _) h
      have h2 := evalProg_fuel_mono (fuel₂ := max b (c * (w.length + 1) ^ k)) (Nat.le_max_right _ _) hrf
      have heq := h1.symm.trans h2
      have hres : res = f w := congrArg Prod.fst (Option.some.inj heq)
      simp [hres]

private theorem simRun_eq_true_cons_of_runsIn {p : WordProg} {f : Word → Word} {c k : Nat}
    (hrun : ∀ x, RunsIn p emptyOracle [x] (c * (x.length + 1) ^ k) (f x))
    {w : Word} {b : Nat} (hb : c * (w.length + 1) ^ k ≤ b) :
    simRun (natToBits (encodeProg p)) w b = true :: f w := by
  unfold simRun
  rw [bitsToNat_natToBits, decodeProg_encodeProg]
  rcases hrun w with ⟨rf, hrf⟩
  have h2 := evalProg_fuel_mono hb hrf
  simp [h2]

private theorem collScan_sound {p : WordProg} {f : Word → Word} {c k : Nat}
    (hrun : ∀ x, RunsIn p emptyOracle [x] (c * (x.length + 1) ^ k) (f x))
    {Y S : Lang} (hred : ∀ x, Y x = S (f x)) (m : Nat) :
    ∀ t : Nat,
      (isTrueHead (iterLoop collScanStep (pairWord (natToBits (encodeProg p)) (charPrefix Y m))
          t [false, false]) = true →
        isTrueHead (iterLoop collScanStep (pairWord (natToBits (encodeProg p)) (charPrefix Y m))
          t [false, false]).tail = Y (lexWord m)) ∧
      (∀ j < t, j < m →
        isTrueHead (simRun (natToBits (encodeProg p)) (lexWord j) m) = true →
        isTrueHead (simRun (natToBits (encodeProg p)) (lexWord m) m) = true →
        f (lexWord j) = f (lexWord m) →
        isTrueHead (iterLoop collScanStep (pairWord (natToBits (encodeProg p)) (charPrefix Y m))
          t [false, false]) = true) := by
  intro t
  induction t with
  | zero =>
      refine ⟨fun h => by simp [iterLoop, isTrueHead] at h, fun _ hj => by omega⟩
  | succ t ih =>
      rcases ih with ⟨ihS, ihC⟩
      simp only [iterLoop]
      generalize iterLoop collScanStep (pairWord (natToBits (encodeProg p)) (charPrefix Y m)) t [false, false] =
        acc at ihS ihC ⊢
      simp only [collScanStep, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits, charPrefix_length]
      by_cases hacc : isTrueHead acc = true
      · simp only [hacc, ↓reduceIte]
        exact ⟨fun _ => ihS hacc, fun _ _ _ _ _ _ => trivial⟩
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
        by_cases htm : t < m
        · simp only [htm, ↓reduceIte]
          set simT := simRun (natToBits (encodeProg p)) (lexWord t) m
          set simM := simRun (natToBits (encodeProg p)) (lexWord m) m
          by_cases hcond : (isTrueHead simT && isTrueHead simM && (simT.tail == simM.tail)) = true
          · simp only [hcond, ↓reduceIte]
            have hT : isTrueHead simT = true := by
              have h1 := (Bool.and_eq_true _ _).mp hcond
              exact ((Bool.and_eq_true _ _).mp h1.1).1
            have hM : isTrueHead simM = true := by
              have h1 := (Bool.and_eq_true _ _).mp hcond
              exact ((Bool.and_eq_true _ _).mp h1.1).2
            have heq : simT.tail = simM.tail :=
              beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).2
            have hfT := simRun_tail_eq_of_runsIn hrun hT
            have hfM := simRun_tail_eq_of_runsIn hrun hM
            have hfeq : f (lexWord t) = f (lexWord m) := hfT.symm.trans (heq.trans hfM)
            have hnth : isTrueHead (evalBinOp .nthBit (charPrefix Y m) (natToBits t)) = Y (lexWord t) := by
              simp only [evalBinOp, bitsToNat_natToBits, charPrefix_getElem? Y htm]
              cases Y (lexWord t) <;> rfl
            have hYeq : Y (lexWord t) = Y (lexWord m) := by rw [hred, hred, hfeq]
            refine ⟨fun _ => ?_, fun _ _ _ _ _ _ => rfl⟩
            change isTrueHead [isTrueHead (evalBinOp .nthBit (charPrefix Y m) (natToBits t))] = Y (lexWord m)
            rw [isTrueHead_singleton, hnth, hYeq]
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun h => by simp [isTrueHead] at h, fun j hj hjm hJ hM hfeq => ?_⟩
            by_cases hjt : j < t
            · exact absurd (ihC j hjt hjm hJ hM hfeq) hacc
            · have hjeq : j = t := by omega
              subst hjeq
              have hfT := simRun_tail_eq_of_runsIn hrun hJ
              have hfM := simRun_tail_eq_of_runsIn hrun hM
              have htrue : (isTrueHead simT && isTrueHead simM && (simT.tail == simM.tail)) = true := by
                simp [simT, simM, hJ, hM, hfT, hfM, hfeq]
              exact absurd htrue hcond
        · simp only [htm, ↓reduceIte]
          refine ⟨fun h => by simp [isTrueHead] at h, fun j hj hjm hJ hM hfeq => ?_⟩
          have hjt : j < t := by omega
          exact absurd (ihC j hjt hjm hJ hM hfeq) hacc

/-- If `f` reduces `Y` to `S` (`∀ x, Y x = S (f x)`) and `f` has infinitely many collisions
(`∀ N, ∃ j k, N ≤ k ∧ j < k ∧ f (lexWord j) = f (lexWord k)`), then `collStrategy (encodeProg p)`
succeeds on `Y`. -/
theorem collStrategy_succeeds_of_inf_collisions {p : WordProg} {f : Word → Word} {c k : Nat}
    (hrun : ∀ x, RunsIn p emptyOracle [x] (c * (x.length + 1) ^ k) (f x))
    {Y S : Lang} (hred : ∀ x, Y x = S (f x))
    (hinf : ∀ N : Nat, ∃ j m : Nat, N ≤ m ∧ j < m ∧ f (lexWord j) = f (lexWord m)) :
    Succeeds (martingaleOfStrategy (collStrategy (encodeProg p))) Y := by
  have hnever : ∀ m : Nat, 1 ≤ ((collStrategy (encodeProg p)).mult (charPrefix Y m) (Y (lexWord m))).val := by
    intro m
    have hsound := (collScan_sound hrun hred m m).1
    dsimp only [collStrategy]
    rw [charPrefix_length]
    by_cases h : isTrueHead (iterLoop collScanStep (pairWord (natToBits (encodeProg p)) (charPrefix Y m))
        m [false, false]) = true
    · simp only [h, ↓reduceIte, hsound h, beq_self_eq_true, RatCode.val]
      norm_num
    · simp only [h, Bool.false_eq_true, ↓reduceIte, RatCode.val]
      norm_num
  have hpos : ∀ m : Nat, 0 < ((collStrategy (encodeProg p)).mult (charPrefix Y m) (Y (lexWord m))).val :=
    fun m => lt_of_lt_of_le (by norm_num) (hnever m)
  obtain ⟨n₀, hn₀⟩ := poly_le_two_pow_eventually (2 * c) k
  let N₀ := 2 ^ (n₀ + 1)
  refine martingaleOfStrategy_succeeds_of_step_gain (N₀ := N₀) (r := 2) (by norm_num) hpos
    (fun m _ => hnever m) ?_
  intro N
  obtain ⟨j, m, hm, hjm, hfeq⟩ := hinf (max N N₀)
  refine ⟨m, le_trans (le_max_left _ _) hm, ?_⟩
  have hmN0 : 2 ^ (n₀ + 1) ≤ m := le_trans (le_max_right _ _) hm
  have hlenM : n₀ ≤ (lexWord m).length := by
    by_contra hlt
    have hle : (lexWord m).length + 1 ≤ n₀ := by omega
    have hb := (lexIndex_bounds (lexWord m)).2
    rw [lexIndex_lexWord] at hb
    have hp : 2 ^ ((lexWord m).length + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by decide) hle
    have h2 : 2 ^ n₀ ≤ 2 ^ (n₀ + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n₀)
    omega
  have hcostM : c * ((lexWord m).length + 1) ^ k ≤ m := by
    have h1 := hn₀ (lexWord m).length hlenM
    have hb := (lexIndex_bounds (lexWord m)).1
    rw [lexIndex_lexWord] at hb
    have hpow : 1 ≤ 2 ^ (lexWord m).length := Nat.one_le_pow _ _ (by decide)
    have h2c : 2 * (c * ((lexWord m).length + 1) ^ k) ≤ 2 ^ (lexWord m).length := by
      simpa [Nat.mul_assoc] using h1
    omega
  have hlenJM : (lexWord j).length ≤ (lexWord m).length := by
    have hle : lexIndex (lexWord j) ≤ lexIndex (lexWord m) := by simp; omega
    exact length_le_of_lexIndex_le hle
  have hcostJ : c * ((lexWord j).length + 1) ^ k ≤ m := by
    have hpow : ((lexWord j).length + 1) ^ k ≤ ((lexWord m).length + 1) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    exact le_trans (Nat.mul_le_mul_left c hpow) hcostM
  have hsimJ : simRun (natToBits (encodeProg p)) (lexWord j) m = true :: f (lexWord j) :=
    simRun_eq_true_cons_of_runsIn hrun hcostJ
  have hsimM : simRun (natToBits (encodeProg p)) (lexWord m) m = true :: f (lexWord m) :=
    simRun_eq_true_cons_of_runsIn hrun hcostM
  have hhit := (collScan_sound hrun hred m m).2 j hjm hjm (by simp [hsimJ, isTrueHead])
    (by simp [hsimM, isTrueHead]) hfeq
  have hpred := (collScan_sound hrun hred m m).1 hhit
  dsimp only [collStrategy]
  rw [charPrefix_length]
  simp only [hhit, ↓reduceIte, hpred, beq_self_eq_true, RatCode.val]
  norm_num

/-- Fixed low-density bias strategy: bets `3/2` on `false` and `1/2` on `true` at every bit.
On any language whose length-`n` density is at most `1/4` for all sufficiently large `n`,
this single martingale grows by at least `(27/16)^{2^{n-2}} ≥ 27/16` across every length block. -/
def biasStrategy : Strategy where
  mult := fun _ b => if b then ⟨1, 1⟩ else ⟨3, 1⟩
  fair := fun _ => by simp [RatCode.val]; norm_num
  num_le := fun _ b => by cases b <;> decide
  den_le := fun _ b => by cases b <;> decide

/-- `martingaleOfStrategy biasStrategy` is a `p`-computable rational martingale. -/
theorem isPComputable_biasStrategy : IsPComputableMartingale (martingaleOfStrategy biasStrategy) := by
  refine isPComputable_martingaleOfStrategy biasStrategy ?_
  refine (PolyFn.ite (PolyFn.snd PolyFn.id) (PolyFn.const (encodeRatCode ⟨1, 1⟩))
    (PolyFn.const (encodeRatCode ⟨3, 1⟩))).congr fun y => ?_
  simp only [biasStrategy]
  cases isTrueHead (sndWord y) <;> rfl

/-- Number of `true` answers of `Y` on the index block `[a, a + len)`. -/
def blockCountTrue (Y : Lang) (a len : Nat) : Nat :=
  ((List.range len).map (fun i => Y (lexWord (a + i)))).countP id

private theorem blockCountTrue_le (Y : Lang) (a len : Nat) : blockCountTrue Y a len ≤ len := by
  unfold blockCountTrue
  calc ((List.range len).map (fun i => Y (lexWord (a + i)))).countP id
      ≤ ((List.range len).map (fun i => Y (lexWord (a + i)))).length := List.countP_le_length
    _ = len := by simp

private theorem biasStrategy_block_eq (Y : Lang) (a len : Nat) :
    martingaleOfStrategy biasStrategy (charPrefix Y (a + len)) =
      (3 / 2 : ℚ) ^ (len - blockCountTrue Y a len) * (1 / 2 : ℚ) ^ (blockCountTrue Y a len) *
        martingaleOfStrategy biasStrategy (charPrefix Y a) := by
  induction len with
  | zero => simp [blockCountTrue]
  | succ len ih =>
      have hpref : charPrefix Y (a + (len + 1)) = charPrefix Y (a + len) ++ [Y (lexWord (a + len))] := by
        rw [show a + (len + 1) = (a + len) + 1 by omega, charPrefix_succ]
      rw [hpref, martingaleOfStrategy_append, ih]
      have hcnt : blockCountTrue Y a (len + 1) =
          blockCountTrue Y a len + (if Y (lexWord (a + len)) then 1 else 0) := by
        simp only [blockCountTrue, List.range_succ, List.map_append, List.countP_append,
          List.map_singleton, List.countP_cons, List.countP_nil, id]
        cases Y (lexWord (a + len)) <;> simp
      have hle := blockCountTrue_le Y a len
      have hmult : (biasStrategy.mult (charPrefix Y (a + len)) (Y (lexWord (a + len)))).val =
          if Y (lexWord (a + len)) then (1 / 2 : ℚ) else (3 / 2 : ℚ) := by
        cases Y (lexWord (a + len)) <;> simp [biasStrategy, RatCode.val]
      rw [hmult, hcnt]
      cases Y (lexWord (a + len)) with
      | true =>
          have hsub : len + 1 - (blockCountTrue Y a len + 1) = len - blockCountTrue Y a len := by omega
          simp only [↓reduceIte, hsub, pow_succ]
          ring
      | false =>
          have hsub : len + 1 - blockCountTrue Y a len = (len - blockCountTrue Y a len) + 1 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hsub, pow_succ]
          ring

private theorem blockCountTrue_len_block (Y : Lang) (n : Nat) :
    blockCountTrue Y (2 ^ n - 1) (2 ^ n) = (wordsOfLen n).countP Y := by
  let L₁ : List Word := (List.range (2 ^ n)).map (fun i => lexWord (2 ^ n - 1 + i))
  have h1 : blockCountTrue Y (2 ^ n - 1) (2 ^ n) = L₁.countP Y := by
    simp only [blockCountTrue, L₁, List.countP_map]
    rfl
  rw [h1]
  have hnd₁ : L₁.Nodup := by
    refine List.Nodup.map ?_ List.nodup_range
    intro i j hij
    have hidx : 2 ^ n - 1 + i = 2 ^ n - 1 + j := by
      have := congrArg lexIndex hij
      simpa using this
    omega
  have hmem : ∀ w : Word, w ∈ L₁ ↔ w ∈ wordsOfLen n := by
    intro w
    rw [mem_wordsOfLen_iff]
    constructor
    · intro hw
      rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have hb := lexIndex_bounds (lexWord (2 ^ n - 1 + i))
      rw [lexIndex_lexWord] at hb
      have hp1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hlo : 2 ^ n ≤ 2 ^ ((lexWord (2 ^ n - 1 + i)).length + 1) - 1 + 1 := by omega
      have hhi : 2 ^ (lexWord (2 ^ n - 1 + i)).length < 2 ^ (n + 1) := by
        rw [Nat.pow_succ]; omega
      have hlt1 : (lexWord (2 ^ n - 1 + i)).length < n + 1 :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp hhi
      have hlt2 : n < (lexWord (2 ^ n - 1 + i)).length + 1 :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
      omega
    · intro hw
      have hb := lexIndex_bounds w
      rw [hw] at hb
      have hp1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      refine List.mem_map.mpr ⟨lexIndex w - (2 ^ n - 1), List.mem_range.mpr (by omega), ?_⟩
      have hsum : 2 ^ n - 1 + (lexIndex w - (2 ^ n - 1)) = lexIndex w := by omega
      rw [hsum, lexWord_lexIndex]
  exact ((List.perm_ext_iff_of_nodup hnd₁ (wordsOfLen_nodup n)).mpr hmem).countP_eq Y

/-- If a language `Y` has density at most `1/4` on every sufficiently large length slice
(`∃ n₀, ∀ n ≥ n₀, 4 · |Y^{=n}| ≤ 2^n`), then `biasStrategy` succeeds on `Y`. -/
theorem biasStrategy_succeeds_of_small_density {Y : Lang}
    (hdens : ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → 4 * (wordsOfLen n).countP Y ≤ 2 ^ n) :
    Succeeds (martingaleOfStrategy biasStrategy) Y := by
  obtain ⟨n₀, hn₀⟩ := hdens
  let b₀ := max n₀ 2
  have hpos : 0 < martingaleOfStrategy biasStrategy (charPrefix Y (2 ^ b₀ - 1)) := by
    refine martingaleOfStrategy_pos_of_pos (fun _ => ?_) (2 ^ b₀ - 1)
    cases Y (lexWord _) <;> simp [biasStrategy, RatCode.val]
  refine succeeds_of_ratio_seq (fun k => 2 ^ (b₀ + k) - 1) (r := (27 / 16 : ℚ))
    (by norm_num) hpos ?_
  intro k
  let n := b₀ + k
  have hn2 : 2 ≤ n := le_trans (le_max_right n₀ 2) (Nat.le_add_right b₀ k)
  have hnn0 : n₀ ≤ n := le_trans (le_max_left n₀ 2) (Nat.le_add_right b₀ k)
  have hp1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hstepIdx : 2 ^ (b₀ + (k + 1)) - 1 = (2 ^ n - 1) + 2 ^ n := by
    have : 2 ^ (b₀ + (k + 1)) = 2 ^ n + 2 ^ n := by
      rw [show b₀ + (k + 1) = n + 1 by omega, Nat.pow_succ]; omega
    omega
  rw [hstepIdx, biasStrategy_block_eq, blockCountTrue_len_block]
  let m := 2 ^ (n - 2)
  have hm_pos : 1 ≤ m := Nat.one_le_pow (n - 2) 2 (by decide)
  have h2n : 2 ^ n = 4 * m := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_add]
    simp [m]; omega
  set t := (wordsOfLen n).countP Y
  have htm : t ≤ m := by
    have := hn₀ n hnn0
    omega
  have hsub : 2 ^ n - t = 3 * m + (m - t) := by omega
  have hratio : (27 / 16 : ℚ) ≤ (3 / 2 : ℚ) ^ (2 ^ n - t) * (1 / 2 : ℚ) ^ t := by
    rw [hsub, pow_add]
    have hle1 : (1 / 2 : ℚ) ^ (m - t) ≤ (3 / 2 : ℚ) ^ (m - t) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (m - t)
    have hnonneg1 : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (3 * m) := by positivity
    have hnonneg2 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ t := by positivity
    have hstep1 : (3 / 2 : ℚ) ^ (3 * m) * (1 / 2 : ℚ) ^ (m - t) * (1 / 2 : ℚ) ^ t ≤
        (3 / 2 : ℚ) ^ (3 * m) * (3 / 2 : ℚ) ^ (m - t) * (1 / 2 : ℚ) ^ t := by
      have := mul_le_mul_of_nonneg_left hle1 hnonneg1
      exact mul_le_mul_of_nonneg_right this hnonneg2
    have hcomb : (3 / 2 : ℚ) ^ (3 * m) * (1 / 2 : ℚ) ^ (m - t) * (1 / 2 : ℚ) ^ t =
        (27 / 16 : ℚ) ^ m := by
      rw [mul_assoc, ← pow_add, show m - t + t = m by omega, pow_mul, ← mul_pow]
      norm_num
    have hpowge : (27 / 16 : ℚ) ≤ (27 / 16 : ℚ) ^ m := by
      have := pow_le_pow_right₀ (a := (27 / 16 : ℚ)) (by norm_num) hm_pos
      simpa using this
    linarith
  have hdnonneg : 0 ≤ martingaleOfStrategy biasStrategy (charPrefix Y (2 ^ n - 1)) := by
    unfold martingaleOfStrategy; exact RatCode.val_nonneg _
  exact mul_le_mul_of_nonneg_right hratio hdnonneg

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, hndt⟩
      have ha₂ : a ∈ l₂ := hsub a (by simp)
      have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h => ha (by subst h; exact hx))).mpr (hsub x (by simp [hx]))
      have hle := ih hndt hsub'
      have her : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha₂
      have hpos : 1 ≤ l₂.length := List.length_pos_of_mem ha₂
      simp only [List.length_cons]
      omega

private theorem countP_wordsOfLen_le_of_inj {Y S : Lang} {f : Word → Word} {n M : Nat}
    (hred : ∀ w, Y w = S (f w))
    (hbound : ∀ w, w.length = n → (f w).length ≤ M)
    (hinj : ∀ u v, u.length = n → v.length = n → f u = f v → u = v) :
    (wordsOfLen n).countP Y ≤ (wordsOfLenLE M).countP S := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hmapLen : (((wordsOfLen n).filter Y).map f).length = ((wordsOfLen n).filter Y).length :=
    List.length_map _
  rw [← hmapLen]
  refine nodup_length_le_of_subset ?_ ?_
  · refine List.Nodup.map_on ?_ ((wordsOfLen_nodup n).filter Y)
    intro u hu v hv hfeq
    have huL := (mem_wordsOfLen_iff n u).mp (List.mem_filter.mp hu).1
    have hvL := (mem_wordsOfLen_iff n v).mp (List.mem_filter.mp hv).1
    exact hinj u v huL hvL hfeq
  · intro y hy
    rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
    rcases List.mem_filter.mp hu with ⟨huW, huY⟩
    have huL := (mem_wordsOfLen_iff n u).mp huW
    refine List.mem_filter.mpr ⟨(mem_wordsOfLenLE_iff M (f u)).mpr (hbound u huL), ?_⟩
    rw [← hred u]; exact huY

/-- **Uniform `p`-Measure Zero of the Sparse Many-One Lower Span**:
The entire class of languages that polynomial-time many-one reduce to some sparse language
has `p`-measure zero. -/
theorem hasPMeasureZero_manyOne_lowerSpan_sparse :
    HasPMeasureZero (fun Y : Lang => ∃ S : Lang, IsSparse S ∧ PolyManyOneRed Y S) := by
  have hcoll : HasPMeasureZero (fun Y => ∃ e : Nat,
      Succeeds (martingaleOfStrategy (collStrategy e)) Y) := by
    refine hasPMeasureZero_pUnion (r := fun e => strategyRatCode (collStrategy e))
      (fun e => isMartingale_martingaleOfStrategy (collStrategy e)) ?_
    exact PolyFn.strategyFamily collStrategy collStrategy_poly
  have hbias : HasPMeasureZero (fun Y => Succeeds (martingaleOfStrategy biasStrategy) Y) :=
    ⟨martingaleOfStrategy biasStrategy, isPComputable_biasStrategy, fun _ h => h⟩
  refine hasPMeasureZero_subset ?_ (hasPMeasureZero_union hcoll hbias)
  intro Y ⟨S, ⟨cs, ks, hsparse⟩, ⟨f, hf, hred⟩⟩
  obtain ⟨lf, klf, hlenf⟩ := hf.length_bound
  rcases hf with ⟨p, cf, kf, _, _, hrun⟩
  by_cases hinf : ∀ N : Nat, ∃ j m : Nat, N ≤ m ∧ j < m ∧ f (lexWord j) = f (lexWord m)
  · left
    exact ⟨encodeProg p, collStrategy_succeeds_of_inf_collisions hrun hred hinf⟩
  · right
    push Not at hinf
    rcases hinf with ⟨N₁, hN₁⟩
    refine biasStrategy_succeeds_of_small_density ?_
    have hpolyCount : ∃ C K : Nat, ∀ n : Nat,
        N₁ + 1 ≤ n → 4 * (wordsOfLen n).countP Y ≤ C * (n + 1) ^ K := by
      refine ⟨4 * cs * (lf + 1) ^ ks, klf * ks, fun n hn => ?_⟩
      have hinj : ∀ u v : Word, u.length = n → v.length = n → f u = f v → u = v := by
        intro u v hu hv hfeq
        by_contra hne
        have hidxNe : lexIndex u ≠ lexIndex v := fun h => hne (lexIndex_injective h)
        have hpow : N₁ < 2 ^ n := lt_of_lt_of_le (by omega) (le_of_lt Nat.lt_two_pow_self)
        have huB := (lexIndex_bounds u).1
        have hvB := (lexIndex_bounds v).1
        rw [hu] at huB; rw [hv] at hvB
        rcases lt_or_gt_of_ne hidxNe with hlt | hgt
        · exact hN₁ (lexIndex u) (lexIndex v) (by omega) hlt (by simpa using hfeq)
        · exact hN₁ (lexIndex v) (lexIndex u) (by omega) hgt (by simpa using hfeq.symm)
      have hcnt := countP_wordsOfLen_le_of_inj (M := lf * (n + 1) ^ klf) hred
        (fun w hw => by rw [← hw]; exact hlenf w) hinj
      have hsp := hsparse (lf * (n + 1) ^ klf)
      have hbase : lf * (n + 1) ^ klf + 1 ≤ (lf + 1) * (n + 1) ^ klf := by
        have h1 : 1 ≤ (n + 1) ^ klf := Nat.one_le_pow _ _ (Nat.succ_pos n)
        nlinarith
      have hpow1 : (lf * (n + 1) ^ klf + 1) ^ ks ≤ ((lf + 1) * (n + 1) ^ klf) ^ ks :=
        Nat.pow_le_pow_left hbase ks
      have hpow2 : ((lf + 1) * (n + 1) ^ klf) ^ ks = (lf + 1) ^ ks * (n + 1) ^ (klf * ks) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      calc 4 * (wordsOfLen n).countP Y
          ≤ 4 * (wordsOfLenLE (lf * (n + 1) ^ klf)).countP S := Nat.mul_le_mul_left 4 hcnt
        _ ≤ 4 * (cs * (lf * (n + 1) ^ klf + 1) ^ ks) := Nat.mul_le_mul_left 4 hsp
        _ ≤ 4 * (cs * ((lf + 1) ^ ks * (n + 1) ^ (klf * ks))) := by
            rw [← hpow2]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left cs hpow1)
        _ = 4 * cs * (lf + 1) ^ ks * (n + 1) ^ (klf * ks) := by ring
    obtain ⟨C, K, hCK⟩ := hpolyCount
    obtain ⟨n₂, hn₂⟩ := poly_le_two_pow_eventually C K
    exact ⟨max (N₁ + 1) n₂, fun n hn =>
      le_trans (hCK n (le_trans (le_max_left _ _) hn)) (hn₂ n (le_trans (le_max_right _ _) hn))⟩

/-- **Corollary (No Sparse `≤_m^p`-Hard Sets for `NP` if `μ_p(NP) ≠ 0`)**:
If `NP` does not have `p`-measure zero, then no sparse language can be `≤_m^p`-hard for `NP`. -/
theorem np_not_small_implies_no_sparse_manyOne_hard (hNP : ¬ HasPMeasureZero InNP) :
    ∀ S : Lang, IsSparse S → ¬ IsNPManyOneHard S := by
  intro S hS hHard
  apply hNP
  exact hasPMeasureZero_subset (fun Y hY => ⟨S, hS, hHard Y hY⟩)
    hasPMeasureZero_manyOne_lowerSpan_sparse

/-- **Quantitative Density Lower Bound for `≤_m^p`-Hard Sets for `NP`**:
If `¬ HasPMeasureZero InNP`, then every `≤_m^p`-hard language `H` for `NP` has superpolynomial
(exponential in `m^{1/d}`) density infinitely often: there exists `d ≥ 1` such that for every
`N`, there exist `m ≥ N` and `r` with `m ≤ (r + 1) ^ d` and `2 ^ r ≤ 4 · |H^{≤m}|`. -/
theorem np_not_small_implies_manyOne_hard_superpoly_dense (hNP : ¬ HasPMeasureZero InNP)
    {H : Lang} (hHard : IsNPManyOneHard H) :
    ∃ d : Nat, 1 ≤ d ∧ ∀ N : Nat, ∃ m r : Nat,
      N ≤ m ∧ m ≤ (r + 1) ^ d ∧ 2 ^ r ≤ 4 * (wordsOfLenLE m).countP H := by
  have hcoll : HasPMeasureZero (fun Y => ∃ e : Nat,
      Succeeds (martingaleOfStrategy (collStrategy e)) Y) := by
    refine hasPMeasureZero_pUnion (r := fun e => strategyRatCode (collStrategy e))
      (fun e => isMartingale_martingaleOfStrategy (collStrategy e)) ?_
    exact PolyFn.strategyFamily collStrategy collStrategy_poly
  have hbias : HasPMeasureZero (fun Y => Succeeds (martingaleOfStrategy biasStrategy) Y) :=
    ⟨martingaleOfStrategy biasStrategy, isPComputable_biasStrategy, fun _ h => h⟩
  have hU := hasPMeasureZero_union hcoll hbias
  have hexY : ∃ Y : Lang, InNP Y ∧
      ¬ (∃ e : Nat, Succeeds (martingaleOfStrategy (collStrategy e)) Y) ∧
      ¬ Succeeds (martingaleOfStrategy biasStrategy) Y := by
    by_contra hall
    apply hNP
    refine hasPMeasureZero_subset (fun Y hY => ?_) hU
    by_contra hnot
    exact hall ⟨Y, hY, fun h1 => hnot (Or.inl h1), fun h2 => hnot (Or.inr h2)⟩
  rcases hexY with ⟨Y, hYNP, hnoColl, hnoBias⟩
  obtain ⟨f, hf, hred⟩ := hHard Y hYNP
  obtain ⟨lf, klf, hlenf⟩ := hf.length_bound
  rcases hf with ⟨p, cf, kf, _, _, hrun⟩
  have hfinColl : ∃ N₁ : Nat, ∀ j m : Nat, N₁ ≤ m → j < m → f (lexWord j) ≠ f (lexWord m) := by
    by_contra hinf
    push Not at hinf
    exact hnoColl ⟨encodeProg p, collStrategy_succeeds_of_inf_collisions hrun hred hinf⟩
  rcases hfinColl with ⟨N₁, hN₁⟩
  have hdenseInf : ∀ N : Nat, ∃ r : Nat, N ≤ r ∧ 2 ^ r < 4 * (wordsOfLen r).countP Y := by
    by_contra hsmall
    push Not at hsmall
    exact hnoBias (biasStrategy_succeeds_of_small_density hsmall)
  refine ⟨klf + lf + 1, by omega, fun N => ?_⟩
  obtain ⟨r, hr, hdensR⟩ := hdenseInf (max (N₁ + 1) (N + 1))
  have hrN1 : N₁ + 1 ≤ r := le_trans (le_max_left _ _) hr
  have hrN : N + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hinj : ∀ u v : Word, u.length = r → v.length = r → f u = f v → u = v := by
    intro u v hu hv hfeq
    by_contra hne
    have hidxNe : lexIndex u ≠ lexIndex v := fun h => hne (lexIndex_injective h)
    have hpow : N₁ < 2 ^ r := lt_of_lt_of_le (by omega) (le_of_lt Nat.lt_two_pow_self)
    have huB := (lexIndex_bounds u).1
    have hvB := (lexIndex_bounds v).1
    rw [hu] at huB; rw [hv] at hvB
    rcases lt_or_gt_of_ne hidxNe with hlt | hgt
    · exact hN₁ (lexIndex u) (lexIndex v) (by omega) hlt (by simpa using hfeq)
    · exact hN₁ (lexIndex v) (lexIndex u) (by omega) hgt (by simpa using hfeq.symm)
  let m := max N (lf * (r + 1) ^ klf)
  have hmN : N ≤ m := le_max_left _ _
  have hmBound : m ≤ (r + 1) ^ (klf + lf + 1) := by
    have h1 : N ≤ (r + 1) ^ (klf + lf + 1) := by
      have hge1 : r + 1 ≤ (r + 1) ^ (klf + lf + 1) :=
        Nat.le_self_pow (by omega) (r + 1)
      omega
    have h2 : lf * (r + 1) ^ klf ≤ (r + 1) ^ (klf + lf + 1) := by
      have hlf : lf ≤ (r + 1) ^ (lf + 1) := by
        have h2le : 2 ≤ r + 1 := by omega
        have hpow2 : lf < 2 ^ lf := Nat.lt_two_pow_self
        have hpowR : 2 ^ lf ≤ (r + 1) ^ lf := Nat.pow_le_pow_left h2le lf
        have hstep : (r + 1) ^ lf ≤ (r + 1) ^ (lf + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ lf)
        omega
      calc lf * (r + 1) ^ klf
          ≤ (r + 1) ^ (lf + 1) * (r + 1) ^ klf := Nat.mul_le_mul_right _ hlf
        _ = (r + 1) ^ (klf + lf + 1) := by rw [← Nat.pow_add]; congr 1; omega
    exact max_le h1 h2
  have hcnt := countP_wordsOfLen_le_of_inj (M := m) hred
    (fun w hw => le_trans (by rw [← hw]; exact hlenf w) (le_max_right N _)) hinj
  exact ⟨m, r, hmN, hmBound, by omega⟩

/-! ## Section 2: Sharpness Contrast (`P = NP` Collapse) -/

/-- **Sharpness Contrast (`P = NP` Collapse)**:
If `P = NP` (`∀ L, InNP L → InP L`), then `NP` has `p`-measure zero AND every nontrivial
language `H ∈ InNP` is simultaneously `≤_m^p`-complete, `≤_{tt}^p`-complete, and
`≤_T^p`-complete — so Cook and Karp–Levin completeness coincide on `NP`. -/
theorem p_eq_np_implies_measure_zero_and_cook_eq_karp
    (hEq : ∀ L : Lang, InNP L → InP L) :
    HasPMeasureZero InNP ∧
      ∀ H : Lang, InNP H → (∃ w₁ : Word, H w₁ = true) → (∃ w₀ : Word, H w₀ = false) →
        IsNPManyOneComplete H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H := by
  refine ⟨hasPMeasureZero_subset hEq hasPMeasureZero_inP, ?_⟩
  intro H hH ⟨w₁, hw₁⟩ ⟨w₀, hw₀⟩
  have hm : IsNPManyOneComplete H := by
    refine ⟨hH, fun L hL => ?_⟩
    rcases hEq L hL with ⟨f, hf, hfeq⟩
    refine ⟨fun x => if isTrueHead (f x) then w₁ else w₀,
      PolyFn.ite hf (PolyFn.const w₁) (PolyFn.const w₀), fun x => ?_⟩
    dsimp only
    rw [← hfeq x]
    cases L x <;> simp [hw₁, hw₀]
  exact ⟨hm, hm.toTT, hm.toTT.toCook⟩

/-! ## Section 3: Executable `decide`-Checked Witnesses -/

/-- Concrete finite oracle language `X` for the probe-disjunction recovery witness:
contains `probeStr [true] 1` and excludes `probeStr [true] 0` and `probeStr [false] 0`. -/
def witnessX (w : Word) : Bool := w == probeStr [true] 1

/-- Concrete finite target language `S` for the probe-disjunction recovery witness:
accepts `[true]` and rejects `[false]`. -/
def witnessS (w : Word) : Bool := w == [true]

/-- **Witness 1 (`decide`)**: Concrete probe-disjunction recovery on `lmSet witnessX witnessS`:
on the avoided probe `i = 0`, `lmSet` recovers `witnessS [true] = true` and `witnessS [false] = false`,
whereas on the occupied probe `i = 1`, `lmSet` masks `witnessS` with `true`. -/
theorem witness_probe_disjunction_recovery :
    witnessX (probeStr [true] 0) = false ∧
    lmSet witnessX witnessS (true :: probeStr [true] 0) = witnessS [true] ∧
    lmSet witnessX witnessS (true :: probeStr [true] 1) = true ∧
    witnessX (probeStr [false] 0) = false ∧
    lmSet witnessX witnessS (true :: probeStr [false] 0) = witnessS [false] := by
  decide

/-- Explicit 3-step all-`true` probe-block martingale `probeBlock3`: starts at `1`, doubles on
each `true` bit (`1 → 2 → 4 → 8`), and drops to `0` on any `false` bit. -/
def probeBlock3 : Word → Nat
  | [] => 1
  | true :: rest => 2 * probeBlock3 rest
  | false :: _ => 0

/-- **Witness 2 (`decide`)**: Exact probe-block martingale doubling `1 → 2 → 4 → 8` and exact
mass conservation `∑_{|w|=3} probeBlock3 w = 8 = 2^3`. -/
theorem witness_probe_block_martingale_doubling :
    probeBlock3 [] = 1 ∧
    probeBlock3 [true] = 2 ∧
    probeBlock3 [true, true] = 4 ∧
    probeBlock3 [true, true, true] = 8 ∧
    ((wordsOfLen 3).map probeBlock3).sum = 8 := by
  decide

/-- Concrete 2-to-1 colliding map `Fin 4 → Fin 2` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 1`). -/
def f42 (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Explicit collision-betting martingale on 4-bit prefixes for `f42`: plays neutrally on bits
`0, 1`, bets `2×` on bit `0` at index `2`, and bets `2×` on bit `1` at index `3`. -/
def collMart42 : Word → Nat
  | [b₀, b₁, b₂, b₃] => (if b₂ == b₀ then 2 else 0) * (if b₃ == b₁ then 2 else 0)
  | _ => 1

/-- **Witness 3 (`decide`)**: Exact conservation `∑_{|w|=4} collMart42 w = 16 = 2^4` and exact
`4×` capital gain on every consistent `f42`-pullback `S ∘ f42` across all four `S : Fin 2 → Bool`. -/
theorem witness_collision_betting_fin4_fin2 :
    ((wordsOfLen 4).map collMart42).sum = 16 ∧
    (∀ s₀ s₁ : Bool,
      let S : Fin 2 → Bool := fun j => if j.val == 0 then s₀ else s₁
      collMart42 [S (f42 0), S (f42 1), S (f42 2), S (f42 3)] = 4) := by
  decide

/-- Exact cross-multiplied rational equality test on `RatCode` values. -/
def ratCodeEq (r₁ r₂ : RatCode) : Bool :=
  r₁.num * (r₂.denPred + 1) == r₂.num * (r₁.denPred + 1)

/-- `ratCodeEq r₁ r₂ = true` iff `r₁.val = r₂.val` in `ℚ`. -/
theorem ratCodeEq_iff (r₁ r₂ : RatCode) : ratCodeEq r₁ r₂ = true ↔ r₁.val = r₂.val := by
  unfold ratCodeEq RatCode.val
  have h1 : ((r₁.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have h2 : ((r₂.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  rw [beq_iff_eq, div_eq_div_iff h1 h2]
  exact_mod_cast Iff.rfl

/-- **Witness 4 (`decide`)**: Exact conservation (`= 2`) and uniform `4/3` (`⟨4, 2⟩`) gain of
`pairModeMult 2` (the paired `AND`-false refutation mode used in `LM96CookVsKarpSeparationCore`)
on all three non-`(true, true)` bit pairs `(false, false)`, `(false, true)`, and `(true, false)`. -/
theorem witness_paired_and_multiplier_uniform_gain :
    ratCodeEq (addRatCode (pairModeMult 2 false false false) (pairModeMult 2 false false true)) ⟨2, 0⟩ = true ∧
    ratCodeEq (addRatCode (pairModeMult 2 true false false) (pairModeMult 2 true false true)) ⟨2, 0⟩ = true ∧
    ratCodeEq (addRatCode (pairModeMult 2 true true false) (pairModeMult 2 true true true)) ⟨2, 0⟩ = true ∧
    ratCodeEq (mulRatCode (pairModeMult 2 false false false) (pairModeMult 2 true false false)) ⟨4, 2⟩ = true ∧
    ratCodeEq (mulRatCode (pairModeMult 2 false false false) (pairModeMult 2 true false true)) ⟨4, 2⟩ = true ∧
    ratCodeEq (mulRatCode (pairModeMult 2 false false true) (pairModeMult 2 true true false)) ⟨4, 2⟩ = true ∧
    ratCodeEq (mulRatCode (pairModeMult 2 false false true) (pairModeMult 2 true true true)) ⟨0, 0⟩ = true := by
  decide

end PNP.LM96DensitySharpnessAndWitnessTheorem
