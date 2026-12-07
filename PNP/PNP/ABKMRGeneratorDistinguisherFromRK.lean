/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KolmogorovRandomStringsCore
import PNP.HardnessVsRandomnessNW
import PNP.EasyWitnessWilliamsBridge
import PNP.ParallelKtAndWeakProofBarrier
import PNP.YaoXORAndImpagliazzoHardcore

/-!
# ABKMR `R_K`-Distinguisher Engine, Oracle NW Reconstruction, and Hard Truth-Table Certification

This module mechanizes the core pseudorandom-generator distinguisher and hardness-certification
engine of Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, and Detlef
Ronneburger, *"Power from Random Strings"*, *SIAM Journal on Computing* **35**(6):1467–1493 (2006),
`doi:10.1137/050628994`, connecting `PNP.KolmogorovRandomStringsCore` to
`PNP.HardnessVsRandomnessNW`, `PNP.YaoXORAndImpagliazzoHardcore`, `PNP.EasyWitnessWilliamsBridge`,
and `PNP.ParallelKtAndWeakProofBarrier`.

## Main Contents

1. **Stretching Generator Avoidance (`Section 1`):**
   - Any fixed `BinaryMachine.Program` generator `G` stretching `d`-bit seeds to `m`-bit outputs
     with `m > d + |encodeBM G| + 2 * bitWidth d + c + 2` produces zero outputs in `R_{K, c}`
     (`bm_generator_avoids_RK`), and similarly for `R_{K, half}` (`bm_generator_avoids_RK_half`),
     polynomial-time generators against `R_{Kt, c}` (`bm_poly_generator_avoids_RKt`), and
     space-bounded bit-generators against `R_{KS, c}` (`bit_space_generator_avoids_RKS`).
2. **Exact `≥ 1/2`-Advantage Distinguishing (`Section 2`):**
   - Combining zero hits on the generator range with the `> 1/2` counting density of `R_{K, 1}`,
     `R_{Kt, 1}`, `R_{KS, 1}`, and `R_{K, half}` proves unconditional `DistinguishesWithInvAdv`
     advantage `≥ 1/2` (`rk1_distinguishes_zero_hit_generator`,
     `rkt1_distinguishes_zero_hit_generator`, `rks1_distinguishes_zero_hit_generator`,
     `rkHalf_distinguishes_zero_hit_generator`, `bm_stretching_generator_distinguished_by_rk1`,
     `bm_poly_stretching_generator_distinguished_by_rkt1`).
3. **ABKMR 1-Query `R_K`-Oracle Nisan–Wigderson Reconstruction (`Section 3`):**
   - Applying Yao's hybrid (`HardnessVsRandomnessNW.distinguisher_to_nextBit_predictor`) directly
     to the `R_{K, 1}` / `R_{Kt, 1}` / `R_{KS, 1}` oracle predicate yields an explicit `1`-query
     oracle predictor (`OracleNWPredictor`) whose prefix inputs depend on at most `a` coordinates
     of `x` (hence `≤ m * 2 ^ a` precomputed advice bits) and computes `f` on at least
     `1/2 + 1 / (2 * m)` of `{0,1}^ℓ` (`abkmr_nw_oracle_nextBit_reconstruction`,
     `abkmr_nw_rk1_oracle_reconstruction`, `abkmr_nw_rkt1_oracle_reconstruction`).
4. **Elementary Integer Binomial Concentration & Average-Case Hardness of Random Strings
   (`Section 4`):**
   - Pure integer Bernoulli inequalities (`nat_bernoulli_sub`, `nat_bernoulli_add`) and
     binomial-weighted Hamming-ball counting (`hammingBall_card_mul_le`,
     `hammingBall_one_sixteenth_card_le`, `hammingBall_bias_card_le`) bound the number of
     `N`-bit truth tables close to any fixed circuit without real analysis or logarithms of reals.
   - Connects directly to `IsMildlyHardB2`, `YaoXORAndImpagliazzoHardcore.yao_xor_lemma`,
     `IsAvgCaseHardB2`, `ParallelKtAndWeakProofBarrier.OneSidedKPGapApproximator`, and
     `HardnessVsRandomnessNW.nw_hardness_derandomizes_circuit_bpp`:
     - `rk_c_hits_every_dense_set`: `R_{K, k}` hits every subset of `{0,1}^n` of cardinality
       `≥ 2 ^ (n - k)` (so `R_{K, 1}` hits every `≥ 1/2`-dense set).
     - `rk_half_certifies_mild_hardness`, `rk_certifies_avgCase_hardness`,
       `rkt_certifies_avgCase_hardness`: certified random strings yield hard truth tables for
       `B2Circuit`s and `oracleCircuitClass`.
     - `rk_certified_table_derandomizes_promiseBPP` and
       `rk_half_certified_table_derandomizes_promiseBPP_via_xor`: any `R_K`-, `R_{Kt}`-, or
       `R_{K, half}`-certified truth table deterministically simulates every size-`s`
       `IsPromiseBPPCircuit` via `derandBPP`.

**Scope boundary.** Generator avoidance, `1/2`-advantage distinguishing, `1`-query oracle NW
reconstruction, integer Hamming-ball cardinality bounds, dense hitting sets, and NW/`yao_xor_lemma`
`PromiseBPP` derandomization are proved unconditionally. The bridge from Hamming-ball cardinality
to `InRK_c` / `InRK_half` / `InRKt_c` is parameterized cleanly by an explicit `HammingBallDecoder`
(or `CircuitEvalDecoder`) specifying the fixed `BinaryMachine.Program` overhead `c_dec`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABKMRGeneratorDistinguisherFromRK

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.UniversalMachineNKt (Word UnivProg encodeUnivProg univRun runBMOutput encodeBM bitWidth
  bitWidth_mono HasBMKtBound bm_generator_logarithmic_kt_bound)
open PNP.KolmogorovRandomStringsCore
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.HardnessVsRandomnessNW (IsNWDesign nwGen acceptCount genAcceptCount distinguishGap
  DistinguishesWithInvAdv FoolsB2Circuits agreeCount IsAvgCaseHardB2 nextBitPred
  distinguisher_to_nextBit_predictor nw_average_case_hardness_implies_prg
  IsPromiseBPPCircuit derandBPP prg_derandomizes_circuit_bpp nw_hardness_derandomizes_circuit_bpp
  acceptCount_eq_wordsOfLen_filter finVecToWord wordToFinVec finVecToWord_length
  allFinVecs allFinVecs_length allFinVecs_nodup mem_allFinVecs evalB2Fin
  mergeSeed restrictBit restrictBit_mergeSeed overlapVarIndices
  filter_length_involution)
open PNP.ImpagliazzoHardcoreCore (vecToWord vecToWord_length evalB2Vec allVecs allVecs_length
  allVecs_nodup mem_allVecs countVecs allTuples allTuples_length allTuples_nodup mem_allTuples
  countTuples concatVecs IsMildlyHardB2 majorityCircuitSizeBound impagliazzoRounds)
open PNP.YaoXORAndImpagliazzoHardcore (xorFold yao_xor_lemma)
open PNP.ParallelKtAndWeakProofBarrier (ParallelCircuitClass HasSmallKP HasSmallKPAt
  OneSidedKPGapApproximator oracleCircuitClass)
open PNP.NaturalProofsBarrier (TruthTableProperty LargeDensity)

/-! ## Section 1: Stretching Generators Avoid `R_K`, `R_{K, half}`, `R_{Kt}`, and `R_{KS}` -/

/-- Exact stretch threshold for a `BinaryMachine.Program` generator `G` against `R_{K, c}` on
seeds of length `d`. -/
def rkStretchBound (G : BinaryMachine.Program) (d c : Nat) : Nat :=
  (encodeBM G).length + 2 * bitWidth d + d + c + 2

/-- **Unbounded `R_K` Stretching-Generator Avoidance (`bm_generator_avoids_RK`):**
Any `BinaryMachine.Program` generator `G` mapping a `d`-bit seed `s` to a word `y` of length
strictly exceeding `rkStretchBound G d c` outputs a string outside `R_{K, c}` (regardless of its
runtime `t`). -/
theorem bm_generator_avoids_RK (G : BinaryMachine.Program) (d c t : Nat) {s y : Word}
    (hs : s.length = d) (hgen : runBMOutput G s t = some y)
    (hstretch : rkStretchBound G d c < y.length) :
    ¬ InRK_c c y := by
  intro hrk
  have hle := hrk (.raw G s) t (by simpa [univRun] using hgen)
  have henc : (encodeUnivProg (.raw G s)).length =
      (encodeBM G).length + 2 * bitWidth d + d + 2 := by
    simp only [encodeUnivProg, List.length_cons, List.length_append,
      UniversalMachineNKt.encodeNatPF_length, hs]
    omega
  dsimp only [rkStretchBound] at hstretch
  omega

/-- **Half-Random `R_{K, half}` Stretching-Generator Avoidance (`bm_generator_avoids_RK_half`):**
If `2 * (|encodeBM G| + 2 * bitWidth d + d + 2) < |y|`, then `G(s) ∉ R_{K, half}`. -/
theorem bm_generator_avoids_RK_half (G : BinaryMachine.Program) (d t : Nat) {s y : Word}
    (hs : s.length = d) (hgen : runBMOutput G s t = some y)
    (hstretch : 2 * ((encodeBM G).length + 2 * bitWidth d + d + 2) < y.length) :
    ¬ InRK_half y := by
  intro hrk
  have hle := hrk (.raw G s) t (by simpa [univRun] using hgen)
  have henc : (encodeUnivProg (.raw G s)).length =
      (encodeBM G).length + 2 * bitWidth d + d + 2 := by
    simp only [encodeUnivProg, List.length_cons, List.length_append,
      UniversalMachineNKt.encodeNatPF_length, hs]
    omega
  omega

/-- Exact stretch threshold for a polynomial-time `BinaryMachine.Program` generator `G` running in
`ct * (d + 2) ^ kt` steps against `R_{Kt, c}`. -/
def rktPolyStretchBound (G : BinaryMachine.Program) (ct kt d c : Nat) : Nat :=
  d + (encodeBM G).length + (kt + 2) * Nat.log2 (d + 2) + Nat.log2 (ct + 1) + kt + c + 6

/-- **Polynomial-Time `R_{Kt}` Stretching-Generator Avoidance (`bm_poly_generator_avoids_RKt`):**
Any polynomial-time `BinaryMachine.Program` generator `G` mapping a `d`-bit seed `s` to an output
`y` of length `> rktPolyStretchBound G ct kt d c` in `ct * (d + 2) ^ kt` steps outputs zero
strings in `R_{Kt, c}`. -/
theorem bm_poly_generator_avoids_RKt (G : BinaryMachine.Program) (ct kt d c : Nat) {s y : Word}
    (hs : s.length = d) (hgen : runBMOutput G s (ct * (d + 2) ^ kt) = some y)
    (hstretch : rktPolyStretchBound G ct kt d c < y.length) :
    ¬ InRKt_c c y := by
  have hkt := bm_generator_logarithmic_kt_bound G ct kt s y (by rwa [hs])
  rw [hs] at hkt
  have hiff := inRKt_c_iff_not_hasBMKtBound (c := c) (x := y)
    (by dsimp only [rktPolyStretchBound] at hstretch; omega)
  rw [hiff]
  intro hnot
  apply hnot
  exact UniversalMachineNKt.hasBMKtBound_mono (by dsimp only [rktPolyStretchBound] at hstretch; omega) hkt

/-- **Space-Bounded `R_{KS}` Stretching-Generator Avoidance (`bit_space_generator_avoids_RKS`):**
Any space-bounded bit-generator `(M, d_seed, S)` computing every bit of `y` in `SpaceBounded S`
with `|encodeUnivProg (.raw M d_seed)| + S + c < |y|` produces a string outside `R_{KS, c}`. -/
theorem bit_space_generator_avoids_RKS (M : BinaryMachine.Program) (d_seed y : Word) (S c : Nat)
    (heval : ∀ (i : Nat) (hi : i < y.length), BitSpaceEval M (bitQueryInput d_seed y.length i) S y[i])
    (hstretch : (encodeUnivProg (.raw M d_seed)).length + S + c < y.length) :
    ¬ InRKS_c c y := by
  intro hrks
  have hle := hrks M d_seed S heval
  omega

/-! ## Section 2: Exact `≥ 1/2`-Advantage Distinguishing by `R_{K, 1}`, `R_{Kt, 1}`, and `R_{KS, 1}` -/

/-- `R_{K, 1}` as a Boolean predicate on fixed-length vectors `Fin m → Bool`. -/
noncomputable def rk1FinPred (m : Nat) (v : Fin m → Bool) : Bool :=
  rkGapBool 1 (finVecToWord v)

/-- `R_{Kt, 1}` as a computable Boolean predicate on fixed-length vectors `Fin m → Bool`. -/
def rkt1FinPred (m : Nat) (v : Fin m → Bool) : Bool :=
  decideInRKt_c 1 (finVecToWord v)

/-- `R_{KS, 1}` as a Boolean predicate on fixed-length vectors `Fin m → Bool`. -/
noncomputable def rks1FinPred (m : Nat) (v : Fin m → Bool) : Bool :=
  rksGapBool 1 (finVecToWord v)

/-- `R_{K, half}` as a Boolean predicate on fixed-length vectors `Fin m → Bool`. -/
noncomputable def rkHalfFinPred (m : Nat) (v : Fin m → Bool) : Bool :=
  rkHalfBool (finVecToWord v)

/-- Exact zero-hit-plus-density distinguishing lemma: if `D` accepts zero outputs of `G` yet
accepts at least `2 ^ m / 2` uniform `m`-bit strings (`2 ^ m ≤ 2 * acceptCount m D`), then `D`
distinguishes `G(U_d)` from `U_m` with advantage at least `1/2` (`DistinguishesWithInvAdv d m G D 2`). -/
theorem zero_hit_dense_distinguishes {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool)
    (hzero : ∀ z : Fin d → Bool, D (G z) = false)
    (hdense : 2 ^ m ≤ 2 * acceptCount m D) :
    DistinguishesWithInvAdv d m G D 2 := by
  have hgen0 : genAcceptCount d m G D = 0 := by
    unfold genAcceptCount
    have hfilt : (allFinVecs d).filter (fun z => D (G z)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z _
      simp [hzero z]
    rw [hfilt]; rfl
  unfold DistinguishesWithInvAdv distinguishGap
  rw [hgen0, Nat.zero_mul]
  by_cases h0 : acceptCount m D * 2 ^ d ≤ 0
  · have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hposd : 0 < 2 ^ d := Nat.two_pow_pos d
    have ha : acceptCount m D = 0 := by
      rcases Nat.eq_zero_or_pos (acceptCount m D) with h | h
      · exact h
      · have := Nat.mul_pos h hposd; omega
    omega
  · simp only [h0, ↓reduceIte, Nat.sub_zero]
    have h1 := Nat.mul_le_mul_right (2 ^ d) hdense
    calc
      2 ^ d * 2 ^ m = 2 ^ m * 2 ^ d := Nat.mul_comm _ _
      _ ≤ 2 * acceptCount m D * 2 ^ d := h1
      _ = 2 * (acceptCount m D * 2 ^ d) := Nat.mul_assoc _ _ _

/-- **`R_{K, 1}` Distinguishes Every Zero-Hit Generator with Advantage `≥ 1/2`:**
Whenever `∀ z, ¬ InRK_c 1 (finVecToWord (G z))` and `m ≥ 2`, `rk1FinPred m` achieves
`DistinguishesWithInvAdv d m G (rk1FinPred m) 2`. -/
theorem rk1_distinguishes_zero_hit_generator {d m : Nat} (hm : 2 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool))
    (hmiss : ∀ z : Fin d → Bool, ¬ InRK_c 1 (finVecToWord (G z))) :
    DistinguishesWithInvAdv d m G (rk1FinPred m) 2 := by
  apply zero_hit_dense_distinguishes G (rk1FinPred m)
  · intro z
    unfold rk1FinPred
    cases hb : rkGapBool 1 (finVecToWord (G z))
    · rfl
    · exact absurd ((rkGapBool_eq_true_iff 1 _).mp hb) (hmiss z)
  · unfold rk1FinPred
    rw [acceptCount_eq_wordsOfLen_filter m (rkGapBool 1)]
    have hd := inRK_gap1_density_gt_half m hm
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have heq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
    omega

/-- **`R_{Kt, 1}` Distinguishes Every Zero-Hit Generator with Advantage `≥ 1/2`.** -/
theorem rkt1_distinguishes_zero_hit_generator {d m : Nat} (hm : 2 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool))
    (hmiss : ∀ z : Fin d → Bool, ¬ InRKt_c 1 (finVecToWord (G z))) :
    DistinguishesWithInvAdv d m G (rkt1FinPred m) 2 := by
  apply zero_hit_dense_distinguishes G (rkt1FinPred m)
  · intro z
    unfold rkt1FinPred
    cases hb : decideInRKt_c 1 (finVecToWord (G z))
    · rfl
    · exact absurd ((decideInRKt_c_iff 1 _).mp hb) (hmiss z)
  · unfold rkt1FinPred
    rw [acceptCount_eq_wordsOfLen_filter m (decideInRKt_c 1)]
    have hd := inRKt_gap1_density_gt_half m hm
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have heq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
    omega

/-- **`R_{KS, 1}` Distinguishes Every Zero-Hit Generator with Advantage `≥ 1/2`.** -/
theorem rks1_distinguishes_zero_hit_generator {d m : Nat} (hm : 2 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool))
    (hmiss : ∀ z : Fin d → Bool, ¬ InRKS_c 1 (finVecToWord (G z))) :
    DistinguishesWithInvAdv d m G (rks1FinPred m) 2 := by
  apply zero_hit_dense_distinguishes G (rks1FinPred m)
  · intro z
    unfold rks1FinPred
    cases hb : rksGapBool 1 (finVecToWord (G z))
    · rfl
    · exact absurd ((rksGapBool_eq_true_iff 1 _).mp hb) (hmiss z)
  · unfold rks1FinPred
    rw [acceptCount_eq_wordsOfLen_filter m (rksGapBool 1)]
    have hd := inRKS_gap1_density_gt_half m hm
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have heq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
    omega

/-- **`R_{K, half}` Distinguishes Every Zero-Hit Generator with Advantage `≥ 1/2`** (for `m ≥ 4`). -/
theorem rkHalf_distinguishes_zero_hit_generator {d m : Nat} (hm : 4 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool))
    (hmiss : ∀ z : Fin d → Bool, ¬ InRK_half (finVecToWord (G z))) :
    DistinguishesWithInvAdv d m G (rkHalfFinPred m) 2 := by
  apply zero_hit_dense_distinguishes G (rkHalfFinPred m)
  · intro z
    unfold rkHalfFinPred
    cases hb : rkHalfBool (finVecToWord (G z))
    · rfl
    · exact absurd ((rkHalfBool_eq_true_iff _).mp hb) (hmiss z)
  · unfold rkHalfFinPred
    rw [acceptCount_eq_wordsOfLen_filter m rkHalfBool]
    have hd := card_inRK_half_ge m (by omega)
    have hle_exp : (m - 1) / 2 + 1 ≤ m - 1 := by omega
    have hpow_le : 2 ^ ((m - 1) / 2 + 1) ≤ 2 ^ (m - 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle_exp
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have heq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ ((m - 1) / 2 + 1) := Nat.one_le_two_pow
    omega

/-- **End-to-End `BinaryMachine` Stretching Generator Breaking by `R_{K, 1}`:**
If `G_prog` computes `G : (Fin d → Bool) → (Fin m → Bool)` (in any finite time `t z`) and stretches
past `rkStretchBound G_prog d 1`, then `rk1FinPred m` distinguishes `G` from uniform with advantage
at least `1/2`. -/
theorem bm_stretching_generator_distinguished_by_rk1 {d m : Nat}
    (G_prog : BinaryMachine.Program) (G : (Fin d → Bool) → (Fin m → Bool))
    (hcomp : ∀ z : Fin d → Bool, ∃ t : Nat, runBMOutput G_prog (finVecToWord z) t =
      some (finVecToWord (G z)))
    (hstretch : rkStretchBound G_prog d 1 < m) :
    DistinguishesWithInvAdv d m G (rk1FinPred m) 2 := by
  apply rk1_distinguishes_zero_hit_generator (by dsimp only [rkStretchBound] at hstretch; omega)
  intro z
  obtain ⟨t, ht⟩ := hcomp z
  exact bm_generator_avoids_RK G_prog d 1 t (finVecToWord_length z) ht
    (by rwa [finVecToWord_length])

/-- **End-to-End Polynomial-Time `BinaryMachine` Generator Breaking by `R_{Kt, 1}`:**
If `G_prog` computes `G` in `ct * (d + 2) ^ kt` steps and stretches past
`rktPolyStretchBound G_prog ct kt d 1`, then `rkt1FinPred m` distinguishes `G` with advantage
at least `1/2`. -/
theorem bm_poly_stretching_generator_distinguished_by_rkt1 {d m : Nat}
    (G_prog : BinaryMachine.Program) (ct kt : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (hcomp : ∀ z : Fin d → Bool,
      runBMOutput G_prog (finVecToWord z) (ct * (d + 2) ^ kt) = some (finVecToWord (G z)))
    (hstretch : rktPolyStretchBound G_prog ct kt d 1 < m) :
    DistinguishesWithInvAdv d m G (rkt1FinPred m) 2 := by
  apply rkt1_distinguishes_zero_hit_generator
    (by dsimp only [rktPolyStretchBound] at hstretch; omega)
  intro z
  exact bm_poly_generator_avoids_RKt G_prog ct kt d 1 (finVecToWord_length z) (hcomp z)
    (by rwa [finVecToWord_length])

/-! ## Section 3: ABKMR 1-Query `R_K`-Oracle Nisan–Wigderson Reconstruction -/

/-- Explicit `1`-query oracle predictor on `Fin ℓ → Bool` reconstructed from an `(ℓ, a)`-design `S`,
function `f`, oracle `D`, hybrid index `i`, polarity `flip`, suffix `r₀`, and outer seed `z₀`.
On input `x`, it computes `u_j = f (restrictBit (S j) (mergeSeed (S i) z₀ x))` for `j < i` (each
depending on at most `|S j ∩ S i| ≤ a` coordinates of `x`), fills `u_j = r₀ j` for `j ≥ i`, and
makes a single query to oracle `D` on `u`. -/
def oracleNWPredictor {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (D : (Fin m → Bool) → Bool)
    (flip : Bool) (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool)
    (x : Fin ℓ → Bool) : Bool :=
  nextBitPred D flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x))

private theorem indexInList_spec {α : Type} [DecidableEq α] :
    ∀ (l : List α) (p : α) (k : Nat),
      HardnessVsRandomnessNW.indexInList l p = some k → k < l.length ∧ l[k]? = some p
  | [], _, _, h => by simp [HardnessVsRandomnessNW.indexInList] at h
  | b :: bs, p, k, h => by
      unfold HardnessVsRandomnessNW.indexInList at h
      by_cases hbp : b = p
      · subst hbp
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.succ_pos _, rfl⟩
      · simp only [hbp, ↓reduceIte] at h
        cases hrec : HardnessVsRandomnessNW.indexInList bs p with
        | none => rw [hrec] at h; cases h
        | some k' =>
            rw [hrec] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hlt, hget⟩ := indexInList_spec bs p k' hrec
            exact ⟨Nat.succ_lt_succ hlt, hget⟩

/-- Every prefix bit `j < i` queried inside `oracleNWPredictor` depends only on the
`overlapVarIndices (S i) (S j)` coordinates of `x` (at most `a` coordinates when `IsNWDesign`). -/
theorem oracleNWPredictor_prefix_depends_on_overlap {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) (i j : Fin m) (z₀ : Fin d → Bool)
    {x₁ x₂ : Fin ℓ → Bool}
    (hagree : ∀ k : Fin ℓ, k.val ∈ overlapVarIndices (ℓ := ℓ) (S i) (S j) → x₁ k = x₂ k) :
    nwGen S f (mergeSeed (S i) z₀ x₁) j = nwGen S f (mergeSeed (S i) z₀ x₂) j := by
  dsimp only [nwGen]
  congr 1
  funext q
  dsimp only [restrictBit]
  let elemsB := HardnessVsRandomnessNW.finsetElems (S j)
  cases hB : elemsB[q.val]? with
  | none => rfl
  | some p =>
      have hpB : p ∈ S j := by
        obtain ⟨hq_lt, hp_eq⟩ : ∃ hq_lt : q.val < elemsB.length, elemsB[q.val] = p := by
          by_cases hlt : q.val < elemsB.length
          · rw [List.getElem?_eq_getElem hlt] at hB
            exact ⟨hlt, Option.some.inj hB⟩
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hB
            cases hB
        exact HardnessVsRandomnessNW.mem_finsetElems.mp (hp_eq ▸ List.getElem_mem hq_lt)
      dsimp only [mergeSeed]
      let elemsA := HardnessVsRandomnessNW.finsetElems (S i)
      cases hidx : HardnessVsRandomnessNW.indexInList elemsA p with
      | none => rfl
      | some k =>
          obtain ⟨hk_lt, hget⟩ := indexInList_spec elemsA p k hidx
          have hk : k < ℓ := by
            dsimp only [elemsA] at hk_lt
            rw [HardnessVsRandomnessNW.finsetElems_length, hDes.1 i] at hk_lt
            exact hk_lt
          simp only [hk, ↓reduceDIte]
          apply hagree ⟨k, hk⟩
          refine List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
          change (match elemsA[k]? with | some r => decide (r ∈ S j) | none => false) = true
          rw [hget]
          exact decide_eq_true hpB

private theorem exists_mem_nat_mul_ge_sum_local {α : Type} (xs : List α) (hne : xs ≠ [])
    (g : α → Nat) : ∃ x ∈ xs, (xs.map g).sum ≤ xs.length * g x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a as ih =>
      cases as with
      | nil => exact ⟨a, List.mem_cons_self, by simp⟩
      | cons b bs =>
          obtain ⟨y, hy_mem, hy_le⟩ := ih (by simp)
          by_cases hga : g a ≤ g y
          · refine ⟨y, List.mem_cons_of_mem a hy_mem, ?_⟩
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hy_le ⊢
            omega
          · refine ⟨a, List.mem_cons_self, ?_⟩
            have h1 : (b :: bs).length * g y ≤ (b :: bs).length * g a :=
              Nat.mul_le_mul_left _ (by omega)
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hy_le h1 ⊢
            omega

private theorem list_filter_flatMap_length {α β : Type} (xs : List α) (f : α → List β)
    (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map fun a => ((f a).filter p).length).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]

private theorem swapSlice_inv {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (p : (Fin d → Bool) × (Fin ℓ → Bool)) :
    let σ := fun q : (Fin d → Bool) × (Fin ℓ → Bool) =>
      (mergeSeed A q.1 q.2, restrictBit A q.1)
    σ (σ p) = p := by
  intro σ
  rcases p with ⟨z, x⟩
  dsimp only [σ]
  apply Prod.ext
  · funext pos
    dsimp only [mergeSeed, restrictBit]
    cases hidx : HardnessVsRandomnessNW.indexInList (HardnessVsRandomnessNW.finsetElems A) pos with
    | none => simp
    | some k =>
        obtain ⟨hk_lt, hget⟩ := indexInList_spec (HardnessVsRandomnessNW.finsetElems A) pos k hidx
        have hk_l : k < ℓ := by
          rwa [HardnessVsRandomnessNW.finsetElems_length, hA] at hk_lt
        simp only [hk_l, ↓reduceDIte, hget]
  · exact restrictBit_mergeSeed hA z x

private theorem swapSlice_count_eq_local {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (Q : (Fin d → Bool) → Bool) :
    ((allFinVecs d).map fun z_out =>
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum =
    2 ^ ℓ * ((allFinVecs d).filter Q).length := by
  let pairs : List ((Fin d → Bool) × (Fin ℓ → Bool)) :=
    (allFinVecs d).flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    refine List.nodup_flatMap.mpr ⟨fun z _ =>
      (allFinVecs_nodup ℓ).map (fun x₁ x₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (allFinVecs_nodup d).pairwise_of_forall_ne ?_
    intro z₁ _ z₂ _ hne p hp₁ hp₂
    obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨x₂, _, hEq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj hEq).1.symm
  have hpairs_mem : ∀ p : (Fin d → Bool) × (Fin ℓ → Bool), p ∈ pairs := by
    rintro ⟨z, x⟩
    exact List.mem_flatMap.mpr ⟨z, mem_allFinVecs d z, List.mem_map.mpr ⟨x, mem_allFinVecs ℓ x, rfl⟩⟩
  let σ : (Fin d → Bool) × (Fin ℓ → Bool) → (Fin d → Bool) × (Fin ℓ → Bool) :=
    fun p => (mergeSeed A p.1 p.2, restrictBit A p.1)
  have hinv := filter_length_involution hpairs_nodup hpairs_mem σ (swapSlice_inv hA)
    (fun p => Q p.1)
  have hlhs : (pairs.filter (fun p => Q (σ p).1)).length =
      ((allFinVecs d).map fun z_out =>
        ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum := by
    dsimp only [pairs, σ]
    rw [list_filter_flatMap_length]
    congr 1
    apply List.map_congr_left
    intro z _
    rw [List.filter_map, List.length_map]
    rfl
  have hrhs : (pairs.filter (fun p => Q p.1)).length =
      2 ^ ℓ * ((allFinVecs d).filter Q).length := by
    dsimp only [pairs]
    rw [list_filter_flatMap_length]
    have hper : ∀ z ∈ allFinVecs d,
        (((allFinVecs ℓ).map fun x => (z, x)).filter (fun p => Q p.1)).length =
          if Q z then 2 ^ ℓ else 0 := by
      intro z _
      rw [List.filter_map, List.length_map]
      cases hQz : Q z with
      | false =>
          have hfn : ((fun p : (Fin d → Bool) × (Fin ℓ → Bool) => Q p.1) ∘ fun x => (z, x)) =
              fun _ => false := funext fun _ => hQz
          have hnil : (allFinVecs ℓ).filter (fun _ => false) = [] :=
            List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfn, hnil]; rfl
      | true =>
          have hfn : ((fun p : (Fin d → Bool) × (Fin ℓ → Bool) => Q p.1) ∘ fun x => (z, x)) =
              fun _ => true := funext fun _ => hQz
          have hall : (allFinVecs ℓ).filter (fun _ => true) = allFinVecs ℓ :=
            List.filter_eq_self.mpr (fun _ _ => rfl)
          simp only [↓reduceIte]
          rw [hfn, hall, allFinVecs_length]
    rw [List.map_congr_left hper]
    have hsum_ite : ∀ l : List (Fin d → Bool),
        (l.map fun z => if Q z then 2 ^ ℓ else 0).sum = 2 ^ ℓ * (l.filter Q).length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases Q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
            Nat.mul_succ, ih] <;> omega
    exact hsum_ite (allFinVecs d)
  rw [← hlhs, ← hrhs]
  exact hinv

/-- **ABKMR 1-Query Oracle Nisan–Wigderson Reconstruction Theorem
(`abkmr_nw_oracle_nextBit_reconstruction`):**
For ANY `(ℓ, a)`-design `S` (`1 ≤ m`), function `f : (Fin ℓ → Bool) → Bool`, and arbitrary oracle
`D : (Fin m → Bool) → Bool` distinguishing `nwGen S f (U_d)` from `U_m` with advantage
`≥ 1 / invEps`, there exist `i : Fin m`, `flip : Bool`, `r₀ : Fin m → Bool`, and `z₀ : Fin d → Bool`
such that the `1`-query `D`-oracle predictor `oracleNWPredictor S f D flip i r₀ z₀` (whose prefix
bits each depend on `≤ a` coordinates of `x`) computes `f` on at least `1/2 + 1 / (invEps * m)` of
`{0, 1}^ℓ`. -/
theorem abkmr_nw_oracle_nextBit_reconstruction {m d ℓ a invEps : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) (D : (Fin m → Bool) → Bool)
    (hDist : DistinguishesWithInvAdv d m (nwGen S f) D invEps) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
      (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
        2 * (invEps * m) * agreeCount ℓ (oracleNWPredictor S f D flip i r₀ z₀) f := by
  obtain ⟨i, flip, r₀, hpred⟩ := distinguisher_to_nextBit_predictor hm (nwGen S f) D
  let Q : (Fin d → Bool) → Bool :=
    fun z => nextBitPred D flip i r₀ (nwGen S f z) == nwGen S f z i
  have hne : allFinVecs d ≠ [] := by
    intro h; have := congrArg List.length h; rw [allFinVecs_length, List.length_nil] at this
    have := Nat.one_le_two_pow (n := d); omega
  obtain ⟨z₀, _, hz₀⟩ := exists_mem_nat_mul_ge_sum_local (allFinVecs d) hne
    (fun z_out => ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z_out x))).length)
  rw [swapSlice_count_eq_local (hDes.1 i) Q, allFinVecs_length] at hz₀
  refine ⟨i, flip, r₀, z₀, ?_⟩
  have hagree_eq : agreeCount ℓ (oracleNWPredictor S f D flip i r₀ z₀) f =
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length := by
    dsimp only [agreeCount, oracleNWPredictor, Q]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    dsimp only [nwGen]
    rw [restrictBit_mergeSeed (hDes.1 i) z₀ x]
  rw [hagree_eq]
  dsimp only [DistinguishesWithInvAdv] at hDist
  have hpow_pos : 0 < 2 ^ d * 2 ^ m := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos m)
  have hstep1 : invEps * m * 2 ^ d * 2 ^ m + 2 * (2 ^ d * 2 ^ m) ≤
      2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length := by
    have h1 := Nat.mul_le_mul_left invEps hpred
    have h2 := Nat.mul_le_mul_left 2 hDist
    dsimp only [Q]
    rw [Nat.mul_add] at h1
    simp only [Nat.mul_assoc] at h1 h2 ⊢
    rw [Nat.mul_left_comm invEps 2, Nat.mul_left_comm invEps 2] at h1
    omega
  have hstep2 : (2 ^ d * 2 ^ m) * ((invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) ≤
      (2 ^ d * 2 ^ m) *
        (2 * (invEps * m) * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by
    have h1 := Nat.mul_le_mul_right (2 ^ ℓ) hstep1
    have h2 := Nat.mul_le_mul_left (2 * invEps * m * 2 ^ m) hz₀
    have hl : (invEps * m * 2 ^ d * 2 ^ m + 2 * (2 ^ d * 2 ^ m)) * 2 ^ ℓ =
        (2 ^ d * 2 ^ m) * ((invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) := by
      rw [Nat.add_mul, Nat.mul_add]
      exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)
    have hm1 : 2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length * 2 ^ ℓ =
        2 * invEps * m * 2 ^ m * (2 ^ ℓ * ((allFinVecs d).filter Q).length) := by ac_rfl
    have hr : 2 * invEps * m * 2 ^ m *
        (2 ^ d * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) =
        (2 ^ d * 2 ^ m) * (2 * (invEps * m) *
          ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by ac_rfl
    rw [hl, hm1] at h1
    rw [hr] at h2
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left hstep2 hpow_pos

/-- **ABKMR `R_{K, 1}`-Oracle Reconstruction for Any Zero-Hit `NW_{S, f}` Generator:**
Whenever every output of `nwGen S f` avoids `R_{K, 1}` (`m ≥ 2`), there exists a `1`-query
`R_{K, 1}`-oracle predictor computing `f` on at least `1/2 + 1 / (2 * m)` of `{0, 1}^ℓ`. -/
theorem abkmr_nw_rk1_oracle_reconstruction {m d ℓ a : Nat} (hm : 2 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool)
    (hmiss : ∀ z : Fin d → Bool, ¬ InRK_c 1 (finVecToWord (nwGen S f z))) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
      (2 * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
        2 * (2 * m) * agreeCount ℓ (oracleNWPredictor S f (rk1FinPred m) flip i r₀ z₀) f :=
  abkmr_nw_oracle_nextBit_reconstruction (by omega) hDes f (rk1FinPred m)
    (rk1_distinguishes_zero_hit_generator hm (nwGen S f) hmiss)

/-- **ABKMR `R_{Kt, 1}`-Oracle Reconstruction for Any Zero-Hit `NW_{S, f}` Generator:**
Whenever every output of `nwGen S f` avoids `R_{Kt, 1}` (`m ≥ 2`), there exists a `1`-query
`R_{Kt, 1}`-oracle predictor computing `f` on at least `1/2 + 1 / (2 * m)` of `{0, 1}^ℓ`. -/
theorem abkmr_nw_rkt1_oracle_reconstruction {m d ℓ a : Nat} (hm : 2 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool)
    (hmiss : ∀ z : Fin d → Bool, ¬ InRKt_c 1 (finVecToWord (nwGen S f z))) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool),
      (2 * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
        2 * (2 * m) * agreeCount ℓ (oracleNWPredictor S f (rkt1FinPred m) flip i r₀ z₀) f :=
  abkmr_nw_oracle_nextBit_reconstruction (by omega) hDes f (rkt1FinPred m)
    (rkt1_distinguishes_zero_hit_generator hm (nwGen S f) hmiss)

/-! ## Section 4: Binomial Concentration, Hard Truth-Table Certification, and `PromiseBPP` -/

/-- Exact integer Bernoulli lower bound for subtraction: for `1 ≤ a` and `j ≤ a`,
`a ^ j * (a - j) ≤ (a - 1) ^ j * a`. -/
theorem nat_bernoulli_sub {a : Nat} (ha : 1 ≤ a) :
    ∀ j : Nat, j ≤ a → a ^ j * (a - j) ≤ (a - 1) ^ j * a := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hmul : (a - 1) * (a ^ k * (a - k)) ≤ (a - 1) * ((a - 1) ^ k * a) :=
        Nat.mul_le_mul_left (a - 1) ih'
      have hr : (a - 1) * ((a - 1) ^ k * a) = (a - 1) ^ (k + 1) * a := by
        rw [Nat.pow_succ]; ac_rfl
      have hl : a ^ (k + 1) * (a - (k + 1)) ≤ (a - 1) * (a ^ k * (a - k)) := by
        have hstep : a * (a - (k + 1)) ≤ (a - 1) * (a - k) := by
          zify [ha, hk, show k ≤ a by omega]
          nlinarith
        calc
          a ^ (k + 1) * (a - (k + 1)) = a ^ k * (a * (a - (k + 1))) := by
            rw [Nat.pow_succ]; ac_rfl
          _ ≤ a ^ k * ((a - 1) * (a - k)) := Nat.mul_le_mul_left _ hstep
          _ = (a - 1) * (a ^ k * (a - k)) := by ac_rfl
      omega

/-- Exact integer Bernoulli lower bound for addition: `(r + 1) ^ j ≥ r ^ j + j * r ^ (j - 1)`
in multiplicative form `r ^ j * (r + j) ≤ (r + 1) ^ j * r`. -/
theorem nat_bernoulli_add (r : Nat) :
    ∀ j : Nat, r ^ j * (r + j) ≤ (r + 1) ^ j * r := by
  intro j
  induction j with
  | zero => simp
  | succ k ih =>
      have hmul := Nat.mul_le_mul_left (r + 1) ih
      have hr : (r + 1) * ((r + 1) ^ k * r) = (r + 1) ^ (k + 1) * r := by
        rw [Nat.pow_succ]; ac_rfl
      have hl : r ^ (k + 1) * (r + (k + 1)) ≤ (r + 1) * (r ^ k * (r + k)) := by
        have hstep : r * (r + (k + 1)) ≤ (r + 1) * (r + k) := by nlinarith
        calc
          r ^ (k + 1) * (r + (k + 1)) = r ^ k * (r * (r + (k + 1))) := by
            rw [Nat.pow_succ]; ac_rfl
          _ ≤ r ^ k * ((r + 1) * (r + k)) := Nat.mul_le_mul_left _ hstep
          _ = (r + 1) * (r ^ k * (r + k)) := by ac_rfl
      omega

/-- Special case of `nat_bernoulli_add`: for `1 ≤ r`, `2 * r ^ r ≤ (r + 1) ^ r`. -/
theorem two_mul_pow_le_succ_pow {r : Nat} (hr : 1 ≤ r) : 2 * r ^ r ≤ (r + 1) ^ r := by
  have h := nat_bernoulli_add r r
  have h2 : r ^ r * (2 * r) ≤ (r + 1) ^ r * r := by
    have heq : r + r = 2 * r := by omega
    rwa [heq] at h
  have h3 : (2 * r ^ r) * r ≤ (r + 1) ^ r * r := by
    calc (2 * r ^ r) * r = r ^ r * (2 * r) := by ac_rfl
      _ ≤ (r + 1) ^ r * r := h2
  exact Nat.le_of_mul_le_mul_right h3 hr

/-- Hamming distance between two binary words of equal length (number of differing positions). -/
def hammingDist : Word → Word → Nat
  | [], [] => 0
  | b :: bs, c :: cs => (if b == c then 0 else 1) + hammingDist bs cs
  | _, _ => 0

/-- Exact symmetry `hammingDist x y = hammingDist y x`. -/
theorem hammingDist_comm : ∀ (x y : Word), hammingDist x y = hammingDist y x
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | b :: bs, c :: cs => by
      simp only [hammingDist, hammingDist_comm bs cs]
      cases b <;> cases c <;> rfl

/-- Exact Hamming-weight relation on `wordsOfLen n`: the number of strings at Hamming distance `≤ p`
from any fixed `n`-bit center `v` satisfies `ballCard * a ^ p * b ^ (n - p) ≤ (a + b) ^ n` for all
integers `0 < a ≤ b` and `p ≤ n`. -/
theorem hammingBall_card_mul_le {a b : Nat} (hab : a ≤ b) :
    ∀ (n p : Nat) (v : Word), v.length = n → p ≤ n →
      ((wordsOfLen n).filter (fun w => decide (hammingDist v w ≤ p))).length *
        (a ^ p * b ^ (n - p)) ≤ (a + b) ^ n := by
  intro n
  induction n with
  | zero =>
      intro p v hv hp
      have hp0 : p = 0 := by omega
      subst hp0
      cases v with
      | nil => simp [wordsOfLen, hammingDist]
      | cons _ _ => simp at hv
  | succ n ih =>
      intro p v hv hp
      cases v with
      | nil => simp at hv
      | cons c vs =>
          have hvs : vs.length = n := by simp at hv; omega
          have hsplit : ((wordsOfLen (n + 1)).filter
              (fun w => decide (hammingDist (c :: vs) w ≤ p))).length =
              ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p))).length +
              (if 1 ≤ p then
                ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p - 1))).length
              else 0) := by
            have hwo : wordsOfLen (n + 1) =
                (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·) := rfl
            rw [hwo, List.filter_append, List.length_append, List.filter_map, List.filter_map,
              List.length_map, List.length_map]
            cases c with
            | false =>
                have h0 : (wordsOfLen n).filter
                    ((fun w => decide (hammingDist (false :: vs) w ≤ p)) ∘ (false :: ·)) =
                    (wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p)) := by
                  apply List.filter_congr; intro u _; simp [hammingDist]
                rw [h0]
                by_cases hp1 : 1 ≤ p
                · simp only [hp1, ↓reduceIte]
                  congr 1
                  apply congrArg List.length
                  apply List.filter_congr
                  intro u _
                  simp only [Function.comp, hammingDist, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
                    decide_eq_decide]
                  omega
                · simp only [hp1, ↓reduceIte, Nat.add_zero]
                  have hnil : (wordsOfLen n).filter
                      ((fun w => decide (hammingDist (false :: vs) w ≤ p)) ∘ (true :: ·)) = [] := by
                    apply List.filter_eq_nil_iff.mpr
                    intro u _
                    simp only [Function.comp, hammingDist, beq_iff_eq, Bool.false_eq_true,
                      ↓reduceIte, decide_eq_true_eq]
                    omega
                  rw [hnil]; rfl
            | true =>
                have h1 : (wordsOfLen n).filter
                    ((fun w => decide (hammingDist (true :: vs) w ≤ p)) ∘ (true :: ·)) =
                    (wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p)) := by
                  apply List.filter_congr; intro u _; simp [hammingDist]
                rw [h1, Nat.add_comm]
                by_cases hp1 : 1 ≤ p
                · simp only [hp1, ↓reduceIte]
                  congr 1
                  apply congrArg List.length
                  apply List.filter_congr
                  intro u _
                  simp only [Function.comp, hammingDist, beq_iff_eq, Bool.true_eq_false, ↓reduceIte,
                    decide_eq_decide]
                  omega
                · simp only [hp1, ↓reduceIte, Nat.add_zero]
                  have hnil : (wordsOfLen n).filter
                      ((fun w => decide (hammingDist (true :: vs) w ≤ p)) ∘ (false :: ·)) = [] := by
                    apply List.filter_eq_nil_iff.mpr
                    intro u _
                    simp only [Function.comp, hammingDist, beq_iff_eq, Bool.true_eq_false,
                      ↓reduceIte, decide_eq_true_eq]
                    omega
                  rw [hnil]; rfl
          rw [hsplit]
          by_cases hp0 : p = 0
          · subst hp0
            simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
              Nat.pow_zero, Nat.one_mul]
            have ih0 := ih 0 vs hvs (Nat.zero_le n)
            simp only [Nat.sub_zero, Nat.pow_zero, Nat.one_mul] at ih0
            calc
              ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ 0))).length * b ^ (n + 1)
                = ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ 0))).length *
                    b ^ n * b := by rw [Nat.pow_succ]; ac_rfl
              _ ≤ (a + b) ^ n * b := Nat.mul_le_mul_right b ih0
              _ ≤ (a + b) ^ n * (a + b) := Nat.mul_le_mul_left _ (by omega)
              _ = (a + b) ^ (n + 1) := (Nat.pow_succ (a + b) n).symm
          · have hp1 : 1 ≤ p := by omega
            simp only [hp1, ↓reduceIte]
            by_cases hpn : p ≤ n
            · have ih_same := ih p vs hvs hpn
              have ih_prev := ih (p - 1) vs hvs (by omega)
              have hsub1 : n + 1 - p = (n - p) + 1 := by omega
              have hsub2 : n - (p - 1) = n + 1 - p := by omega
              have hp_eq : p = (p - 1) + 1 := by omega
              have ht1 : ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p))).length *
                  (a ^ p * b ^ (n + 1 - p)) ≤ (a + b) ^ n * b := by
                rw [hsub1, Nat.pow_succ]
                calc _ = ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p))).length *
                      (a ^ p * b ^ (n - p)) * b := by ac_rfl
                  _ ≤ (a + b) ^ n * b := Nat.mul_le_mul_right b ih_same
              have ht2 : ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p - 1))).length *
                  (a ^ p * b ^ (n + 1 - p)) ≤ (a + b) ^ n * a := by
                rw [← hsub2]
                have hap : a ^ p = a ^ (p - 1) * a := by
                  conv_lhs => rw [hp_eq, Nat.pow_succ]
                calc
                  ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ p - 1))).length *
                      (a ^ p * b ^ (n - (p - 1)))
                    = ((wordsOfLen n).filter
                        (fun u => decide (hammingDist vs u ≤ p - 1))).length *
                        (a ^ (p - 1) * b ^ (n - (p - 1))) * a := by
                      rw [hap]; ac_rfl
                  _ ≤ (a + b) ^ n * a := Nat.mul_le_mul_right a ih_prev
              rw [Nat.add_mul, Nat.pow_succ (a + b) n, Nat.mul_add]
              omega
            · have hpeq : p = n + 1 := by omega
              subst hpeq
              simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_sub_cancel]
              have hlen1 : ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ n + 1))).length ≤
                  2 ^ n := by
                have := List.length_filter_le (fun u => decide (hammingDist vs u ≤ n + 1)) (wordsOfLen n)
                rwa [wordsOfLen_length] at this
              have hlen2 : ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ n))).length ≤
                  2 ^ n := by
                have := List.length_filter_le (fun u => decide (hammingDist vs u ≤ n)) (wordsOfLen n)
                rwa [wordsOfLen_length] at this
              have h2a : 2 ^ (n + 1) * a ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
                rw [← Nat.mul_pow]
                exact Nat.pow_le_pow_left (by omega) (n + 1)
              have hsum_le : (((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ n + 1))).length +
                  ((wordsOfLen n).filter (fun u => decide (hammingDist vs u ≤ n))).length) ≤ 2 ^ (n + 1) := by
                rw [Nat.pow_succ]; omega
              exact Nat.le_trans (Nat.mul_le_mul_right (a ^ (n + 1)) hsum_le) h2a

/-- **Mild-Hardness Hamming-Ball Bound (`hammingBall_one_sixteenth_card_le`):**
For any `N = 16 * k` and any `N`-bit center `v`, the Hamming ball of radius `k = N / 16` around `v`
has cardinality strictly bounded by `2 ^ (6 * k) = 2 ^ (3 * N / 8)` (leaving `N / 8` bits of slack
below `N / 2`), proved from the single exact inequality `16 ^ 16 < 2 ^ 6 * 15 ^ 15`. -/
theorem hammingBall_one_sixteenth_card_le (k : Nat) (v : Word) (hv : v.length = 16 * k) :
    ((wordsOfLen (16 * k)).filter (fun w => decide (hammingDist v w ≤ k))).length ≤ 2 ^ (6 * k) := by
  have hball := hammingBall_card_mul_le (a := 1) (b := 15) (by decide) (16 * k) k v hv (by omega)
  simp only [Nat.one_pow, Nat.one_mul] at hball
  have hbase : 16 ^ 16 ≤ 2 ^ 6 * 15 ^ 15 := by decide
  have hpow : (1 + 15) ^ (16 * k) ≤ 2 ^ (6 * k) * 15 ^ (15 * k) := by
    rw [show (1 + 15 : Nat) = 16 by rfl, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hbase k
  have hsub : 16 * k - k = 15 * k := by omega
  rw [hsub] at hball
  have hcomb : ((wordsOfLen (16 * k)).filter (fun w => decide (hammingDist v w ≤ k))).length *
      15 ^ (15 * k) ≤ 2 ^ (6 * k) * 15 ^ (15 * k) := Nat.le_trans hball hpow
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by decide : 0 < 15))

/-- Key single-block exponential gain for integer bias `r ≥ 2`:
`r ^ (2 * r) * (r + 1) ≤ (r - 1) ^ (r - 1) * (r + 1) ^ (r + 1) * r`. -/
theorem bernoulli_bias_block_gain {r : Nat} (hr : 2 ≤ r) :
    r ^ (2 * r) * (r + 1) ≤ (r - 1) ^ (r - 1) * (r + 1) ^ (r + 1) * r := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hrle : r - 1 ≤ r ^ 2 := by
    have h1 : r ≤ r * r := Nat.le_mul_of_pos_right r (by omega)
    rw [Nat.pow_two]; omega
  have hbern := nat_bernoulli_sub hr2 (r - 1) hrle
  have hfac : (r ^ 2 - 1) ^ (r - 1) * (r + 1) ^ 2 = (r - 1) ^ (r - 1) * (r + 1) ^ (r + 1) := by
    have hdiff : r ^ 2 - 1 = (r - 1) * (r + 1) := by
      zify [show 1 ≤ r by omega, hr2]; ring
    rw [hdiff, Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add]
    have hexp : r - 1 + 2 = r + 1 := by omega
    rw [hexp]
  have hmul := Nat.mul_le_mul_right ((r + 1) ^ 2) hbern
  have hpoly : r ^ 2 * (r * (r + 1)) ≤ (r ^ 2 - (r - 1)) * (r + 1) ^ 2 := by
    have ht : ∃ t : Nat, r = t + 1 := ⟨r - 1, by omega⟩
    rcases ht with ⟨t, rfl⟩
    simp only [Nat.add_sub_cancel]
    have hsq : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    have hsub : (t + 1) ^ 2 - t = t ^ 2 + t + 1 := by omega
    rw [hsub]
    nlinarith
  have hlhs : r ^ (2 * r) * (r + 1) * r ≤
      (r ^ 2) ^ (r - 1) * (r ^ 2 - (r - 1)) * (r + 1) ^ 2 := by
    calc
      r ^ (2 * r) * (r + 1) * r = (r ^ 2) ^ (r - 1) * (r ^ 2 * (r * (r + 1))) := by
        rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
        have hexp : 2 * (r - 1) + 2 = 2 * r := by omega
        rw [hexp]; ac_rfl
      _ ≤ (r ^ 2) ^ (r - 1) * ((r ^ 2 - (r - 1)) * (r + 1) ^ 2) := Nat.mul_le_mul_left _ hpoly
      _ = (r ^ 2) ^ (r - 1) * (r ^ 2 - (r - 1)) * (r + 1) ^ 2 := by ac_rfl
  have hrhs : (r ^ 2 - 1) ^ (r - 1) * r ^ 2 * (r + 1) ^ 2 =
      ((r - 1) ^ (r - 1) * (r + 1) ^ (r + 1) * r) * r := by
    calc
      (r ^ 2 - 1) ^ (r - 1) * r ^ 2 * (r + 1) ^ 2
        = ((r ^ 2 - 1) ^ (r - 1) * (r + 1) ^ 2) * (r * r) := by rw [Nat.pow_two]; ac_rfl
      _ = ((r - 1) ^ (r - 1) * (r + 1) ^ (r + 1) * r) * r := by rw [hfac]; ac_rfl
  have hcomb := Nat.le_trans hlhs hmul
  rw [hrhs] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb (by omega)

/-- **Strong Average-Case Hamming-Ball Bound (`hammingBall_bias_card_le`):**
For any bias denominator `r ≥ 2`, block count `k ≥ r * B`, and length `N = 2 * (k * r)`, the
Hamming ball of radius `k * r - k` (i.e. agreement `≥ (1/2 + 1/(2r)) * N`) has cardinality at most
`2 ^ (N - B)` (proved purely in `Nat`: `ballCard * 2 ^ B ≤ 2 ^ N`). -/
theorem hammingBall_bias_card_le {r k B : Nat} (hr : 2 ≤ r) (hk : r * B ≤ k)
    (v : Word) (hv : v.length = 2 * (k * r)) :
    ((wordsOfLen (2 * (k * r))).filter
      (fun w => decide (hammingDist v w ≤ k * r - k))).length * 2 ^ B ≤ 2 ^ (2 * (k * r)) := by
  have hball := hammingBall_card_mul_le (a := r - 1) (b := r + 1) (by omega)
    (2 * (k * r)) (k * r - k) v hv (by omega)
  have hsum : r - 1 + (r + 1) = 2 * r := by omega
  have hsub : 2 * (k * r) - (k * r - k) = k * r + k := by
    have : k ≤ k * r := Nat.le_mul_of_pos_right k (by omega)
    omega
  rw [hsum, hsub] at hball
  have hgain := bernoulli_bias_block_gain hr
  have hpow_gain := Nat.pow_le_pow_left hgain k
  have hleft_pow : (r ^ (2 * r) * (r + 1)) ^ k = r ^ (2 * (k * r)) * (r + 1) ^ k := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    congr 1; congr 1; ac_rfl
  have hright_pow : ((r - 1) ^ (r - 1) * (r + 1) ^ (r + 1) * r) ^ k =
      (r - 1) ^ (k * r - k) * (r + 1) ^ (k * r + k) * r ^ k := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have e1 : (r - 1) * k = k * r - k := by
      rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
    have e2 : (r + 1) * k = k * r + k := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    rw [e1, e2]
  rw [hleft_pow, hright_pow] at hpow_gain
  have h2B : 2 ^ B * r ^ k ≤ (r + 1) ^ k := by
    have hstep : 2 ^ B * r ^ (r * B) ≤ (r + 1) ^ (r * B) := by
      rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (two_mul_pow_le_succ_pow (by omega)) B
    have hrem : r ^ (k - r * B) ≤ (r + 1) ^ (k - r * B) :=
      Nat.pow_le_pow_left (by omega) (k - r * B)
    have hmul := Nat.mul_le_mul hstep hrem
    have hk_eq : r * B + (k - r * B) = k := by omega
    calc
      2 ^ B * r ^ k = 2 ^ B * (r ^ (r * B) * r ^ (k - r * B)) := by rw [← Nat.pow_add, hk_eq]
      _ = 2 ^ B * r ^ (r * B) * r ^ (k - r * B) := by ac_rfl
      _ ≤ (r + 1) ^ (r * B) * (r + 1) ^ (k - r * B) := hmul
      _ = (r + 1) ^ k := by rw [← Nat.pow_add, hk_eq]
  have h2B_scale : 2 ^ B * r ^ (2 * (k * r)) * r ^ k ≤
      (r - 1) ^ (k * r - k) * (r + 1) ^ (k * r + k) * r ^ k := by
    calc
      2 ^ B * r ^ (2 * (k * r)) * r ^ k = r ^ (2 * (k * r)) * (2 ^ B * r ^ k) := by ac_rfl
      _ ≤ r ^ (2 * (k * r)) * (r + 1) ^ k := Nat.mul_le_mul_left _ h2B
      _ ≤ (r - 1) ^ (k * r - k) * (r + 1) ^ (k * r + k) * r ^ k := hpow_gain
  have hfac_ge : 2 ^ B * r ^ (2 * (k * r)) ≤ (r - 1) ^ (k * r - k) * (r + 1) ^ (k * r + k) :=
    Nat.le_of_mul_le_mul_right h2B_scale (Nat.pow_pos (by omega))
  have hcomb : ((wordsOfLen (2 * (k * r))).filter
      (fun w => decide (hammingDist v w ≤ k * r - k))).length * (2 ^ B * r ^ (2 * (k * r))) ≤
      2 ^ (2 * (k * r)) * r ^ (2 * (k * r)) := by
    calc
      _ ≤ ((wordsOfLen (2 * (k * r))).filter
            (fun w => decide (hammingDist v w ≤ k * r - k))).length *
            ((r - 1) ^ (k * r - k) * (r + 1) ^ (k * r + k)) := Nat.mul_le_mul_left _ hfac_ge
      _ ≤ (2 * r) ^ (2 * (k * r)) := hball
      _ = 2 ^ (2 * (k * r)) * r ^ (2 * (k * r)) := Nat.mul_pow 2 r _
  have hrearr : (((wordsOfLen (2 * (k * r))).filter
      (fun w => decide (hammingDist v w ≤ k * r - k))).length * 2 ^ B) * r ^ (2 * (k * r)) ≤
      2 ^ (2 * (k * r)) * r ^ (2 * (k * r)) := by
    simpa only [Nat.mul_assoc] using hcomb
  exact Nat.le_of_mul_le_mul_right hrearr (Nat.pow_pos (by omega))

/-- **`R_{K, k}` Hits Every Dense Set (`rk_c_hits_every_dense_set`):**
For every `k < n` and every predicate `A : Word → Bool` accepting at least `2 ^ (n - k)` words of
length `n`, there exists `x ∈ {0, 1}^n` with `A x = true` and `InRK_c k x`. In particular, for
`k = 1`, `R_{K, 1}` hits every subset of `{0, 1}^n` of density `≥ 1/2`. -/
theorem rk_c_hits_every_dense_set {n k : Nat} (hkn : k < n) (A : Word → Bool)
    (hdense : 2 ^ (n - k) ≤ ((wordsOfLen n).filter A).length) :
    ∃ x : Word, x.length = n ∧ A x = true ∧ InRK_c k x := by
  by_contra hnone
  push Not at hnone
  have hsub : ∀ x ∈ (wordsOfLen n).filter A, HasKBound x (n - k - 1) := by
    intro x hx
    obtain ⟨hx_mem, hxA⟩ := List.mem_filter.mp hx
    have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx_mem
    have hnot := hnone x hxlen hxA
    have hiff := inRK_c_iff_not_hasKBound (c := k) (x := x) (by omega)
    rw [hxlen] at hiff
    by_contra hnb
    exact hnot (hiff.mpr hnb)
  have hle := nodup_hasCondKBound_length_le (aux := []) ((wordsOfLen_nodup n).filter A) hsub
  have hexp : n - k - 1 + 1 = n - k := by omega
  rw [hexp] at hle
  have hpos : 1 ≤ 2 ^ (n - k) := Nat.one_le_two_pow
  omega

/-- **`R_{K, 1}` Hits Every `≥ 1/2`-Dense Subset of `{0, 1}^n`.** -/
theorem rk1_hits_every_half_dense_set {n : Nat} (hn : 2 ≤ n) (A : Word → Bool)
    (hdense : 2 ^ n ≤ 2 * ((wordsOfLen n).filter A).length) :
    ∃ x : Word, x.length = n ∧ A x = true ∧ InRK_c 1 x := by
  apply rk_c_hits_every_dense_set (by omega) A
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Convert a `2 ^ ℓ`-bit truth table `y` into a Boolean function `Fin ℓ → Bool → Bool` via
`wordsOfLen ℓ` indexing (`wordIndex`). -/
def tableWordToFinFn (ℓ : Nat) (y : Word) (x : Fin ℓ → Bool) : Bool :=
  OracleCircuit.lookup y (PNP.ConstructiveKarpLipton.wordIndex ℓ (finVecToWord x))

/-- Truth table of a `B2Circuit` `C` on `ℓ` inputs ordered by `wordsOfLen ℓ`. -/
def b2TruthTable (ℓ : Nat) (C : B2Circuit) : Word :=
  (wordsOfLen ℓ).map C.eval

/-- `b2TruthTable ℓ C` has exact length `2 ^ ℓ`. -/
@[simp] theorem b2TruthTable_length (ℓ : Nat) (C : B2Circuit) :
    (b2TruthTable ℓ C).length = 2 ^ ℓ := by
  simp [b2TruthTable, wordsOfLen_length]

/-- Exact equality between `finVecToWord` (`HardnessVsRandomnessNW`) and `vecToWord`
(`ImpagliazzoHardcoreCore`). -/
theorem finVecToWord_eq_vecToWord {n : Nat} (v : Fin n → Bool) :
    finVecToWord v = vecToWord v := by
  apply List.ext_getElem
  · simp [finVecToWord_length, vecToWord_length]
  · intro i h1 h2
    simp only [finVecToWord, vecToWord, List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
    rfl

/-- Exact equality between `evalB2Fin` and `evalB2Vec`. -/
theorem evalB2Fin_eq_evalB2Vec {n : Nat} (C : B2Circuit) (v : Fin n → Bool) :
    evalB2Fin C v = evalB2Vec C v := by
  unfold evalB2Fin evalB2Vec
  rw [finVecToWord_eq_vecToWord]

/-- Exact count equality between `allFinVecs` and `allVecs`. -/
theorem countVecs_eq_allFinVecs_filter (n : Nat) (p : (Fin n → Bool) → Bool) :
    countVecs n p = ((allFinVecs n).filter p).length := by
  unfold countVecs
  apply Nat.le_antisymm
  · exact nodup_length_le_of_inj id ((allVecs_nodup n).filter p)
      (fun x hx => List.mem_filter.mpr ⟨mem_allFinVecs n x, (List.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => h)
  · exact nodup_length_le_of_inj id ((allFinVecs_nodup n).filter p)
      (fun x hx => List.mem_filter.mpr ⟨mem_allVecs x, (List.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => h)

/-- Agreement count on `Fin ℓ → Bool` equals `2 ^ ℓ - hammingDist` on `wordsOfLen ℓ`-ordered truth
tables. -/
private theorem list_hammingDist_map_add_filter {α : Type} (l : List α) (f g : α → Bool) :
    hammingDist (l.map f) (l.map g) + (l.filter (fun x => f x == g x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, hammingDist, List.filter_cons, List.length_cons]
      cases hfg : (f a == g a) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        omega

private theorem map_lookup_wordIndex_wordsOfLen (ℓ : Nat) (y : Word) (hy : y.length = 2 ^ ℓ) :
    (wordsOfLen ℓ).map (fun w =>
      OracleCircuit.lookup y (PNP.ConstructiveKarpLipton.wordIndex ℓ w)) = y := by
  have hpos_get : ∀ (ws : List Word) (i : Nat) (hi : i < ws.length), ws.Nodup →
      PNP.ConstructiveKarpLipton.wordPos ws ws[i] = i := by
    intro ws
    induction ws with
    | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | cons a as ih =>
        intro i hi hnd
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        cases i with
        | zero => simp [PNP.ConstructiveKarpLipton.wordPos]
        | succ k =>
            have hk : k < as.length := by simp at hi; omega
            have hne : as[k] ≠ a := fun h => ha_not (h ▸ List.getElem_mem hk)
            simp only [List.getElem_cons_succ, PNP.ConstructiveKarpLipton.wordPos, hne, ↓reduceIte]
            exact congrArg Nat.succ (ih k hk has_nd)
  apply List.ext_getElem
  · simp [wordsOfLen_length, hy]
  · intro i h1 h2
    have hi : i < (wordsOfLen ℓ).length := by simpa using h1
    simp only [List.getElem_map, PNP.ConstructiveKarpLipton.wordIndex]
    rw [hpos_get (wordsOfLen ℓ) i hi (wordsOfLen_nodup ℓ)]
    unfold OracleCircuit.lookup
    rw [List.getElem?_eq_getElem h2, Option.getD_some]

/-- Exact complementary relation between `agreeCount` of `C` with `tableWordToFinFn ℓ y` and the
Hamming distance between `b2TruthTable ℓ C` and `y`. -/
theorem hammingDist_b2TruthTable_add_agreeCount (ℓ : Nat) (C : B2Circuit) {y : Word}
    (hy : y.length = 2 ^ ℓ) :
    hammingDist (b2TruthTable ℓ C) y + agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) = 2 ^ ℓ := by
  have hmap : y = (wordsOfLen ℓ).map (fun w =>
      OracleCircuit.lookup y (PNP.ConstructiveKarpLipton.wordIndex ℓ w)) :=
    (map_lookup_wordIndex_wordsOfLen ℓ y hy).symm
  have h1 := list_hammingDist_map_add_filter (wordsOfLen ℓ) C.eval
    (fun w => OracleCircuit.lookup y (PNP.ConstructiveKarpLipton.wordIndex ℓ w))
  rw [← hmap, wordsOfLen_length] at h1
  have hagree : agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) =
      ((wordsOfLen ℓ).filter (fun w =>
        C.eval w == OracleCircuit.lookup y (PNP.ConstructiveKarpLipton.wordIndex ℓ w))).length := by
    have hacc := acceptCount_eq_wordsOfLen_filter ℓ
      (fun w => C.eval w == OracleCircuit.lookup y (PNP.ConstructiveKarpLipton.wordIndex ℓ w))
    unfold acceptCount at hacc
    unfold agreeCount
    exact hacc
  rwa [← hagree] at h1

/-- Explicit Hamming-ball decoder specification for `B2Circuit`s: given `(ℓ, s, r)` and a truth table
`y` within Hamming distance `r` of some size-`≤ s` `B2Circuit` `C`, certifies a `HasKBound` upper
bound `ballCodeLen ℓ s + bitWidth ballSize` (parameterizing the fixed universal ball-unranking
machine overhead cleanly). -/
structure CircuitBallCoder (ℓ s : Nat) where
  circuitCodeBits : Nat
  decodeOverhead : Nat
  encode_close : ∀ (C : B2Circuit) (r : Nat) (y : Word),
    C.WellFormed → C.varCount = ℓ → C.size ≤ s →
    y.length = 2 ^ ℓ → hammingDist (b2TruthTable ℓ C) y ≤ r →
    HasKBound y (circuitCodeBits + decodeOverhead +
      bitWidth ((wordsOfLen (2 ^ ℓ)).filter
        (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ r))).length)

/-- Explicit time-bounded (`bmKt`) Hamming-ball decoder specification for `B2Circuit`s. -/
structure CircuitBallKtCoder (ℓ s : Nat) where
  circuitCodeBits : Nat
  decodeOverhead : Nat
  encode_close_kt : ∀ (C : B2Circuit) (r : Nat) (y : Word),
    C.WellFormed → C.varCount = ℓ → C.size ≤ s →
    y.length = 2 ^ ℓ → hammingDist (b2TruthTable ℓ C) y ≤ r →
    HasBMKtBound y (circuitCodeBits + decodeOverhead +
      bitWidth ((wordsOfLen (2 ^ ℓ)).filter
        (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ r))).length)

/-- **Mild Average-Case Hardness of `R_{K, half}` Truth Tables (`rk_half_certifies_mild_hardness`):**
For `ℓ ≥ 4` (so `2 ^ ℓ = 16 * k` with `k = 2 ^ (ℓ - 4)`), every string `y ∈ R_{K, half}` of length
`2 ^ ℓ` is unconditionally `1/16`-mildly hard (`IsMildlyHardB2 (tableWordToFinFn ℓ y) s (1 / 16)`)
for every `B2Circuit` of size `≤ s` whenever `2 * (coder.circuitCodeBits + coder.decodeOverhead + 1) < 2 ^ (ℓ - 3)`. -/
theorem rk_half_certifies_mild_hardness {ℓ s : Nat} (hℓ : 4 ≤ ℓ)
    (coder : CircuitBallCoder ℓ s)
    (hmargin : 2 * (coder.circuitCodeBits + coder.decodeOverhead + 1) < 2 ^ (ℓ - 3))
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrk : InRK_half y) :
    IsMildlyHardB2 (tableWordToFinFn ℓ y) s (1 / 16) := by
  intro C hCwf hCvc hCsz
  by_contra hge
  push Not at hge
  rw [countVecs_eq_allFinVecs_filter] at hge
  have hagree_eq : ((allFinVecs ℓ).filter (fun x =>
      decide (evalB2Vec C x = tableWordToFinFn ℓ y x))).length =
      agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) := by
    unfold agreeCount
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    rw [evalB2Fin_eq_evalB2Vec]
    cases evalB2Vec C x <;> cases tableWordToFinFn ℓ y x <;> rfl
  rw [hagree_eq] at hge
  let k := 2 ^ (ℓ - 4)
  have hN : 2 ^ ℓ = 16 * k := by
    dsimp only [k]
    have heq : ℓ = (ℓ - 4) + 4 := by omega
    conv_lhs => rw [heq, Nat.pow_add]
    rw [show (2 : Nat) ^ 4 = 16 by decide, Nat.mul_comm]
  have hdist_le : hammingDist (b2TruthTable ℓ C) y ≤ k := by
    have hsum := hammingDist_b2TruthTable_add_agreeCount ℓ C hy
    have hnat : 15 * k ≤ agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) := by
      have hq : ((15 * k : Nat) : ℚ) ≤ (agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) : ℚ) := by
        have hN_q : ((2 ^ ℓ : Nat) : ℚ) = 16 * (k : ℚ) := by exact_mod_cast hN
        have h1 : (1 - (1 : ℚ) / 16) * ((2 ^ ℓ : Nat) : ℚ) = 15 * (k : ℚ) := by
          rw [hN_q]; ring
        rw [h1] at hge
        exact_mod_cast hge
      exact_mod_cast hq
    omega
  have hball := hammingBall_one_sixteenth_card_le k (b2TruthTable ℓ C)
    (by rw [b2TruthTable_length, hN])
  have hbw : bitWidth ((wordsOfLen (2 ^ ℓ)).filter
      (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k))).length ≤ 6 * k + 1 := by
    have hball' : ((wordsOfLen (2 ^ ℓ)).filter
        (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k))).length ≤ 2 ^ (6 * k) := by
      simpa only [hN] using hball
    have hmono := bitWidth_mono hball'
    have hbw_pow : bitWidth (2 ^ (6 * k)) = 6 * k + 1 := by
      unfold bitWidth; rw [UniversalMachineNKt.log2_two_pow]
    omega
  have hkb := coder.encode_close C k y hCwf hCvc hCsz hy hdist_le
  have hiff := inRK_half_iff_not_hasKBound (x := y) (by rw [hy]; exact Nat.one_le_two_pow)
  have hnot := hiff.mp hrk
  apply hnot
  have h2k : 2 ^ (ℓ - 3) = 2 * k := by
    dsimp only [k]
    have heq : ℓ - 3 = (ℓ - 4) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hy_half : (y.length - 1) / 2 = 8 * k - 1 := by
    have hk_pos : 1 ≤ k := Nat.one_le_two_pow
    rw [hy, hN]; omega
  have hle_budget : coder.circuitCodeBits + coder.decodeOverhead +
      bitWidth ((wordsOfLen (2 ^ ℓ)).filter
        (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k))).length ≤ (y.length - 1) / 2 := by
    rw [hy_half]; omega
  exact hasKBound_mono hle_budget hkb

/-- **Strong Average-Case Hardness of `R_{K, c}` Truth Tables (`rk_certifies_avgCase_hardness`):**
For any `invBias ≥ 2`, if `2 ^ ℓ = 2 * (k * invBias)` with `k ≥ invBias * B` and
`coder.circuitCodeBits + coder.decodeOverhead + c + 2 ≤ B`, then EVERY string `y ∈ R_{K, c}` of
length `2 ^ ℓ` unconditionally satisfies `IsAvgCaseHardB2 ℓ s invBias (tableWordToFinFn ℓ y)`. -/
theorem rk_certifies_avgCase_hardness {ℓ s invBias k B c : Nat}
    (hr : 2 ≤ invBias) (hk : invBias * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * invBias))
    (coder : CircuitBallCoder ℓ s)
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + c + 2 ≤ B)
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrk : InRK_c c y) :
    IsAvgCaseHardB2 ℓ s invBias (tableWordToFinFn ℓ y) := by
  intro C hCwf hCvc hCsz hagree
  have hsum := hammingDist_b2TruthTable_add_agreeCount ℓ C hy
  have hdist_le : hammingDist (b2TruthTable ℓ C) y ≤ k * invBias - k := by
    rw [hN] at hagree hsum
    have hmul : 2 * invBias * (k * invBias + k) ≤
        2 * invBias * agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) := by
      have heq : invBias * (2 * (k * invBias)) + 2 * (2 * (k * invBias)) =
          2 * invBias * (k * invBias + 2 * k) := by ring
      have hle2 : 2 * invBias * (k * invBias + k) ≤ 2 * invBias * (k * invBias + 2 * k) := by
        nlinarith
      omega
    have hge : k * invBias + k ≤ agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) :=
      Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  have hball := hammingBall_bias_card_le hr hk (b2TruthTable ℓ C)
    (by rw [b2TruthTable_length, hN])
  have hball_lt : ((wordsOfLen (2 ^ ℓ)).filter
      (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k * invBias - k))).length ≤
      2 ^ (2 ^ ℓ - B) := by
    rw [hN]
    have hBn : B ≤ 2 * (k * invBias) := by
      have : B ≤ invBias * B := Nat.le_mul_of_pos_left B (by omega)
      have : k ≤ k * invBias := Nat.le_mul_of_pos_right k (by omega)
      omega
    have hpow_mul : 2 ^ (2 * (k * invBias) - B) * 2 ^ B = 2 ^ (2 * (k * invBias)) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hBn]
    rw [← hpow_mul] at hball
    exact Nat.le_of_mul_le_mul_right hball (Nat.two_pow_pos B)
  have hbw : bitWidth ((wordsOfLen (2 ^ ℓ)).filter
      (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k * invBias - k))).length ≤
      2 ^ ℓ - B + 1 := by
    have hmono := bitWidth_mono hball_lt
    have hbw_pow : bitWidth (2 ^ (2 ^ ℓ - B)) = 2 ^ ℓ - B + 1 := by
      unfold bitWidth; rw [UniversalMachineNKt.log2_two_pow]
    omega
  have hkb := coder.encode_close C (k * invBias - k) y hCwf hCvc hCsz hy hdist_le
  have hBn : B ≤ 2 ^ ℓ := by
    rw [hN]
    have : B ≤ invBias * B := Nat.le_mul_of_pos_left B (by omega)
    have : k ≤ k * invBias := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hiff := inRK_c_iff_not_hasKBound (c := c) (x := y) (by rw [hy]; omega)
  exact (hiff.mp hrk) (hasKBound_mono (by rw [hy]; omega) hkb)

/-- **Strong Average-Case Hardness of `R_{Kt, c}` Truth Tables (`rkt_certifies_avgCase_hardness`):**
Exact `R_{Kt}` analogue of `rk_certifies_avgCase_hardness`. -/
theorem rkt_certifies_avgCase_hardness {ℓ s invBias k B c : Nat}
    (hr : 2 ≤ invBias) (hk : invBias * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * invBias))
    (coder : CircuitBallKtCoder ℓ s)
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + c + 2 ≤ B)
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrkt : InRKt_c c y) :
    IsAvgCaseHardB2 ℓ s invBias (tableWordToFinFn ℓ y) := by
  intro C hCwf hCvc hCsz hagree
  have hsum := hammingDist_b2TruthTable_add_agreeCount ℓ C hy
  have hdist_le : hammingDist (b2TruthTable ℓ C) y ≤ k * invBias - k := by
    rw [hN] at hagree hsum
    have hmul : 2 * invBias * (k * invBias + k) ≤
        2 * invBias * agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) := by
      have heq : invBias * (2 * (k * invBias)) + 2 * (2 * (k * invBias)) =
          2 * invBias * (k * invBias + 2 * k) := by ring
      have hle2 : 2 * invBias * (k * invBias + k) ≤ 2 * invBias * (k * invBias + 2 * k) := by
        nlinarith
      omega
    have hge : k * invBias + k ≤ agreeCount ℓ (evalB2Fin C) (tableWordToFinFn ℓ y) :=
      Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  have hball := hammingBall_bias_card_le hr hk (b2TruthTable ℓ C)
    (by rw [b2TruthTable_length, hN])
  have hball_lt : ((wordsOfLen (2 ^ ℓ)).filter
      (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k * invBias - k))).length ≤
      2 ^ (2 ^ ℓ - B) := by
    rw [hN]
    have hBn : B ≤ 2 * (k * invBias) := by
      have : B ≤ invBias * B := Nat.le_mul_of_pos_left B (by omega)
      have : k ≤ k * invBias := Nat.le_mul_of_pos_right k (by omega)
      omega
    have hpow_mul : 2 ^ (2 * (k * invBias) - B) * 2 ^ B = 2 ^ (2 * (k * invBias)) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hBn]
    rw [← hpow_mul] at hball
    exact Nat.le_of_mul_le_mul_right hball (Nat.two_pow_pos B)
  have hbw : bitWidth ((wordsOfLen (2 ^ ℓ)).filter
      (fun w => decide (hammingDist (b2TruthTable ℓ C) w ≤ k * invBias - k))).length ≤
      2 ^ ℓ - B + 1 := by
    have hmono := bitWidth_mono hball_lt
    have hbw_pow : bitWidth (2 ^ (2 ^ ℓ - B)) = 2 ^ ℓ - B + 1 := by
      unfold bitWidth; rw [UniversalMachineNKt.log2_two_pow]
    omega
  have hkt := coder.encode_close_kt C (k * invBias - k) y hCwf hCvc hCsz hy hdist_le
  have hBn : B ≤ 2 ^ ℓ := by
    rw [hN]
    have : B ≤ invBias * B := Nat.le_mul_of_pos_left B (by omega)
    have : k ≤ k * invBias := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hiff := inRKt_c_iff_not_hasBMKtBound (c := c) (x := y) (by rw [hy]; omega)
  exact (hiff.mp hrkt) (UniversalMachineNKt.hasBMKtBound_mono (by rw [hy]; omega) hkt)

/-- **Bridge to `ParallelKtAndWeakProofBarrier`: `R_{K, 1}` as a `OneSidedKPGapApproximator`:**
Whenever every `n`-variable `C`-truth table of size `≤ s n` has `K_U < 2 ^ n - 1` from `n₀` onward,
`fun _ y => rkGapBool 1 y` is a `OneSidedKPGapApproximator C s (fun _ => 2)` (zero false positives
on small-`KP` tables, density `≥ 1/2` on random truth tables). -/
theorem rk1_is_oneSided_kp_gap_approximator (C : ParallelCircuitClass) (s : Nat → Nat)
    (n₀ : Nat) (hsmall : ∀ n ≥ n₀, ∀ y : Word, y.length = 2 ^ n →
      HasSmallKP C (s n) y → HasKBound y (2 ^ n - 2)) :
    OneSidedKPGapApproximator C s (fun _ => 2) (fun _ y => rkGapBool 1 y) := by
  refine ⟨⟨max n₀ 1, fun n hn y hy hkp => ?_⟩, fun n => ?_⟩
  · have hn1 : 1 ≤ n := by omega
    have h2n : 2 ≤ 2 ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn1
      simpa using this
    have hkb := hsmall n (by omega) y hy hkp
    have hnot : ¬ InRK_c 1 y := by
      rw [inRK_c_iff_not_hasKBound (by rw [hy]; omega), hy]
      exact fun h => h hkb
    cases hb : rkGapBool 1 y
    · exact hb
    · exact absurd ((rkGapBool_eq_true_iff 1 y).mp hb) hnot
  · change 2 ^ (2 ^ n) ≤ 2 * ((wordsOfLen (2 ^ n)).filter (rkGapBool 1)).length
    cases n with
    | zero =>
        have hall : (wordsOfLen 1).filter (rkGapBool 1) = wordsOfLen 1 := by
          apply List.filter_eq_self.mpr
          intro w hw
          have hlen : w.length = 1 := (mem_wordsOfLen_iff 1 w).mp hw
          exact (rkGapBool_eq_true_iff 1 w).mpr (fun p _ _ => by omega)
        simp only [Nat.pow_zero]
        rw [hall, wordsOfLen_length]
        decide
    | succ k =>
        have h2n : 2 ≤ 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          simpa using this
        have hd := inRK_gap1_density_gt_half (2 ^ (k + 1)) h2n
        have hpow : 2 ^ (2 ^ (k + 1)) = 2 * 2 ^ (2 ^ (k + 1) - 1) := by
          have heq : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
          conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
        omega

/-- **Unconditional `PromiseBPP` Derandomization from an `R_{K, c}`-Certified Truth Table
(`rk_certified_table_derandomizes_promiseBPP`):**
Given any `(ℓ, a)`-design `S` and any `R_{K, c}`-certified `2 ^ ℓ`-bit string `y` meeting the
ball-coder slack bound, `derandBPP n d m (nwGen S (tableWordToFinFn ℓ y))` deterministically
decides every size-`s` `IsPromiseBPPCircuit` on `m` random bits. -/
theorem rk_certified_table_derandomizes_promiseBPP
    {n m d ℓ a s k B c : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (hk : (6 * m) * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * (6 * m)))
    (coder : CircuitBallCoder ℓ (s + 3 * m * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + c + 2 ≤ B)
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrk : InRK_c c y)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L) :
    ∀ x : Fin n → Bool, prom x →
      derandBPP n d m (nwGen S (tableWordToFinFn ℓ y)) C x = L x :=
  nw_hardness_derandomizes_circuit_bpp hm hDes
    (rk_certifies_avgCase_hardness (by omega) hk hN coder hmargin hy hrk) hCsz hBPP

/-- **Unconditional `PromiseBPP` Derandomization from an `R_{Kt, c}`-Certified Truth Table
(`rkt_certified_table_derandomizes_promiseBPP`).** -/
theorem rkt_certified_table_derandomizes_promiseBPP
    {n m d ℓ a s k B c : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (hk : (6 * m) * B ≤ k) (hN : 2 ^ ℓ = 2 * (k * (6 * m)))
    (coder : CircuitBallKtCoder ℓ (s + 3 * m * 2 ^ a))
    (hmargin : coder.circuitCodeBits + coder.decodeOverhead + c + 2 ≤ B)
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrkt : InRKt_c c y)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L) :
    ∀ x : Fin n → Bool, prom x →
      derandBPP n d m (nwGen S (tableWordToFinFn ℓ y)) C x = L x :=
  nw_hardness_derandomizes_circuit_bpp hm hDes
    (rkt_certifies_avgCase_hardness (by omega) hk hN coder hmargin hy hrkt) hCsz hBPP

/-- Split a flattened `(k * ℓ)`-bit vector into a `k`-tuple of `ℓ`-bit vectors, inverting
`concatVecs`. -/
def splitVec (k ℓ : Nat) (v : Fin (k * ℓ) → Bool) : Fin k → Fin ℓ → Bool :=
  fun i j => v ⟨i.val * ℓ + j.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hmul : (i.val + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right ℓ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

private theorem concatVecs_splitVec (k ℓ : Nat) (v : Fin (k * ℓ) → Bool) :
    concatVecs (splitVec k ℓ v) = v := by
  funext idx
  dsimp only [concatVecs, splitVec]
  congr 1
  apply Fin.ext
  have hℓ : 0 < ℓ := by
    cases ℓ with
    | zero => exact absurd idx.isLt (by simp)
    | succ m => exact Nat.succ_pos m
  have hdiv := Nat.div_add_mod idx.val ℓ
  rw [Nat.mul_comm] at hdiv
  exact hdiv

private theorem splitVec_concatVecs (k ℓ : Nat) (xs : Fin k → Fin ℓ → Bool) :
    splitVec k ℓ (concatVecs xs) = xs := by
  funext i j
  dsimp only [splitVec, concatVecs]
  have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hdiv : (i.val * ℓ + j.val) / ℓ = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * ℓ + j.val) % ℓ = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- **Yao-XOR Amplification Bridge (`rk_half_xor_is_avgCaseHardB2`):**
Combining `rk_half_certifies_mild_hardness` (`δ = 1/16`) with
`YaoXORAndImpagliazzoHardcore.yao_xor_lemma`, the `k`-fold XOR of any `R_{K, half}`-certified
truth table `y` of length `2 ^ ℓ` is `IsAvgCaseHardB2 (k * ℓ) s invBias` whenever
`(15 / 16 : ℚ) ^ k + ε < 1 / invBias`. -/
theorem rk_half_xor_is_avgCaseHardB2 {ℓ k s invBias : Nat} (hℓ : 4 ≤ ℓ) (hinv : 1 ≤ invBias)
    {ε : ℚ} (hε0 : 0 < ε) (hamp : ((15 : ℚ) / 16) ^ k + ε < 1 / (invBias : ℚ))
    (coder : CircuitBallCoder ℓ
      (majorityCircuitSizeBound (impagliazzoRounds ε (1 / 16)) s))
    (hmargin : 2 * (coder.circuitCodeBits + coder.decodeOverhead + 1) < 2 ^ (ℓ - 3))
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrk : InRK_half y) :
    IsAvgCaseHardB2 (k * ℓ) s invBias
      (fun v => xorFold (tableWordToFinFn ℓ y) (splitVec k ℓ v)) := by
  have hmild := rk_half_certifies_mild_hardness hℓ coder hmargin hy hrk
  intro C hCwf hCvc hCsz hge
  have hyao := yao_xor_lemma (n := ℓ) (k := k) (s := s) (δ := 1 / 16) (ε := ε)
    (by norm_num) (by norm_num) hε0 hmild hCwf hCvc hCsz
  have hcount_eq : agreeCount (k * ℓ) (evalB2Fin C)
      (fun v => xorFold (tableWordToFinFn ℓ y) (splitVec k ℓ v)) =
      countTuples k ℓ (fun xs =>
        decide (evalB2Vec C (concatVecs xs) = xorFold (tableWordToFinFn ℓ y) xs)) := by
    unfold agreeCount countTuples
    apply Nat.le_antisymm
    · refine nodup_length_le_of_inj (splitVec k ℓ) ((allFinVecs_nodup (k * ℓ)).filter _) ?_ ?_
      · intro v hv
        have hpred := (List.mem_filter.mp hv).2
        refine List.mem_filter.mpr ⟨mem_allTuples (splitVec k ℓ v), ?_⟩
        rw [concatVecs_splitVec, ← evalB2Fin_eq_evalB2Vec]
        simpa [beq_iff_eq] using hpred
      · intro v₁ _ v₂ _ heq
        have := congrArg concatVecs heq
        rwa [concatVecs_splitVec, concatVecs_splitVec] at this
    · refine nodup_length_le_of_inj concatVecs ((allTuples_nodup k ℓ).filter _) ?_ ?_
      · intro xs hxs
        have hpred := (List.mem_filter.mp hxs).2
        refine List.mem_filter.mpr ⟨mem_allFinVecs (k * ℓ) (concatVecs xs), ?_⟩
        dsimp only
        rw [splitVec_concatVecs, evalB2Fin_eq_evalB2Vec]
        simpa [beq_iff_eq] using hpred
      · intro xs₁ _ xs₂ _ heq
        have := congrArg (splitVec k ℓ) heq
        rwa [splitVec_concatVecs, splitVec_concatVecs] at this
  rw [hcount_eq] at hge
  have hpow_eq : (2 ^ ℓ) ^ k = 2 ^ (k * ℓ) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hge_q : ((invBias * 2 ^ (k * ℓ) + 2 * 2 ^ (k * ℓ) : Nat) : ℚ) ≤
      ((2 * invBias * countTuples k ℓ (fun xs =>
        decide (evalB2Vec C (concatVecs xs) = xorFold (tableWordToFinFn ℓ y) xs)) : Nat) : ℚ) := by
    exact_mod_cast hge
  have hpow_q : (((2 ^ ℓ) ^ k : Nat) : ℚ) = ((2 ^ (k * ℓ) : Nat) : ℚ) := by exact_mod_cast hpow_eq
  rw [hpow_q] at hyao
  have h15 : (1 - (1 : ℚ) / 16) = 15 / 16 := by norm_num
  rw [h15] at hyao
  have hpos_pow : (0 : ℚ) < ((2 ^ (k * ℓ) : Nat) : ℚ) := by exact_mod_cast Nat.two_pow_pos (k * ℓ)
  have hpos_inv : (0 : ℚ) < (invBias : ℚ) := by exact_mod_cast hinv
  have hstrict : (1 / 2 + ((15 : ℚ) / 16) ^ k + ε) < (1 / 2 + 1 / (invBias : ℚ)) := by linarith
  have hmul_strict := mul_lt_mul_of_pos_right hstrict hpos_pow
  have hbound_lt : (countTuples k ℓ (fun xs =>
      decide (evalB2Vec C (concatVecs xs) = xorFold (tableWordToFinFn ℓ y) xs)) : ℚ) <
      (1 / 2 + 1 / (invBias : ℚ)) * ((2 ^ (k * ℓ) : Nat) : ℚ) := lt_of_le_of_lt hyao hmul_strict
  have hcancel : (2 * (invBias : ℚ)) *
      (countTuples k ℓ (fun xs =>
        decide (evalB2Vec C (concatVecs xs) = xorFold (tableWordToFinFn ℓ y) xs)) : ℚ) <
      (2 * (invBias : ℚ)) * ((1 / 2 + 1 / (invBias : ℚ)) * ((2 ^ (k * ℓ) : Nat) : ℚ)) :=
    mul_lt_mul_of_pos_left hbound_lt (by positivity)
  have hsimp : (2 * (invBias : ℚ)) * ((1 / 2 + 1 / (invBias : ℚ)) * ((2 ^ (k * ℓ) : Nat) : ℚ)) =
      (invBias : ℚ) * ((2 ^ (k * ℓ) : Nat) : ℚ) + 2 * ((2 ^ (k * ℓ) : Nat) : ℚ) := by
    field_simp [ne_of_gt hpos_inv]
  push_cast at hge_q hcancel hsimp
  linarith

/-- **Unconditional `PromiseBPP` Derandomization from an `R_{K, half}`-Certified Truth Table via
Yao's XOR Lemma (`rk_half_certified_table_derandomizes_promiseBPP_via_xor`):**
Any `R_{K, half}`-certified `2 ^ ℓ`-bit string `y` amplified by `k`-fold XOR (`xorFold`) plugs
directly into `nw_hardness_derandomizes_circuit_bpp` to deterministically simulate every size-`s`
`IsPromiseBPPCircuit` on `m` random bits. -/
theorem rk_half_certified_table_derandomizes_promiseBPP_via_xor
    {n m d ℓ k a s : Nat} (hm : 1 ≤ m) (hℓ : 4 ≤ ℓ)
    {ε : ℚ} (hε0 : 0 < ε) (hamp : ((15 : ℚ) / 16) ^ k + ε < 1 / ((6 * m : Nat) : ℚ))
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d (k * ℓ) a S)
    (coder : CircuitBallCoder ℓ
      (majorityCircuitSizeBound (impagliazzoRounds ε (1 / 16)) (s + 3 * m * 2 ^ a)))
    (hmargin : 2 * (coder.circuitCodeBits + coder.decodeOverhead + 1) < 2 ^ (ℓ - 3))
    {y : Word} (hy : y.length = 2 ^ ℓ) (hrk : InRK_half y)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L) :
    ∀ x : Fin n → Bool, prom x →
      derandBPP n d m (nwGen S (fun v => xorFold (tableWordToFinFn ℓ y) (splitVec k ℓ v))) C x =
        L x :=
  nw_hardness_derandomizes_circuit_bpp hm hDes
    (rk_half_xor_is_avgCaseHardB2 hℓ (by omega) hε0 hamp coder hmargin hy hrk) hCsz hBPP

end PNP.ABKMRGeneratorDistinguisherFromRK
