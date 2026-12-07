/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFK89InstanceHidingModelCore
import PNP.FeigenbaumFortnowPHCollapseTheorem
import Mathlib.Data.Nat.Log

/-!
# Abadi–Feigenbaum–Kilian (1989): Impossibility of `NP`-Hard `1`-Oracle Instance-Hiding and `PH = Σ₃ᵖ` Collapse

This module formalizes the flagship complexity-theoretic impossibility theorems of
Martín Abadi, Joan Feigenbaum, and Joe Kilian, *"On hiding information from an oracle"*,
*Journal of Computer and System Sciences* **39**(1):21–50, 1989
(`doi:10.1016/0022-0000(89)90018-4`, Section 4):

1. **Clocked `BinaryMachine` `1`-Oracle Instance-Hiding Schemes (`PolyTimeOneOracleIH`):**
   - Models a polynomial-time client `(E, D)` compiled in `CorePolyTimeFn` querying an unbounded
     polynomial-answer-length oracle `B`, with exact `L`-hiding over uniform `rLen |x|`-bit coins
     and bounded reconstruction error `≤ 1/3` (covering `≤ 1/4` and exact `0`-error schemes).
   - Specializes to canonical length-only hiding (`PolyTimeLengthHidingIH`) and `O(log n)`-bit
     leakage (`PolyTimeLogLeakageIH`), and bridges directly to `AFK89InstanceHidingModelCore.OneOracleIH`.
2. **Exact (`0`-Error) `1`-Oracle Length-Hiding ⇒ `NP/poly ∩ coNP/poly`
   (`afk89_exact_one_oracle_hiding_in_np_inter_conp_poly`):**
   - A single fixed query-answer advice pair `(q₀, B q₀)` suffices for all inputs of length `n`.
3. **Word-Level Pairwise-Independent Toeplitz Hashing (`toeplitzWordHash`):**
   - Constructs a `CorePolyTimeFn`-compiled `𝔽₂` affine Toeplitz hash family over bitstrings,
     proving exact `1`-universality, exact `2`-universality via upper-triangular pivot uniqueness,
     pure-`Nat` Bonferroni hit-probability bounds, and `16`-trial `OR` amplification (`2/3` vs `1/3`).
4. **Product-Fiber Majority Amplification & Advice Compression (`afk89_exists_good_advice_tuple`):**
   - Amplifies bounded-error `1`-oracle reconstruction over `t = 16 * (n + 6)` independent coins
     using `BogdanovTrevisanAMDerandCore.blockCount_expMoment_ub`, exploits exact fiber-size
     invariance `|F(x, q⃗)| = |F(x₀, q⃗)|` from `L`-hiding, and applies a Markov–union pigeonhole
     argument to produce a single fixed advice tuple `(q⃗*, B(q⃗*), m)` per `(n, ℓ)` bucket with
     `15/16` vs. `1/16` fiber-majority separation across every `x` in the bucket.
5. **Flagship Collapse Theorems (`afk89_one_oracle_hiding_in_am_inter_coam_poly`,
   `afk89_log_leakage_in_am_inter_coam_poly`, `afk89_np_hard_one_oracle_hiding_implies_ph_sigma3`,
   `afk89_np_hard_log_leakage_implies_ph_sigma3`, and `afk89_ph_noncollapse_implies_no_np_hard_hiding`):**
   - Proves that every language admitting a `1`-oracle length-hiding (or `O(log n)`-leakage)
     bounded-error instance-hiding scheme lies in `AM/poly ∩ coAM/poly` (`InCoreAMPoly f ∧
     InCoreCoAMPoly f`) and hence in `NP/poly ∩ coNP/poly` (`InNPPoly f ∧ InCoNPPoly f`).
   - Concludes via Yap's (1983) theorem and `SecondOrderPHHierarchy.PHCollapse` that if ANY
     `NP`-hard language admits such a scheme, then `coNP ⊆ NP/poly`, `satWord ∈ coNP/poly`, and
     the entire clocked Polynomial Hierarchy collapses to the third level (`PH = Σ₃ᵖ = Π₃ᵖ`).
-/

set_option autoImplicit false

namespace PNP.AFK89NoNPHardHidingAndPHCollapseCore

open PNP.AFK89InstanceHidingModelCore (FinDist queryDist HidesExcept OneOracleIH)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP core_unaryLe unaryLe unaryLe_eq
  core_boundedIndexFold core_unaryId)
open PNP.UniversalMachineNKt (inBM_NP_satWord)
open PNP.PolyTimeTransducerBridge (inBM_NP_cookLevin_reduction)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly InCoreAMPoly InCoreCoAMPoly
  inCoreAMPoly_implies_inNPPoly blockCount blockCount_expMoment_ub blockCount_add_neg
  wordsOfLen_add_eq_flatMap core_polyUnary core_andBit core_orBit core_notBit core_eqBit
  bt_sum_flatMap_nat bt_sum_mul_const_nat bt_sum_const_mul_nat)
open PNP.SecondOrderBoundedArith (encodeVarWord decodeVarWord encodeVarWord_length
  decodeVarWord_encodeVarWord core_decodeVarWord)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH slotDecode allWordsOfLen
  mem_allWordsOfLen_iff core_take core_drop core_lenLe core_headBool core_lenEq)
open PNP.SecondOrderPHHierarchy.PHCollapse (ph_collapse_of_piP_subset)
open PNP.YapThirdLevelCollapseCore (InBM_Pi3 satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3
  satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3)
open PNP.ClockedAlternationCore (InBM_Sigma3)
open PNP.FeigenbaumFortnowPHCollapseTheorem (CorePolyTimeReduces IsNPManyOneComplete
  satWord_isNPManyOneComplete inNPPoly_precomp inCoNPPoly_precomp inCoreAMPoly_precomp
  inBM_Sigma3_iff_inBM_SigmaP3 inBM_Pi3_iff_inBM_PiP3)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_consBit_of core_fst core_snd core_fst_of core_snd_of
  core_comp core_pair core_append core_iteBool core_unaryLenMul)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.SATCertificate (satWord)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Clocked `BinaryMachine` `1`-Oracle Instance-Hiding Schemes -/

/-- A polynomial-time `1`-oracle instance-hiding scheme for `f : Word → Bool` with leakage
function `L : Word → Word`, bounded reconstruction error `≤ 1/3`, and exact `L`-hiding over
uniform `rLen |x|`-bit coins (AFK89 Definitions 2.1–2.4). -/
structure PolyTimeOneOracleIH (f : Word → Bool) (L : Word → Word) where
  -- Query generator `E (pairWord x r)`.
  E : Word → Word
  -- Reconstruction algorithm `D (pairWord (pairWord x r) a)` returning `[true]` or `[false]`.
  D : Word → Word
  -- Unbounded oracle `B : Word → Word`.
  B : Word → Word
  -- Randomness length polynomial coefficient `cr` (`rLen n = cr * (n + 1) ^ kr`).
  cr : Nat
  -- Randomness length polynomial exponent `kr`.
  kr : Nat
  -- Oracle answer-length polynomial coefficient `ca`.
  ca : Nat
  -- Oracle answer-length polynomial exponent `ka`.
  ka : Nat
  -- `E` is polynomial-time computable in `CorePolyTimeFn`.
  hE : CorePolyTimeFn E
  -- `D` is polynomial-time computable in `CorePolyTimeFn`.
  hD : CorePolyTimeFn D
  -- Oracle answers have polynomially bounded bit-length.
  hB_len : ∀ q : Word, (B q).length ≤ ca * (q.length + 1) ^ ka
  -- Exact `L`-hiding: inputs of equal length and equal `L`-value induce identical query counts.
  hides : ∀ (x y q : Word), x.length = y.length → L x = L y →
    ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
      decide (E (pairWord x r) = q)).length =
    ((wordsOfLen (cr * (y.length + 1) ^ kr)).filter fun r =>
      decide (E (pairWord y r) = q)).length
  -- Bounded-error correctness (`≤ 1/3`, covering `≤ 1/4` and exact `0`-error schemes).
  correct : ∀ x : Word,
    3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
      !(decide (D (pairWord (pairWord x r) (B (E (pairWord x r)))) = [f x]))).length ≤
      2 ^ (cr * (x.length + 1) ^ kr)

/-- Randomness length `rLen n = cr * (n + 1) ^ kr` of a `PolyTimeOneOracleIH` scheme. -/
def PolyTimeOneOracleIH.rLen {f : Word → Bool} {L : Word → Word}
    (S : PolyTimeOneOracleIH f L) (n : Nat) : Nat :=
  S.cr * (n + 1) ^ S.kr

/-- Exact (`0`-error) polynomial-time `1`-oracle instance-hiding scheme. -/
structure ExactPolyTimeOneOracleIH (f : Word → Bool) (L : Word → Word)
    extends PolyTimeOneOracleIH f L where
  -- Zero reconstruction error on every coin string `r` of length `rLen |x|`.
  exact : ∀ (x r : Word), r.length = cr * (x.length + 1) ^ kr →
    D (pairWord (pairWord x r) (B (E (pairWord x r)))) = [f x]

/-- Canonical length-only-hiding `1`-oracle scheme (leaks only input length `|x|`). -/
def PolyTimeLengthHidingIH (f : Word → Bool) : Prop :=
  Nonempty (PolyTimeOneOracleIH f (fun _ => []))

/-- Exact (`0`-error) length-only-hiding `1`-oracle scheme. -/
def ExactPolyTimeLengthHidingIH (f : Word → Bool) : Prop :=
  Nonempty (ExactPolyTimeOneOracleIH f (fun _ => []))

/-- `O(log n)`-leakage `1`-oracle instance-hiding scheme: `L` is `CorePolyTimeFn`-computable
with `(L x).length ≤ c * Nat.log 2 (x.length + 1) + d`. -/
def PolyTimeLogLeakageIH (f : Word → Bool) : Prop :=
  ∃ (L : Word → Word) (c d : Nat),
    CorePolyTimeFn L ∧
    (∀ x : Word, (L x).length ≤ c * Nat.log 2 (x.length + 1) + d) ∧
    Nonempty (PolyTimeOneOracleIH f L)

/-- Every length-hiding scheme is an `O(log n)`-leakage scheme with `c = 0, d = 0`. -/
theorem lengthHiding_to_logLeakage {f : Word → Bool} (h : PolyTimeLengthHidingIH f) :
    PolyTimeLogLeakageIH f :=
  ⟨fun _ => [], 0, 0, core_const [], fun _ => by simp, h⟩

/-- Helper: `wordsOfLen m` is always nonempty (`List.replicate m false ∈ wordsOfLen m`). -/
theorem wordsOfLen_ne_nil (m : Nat) : wordsOfLen m ≠ [] :=
  List.ne_nil_of_mem ((mem_wordsOfLen_iff m (List.replicate m false)).mpr (List.length_replicate))

/-- Bridge from a clocked `PolyTimeOneOracleIH f L` scheme to the abstract `FinDist`-based
`OneOracleIH f (fun x => (x.length, L x)) (1 / 3)` model of `AFK89InstanceHidingModelCore`. -/
def polyTimeOneOracleIH_to_oneOracleIH {f : Word → Bool} {L : Word → Word}
    (S : PolyTimeOneOracleIH f L) :
    OneOracleIH f (fun x => (x.length, L x)) (1 / 3) where
  R := Word
  Q := Word
  A := Word
  decQ := inferInstance
  ρ := fun x => FinDist.uniformList (wordsOfLen (S.rLen x.length)) (wordsOfLen_ne_nil _)
  E := fun x r => S.E (pairWord x r)
  B := S.B
  D := fun x r a => decide (S.D (pairWord (pairWord x r) a) = [true])
  correct := fun x => by
    let ws := wordsOfLen (S.rLen x.length)
    have hws_len : ws.length = 2 ^ (S.rLen x.length) := wordsOfLen_length (S.rLen x.length)
    have hpos : (0 : ℚ) < ((2 ^ (S.rLen x.length) : Nat) : ℚ) :=
      Nat.cast_pos (α := ℚ).mpr (Nat.two_pow_pos (S.rLen x.length))
    rw [FinDist.eventProb_uniformList, hws_len]
    let P : Word → Bool := fun r =>
      decide (decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [true]) = f x)
    let Q : Word → Bool := fun r =>
      decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f x])
    have hQ_imp_P : ∀ r, Q r = true → P r = true := by
      intro r hQ
      dsimp only [Q, P] at hQ ⊢
      rw [decide_eq_true_eq] at hQ ⊢
      rw [hQ]
      cases f x <;> decide
    have hle : (ws.filter Q).length ≤ (ws.filter P).length := by
      clear hws_len hpos
      induction ws with
      | nil => simp
      | cons a as ih =>
          cases hQa : Q a with
          | false =>
              cases hPa : P a <;> simp [hQa, hPa] <;> omega
          | true =>
              have hPa := hQ_imp_P a hQa
              simp [hQa, hPa, ih]
    have hsum : (ws.filter Q).length + (ws.filter (fun r => !(Q r))).length = ws.length := by
      clear hle hQ_imp_P hws_len hpos
      induction ws with
      | nil => simp
      | cons a as ih =>
          cases hQa : Q a <;> simp [hQa] <;> omega
    have herr : 3 * (ws.filter (fun r => !(Q r))).length ≤ 2 ^ (S.rLen x.length) := S.correct x
    have hgood : 2 * 2 ^ (S.rLen x.length) ≤ 3 * (ws.filter P).length := by
      rw [hws_len] at hsum; omega
    have hgoodQ : (2 : ℚ) * ((2 ^ (S.rLen x.length) : Nat) : ℚ) ≤
        3 * ((ws.filter P).length : ℚ) := by
      exact_mod_cast hgood
    rw [le_div_iff₀ hpos]
    linarith
  hides := fun x y hxy q => by
    rcases Prod.mk.inj hxy with ⟨hlen, hL⟩
    simp only [queryDist, FinDist.prob_map, FinDist.eventProb_uniformList, wordsOfLen_length,
      PolyTimeOneOracleIH.rLen]
    have hcnt := S.hides x y q hlen hL
    rw [hcnt, hlen]

/-! ## Section 2: Warmup — Exact (`0`-Error) `1`-Oracle Length-Hiding ⇒ `NP/poly ∩ coNP/poly` -/

/-- Helper: extracting the polynomial length bound from any `CorePolyTimeFn`. -/
theorem corePolyTimeFn_len_bound {g : Word → Word} (hg : CorePolyTimeFn g) :
    ∃ c k : Nat, ∀ u : Word, (g u).length ≤ c * (u.length + 1) ^ k := by
  rcases hg with ⟨w⟩
  exact ⟨w.coeff, w.deg, w.len_le⟩

/-- Helper: `InNPPoly` for a fixed target bit `target : Bool` from an exact `0`-error
length-hiding `1`-oracle scheme (single query-answer advice `(q₀, B q₀)`). -/
private theorem afk89_exact_one_oracle_target_in_npPoly {f : Word → Bool}
    (S : ExactPolyTimeOneOracleIH f (fun _ => [])) (target : Bool) :
    InNPPoly (fun x => decide (f x = target)) := by
  let x₀ (n : Nat) : Word := List.replicate n false
  let r₀ (n : Nat) : Word := List.replicate (S.cr * (n + 1) ^ S.kr) false
  let q₀ (n : Nat) : Word := S.E (pairWord (x₀ n) (r₀ n))
  let adv (n : Nat) : Word := pairWord (q₀ n) (S.B (q₀ n))
  obtain ⟨cE, kE, hElen⟩ := corePolyTimeFn_len_bound S.hE
  -- Polynomial length bound for `adv n`:
  have hadv_len : ∃ ca' ka' : Nat, ∀ n : Nat, (adv n).length ≤ ca' * (n + 1) ^ ka' := by
    let kP := max 1 S.kr
    let cP' := 4 + S.cr
    have hpair_le' : ∀ n : Nat, (pairWord (x₀ n) (r₀ n)).length + 1 ≤ cP' * (n + 1) ^ kP := by
      intro n
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h1 : n ≤ (n + 1) ^ kP :=
        le_trans (Nat.le_succ n) (Nat.le_self_pow (by dsimp only [kP]; omega) (n + 1))
      have h2 : (n + 1) ^ S.kr ≤ (n + 1) ^ kP := Nat.pow_le_pow_right hn1 (le_max_right _ _)
      have h3 : 1 ≤ (n + 1) ^ kP := Nat.one_le_pow kP (n + 1) hn1
      have hpl : (pairWord (x₀ n) (r₀ n)).length = 2 * n + 1 + S.cr * (n + 1) ^ S.kr := by
        rw [pairWord_length, List.length_replicate, List.length_replicate]; omega
      have hr : S.cr * (n + 1) ^ S.kr ≤ S.cr * (n + 1) ^ kP := Nat.mul_le_mul_left _ h2
      dsimp only [cP']
      calc (pairWord (x₀ n) (r₀ n)).length + 1
          = 2 * n + S.cr * (n + 1) ^ S.kr + 2 := by omega
        _ ≤ 2 * (n + 1) ^ kP + S.cr * (n + 1) ^ kP + 2 * (n + 1) ^ kP := by omega
        _ = (4 + S.cr) * (n + 1) ^ kP := by ring
    let cQ := cE * cP' ^ kE + 1
    let kQ := kP * kE
    have hq_le : ∀ n : Nat, (q₀ n).length + 1 ≤ cQ * (n + 1) ^ kQ := by
      intro n
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h1 : 1 ≤ (n + 1) ^ kQ := Nat.one_le_pow kQ (n + 1) hn1
      have hE' := hElen (pairWord (x₀ n) (r₀ n))
      have hpow : ((pairWord (x₀ n) (r₀ n)).length + 1) ^ kE ≤
          cP' ^ kE * (n + 1) ^ kQ := by
        calc ((pairWord (x₀ n) (r₀ n)).length + 1) ^ kE
            ≤ (cP' * (n + 1) ^ kP) ^ kE := Nat.pow_le_pow_left (hpair_le' n) kE
          _ = cP' ^ kE * (n + 1) ^ kQ := by rw [Nat.mul_pow, ← Nat.pow_mul]
      have hmul : cE * ((pairWord (x₀ n) (r₀ n)).length + 1) ^ kE ≤
          (cE * cP' ^ kE) * (n + 1) ^ kQ := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cE hpow
      dsimp only [q₀, cQ]
      calc (S.E (pairWord (x₀ n) (r₀ n))).length + 1
          ≤ (cE * cP' ^ kE) * (n + 1) ^ kQ + 1 * (n + 1) ^ kQ := by omega
        _ = (cE * cP' ^ kE + 1) * (n + 1) ^ kQ := by ring
    let kA := max kQ (kQ * S.ka)
    refine ⟨2 * cQ + S.ca * cQ ^ S.ka + 1, kA, fun n => ?_⟩
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : 1 ≤ (n + 1) ^ kA := Nat.one_le_pow kA (n + 1) hn1
    have hq1 : (q₀ n).length ≤ cQ * (n + 1) ^ kA := by
      have hp : (n + 1) ^ kQ ≤ (n + 1) ^ kA := Nat.pow_le_pow_right hn1 (le_max_left _ _)
      have := hq_le n
      have := Nat.mul_le_mul_left cQ hp
      omega
    have hB1 : (S.B (q₀ n)).length ≤ (S.ca * cQ ^ S.ka) * (n + 1) ^ kA := by
      have hB := S.hB_len (q₀ n)
      have hpow : ((q₀ n).length + 1) ^ S.ka ≤ cQ ^ S.ka * (n + 1) ^ (kQ * S.ka) := by
        calc ((q₀ n).length + 1) ^ S.ka
            ≤ (cQ * (n + 1) ^ kQ) ^ S.ka := Nat.pow_le_pow_left (hq_le n) S.ka
          _ = cQ ^ S.ka * (n + 1) ^ (kQ * S.ka) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      have hp : (n + 1) ^ (kQ * S.ka) ≤ (n + 1) ^ kA :=
        Nat.pow_le_pow_right hn1 (le_max_right _ _)
      have hpow2 : ((q₀ n).length + 1) ^ S.ka ≤ cQ ^ S.ka * (n + 1) ^ kA :=
        hpow.trans (Nat.mul_le_mul_left _ hp)
      exact hB.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S.ca hpow2)
    have hadv_eq : (adv n).length = 2 * (q₀ n).length + 1 + (S.B (q₀ n)).length := by
      dsimp only [adv]; rw [pairWord_length]; omega
    calc (adv n).length
        = 2 * (q₀ n).length + 1 + (S.B (q₀ n)).length := hadv_eq
      _ ≤ 2 * (cQ * (n + 1) ^ kA) + 1 * (n + 1) ^ kA + (S.ca * cQ ^ S.ka) * (n + 1) ^ kA := by
          omega
      _ = (2 * cQ + S.ca * cQ ^ S.ka + 1) * (n + 1) ^ kA := by ring
  obtain ⟨ca', ka', hadv_bd⟩ := hadv_len
  -- Verifier V(pairWord (pairWord x a) r):
  let V : Word → Word := fun z =>
    let x := fstWord (fstWord z)
    let a := sndWord (fstWord z)
    let r := sndWord z
    let rLen := S.cr * (x.length + 1) ^ S.kr
    [decide (r.length = rLen) &&
     decide (S.E (pairWord x r) = fstWord a) &&
     decide (S.D (pairWord (pairWord x r) (sndWord a)) = [target])]
  have hV_core : CorePolyTimeFn V := by
    have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of core_fst
    have ha : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
    have hr : CorePolyTimeFn (fun z => sndWord z) := core_snd
    have hrLenU : CorePolyTimeFn (fun z =>
        List.replicate (S.cr * ((fstWord (fstWord z)).length + 1) ^ S.kr) true) :=
      core_polyUnary S.cr S.kr hx
    have hc1 : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length = S.cr * ((fstWord (fstWord z)).length + 1) ^ S.kr)]) :=
      (core_lenEq hr hrLenU).of_eq fun z => by simp [List.length_replicate]
    have hxr := core_pair hx hr
    have hc2 : CorePolyTimeFn (fun z =>
        [decide (S.E (pairWord (fstWord (fstWord z)) (sndWord z)) = fstWord (sndWord (fstWord z)))]) :=
      core_eqBit (core_comp S.hE hxr) (core_fst_of ha)
    have hc3 : CorePolyTimeFn (fun z =>
        [decide (S.D (pairWord (pairWord (fstWord (fstWord z)) (sndWord z))
          (sndWord (sndWord (fstWord z)))) = [target])]) :=
      core_eqBit (core_comp S.hD (core_pair hxr (core_snd_of ha))) (core_const [target])
    exact (core_andBit (core_andBit hc1 hc2) hc3).of_eq fun _ => rfl
  refine ⟨V, ca', ka', S.cr, S.kr, adv,
    (corePolyTimeFn_iff_bmPolyTimeFn V).mp hV_core, hadv_bd, fun x => ?_⟩
  constructor
  · intro hfx
    have hfx' : f x = target := of_decide_eq_true hfx
    -- By exact length-hiding, q₀ |x| has positive probability under x, so some r maps to q₀ |x|.
    have hx0_len : (x₀ x.length).length = x.length := List.length_replicate
    have hr0_mem : r₀ x.length ∈ (wordsOfLen (S.cr * ((x₀ x.length).length + 1) ^ S.kr)).filter
        (fun r => decide (S.E (pairWord (x₀ x.length) r) = q₀ x.length)) := by
      rw [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq]
      exact ⟨by rw [hx0_len]; exact List.length_replicate, rfl⟩
    have hcnt_pos : 0 < ((wordsOfLen (S.cr * (x.length + 1) ^ S.kr)).filter
        (fun r => decide (S.E (pairWord x r) = q₀ x.length))).length := by
      rw [S.hides x (x₀ x.length) (q₀ x.length) hx0_len.symm rfl]
      exact List.length_pos_of_mem hr0_mem
    have hne : ((wordsOfLen (S.cr * (x.length + 1) ^ S.kr)).filter
        (fun r => decide (S.E (pairWord x r) = q₀ x.length))) ≠ [] :=
      List.ne_nil_of_length_pos hcnt_pos
    obtain ⟨r, hr_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hr_mem
    refine ⟨r, le_of_eq hr_mem.1, ?_⟩
    have hDec := S.exact x r hr_mem.1
    rw [hr_mem.2, hfx'] at hDec
    simp only [V, adv, fstWord_pairWord, sndWord_pairWord, hr_mem.1, hr_mem.2, hDec,
      decide_true, Bool.true_and]
  · rintro ⟨r, _, hV⟩
    simp only [V, adv, fstWord_pairWord, sndWord_pairWord, List.cons.injEq, and_true,
      Bool.and_eq_true, decide_eq_true_eq] at hV
    rcases hV with ⟨⟨hrlen, hEq⟩, hD⟩
    have hDec := S.exact x r hrlen
    rw [hEq] at hDec
    have hEqT : [f x] = [target] := hDec.symm.trans hD
    have hfx : f x = target := (List.cons.inj hEqT).1
    exact decide_eq_true hfx

/-- **AFK89 Exact (`0`-Error) `1`-Oracle Length-Hiding Theorem:**
Every Boolean function `f : Word → Bool` admitting a `0`-error polynomial-time `1`-oracle
length-hiding scheme belongs to `NP/poly ∩ coNP/poly` (`InNPPoly f ∧ InCoNPPoly f`). -/
theorem afk89_exact_one_oracle_hiding_in_np_inter_conp_poly {f : Word → Bool}
    (h : ExactPolyTimeLengthHidingIH f) :
    InNPPoly f ∧ InCoNPPoly f := by
  rcases h with ⟨S⟩
  have hT : InNPPoly (fun x => decide (f x = true)) :=
    afk89_exact_one_oracle_target_in_npPoly S true
  have hF : InNPPoly (fun x => decide (f x = false)) :=
    afk89_exact_one_oracle_target_in_npPoly S false
  have hEqT : (fun x => decide (f x = true)) = f := funext fun x => by cases f x <;> rfl
  have hEqF : (fun x => decide (f x = false)) = (fun x => !f x) :=
    funext fun x => by cases f x <;> rfl
  rw [hEqT] at hT
  rw [hEqF] at hF
  exact ⟨hT, hF⟩

/-! ## Section 3: Pairwise-Independent Word-Level Toeplitz Hashing & Pure-`Nat` Bonferroni Bounds -/

/-- Dot product of row `j` of the `m × L` Toeplitz matrix encoded by `A` (`|A| = L + m`) with `r`. -/
def toeplitzRowDot (L : Nat) (A r : Word) (j : Nat) : Bool :=
  ((List.range L).foldl
    (fun acc i => [xor (acc.headD false)
      (((A.drop (i + j)).headD false) && ((r.drop i).headD false))])
    [false]).headD false

/-- `m`-bit matrix-vector product `T_A · r` over `𝔽₂`. -/
def toeplitzMatVec (L m : Nat) (A r : Word) : Word :=
  (List.range m).foldl (fun acc j => acc ++ [toeplitzRowDot L A r j]) []

/-- `m`-bit affine Toeplitz hash `h_{A, b}(r) = (T_A · r) ⊕ b` over `𝔽₂`. -/
def toeplitzWordHash (L m : Nat) (A b r : Word) : Word :=
  (List.range m).foldl
    (fun acc j => acc ++ [xor ((b.drop j).headD false) (toeplitzRowDot L A r j)]) []

/-- Helper: folding `acc ++ [g j]` over `List.range k` equals `(List.range k).map g`. -/
private theorem foldl_append_singleton_range {α : Type} (g : Nat → α) :
    ∀ (k : Nat) (init : List α),
      (List.range k).foldl (fun acc j => acc ++ [g j]) init = init ++ (List.range k).map g
  | 0, init => by simp
  | k + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_append_singleton_range g k init, List.map_append, List.map_singleton,
        List.append_assoc]

/-- Exact characterization of `toeplitzMatVec` as `(List.range m).map`. -/
theorem toeplitzMatVec_eq_map (L m : Nat) (A r : Word) :
    toeplitzMatVec L m A r = (List.range m).map (fun j => toeplitzRowDot L A r j) := by
  unfold toeplitzMatVec
  rw [foldl_append_singleton_range, List.nil_append]

/-- Exact characterization of `toeplitzWordHash` as `(List.range m).map`. -/
theorem toeplitzWordHash_eq_map (L m : Nat) (A b r : Word) :
    toeplitzWordHash L m A b r =
      (List.range m).map (fun j => xor ((b.drop j).headD false) (toeplitzRowDot L A r j)) := by
  unfold toeplitzWordHash
  rw [foldl_append_singleton_range, List.nil_append]

/-- Output length of `toeplitzMatVec L m A r` is `m`. -/
theorem toeplitzMatVec_length (L m : Nat) (A r : Word) :
    (toeplitzMatVec L m A r).length = m := by
  rw [toeplitzMatVec_eq_map, List.length_map, List.length_range]

/-- Output length of `toeplitzWordHash L m A b r` is `m`. -/
theorem toeplitzWordHash_length (L m : Nat) (A b r : Word) :
    (toeplitzWordHash L m A b r).length = m := by
  rw [toeplitzWordHash_eq_map, List.length_map, List.length_range]

/-- Helper: `(w.drop i).headD false` equals `w[i]` when `i < w.length`. -/
private theorem drop_headD_eq_getElem : ∀ (w : Word) (i : Nat) (hi : i < w.length),
    (w.drop i).headD false = w[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, hi => drop_headD_eq_getElem tl i (Nat.lt_of_succ_lt_succ hi)

/-- Helper: bit `j < m` of `toeplitzWordHash L m A b r` vanishes iff `(b.drop j).headD false =
`toeplitzRowDot L A r j`. -/
theorem toeplitzWordHash_eq_zeros_iff (L m : Nat) (A b r : Word) (hb : b.length = m) :
    toeplitzWordHash L m A b r = List.replicate m false ↔ b = toeplitzMatVec L m A r := by
  rw [toeplitzWordHash_eq_map, toeplitzMatVec_eq_map]
  constructor
  · intro h
    refine List.ext_getElem (by rw [hb, List.length_map, List.length_range]) fun j hj1 hj2 => ?_
    have hj : j < m := by omega
    have hbit := congrArg (fun w => w[j]?) h
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some,
      List.getElem?_replicate, hj, ↓reduceIte, Option.some.injEq] at hbit
    have hbj : (b.drop j).headD false = b[j] := drop_headD_eq_getElem b j hj1
    rw [hbj] at hbit
    simp only [List.getElem_map, List.getElem_range]
    cases h1 : b[j] <;> cases h2 : toeplitzRowDot L A r j <;> simp_all
  · intro h
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    have hj : j < m := by simp at hj1; exact hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have hbj : (b.drop j).headD false = b[j] := drop_headD_eq_getElem b j (by omega)
    rw [hbj]
    have hb_eq : b[j] = toeplitzRowDot L A r j := by
      have hget := congrArg (fun w => w[j]?) h
      rw [List.getElem?_eq_getElem (by omega)] at hget
      simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.some.injEq] at hget
      exact hget
    rw [hb_eq, Bool.xor_self]

/-- Helper: length of filtering a `flatMap` equals the sum of filtered lengths. -/
private theorem afk_flatMap_filter_length (xs : List Word) (g : Word → List Word)
    (P : Word → Bool) :
    ((xs.flatMap g).filter P).length = (xs.map fun a => ((g a).filter P).length).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.filter_append, ih]

/-- **Exact `1`-Universality of `toeplitzWordHash`:**
For every fixed `r : Word`, the number of `(L + 2 * m)`-bit keys `k = A ++ b` hashing `r` to `0^m`
equals `2 ^ (L + m)`. -/
theorem toeplitzWordHash_one_universal (L m : Nat) (r : Word) :
    ((wordsOfLen (L + 2 * m)).filter fun k =>
      decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
        List.replicate m false)).length = 2 ^ (L + m) := by
  have hsplit : L + 2 * m = (L + m) + m := by omega
  rw [hsplit, wordsOfLen_add_eq_flatMap, afk_flatMap_filter_length]
  have hmap : (wordsOfLen (L + m)).map (fun A =>
      (((wordsOfLen m).map fun b => A ++ b).filter fun k =>
        decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
          List.replicate m false)).length) =
      (wordsOfLen (L + m)).map (fun _ => 1) := by
    refine List.map_congr_left fun A hA => ?_
    have hAlen : A.length = L + m := (mem_wordsOfLen_iff _ _).mp hA
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def]
    have hfilt : (wordsOfLen m).filter (fun b =>
        decide (toeplitzWordHash L m ((A ++ b).take (L + m)) ((A ++ b).drop (L + m)) r =
          List.replicate m false)) =
        (wordsOfLen m).filter (fun b => decide (b = toeplitzMatVec L m A r)) := by
      refine List.filter_congr fun b hb => ?_
      have hblen : b.length = m := (mem_wordsOfLen_iff m b).mp hb
      rw [List.take_left' hAlen, List.drop_left' hAlen]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact toeplitzWordHash_eq_zeros_iff L m A b r hblen
    rw [hfilt]
    have hmem : toeplitzMatVec L m A r ∈ wordsOfLen m :=
      (mem_wordsOfLen_iff m _).mpr (toeplitzMatVec_length L m A r)
    have hnodup := wordsOfLen_nodup m
    have huniq : ∀ (xs : List Word) (y : Word), xs.Nodup → y ∈ xs →
        (xs.filter fun b => decide (b = y)).length = 1 := by
      intro xs y hnd hy
      induction xs with
      | nil => cases hy
      | cons z zs ih =>
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hy with rfl | hmem_zs
          · have hz : (zs.filter fun b => decide (b = y)) = [] :=
              List.filter_eq_nil_iff.mpr fun b hb => by
                simp only [decide_eq_true_eq]; intro heq; exact hnd.1 (heq ▸ hb)
            simp [hz]
          · have hne : z ≠ y := fun h => hnd.1 (h ▸ hmem_zs)
            simp [hne, ih hnd.2 hmem_zs]
    exact huniq (wordsOfLen m) (toeplitzMatVec L m A r) hnodup hmem
  rw [hmap]
  have hones : ∀ xs : List Word, (xs.map fun _ => 1).sum = xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hones, wordsOfLen_length]

/-- Helper: `toeplitzRowDot` is `𝔽₂`-linear in `r` (specifically, `toeplitzRowDot L A r₁ j ^^
`toeplitzRowDot L A r₂ j` equals the dot product with `r₁ ⊕ r₂`). -/
private def rowDotAux (A r : Word) (j : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (rowDotAux A r j k)
      (((A.drop (k + j)).headD false) && ((r.drop k).headD false))

private theorem toeplitzRowDot_eq_aux (L : Nat) (A r : Word) (j : Nat) :
    toeplitzRowDot L A r j = rowDotAux A r j L := by
  unfold toeplitzRowDot
  have hgen : ∀ k : Nat,
      (List.range k).foldl
        (fun acc i => [xor (acc.headD false)
          (((A.drop (i + j)).headD false) && ((r.drop i).headD false))])
        [false] = [rowDotAux A r j k] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rfl
  rw [hgen L]; rfl

/-- Helper: foldl xor of a difference vector `r₁ ⊕ r₂` depends only on `A`'s entries at indices
`< i₀ + j` plus the pivot `A[i₀ + j]` when `i₀` is the maximum index `< L` where `r₁[i] ≠ r₂[i]`. -/
private def diffDot (A r₁ r₂ : Word) (j : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (diffDot A r₁ r₂ j k)
      (((A.drop (k + j)).headD false) &&
        xor ((r₁.drop k).headD false) ((r₂.drop k).headD false))

private theorem rowDotAux_eq_iff_diffDot_false (A r₁ r₂ : Word) (j L : Nat) :
    rowDotAux A r₁ j L = rowDotAux A r₂ j L ↔ diffDot A r₁ r₂ j L = false := by
  have h1 : ∀ k, diffDot A r₁ r₂ j k = xor (rowDotAux A r₁ j k) (rowDotAux A r₂ j k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [diffDot, rowDotAux]
        rw [ih]
        cases rowDotAux A r₁ j k <;> cases rowDotAux A r₂ j k <;>
          cases (A.drop (k + j)).headD false <;> cases (r₁.drop k).headD false <;>
          cases (r₂.drop k).headD false <;> rfl
  rw [h1 L]
  cases rowDotAux A r₁ j L <;> cases rowDotAux A r₂ j L <;> simp

private theorem diffDot_stable_above (L : Nat) (A r₁ r₂ : Word) (j i₀ : Nat)
    (hzero : ∀ i, i₀ < i → i < L → (r₁.drop i).headD false = (r₂.drop i).headD false) :
    ∀ k, i₀ + 1 ≤ k → k ≤ L → diffDot A r₁ r₂ j k = diffDot A r₁ r₂ j (i₀ + 1) := by
  intro k hk1 hkL
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hEq : k = i₀
      · subst hEq; rfl
      · have hgt : i₀ < k := by omega
        have hlt : k < L := by omega
        dsimp only [diffDot]
        rw [hzero k hgt hlt, Bool.xor_self, Bool.and_false, Bool.xor_false]
        exact ih (by omega) (by omega)

private theorem diffDot_congr_prefix (A₁ A₂ r₁ r₂ : Word) (j : Nat) :
    ∀ k : Nat, (∀ t < k + j, (A₁.drop t).headD false = (A₂.drop t).headD false) →
      diffDot A₁ r₁ r₂ j k = diffDot A₂ r₁ r₂ j k
  | 0, _ => rfl
  | k + 1, h => by
      dsimp only [diffDot]
      rw [diffDot_congr_prefix A₁ A₂ r₁ r₂ j k (fun t ht => h t (by omega)),
        h (k + j) (by omega)]

/-- Helper: given distinct `r₁ ≠ r₂` of length `L`, find the largest index `i₀ < L` where they
differ. -/
private theorem exists_max_diff_index {L : Nat} {r₁ r₂ : Word}
    (h1 : r₁.length = L) (h2 : r₂.length = L) (hne : r₁ ≠ r₂) :
    ∃ i₀ < L, (r₁.drop i₀).headD false ≠ (r₂.drop i₀).headD false ∧
      ∀ i, i₀ < i → i < L → (r₁.drop i).headD false = (r₂.drop i).headD false := by
  have hex : ∃ i < L, (r₁.drop i).headD false ≠ (r₂.drop i).headD false := by
    by_contra hall
    apply hne
    refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
    have hiL : i < L := by omega
    have hEq : (r₁.drop i).headD false = (r₂.drop i).headD false := by
      by_contra hne_i
      exact hall ⟨i, hiL, hne_i⟩
    rw [drop_headD_eq_getElem r₁ i hi1, drop_headD_eq_getElem r₂ i hi2] at hEq
    exact hEq
  -- Find maximum index by downward induction on `m` up to `L`:
  have hmax : ∀ m ≤ L, (∃ i < m, (r₁.drop i).headD false ≠ (r₂.drop i).headD false) →
      ∃ i₀ < m, (r₁.drop i₀).headD false ≠ (r₂.drop i₀).headD false ∧
        ∀ i, i₀ < i → i < m → (r₁.drop i).headD false = (r₂.drop i).headD false := by
    intro m
    induction m with
    | zero => rintro _ ⟨i, hi, _⟩; omega
    | succ m ih =>
        intro hmL hex_m
        by_cases htop : (r₁.drop m).headD false ≠ (r₂.drop m).headD false
        · exact ⟨m, Nat.lt_succ_self m, htop, fun i h1 h2 => by omega⟩
        · have htopEq : (r₁.drop m).headD false = (r₂.drop m).headD false :=
            Classical.byContradiction htop
          have hex_lt : ∃ i < m, (r₁.drop i).headD false ≠ (r₂.drop i).headD false := by
            rcases hex_m with ⟨i, hi, hne_i⟩
            by_cases him : i = m
            · subst him; exact absurd htopEq hne_i
            · exact ⟨i, by omega, hne_i⟩
          obtain ⟨i₀, hi₀, hne₀, hrest⟩ := ih (by omega) hex_lt
          refine ⟨i₀, by omega, hne₀, fun i h1 h2 => ?_⟩
          by_cases him : i = m
          · subst him; exact htopEq
          · exact hrest i h1 (by omega)
  exact hmax L (le_refl L) hex

/-- **Exact `2`-Universality of `toeplitzWordHash`:**
For any two distinct words `r₁ ≠ r₂` of length `L`, the number of `(L + 2 * m)`-bit keys `k = A ++ b`
hashing both `r₁` and `r₂` to `0^m` equals `2 ^ L`. -/
theorem toeplitzWordHash_two_universal (L m : Nat) {r₁ r₂ : Word}
    (hr₁ : r₁.length = L) (hr₂ : r₂.length = L) (hne : r₁ ≠ r₂) :
    ((wordsOfLen (L + 2 * m)).filter fun k =>
      decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ = List.replicate m false ∧
        toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
          List.replicate m false)).length = 2 ^ L := by
  have hsplit : L + 2 * m = (L + m) + m := by omega
  rw [hsplit, wordsOfLen_add_eq_flatMap, afk_flatMap_filter_length]
  -- Reduce inner b-count to 1 iff toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂, else 0.
  have hinner : (wordsOfLen (L + m)).map (fun A =>
      (((wordsOfLen m).map fun b => A ++ b).filter fun k =>
        decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ = List.replicate m false ∧
          toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
            List.replicate m false)).length) =
      (wordsOfLen (L + m)).map (fun A =>
        if toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂ then 1 else 0) := by
    refine List.map_congr_left fun A hA => ?_
    have hAlen : A.length = L + m := (mem_wordsOfLen_iff _ _).mp hA
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def]
    by_cases hEq : toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂
    · simp only [hEq, ↓reduceIte]
      have hfilt : (wordsOfLen m).filter (fun b =>
          decide (toeplitzWordHash L m ((A ++ b).take (L + m)) ((A ++ b).drop (L + m)) r₁ =
              List.replicate m false ∧
            toeplitzWordHash L m ((A ++ b).take (L + m)) ((A ++ b).drop (L + m)) r₂ =
              List.replicate m false)) =
          (wordsOfLen m).filter (fun b => decide (b = toeplitzMatVec L m A r₁)) := by
        refine List.filter_congr fun b hb => ?_
        have hblen : b.length = m := (mem_wordsOfLen_iff m b).mp hb
        rw [List.take_left' hAlen, List.drop_left' hAlen]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, toeplitzWordHash_eq_zeros_iff L m A b r₁ hblen,
          toeplitzWordHash_eq_zeros_iff L m A b r₂ hblen, hEq, and_self]
      rw [hfilt]
      have hmem : toeplitzMatVec L m A r₁ ∈ wordsOfLen m :=
        (mem_wordsOfLen_iff m _).mpr (toeplitzMatVec_length L m A r₁)
      have huniq : ∀ (xs : List Word) (y : Word), xs.Nodup → y ∈ xs →
          (xs.filter fun b => decide (b = y)).length = 1 := by
        intro xs y hnd hy
        induction xs with
        | nil => cases hy
        | cons z zs ih =>
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hy with rfl | hmem_zs
            · have hz : (zs.filter fun b => decide (b = y)) = [] :=
                List.filter_eq_nil_iff.mpr fun b hb => by
                  simp only [decide_eq_true_eq]; intro heq; exact hnd.1 (heq ▸ hb)
              simp [hz]
            · have hne_zy : z ≠ y := fun h => hnd.1 (h ▸ hmem_zs)
              simp [hne_zy, ih hnd.2 hmem_zs]
      exact huniq (wordsOfLen m) (toeplitzMatVec L m A r₁) (wordsOfLen_nodup m) hmem
    · simp only [hEq, ↓reduceIte]
      have hnil : (wordsOfLen m).filter (fun b =>
          decide (toeplitzWordHash L m ((A ++ b).take (L + m)) ((A ++ b).drop (L + m)) r₁ =
              List.replicate m false ∧
            toeplitzWordHash L m ((A ++ b).take (L + m)) ((A ++ b).drop (L + m)) r₂ =
              List.replicate m false)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun b hb => ?_
        have hblen : b.length = m := (mem_wordsOfLen_iff m b).mp hb
        rw [List.take_left' hAlen, List.drop_left' hAlen]
        simp only [decide_eq_true_eq, toeplitzWordHash_eq_zeros_iff L m A b r₁ hblen,
          toeplitzWordHash_eq_zeros_iff L m A b r₂ hblen]
        rintro ⟨h1, h2⟩
        exact hEq (h1.symm.trans h2)
      rw [hnil]; rfl
  rw [hinner]
  have hsum_filt : ∀ (xs : List Word) (P : Word → Bool),
      (xs.map fun a => if P a = true then 1 else 0).sum = (xs.filter P).length := by
    intro xs P
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases hPa : P a with
        | false => simp [hPa, ih]
        | true => simp [hPa, ih]; omega
  have hconv : ((wordsOfLen (L + m)).map fun A =>
      if toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂ then 1 else 0).sum =
      ((wordsOfLen (L + m)).filter fun A =>
        decide (toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂)).length := by
    rw [← hsum_filt]
    congr 1
    refine List.map_congr_left fun A _ => ?_
    by_cases h : toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂ <;> simp [h]
  rw [hconv]
  -- Now count `A ∈ wordsOfLen (L + m)` with `toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂`
  -- by decomposing `L + m = i₀ + m + (L - i₀)` around the maximum diff index `i₀ < L`.
  obtain ⟨i₀, hi₀L, hdiff₀, hzero⟩ := exists_max_diff_index hr₁ hr₂ hne
  have hdiff_xor : xor ((r₁.drop i₀).headD false) ((r₂.drop i₀).headD false) = true := by
    cases h1 : (r₁.drop i₀).headD false <;> cases h2 : (r₂.drop i₀).headD false <;>
      simp_all
  have hcond_iff : ∀ A : Word,
      (toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂) ↔
      (∀ j < m, diffDot A r₁ r₂ j (i₀ + 1) = false) := by
    intro A
    rw [toeplitzMatVec_eq_map, toeplitzMatVec_eq_map]
    constructor
    · intro h j hj
      have hget := congrArg (fun w => w[j]?) h
      simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.some.injEq] at hget
      rw [toeplitzRowDot_eq_aux, toeplitzRowDot_eq_aux, rowDotAux_eq_iff_diffDot_false] at hget
      rwa [← diffDot_stable_above L A r₁ r₂ j i₀ hzero L (by omega) (le_refl L)]
    · intro h
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hj : j < m := by simp at hj1; exact hj1
      simp only [List.getElem_map, List.getElem_range]
      rw [toeplitzRowDot_eq_aux, toeplitzRowDot_eq_aux, rowDotAux_eq_iff_diffDot_false,
        diffDot_stable_above L A r₁ r₂ j i₀ hzero L (by omega) (le_refl L)]
      exact h j hj
  -- Core triangular uniqueness lemma: for any prefix `pre` of length `i₀`, there is a unique
  -- middle block `mid` of length `k` such that `∀ j < k, diffDot (pre ++ mid ++ suf) r₁ r₂ j (i₀+1) = false`.
  have htri : ∀ (k : Nat) (pre : Word), pre.length = i₀ →
      ((wordsOfLen k).filter fun mid =>
        decide (∀ j < k, diffDot (pre ++ mid) r₁ r₂ j (i₀ + 1) = false)).length = 1 := by
    intro k
    induction k with
    | zero =>
        intro pre _
        have h0 : wordsOfLen 0 = [[]] := rfl
        simp [h0]
    | succ k ih =>
        intro pre hpre
        rw [wordsOfLen_add_eq_flatMap k 1, afk_flatMap_filter_length]
        have hstep : (wordsOfLen k).map (fun mid =>
            (((wordsOfLen 1).map fun bit => mid ++ bit).filter fun mid' =>
              decide (∀ j < k + 1, diffDot (pre ++ mid') r₁ r₂ j (i₀ + 1) = false)).length) =
            (wordsOfLen k).map (fun mid =>
              if (∀ j < k, diffDot (pre ++ mid) r₁ r₂ j (i₀ + 1) = false) then 1 else 0) := by
          refine List.map_congr_left fun mid hmid => ?_
          have hmid_len : mid.length = k := (mem_wordsOfLen_iff k mid).mp hmid
          rw [List.filter_map, List.length_map]
          simp only [Function.comp_def]
          have hbit_eq : ∀ (bit : Word) (b : Bool), bit = [b] →
              diffDot (pre ++ (mid ++ bit)) r₁ r₂ k (i₀ + 1) =
                xor (diffDot (pre ++ mid) r₁ r₂ k i₀) b := by
            intro bit b hbit
            subst hbit
            dsimp only [diffDot]
            rw [hdiff_xor, Bool.and_true]
            have hpre_eq : diffDot (pre ++ (mid ++ [b])) r₁ r₂ k i₀ =
                diffDot (pre ++ mid) r₁ r₂ k i₀ := by
              refine diffDot_congr_prefix _ _ r₁ r₂ k i₀ fun t ht => ?_
              rw [← List.append_assoc]
              have htlen : t < (pre ++ mid).length := by
                rw [List.length_append, hpre, hmid_len]; omega
              have hlen1 : t < ((pre ++ mid) ++ [b]).length := by
                rw [List.length_append]; omega
              rw [drop_headD_eq_getElem _ t hlen1, drop_headD_eq_getElem _ t htlen,
                List.getElem_append_left htlen]
            have hpivot : ((pre ++ (mid ++ [b])).drop (i₀ + k)).headD false = b := by
              rw [← List.append_assoc]
              have hpm : (pre ++ mid).length = i₀ + k := by
                rw [List.length_append, hpre, hmid_len]
              rw [← hpm, List.drop_left]; rfl
            rw [hpre_eq, hpivot]
          have hprev_eq : ∀ (bit : Word) (j : Nat), j < k →
              diffDot (pre ++ (mid ++ bit)) r₁ r₂ j (i₀ + 1) =
                diffDot (pre ++ mid) r₁ r₂ j (i₀ + 1) := by
            intro bit j hj
            refine diffDot_congr_prefix _ _ r₁ r₂ j (i₀ + 1) fun t ht => ?_
            rw [← List.append_assoc]
            have htlen : t < (pre ++ mid).length := by
              rw [List.length_append, hpre, hmid_len]; omega
            have hlen1 : t < ((pre ++ mid) ++ bit).length := by
              rw [List.length_append]; omega
            rw [drop_headD_eq_getElem _ t hlen1, drop_headD_eq_getElem _ t htlen,
              List.getElem_append_left htlen]
          have hw1 : wordsOfLen 1 = [[false], [true]] := rfl
          rw [hw1]
          split_ifs with hok
          · have hf : (∀ j < k + 1, diffDot (pre ++ (mid ++ [false])) r₁ r₂ j (i₀ + 1) = false) ↔
                diffDot (pre ++ mid) r₁ r₂ k i₀ = false := by
              constructor
              · intro h
                have hk := h k (Nat.lt_succ_self k)
                rw [hbit_eq [false] false rfl, Bool.xor_false] at hk
                exact hk
              · intro hk j hj
                by_cases hjk : j < k
                · rw [hprev_eq [false] j hjk]; exact hok j hjk
                · have : j = k := by omega
                  subst this
                  rw [hbit_eq [false] false rfl, hk]; rfl
            have ht : (∀ j < k + 1, diffDot (pre ++ (mid ++ [true])) r₁ r₂ j (i₀ + 1) = false) ↔
                diffDot (pre ++ mid) r₁ r₂ k i₀ = true := by
              constructor
              · intro h
                have hk := h k (Nat.lt_succ_self k)
                rw [hbit_eq [true] true rfl] at hk
                cases hb : diffDot (pre ++ mid) r₁ r₂ k i₀ <;> simp_all
              · intro hk j hj
                by_cases hjk : j < k
                · rw [hprev_eq [true] j hjk]; exact hok j hjk
                · have : j = k := by omega
                  subst this
                  rw [hbit_eq [true] true rfl, hk]; rfl
            have hdecF : decide (∀ j < k + 1,
                diffDot (pre ++ (mid ++ [false])) r₁ r₂ j (i₀ + 1) = false) =
                decide (diffDot (pre ++ mid) r₁ r₂ k i₀ = false) :=
              Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hf)
            have hdecT : decide (∀ j < k + 1,
                diffDot (pre ++ (mid ++ [true])) r₁ r₂ j (i₀ + 1) = false) =
                decide (diffDot (pre ++ mid) r₁ r₂ k i₀ = true) :=
              Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ht)
            simp only [List.filter_cons, hdecF, hdecT, List.filter_nil]
            cases hval : diffDot (pre ++ mid) r₁ r₂ k i₀ <;> simp
          · have hbad : ∀ bit : Word,
                decide (∀ j < k + 1, diffDot (pre ++ (mid ++ bit)) r₁ r₂ j (i₀ + 1) = false) =
                  false := by
              intro bit
              refine decide_eq_false fun hall => hok fun j hj => ?_
              rw [← hprev_eq bit j hj]
              exact hall j (by omega)
            simp only [List.filter_cons, hbad, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
              List.length_nil]
        rw [hstep]
        have hconv_k : ((wordsOfLen k).map fun mid =>
            if (∀ j < k, diffDot (pre ++ mid) r₁ r₂ j (i₀ + 1) = false) then 1 else 0).sum =
            ((wordsOfLen k).filter fun mid =>
              decide (∀ j < k, diffDot (pre ++ mid) r₁ r₂ j (i₀ + 1) = false)).length := by
          rw [← hsum_filt]
          congr 1
          refine List.map_congr_left fun mid _ => ?_
          by_cases h : ∀ j < k, diffDot (pre ++ mid) r₁ r₂ j (i₀ + 1) = false <;> simp [h]
        rw [hconv_k, ih pre hpre]
  -- Now split `L + m = (i₀ + m) + (L - i₀)`: suffix `suf` does not affect `diffDot ... j (i₀ + 1)`
  -- for any `j < m` because every accessed index is `< (i₀ + 1) + j ≤ i₀ + m`!
  have hLm : L + m = (i₀ + m) + (L - i₀) := by omega
  rw [hLm, wordsOfLen_add_eq_flatMap, afk_flatMap_filter_length]
  have hsuf_indep : (wordsOfLen (i₀ + m)).map (fun pm =>
      (((wordsOfLen (L - i₀)).map fun suf => pm ++ suf).filter fun A =>
        decide (toeplitzMatVec L m A r₁ = toeplitzMatVec L m A r₂)).length) =
      (wordsOfLen (i₀ + m)).map (fun pm =>
        if (∀ j < m, diffDot pm r₁ r₂ j (i₀ + 1) = false) then 2 ^ (L - i₀) else 0) := by
    refine List.map_congr_left fun pm hpm => ?_
    have hpmlen : pm.length = i₀ + m := (mem_wordsOfLen_iff _ _).mp hpm
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def]
    have hsuf_eq : ∀ suf : Word,
        (toeplitzMatVec L m (pm ++ suf) r₁ = toeplitzMatVec L m (pm ++ suf) r₂) ↔
          (∀ j < m, diffDot pm r₁ r₂ j (i₀ + 1) = false) := by
      intro suf
      rw [hcond_iff]
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      have hcongr : diffDot (pm ++ suf) r₁ r₂ j (i₀ + 1) = diffDot pm r₁ r₂ j (i₀ + 1) := by
        refine diffDot_congr_prefix _ _ r₁ r₂ j (i₀ + 1) fun t ht => ?_
        have ht1 : t < pm.length := by omega
        have ht2 : t < (pm ++ suf).length := by rw [List.length_append]; omega
        rw [drop_headD_eq_getElem _ t ht2, drop_headD_eq_getElem _ t ht1,
          List.getElem_append_left ht1]
      rw [hcongr]
    split_ifs with hok
    · have hall : (wordsOfLen (L - i₀)).filter (fun suf =>
          decide (toeplitzMatVec L m (pm ++ suf) r₁ = toeplitzMatVec L m (pm ++ suf) r₂)) =
          wordsOfLen (L - i₀) :=
        List.filter_eq_self.mpr fun suf _ => decide_eq_true ((hsuf_eq suf).mpr hok)
      rw [hall, wordsOfLen_length]
    · have hnil : (wordsOfLen (L - i₀)).filter (fun suf =>
          decide (toeplitzMatVec L m (pm ++ suf) r₁ = toeplitzMatVec L m (pm ++ suf) r₂)) = [] :=
        List.filter_eq_nil_iff.mpr fun suf _ => by
          simp only [decide_eq_true_eq, hsuf_eq suf]; exact hok
      rw [hnil]; rfl
  rw [hsuf_indep]
  -- Pull out factor `2 ^ (L - i₀)`:
  have hmul_sum : ∀ (xs : List Word) (P : Word → Prop) [DecidablePred P] (c : Nat),
      (xs.map fun a => if P a then c else 0).sum = (xs.filter fun a => decide (P a)).length * c := by
    intro xs P _ c
    induction xs with
    | nil => simp
    | cons a as ih =>
        by_cases hPa : P a
        · simp [hPa, ih, Nat.succ_mul]; omega
        · simp [hPa, ih]
  rw [hmul_sum, wordsOfLen_add_eq_flatMap i₀ m, afk_flatMap_filter_length]
  have hpre_map : (wordsOfLen i₀).map (fun pre =>
      (((wordsOfLen m).map fun mid => pre ++ mid).filter fun pm =>
        decide (∀ j < m, diffDot pm r₁ r₂ j (i₀ + 1) = false)).length) =
      (wordsOfLen i₀).map (fun _ => 1) := by
    refine List.map_congr_left fun pre hpre => ?_
    have hprelen : pre.length = i₀ := (mem_wordsOfLen_iff i₀ pre).mp hpre
    rw [List.filter_map, List.length_map]
    exact htri m pre hprelen
  rw [hpre_map]
  have hones : ∀ xs : List Word, (xs.map fun _ => 1).sum = xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hones, wordsOfLen_length, ← Nat.pow_add, show i₀ + (L - i₀) = L by omega]

/-- Pure-`Nat` elementary Bonferroni inequality for any hit count `c : Nat`:
`2 * c ≤ 2 * (if 0 < c then 1 else 0) + c * (c - 1)`. -/
private theorem nat_bonferroni_pointwise (c : Nat) :
    2 * c ≤ 2 * (if 0 < c then 1 else 0) + c * (c - 1) := by
  cases c with
  | zero => simp
  | succ c =>
      cases c with
      | zero => simp
      | succ c =>
          simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
          have hmul : (c + 2) * (c + 1) = c * c + 3 * c + 2 := by ring
          have hsq : 0 ≤ c * c := Nat.zero_le _
          linarith

/-- **Pure-`Nat` Pairwise-Independent Hit-Probability Bounds (Goldwasser–Sipser / Bonferroni):**
For any duplicate-free subset `S ⊆ wordsOfLen L` (`∀ r ∈ S, r.length = L`), letting `H` be the
filtered list of `(L + 2 * m)`-bit Toeplitz keys hitting at least one element of `S`:
1. **Union Upper Bound:** `H.length ≤ S.length * 2 ^ (L + m)`.
2. **Bonferroni Lower Bound:** `2 * S.length * 2 ^ (L + m) ≤ 2 * H.length + S.length * S.length * 2 ^ L`. -/
theorem toeplitz_bonferroni_hit_bounds (L m : Nat) (S : List Word)
    (hnd : S.Nodup) (hSlen : ∀ r ∈ S, r.length = L) :
    let H := (wordsOfLen (L + 2 * m)).filter fun k =>
      S.any fun r =>
        decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r = List.replicate m false)
    H.length ≤ S.length * 2 ^ (L + m) ∧
    2 * S.length * 2 ^ (L + m) ≤ 2 * H.length + S.length * S.length * 2 ^ L := by
  intro H
  let hits (k : Word) : Nat :=
    (S.filter fun r =>
      decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
        List.replicate m false)).length
  have hH_iff : ∀ k, (S.any fun r =>
      decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
        List.replicate m false)) = true ↔ 0 < hits k := by
    intro k
    simp only [hits, List.any_eq_true, List.length_pos_iff_exists_mem, List.mem_filter]
  -- Swap sums helper for natural numbers:
  have hswap : ∀ (xs : List Word) (ys : List Word) (P : Word → Word → Bool),
      (xs.map fun x => (ys.filter fun y => P x y).length).sum =
        (ys.map fun y => (xs.filter fun x => P x y).length).sum := by
    intro xs ys P
    induction xs with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        have hz : ∀ l : List Word, (l.map fun _ => 0).sum = 0 := by
          intro l; induction l with | nil => simp | cons _ _ ih => simp
        exact (hz ys).symm
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction ys with
        | nil => simp
        | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            cases hP : P x y with
            | false =>
                rw [List.filter_cons, List.filter_cons, hP]
                simp only [Bool.false_eq_true, ↓reduceIte]
                omega
            | true =>
                rw [List.filter_cons, List.filter_cons, hP]
                simp only [↓reduceIte, List.length_cons]
                omega
  -- First moment: `∑_k hits k = S.length * 2 ^ (L + m)`.
  have hM1 : ((wordsOfLen (L + 2 * m)).map hits).sum = S.length * 2 ^ (L + m) := by
    dsimp only [hits]
    rw [hswap]
    have hmap : S.map (fun r => ((wordsOfLen (L + 2 * m)).filter fun k =>
        decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
          List.replicate m false)).length) =
        S.map (fun _ => 2 ^ (L + m)) :=
      List.map_congr_left fun r _ => toeplitzWordHash_one_universal L m r
    rw [hmap]
    have hconst : ∀ (l : List Word) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
      intro l c; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
    exact hconst S (2 ^ (L + m))
  -- Second factorial moment: `∑_k hits k * (hits k - 1) ≤ S.length * S.length * 2 ^ L`.
  -- Actually exact: `hits k * (hits k - 1) = #{(r₁, r₂) ∈ S × S : r₁ ≠ r₂ ∧ both hit k}`!
  have hpair_cnt : ∀ k : Word, hits k * (hits k - 1) =
      (S.map fun r₁ => (S.filter fun r₂ =>
        decide (r₁ ≠ r₂ ∧
          toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ = List.replicate m false ∧
          toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
            List.replicate m false)).length).sum := by
    intro k
    let Q (r : Word) : Bool :=
      decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r = List.replicate m false)
    have hndQ : (S.filter Q).Nodup := hnd.filter Q
    have hgen : ∀ (l : List Word), l.Nodup →
        (l.filter Q).length * ((l.filter Q).length - 1) =
          (l.map fun r₁ => (l.filter fun r₂ =>
            decide (r₁ ≠ r₂ ∧ Q r₁ = true ∧ Q r₂ = true)).length).sum := by
      intro l hndl
      -- For each `r₁ ∈ l`, if `Q r₁ = false` the inner count is 0; if `Q r₁ = true` the inner
      -- count is `(l.filter Q).length - 1` because `r₁ ∈ l.filter Q` and `(l.filter Q).Nodup`!
      have hinner : ∀ r₁ ∈ l,
          (l.filter fun r₂ => decide (r₁ ≠ r₂ ∧ Q r₁ = true ∧ Q r₂ = true)).length =
            if Q r₁ = true then (l.filter Q).length - 1 else 0 := by
        intro r₁ hr₁
        cases hQ₁ : Q r₁ with
        | false =>
            have hnil : (l.filter fun r₂ => decide (r₁ ≠ r₂ ∧ false = true ∧ Q r₂ = true)) = [] :=
              List.filter_eq_nil_iff.mpr fun r₂ _ => by simp
            rw [hnil]
            rfl
        | true =>
            have hmemQ : r₁ ∈ l.filter Q := List.mem_filter.mpr ⟨hr₁, hQ₁⟩
            have hfilt_eq : (l.filter fun r₂ => decide (r₁ ≠ r₂ ∧ true = true ∧ Q r₂ = true)) =
                (l.filter Q).filter fun r₂ => decide (r₁ ≠ r₂) := by
              rw [List.filter_filter]
              refine List.filter_congr fun r₂ _ => ?_
              cases hQ₂ : Q r₂ <;> by_cases hne : r₁ ≠ r₂ <;> simp [hne]
            rw [hfilt_eq]
            simp only [↓reduceIte]
            have hdrop1 : ∀ (xs : List Word) (y : Word), xs.Nodup → y ∈ xs →
                (xs.filter fun z => decide (y ≠ z)).length = xs.length - 1 := by
              intro xs y hndx hy
              induction xs with
              | nil => cases hy
              | cons z zs ih =>
                  rw [List.nodup_cons] at hndx
                  rcases List.mem_cons.mp hy with rfl | hmem_zs
                  · have hall : zs.filter (fun w => decide (y ≠ w)) = zs :=
                      List.filter_eq_self.mpr fun w hw =>
                        decide_eq_true fun heq => hndx.1 (heq ▸ hw)
                    rw [List.filter_cons, decide_eq_false (not_not.mpr rfl), hall]
                    simp
                  · have hne : y ≠ z := fun h => hndx.1 (h ▸ hmem_zs)
                    have hpos : 0 < zs.length := List.length_pos_of_mem hmem_zs
                    rw [List.filter_cons, decide_eq_true hne]
                    simp only [↓reduceIte, List.length_cons, ih hndx.2 hmem_zs]
                    omega
            exact hdrop1 (l.filter Q) r₁ (hndl.filter Q) hmemQ
      have hmap : l.map (fun r₁ => (l.filter fun r₂ =>
            decide (r₁ ≠ r₂ ∧ Q r₁ = true ∧ Q r₂ = true)).length) =
          l.map (fun r₁ => if Q r₁ = true then (l.filter Q).length - 1 else 0) :=
        List.map_congr_left hinner
      rw [hmap]
      have hmul_sum : ∀ (xs : List Word) (c : Nat),
          (xs.map fun a => if Q a = true then c else 0).sum = (xs.filter Q).length * c := by
        intro xs c
        induction xs with
        | nil => simp
        | cons a as ih =>
            cases hQa : Q a with
            | false => simp [hQa, ih]
            | true => simp [hQa, ih, Nat.succ_mul]; omega
      exact (hmul_sum l ((l.filter Q).length - 1)).symm
    simpa [hits, Q] using hgen S hnd
  have hM2 : ((wordsOfLen (L + 2 * m)).map fun k => hits k * (hits k - 1)).sum ≤
      S.length * S.length * 2 ^ L := by
    have heq1 : ((wordsOfLen (L + 2 * m)).map fun k => hits k * (hits k - 1)).sum =
        (S.map fun r₁ => (S.map fun r₂ =>
          ((wordsOfLen (L + 2 * m)).filter fun k =>
            decide (r₁ ≠ r₂ ∧
              toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ = List.replicate m false ∧
              toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
                List.replicate m false)).length).sum).sum := by
      have h1 : (wordsOfLen (L + 2 * m)).map (fun k => hits k * (hits k - 1)) =
          (wordsOfLen (L + 2 * m)).map (fun k =>
            (S.map fun r₁ => (S.filter fun r₂ =>
              decide (r₁ ≠ r₂ ∧
                toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ =
                  List.replicate m false ∧
                toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
                  List.replicate m false)).length).sum) :=
        List.map_congr_left fun k _ => hpair_cnt k
      rw [h1]
      -- Swap outer sum over `wordsOfLen` with sum over `r₁ ∈ S` and then over `r₂ ∈ S`:
      have hswap_sum : ∀ (xs : List Word) (ys : List Word) (f : Word → Word → Nat),
          (xs.map fun x => (ys.map fun y => f x y).sum).sum =
            (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
        intro xs ys f
        induction xs with
        | nil =>
            simp only [List.map_nil, List.sum_nil]
            have hz : ∀ l : List Word, (l.map fun _ => 0).sum = 0 := by
              intro l; induction l with | nil => simp | cons _ _ ih => simp
            exact (hz ys).symm
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            clear ih
            induction ys with
            | nil => simp
            | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
      rw [hswap_sum]
      congr 1
      refine List.map_congr_left fun r₁ _ => ?_
      exact hswap _ _ _
    rw [heq1]
    have hsum_le : ∀ {α : Type} (l : List α) (f g : α → Nat),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro α l f g hle
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle a List.mem_cons_self)
            (ih fun x hx => hle x (List.mem_cons_of_mem a hx))
    have hconst : ∀ (l : List Word) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
      intro l c; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
    calc (S.map fun r₁ => (S.map fun r₂ =>
            ((wordsOfLen (L + 2 * m)).filter fun k =>
              decide (r₁ ≠ r₂ ∧
                toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ =
                  List.replicate m false ∧
                toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
                  List.replicate m false)).length).sum).sum
        ≤ (S.map fun _ => (S.map fun _ => 2 ^ L).sum).sum := by
          refine hsum_le S _ _ fun r₁ hr₁ => hsum_le S _ _ fun r₂ hr₂ => ?_
          by_cases hne : r₁ = r₂
          · subst hne
            have hnil : (wordsOfLen (L + 2 * m)).filter (fun k =>
                decide (r₁ ≠ r₁ ∧
                  toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ =
                    List.replicate m false ∧
                  toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ =
                    List.replicate m false)) = [] :=
              List.filter_eq_nil_iff.mpr fun _ _ => by simp
            rw [hnil]; exact Nat.zero_le _
          · have hfilt : (wordsOfLen (L + 2 * m)).filter (fun k =>
                decide (r₁ ≠ r₂ ∧
                  toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ =
                    List.replicate m false ∧
                  toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
                    List.replicate m false)) =
                (wordsOfLen (L + 2 * m)).filter (fun k =>
                  decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₁ =
                      List.replicate m false ∧
                    toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r₂ =
                      List.replicate m false)) :=
              List.filter_congr fun k _ => by simp [hne]
            rw [hfilt, toeplitzWordHash_two_universal L m (hSlen r₁ hr₁) (hSlen r₂ hr₂) hne]
      _ = S.length * (S.length * 2 ^ L) := by rw [hconst, hconst]
      _ = S.length * S.length * 2 ^ L := by rw [Nat.mul_assoc]
  -- Now derive BOTH bounds from `hM1`, `hM2`, and `nat_bonferroni_pointwise`:
  have hH_sum : H.length =
      ((wordsOfLen (L + 2 * m)).map fun k => if 0 < hits k then 1 else 0).sum := by
    dsimp only [H]
    have hgen : ∀ xs : List Word,
        (xs.filter fun k => S.any fun r =>
          decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
            List.replicate m false)).length =
        (xs.map fun k => if 0 < hits k then 1 else 0).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons k ks ih =>
          by_cases hpos : 0 < hits k
          · have hany := (hH_iff k).mpr hpos
            simp only [List.filter_cons, hany, ↓reduceIte, List.length_cons, List.map_cons,
              List.sum_cons, hpos, ih]; omega
          · have hany : (S.any fun r =>
                decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
                  List.replicate m false)) = false := by
              cases h : S.any (fun r =>
                  decide (toeplitzWordHash L m (k.take (L + m)) (k.drop (L + m)) r =
                    List.replicate m false)) with
              | false => rfl
              | true => exact absurd ((hH_iff k).mp h) hpos
            simp only [List.filter_cons, hany, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.sum_cons, hpos, zero_add, ih]
    exact hgen (wordsOfLen (L + 2 * m))
  have hsum_le_nat : ∀ (xs : List Word) (f g : Word → Nat),
      (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro xs f g hle
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle a List.mem_cons_self)
          (ih fun x hx => hle x (List.mem_cons_of_mem a hx))
  have hsum_add : ∀ (xs : List Word) (f g : Word → Nat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  constructor
  · rw [hH_sum, ← hM1]
    refine hsum_le_nat _ _ _ fun k _ => ?_
    by_cases h : 0 < hits k <;> simp [h]; omega
  · have hbonf : ((wordsOfLen (L + 2 * m)).map fun k => 2 * hits k).sum ≤
        ((wordsOfLen (L + 2 * m)).map fun k =>
          2 * (if 0 < hits k then 1 else 0) + hits k * (hits k - 1)).sum :=
      hsum_le_nat _ _ _ fun k _ => nat_bonferroni_pointwise (hits k)
    rw [hsum_add, bt_sum_const_mul_nat, bt_sum_const_mul_nat, hM1, ← hH_sum] at hbonf
    have hassoc : 2 * (S.length * 2 ^ (L + m)) = 2 * S.length * 2 ^ (L + m) := by ring
    omega

/-- `16`-trial `OR`-amplification predicate on `16 * K`-bit words. -/
def or16Pred (K : Nat) (P : Word → Bool) (w : Word) : Bool :=
  (List.range 16).any fun j => P ((w.drop (j * K)).take K)

/-- Exact count of words in `wordsOfLen (t * K)` failing `P` on every `K`-bit block. -/
private theorem all_fail_blocks_count (K : Nat) (P : Word → Bool) :
    ∀ t : Nat,
      ((wordsOfLen (t * K)).filter fun w =>
        !((List.range t).any fun j => P ((w.drop (j * K)).take K))).length =
      ((wordsOfLen K).filter fun u => !(P u)).length ^ t
  | 0 => by
      have h0 : wordsOfLen 0 = [[]] := rfl
      simp [h0]
  | t + 1 => by
      have hmul : (t + 1) * K = K + t * K := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hmul, wordsOfLen_add_eq_flatMap]
      have hflat : ∀ (xs : List Word) (g : Word → List Word) (Q : Word → Bool),
          ((xs.flatMap g).filter Q).length = (xs.map fun a => ((g a).filter Q).length).sum := by
        intro xs g Q
        induction xs with
        | nil => simp
        | cons a as ih => simp [List.filter_append, ih]
      rw [hflat]
      have hstep : (wordsOfLen K).map (fun u =>
          (((wordsOfLen (t * K)).map fun v => u ++ v).filter fun w =>
            !((List.range (t + 1)).any fun j => P ((w.drop (j * K)).take K))).length) =
          (wordsOfLen K).map (fun u =>
            if (!P u) = true then ((wordsOfLen K).filter fun u => !(P u)).length ^ t else 0) := by
        refine List.map_congr_left fun u hu => ?_
        have huK : u.length = K := (mem_wordsOfLen_iff K u).mp hu
        rw [List.filter_map, List.length_map]
        simp only [Function.comp_def]
        have hrange : ∀ v : Word,
            ((List.range (t + 1)).any fun j => P (((u ++ v).drop (j * K)).take K)) =
              (P u || (List.range t).any fun j => P ((v.drop (j * K)).take K)) := by
          intro v
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true]
          constructor
          · rintro ⟨j, hj, hPj⟩
            cases j with
            | zero =>
                left
                simpa [List.take_left' huK] using hPj
            | succ j =>
                right
                refine ⟨j, by omega, ?_⟩
                have hsh : (j + 1) * K = K + j * K := by rw [Nat.succ_mul, Nat.add_comm]
                rw [hsh, ← List.drop_drop, List.drop_left' huK] at hPj
                exact hPj
          · rintro (hPu | ⟨j, hj, hPj⟩)
            · exact ⟨0, Nat.zero_lt_succ t, by simpa [List.take_left' huK] using hPu⟩
            · refine ⟨j + 1, by omega, ?_⟩
              have hsh : (j + 1) * K = K + j * K := by rw [Nat.succ_mul, Nat.add_comm]
              rw [hsh, ← List.drop_drop, List.drop_left' huK]
              exact hPj
        cases hPu : P u with
        | true =>
            have hnil : (wordsOfLen (t * K)).filter (fun v =>
                !((List.range (t + 1)).any fun j => P (((u ++ v).drop (j * K)).take K))) = [] :=
              List.filter_eq_nil_iff.mpr fun v _ => by simp [hrange v, hPu]
            rw [hnil]; rfl
        | false =>
            have hfilt : (wordsOfLen (t * K)).filter (fun v =>
                !((List.range (t + 1)).any fun j => P (((u ++ v).drop (j * K)).take K))) =
                (wordsOfLen (t * K)).filter (fun v =>
                  !((List.range t).any fun j => P ((v.drop (j * K)).take K))) :=
              List.filter_congr fun v _ => by simp [hrange v, hPu]
            rw [hfilt, all_fail_blocks_count K P t]; rfl
      rw [hstep]
      have hmul_sum : ∀ (xs : List Word) (c : Nat),
          (xs.map fun a => if (!P a) = true then c else 0).sum =
            (xs.filter fun a => !(P a)).length * c := by
        intro xs c
        induction xs with
        | nil => simp
        | cons a as ih =>
            cases hPa : P a with
            | true =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons, hPa, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, zero_add]
                exact ih
            | false =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons, hPa, Bool.not_false,
                  ↓reduceIte, List.length_cons, Nat.succ_mul]
                omega
      rw [hmul_sum, Nat.pow_succ, Nat.mul_comm]

/-- **`16`-Trial `OR` Amplification Bounds:**
1. If single-trial hit rate `≤ 1/64`, then `16`-trial `OR` hit rate `≤ 1/3` (in fact `≤ 1/4`).
2. If single-trial hit rate `≥ 1/10`, then `16`-trial `OR` hit rate `≥ 2/3`. -/
theorem or16_amp_bounds (K : Nat) (P : Word → Bool) :
    (64 * ((wordsOfLen K).filter P).length ≤ 2 ^ K →
      3 * ((wordsOfLen (16 * K)).filter (or16Pred K P)).length ≤ 2 ^ (16 * K)) ∧
    (2 ^ K ≤ 10 * ((wordsOfLen K).filter P).length →
      2 * 2 ^ (16 * K) ≤ 3 * ((wordsOfLen (16 * K)).filter (or16Pred K P)).length) := by
  have hcompl_len : ∀ (n : Nat) (Q : Word → Bool),
      ((wordsOfLen n).filter Q).length + ((wordsOfLen n).filter fun u => !(Q u)).length =
        2 ^ n := by
    intro n Q
    rw [← wordsOfLen_length n]
    generalize wordsOfLen n = xs
    induction xs with
    | nil => simp
    | cons a as ih => cases hQa : Q a <;> simp [hQa] <;> omega
  have hfail16 : ((wordsOfLen (16 * K)).filter fun w => !(or16Pred K P w)).length =
      ((wordsOfLen K).filter fun u => !(P u)).length ^ 16 :=
    all_fail_blocks_count K P 16
  constructor
  · intro hsmall
    -- Bernoulli lower bound: `(N - p)^16 ≥ N^16 - 16 * p * N^15`, so `N^16 - (N-p)^16 ≤ 16 * p * N^15`.
    let N := 2 ^ K
    let p := ((wordsOfLen K).filter P).length
    let q := ((wordsOfLen K).filter fun u => !(P u)).length
    have hpq : p + q = N := hcompl_len K P
    have hbern : ∀ (t : Nat), N ^ t ≤ q ^ t + t * p * N ^ (t - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          cases t with
          | zero => simp; omega
          | succ t =>
              have h1 : N ^ (t + 2) = N * N ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              have h2 : N * N ^ (t + 1) ≤ N * (q ^ (t + 1) + (t + 1) * p * N ^ t) :=
                Nat.mul_le_mul_left N ih
              have hqle : q ^ (t + 1) ≤ N ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
              have h3 : N * q ^ (t + 1) = p * q ^ (t + 1) + q ^ (t + 2) := by
                rw [← hpq, Nat.add_mul, ← Nat.pow_succ']
              have h4 : p * q ^ (t + 1) ≤ p * N ^ (t + 1) := Nat.mul_le_mul_left p hqle
              have h5 : N * ((t + 1) * p * N ^ t) = (t + 1) * p * N ^ (t + 1) := by
                rw [Nat.pow_succ]; ring
              have h6 : (t + 2) * p * N ^ (t + 1) = p * N ^ (t + 1) + (t + 1) * p * N ^ (t + 1) := by
                ring
              rw [Nat.mul_add] at h2
              simp only [Nat.add_sub_cancel] at *
              linarith
    have hhit_le : ((wordsOfLen (16 * K)).filter (or16Pred K P)).length ≤ 16 * p * N ^ 15 := by
      have htot := hcompl_len (16 * K) (or16Pred K P)
      have hN16 : 2 ^ (16 * K) = N ^ 16 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm]
      have h16 := hbern 16
      rw [hfail16] at htot
      change ((wordsOfLen (16 * K)).filter (or16Pred K P)).length + q ^ 16 = 2 ^ (16 * K) at htot
      rw [hN16] at htot
      simp only [show 16 - 1 = 15 by decide] at h16
      omega
    have hN16 : 2 ^ (16 * K) = N * N ^ 15 := by
      dsimp only [N]; rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm]
    have hmul : 3 * (16 * p * N ^ 15) ≤ N * N ^ 15 := by
      have : 48 * p ≤ N := by omega
      calc 3 * (16 * p * N ^ 15) = (48 * p) * N ^ 15 := by ring
        _ ≤ N * N ^ 15 := Nat.mul_le_mul_right _ this
    rw [hN16]
    omega
  · intro hbig
    let N := 2 ^ K
    let p := ((wordsOfLen K).filter P).length
    let q := ((wordsOfLen K).filter fun u => !(P u)).length
    have hpq : p + q = N := hcompl_len K P
    have hq10 : 10 * q ≤ 9 * N := by omega
    have hpow : (10 * q) ^ 16 ≤ (9 * N) ^ 16 := Nat.pow_le_pow_left hq10 16
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have h39 : 3 * 9 ^ 16 ≤ 10 ^ 16 := by decide
    have h3q : 3 * (10 ^ 16 * q ^ 16) ≤ 10 ^ 16 * N ^ 16 := by
      calc 3 * (10 ^ 16 * q ^ 16)
          ≤ 3 * (9 ^ 16 * N ^ 16) := Nat.mul_le_mul_left 3 hpow
        _ = (3 * 9 ^ 16) * N ^ 16 := by ring
        _ ≤ 10 ^ 16 * N ^ 16 := Nat.mul_le_mul_right _ h39
    have h3q' : 3 * q ^ 16 ≤ N ^ 16 := by
      have hpos : 0 < 10 ^ 16 := by decide
      exact Nat.le_of_mul_le_mul_left (by linarith) hpos
    have htot := hcompl_len (16 * K) (or16Pred K P)
    have hN16 : 2 ^ (16 * K) = N ^ 16 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hfail16] at htot
    change ((wordsOfLen (16 * K)).filter (or16Pred K P)).length + q ^ 16 = 2 ^ (16 * K) at htot
    rw [hN16] at htot ⊢
    omega

/-- `CorePolyTimeFn` compilation of `toeplitzRowDot`. -/
theorem core_toeplitzRowDot {LFn AFn rFn jFn : Word → Word}
    (hL : CorePolyTimeFn LFn) (hA : CorePolyTimeFn AFn)
    (hr : CorePolyTimeFn rFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun u => [toeplitzRowDot (LFn u).length (AFn u) (rFn u) (jFn u).length]) := by
  let stepFn (u iW st : Word) : Word :=
    [xor (st.headD false)
      ((((AFn u).drop (iW ++ jFn u).length).headD false) &&
        (((rFn u).drop iW.length).headD false))]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hi := core_fst_of core_snd
    have hst := core_snd_of core_snd
    have hAbit : CorePolyTimeFn (fun p =>
        [((AFn (fstWord p)).drop (fstWord (sndWord p) ++ jFn (fstWord p)).length).headD false]) :=
      core_headBool (core_drop (core_comp hA hu) (core_append hi (core_comp hj hu)))
    have hrbit : CorePolyTimeFn (fun p =>
        [((rFn (fstWord p)).drop (fstWord (sndWord p)).length).headD false]) :=
      core_headBool (core_drop (core_comp hr hu) hi)
    have hand := core_andBit hAbit hrbit
    have hstbit := core_headBool hst
    have hxor : CorePolyTimeFn (fun p =>
        [xor ((sndWord (sndWord p)).headD false)
          ((((AFn (fstWord p)).drop (fstWord (sndWord p) ++ jFn (fstWord p)).length).headD false) &&
            (((rFn (fstWord p)).drop (fstWord (sndWord p)).length).headD false))]) :=
      (core_iteBool hstbit (core_notBit hand) hand).of_eq fun p => by
        cases (sndWord (sndWord p)).headD false <;>
          cases (((AFn (fstWord p)).drop (fstWord (sndWord p) ++ jFn (fstWord p)).length).headD false &&
            ((rFn (fstWord p)).drop (fstWord (sndWord p)).length).headD false) <;> rfl
    exact hxor
  have hfold := core_boundedIndexFold hL (core_const [false]) hstep
    (fun _ _ st => st.length = 1) 1 0
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ h => by simp [h])
  refine (core_headBool hfold).of_eq fun u => ?_
  unfold toeplitzRowDot
  congr 1
  congr 1
  have heq_f : ∀ (k : Nat) (init : Word),
      (List.range k).foldl (fun st i => stepFn u (List.replicate i true) st) init =
      (List.range k).foldl (fun acc i => [xor (acc.headD false)
        ((((AFn u).drop (i + (jFn u).length)).headD false) &&
          (((rFn u).drop i).headD false))]) init := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih init]
        simp only [stepFn, List.length_append, List.length_replicate]
  exact heq_f (LFn u).length [false]

/-- `CorePolyTimeFn` compilation of `toeplitzWordHash`. -/
theorem core_toeplitzWordHash {LFn mFn AFn bFn rFn : Word → Word}
    (hL : CorePolyTimeFn LFn) (hm : CorePolyTimeFn mFn)
    (hA : CorePolyTimeFn AFn) (hb : CorePolyTimeFn bFn) (hr : CorePolyTimeFn rFn) :
    CorePolyTimeFn (fun u =>
      toeplitzWordHash (LFn u).length (mFn u).length (AFn u) (bFn u) (rFn u)) := by
  rcases hm with ⟨wm⟩
  have hm' : CorePolyTimeFn mFn := ⟨wm⟩
  let stepFn (u jW st : Word) : Word :=
    st ++ [xor (((bFn u).drop jW.length).headD false)
      (toeplitzRowDot (LFn u).length (AFn u) (rFn u) jW.length)]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hj := core_fst_of core_snd
    have hst := core_snd_of core_snd
    have hbbit := core_headBool (core_drop (core_comp hb hu) hj)
    have hdot := core_toeplitzRowDot (core_comp hL hu) (core_comp hA hu) (core_comp hr hu) hj
    have hxor : CorePolyTimeFn (fun p =>
        [xor (((bFn (fstWord p)).drop (fstWord (sndWord p)).length).headD false)
          (toeplitzRowDot (LFn (fstWord p)).length (AFn (fstWord p)) (rFn (fstWord p))
            (fstWord (sndWord p)).length)]) :=
      (core_iteBool hbbit (core_notBit hdot) hdot).of_eq fun p => by
        cases ((bFn (fstWord p)).drop (fstWord (sndWord p)).length).headD false <;>
          cases toeplitzRowDot (LFn (fstWord p)).length (AFn (fstWord p)) (rFn (fstWord p))
            (fstWord (sndWord p)).length <;> rfl
    exact core_append hst hxor
  have hfold := core_boundedIndexFold hm' (core_const []) hstep
    (fun u k st => st.length = k ∧ k ≤ (mFn u).length) wm.coeff wm.deg
    (fun _ => ⟨rfl, Nat.zero_le _⟩)
    (fun _ _ _ hk ⟨hl, _⟩ => ⟨by simp [stepFn, hl], hk⟩)
    (fun u _ _ ⟨hl, hk⟩ => hl ▸ hk.trans (wm.len_le u))
  refine hfold.of_eq fun u => ?_
  unfold toeplitzWordHash
  have heq_f : ∀ (k : Nat) (init : Word),
      (List.range k).foldl (fun st j => stepFn u (List.replicate j true) st) init =
      (List.range k).foldl (fun acc j => acc ++ [xor (((bFn u).drop j).headD false)
        (toeplitzRowDot (LFn u).length (AFn u) (rFn u) j)]) init := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih init]
        simp only [stepFn, List.length_replicate]
  exact heq_f (mFn u).length []

/-! ## Section 4: Product-Fiber Majority Amplification & Good Advice Tuple Existence -/

/-- `t`-tuple of queries produced by `E` on `t` consecutive `rLen`-bit blocks of `w`. -/
def qTuple (E : Word → Word) (x : Word) (rLen : Nat) : Nat → Word → List Word
  | 0, _ => []
  | t + 1, w => E (pairWord x (w.take rLen)) :: qTuple E x rLen t (w.drop rLen)

/-- Length of `qTuple E x rLen t w` equals `t`. -/
theorem qTuple_length (E : Word → Word) (x : Word) (rLen : Nat) :
    ∀ (t : Nat) (w : Word), (qTuple E x rLen t w).length = t
  | 0, _ => rfl
  | t + 1, w => by simp [qTuple, qTuple_length E x rLen t (w.drop rLen)]

/-- Entry `i < t` of `qTuple E x rLen t w` equals `E (pairWord x ((w.drop (i * rLen)).take rLen))`. -/
theorem qTuple_getElem (E : Word → Word) (x : Word) (rLen : Nat) :
    ∀ (t : Nat) (w : Word) (i : Nat) (hi : i < t),
      (qTuple E x rLen t w).get ⟨i, by rw [qTuple_length]; exact hi⟩ =
        E (pairWord x ((w.drop (i * rLen)).take rLen))
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t + 1, w, 0, _ => by simp [qTuple]
  | t + 1, w, i + 1, hi => by
      simp only [qTuple, List.get_eq_getElem, List.getElem_cons_succ]
      have ih := qTuple_getElem E x rLen t (w.drop rLen) i (Nat.lt_of_succ_lt_succ hi)
      simp only [List.get_eq_getElem] at ih
      rw [ih]
      have hsh : (i + 1) * rLen = rLen + i * rLen := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hsh, ← List.drop_drop]

/-- Exact fiber-size invariance for `t`-tuples of queries under `L`-hiding: whenever
`x.length = x₀.length` and `L x = L x₀`, every query tuple `qs` has the exact same number of
coin-vector preimages under `x` as under `x₀`. -/
theorem qTuple_fiber_card_eq {f : Word → Bool} {L : Word → Word} (S : PolyTimeOneOracleIH f L)
    {x x₀ : Word} (hlen : x.length = x₀.length) (hL : L x = L x₀) :
    ∀ (t : Nat) (qs : List Word),
      ((wordsOfLen (t * S.rLen x.length)).filter fun w =>
        decide (qTuple S.E x (S.rLen x.length) t w = qs)).length =
      ((wordsOfLen (t * S.rLen x₀.length)).filter fun w =>
        decide (qTuple S.E x₀ (S.rLen x₀.length) t w = qs)).length
  | 0, qs => by
      have h0 : wordsOfLen 0 = [[]] := rfl
      simp [h0, qTuple]
  | t + 1, qs => by
      let rL := S.rLen x.length
      have hrEq : S.rLen x₀.length = rL := by simp [PolyTimeOneOracleIH.rLen, rL, hlen]
      rw [hrEq]
      cases qs with
      | nil =>
          have hnil1 : (wordsOfLen ((t + 1) * rL)).filter
              (fun w => decide (qTuple S.E x rL (t + 1) w = [])) = [] :=
            List.filter_eq_nil_iff.mpr fun w _ => by simp [qTuple]
          have hnil2 : (wordsOfLen ((t + 1) * rL)).filter
              (fun w => decide (qTuple S.E x₀ rL (t + 1) w = [])) = [] :=
            List.filter_eq_nil_iff.mpr fun w _ => by simp [qTuple]
          rw [hnil1, hnil2]
      | cons q rest =>
          have hsplit : (t + 1) * rL = rL + t * rL := by rw [Nat.succ_mul, Nat.add_comm]
          have hflat : ∀ (xs : List Word) (g : Word → List Word) (P : Word → Bool),
              ((xs.flatMap g).filter P).length =
                (xs.map fun a => ((g a).filter P).length).sum := by
            intro xs g P
            induction xs with
            | nil => simp
            | cons a as ih => simp [List.filter_append, ih]
          have hfactor : ∀ y : Word,
              ((wordsOfLen ((t + 1) * rL)).filter fun w =>
                decide (qTuple S.E y rL (t + 1) w = q :: rest)).length =
              ((wordsOfLen rL).filter fun r => decide (S.E (pairWord y r) = q)).length *
              ((wordsOfLen (t * rL)).filter fun v => decide (qTuple S.E y rL t v = rest)).length := by
            intro y
            rw [hsplit, wordsOfLen_add_eq_flatMap, hflat]
            have hmap : (wordsOfLen rL).map (fun r =>
                (((wordsOfLen (t * rL)).map fun v => r ++ v).filter fun w =>
                  decide (qTuple S.E y rL (t + 1) w = q :: rest)).length) =
                (wordsOfLen rL).map (fun r =>
                  if S.E (pairWord y r) = q then
                    ((wordsOfLen (t * rL)).filter fun v => decide (qTuple S.E y rL t v = rest)).length
                  else 0) := by
              refine List.map_congr_left fun r hr => ?_
              have hrlen : r.length = rL := (mem_wordsOfLen_iff rL r).mp hr
              rw [List.filter_map, List.length_map]
              simp only [Function.comp_def]
              by_cases hEq : S.E (pairWord y r) = q
              · simp only [hEq, ↓reduceIte]
                have hf : (wordsOfLen (t * rL)).filter (fun v =>
                    decide (qTuple S.E y rL (t + 1) (r ++ v) = q :: rest)) =
                    (wordsOfLen (t * rL)).filter (fun v => decide (qTuple S.E y rL t v = rest)) :=
                  List.filter_congr fun v _ => Bool.eq_iff_iff.mpr (by
                    simp only [decide_eq_true_eq, qTuple, List.take_left' hrlen,
                      List.drop_left' hrlen, hEq, List.cons.injEq, true_and])
                rw [hf]
              · simp only [hEq, ↓reduceIte]
                have hn : (wordsOfLen (t * rL)).filter (fun v =>
                    decide (qTuple S.E y rL (t + 1) (r ++ v) = q :: rest)) = [] :=
                  List.filter_eq_nil_iff.mpr fun v _ => by
                    simp only [decide_eq_true_eq, qTuple, List.take_left' hrlen,
                      List.drop_left' hrlen, List.cons.injEq]
                    rintro ⟨h1, _⟩
                    exact hEq h1
                rw [hn]; rfl
            rw [hmap]
            have hmul_sum : ∀ (xs : List Word) (c : Nat),
                (xs.map fun r => if S.E (pairWord y r) = q then c else 0).sum =
                  (xs.filter fun r => decide (S.E (pairWord y r) = q)).length * c := by
              intro xs c
              induction xs with
              | nil => simp
              | cons a as ih =>
                  by_cases hPa : S.E (pairWord y a) = q
                  · simp [hPa, ih, Nat.succ_mul]; omega
                  · simp [hPa, ih]
            exact hmul_sum (wordsOfLen rL) _
          rw [hfactor x, hfactor x₀]
          have h1 : ((wordsOfLen rL).filter fun r => decide (S.E (pairWord x r) = q)).length =
              ((wordsOfLen rL).filter fun r => decide (S.E (pairWord x₀ r) = q)).length := by
            have hh := S.hides x x₀ q hlen hL
            simpa [rL, PolyTimeOneOracleIH.rLen, hlen] using hh
          have h2 := qTuple_fiber_card_eq S hlen hL t rest
          rw [hrEq] at h2
          rw [h1, h2]

/-- Exponential decay base inequality for AFK89 majority amplification:
`2 ^ (n + 5) * 16 ^ (8 * (n + 6)) < 18 ^ (8 * (n + 6))`. -/
private theorem afk89_exp_base_ineq (n : Nat) :
    2 ^ (n + 5) * 16 ^ (8 * (n + 6)) < 18 ^ (8 * (n + 6)) := by
  have hbase : 2 * 8 ^ 8 < 9 ^ 8 := by decide
  have h1 : (2 * 8 ^ 8) ^ (n + 6) < (9 ^ 8) ^ (n + 6) :=
    Nat.pow_lt_pow_left hbase (by omega)
  have h2 : 2 ^ (n + 6) * 8 ^ (8 * (n + 6)) < 9 ^ (8 * (n + 6)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    exact h1
  have h3 : 2 ^ (n + 5) * 8 ^ (8 * (n + 6)) < 9 ^ (8 * (n + 6)) := by
    have hp : 2 ^ (n + 5) ≤ 2 ^ (n + 6) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) h2
  have hmul := Nat.mul_lt_mul_of_pos_left h3 (Nat.two_pow_pos (8 * (n + 6)))
  calc 2 ^ (n + 5) * 16 ^ (8 * (n + 6))
      = 2 ^ (8 * (n + 6)) * (2 ^ (n + 5) * 8 ^ (8 * (n + 6))) := by
          rw [show (16 : Nat) = 2 * 8 by decide, Nat.mul_pow]; ring
    _ < 2 ^ (8 * (n + 6)) * 9 ^ (8 * (n + 6)) := hmul
    _ = 18 ^ (8 * (n + 6)) := by rw [← Nat.mul_pow]

/-- Helper: decomposing a list filter count over fibers of a map `g : Word → List Word`. -/
private theorem filter_length_eq_sum_fibers {α : Type} [DecidableEq α]
    (W : List Word) (g : Word → α) (P : Word → Bool) (I : List α)
    (hnd : I.Nodup) (hcov : ∀ w ∈ W, g w ∈ I) :
    (W.filter P).length =
      (I.map fun a => (W.filter fun w => P w && decide (g w = a)).length).sum := by
  induction W with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      have hz : ∀ l : List α, (l.map fun _ => 0).sum = 0 := by
        intro l; induction l with | nil => simp | cons _ _ ih => simp
      exact (hz I).symm
  | cons w ws ih =>
      have hwI : g w ∈ I := hcov w List.mem_cons_self
      have ih' := ih (fun u hu => hcov u (List.mem_cons_of_mem w hu))
      have hsplit : ∀ l : List α, l.Nodup →
          (l.map fun a => ((w :: ws).filter fun u => P u && decide (g u = a)).length).sum =
          (if P w && decide (g w ∈ l) then 1 else 0) +
            (l.map fun a => (ws.filter fun u => P u && decide (g u = a)).length).sum := by
        intro l hndl
        induction l with
        | nil => simp
        | cons a as ihl =>
            rw [List.nodup_cons] at hndl
            simp only [List.map_cons, List.sum_cons, ihl hndl.2, List.mem_cons]
            cases hPw : P w with
            | false =>
                rw [List.filter_cons, hPw]
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                omega
            | true =>
                by_cases hgw : g w = a
                · subst hgw
                  have hn : g w ∉ as := hndl.1
                  rw [List.filter_cons, hPw]
                  simp [hn]; omega
                · rw [List.filter_cons, hPw]
                  simp only [Bool.true_and, hgw, decide_false, Bool.false_eq_true, ↓reduceIte,
                    false_or]
                  omega
      rw [hsplit I hnd, ← ih']
      cases hPw : P w with
      | false => rw [List.filter_cons, hPw]; simp
      | true => rw [List.filter_cons, hPw]; simp [hwI]; omega

/-- **Product-Fiber Majority Amplification & Good Advice Tuple Existence (AFK89 Compression):**
Fix a `PolyTimeOneOracleIH f L` scheme, input length `n`, leakage value `ℓ`, and representative
`x₀` with `x₀.length = n` and `L x₀ = ℓ`. Set `s := 8 * (n + 6)`, `t := 2 * s`, `rLen := S.rLen n`.
Then there exists a single coin vector `w₀ ∈ wordsOfLen (t * rLen)` whose query tuple
`qs := qTuple S.E x₀ rLen t w₀` has positive fiber size `N ≥ 1` and simultaneously achieves
conditional majority error `≤ 1/16` (`16 * |BadFiber(x, qs)| ≤ N`) for EVERY `x` of length `n`
with `L x = ℓ`! -/
theorem afk89_exists_good_advice_tuple {f : Word → Bool} {L : Word → Word}
    (S : PolyTimeOneOracleIH f L) (n : Nat) (ℓ x₀ : Word)
    (hx₀len : x₀.length = n) (hx₀L : L x₀ = ℓ) :
    let s := 8 * (n + 6)
    let t := 2 * s
    let rLen := S.rLen n
    ∃ w₀ ∈ wordsOfLen (t * rLen),
      let qs := qTuple S.E x₀ rLen t w₀
      let N := ((wordsOfLen (t * rLen)).filter fun w => decide (qTuple S.E x₀ rLen t w = qs)).length
      1 ≤ N ∧
      ∀ x : Word, x.length = n → L x = ℓ →
        ((wordsOfLen (t * rLen)).filter fun w => decide (qTuple S.E x rLen t w = qs)).length = N ∧
        16 * ((wordsOfLen (t * rLen)).filter fun w =>
          decide (qTuple S.E x rLen t w = qs) &&
          decide (s ≤ blockCount (fun r =>
            !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f x])))
            rLen t w)).length ≤ N := by
  intro s t rLen
  let W := wordsOfLen (t * rLen)
  let NOf (qs : List Word) : Nat := (W.filter fun w => decide (qTuple S.E x₀ rLen t w = qs)).length
  let errP (x r : Word) : Bool :=
    !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f x]))
  let majBad (x w : Word) : Bool := decide (s ≤ blockCount (errP x) rLen t w)
  let badFiber (x : Word) (qs : List Word) : Nat :=
    (W.filter fun w => decide (qTuple S.E x rLen t w = qs) && majBad x w).length
  let isBadTuple (x : Word) (qs : List Word) : Bool := decide (NOf qs < 16 * badFiber x qs)
  -- Step 1: For each `x` with `x.length = n` and `L x = ℓ`, the fraction of `w₀ ∈ W` whose tuple
  -- `qTuple S.E x₀ rLen t w₀` is bad for `x` is `< 2 ^ (-(n + 1))`.
  have hsingle_x : ∀ x : Word, x.length = n → L x = ℓ →
      2 ^ (n + 1) * (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length <
        2 ^ (t * rLen) := by
    intro x hxlen hxL
    have hfrac : 3 * ((wordsOfLen rLen).filter (errP x)).length ≤ 2 ^ rLen := by
      simpa [rLen, PolyTimeOneOracleIH.rLen, hxlen, errP] using S.correct x
    have hexp := blockCount_expMoment_ub (errP x) rLen s hfrac
    have hbase := afk89_exp_base_ineq n
    have hmaj_lt : 2 ^ (n + 5) * (W.filter (majBad x)).length < 2 ^ (t * rLen) := by
      have h18pos : 0 < 18 ^ s := Nat.pow_pos (by decide)
      have h1 : 18 ^ s * (2 ^ (n + 5) * (W.filter (majBad x)).length) ≤
          2 ^ (n + 5) * (16 ^ s * 2 ^ (t * rLen)) := by
        calc 18 ^ s * (2 ^ (n + 5) * (W.filter (majBad x)).length)
            = 2 ^ (n + 5) * (18 ^ s * (W.filter (majBad x)).length) := by ring
          _ ≤ 2 ^ (n + 5) * (16 ^ s * 2 ^ (t * rLen)) := Nat.mul_le_mul_left _ hexp
      have h2 : 2 ^ (n + 5) * (16 ^ s * 2 ^ (t * rLen)) < 18 ^ s * 2 ^ (t * rLen) := by
        have hpos : 0 < 2 ^ (t * rLen) := Nat.two_pow_pos _
        calc 2 ^ (n + 5) * (16 ^ s * 2 ^ (t * rLen))
            = (2 ^ (n + 5) * 16 ^ s) * 2 ^ (t * rLen) := by ring
          _ < 18 ^ s * 2 ^ (t * rLen) := Nat.mul_lt_mul_of_pos_right hbase hpos
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)
    -- Decompose `W.filter (isBadTuple x ∘ qTuple x₀)` over `I := (W.map (qTuple x₀)).dedup`:
    let I := (W.map (qTuple S.E x₀ rLen t)).dedup
    have hI_nd : I.Nodup := List.nodup_dedup _
    have hI_cov₀ : ∀ w ∈ W, qTuple S.E x₀ rLen t w ∈ I := fun w hw =>
      List.mem_dedup.mpr (List.mem_map_of_mem hw)
    -- Every query tuple produced by `x` also appears in `I` by fiber-size invariance!
    have hI_cov_x : ∀ w ∈ W, qTuple S.E x rLen t w ∈ I := by
      intro w hw
      let qs := qTuple S.E x rLen t w
      have hpos_x : 0 < (W.filter fun u => decide (qTuple S.E x rLen t u = qs)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hw, decide_eq_true rfl⟩)
      have hEq := qTuple_fiber_card_eq S (hxlen.trans hx₀len.symm) (hxL.trans hx₀L.symm) t qs
      have hEq' : (W.filter fun u => decide (qTuple S.E x rLen t u = qs)).length =
          (W.filter fun u => decide (qTuple S.E x₀ rLen t u = qs)).length := by
        simpa [W, rLen, PolyTimeOneOracleIH.rLen, hxlen, hx₀len] using hEq
      have hpos_0 : 0 < (W.filter fun u => decide (qTuple S.E x₀ rLen t u = qs)).length := by
        omega
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos_0)
      rw [List.mem_filter, decide_eq_true_eq] at hu
      dsimp only [qs] at hu
      rw [← hu.2]
      exact hI_cov₀ u hu.1
    have hdecomp1 := filter_length_eq_sum_fibers W (qTuple S.E x₀ rLen t)
      (fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)) I hI_nd hI_cov₀
    have hdecomp2 := filter_length_eq_sum_fibers W (qTuple S.E x rLen t)
      (majBad x) I hI_nd hI_cov_x
    have hsum_le : ∀ {α : Type} (l : List α) (g₁ g₂ : α → Nat),
        (∀ a ∈ l, g₁ a ≤ g₂ a) → (l.map g₁).sum ≤ (l.map g₂).sum := by
      intro α l g₁ g₂ hle
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle a List.mem_cons_self)
            (ih fun b hb => hle b (List.mem_cons_of_mem a hb))
    have hmarkov : (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length ≤
        16 * (W.filter (majBad x)).length := by
      rw [hdecomp1, hdecomp2, ← bt_sum_const_mul_nat]
      refine hsum_le I _ _ fun qs _ => ?_
      have hcomm : (W.filter fun w => majBad x w && decide (qTuple S.E x rLen t w = qs)).length =
          badFiber x qs :=
        congrArg List.length (List.filter_congr fun w _ => Bool.and_comm _ _)
      rw [hcomm]
      cases hbad : isBadTuple x qs with
      | false =>
          have hnil : (W.filter fun w₀ =>
              isBadTuple x (qTuple S.E x₀ rLen t w₀) && decide (qTuple S.E x₀ rLen t w₀ = qs)) =
              [] := by
            refine List.filter_eq_nil_iff.mpr fun w₀ _ => ?_
            by_cases heq : qTuple S.E x₀ rLen t w₀ = qs
            · simp [heq, hbad]
            · simp [heq]
          rw [hnil]; exact Nat.zero_le _
      | true =>
          have hlt : NOf qs < 16 * badFiber x qs := of_decide_eq_true hbad
          have hle : (W.filter fun w₀ =>
              isBadTuple x (qTuple S.E x₀ rLen t w₀) && decide (qTuple S.E x₀ rLen t w₀ = qs)).length ≤
              NOf qs := by
            dsimp only [NOf]
            generalize W = uL
            induction uL with
            | nil => simp
            | cons u us ih =>
                rw [List.filter_cons, List.filter_cons]
                by_cases h1 : qTuple S.E x₀ rLen t u = qs
                · cases h2 : isBadTuple x (qTuple S.E x₀ rLen t u) <;> simp [h1] <;> omega
                · simp [h1, ih]
          omega
    calc 2 ^ (n + 1) * (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length
        ≤ 2 ^ (n + 1) * (16 * (W.filter (majBad x)).length) := Nat.mul_le_mul_left _ hmarkov
      _ = 2 ^ (n + 5) * (W.filter (majBad x)).length := by
            rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.mul_assoc, ← Nat.pow_add,
              show n + 1 + 4 = n + 5 by omega]
      _ < 2 ^ (t * rLen) := hmaj_lt
  -- Step 2: Union bound over all `x ∈ xs := (wordsOfLen n).filter (fun x => decide (L x = ℓ))`.
  let xs := (wordsOfLen n).filter fun x => decide (L x = ℓ)
  have hxs_le : xs.length ≤ 2 ^ n := by
    calc xs.length ≤ (wordsOfLen n).length := List.length_filter_le _ _
      _ = 2 ^ n := wordsOfLen_length n
  have hunion : (W.filter fun w₀ => xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length ≤
      (xs.map fun x => (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length).sum := by
    have hgen : ∀ l : List Word,
        (W.filter fun w₀ => l.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length ≤
          (l.map fun x => (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.any_cons, List.map_cons, List.sum_cons]
          have hor : ∀ (u : List Word) (P Q : Word → Bool),
              (u.filter fun w => P w || Q w).length ≤
                (u.filter P).length + (u.filter Q).length := by
            intro u P Q
            induction u with
            | nil => simp
            | cons b bs ihu =>
                cases hP : P b <;> cases hQ : Q b <;> simp [hP, hQ] <;> omega
          exact (hor W _ _).trans (Nat.add_le_add_left ih _)
    exact hgen xs
  have hbad_lt : 2 ^ (n + 1) *
      (W.filter fun w₀ => xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length <
      2 ^ (n + 1) * W.length := by
    have hWlen : W.length = 2 ^ (t * rLen) := wordsOfLen_length (t * rLen)
    have hxs_ne : xs ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n x₀).mpr hx₀len,
        decide_eq_true hx₀L⟩)
    have hsum_strict : ∀ l : List Word, l ≠ [] →
        (∀ x ∈ l, 2 ^ (n + 1) * (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length <
          2 ^ (t * rLen)) →
        2 ^ (n + 1) * (l.map fun x =>
          (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length).sum <
          l.length * 2 ^ (t * rLen) := by
      intro l hne hlt
      induction l with
      | nil => exact absurd rfl hne
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
          have ha := hlt a List.mem_cons_self
          cases as with
          | nil => simp only [List.map_nil, List.sum_nil, Nat.mul_zero, List.length_nil,
              Nat.zero_mul, Nat.zero_add, Nat.add_zero]; exact ha
          | cons b bs =>
              have ihas := ih (List.cons_ne_nil b bs) fun x hx =>
                hlt x (List.mem_cons_of_mem a hx)
              omega
    have hxs_each : ∀ x ∈ xs,
        2 ^ (n + 1) * (W.filter fun w₀ => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length <
          2 ^ (t * rLen) := by
      intro x hx
      rw [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hx
      exact hsingle_x x hx.1 hx.2
    have h1 := Nat.mul_le_mul_left (2 ^ (n + 1)) hunion
    have h2 := hsum_strict xs hxs_ne hxs_each
    have h3 : xs.length * 2 ^ (t * rLen) ≤ 2 ^ (n + 1) * W.length := by
      rw [hWlen]
      have hpow : xs.length ≤ 2 ^ (n + 1) := hxs_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.mul_le_mul_right _ hpow
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_of_lt h2)) (by
      have hlt_pow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
      have hle_tot : xs.length * 2 ^ (t * rLen) ≤ 2 ^ n * 2 ^ (t * rLen) :=
        Nat.mul_le_mul_right _ hxs_le
      have hlt_tot : 2 ^ n * 2 ^ (t * rLen) < 2 ^ (n + 1) * 2 ^ (t * rLen) :=
        Nat.mul_lt_mul_of_pos_right hlt_pow (Nat.two_pow_pos _)
      rw [hWlen]; omega)
  have hbad_lt_W : (W.filter fun w₀ =>
      xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length < W.length :=
    Nat.lt_of_mul_lt_mul_left hbad_lt
  have hgood_pos : 0 < (W.filter fun w₀ =>
      !(xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀))).length := by
    have hsum : (W.filter fun w₀ =>
        xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀)).length +
      (W.filter fun w₀ =>
        !(xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t w₀))).length = W.length := by
      generalize W = u
      induction u with
      | nil => simp
      | cons a as ih =>
          cases h : xs.any fun x => isBadTuple x (qTuple S.E x₀ rLen t a) <;> simp [h] <;> omega
    omega
  obtain ⟨w₀, hw₀_filt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hgood_pos)
  rw [List.mem_filter] at hw₀_filt
  rcases hw₀_filt with ⟨hw₀_mem, hw₀_good⟩
  refine ⟨w₀, hw₀_mem, ?_, ?_⟩
  · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hw₀_mem, decide_eq_true rfl⟩)
  · intro x hxlen hxL
    have hfib := qTuple_fiber_card_eq S (hxlen.trans hx₀len.symm) (hxL.trans hx₀L.symm) t
      (qTuple S.E x₀ rLen t w₀)
    have hfib' : ((wordsOfLen (t * rLen)).filter fun w =>
        decide (qTuple S.E x rLen t w = qTuple S.E x₀ rLen t w₀)).length =
        NOf (qTuple S.E x₀ rLen t w₀) := by
      simpa [NOf, W, rLen, PolyTimeOneOracleIH.rLen, hxlen, hx₀len] using hfib
    refine ⟨hfib', ?_⟩
    have hx_mem : x ∈ xs := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n x).mpr hxlen,
      decide_eq_true hxL⟩
    have hnot_bad : isBadTuple x (qTuple S.E x₀ rLen t w₀) = false := by
      cases h : isBadTuple x (qTuple S.E x₀ rLen t w₀) with
      | false => rfl
      | true =>
          have hany : (xs.any fun y => isBadTuple y (qTuple S.E x₀ rLen t w₀)) = true :=
            List.any_eq_true.mpr ⟨x, hx_mem, h⟩
          rw [hany] at hw₀_good; cases hw₀_good
    dsimp only [isBadTuple, badFiber, NOf, majBad, errP, W] at hnot_bad
    rw [decide_eq_false_iff_not] at hnot_bad
    exact Nat.le_of_not_lt hnot_bad

/-! ## Section 5: Flagship Collapse Theorems (`AM/poly ∩ coAM/poly`, `NP/poly ∩ coNP/poly`, and `PH = Σ₃ᵖ`) -/

/-- Helper: `CorePolyTimeFn` compilation of `slotDecode`. -/
private theorem core_slotDecode_afk {WFn sFn iFn : Word → Word}
    (hW : CorePolyTimeFn WFn) (hs : CorePolyTimeFn sFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => slotDecode (WFn u) (sFn u).length (iFn u).length) :=
  (core_comp core_decodeVarWord
    (core_take (core_drop hW (core_unaryLenMul hi hs)) hs)).of_eq fun u => by
    simp only [slotDecode, List.length_replicate]

/-- Helper: flattening fixed-stride slots preserves exact total length. -/
private theorem afk_flatMap_length (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      (ws.flatMap id).length = ws.length * stride
  | [], _ => by simp
  | w :: rest, hlen => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.length_append, List.length_cons, hw, Nat.succ_mul,
        Nat.add_comm]
      rw [afk_flatMap_length stride rest (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]

/-- Helper: extracting slot `j` from a flattened fixed-stride array recovers `ws[j]`. -/
private theorem afk_flatMap_drop_take (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      ∀ (j : Nat) (hj : j < ws.length),
        ((ws.flatMap id).drop (j * stride)).take stride = ws[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | w :: rest, hlen, 0, _ => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, id, List.getElem_cons_zero]
      rw [← hw, List.take_left]
  | w :: rest, hlen, j + 1, hj => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.getElem_cons_succ]
      rw [show (j + 1) * stride = stride + j * stride by rw [Nat.succ_mul, Nat.add_comm],
        ← List.drop_drop, ← hw, List.drop_left, hw]
      exact afk_flatMap_drop_take stride rest
        (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) j (Nat.lt_of_succ_lt_succ hj)

/-- Helper: filtering `wordsOfLen R` by a predicate depending only on the `K`-bit prefix (`K ≤ R`)
scales the count by `2 ^ (R - K)`. -/
private theorem filter_wordsOfLen_prefix (K R : Nat) (hKR : K ≤ R) (P : Word → Bool) :
    ((wordsOfLen R).filter fun r => P (r.take K)).length =
      ((wordsOfLen K).filter P).length * 2 ^ (R - K) := by
  have hR : R = K + (R - K) := by omega
  rw [hR, wordsOfLen_add_eq_flatMap]
  have hflat : ∀ (xs : List Word) (g : Word → List Word) (Q : Word → Bool),
      ((xs.flatMap g).filter Q).length = (xs.map fun a => ((g a).filter Q).length).sum := by
    intro xs g Q
    induction xs with
    | nil => simp
    | cons a as ih => simp [List.filter_append, ih]
  rw [hflat]
  have hmap : (wordsOfLen K).map (fun u =>
      (((wordsOfLen (R - K)).map fun v => u ++ v).filter fun r => P (r.take K)).length) =
      (wordsOfLen K).map (fun u => if P u = true then 2 ^ (R - K) else 0) := by
    refine List.map_congr_left fun u hu => ?_
    have huK : u.length = K := (mem_wordsOfLen_iff K u).mp hu
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def]
    cases hPu : P u with
    | true =>
        have hall : (wordsOfLen (R - K)).filter (fun v => P ((u ++ v).take K)) =
            wordsOfLen (R - K) :=
          List.filter_eq_self.mpr fun v _ => by rw [List.take_left' huK]; exact hPu
        simp only [↓reduceIte, hall, wordsOfLen_length]
    | false =>
        have hnil : (wordsOfLen (R - K)).filter (fun v => P ((u ++ v).take K)) = [] :=
          List.filter_eq_nil_iff.mpr fun v _ => by rw [List.take_left' huK]; simp [hPu]
        simp only [Bool.false_eq_true, ↓reduceIte, hnil, List.length_nil]
  rw [hmap]
  have hmul : ∀ (xs : List Word) (c : Nat),
      (xs.map fun u => if P u = true then c else 0).sum = (xs.filter P).length * c := by
    intro xs c
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases hPa : P a with
        | false => simp [hPa, ih]
        | true => simp [hPa, ih, Nat.succ_mul]; omega
  simpa [Nat.add_sub_cancel_left] using hmul (wordsOfLen K) (2 ^ (R - K))

/-- Helper: counting words up to length `B` (`allWordsUpTo B = (List.range (B + 1)).flatMap allWordsOfLen`)
has length `< 2 ^ (B + 1)`. -/
private def allWordsLe (B : Nat) : List Word :=
  (List.range (B + 1)).flatMap wordsOfLen

private theorem mem_allWordsLe (B : Nat) (w : Word) :
    w ∈ allWordsLe B ↔ w.length ≤ B := by
  unfold allWordsLe
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hw⟩
    rw [List.mem_range] at hk
    rw [(mem_wordsOfLen_iff k w).mp hw]
    omega
  · intro hle
    exact ⟨w.length, List.mem_range.mpr (by omega), (mem_wordsOfLen_iff w.length w).mpr rfl⟩

private theorem allWordsLe_length_lt (B : Nat) : (allWordsLe B).length < 2 ^ (B + 1) := by
  unfold allWordsLe
  induction B with
  | zero =>
      have h0 : wordsOfLen 0 = [[]] := rfl
      simp [h0]
  | succ B ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, wordsOfLen_length, Nat.pow_succ]
      omega

private theorem allWordsLe_nodup (B : Nat) : (allWordsLe B).Nodup := by
  unfold allWordsLe
  refine List.nodup_flatMap.mpr ⟨fun k _ => wordsOfLen_nodup k, ?_⟩
  refine (List.nodup_range (n := B + 1)).pairwise_of_forall_ne fun i _ j _ hij w hwi hwj => ?_
  have h1 := (mem_wordsOfLen_iff i w).mp hwi
  have h2 := (mem_wordsOfLen_iff j w).mp hwj
  exact hij (h1.symm.trans h2)

/-- Helper: `2 ^ (c * Nat.log 2 (n + 1) + d) ≤ 2 ^ d * (n + 1) ^ c`. -/
private theorem two_pow_clog_le (c d n : Nat) :
    2 ^ (c * Nat.log 2 (n + 1) + d) ≤ 2 ^ d * (n + 1) ^ c := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (c * Nat.log 2 (n + 1)))]
  refine Nat.mul_le_mul_left (2 ^ d) ?_
  rw [Nat.mul_comm c, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) c

/-- Helper: polynomial-time lookup of `ℓ` in a fixed-stride table of `(key, payload)` pairs. -/
private def tableLookup (tbl : Word) (numSlots stride : Nat) (key : Word) : Word :=
  (List.range numSlots).foldl
    (fun acc idx =>
      let entry := slotDecode tbl stride idx
      if fstWord entry == key then sndWord entry else acc)
    []

private theorem core_tableLookup {tblFn numFn sFn keyFn : Word → Word}
    (htbl : CorePolyTimeFn tblFn) (hnum : CorePolyTimeFn numFn)
    (hs : CorePolyTimeFn sFn) (hkey : CorePolyTimeFn keyFn) :
    CorePolyTimeFn (fun u => tableLookup (tblFn u) (numFn u).length (sFn u).length (keyFn u)) := by
  rcases htbl with ⟨wtbl⟩
  have htbl' : CorePolyTimeFn tblFn := ⟨wtbl⟩
  let stepFn (u idxW acc : Word) : Word :=
    let entry := slotDecode (tblFn u) (sFn u).length idxW.length
    if fstWord entry == keyFn u then sndWord entry else acc
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hidx := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hentry := core_slotDecode_afk (core_comp htbl' hu) (core_comp hs hu) hidx
    have hcond : CorePolyTimeFn (fun p =>
        [fstWord (slotDecode (tblFn (fstWord p)) (sFn (fstWord p)).length
          (fstWord (sndWord p)).length) == keyFn (fstWord p)]) :=
      (core_eqBit (core_fst_of hentry) (core_comp hkey hu)).of_eq fun p => by
        congr 1
        by_cases h : fstWord (slotDecode (tblFn (fstWord p)) (sFn (fstWord p)).length
            (fstWord (sndWord p)).length) = keyFn (fstWord p) <;> simp [h]
    exact (core_iteBool hcond (core_snd_of hentry) hacc).of_eq fun _ => rfl
  have hdecode_le : ∀ w : Word, (decodeVarWord w).length ≤ w.length := by
    intro w
    unfold decodeVarWord
    have hdrop : ∀ (p : Bool → Bool) (u : Word), (u.dropWhile p).length ≤ u.length := by
      intro p u
      induction u with
      | nil => simp
      | cons b bs ih =>
          rw [List.dropWhile_cons]
          cases p b with
          | true => simp; omega
          | false => simp
    have h1 := hdrop (fun x => !x) w.reverse
    rw [List.length_reverse] at h1
    cases h : List.dropWhile (fun x => !x) w.reverse with
    | nil => simp
    | cons _ rest =>
        rw [h, List.length_cons] at h1
        simp only [List.length_reverse]
        omega
  have hslot_le : ∀ u k, (sndWord (slotDecode (tblFn u) (sFn u).length k)).length ≤
      (tblFn u).length := by
    intro u k
    have h1 := PNP.HeytingRefutationLattice.sndWord_length_le (slotDecode (tblFn u) (sFn u).length k)
    have h2 : (slotDecode (tblFn u) (sFn u).length k).length ≤ (tblFn u).length := by
      unfold slotDecode
      have htake : (((tblFn u).drop (k * (sFn u).length)).take (sFn u).length).length ≤
          ((tblFn u).drop (k * (sFn u).length)).length := by
        rw [List.length_take]; exact Nat.min_le_right _ _
      have hdrop : ((tblFn u).drop (k * (sFn u).length)).length ≤ (tblFn u).length := by
        simp [List.length_drop]
      exact le_trans (hdecode_le _) (le_trans htake hdrop)
    exact h1.trans h2
  have hfold := core_boundedIndexFold hnum (core_const []) hstep
    (fun u _ st => st.length ≤ (tblFn u).length) wtbl.coeff wtbl.deg
    (fun _ => Nat.zero_le _)
    (fun u k st _ hst => by
      dsimp only [stepFn]
      split_ifs
      · simpa [List.length_replicate] using hslot_le u k
      · exact hst)
    (fun u _ _ hst => hst.trans (wtbl.len_le u))
  refine hfold.of_eq fun u => ?_
  unfold tableLookup
  have heq_f : ∀ (k : Nat) (init : Word),
      (List.range k).foldl (fun acc idx => stepFn u (List.replicate idx true) acc) init =
      (List.range k).foldl (fun acc idx =>
        let entry := slotDecode (tblFn u) (sFn u).length idx
        if fstWord entry == keyFn u then sndWord entry else acc) init := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih init]
        simp only [stepFn, List.length_replicate]
  exact heq_f (numFn u).length []

private theorem tableLookup_unique_hit (tbl : Word) (numSlots stride : Nat) (key : Word)
    (j₀ : Nat) (hj₀ : j₀ < numSlots) (val : Word)
    (hmatch : slotDecode tbl stride j₀ = pairWord key val)
    (huniq : ∀ j < numSlots, j ≠ j₀ → fstWord (slotDecode tbl stride j) ≠ key) :
    tableLookup tbl numSlots stride key = val := by
  unfold tableLookup
  have hgen : ∀ k ≤ numSlots,
      (List.range k).foldl
        (fun acc idx =>
          let entry := slotDecode tbl stride idx
          if fstWord entry == key then sndWord entry else acc) [] =
      if j₀ < k then val else [] := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        dsimp only
        by_cases hEq : k = j₀
        · subst hEq
          rw [hmatch, fstWord_pairWord, sndWord_pairWord]
          simp
        · have hne : fstWord (slotDecode tbl stride k) ≠ key := huniq k (by omega) hEq
          have hbf : (fstWord (slotDecode tbl stride k) == key) = false := beq_false_of_ne hne
          rw [hbf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : j₀ < k
          · have hlt' : j₀ < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(j₀ < k + 1) := by omega
            simp [hlt, hlt']
  have hres := hgen numSlots (le_refl _)
  simp only [hj₀, ↓reduceIte] at hres
  exact hres

/-- Helper: core verifier checking that all `t` coins match the advice queries and at least `s + 1`
reconstructions equal `[target]`. -/
private def checkCoinsAndMaj (E D : Word → Word) (target : Bool)
    (x qaArr : Word) (qStride rLen t s : Nat) (rVec : Word) : Bool :=
  let allMatch := (List.range t).foldl
    (fun acc i =>
      let ri := (rVec.drop (i * rLen)).take rLen
      let qa := slotDecode qaArr qStride i
      if acc == [true] && (E (pairWord x ri) == fstWord qa) then [true] else [false])
    [true]
  let hitUnary := (List.range t).foldl
    (fun acc i =>
      let ri := (rVec.drop (i * rLen)).take rLen
      let qa := slotDecode qaArr qStride i
      if D (pairWord (pairWord x ri) (sndWord qa)) == [target] then true :: acc else acc)
    []
  (allMatch == [true]) && decide (s + 1 ≤ hitUnary.length)

private theorem checkCoinsAndMaj_eq_true_iff (E D : Word → Word) (target : Bool)
    (x qaArr : Word) (qStride rLen t s : Nat) (rVec : Word)
    (qs as_ : List Word)
    (hqs_len : qs.length = t) (has_len : as_.length = t)
    (hslot : ∀ i (hi : i < t),
      slotDecode qaArr qStride i =
        pairWord (qs[i]'(by omega)) (as_[i]'(by omega))) :
    checkCoinsAndMaj E D target x qaArr qStride rLen t s rVec = true ↔
      (qTuple E x rLen t rVec = qs ∧
       s + 1 ≤ ((List.range t).filter fun i =>
         decide (D (pairWord (pairWord x ((rVec.drop (i * rLen)).take rLen))
           (as_[i]?.getD [])) = [target])).length) := by
  unfold checkCoinsAndMaj
  dsimp only
  have hall_spec : ∀ k ≤ t,
      (List.range k).foldl
        (fun acc i =>
          let ri := (rVec.drop (i * rLen)).take rLen
          let qa := slotDecode qaArr qStride i
          if acc == [true] && (E (pairWord x ri) == fstWord qa) then [true] else [false])
        [true] =
      if (∀ i < k, E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD [])
      then [true] else [false] := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        dsimp only
        rw [hslot k (by omega), fstWord_pairWord]
        have hqk : qs[k]?.getD [] = qs[k]'(by omega) := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        by_cases hprev : ∀ i < k,
            E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD []
        · have hprev_eq : (if ∀ i < k,
              E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD []
            then [true] else [false]) = [true] := by split_ifs; rfl
          rw [hprev_eq]
          simp only [beq_self_eq_true, Bool.true_and]
          by_cases hkEq : E (pairWord x ((rVec.drop (k * rLen)).take rLen)) = qs[k]'(by omega)
          · have hall : ∀ i < k + 1,
                E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD [] := by
              intro i hi
              by_cases hik : i < k
              · exact hprev i hik
              · have : i = k := by omega
                subst this; rw [hqk]; exact hkEq
            have hbt : (E (pairWord x ((rVec.drop (k * rLen)).take rLen)) ==
                qs[k]'(by omega)) = true := beq_iff_eq.mpr hkEq
            rw [hbt]
            simp only [↓reduceIte]
            split_ifs; rfl
          · have hnot : ¬ ∀ i < k + 1,
                E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD [] := fun hall =>
              hkEq (by simpa [hqk] using hall k (Nat.lt_succ_self k))
            have hbf : (E (pairWord x ((rVec.drop (k * rLen)).take rLen)) ==
                qs[k]'(by omega)) = false := beq_false_of_ne hkEq
            rw [hbf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs; rfl
        · have hprev_eq : (if ∀ i < k,
              E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD []
            then [true] else [false]) = [false] := by split_ifs; rfl
          have hnot : ¬ ∀ i < k + 1,
              E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD [] := fun hall =>
            hprev fun i hi => hall i (by omega)
          have hft : ([false] == [true]) = false := rfl
          rw [hprev_eq, hft]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split_ifs; rfl
  have hhit_spec : ∀ k ≤ t,
      ((List.range k).foldl
        (fun acc i =>
          let ri := (rVec.drop (i * rLen)).take rLen
          let qa := slotDecode qaArr qStride i
          if D (pairWord (pairWord x ri) (sndWord qa)) == [target] then true :: acc else acc)
        []).length =
      ((List.range k).filter fun i =>
        decide (D (pairWord (pairWord x ((rVec.drop (i * rLen)).take rLen))
          (as_[i]?.getD [])) = [target])).length := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        dsimp only
        rw [hslot k (by omega), sndWord_pairWord, List.getElem?_eq_getElem (by omega),
          Option.getD_some]
        by_cases hD : D (pairWord (pairWord x ((rVec.drop (k * rLen)).take rLen))
            (as_[k]'(by omega))) = [target]
        · have hbt : (D (pairWord (pairWord x ((rVec.drop (k * rLen)).take rLen))
              (as_[k]'(by omega))) == [target]) = true := beq_iff_eq.mpr hD
          rw [hbt]
          simp only [↓reduceIte, List.length_cons, hD, decide_true, List.length_nil, ih (by omega)]
        · have hbf : (D (pairWord (pairWord x ((rVec.drop (k * rLen)).take rLen))
              (as_[k]'(by omega))) == [target]) = false := beq_false_of_ne hD
          rw [hbf]
          simp only [Bool.false_eq_true, ↓reduceIte, hD, decide_false, List.length_nil,
            Nat.add_zero, ih (by omega)]
  rw [hall_spec t (le_refl t), hhit_spec t (le_refl t)]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    split_ifs at h with hall
    · refine List.ext_getElem (by rw [qTuple_length, hqs_len]) fun i hi1 hi2 => ?_
      have hi : i < t := by rw [qTuple_length] at hi1; exact hi1
      have hqt := qTuple_getElem E x rLen t rVec i hi
      simp only [List.get_eq_getElem] at hqt
      rw [hqt]
      simpa [List.getElem?_eq_getElem hi2] using hall i hi
    · cases h
  · intro hq
    have hall : ∀ i < t, E (pairWord x ((rVec.drop (i * rLen)).take rLen)) = qs[i]?.getD [] := by
      intro i hi
      have hqt := qTuple_getElem E x rLen t rVec i hi
      simp only [List.get_eq_getElem] at hqt
      rw [← hqt, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp [hq]
    split_ifs; rfl

/-- Helper: relating `blockCount` to `(List.range t).filter` over `rLen`-bit blocks. -/
private theorem blockCount_eq_range_filter (P : Word → Bool) (rLen : Nat) :
    ∀ (t : Nat) (w : Word),
      blockCount P rLen t w =
        ((List.range t).filter fun i => P ((w.drop (i * rLen)).take rLen)).length
  | 0, _ => rfl
  | t + 1, w => by
      simp only [blockCount, blockCount_eq_range_filter P rLen t (w.drop rLen)]
      have hrange : List.range (t + 1) = 0 :: (List.range t).map Nat.succ :=
        List.range_succ_eq_map (n := t)
      rw [hrange, List.filter_cons, List.filter_map]
      have hcongr : (List.range t).filter ((fun i => P ((w.drop (i * rLen)).take rLen)) ∘ Nat.succ) =
          (List.range t).filter fun i => P (((w.drop rLen).drop (i * rLen)).take rLen) := by
        refine List.filter_congr fun i _ => ?_
        simp only [Function.comp_def]
        have hsh : (i + 1) * rLen = rLen + i * rLen := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hsh, ← List.drop_drop]
      rw [hcongr]
      cases h0 : P (w.take rLen) with
      | true => simp [h0]; omega
      | false => simp [h0]

/-- Helper: `CorePolyTimeFn` compilation of `checkCoinsAndMaj`. -/
private theorem core_checkCoinsAndMaj {E D : Word → Word} (hE : CorePolyTimeFn E)
    (hD : CorePolyTimeFn D) (target : Bool)
    {xFn qaFn qStrFn rLenFn tFn sFn rVecFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hqa : CorePolyTimeFn qaFn) (hqStr : CorePolyTimeFn qStrFn)
    (hrLen : CorePolyTimeFn rLenFn) (ht : CorePolyTimeFn tFn) (hs : CorePolyTimeFn sFn)
    (hrVec : CorePolyTimeFn rVecFn) :
    CorePolyTimeFn (fun u =>
      [checkCoinsAndMaj E D target (xFn u) (qaFn u) (qStrFn u).length (rLenFn u).length
        (tFn u).length (sFn u).length (rVecFn u)]) := by
  rcases ht with ⟨wt⟩
  have ht' : CorePolyTimeFn tFn := ⟨wt⟩
  -- Compile `allMatch`:
  let stepM (u iW acc : Word) : Word :=
    let ri := ((rVecFn u).drop (iW.length * (rLenFn u).length)).take (rLenFn u).length
    let qa := slotDecode (qaFn u) (qStrFn u).length iW.length
    if acc == [true] && (E (pairWord (xFn u) ri) == fstWord qa) then [true] else [false]
  have hstepM : CorePolyTimeFn (fun p =>
      stepM (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hi := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hri : CorePolyTimeFn (fun p =>
        ((rVecFn (fstWord p)).drop ((fstWord (sndWord p)).length * (rLenFn (fstWord p)).length)).take
          (rLenFn (fstWord p)).length) :=
      (core_take (core_drop (core_comp hrVec hu) (core_unaryLenMul hi (core_comp hrLen hu)))
        (core_comp hrLen hu)).of_eq fun p => by simp [List.length_replicate]
    have hqa_i := core_slotDecode_afk (core_comp hqa hu) (core_comp hqStr hu) hi
    have hcond := core_andBit
      (core_eqBit hacc (core_const [true]))
      (core_eqBit (core_comp hE (core_pair (core_comp hx hu) hri)) (core_fst_of hqa_i))
    exact (core_iteBool hcond (core_const [true]) (core_const [false])).of_eq fun p => by
      dsimp only [stepM]
      by_cases h1 : sndWord (sndWord p) = [true] <;>
        by_cases h2 : E (pairWord (xFn (fstWord p))
          (((rVecFn (fstWord p)).drop ((fstWord (sndWord p)).length * (rLenFn (fstWord p)).length)).take
            (rLenFn (fstWord p)).length)) =
          fstWord (slotDecode (qaFn (fstWord p)) (qStrFn (fstWord p)).length
            (fstWord (sndWord p)).length) <;>
        simp [h1, h2]
  have hfoldM := core_boundedIndexFold ht' (core_const [true]) hstepM
    (fun _ _ st => st.length = 1) 1 0
    (fun _ => rfl)
    (fun _ _ _ _ _ => by dsimp only [stepM]; split_ifs <;> rfl)
    (fun _ _ _ h => by simp [h])
  -- Compile `hitUnary`:
  let stepH (u iW acc : Word) : Word :=
    let ri := ((rVecFn u).drop (iW.length * (rLenFn u).length)).take (rLenFn u).length
    let qa := slotDecode (qaFn u) (qStrFn u).length iW.length
    if D (pairWord (pairWord (xFn u) ri) (sndWord qa)) == [target] then true :: acc else acc
  have hstepH : CorePolyTimeFn (fun p =>
      stepH (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hi := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hri : CorePolyTimeFn (fun p =>
        ((rVecFn (fstWord p)).drop ((fstWord (sndWord p)).length * (rLenFn (fstWord p)).length)).take
          (rLenFn (fstWord p)).length) :=
      (core_take (core_drop (core_comp hrVec hu) (core_unaryLenMul hi (core_comp hrLen hu)))
        (core_comp hrLen hu)).of_eq fun p => by simp [List.length_replicate]
    have hqa_i := core_slotDecode_afk (core_comp hqa hu) (core_comp hqStr hu) hi
    have hcond := core_eqBit
      (core_comp hD (core_pair (core_pair (core_comp hx hu) hri) (core_snd_of hqa_i)))
      (core_const [target])
    exact (core_iteBool hcond (core_consBit_of hacc true) hacc).of_eq fun p => by
      dsimp only [stepH]
      by_cases h1 : D (pairWord (pairWord (xFn (fstWord p))
          (((rVecFn (fstWord p)).drop ((fstWord (sndWord p)).length * (rLenFn (fstWord p)).length)).take
            (rLenFn (fstWord p)).length))
          (sndWord (slotDecode (qaFn (fstWord p)) (qStrFn (fstWord p)).length
            (fstWord (sndWord p)).length))) = [target] <;>
        simp [h1]
  have hfoldH := core_boundedIndexFold ht' (core_const []) hstepH
    (fun u k st => st.length ≤ k ∧ k ≤ (tFn u).length) wt.coeff wt.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun _ _ _ hk ⟨hle, _⟩ => ⟨by
      dsimp only [stepH]
      split_ifs
      · simp only [List.length_cons]; omega
      · omega, hk⟩)
    (fun u _ _ ⟨hle, hk⟩ => hle.trans (hk.trans (wt.len_le u)))
  have hc1 := core_eqBit hfoldM (core_const [true])
  have hc2 := core_lenLe (core_consBit_of hs true) hfoldH
  refine (core_andBit hc1 hc2).of_eq fun u => ?_
  unfold checkCoinsAndMaj
  have heqM : ∀ (k : Nat) (init : Word),
      (List.range k).foldl (fun acc i => stepM u (List.replicate i true) acc) init =
      (List.range k).foldl (fun acc i =>
        let ri := ((rVecFn u).drop (i * (rLenFn u).length)).take (rLenFn u).length
        let qa := slotDecode (qaFn u) (qStrFn u).length i
        if acc == [true] && (E (pairWord (xFn u) ri) == fstWord qa) then [true] else [false]) init := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih init]
        simp only [stepM, List.length_replicate]
  have heqH : ∀ (k : Nat) (init : Word),
      (List.range k).foldl (fun acc i => stepH u (List.replicate i true) acc) init =
      (List.range k).foldl (fun acc i =>
        let ri := ((rVecFn u).drop (i * (rLenFn u).length)).take (rLenFn u).length
        let qa := slotDecode (qaFn u) (qStrFn u).length i
        if D (pairWord (pairWord (xFn u) ri) (sndWord qa)) == [target] then true :: acc else acc) init := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih init]
        simp only [stepH, List.length_replicate]
  rw [heqM, heqH]
  apply congrArg (fun b => [b])
  simp only [List.length_cons]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]

open Classical in
/-- Core AFK89 `AM/poly` protocol for a fixed target bit `target : Bool` under any
`O(log n)`-leakage `1`-oracle instance-hiding scheme. -/
private theorem afk89_log_leakage_target_in_coreAMPoly
    {f0 : Word → Bool} {L0 : Word → Word} (cL dL : Nat)
    (hLcore : CorePolyTimeFn L0)
    (hLlen : ∀ x : Word, (L0 x).length ≤ cL * Nat.log 2 (x.length + 1) + dL)
    (S : PolyTimeOneOracleIH f0 L0) (target : Bool) :
    InCoreAMPoly (fun x => decide (f0 x = target)) := by
  -- Parameters as functions of input length `n`:
  let sFn (n : Nat) : Nat := 8 * (n + 6)
  let tFn (n : Nat) : Nat := 2 * sFn n
  let rLenFn (n : Nat) : Nat := S.cr * (n + 1) ^ S.kr
  let LinFn (n : Nat) : Nat := tFn n * rLenFn n
  let MmaxFn (n : Nat) : Nat := LinFn n + 3
  -- Extract polynomial length bounds on `E` and `B`:
  obtain ⟨cE, kE, hElen⟩ := corePolyTimeFn_len_bound S.hE
  -- Bound on `|pairWord q (B q)|` for any query `q = S.E (pairWord x r)` with `|x| = n, |r| = rLenFn n`:
  let kP := max 1 S.kr
  let cP := 4 + S.cr
  have hpair_bd : ∀ (n : Nat) (x r : Word), x.length = n → r.length = rLenFn n →
      (pairWord x r).length + 1 ≤ cP * (n + 1) ^ kP := by
    intro n x r hx hr
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : n ≤ (n + 1) ^ kP :=
      le_trans (Nat.le_succ n) (Nat.le_self_pow (by dsimp only [kP]; omega) (n + 1))
    have h2 : (n + 1) ^ S.kr ≤ (n + 1) ^ kP := Nat.pow_le_pow_right hn1 (le_max_right _ _)
    have h3 : 1 ≤ (n + 1) ^ kP := Nat.one_le_pow kP (n + 1) hn1
    have hpl : (pairWord x r).length = 2 * n + 1 + S.cr * (n + 1) ^ S.kr := by
      rw [pairWord_length, hx, hr]; dsimp only [rLenFn]; omega
    have hr' : S.cr * (n + 1) ^ S.kr ≤ S.cr * (n + 1) ^ kP := Nat.mul_le_mul_left _ h2
    dsimp only [cP]
    calc (pairWord x r).length + 1
        = 2 * n + S.cr * (n + 1) ^ S.kr + 2 := by omega
      _ ≤ 2 * (n + 1) ^ kP + S.cr * (n + 1) ^ kP + 2 * (n + 1) ^ kP := by omega
      _ = (4 + S.cr) * (n + 1) ^ kP := by ring
  let cQ := cE * cP ^ kE + 1
  let kQ := kP * kE
  let cQA := 2 * cQ + S.ca * cQ ^ S.ka + 1
  let kQA := max kQ (kQ * S.ka)
  have hqa_bd : ∀ (n : Nat) (x r : Word), x.length = n → r.length = rLenFn n →
      (pairWord (S.E (pairWord x r)) (S.B (S.E (pairWord x r)))).length <
        cQA * (n + 1) ^ kQA + 1 := by
    intro n x r hx hr
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1Q : 1 ≤ (n + 1) ^ kQ := Nat.one_le_pow kQ (n + 1) hn1
    have h1A : 1 ≤ (n + 1) ^ kQA := Nat.one_le_pow kQA (n + 1) hn1
    let q := S.E (pairWord x r)
    have hq_le : q.length + 1 ≤ cQ * (n + 1) ^ kQ := by
      have hE' := hElen (pairWord x r)
      have hpow : ((pairWord x r).length + 1) ^ kE ≤ cP ^ kE * (n + 1) ^ kQ := by
        calc ((pairWord x r).length + 1) ^ kE
            ≤ (cP * (n + 1) ^ kP) ^ kE := Nat.pow_le_pow_left (hpair_bd n x r hx hr) kE
          _ = cP ^ kE * (n + 1) ^ kQ := by rw [Nat.mul_pow, ← Nat.pow_mul]
      have hmul : cE * ((pairWord x r).length + 1) ^ kE ≤ (cE * cP ^ kE) * (n + 1) ^ kQ := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cE hpow
      dsimp only [q, cQ]
      calc (S.E (pairWord x r)).length + 1
          ≤ (cE * cP ^ kE) * (n + 1) ^ kQ + 1 * (n + 1) ^ kQ := by omega
        _ = (cE * cP ^ kE + 1) * (n + 1) ^ kQ := by ring
    have hq1 : q.length ≤ cQ * (n + 1) ^ kQA := by
      have hp : (n + 1) ^ kQ ≤ (n + 1) ^ kQA := Nat.pow_le_pow_right hn1 (le_max_left _ _)
      have := Nat.mul_le_mul_left cQ hp
      omega
    have hB1 : (S.B q).length ≤ (S.ca * cQ ^ S.ka) * (n + 1) ^ kQA := by
      have hB := S.hB_len q
      have hpow : (q.length + 1) ^ S.ka ≤ cQ ^ S.ka * (n + 1) ^ (kQ * S.ka) := by
        calc (q.length + 1) ^ S.ka
            ≤ (cQ * (n + 1) ^ kQ) ^ S.ka := Nat.pow_le_pow_left hq_le S.ka
          _ = cQ ^ S.ka * (n + 1) ^ (kQ * S.ka) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      have hp : (n + 1) ^ (kQ * S.ka) ≤ (n + 1) ^ kQA :=
        Nat.pow_le_pow_right hn1 (le_max_right _ _)
      exact hB.trans (by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S.ca (hpow.trans (Nat.mul_le_mul_left _ hp)))
    have hpl : (pairWord q (S.B q)).length = 2 * q.length + 1 + (S.B q).length := by
      rw [pairWord_length]; omega
    dsimp only [cQA]
    have hle : (pairWord q (S.B q)).length ≤ (2 * cQ + S.ca * cQ ^ S.ka + 1) * (n + 1) ^ kQA := by
      calc (pairWord q (S.B q)).length
          = 2 * q.length + 1 + (S.B q).length := hpl
        _ ≤ 2 * (cQ * (n + 1) ^ kQA) + 1 * (n + 1) ^ kQA + (S.ca * cQ ^ S.ka) * (n + 1) ^ kQA := by
            omega
        _ = (2 * cQ + S.ca * cQ ^ S.ka + 1) * (n + 1) ^ kQA := by ring
    exact Nat.lt_succ_of_le hle
  -- For each `(n, ℓ)`, construct the good bucket payload (using Classical choice on `afk89_exists_good_advice_tuple`
  -- whenever bucket `(n, ℓ)` is nonempty, else a default empty payload):
  let qStride (n : Nat) : Nat := cQA * (n + 1) ^ kQA + 1
  let bucketData (n : Nat) (ℓ : Word) :
      { p : Nat × List Word // p.1 ≤ MmaxFn n ∧ p.2.length = tFn n ∧
          (∀ q ∈ p.2, (pairWord q (S.B q)).length < qStride n) ∧
          (∀ x₀ : Word, x₀.length = n → L0 x₀ = ℓ →
            let N := ((wordsOfLen (LinFn n)).filter fun w =>
              decide (qTuple S.E x₀ (rLenFn n) (tFn n) w = p.2)).length
            1 ≤ N ∧ 4 * N ≤ 2 ^ p.1 ∧ 2 ^ p.1 ≤ 8 * N ∧
            16 * ((wordsOfLen (LinFn n)).filter fun w =>
              decide (qTuple S.E x₀ (rLenFn n) (tFn n) w = p.2) &&
              decide (sFn n ≤ blockCount (fun r =>
                !(decide (S.D (pairWord (pairWord x₀ r) (S.B (S.E (pairWord x₀ r)))) = [f0 x₀])))
                (rLenFn n) (tFn n) w)).length ≤ N) } :=
    if hex : ∃ x₀ : Word, x₀.length = n ∧ L0 x₀ = ℓ then
      let x₀ := Classical.choose hex
      have hx₀ := Classical.choose_spec hex
      have hgood := afk89_exists_good_advice_tuple S n ℓ x₀ hx₀.1 hx₀.2
      let w₀ := Classical.choose hgood
      have hw₀ := Classical.choose_spec hgood
      let qs := qTuple S.E x₀ (rLenFn n) (tFn n) w₀
      let N := ((wordsOfLen (LinFn n)).filter fun w =>
        decide (qTuple S.E x₀ (rLenFn n) (tFn n) w = qs)).length
      let m := Nat.log 2 N + 3
      ⟨(m, qs), by
        have hN_pos : 1 ≤ N := hw₀.2.1
        have hN_le : N ≤ 2 ^ LinFn n := by
          calc N ≤ (wordsOfLen (LinFn n)).length := List.length_filter_le _ _
            _ = 2 ^ LinFn n := wordsOfLen_length _
        have hm_le : m ≤ MmaxFn n := by
          have hlog : Nat.log 2 N ≤ LinFn n := by
            calc Nat.log 2 N ≤ Nat.log 2 (2 ^ LinFn n) := Nat.log_mono_right hN_le
              _ = LinFn n := Nat.log_pow (by decide) _
          dsimp only [m, MmaxFn]; omega
        have h4N : 4 * N ≤ 2 ^ m := by
          have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
          dsimp only [m]
          rw [show Nat.log 2 N + 3 = (Nat.log 2 N + 1) + 2 by omega, Nat.pow_add]
          omega
        have h8N : 2 ^ m ≤ 8 * N := by
          have hle : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
          dsimp only [m]
          rw [Nat.pow_add]
          omega
        refine ⟨hm_le, qTuple_length S.E x₀ (rLenFn n) (tFn n) w₀, ?_, ?_⟩
        · intro q hq
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
          have hi' : i < tFn n := by rw [qTuple_length] at hi; exact hi
          have hqt := qTuple_getElem S.E x₀ (rLenFn n) (tFn n) w₀ i hi'
          simp only [List.get_eq_getElem] at hqt
          rw [hqt]
          have hw₀len : w₀.length = tFn n * rLenFn n := (mem_wordsOfLen_iff _ _).mp hw₀.1
          have hri_len : ((w₀.drop (i * rLenFn n)).take (rLenFn n)).length = rLenFn n := by
            rw [List.length_take, List.length_drop, hw₀len]
            have : (i + 1) * rLenFn n ≤ tFn n * rLenFn n := Nat.mul_le_mul_right _ hi'
            rw [Nat.succ_mul] at this
            omega
          exact hqa_bd n x₀ _ hx₀.1 hri_len
        · intro x hxlen hxL
          have hsp := hw₀.2.2 x hxlen hxL
          have hNx : ((wordsOfLen (LinFn n)).filter fun w =>
              decide (qTuple S.E x (rLenFn n) (tFn n) w = qs)).length = N := hsp.1
          rw [hNx]
          exact ⟨hN_pos, h4N, h8N, hsp.2⟩⟩
    else
      -- Empty bucket: use dummy `m = 0` and `tFn n` copies of `S.E (pairWord (0^n) (0^rLen))`.
      let qDummy := S.E (pairWord (List.replicate n false) (List.replicate (rLenFn n) false))
      ⟨(0, List.replicate (tFn n) qDummy), by
        refine ⟨Nat.zero_le _, List.length_replicate, ?_, fun x hxlen hxL =>
          False.elim (hex ⟨x, hxlen, hxL⟩)⟩
        intro q hq
        rw [List.mem_replicate] at hq
        rw [hq.2]
        exact hqa_bd n _ _ List.length_replicate List.length_replicate⟩
  -- Encode each bucket payload `payload n ℓ = pairWord (1^m) (pairWord (1^qStride) qaArr)`:
  let qaArrFn (n : Nat) (ℓ : Word) : Word :=
    ((bucketData n ℓ).1.2.map fun q => encodeVarWord (pairWord q (S.B q)) (qStride n)).flatMap id
  let payloadFn (n : Nat) (ℓ : Word) : Word :=
    pairWord (List.replicate (bucketData n ℓ).1.1 true)
      (pairWord (List.replicate (qStride n) true) (qaArrFn n ℓ))
  have hqaArr_len : ∀ n ℓ, (qaArrFn n ℓ).length = tFn n * qStride n := by
    intro n ℓ
    dsimp only [qaArrFn]
    rw [afk_flatMap_length (qStride n), List.length_map, (bucketData n ℓ).2.2.1]
    intro s hs
    rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩
    exact encodeVarWord_length _ ((bucketData n ℓ).2.2.2.1 q hq)
  have hqaArr_slot : ∀ n ℓ i (hi : i < tFn n),
      slotDecode (qaArrFn n ℓ) (qStride n) i =
        pairWord ((bucketData n ℓ).1.2[i]'(by rw [(bucketData n ℓ).2.2.1]; exact hi))
          (S.B ((bucketData n ℓ).1.2[i]'(by rw [(bucketData n ℓ).2.2.1]; exact hi))) := by
    intro n ℓ i hi
    unfold slotDecode
    dsimp only [qaArrFn]
    have hsl : ∀ s ∈ (bucketData n ℓ).1.2.map
        (fun q => encodeVarWord (pairWord q (S.B q)) (qStride n)), s.length = qStride n := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩
      exact encodeVarWord_length _ ((bucketData n ℓ).2.2.2.1 q hq)
    have hi_map : i < ((bucketData n ℓ).1.2.map
        (fun q => encodeVarWord (pairWord q (S.B q)) (qStride n))).length := by
      rw [List.length_map, (bucketData n ℓ).2.2.1]; exact hi
    rw [afk_flatMap_drop_take (qStride n) _ hsl i hi_map, List.getElem_map]
    exact decodeVarWord_encodeVarWord _ ((bucketData n ℓ).2.2.2.1 _ (List.getElem_mem _))
  -- Pack all buckets `ℓ ∈ allWordsLe (cL * Nat.log 2 (n + 1) + dL)` into `adv n`:
  let bLen (n : Nat) : Nat := cL * Nat.log 2 (n + 1) + dL
  let buckets (n : Nat) : List Word := allWordsLe (bLen n)
  let entryStride (n : Nat) : Nat :=
    2 * bLen n + 2 * MmaxFn n + 2 * qStride n + tFn n * qStride n + 5
  have hentry_lt : ∀ (n : Nat) (ℓ : Word), ℓ ∈ buckets n →
      (pairWord ℓ (payloadFn n ℓ)).length < entryStride n := by
    intro n ℓ hℓ
    have hℓlen : ℓ.length ≤ bLen n := (mem_allWordsLe (bLen n) ℓ).mp hℓ
    have hmle : (bucketData n ℓ).1.1 ≤ MmaxFn n := (bucketData n ℓ).2.1
    dsimp only [payloadFn, entryStride]
    simp only [pairWord_length, List.length_replicate, hqaArr_len]
    omega
  let bucketArrFn (n : Nat) : Word :=
    ((buckets n).map fun ℓ => encodeVarWord (pairWord ℓ (payloadFn n ℓ)) (entryStride n)).flatMap id
  let adv (n : Nat) : Word :=
    pairWord (List.replicate (buckets n).length true)
      (pairWord (List.replicate (entryStride n) true) (bucketArrFn n))
  -- Polynomial length bound for `adv n`:
  have hadv_poly : ∃ ca' ka' : Nat, ∀ n : Nat, (adv n).length ≤ ca' * (n + 1) ^ ka' := by
    have hbuckets_le : ∀ n : Nat, (buckets n).length ≤ 2 ^ (dL + 1) * (n + 1) ^ cL := by
      intro n
      have h1 : (buckets n).length < 2 ^ (bLen n + 1) := allWordsLe_length_lt (bLen n)
      have h2 : 2 ^ (bLen n + 1) ≤ 2 ^ (dL + 1) * (n + 1) ^ cL := by
        simpa [bLen, Nat.add_assoc] using two_pow_clog_le cL (dL + 1) n
      omega
    have hlog_le : ∀ n : Nat, Nat.log 2 (n + 1) ≤ n + 1 := fun n =>
      Nat.le_of_lt (Nat.log_lt_self 2 (by omega))
    have ht_le : ∀ n : Nat, tFn n ≤ 96 * (n + 1) := by
      intro n; dsimp only [tFn, sFn]; omega
    have hLin_le : ∀ n : Nat, LinFn n ≤ (96 * S.cr) * (n + 1) ^ (S.kr + 1) := by
      intro n
      dsimp only [LinFn, rLenFn]
      calc tFn n * (S.cr * (n + 1) ^ S.kr)
          ≤ (96 * (n + 1)) * (S.cr * (n + 1) ^ S.kr) := Nat.mul_le_mul_right _ (ht_le n)
        _ = (96 * S.cr) * (n + 1) ^ (S.kr + 1) := by rw [Nat.pow_succ]; ring
    let kS := max (max (S.kr + 1) (kQA + 1)) 1
    let cS := 2 * (cL + dL) + 2 * (96 * S.cr + 3) + 2 * (cQA + 1) + 96 * (cQA + 1) + 5
    have hstride_le : ∀ n : Nat, entryStride n ≤ cS * (n + 1) ^ kS := by
      intro n
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h1 : 1 ≤ (n + 1) ^ kS := Nat.one_le_pow kS (n + 1) hn1
      have hp1 : (n + 1) ≤ (n + 1) ^ kS :=
        Nat.le_self_pow (by dsimp only [kS]; omega) (n + 1)
      have hpKr : (n + 1) ^ (S.kr + 1) ≤ (n + 1) ^ kS :=
        Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _))
      have hpQA : (n + 1) ^ kQA ≤ (n + 1) ^ kS :=
        Nat.pow_le_pow_right hn1 (le_trans (by omega : kQA ≤ kQA + 1)
          (le_trans (le_max_right _ _) (le_max_left _ _)))
      have hpQA1 : (n + 1) ^ (kQA + 1) ≤ (n + 1) ^ kS :=
        Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _))
      have hbL : bLen n ≤ (cL + dL) * (n + 1) ^ kS := by
        dsimp only [bLen]
        calc cL * Nat.log 2 (n + 1) + dL
            ≤ cL * (n + 1) ^ kS + dL * (n + 1) ^ kS :=
              Nat.add_le_add (Nat.mul_le_mul_left cL ((hlog_le n).trans hp1))
                (by calc dL = dL * 1 := (Nat.mul_one dL).symm
                  _ ≤ dL * (n + 1) ^ kS := Nat.mul_le_mul_left dL h1)
          _ = (cL + dL) * (n + 1) ^ kS := by ring
      have hM : MmaxFn n ≤ (96 * S.cr + 3) * (n + 1) ^ kS := by
        dsimp only [MmaxFn]
        have := (hLin_le n).trans (Nat.mul_le_mul_left _ hpKr)
        calc LinFn n + 3 ≤ (96 * S.cr) * (n + 1) ^ kS + 3 * (n + 1) ^ kS := by omega
          _ = (96 * S.cr + 3) * (n + 1) ^ kS := by ring
      have hqS : qStride n ≤ (cQA + 1) * (n + 1) ^ kS := by
        dsimp only [qStride]
        have := Nat.mul_le_mul_left cQA hpQA
        calc cQA * (n + 1) ^ kQA + 1 ≤ cQA * (n + 1) ^ kS + 1 * (n + 1) ^ kS := by omega
          _ = (cQA + 1) * (n + 1) ^ kS := by ring
      have htqS : tFn n * qStride n ≤ (96 * (cQA + 1)) * (n + 1) ^ kS := by
        have hqS' : qStride n ≤ (cQA + 1) * (n + 1) ^ kQA := by
          dsimp only [qStride]
          have h1q : 1 ≤ (n + 1) ^ kQA := Nat.one_le_pow kQA (n + 1) hn1
          calc cQA * (n + 1) ^ kQA + 1 ≤ cQA * (n + 1) ^ kQA + 1 * (n + 1) ^ kQA := by omega
            _ = (cQA + 1) * (n + 1) ^ kQA := by ring
        calc tFn n * qStride n
            ≤ (96 * (n + 1)) * ((cQA + 1) * (n + 1) ^ kQA) := Nat.mul_le_mul (ht_le n) hqS'
          _ = (96 * (cQA + 1)) * (n + 1) ^ (kQA + 1) := by rw [Nat.pow_succ]; ring
          _ ≤ (96 * (cQA + 1)) * (n + 1) ^ kS := Nat.mul_le_mul_left _ hpQA1
      dsimp only [entryStride, cS]
      calc 2 * bLen n + 2 * MmaxFn n + 2 * qStride n + tFn n * qStride n + 5
          ≤ 2 * ((cL + dL) * (n + 1) ^ kS) + 2 * ((96 * S.cr + 3) * (n + 1) ^ kS) +
              2 * ((cQA + 1) * (n + 1) ^ kS) + (96 * (cQA + 1)) * (n + 1) ^ kS +
              5 * (n + 1) ^ kS := by omega
        _ = (2 * (cL + dL) + 2 * (96 * S.cr + 3) + 2 * (cQA + 1) +
              96 * (cQA + 1) + 5) * (n + 1) ^ kS := by ring
    have hbarr_len : ∀ n : Nat, (bucketArrFn n).length = (buckets n).length * entryStride n := by
      intro n
      dsimp only [bucketArrFn]
      rw [afk_flatMap_length (entryStride n), List.length_map]
      intro s hs
      rcases List.mem_map.mp hs with ⟨ℓ, hℓ, rfl⟩
      exact encodeVarWord_length _ (hentry_lt n ℓ hℓ)
    refine ⟨2 * 2 ^ (dL + 1) + 2 * cS + 2 ^ (dL + 1) * cS + 2, cL + kS, fun n => ?_⟩
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : 1 ≤ (n + 1) ^ (cL + kS) := Nat.one_le_pow _ _ hn1
    have hpB : (buckets n).length ≤ 2 ^ (dL + 1) * (n + 1) ^ (cL + kS) :=
      (hbuckets_le n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (Nat.le_add_right _ _)))
    have hpS : entryStride n ≤ cS * (n + 1) ^ (cL + kS) :=
      (hstride_le n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (Nat.le_add_left _ _)))
    have hpBS : (buckets n).length * entryStride n ≤
        (2 ^ (dL + 1) * cS) * (n + 1) ^ (cL + kS) := by
      calc (buckets n).length * entryStride n
          ≤ (2 ^ (dL + 1) * (n + 1) ^ cL) * (cS * (n + 1) ^ kS) :=
            Nat.mul_le_mul (hbuckets_le n) (hstride_le n)
        _ = (2 ^ (dL + 1) * cS) * (n + 1) ^ (cL + kS) := by rw [Nat.pow_add]; ring
    dsimp only [adv]
    simp only [pairWord_length, List.length_replicate, hbarr_len]
    calc 2 * (buckets n).length + (2 * entryStride n + (buckets n).length * entryStride n + 1) + 1
        = 2 * (buckets n).length + 2 * entryStride n + (buckets n).length * entryStride n + 2 := by
            omega
      _ ≤ 2 * (2 ^ (dL + 1) * (n + 1) ^ (cL + kS)) + 2 * (cS * (n + 1) ^ (cL + kS)) +
            (2 ^ (dL + 1) * cS) * (n + 1) ^ (cL + kS) + 2 * (n + 1) ^ (cL + kS) := by omega
      _ = (2 * 2 ^ (dL + 1) + 2 * cS + 2 ^ (dL + 1) * cS + 2) * (n + 1) ^ (cL + kS) := by ring
  obtain ⟨ca', ka', hadv_bd⟩ := hadv_poly
  -- Randomness and witness polynomial bounds:
  -- Arthur randomness length: `rLenAM n = crAM * (n + 1) ^ krAM ≥ 16 * (LinFn n + 2 * MmaxFn n)`.
  let crAM := 16 * (3 * 96 * S.cr + 6)
  let krAM := S.kr + 1
  have hrAM_ge : ∀ (n m : Nat), m ≤ MmaxFn n →
      16 * (LinFn n + 2 * m) ≤ crAM * (n + 1) ^ krAM := by
    intro n m hm
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : 1 ≤ (n + 1) ^ krAM := Nat.one_le_pow krAM (n + 1) hn1
    have ht_le : tFn n ≤ 96 * (n + 1) := by dsimp only [tFn, sFn]; omega
    have hLin : LinFn n ≤ (96 * S.cr) * (n + 1) ^ krAM := by
      dsimp only [LinFn, rLenFn, krAM]
      calc tFn n * (S.cr * (n + 1) ^ S.kr)
          ≤ (96 * (n + 1)) * (S.cr * (n + 1) ^ S.kr) := Nat.mul_le_mul_right _ ht_le
        _ = (96 * S.cr) * (n + 1) ^ (S.kr + 1) := by rw [Nat.pow_succ]; ring
    dsimp only [crAM, MmaxFn] at hm ⊢
    calc 16 * (LinFn n + 2 * m)
        ≤ 16 * (3 * LinFn n + 6) := by omega
      _ ≤ 16 * (3 * ((96 * S.cr) * (n + 1) ^ krAM) + 6 * (n + 1) ^ krAM) := by omega
      _ = 16 * (3 * 96 * S.cr + 6) * (n + 1) ^ krAM := by ring
  -- Witness `w = pairWord jW rVec` length bound (`|jW| < 16`, `|rVec| = LinFn n`):
  let cw := 96 * S.cr + 33
  let kw := S.kr + 1
  have hw_bd : ∀ (n : Nat) (jW rVec : Word), jW.length < 16 → rVec.length = LinFn n →
      (pairWord jW rVec).length ≤ cw * (n + 1) ^ kw := by
    intro n jW rVec hj hr
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : 1 ≤ (n + 1) ^ kw := Nat.one_le_pow kw (n + 1) hn1
    have ht_le : tFn n ≤ 96 * (n + 1) := by dsimp only [tFn, sFn]; omega
    have hLin : LinFn n ≤ (96 * S.cr) * (n + 1) ^ kw := by
      dsimp only [LinFn, rLenFn, kw]
      calc tFn n * (S.cr * (n + 1) ^ S.kr)
          ≤ (96 * (n + 1)) * (S.cr * (n + 1) ^ S.kr) := Nat.mul_le_mul_right _ ht_le
        _ = (96 * S.cr) * (n + 1) ^ (S.kr + 1) := by rw [Nat.pow_succ]; ring
    rw [pairWord_length, hr]
    dsimp only [cw]
    calc 2 * jW.length + LinFn n + 1
        ≤ 33 + LinFn n := by omega
      _ ≤ 33 * (n + 1) ^ kw + (96 * S.cr) * (n + 1) ^ kw := by omega
      _ = (96 * S.cr + 33) * (n + 1) ^ kw := by ring
  -- Define the `CorePolyTimeFn` AM verifier `V (pairWord (pairWord x a) (pairWord ρ w))`:
  let V : Word → Word := fun z =>
    let x := fstWord (fstWord z)
    let a := sndWord (fstWord z)
    let ρ := fstWord (sndWord z)
    let w := sndWord (sndWord z)
    let jW := fstWord w
    let rVec := sndWord w
    let numB := (fstWord a).length
    let stride := (fstWord (sndWord a)).length
    let bArr := sndWord (sndWord a)
    let payload := tableLookup bArr numB stride (L0 x)
    let mW := fstWord payload
    let qStrW := fstWord (sndWord payload)
    let qaArr := sndWord (sndWord payload)
    let s := sFn x.length
    let t := tFn x.length
    let rLen := rLenFn x.length
    let Lin := LinFn x.length
    let m := mW.length
    let K := Lin + 2 * m
    let blk := (ρ.drop (jW.length * K)).take K
    [decide (jW.length < 16) &&
     decide (rVec.length = Lin) &&
     checkCoinsAndMaj S.E S.D target x qaArr qStrW.length rLen t s rVec &&
     decide (toeplitzWordHash Lin m (blk.take (Lin + m)) (blk.drop (Lin + m)) rVec =
       List.replicate m false)]
  have hV_core : CorePolyTimeFn V := by
    have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of core_fst
    have ha : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
    have hρ : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
    have hw : CorePolyTimeFn (fun z => sndWord (sndWord z)) := core_snd_of core_snd
    have hjW : CorePolyTimeFn (fun z => fstWord (sndWord (sndWord z))) := core_fst_of hw
    have hrVec : CorePolyTimeFn (fun z => sndWord (sndWord (sndWord z))) := core_snd_of hw
    have hnumB := core_fst_of ha
    have hstride := core_fst_of (core_snd_of ha)
    have hbArr := core_snd_of (core_snd_of ha)
    have hpayload := core_tableLookup hbArr hnumB hstride (core_comp hLcore hx)
    have hmW := core_fst_of hpayload
    have hqStrW := core_fst_of (core_snd_of hpayload)
    have hqaArr := core_snd_of (core_snd_of hpayload)
    have hsU : CorePolyTimeFn (fun z => List.replicate (sFn (fstWord (fstWord z)).length) true) :=
      (core_unaryLenMul (core_const (List.replicate 8 true))
        (core_append (core_unaryId hx) (core_const (List.replicate 6 true)))).of_eq fun z => by
        simp [sFn]
    have htU : CorePolyTimeFn (fun z => List.replicate (tFn (fstWord (fstWord z)).length) true) :=
      (core_append hsU hsU).of_eq fun z => by
        rw [← List.replicate_add]; dsimp only [tFn]; congr 1; omega
    have hrLenU : CorePolyTimeFn (fun z =>
        List.replicate (rLenFn (fstWord (fstWord z)).length) true) :=
      (core_polyUnary S.cr S.kr hx).of_eq fun _ => rfl
    have hLinU : CorePolyTimeFn (fun z =>
        List.replicate (LinFn (fstWord (fstWord z)).length) true) :=
      (core_unaryLenMul htU hrLenU).of_eq fun z => by
        simp [LinFn]
    have hLmU : CorePolyTimeFn (fun z =>
        List.replicate (LinFn (fstWord (fstWord z)).length) true ++
          fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
            (fstWord (sndWord (fstWord z))).length
            (fstWord (sndWord (sndWord (fstWord z)))).length (L0 (fstWord (fstWord z))))) :=
      core_append hLinU hmW
    have hKU := core_append hLmU hmW
    have hblk : CorePolyTimeFn (fun z =>
        ((fstWord (sndWord z)).drop
          ((fstWord (sndWord (sndWord z))).length *
            (LinFn (fstWord (fstWord z)).length +
              2 * (fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
                (fstWord (sndWord (fstWord z))).length
                (fstWord (sndWord (sndWord (fstWord z)))).length
                (L0 (fstWord (fstWord z))))).length))).take
          (LinFn (fstWord (fstWord z)).length +
            2 * (fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
              (fstWord (sndWord (fstWord z))).length
              (fstWord (sndWord (sndWord (fstWord z)))).length
              (L0 (fstWord (fstWord z))))).length)) :=
      (core_take (core_drop hρ (core_unaryLenMul hjW hKU)) hKU).of_eq fun z => by
        simp only [List.length_append, List.length_replicate]
        have hKeq : LinFn (fstWord (fstWord z)).length +
            (fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
              (fstWord (sndWord (fstWord z))).length
              (fstWord (sndWord (sndWord (fstWord z)))).length
              (L0 (fstWord (fstWord z))))).length +
            (fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
              (fstWord (sndWord (fstWord z))).length
              (fstWord (sndWord (sndWord (fstWord z)))).length
              (L0 (fstWord (fstWord z))))).length =
            LinFn (fstWord (fstWord z)).length +
            2 * (fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
              (fstWord (sndWord (fstWord z))).length
              (fstWord (sndWord (sndWord (fstWord z)))).length
              (L0 (fstWord (fstWord z))))).length := by omega
        rw [hKeq]
    have hAblk := core_take hblk hLmU
    have hbblk := core_drop hblk hLmU
    have hhash := core_toeplitzWordHash hLinU hmW hAblk hbblk hrVec
    have hzeros : CorePolyTimeFn (fun z =>
        List.replicate (fstWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
          (fstWord (sndWord (fstWord z))).length
          (fstWord (sndWord (sndWord (fstWord z)))).length
          (L0 (fstWord (fstWord z))))).length false) := by
      rcases hmW with ⟨wm⟩
      have hmW' : CorePolyTimeFn _ := ⟨wm⟩
      let stepZ (_ _ st : Word) : Word := false :: st
      have hstepZ : CorePolyTimeFn (fun p : Word =>
          stepZ (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        core_consBit_of (core_snd_of core_snd) false
      have hfoldZ := core_boundedIndexFold hmW' (core_const []) hstepZ
        (fun u k st => st.length = k ∧ k ≤ _ ) wm.coeff wm.deg
        (fun _ => ⟨rfl, Nat.zero_le _⟩)
        (fun _ _ _ hk ⟨hl, _⟩ => ⟨by simp [stepZ, hl], hk⟩)
        (fun u _ _ ⟨hl, hk⟩ => hl ▸ hk.trans (wm.len_le u))
      refine hfoldZ.of_eq fun z => ?_
      have hrep : ∀ k : Nat, (List.range k).foldl (fun st _ => false :: st) [] =
          List.replicate k false := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
            rfl
      exact hrep _
    have hc1 : CorePolyTimeFn (fun z => [decide ((fstWord (sndWord (sndWord z))).length < 16)]) :=
      (core_lenLe (core_consBit_of hjW true) (core_const (List.replicate 16 true))).of_eq fun z => by
        simp only [List.length_cons, List.length_replicate, Nat.succ_le_iff]
    have hc2 : CorePolyTimeFn (fun z =>
        [decide ((sndWord (sndWord (sndWord z))).length = LinFn (fstWord (fstWord z)).length)]) :=
      (core_lenEq hrVec hLinU).of_eq fun z => by simp [List.length_replicate]
    have hc3 : CorePolyTimeFn (fun z =>
        [checkCoinsAndMaj S.E S.D target (fstWord (fstWord z))
          (sndWord (sndWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
            (fstWord (sndWord (fstWord z))).length
            (fstWord (sndWord (sndWord (fstWord z)))).length (L0 (fstWord (fstWord z))))))
          (fstWord (sndWord (tableLookup (sndWord (sndWord (sndWord (fstWord z))))
            (fstWord (sndWord (fstWord z))).length
            (fstWord (sndWord (sndWord (fstWord z)))).length (L0 (fstWord (fstWord z)))))).length
          (rLenFn (fstWord (fstWord z)).length)
          (tFn (fstWord (fstWord z)).length)
          (sFn (fstWord (fstWord z)).length)
          (sndWord (sndWord (sndWord z)))]) :=
      (core_checkCoinsAndMaj S.hE S.hD target hx hqaArr hqStrW hrLenU htU hsU hrVec).of_eq
        fun z => by simp only [List.length_replicate]
    have hc4 := core_eqBit hhash hzeros
    exact (core_andBit (core_andBit (core_andBit hc1 hc2) hc3) hc4).of_eq fun z => by
      dsimp only [V]
      simp only [List.length_append, List.length_replicate]
  refine ⟨V, ca', ka', crAM, krAM, cw, kw, adv,
    (corePolyTimeFn_iff_bmPolyTimeFn V).mp hV_core, hadv_bd, fun x => ?_⟩
  -- For fixed `x`, let `n := x.length`, `ℓ := L0 x`, extract the bucket specification:
  let n := x.length
  let ℓ := L0 x
  have hℓ_mem : ℓ ∈ buckets n := (mem_allWordsLe (bLen n) ℓ).mpr (hLlen x)
  obtain ⟨j₀, hj₀, hℓ_eq⟩ := List.getElem_of_mem hℓ_mem
  have hlookup : tableLookup (bucketArrFn n) (buckets n).length (entryStride n) ℓ =
      payloadFn n ℓ := by
    have hslot_b : ∀ j (hj : j < (buckets n).length),
        slotDecode (bucketArrFn n) (entryStride n) j =
          pairWord ((buckets n).get ⟨j, hj⟩) (payloadFn n ((buckets n).get ⟨j, hj⟩)) := by
      intro j hj
      unfold slotDecode
      dsimp only [bucketArrFn]
      have hsl : ∀ s ∈ (buckets n).map
          (fun b => encodeVarWord (pairWord b (payloadFn n b)) (entryStride n)),
          s.length = entryStride n := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨b, hb, rfl⟩
        exact encodeVarWord_length _ (hentry_lt n b hb)
      have hj_map : j < ((buckets n).map
          (fun b => encodeVarWord (pairWord b (payloadFn n b)) (entryStride n))).length := by
        rw [List.length_map]; exact hj
      rw [afk_flatMap_drop_take (entryStride n) _ hsl j hj_map, List.getElem_map]
      simpa only [List.get_eq_getElem] using
        decodeVarWord_encodeVarWord _ (hentry_lt n _ (List.getElem_mem hj))
    refine tableLookup_unique_hit (bucketArrFn n) (buckets n).length (entryStride n) ℓ j₀ hj₀
      (payloadFn n ℓ) (by rw [hslot_b j₀ hj₀, List.get_eq_getElem, hℓ_eq]) ?_
    intro j hj hne
    rw [hslot_b j hj, fstWord_pairWord, List.get_eq_getElem, ← hℓ_eq]
    intro heq
    have hfin : (⟨j, hj⟩ : Fin (buckets n).length) = ⟨j₀, hj₀⟩ :=
      (List.nodup_iff_injective_getElem.mp (allWordsLe_nodup (bLen n))) heq
    exact hne (Fin.mk.inj hfin)
  -- Extract bucket parameters `(m, qs)` and fiber guarantees for `x`:
  let m := (bucketData n ℓ).1.1
  let qs := (bucketData n ℓ).1.2
  have hm_le : m ≤ MmaxFn n := (bucketData n ℓ).2.1
  have hqs_len : qs.length = tFn n := (bucketData n ℓ).2.2.1
  have hspec_x := (bucketData n ℓ).2.2.2.2 x rfl rfl
  let Lin := LinFn n
  let K := Lin + 2 * m
  let N := ((wordsOfLen Lin).filter fun w => decide (qTuple S.E x (rLenFn n) (tFn n) w = qs)).length
  have hN_pos : 1 ≤ N := hspec_x.1
  have h4N : 4 * N ≤ 2 ^ m := hspec_x.2.1
  have h8N : 2 ^ m ≤ 8 * N := hspec_x.2.2.1
  have h16bad : 16 * ((wordsOfLen Lin).filter fun w =>
      decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
      decide (sFn n ≤ blockCount (fun r =>
        !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
        (rLenFn n) (tFn n) w)).length ≤ N := hspec_x.2.2.2
  -- Define the witness subset `S_tgt ⊆ wordsOfLen Lin` of valid coin-vectors voting `target`:
  let S_tgt : List Word := (wordsOfLen Lin).filter fun rVec =>
    decide (qTuple S.E x (rLenFn n) (tFn n) rVec = qs) &&
    decide (sFn n + 1 ≤ ((List.range (tFn n)).filter fun i =>
      decide (S.D (pairWord (pairWord x ((rVec.drop (i * rLenFn n)).take (rLenFn n)))
        (S.B (qs[i]?.getD []))) = [target])).length)
  have hStgt_nd : S_tgt.Nodup := (wordsOfLen_nodup Lin).filter _
  have hStgt_len : ∀ rVec ∈ S_tgt, rVec.length = Lin := fun rVec hr =>
    (mem_wordsOfLen_iff Lin rVec).mp (List.mem_filter.mp hr).1
  -- Exact equivalence: `∃ w` accepted by `V` on `(x, adv n, ρ, w)` ↔ `or16Pred K hit_Stgt (ρ.take (16 * K))`!
  let hitStgt (k : Word) : Bool :=
    S_tgt.any fun rVec =>
      decide (toeplitzWordHash Lin m (k.take (Lin + m)) (k.drop (Lin + m)) rVec =
        List.replicate m false)
  have hacc_iff : ∀ ρ : Word,
      (∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
        V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true]) ↔
      or16Pred K hitStgt (ρ.take (16 * K)) = true := by
    intro ρ
    have hV_simp : ∀ w : Word,
        V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true] ↔
          ((fstWord w).length < 16 ∧ (sndWord w).length = Lin ∧
           sndWord w ∈ S_tgt ∧
           let blk := (ρ.drop ((fstWord w).length * K)).take K
           toeplitzWordHash Lin m (blk.take (Lin + m)) (blk.drop (Lin + m)) (sndWord w) =
             List.replicate m false) := by
      intro w
      dsimp only [V, adv]
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate,
        show x.length = n from rfl, show L0 x = ℓ from rfl, hlookup, payloadFn,
        List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq]
      let as_ := qs.map S.B
      have hchk := checkCoinsAndMaj_eq_true_iff S.E S.D target x (qaArrFn n ℓ) (qStride n)
        (rLenFn n) (tFn n) (sFn n) (sndWord w) qs as_ hqs_len
        (by dsimp only [as_]; rw [List.length_map, hqs_len]) (fun i hi => by
          simpa [as_, List.getElem_map] using hqaArr_slot n ℓ i hi)
      rw [hchk]
      have hmap_get : ∀ i < tFn n, as_[i]?.getD [] = S.B (qs[i]?.getD []) := by
        intro i hi
        have hiq : i < qs.length := by omega
        dsimp only [as_]
        rw [List.getElem?_map, List.getElem?_eq_getElem hiq, Option.map_some, Option.getD_some,
          Option.getD_some]
      have hfilt_eq : ((List.range (tFn n)).filter fun i =>
          decide (S.D (pairWord (pairWord x (((sndWord w).drop (i * rLenFn n)).take (rLenFn n)))
            (as_[i]?.getD [])) = [target])) =
          ((List.range (tFn n)).filter fun i =>
            decide (S.D (pairWord (pairWord x (((sndWord w).drop (i * rLenFn n)).take (rLenFn n)))
              (S.B (qs[i]?.getD []))) = [target])) :=
        List.filter_congr fun i hi => by rw [hmap_get i (List.mem_range.mp hi)]
      rw [hfilt_eq]
      constructor
      · rintro ⟨⟨⟨hj, hr⟩, hq, hmaj⟩, hhash⟩
        refine ⟨hj, hr, ?_, hhash⟩
        exact List.mem_filter.mpr ⟨(mem_wordsOfLen_iff Lin _).mpr hr,
          by simp [hq, hmaj]⟩
      · rintro ⟨hj, hr, hmem, hhash⟩
        rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
        exact ⟨⟨⟨hj, hr⟩, hmem.2.1, hmem.2.2⟩, hhash⟩
    constructor
    · rintro ⟨w, _, hV⟩
      obtain ⟨hj, _, hmem, hhash⟩ := (hV_simp w).mp hV
      unfold or16Pred
      rw [List.any_eq_true]
      refine ⟨(fstWord w).length, List.mem_range.mpr hj, ?_⟩
      dsimp only [hitStgt]
      rw [List.any_eq_true]
      have htake_eq : ((ρ.take (16 * K)).drop ((fstWord w).length * K)).take K =
          (ρ.drop ((fstWord w).length * K)).take K := by
        rw [List.drop_take, List.take_take]
        congr 1
        have : ((fstWord w).length + 1) * K ≤ 16 * K := Nat.mul_le_mul_right K hj
        rw [Nat.succ_mul] at this
        omega
      rw [htake_eq]
      exact ⟨sndWord w, hmem, decide_eq_true hhash⟩
    · intro hor
      unfold or16Pred at hor
      rw [List.any_eq_true] at hor
      rcases hor with ⟨j, hj_mem, hhit⟩
      have hj : j < 16 := List.mem_range.mp hj_mem
      dsimp only [hitStgt] at hhit
      rw [List.any_eq_true] at hhit
      rcases hhit with ⟨rVec, hrMem, hhash⟩
      have hrLen' : rVec.length = Lin := hStgt_len rVec hrMem
      let w := pairWord (List.replicate j true) rVec
      refine ⟨w, hw_bd n (List.replicate j true) rVec (by simp [hj]) hrLen', ?_⟩
      refine (hV_simp w).mpr ⟨by simp [w, hj], by simp [w, hrLen'], by simpa [w] using hrMem, ?_⟩
      have htake_eq : ((ρ.take (16 * K)).drop (j * K)).take K = (ρ.drop (j * K)).take K := by
        rw [List.drop_take, List.take_take]
        congr 1
        have : (j + 1) * K ≤ 16 * K := Nat.mul_le_mul_right K hj
        rw [Nat.succ_mul] at this
        omega
      simpa [w, htake_eq] using of_decide_eq_true hhash
  -- Relate the filtered count on `wordsOfLen (crAM * (n + 1) ^ krAM)` to `or16Pred K hitStgt`:
  have h16K_le : 16 * K ≤ crAM * (n + 1) ^ krAM := hrAM_ge n m hm_le
  have hcount_eq :
      ((wordsOfLen (crAM * (n + 1) ^ krAM)).filter fun ρ =>
        decide (∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
          V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true])).length =
      ((wordsOfLen (16 * K)).filter (or16Pred K hitStgt)).length *
        2 ^ (crAM * (n + 1) ^ krAM - 16 * K) := by
    rw [← filter_wordsOfLen_prefix (16 * K) (crAM * (n + 1) ^ krAM) h16K_le (or16Pred K hitStgt)]
    congr 1
    refine List.filter_congr fun ρ _ => Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]; exact hacc_iff ρ)
  have hpow_split : 2 ^ (crAM * (n + 1) ^ krAM) =
      2 ^ (16 * K) * 2 ^ (crAM * (n + 1) ^ krAM - 16 * K) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h16K_le]
  -- Now compare `S_tgt.length` with `N` in both branches (`f0 x = target` vs `f0 x ≠ target`)!
  have hbonf := toeplitz_bonferroni_hit_bounds Lin m S_tgt hStgt_nd hStgt_len
  have hamp := or16_amp_bounds K hitStgt
  -- Connect the vote count on `rVec` with `qTuple S.E x rLen t rVec = qs` to `blockCount`:
  have hvote_eq : ∀ rVec : Word, qTuple S.E x (rLenFn n) (tFn n) rVec = qs →
      ((List.range (tFn n)).filter fun i =>
        decide (S.D (pairWord (pairWord x ((rVec.drop (i * rLenFn n)).take (rLenFn n)))
          (S.B (qs[i]?.getD []))) = [target])).length =
      blockCount (fun r => decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [target]))
        (rLenFn n) (tFn n) rVec := by
    intro rVec hq
    rw [blockCount_eq_range_filter]
    congr 1
    refine List.filter_congr fun i hi => ?_
    have hi' : i < tFn n := List.mem_range.mp hi
    have hqi : qs[i]?.getD [] = S.E (pairWord x ((rVec.drop (i * rLenFn n)).take (rLenFn n))) := by
      have hiq : i < qs.length := by omega
      have hqt := qTuple_getElem S.E x (rLenFn n) (tFn n) rVec i hi'
      simp only [List.get_eq_getElem] at hqt
      rw [List.getElem?_eq_getElem hiq, Option.getD_some, ← hqt]
      simp [hq]
    rw [hqi]
  constructor
  · -- Completeness (`f0 x = target`): `16 * S_tgt.length ≥ 15 * N` and `S_tgt.length ≤ N`.
    intro hfx
    have hfx' : f0 x = target := of_decide_eq_true hfx
    have hStgt_le_N : S_tgt.length ≤ N := by
      dsimp only [S_tgt, N]
      generalize wordsOfLen Lin = u
      induction u with
      | nil => simp
      | cons a as ih =>
          rw [List.filter_cons, List.filter_cons]
          cases h1 : decide (qTuple S.E x (rLenFn n) (tFn n) a = qs) <;>
            cases h2 : decide (sFn n + 1 ≤ ((List.range (tFn n)).filter fun i =>
              decide (S.D (pairWord (pairWord x ((a.drop (i * rLenFn n)).take (rLenFn n)))
                (S.B (qs[i]?.getD []))) = [target])).length) <;>
            simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;>
            omega
    have hN_le_Stgt_bad : N ≤ S_tgt.length + ((wordsOfLen Lin).filter fun w =>
        decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
        decide (sFn n ≤ blockCount (fun r =>
          !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
          (rLenFn n) (tFn n) w)).length := by
      dsimp only [N, S_tgt]
      have hgen : ∀ u : List Word,
          (u.filter fun w => decide (qTuple S.E x (rLenFn n) (tFn n) w = qs)).length ≤
          (u.filter fun w =>
            decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
            decide (sFn n + 1 ≤ ((List.range (tFn n)).filter fun i =>
              decide (S.D (pairWord (pairWord x ((w.drop (i * rLenFn n)).take (rLenFn n)))
                (S.B (qs[i]?.getD []))) = [target])).length)).length +
          (u.filter fun w =>
            decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
            decide (sFn n ≤ blockCount (fun r =>
              !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
              (rLenFn n) (tFn n) w)).length := by
        intro u
        induction u with
        | nil => simp
        | cons w ws ih =>
            rw [List.filter_cons, List.filter_cons, List.filter_cons]
            by_cases hq : qTuple S.E x (rLenFn n) (tFn n) w = qs
            · have hv := hvote_eq w hq
              have hadd := blockCount_add_neg
                (fun r => decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [target]))
                (rLenFn n) (tFn n) w
              have hsum2 : ((List.range (tFn n)).filter fun i =>
                    decide (S.D (pairWord (pairWord x ((w.drop (i * rLenFn n)).take (rLenFn n)))
                      (S.B (qs[i]?.getD []))) = [target])).length +
                  blockCount (fun r =>
                    !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
                    (rLenFn n) (tFn n) w = 2 * sFn n := by
                rw [hv, hfx']; exact hadd
              have hor : sFn n + 1 ≤ ((List.range (tFn n)).filter fun i =>
                  decide (S.D (pairWord (pairWord x ((w.drop (i * rLenFn n)).take (rLenFn n)))
                    (S.B (qs[i]?.getD []))) = [target])).length ∨
                  sFn n ≤ blockCount (fun r =>
                    !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
                    (rLenFn n) (tFn n) w := by omega
              rcases hor with h1 | h2
              · rw [decide_eq_true hq, decide_eq_true h1]
                simp only [Bool.true_and, ↓reduceIte, List.length_cons]
                split_ifs
                · simp only [List.length_cons]; omega
                · omega
              · rw [decide_eq_true hq, decide_eq_true h2]
                simp only [Bool.true_and, ↓reduceIte, List.length_cons]
                split_ifs
                · simp only [List.length_cons]; omega
                · omega
            · rw [decide_eq_false hq]
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ih
      exact hgen (wordsOfLen Lin)
    have h15N : 15 * N ≤ 16 * S_tgt.length := by omega
    -- Deduce `2 ^ K ≤ 10 * ((wordsOfLen K).filter hitStgt).length` from `hbonf.2`:
    have h10H : 2 ^ K ≤ 10 * ((wordsOfLen K).filter hitStgt).length := by
      let Hlen := ((wordsOfLen K).filter hitStgt).length
      have hbonf2 : 2 * S_tgt.length * 2 ^ (Lin + m) ≤ 2 * Hlen + S_tgt.length * S_tgt.length * 2 ^ Lin :=
        hbonf.2
      have h4S : 4 * S_tgt.length ≤ 2 ^ m := by omega
      have hsq : 4 * (S_tgt.length * S_tgt.length * 2 ^ Lin) ≤ S_tgt.length * 2 ^ (Lin + m) := by
        calc 4 * (S_tgt.length * S_tgt.length * 2 ^ Lin)
            = S_tgt.length * ((4 * S_tgt.length) * 2 ^ Lin) := by ring
          _ ≤ S_tgt.length * (2 ^ m * 2 ^ Lin) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4S)
          _ = S_tgt.length * 2 ^ (Lin + m) := by rw [Nat.pow_add, Nat.mul_comm (2 ^ Lin)]
      have h7S : 7 * (S_tgt.length * 2 ^ (Lin + m)) ≤ 8 * Hlen := by
        have hmul4 : 4 * (2 * S_tgt.length * 2 ^ (Lin + m)) ≤
            4 * (2 * Hlen + S_tgt.length * S_tgt.length * 2 ^ Lin) :=
          Nat.mul_le_mul_left 4 hbonf2
        linarith
      have h105 : 105 * 2 ^ K ≤ 1024 * Hlen := by
        have hKsplit : 2 ^ K = 2 ^ m * 2 ^ (Lin + m) := by
          dsimp only [K]; rw [← Nat.pow_add, show m + (Lin + m) = Lin + 2 * m by omega]
        rw [hKsplit]
        calc 105 * (2 ^ m * 2 ^ (Lin + m))
            ≤ 105 * ((8 * N) * 2 ^ (Lin + m)) :=
              Nat.mul_le_mul_left 105 (Nat.mul_le_mul_right _ h8N)
          _ = 7 * 8 * (15 * N) * 2 ^ (Lin + m) := by ring
          _ ≤ 7 * 8 * (16 * S_tgt.length) * 2 ^ (Lin + m) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h15N)
          _ = 128 * (7 * (S_tgt.length * 2 ^ (Lin + m))) := by ring
          _ ≤ 128 * (8 * Hlen) := Nat.mul_le_mul_left 128 h7S
          _ = 1024 * Hlen := by ring
      omega
    have hcomp := hamp.2 h10H
    rw [hcount_eq, hpow_split]
    calc 2 * (2 ^ (16 * K) * 2 ^ (crAM * (n + 1) ^ krAM - 16 * K))
        = (2 * 2 ^ (16 * K)) * 2 ^ (crAM * (n + 1) ^ krAM - 16 * K) := by ring
      _ ≤ (3 * ((wordsOfLen (16 * K)).filter (or16Pred K hitStgt)).length) *
            2 ^ (crAM * (n + 1) ^ krAM - 16 * K) := Nat.mul_le_mul_right _ hcomp
      _ = 3 * (((wordsOfLen (16 * K)).filter (or16Pred K hitStgt)).length *
            2 ^ (crAM * (n + 1) ^ krAM - 16 * K)) := by ring
  · -- Soundness (`f0 x ≠ target`): `16 * S_tgt.length ≤ N`.
    intro hfx
    have hne : f0 x ≠ target := of_decide_eq_false hfx
    have hStgt_le_bad : S_tgt.length ≤ ((wordsOfLen Lin).filter fun w =>
        decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
        decide (sFn n ≤ blockCount (fun r =>
          !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
          (rLenFn n) (tFn n) w)).length := by
      dsimp only [S_tgt]
      have hgen : ∀ u : List Word,
          (u.filter fun w =>
            decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
            decide (sFn n + 1 ≤ ((List.range (tFn n)).filter fun i =>
              decide (S.D (pairWord (pairWord x ((w.drop (i * rLenFn n)).take (rLenFn n)))
                (S.B (qs[i]?.getD []))) = [target])).length)).length ≤
          (u.filter fun w =>
            decide (qTuple S.E x (rLenFn n) (tFn n) w = qs) &&
            decide (sFn n ≤ blockCount (fun r =>
              !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
              (rLenFn n) (tFn n) w)).length := by
        intro u
        induction u with
        | nil => simp
        | cons w ws ih =>
            rw [List.filter_cons, List.filter_cons]
            by_cases hq : qTuple S.E x (rLenFn n) (tFn n) w = qs
            · have hv := hvote_eq w hq
              have hmono : ∀ (t' : Nat) (v : Word),
                  blockCount (fun r =>
                    decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [target]))
                    (rLenFn n) t' v ≤
                  blockCount (fun r =>
                    !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
                    (rLenFn n) t' v := by
                intro t'
                induction t' with
                | zero => intro _; simp [blockCount]
                | succ t' iht =>
                    intro v
                    dsimp only [blockCount]
                    have hih := iht (v.drop (rLenFn n))
                    split_ifs with hDt hDf
                    · omega
                    · simp only [decide_eq_true_eq] at hDt
                      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hDf
                      exact False.elim (hne ((List.cons.inj (hDf.symm.trans hDt)).1))
                    · omega
                    · omega
              have hle_bc : ((List.range (tFn n)).filter fun i =>
                    decide (S.D (pairWord (pairWord x ((w.drop (i * rLenFn n)).take (rLenFn n)))
                      (S.B (qs[i]?.getD []))) = [target])).length ≤
                  blockCount (fun r =>
                    !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
                    (rLenFn n) (tFn n) w := by
                rw [hv]; exact hmono (tFn n) w
              by_cases h1 : sFn n + 1 ≤ ((List.range (tFn n)).filter fun i =>
                  decide (S.D (pairWord (pairWord x ((w.drop (i * rLenFn n)).take (rLenFn n)))
                    (S.B (qs[i]?.getD []))) = [target])).length
              · have h2 : sFn n ≤ blockCount (fun r =>
                    !(decide (S.D (pairWord (pairWord x r) (S.B (S.E (pairWord x r)))) = [f0 x])))
                    (rLenFn n) (tFn n) w := by omega
                rw [decide_eq_true hq, decide_eq_true h1, decide_eq_true h2]
                simp only [Bool.true_and, ↓reduceIte, List.length_cons]
                omega
              · rw [decide_eq_true hq, decide_eq_false h1]
                simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · simp only [List.length_cons]; omega
                · omega
            · rw [decide_eq_false hq]
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ih
      exact hgen (wordsOfLen Lin)
    have h64H : 64 * ((wordsOfLen K).filter hitStgt).length ≤ 2 ^ K := by
      have hKsplit : 2 ^ K = 2 ^ m * 2 ^ (Lin + m) := by
        dsimp only [K]; rw [← Nat.pow_add, show m + (Lin + m) = Lin + 2 * m by omega]
      rw [hKsplit]
      calc 64 * ((wordsOfLen K).filter hitStgt).length
          ≤ 64 * (S_tgt.length * 2 ^ (Lin + m)) := Nat.mul_le_mul_left 64 hbonf.1
        _ = (4 * (16 * S_tgt.length)) * 2 ^ (Lin + m) := by ring
        _ ≤ (4 * N) * 2 ^ (Lin + m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by omega))
        _ ≤ 2 ^ m * 2 ^ (Lin + m) := Nat.mul_le_mul_right _ h4N
    have hsnd := hamp.1 h64H
    rw [hcount_eq, hpow_split]
    calc 3 * (((wordsOfLen (16 * K)).filter (or16Pred K hitStgt)).length *
            2 ^ (crAM * (n + 1) ^ krAM - 16 * K))
        = (3 * ((wordsOfLen (16 * K)).filter (or16Pred K hitStgt)).length) *
            2 ^ (crAM * (n + 1) ^ krAM - 16 * K) := by ring
      _ ≤ 2 ^ (16 * K) * 2 ^ (crAM * (n + 1) ^ krAM - 16 * K) := Nat.mul_le_mul_right _ hsnd

open Classical in
/-- **AFK89 Flagship Theorem 1 (`O(log n)`-Leakage ⇒ `AM/poly ∩ coAM/poly`):**
Every Boolean function `f : Word → Bool` admitting a polynomial-time `1`-oracle instance-hiding
scheme with `O(log n)`-bit leakage and bounded error `≤ 1/3` lies in `AM/poly ∩ coAM/poly`. -/
theorem afk89_log_leakage_in_am_inter_coam_poly {f : Word → Bool}
    (h : PolyTimeLogLeakageIH f) :
    InCoreAMPoly f ∧ InCoreCoAMPoly f := by
  rcases h with ⟨L, c, d, hLcore, hLlen, ⟨S⟩⟩
  have hT := afk89_log_leakage_target_in_coreAMPoly c d hLcore hLlen S true
  have hF := afk89_log_leakage_target_in_coreAMPoly c d hLcore hLlen S false
  have hEqT : (fun x => decide (f x = true)) = f := funext fun x => by cases f x <;> rfl
  have hEqF : (fun x => decide (f x = false)) = (fun x => !f x) :=
    funext fun x => by cases f x <;> rfl
  rw [hEqT] at hT
  rw [hEqF] at hF
  exact ⟨hT, hF⟩

open Classical in
/-- **AFK89 Corollary (`O(log n)`-Leakage ⇒ `NP/poly ∩ coNP/poly`):**
By Adleman's derandomization (`inCoreAMPoly_implies_inNPPoly`), every Boolean function with an
`O(log n)`-leakage `1`-oracle instance-hiding scheme lies in `NP/poly ∩ coNP/poly`. -/
theorem afk89_log_leakage_in_np_inter_conp_poly {f : Word → Bool}
    (h : PolyTimeLogLeakageIH f) :
    InNPPoly f ∧ InCoNPPoly f :=
  let ⟨hAM, hCoAM⟩ := afk89_log_leakage_in_am_inter_coam_poly h
  ⟨inCoreAMPoly_implies_inNPPoly hAM, inCoreAMPoly_implies_inNPPoly hCoAM⟩

open Classical in
/-- **AFK89 Length-Hiding `AM/poly ∩ coAM/poly` Collapse:**
Every Boolean function admitting a `1`-oracle length-hiding scheme lies in `AM/poly ∩ coAM/poly`. -/
theorem afk89_one_oracle_hiding_in_am_inter_coam_poly {f : Word → Bool}
    (h : PolyTimeLengthHidingIH f) :
    InCoreAMPoly f ∧ InCoreCoAMPoly f :=
  afk89_log_leakage_in_am_inter_coam_poly (lengthHiding_to_logLeakage h)

open Classical in
/-- **AFK89 Length-Hiding `NP/poly ∩ coNP/poly` Collapse:**
Every Boolean function admitting a `1`-oracle length-hiding scheme lies in `NP/poly ∩ coNP/poly`. -/
theorem afk89_one_oracle_hiding_in_np_inter_conp_poly {f : Word → Bool}
    (h : PolyTimeLengthHidingIH f) :
    InNPPoly f ∧ InCoNPPoly f :=
  afk89_log_leakage_in_np_inter_conp_poly (lengthHiding_to_logLeakage h)

/-- `NP`-hardness under `CorePolyTimeFn` many-one reductions (`satWord ≤_m^p f`). -/
def IsNPHard (f : Word → Bool) : Prop :=
  CorePolyTimeReduces satWord f

/-- `satWord` is trivially `NP`-hard. -/
theorem satWord_isNPHard : IsNPHard satWord :=
  ⟨id, core_id, fun _ => rfl⟩

/-- Every `NP`-complete language (`IsNPManyOneComplete`) is `NP`-hard (`IsNPHard`). -/
theorem isNPManyOneComplete_implies_isNPHard {f : Word → Bool} (h : IsNPManyOneComplete f) :
    IsNPHard f :=
  h.2 satWord inBM_NP_satWord

open Classical in
/-- **AFK89 Flagship Theorem 2 (`NP`-Hard `O(log n)`-Leakage `1`-Oracle Hiding ⇒ `PH = Σ₃ᵖ`):**
If ANY `NP`-hard language `f` admits a polynomial-time `1`-oracle instance-hiding scheme leaking at
most `O(log n)` bits (with error `≤ 1/3`), then:
1. `f ∈ AM/poly ∩ coAM/poly` and `f ∈ NP/poly ∩ coNP/poly`;
2. `SATCertificate.satWord ∈ coNP/poly` and `coNP ⊆ NP/poly`; and
3. By Yap (1983), the entire clocked Polynomial Hierarchy collapses to `Σ₃ᵖ = Π₃ᵖ`. -/
theorem afk89_np_hard_log_leakage_implies_ph_sigma3 {f : Word → Bool}
    (hHard : IsNPHard f) (hIH : PolyTimeLogLeakageIH f) :
    (InCoreAMPoly f ∧ InCoreCoAMPoly f ∧ InNPPoly f ∧ InCoNPPoly f) ∧
    (InCoNPPoly satWord ∧ ∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧
    (∀ K : Word → Bool, InBM_Pi3 K → InBM_Sigma3 K) ∧
    (∀ K : Word → Bool, InBM_Sigma3 K ↔ InBM_Pi3 K) ∧
    (∀ K : Word → Bool, InBM_PH K → InBM_SigmaP 3 K) ∧
    (∀ (m : Nat) (K : Word → Bool), InBM_PiP m K → InBM_SigmaP 3 K) ∧
    (∀ K : Word → Bool, InBM_SigmaP 3 K ↔ InBM_PiP 3 K) := by
  obtain ⟨hAM, hCoAM⟩ := afk89_log_leakage_in_am_inter_coam_poly hIH
  have hNP : InNPPoly f := inCoreAMPoly_implies_inNPPoly hAM
  have hCoNP : InCoNPPoly f := inCoreAMPoly_implies_inNPPoly hCoAM
  obtain ⟨r, hrCore, hrRed⟩ := hHard
  have hSatCoNP : InCoNPPoly satWord := inCoNPPoly_precomp hrCore hrRed hCoNP
  have hAllCoNP : ∀ K : Word → Bool, InCoNP K → InNPPoly K := fun K hK => by
    obtain ⟨g, hgCore, hgRed⟩ := inBM_NP_cookLevin_reduction hK
    have hKeq : ∀ x : Word, K x = !satWord (g x) := fun x => by
      have h := congrArg Bool.not (hgRed x)
      simpa using h
    exact inNPPoly_precomp hgCore hKeq hSatCoNP
  have hPi3Sub : ∀ K : Word → Bool, InBM_Pi3 K → InBM_Sigma3 K := fun _ hK =>
    satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3 hSatCoNP hK
  have hPi3Eq : ∀ K : Word → Bool, InBM_Sigma3 K ↔ InBM_Pi3 K := fun K =>
    satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hSatCoNP K
  have hPiP3Sub : ∀ K : Word → Bool, InBM_PiP 3 K → InBM_SigmaP 3 K := fun K hK =>
    (inBM_Sigma3_iff_inBM_SigmaP3 K).mp (hPi3Sub K ((inBM_Pi3_iff_inBM_PiP3 K).mpr hK))
  obtain ⟨hPH3, hm3, hEq3⟩ := ph_collapse_of_piP_subset (k := 2) hPiP3Sub
  exact ⟨⟨hAM, hCoAM, hNP, hCoNP⟩, ⟨hSatCoNP, hAllCoNP⟩, hPi3Sub, hPi3Eq, hPH3, hm3, hEq3⟩

open Classical in
/-- **AFK89 Main Impossibility Corollary (`NP`-Hard Length-Hiding `1`-Oracle Scheme ⇒ `PH = Σ₃ᵖ`):**
If ANY `NP`-hard language `f` admits a polynomial-time `1`-oracle length-hiding scheme, then
`coNP ⊆ NP/poly`, `satWord ∈ coNP/poly`, and `PH = Σ₃ᵖ = Π₃ᵖ`. -/
theorem afk89_np_hard_one_oracle_hiding_implies_ph_sigma3 {f : Word → Bool}
    (hHard : IsNPHard f) (hIH : PolyTimeLengthHidingIH f) :
    (InCoreAMPoly f ∧ InCoreCoAMPoly f ∧ InNPPoly f ∧ InCoNPPoly f) ∧
    (InCoNPPoly satWord ∧ ∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧
    (∀ K : Word → Bool, InBM_Pi3 K → InBM_Sigma3 K) ∧
    (∀ K : Word → Bool, InBM_Sigma3 K ↔ InBM_Pi3 K) ∧
    (∀ K : Word → Bool, InBM_PH K → InBM_SigmaP 3 K) ∧
    (∀ (m : Nat) (K : Word → Bool), InBM_PiP m K → InBM_SigmaP 3 K) ∧
    (∀ K : Word → Bool, InBM_SigmaP 3 K ↔ InBM_PiP 3 K) :=
  afk89_np_hard_log_leakage_implies_ph_sigma3 hHard (lengthHiding_to_logLeakage hIH)

open Classical in
/-- **Contrapositive AFK89 Impossibility Barrier:**
Unless the Polynomial Hierarchy collapses to the third level (equivalently, unless `Σ₃ᵖ = Π₃ᵖ`,
`coNP ⊆ NP/poly`, and `satWord ∈ coNP/poly`), NO `NP`-hard language—and in particular `satWord`—
admits a `1`-oracle length-hiding or `O(log n)`-leakage instance-hiding scheme. -/
theorem afk89_ph_noncollapse_implies_no_np_hard_hiding
    (hNC : (∃ K : Word → Bool, InBM_PH K ∧ ¬ InBM_SigmaP 3 K) ∨
      (∃ K : Word → Bool, ¬ (InBM_SigmaP 3 K ↔ InBM_PiP 3 K)) ∨
      (∃ K : Word → Bool, InBM_Pi3 K ∧ ¬ InBM_Sigma3 K) ∨
      (∃ K : Word → Bool, InCoNP K ∧ ¬ InNPPoly K) ∨
      ¬ InCoNPPoly satWord) :
    (∀ f : Word → Bool, IsNPHard f → ¬ PolyTimeLogLeakageIH f) ∧
    (∀ f : Word → Bool, IsNPHard f → ¬ PolyTimeLengthHidingIH f) ∧
    ¬ PolyTimeLogLeakageIH satWord ∧
    ¬ PolyTimeLengthHidingIH satWord := by
  have hNoLog : ∀ f : Word → Bool, IsNPHard f → ¬ PolyTimeLogLeakageIH f := by
    intro f hHard hIH
    obtain ⟨_, ⟨hSatCoNP, hAllCoNP⟩, hPi3Sub, _, hPH3, _, hEq3⟩ :=
      afk89_np_hard_log_leakage_implies_ph_sigma3 hHard hIH
    rcases hNC with ⟨K, hPH, hNot⟩ | ⟨K, hNot⟩ | ⟨K, hPi, hNot⟩ | ⟨K, hCo, hNot⟩ | hNot
    · exact hNot (hPH3 K hPH)
    · exact hNot (hEq3 K)
    · exact hNot (hPi3Sub K hPi)
    · exact hNot (hAllCoNP K hCo)
    · exact hNot hSatCoNP
  have hNoLen : ∀ f : Word → Bool, IsNPHard f → ¬ PolyTimeLengthHidingIH f := fun f hHard hLen =>
    hNoLog f hHard (lengthHiding_to_logLeakage hLen)
  exact ⟨hNoLog, hNoLen, hNoLog satWord satWord_isNPHard, hNoLen satWord satWord_isNPHard⟩

end PNP.AFK89NoNPHardHidingAndPHCollapseCore
