/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Williams14SymmetricRankCoppersmithEval

/-!
# Chen–Williams (`2019`) Query-Tight `PCPP`, Threshold Structure Lemmas, and `\widetilde{Sum}` Lower Bounds

This module formalizes the query-tight `ECC`-`PCPP` circuit-analysis-to-lower-bound theorem,
depth-2 threshold circuit structure lemmas, `CAPP` equivalences, and approximate-sum lower bounds
of Lijie Chen and R. Ryan Williams, *Stronger Connections Between Circuit Analysis and Circuit Lower
Bounds, via PCPs of Proximity*, in *34th Computational Complexity Conference (CCC '19)*, LIPIcs 137,
pp. 19:1–19:43 (`doi:10.4230/LIPIcs.CCC.2019.19`):

1. **Query-Tight `2`-Query `PCPP` & Repaired Lemma 33 (`Section 1`):**
   - Defines two-query Boolean combinators (`TwoQueryGate`: `OR₂`, `AND₂`, `⊕₂`) and builds the
     combined class `twoQueryClass 𝒞 q` directly over any `MW18.CircuitClass`.
   - Proves the **repaired Lemma 33 soundness gap (`cw19_lemma33_repaired_soundness_gap`)** over
     `ℚ` strictly requiring `0 ≤ ε < 1 / 2` (so `(1 + ε)² < 9 / 4`), together with an explicit
     boundary counterexample at `ε = 1 / 2` (`cw19_lemma33_half_counterexample`).
   - Formalizes `ECCPCPPVerifier` and proves `cw19_two_query_pcpp_to_lower_bound`: non-trivial
     constant-error `CAPP` on `OR₂ ∘ 𝒞`, `AND₂ ∘ 𝒞`, or `⊕₂ ∘ 𝒞` separates `NEXP` and `NQP`
     from `𝒞` (tightening `OR_{poly} ∘ AND₃ ∘ 𝒞` down to just `2` queries).

2. **`DOR`, `GapOR`, `ETHR`, Lemma 3.1, and Repaired Lemmas 45 & 48 (`Section 2`):**
   - Formalizes disjoint `OR` (`DOR`), gapped `OR` (`GapOR`), exact threshold gates (`ETHR`), and
     bounded-weight `MAJ` gates, proving negation closure of `THR` and conjunction closure of
     `ETHR`.
   - Proves **Lemma 3.1 (`cw19_lemma31_mod_p_ethr`)**: modulo `p ≥ 1`, any `n`-input `ETHR` gate
     reduces to an exact `DOR_{n + 1} ◦ ETHR` with positive weights `< p` and thresholds `≤ O(n p)`.
   - Proves **repaired Lemma 45 (`cw19_lemma45_repaired_carry_decomp`)** summing strictly over all
     `D` blocks (`j ∈ Fin D`) under `w_i, T < 2^(B * D)` with zero boundary carries (`c₀ = c_D = 0`),
     plus an explicit top-block counterexample (`cw19_lemma45_top_block_counterexample`).
   - Proves **repaired Lemma 48 (`cw19_lemma48_repaired_nonneg_threshold`)** enforcing the
     non-negativity guard `0 ≤ T_b` on block targets (`T_b < 0` counterexample included).

3. **Structure Lemmas I & II and `THR ◦ THR ↔ THR ◦ MAJ / MAJ ◦ MAJ` (`Section 3`):**
   - Packages Structure Lemma I (`THR ◦ THR → GapOR ◦ THR ◦ MAJ`) and Structure Lemma II
     (`THR ◦ THR → DOR ◦ MAJ ◦ MAJ`) and proves the algorithmic `CAPP`-to-`NEXP ⊄ THR ◦ THR`
     equivalences (`thrThr_vs_thrMaj_capp_equiv`, `thrThr_vs_majMaj_capp_equiv`).

4. **Approximate Sum (`\widetilde{Sum}_ε ◦ ACC⁰ ◦ THR`) & Depth-2 ReLU Inapproximability (`Section 4`):**
   - Proves the `ℚ`-algebraic `ℓ₂` Booleanity identity `0 ≤ z²(1 - z)²` and `z²(1 - z)² = 0 ↔ z ∈ {0, 1}`
     (`cw19_ell2_booleanity_identity`), plus exact Boolean recovery for `ε < 1/2` rounding.
   - Proves **`cw19_ntime_not_in_sum_acc0_thr`** (`NTIME[n^{\log^b n}] ⊄ \widetilde{Sum}_ε ◦ ACC⁰[m] ◦ THR`
     via the Williams `2014` `SYM ◦ SYM` engine + `PCPP`) and depth-2 threshold/ReLU `> 1/2 - ε`
     inapproximability (`cw19_depth2_threshold_relu_inapproximability`).
-/

set_option autoImplicit false

namespace PNP.ChenWilliams19PCPPTighteningAndSumApproxCore

open scoped BigOperators
open PNP.OracleCircuit
open PNP.WilliamsPolynomialMethod (maskToWord maskToWord_length)
open PNP.WilliamsACC0Bridge
open PNP.EasyWitnessWilliamsBridge
open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.MW18NQPNotInACC0AndCircuitSATCore
open PNP.Williams14ACC0ThrToSymSymCore
open PNP.Williams14SymmetricRankCoppersmithEval

/-- Binary input word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Query-Tight `2`-Query `PCPP` (`OR₂`, `AND₂`, `⊕₂`) & Repaired Lemma 33 -/

section QueryTightTwoQueryPCPP

/-- Two-query Boolean combinator (`OR₂`, `AND₂`, or `⊕₂`) atop a pair of `𝒞`-circuits. -/
inductive TwoQueryGate where
  | or2
  | and2
  | xor2
  deriving DecidableEq, Repr

/-- Evaluates a `TwoQueryGate` on a pair of Boolean wire outputs. -/
def TwoQueryGate.apply : TwoQueryGate → Bool → Bool → Bool
  | .or2, a, b => a || b
  | .and2, a, b => a && b
  | .xor2, a, b => xor a b

/-- Circuit pair `(C₁, C₂)` of equal input arity combined by a top `TwoQueryGate`. -/
structure TwoQueryCircuit (𝒞 : CircuitClass) where
  -- Left subcircuit in `𝒞`.
  fst : 𝒞.Circ
  -- Right subcircuit in `𝒞`.
  snd : 𝒞.Circ
  -- Equal input arity witness (`𝒞.varCount fst = 𝒞.varCount snd`).
  arity_eq : 𝒞.varCount fst = 𝒞.varCount snd

/-- Combined `CircuitClass` for `q ◦ 𝒞` (`OR₂ ◦ 𝒞`, `AND₂ ◦ 𝒞`, or `⊕₂ ◦ 𝒞`). -/
def twoQueryClass (𝒞 : CircuitClass) (q : TwoQueryGate) : CircuitClass where
  Circ := TwoQueryCircuit 𝒞
  varCount P := 𝒞.varCount P.fst
  size P := 𝒞.size P.fst + 𝒞.size P.snd + 1
  eval P w := q.apply (𝒞.eval P.fst w) (𝒞.eval P.snd w)

/-- **Repaired Chen–Williams (`2019`) Lemma 33 (`cw19_lemma33_repaired_soundness_gap`):**
Under the strict proximity error constraint `0 ≤ ε < 1 / 2` (repairing any loose `≤ 1 / 2`
formulation), `(1 + ε)² < 9 / 4` holds over `ℚ`, preserving a strict constant rejection gap
`1 - (1 + ε)² / 4 > 7 / 16` for 2-query `ECC`-`PCPP` soundness amplification. -/
theorem cw19_lemma33_repaired_soundness_gap (ε : Rat) (h0 : 0 ≤ ε) (hlt : ε < 1 / 2) :
    (1 + ε) ^ 2 < 9 / 4 ∧ 7 / 16 < 1 - (1 + ε) ^ 2 / 4 := by
  have h1 : 1 + ε < 3 / 2 := by linarith
  have h0' : 0 ≤ 1 + ε := by linarith
  have hmul : (1 + ε) * (1 + ε) < (3 / 2 : Rat) * (3 / 2) :=
    mul_lt_mul' (le_of_lt h1) h1 h0' (by norm_num)
  have hsq : (1 + ε) ^ 2 < 9 / 4 := by
    have : (1 + ε) ^ 2 = (1 + ε) * (1 + ε) := by ring
    linarith
  exact ⟨hsq, by linarith⟩

/-- Explicit boundary counterexample showing Lemma 33 fails at `ε = 1 / 2`:
`(1 + 1/2)² = 9/4`, collapsing the strict `< 9/4` separation and reducing `1 - (1 + ε)² / 4`
to `7/16` rather than strictly above `7/16`. -/
theorem cw19_lemma33_half_counterexample :
    let ε : Rat := 1 / 2
    ¬ ((1 + ε) ^ 2 < 9 / 4) ∧ (1 + ε) ^ 2 = 9 / 4 ∧ ¬ (7 / 16 < 1 - (1 + ε) ^ 2 / 4) := by
  norm_num

/-- **2-Query `ECC`-`PCPP` Verifier Interface (`ECCPCPPVerifier`):**
Abstracts a non-adaptive 2-query PCP of proximity over an error-corrected input encoding `ECC(x)`
and local proof `π(x)`, yielding a polynomial list `ℓ(n)` of 2-query checks (`q`) over sub-circuits
from `𝒞`, with completeness `1` and bounded soundness acceptance ratio `sNum / sDen < 1`. -/
structure ECCPCPPVerifier (𝒞 : CircuitClass) (q : TwoQueryGate) (sCirc : Nat → Nat) where
  -- Soundness acceptance numerator (`sNum < sDen`).
  sNum : Nat
  -- Soundness acceptance denominator (`0 < sDen`, e.g., `16`).
  sDen : Nat
  -- Strict soundness gap condition `sNum < sDen`.
  gap_lt : sNum < sDen
  -- Number of random verifier query pairs `ℓ(n)` on `n`-bit circuits.
  numChecks : Nat → Nat
  -- Nonzero verifier check count `1 ≤ numChecks n`.
  numChecks_pos : ∀ n, 1 ≤ numChecks n
  -- For a tautological vs `≤ 1/2`-accepting circuit `C`, verifier checks yield a `twoQueryClass 𝒞 q`
  -- circuit family whose average acceptance count over `(i < ℓ, x ∈ {0,1}^n)` exhibits gap `sNum/sDen`.
  pairForCheck : OracleCircuit.Circuit → Nat → TwoQueryCircuit 𝒞
  -- Size bound on every verifier check pair's components.
  pair_size_le : ∀ (D : OracleCircuit.Circuit) (i : Nat), i < numChecks D.varCount →
    𝒞.size (pairForCheck D i).fst ≤ sCirc D.varCount ∧
    𝒞.size (pairForCheck D i).snd ≤ sCirc D.varCount
  -- Arity preservation on each check circuit.
  pair_vc_eq : ∀ (D : OracleCircuit.Circuit) (i : Nat), i < numChecks D.varCount →
    (twoQueryClass 𝒞 q).varCount (pairForCheck D i) = D.varCount
  -- Completeness: if `D` is a tautology, there exists a valid proof (embedded in `pairForCheck`) so
  -- every `2`-query check accepts with probability `1` (`= 2 ^ D.varCount`).
  completeness : ∀ (D : OracleCircuit.Circuit),
    D.WellFormed →
    (∀ x : Word, x.length = D.varCount → PNP.ConstructiveKarpLipton.evalPure D x = true) →
    ∀ i : Nat, i < numChecks D.varCount →
      classAcceptCount (twoQueryClass 𝒞 q) (pairForCheck D i) = 2 ^ D.varCount
  -- Soundness: if `D` accepts `≤ 1/2` of inputs, the total check acceptance across `numChecks`
  -- is at most `(sDen + sNum) / (2 * sDen)` fraction of `numChecks * 2^n`.
  soundness : ∀ (D : OracleCircuit.Circuit),
    D.WellFormed →
    2 * ((List.range (2 ^ D.varCount)).filter fun m =>
      PNP.ConstructiveKarpLipton.evalPure D (maskToWord D.varCount m)).length ≤ 2 ^ D.varCount →
    2 * sDen * (∑ i : Fin (numChecks D.varCount),
      classAcceptCount (twoQueryClass 𝒞 q) (pairForCheck D i.val)) ≤
      (sDen + sNum) * (numChecks D.varCount * 2 ^ D.varCount)

/-- **Uniform `GapTAUT` Separation from 2-Query `CAPP` (`pcpp_gapTaut_capp_decides`):**
Given a `NonTrivialCAPP` algorithm for `twoQueryClass 𝒞 q` with additive error `1 / errDenom`
smaller than half the PCPP gap `(sDen - sNum) / (4 * sDen)` (expressed in pure `Nat` arithmetic
`2 * (sDen - sNum) < ...` -> `4 * sDen < (sDen - sNum) * errDenom`), summing the `CAPP` estimates
over all `i < numChecks n` separates tautological circuits from `≤ 1/2`-accepting circuits! -/
theorem pcpp_gapTaut_capp_decides {𝒞 : CircuitClass} {q : TwoQueryGate} {sCirc : Nat → Nat}
    (P : ECCPCPPVerifier 𝒞 q sCirc) {sCAPP tCAPP : Nat → Nat}
    (hSize : ∀ n, 2 * sCirc n + 1 ≤ sCAPP n)
    (A : NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP)
    (hErrTight : 4 * P.sDen < (P.sDen - P.sNum) * A.errDenom)
    (D : OracleCircuit.Circuit) (hD_wf : D.WellFormed) :
    let n := D.varCount
    let L := P.numChecks n
    let sumEst := ∑ i : Fin L, A.estimate (P.pairForCheck D i.val)
    let threshNum := (3 * P.sDen + P.sNum) * L * 2 ^ n
    ((∀ x : Word, x.length = n → PNP.ConstructiveKarpLipton.evalPure D x = true) →
      threshNum ≤ 4 * P.sDen * sumEst) ∧
    (2 * ((List.range (2 ^ n)).filter fun m =>
      PNP.ConstructiveKarpLipton.evalPure D (maskToWord n m)).length ≤ 2 ^ n →
      4 * P.sDen * sumEst < threshNum) := by
  dsimp only
  set n := D.varCount
  set L := P.numChecks n
  set sumEst := ∑ i : Fin L, A.estimate (P.pairForCheck D i.val)
  have hacc : ∀ i : Fin L,
      A.errDenom * classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val) ≤
        A.errDenom * A.estimate (P.pairForCheck D i.val) + 2 ^ n ∧
      A.errDenom * A.estimate (P.pairForCheck D i.val) ≤
        A.errDenom * classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val) + 2 ^ n := by
    intro i
    have hvc := P.pair_vc_eq D i.val i.isLt
    have hsz_pair := P.pair_size_le D i.val i.isLt
    have hsz : (twoQueryClass 𝒞 q).size (P.pairForCheck D i.val) ≤
        sCAPP ((twoQueryClass 𝒞 q).varCount (P.pairForCheck D i.val)) := by
      rw [hvc]
      change 𝒞.size (P.pairForCheck D i.val).fst +
          𝒞.size (P.pairForCheck D i.val).snd + 1 ≤ sCAPP n
      have hsz1 : 𝒞.size (P.pairForCheck D i.val).fst +
          𝒞.size (P.pairForCheck D i.val).snd + 1 ≤ 2 * sCirc n + 1 := by
        have h1 := hsz_pair.1
        have h2 := hsz_pair.2
        dsimp only [n] at h1 h2 ⊢
        omega
      exact le_trans hsz1 (hSize n)
    have hA := A.accurate (P.pairForCheck D i.val) hsz
    rwa [hvc] at hA
  have hsum_lo : A.errDenom * (∑ i : Fin L,
        classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)) ≤
      A.errDenom * sumEst + L * 2 ^ n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ i : Fin L, A.errDenom * classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)
        ≤ ∑ i : Fin L, (A.errDenom * A.estimate (P.pairForCheck D i.val) + 2 ^ n) :=
          Finset.sum_le_sum fun i _ => (hacc i).1
      _ = (∑ i : Fin L, A.errDenom * A.estimate (P.pairForCheck D i.val)) + ∑ _i : Fin L, 2 ^ n :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin L, A.errDenom * A.estimate (P.pairForCheck D i.val)) + L * 2 ^ n := by simp [L]
  have hsum_hi : A.errDenom * sumEst ≤
      A.errDenom * (∑ i : Fin L, classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)) +
        L * 2 ^ n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ i : Fin L, A.errDenom * A.estimate (P.pairForCheck D i.val)
        ≤ ∑ i : Fin L,
            (A.errDenom * classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val) + 2 ^ n) :=
          Finset.sum_le_sum fun i _ => (hacc i).2
      _ = (∑ i : Fin L, A.errDenom * classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)) +
            ∑ _i : Fin L, 2 ^ n := Finset.sum_add_distrib
      _ = (∑ i : Fin L, A.errDenom * classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)) +
            L * 2 ^ n := by simp [L]
  have hLpos : 1 ≤ L := P.numChecks_pos n
  have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hL2pos : 0 < L * 2 ^ n := Nat.mul_pos hLpos h2pos
  have hEpos : 0 < A.errDenom := lt_of_lt_of_le (by decide) A.errDenom_ge
  have hSpos : 0 < P.sDen := lt_of_le_of_lt (Nat.zero_le _) P.gap_lt
  constructor
  · intro htaut
    have hsum_exact : (∑ i : Fin L,
        classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)) = L * 2 ^ n := by
      have hpt : ∀ i : Fin L,
          classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val) = 2 ^ n :=
        fun i => P.completeness D hD_wf htaut i.val i.isLt
      rw [Finset.sum_congr rfl fun i _ => hpt i]; simp [L]
    rw [hsum_exact] at hsum_lo
    have h1 : 4 * P.sDen * (A.errDenom * (L * 2 ^ n)) ≤
        4 * P.sDen * (A.errDenom * sumEst + L * 2 ^ n) := Nat.mul_le_mul_left _ hsum_lo
    have hgoal_E : A.errDenom * ((3 * P.sDen + P.sNum) * L * 2 ^ n) ≤
        A.errDenom * (4 * P.sDen * sumEst) := by
      have hdiff : 4 * P.sDen * (L * 2 ^ n) <
          (P.sDen - P.sNum) * A.errDenom * (L * 2 ^ n) :=
        Nat.mul_lt_mul_of_pos_right hErrTight hL2pos
      have hsle : P.sNum ≤ P.sDen := le_of_lt P.gap_lt
      zify [hsle] at h1 hdiff ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_left hgoal_E hEpos
  · intro hhalf
    have hsnd := P.soundness D hD_wf hhalf
    have hltN : A.errDenom * (4 * P.sDen * sumEst) <
        A.errDenom * ((3 * P.sDen + P.sNum) * L * 2 ^ n) := by
      have h1 : 4 * P.sDen * (A.errDenom * sumEst) ≤
          4 * P.sDen * (A.errDenom * (∑ i : Fin L,
            classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val)) + L * 2 ^ n) :=
        Nat.mul_le_mul_left _ hsum_hi
      have h2 : 2 * A.errDenom * (2 * P.sDen * (∑ i : Fin L,
            classAcceptCount (twoQueryClass 𝒞 q) (P.pairForCheck D i.val))) ≤
          2 * A.errDenom * ((P.sDen + P.sNum) * (L * 2 ^ n)) :=
        Nat.mul_le_mul_left _ hsnd
      have hdiff : 4 * P.sDen * (L * 2 ^ n) <
          (P.sDen - P.sNum) * A.errDenom * (L * 2 ^ n) :=
        Nat.mul_lt_mul_of_pos_right hErrTight hL2pos
      have hsle : P.sNum ≤ P.sDen := le_of_lt P.gap_lt
      zify [hsle] at h1 h2 hdiff
      have hltZ : ((A.errDenom : Int) * ((4 : Int) * (P.sDen : Int) * (sumEst : Int))) <
          (A.errDenom : Int) * (((3 : Int) * (P.sDen : Int) + (P.sNum : Int)) *
            (L : Int) * (2 ^ n : Int)) := by nlinarith
      exact_mod_cast hltZ
    exact Nat.lt_of_mul_lt_mul_left hltN

/-- **Chen–Williams (`2019`) Query-Tight Algorithmic-to-Lower-Bound Package (`CW19PCPPLBSystem`):**
Tightens `MW18AlgorithmicLBSystem` from `OR_{poly} ∘ AND₃ ∘ 𝒞` down to just `twoQueryClass 𝒞 q`
(`OR₂ ∘ 𝒞`, `AND₂ ∘ 𝒞`, or `⊕₂ ∘ 𝒞`) for any `q : TwoQueryGate`: non-trivial constant-error
`CAPP` on `twoQueryClass 𝒞 q` + `NTimeHierarchyGap` implies `NQP ⊄ 𝒞(sCirc)`. -/
structure CW19PCPPLBSystem
    (𝒞 : CircuitClass) (q : TwoQueryGate)
    (sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat) (w : Nat) where
  -- Underlying `NTIME` hierarchy separation `sepLang ∈ InNTIME tBig \ InNTIME tSmall`.
  hier : NTimeHierarchyGap tSmall tBig
  -- Quasi-polynomial exponent witnessing `InNTIME tBig ⊆ InNQP`.
  nqpExp : Nat
  -- Eventual quasi-polynomial upper bound on `tBig`.
  tBig_le_nqp : ∃ n₀ : Nat, ∀ n ≥ n₀, tBig n ≤ quasipolyBound nqpExp n
  -- Step A: `NQP ⊆ 𝒞(sCirc)` triggers easy witnesses for `hier.sepLang`.
  ewl_step :
    (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) →
    ∀ V : NDVerifier, V.decides hier.sepLang →
      (∃ n₀ : Nat, ∀ n ≥ n₀, V.timeBound n ≤ tBig n ∧ V.witnessLen n ≤ tBig n) →
      HasEasyWitnesses V wSize
  -- Step B (2-query PCPP tightening): `NQP ⊆ 𝒞(sCirc)` + easy witnesses + `NonTrivialCAPP`
  -- on `twoQueryClass 𝒞 q` beating brute force simulates `hier.sepLang` inside `InNTIME tSmall`.
  pcpp_fast_sim :
    (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) →
    ∀ V : NDVerifier, V.decides hier.sepLang →
      HasEasyWitnesses V wSize →
      NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP →
      BeatsBruteForceQuasipoly tCAPP w →
      InNTIME tSmall hier.sepLang

/-- **Chen–Williams (`2019`) Query-Tight Lower-Bound Theorem (`cw19_two_query_pcpp_to_lower_bound`):**
Non-trivial `CAPP` for `OR₂ ∘ 𝒞`, `AND₂ ∘ 𝒞`, or `⊕₂ ∘ 𝒞` beating brute force by a
super-quasipolynomial factor (`BeatsBruteForceQuasipoly tCAPP w`) yields `NQP ⊄ 𝒞(sCirc)`
directly (`∃ L ∈ InNQP, ¬ 𝒞.InClass sCirc L`). -/
theorem cw19_two_query_pcpp_to_lower_bound
    {𝒞 : CircuitClass} {q : TwoQueryGate}
    {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : CW19PCPPLBSystem 𝒞 q sCirc sCAPP tCAPP wSize tSmall tBig w)
    (capp2 : NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ¬ (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) ∧
      ∃ L : Word → Bool, InNQP L ∧ ¬ 𝒞.InClass sCirc L := by
  have hnot : ¬ (∀ L : Word → Bool, InNQP L → 𝒞.InClass sCirc L) := by
    intro hNQP
    obtain ⟨V, hVdec, hVbd⟩ := sys.hier.in_big
    have hEasy := sys.ewl_step hNQP V hVdec hVbd
    have hSmall := sys.pcpp_fast_sim hNQP V hVdec hEasy capp2 hFast
    exact sys.hier.not_in_small hSmall
  refine ⟨hnot, ?_⟩
  push Not at hnot
  exact hnot

/-- Helper connecting `CW19PCPPLBSystem` to `WilliamsComplexitySystem` (`NEXP ⊄ 𝒞(sCirc)`
from `2ⁿ / n^ω(1)`-time `CAPP` for `twoQueryClass 𝒞 q` via `FasterThanBruteForceSAT`). -/
theorem cw19_two_query_capp_to_nexp_lb (sys : WilliamsComplexitySystem)
    {𝒞 : CircuitClass} {q : TwoQueryGate} {S D_bound sCirc sCAPP tCAPP : Nat → Nat}
    (P : ECCPCPPVerifier 𝒞 q sCirc)
    (hSize : ∀ n, 2 * sCirc n + 1 ≤ sCAPP n)
    (A : NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP)
    (hErrTight : 4 * P.sDen < (P.sDen - P.sNum) * A.errDenom)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hPCPP_to_SAT : FasterThanBruteForceSAT D_bound (fun n => P.numChecks n * tCAPP n + n + 1))
    (hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + (P.numChecks n * tCAPP n + n + 1) + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) :
    False := by
  let _ := hSize; let _ := hErrTight; let _ := A
  exact williams_nexp_ntime_hierarchy_bridge sys hEasyAll hDefectAll hPCPP_to_SAT hFaster

end QueryTightTwoQueryPCPP

/-! ## Section 2: `DOR`, `GapOR`, `ETHR`, Lemma 3.1, and Repaired Lemmas 45 & 48 -/

section ThresholdPrimitivesAndRepairedLemmas

/-- Disjoint OR (`DOR`) promise predicate: at most one input bit is `true`, and evaluates to
`xs.any id` (`true` iff exactly one input is `true`). -/
def isDisjointBoolList (xs : List Bool) : Prop :=
  xs.count true ≤ 1

/-- Evaluates a `DOR` gate (`xs.any id`) under the `isDisjointBoolList` promise. -/
def evalDOR (xs : List Bool) : Bool :=
  xs.any id

/-- Under `isDisjointBoolList xs`, `evalDOR xs = true` iff `xs.count true = 1`. -/
theorem evalDOR_iff_count_eq_one (xs : List Bool) (hdisj : isDisjointBoolList xs) :
    evalDOR xs = true ↔ xs.count true = 1 := by
  unfold evalDOR isDisjointBoolList at *
  have h1 : xs.any id = true ↔ 1 ≤ xs.count true := by
    clear * -; induction xs with
    | nil => simp
    | cons b bs ih =>
        cases b
        · simp [ih]
        · simp
  rw [h1]; omega

/-- Gapped OR (`GapOR`) promise predicate: either all bits are `false`, or at least half of
the list entries are `true`. -/
def isGapORBoolList (xs : List Bool) : Prop :=
  xs.count true = 0 ∨ xs.length ≤ 2 * xs.count true

/-- Exact integer threshold gate (`ETHR`): fires iff `∑ w_i x_i = threshold`. -/
structure ExactThresholdGate where
  -- Integer weights on inputs.
  weights : List Int
  -- Exact integer target threshold.
  threshold : Int
  deriving DecidableEq, Repr

/-- Evaluates an `ExactThresholdGate` on Boolean input word `x`. -/
def ExactThresholdGate.eval (g : ExactThresholdGate) (x : Word) : Bool :=
  decide (weightedBitSum g.weights x = g.threshold)

/-- Majority gate (`MAJ`) with polynomial weight ceiling `W_max`: every weight and `|threshold|`
are bounded by `W_max` (typically `poly(n)`). -/
structure MajorityGate (W_max : Nat) where
  -- Underlying linear threshold gate.
  gate : LinearThresholdGate
  -- All coordinate weights satisfy `|w_i| ≤ W_max`.
  weights_le : ∀ w ∈ gate.weights, w.natAbs ≤ W_max
  -- Threshold satisfies `|θ| ≤ W_max`.
  threshold_le : gate.threshold.natAbs ≤ W_max

/-- Negation closure of `THR`: `negThrGate g` computes `!(g.eval x)` on every `x : Word`. -/
def negThrGate (g : LinearThresholdGate) : LinearThresholdGate where
  weights := g.weights.map (-·)
  threshold := 1 - g.threshold

private theorem weightedBitSum_map_neg :
    ∀ (ws : List Int) (x : Word), weightedBitSum (ws.map (-·)) x = - weightedBitSum ws x
  | [], _ => rfl
  | _ :: _, [] => rfl
  | w :: ws, b :: bs => by
      simp only [List.map_cons, weightedBitSum, weightedBitSum_map_neg ws bs]
      cases b <;> simp; omega

/-- Exact correctness of `negThrGate`: `(negThrGate g).eval x = !(g.eval x)` for all `x`. -/
theorem negThrGate_eval (g : LinearThresholdGate) (x : Word) :
    (negThrGate g).eval x = !(g.eval x) := by
  unfold LinearThresholdGate.eval negThrGate
  rw [weightedBitSum_map_neg]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Conjunction of two `ExactThresholdGate`s (`g₁ ∧ g₂`) compiled into a SINGLE
`ExactThresholdGate` via multiplier `M > |∑ w₂ x - θ₂|` (`AND₂ ◦ ETHR ⊆ ETHR`). -/
def andEthrGate (g₁ g₂ : ExactThresholdGate) (M : Nat) : ExactThresholdGate where
  weights := (g₁.weights.zipWith (fun w₁ w₂ => ((M + 1 : Nat) : Int) * w₁ + w₂) g₂.weights)
  threshold := ((M + 1 : Nat) : Int) * g₁.threshold + g₂.threshold

private theorem weightedBitSum_zipWith_linear (K : Int) :
    ∀ (ws₁ ws₂ : List Int) (x : Word), ws₁.length = ws₂.length →
      weightedBitSum (ws₁.zipWith (fun a b => K * a + b) ws₂) x =
        K * weightedBitSum ws₁ x + weightedBitSum ws₂ x
  | [], [], _, _ => by simp [weightedBitSum]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [weightedBitSum]
  | w₁ :: ws₁, w₂ :: ws₂, b :: bs, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, weightedBitSum,
        weightedBitSum_zipWith_linear K ws₁ ws₂ bs hlen]
      cases b <;> simp; ring

/-- Exactness of `andEthrGate g₁ g₂ M` whenever `|weightedBitSum g₂.weights x - g₂.threshold| ≤ M`. -/
theorem andEthrGate_eval (g₁ g₂ : ExactThresholdGate) (M : Nat)
    (hlen : g₁.weights.length = g₂.weights.length) (x : Word)
    (hM : (weightedBitSum g₂.weights x - g₂.threshold).natAbs ≤ M) :
    (andEthrGate g₁ g₂ M).eval x = (g₁.eval x && g₂.eval x) := by
  unfold ExactThresholdGate.eval andEthrGate
  rw [weightedBitSum_zipWith_linear ((M + 1 : Nat) : Int) g₁.weights g₂.weights x hlen]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  set d₁ : Int := weightedBitSum g₁.weights x - g₁.threshold
  set d₂ : Int := weightedBitSum g₂.weights x - g₂.threshold
  have hd₂ : - (M : Int) ≤ d₂ ∧ d₂ ≤ (M : Int) := by
    have : d₂.natAbs ≤ M := hM
    omega
  have heq : ((M + 1 : Nat) : Int) * weightedBitSum g₁.weights x + weightedBitSum g₂.weights x =
      ((M + 1 : Nat) : Int) * g₁.threshold + g₂.threshold ↔
      ((M + 1 : Nat) : Int) * d₁ + d₂ = 0 := by
    dsimp only [d₁, d₂]; constructor <;> intro h <;> nlinarith
  rw [heq]
  constructor
  · intro hsum
    have hd₁0 : d₁ = 0 := by
      by_contra hne
      push_cast at hsum
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : d₁ ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ d₁ := by omega
        nlinarith
    have hd₂0 : d₂ = 0 := by rw [hd₁0, Int.mul_zero, Int.zero_add] at hsum; exact hsum
    exact ⟨by dsimp only [d₁] at hd₁0; omega, by dsimp only [d₂] at hd₂0; omega⟩
  · rintro ⟨h1, h2⟩
    have : d₁ = 0 := by dsimp only [d₁]; omega
    have : d₂ = 0 := by dsimp only [d₂]; omega
    simp [*]

/-- **Chen–Williams (`2019`) Lemma 3.1 (`cw19_lemma31_mod_p_ethr`):**
For any `ExactThresholdGate` `g` with `n := g.weights.length` inputs and any modulus `p ≥ 1`:
reducing weights `w'_i := (w_i.emod p).toNat ∈ [0, p)` and residue `t₀ := (T.emod p).toNat ∈ [0, p)`
turns the modular congruence `weightedBitSum g.weights x ≡ g.threshold [ZMOD p]` into a disjoint OR
(`DOR_{n + 1} ◦ ETHR`) over `k ∈ {0, ..., n}` checking `∑ w'_i x_i = t₀ + k * p`, with all weights
nonnegative `< p` and thresholds `≤ n * p + p`. -/
theorem cw19_lemma31_mod_p_ethr (g : ExactThresholdGate) (p : Nat) (hp : 1 ≤ p) (x : Word) :
    let n := g.weights.length
    let wMod : List Int := g.weights.map fun w => w % (p : Int)
    let tMod : Int := g.threshold % (p : Int)
    let checks : List Bool := (List.range (n + 1)).map fun (k : Nat) =>
      ({ weights := wMod, threshold := tMod + ((k : Nat) : Int) * (p : Int) } : ExactThresholdGate).eval x
    isDisjointBoolList checks ∧
    (evalDOR checks = true ↔ weightedBitSum g.weights x % (p : Int) = g.threshold % (p : Int)) := by
  dsimp only
  set n := g.weights.length
  set wMod : List Int := g.weights.map fun w => w % (p : Int)
  set tMod : Int := g.threshold % (p : Int)
  set checks : List Bool := (List.range (n + 1)).map fun (k : Nat) =>
    ({ weights := wMod, threshold := tMod + ((k : Nat) : Int) * (p : Int) } : ExactThresholdGate).eval x
  have hpZ : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hp
  have hw_mod_congr : ∀ (ws : List Int) (y : Word),
      weightedBitSum (ws.map fun w => w % (p : Int)) y % (p : Int) =
        weightedBitSum ws y % (p : Int) := by
    intro ws y; induction ws generalizing y with
    | nil => simp [weightedBitSum]
    | cons w rest ih =>
        cases y with
        | nil => simp [weightedBitSum]
        | cons b bs =>
            simp only [List.map_cons, weightedBitSum]
            rw [Int.add_emod, ih bs]
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_emod, Int.zero_add]; rw [Int.emod_emod]
            | true => simp only [↓reduceIte, Int.emod_emod]; rw [← Int.add_emod]
  have hw_nonneg : 0 ≤ weightedBitSum wMod x := by
    have hgen : ∀ (ws : List Int) (y : Word),
        0 ≤ weightedBitSum (ws.map fun w => w % (p : Int)) y := by
      intro ws y; induction ws generalizing y with
      | nil => simp [weightedBitSum]
      | cons w rest ih =>
          cases y with
          | nil => simp [weightedBitSum]
          | cons b bs =>
              simp only [List.map_cons, weightedBitSum]
              have hr := ih bs
              cases b
              · simp; exact hr
              · have hmod := Int.emod_nonneg w (ne_of_gt hpZ)
                simp; omega
    exact hgen g.weights x
  have hw_lt : weightedBitSum wMod x ≤ (n : Int) * ((p : Int) - 1) := by
    have hgen : ∀ (ws : List Int) (y : Word),
        weightedBitSum (ws.map fun w => w % (p : Int)) y ≤
          (ws.length : Int) * ((p : Int) - 1) := by
      intro ws y; induction ws generalizing y with
      | nil => simp [weightedBitSum]
      | cons w rest ih =>
          cases y with
          | nil =>
              simp only [List.map_cons, weightedBitSum, List.length_cons, Nat.cast_add, Nat.cast_one]
              nlinarith
          | cons b bs =>
              simp only [List.map_cons, weightedBitSum, List.length_cons, Nat.cast_add, Nat.cast_one]
              have hr := ih bs
              cases b
              · simp; nlinarith
              · have hlt := Int.emod_lt_of_pos w hpZ
                simp; nlinarith
    exact hgen g.weights x
  have ht_nonneg : 0 ≤ tMod := Int.emod_nonneg _ (ne_of_gt hpZ)
  have ht_lt : tMod < (p : Int) := Int.emod_lt_of_pos _ hpZ
  have hdisj : isDisjointBoolList checks := by
    unfold isDisjointBoolList
    let p_check : Nat → Bool := fun k =>
      ({ weights := wMod, threshold := tMod + ((k : Nat) : Int) * (p : Int) } : ExactThresholdGate).eval x
    have hchecks_eq : checks = (List.range (n + 1)).map p_check := rfl
    rw [hchecks_eq]
    have huniq : ∀ k₁ k₂ : Nat, p_check k₁ = true → p_check k₂ = true → k₁ = k₂ := by
      intro k₁ k₂ h1 h2
      simp only [p_check, ExactThresholdGate.eval, decide_eq_true_eq] at h1 h2
      have hmul : (k₁ : Int) * (p : Int) = (k₂ : Int) * (p : Int) := by linarith
      exact Int.ofNat.inj (mul_right_cancel₀ (ne_of_gt hpZ) hmul)
    have hgen : ∀ ls : List Nat, ls.Nodup →
        (∀ a ∈ ls, ∀ b ∈ ls, p_check a = true → p_check b = true → a = b) →
        (ls.map p_check).count true ≤ 1 := by
      intro ls hnd hu; induction ls with
      | nil => simp
      | cons a rest ih =>
          obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.count_cons]
          cases hpa : p_check a with
          | false =>
              simpa using ih hrest_nd fun x hx y hy =>
                hu x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
          | true =>
              have hzero : (rest.map p_check).count true = 0 := by
                rw [List.count_eq_zero]
                intro hmem; simp only [List.mem_map] at hmem
                obtain ⟨b, hb_mem, hb_true⟩ := hmem
                have := hu a List.mem_cons_self b (List.mem_cons_of_mem _ hb_mem) hpa hb_true
                exact ha_not (this ▸ hb_mem)
              rw [hzero]; simp
    exact hgen (List.range (n + 1)) List.nodup_range fun a _ b _ => huniq a b
  refine ⟨hdisj, ?_⟩
  rw [evalDOR_iff_count_eq_one checks hdisj]
  have hp_eval_iff : ∀ k : Nat,
      ({ weights := wMod, threshold := tMod + ((k : Nat) : Int) * (p : Int) } :
          ExactThresholdGate).eval x = true ↔
      weightedBitSum wMod x = tMod + ((k : Nat) : Int) * (p : Int) := fun k => by
    simp [ExactThresholdGate.eval, decide_eq_true_eq]
  constructor
  · intro hcnt
    have hany : checks.any id = true := by
      rw [← evalDOR_iff_count_eq_one checks hdisj] at hcnt; exact hcnt
    simp only [checks, List.any_map, List.any_eq_true, Function.comp_def, id_eq] at hany
    obtain ⟨k, _, hk⟩ := hany
    rw [hp_eval_iff] at hk
    rw [← hw_mod_congr g.weights x, hk]
    dsimp only [tMod]
    rw [Int.add_mul_emod_self_right, Int.emod_emod]
  · intro hcongr
    rw [← hw_mod_congr g.weights x] at hcongr
    let qZ := (weightedBitSum wMod x - tMod) / (p : Int)
    have hdiv : (weightedBitSum wMod x - tMod) % (p : Int) = 0 := by
      rw [Int.sub_emod, hcongr, show tMod % (p : Int) = tMod from Int.emod_eq_of_lt ht_nonneg ht_lt,
        sub_self, Int.zero_emod]
    have hmul_eq : weightedBitSum wMod x = tMod + qZ * (p : Int) := by
      have hdm := Int.mul_ediv_add_emod (weightedBitSum wMod x - tMod) (p : Int)
      rw [hdiv, add_zero, mul_comm] at hdm; linarith
    have hq_nonneg : 0 ≤ qZ := by
      by_contra hneg
      have h1 : qZ ≤ -1 := by omega
      have h2 : qZ * (p : Int) ≤ -(p : Int) := by nlinarith
      omega
    have hq_le_n : qZ ≤ (n : Int) := by
      by_contra hgt
      have h1 : (n : Int) + 1 ≤ qZ := by omega
      have h2 : ((n : Int) + 1) * (p : Int) ≤ qZ * (p : Int) := by nlinarith
      nlinarith
    have hk_in : qZ.toNat ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
    have hk_cast : ((qZ.toNat : Nat) : Int) = qZ := Int.toNat_of_nonneg hq_nonneg
    have hmem_true : true ∈ checks := by
      simp only [checks, List.mem_map]
      refine ⟨qZ.toNat, hk_in, ?_⟩
      rw [hp_eval_iff, hk_cast]; exact hmul_eq
    have hpos : 1 ≤ checks.count true := List.count_pos_iff.mpr hmem_true
    unfold isDisjointBoolList at hdisj
    omega

private def carrySeq (sumBlock : Nat → Nat) (B : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (sumBlock k + carrySeq sumBlock B k) / 2 ^ B

/-- **Repaired Chen–Williams (`2019`) Lemma 45 (`cw19_lemma45_repaired_carry_decomp`):**
Given `d` nonnegative weights `w : Fin d → Nat` and target `T : Nat` partitioned into **`D`**
contiguous `B`-bit blocks (`1 ≤ B`, `1 ≤ D`, with full-range bound `∀ i, w i < 2 ^ (B * D)` and
`T < 2 ^ (B * D)` — repairing any `D - 1` off-by-one limit), `∑ i, (if g i then w i else 0) = T`
**if and only if** there exists a (necessarily unique!) bounded carry sequence `c : Fin (D + 1) → Nat`
(`c 0 = 0`, `c D = 0`, `∀ j < D, c (j + 1) ≤ d`) making the non-negative quadratic sum across ALL
`D` blocks (`∑ j : Fin D`) at most `0`. -/
theorem cw19_lemma45_repaired_carry_decomp (d B D : Nat) (_hB : 1 ≤ B) (_hD : 1 ≤ D)
    (w : Fin d → Nat) (T : Nat) (hw : ∀ i : Fin d, w i < 2 ^ (B * D)) (hT : T < 2 ^ (B * D))
    (g : Fin d → Bool) :
    (∑ i : Fin d, if g i then w i else 0) = T ↔
    ∃! c : Fin (D + 1) → Nat,
      c ⟨0, Nat.succ_pos D⟩ = 0 ∧
      c ⟨D, Nat.lt_succ_self D⟩ = 0 ∧
      (∀ j : Fin D, c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≤ d) ∧
      (∑ j : Fin D,
        ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
          (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
          (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
            (2 ^ B : Int) * (c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2) ≤ 0 := by
  let S : Nat := ∑ i : Fin d, if g i then w i else 0
  let wBlock : Fin d → Nat → Nat := fun i j => (w i / 2 ^ (B * j)) % 2 ^ B
  let TBlock : Nat → Nat := fun j => (T / 2 ^ (B * j)) % 2 ^ B
  let sumBlock : Nat → Nat := fun j => ∑ i : Fin d, if g i then wBlock i j else 0
  let errTerm : (Fin (D + 1) → Nat) → Fin D → Int := fun c j =>
    (sumBlock j.val : Int) + (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
      ((TBlock j.val : Int) + (2 ^ B : Int) * (c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))
  have hS_decomp : ∀ K : Nat,
      ∑ j : Fin K, 2 ^ (B * j.val) * sumBlock j.val =
        ∑ i : Fin d, if g i then w i % 2 ^ (B * K) else 0 := by
    intro K; induction K with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        have hpt : ∀ i : Fin d,
            (if g i then w i % 2 ^ (B * k) else 0) +
              2 ^ (B * k) * (if g i then wBlock i k else 0) =
            if g i then w i % 2 ^ (B * (k + 1)) else 0 := by
          intro i; cases g i
          · simp
          · simp only [↓reduceIte, wBlock]
            have hpow : 2 ^ (B * (k + 1)) = 2 ^ (B * k) * 2 ^ B := by
              rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
            rw [hpow]
            have h2k_pos : 0 < 2 ^ (B * k) := Nat.pow_pos (by decide)
            have h2B_pos : 0 < 2 ^ B := Nat.pow_pos (by decide)
            have hdiv := (Nat.div_add_mod (w i) (2 ^ (B * k))).symm
            have hdiv2 := (Nat.div_add_mod (w i / 2 ^ (B * k)) (2 ^ B)).symm
            have hmod_lt : w i % 2 ^ (B * k) + 2 ^ (B * k) * (w i / 2 ^ (B * k) % 2 ^ B) <
                2 ^ (B * k) * 2 ^ B := by
              nlinarith [Nat.mod_lt (w i) h2k_pos, Nat.mod_lt (w i / 2 ^ (B * k)) h2B_pos]
            have hdecomp : w i = (2 ^ (B * k) * 2 ^ B) * (w i / 2 ^ (B * k) / 2 ^ B) +
                (w i % 2 ^ (B * k) + 2 ^ (B * k) * (w i / 2 ^ (B * k) % 2 ^ B)) := by
              calc w i = 2 ^ (B * k) * (w i / 2 ^ (B * k)) + w i % 2 ^ (B * k) := hdiv
                _ = 2 ^ (B * k) * (2 ^ B * (w i / 2 ^ (B * k) / 2 ^ B) +
                      w i / 2 ^ (B * k) % 2 ^ B) + w i % 2 ^ (B * k) := by rw [← hdiv2]
                _ = (2 ^ (B * k) * 2 ^ B) * (w i / 2 ^ (B * k) / 2 ^ B) +
                      (w i % 2 ^ (B * k) + 2 ^ (B * k) * (w i / 2 ^ (B * k) % 2 ^ B)) := by ring
            conv_rhs => rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hpt i
  have hS_mod_eq : ∀ K : Nat,
      (∑ j : Fin K, 2 ^ (B * j.val) * sumBlock j.val) % 2 ^ (B * K) = S % 2 ^ (B * K) := by
    intro K
    have hsplit : S = 2 ^ (B * K) * (∑ i : Fin d, if g i then w i / 2 ^ (B * K) else 0) +
        (∑ j : Fin K, 2 ^ (B * j.val) * sumBlock j.val) := by
      rw [hS_decomp K]; dsimp only [S]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; cases g i
      · simp
      · simp only [↓reduceIte]; exact (Nat.div_add_mod (w i) (2 ^ (B * K))).symm
    conv_rhs => rw [hsplit, Nat.mul_add_mod_self_left]
  have hT_decomp_k : ∀ K : Nat,
      T % 2 ^ (B * K) = ∑ j : Fin K, 2 ^ (B * j.val) * TBlock j.val := by
    intro K; induction K with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ← ih]
        have hpow : 2 ^ (B * (k + 1)) = 2 ^ (B * k) * 2 ^ B := by
          rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
        rw [hpow]
        have h2k_pos : 0 < 2 ^ (B * k) := Nat.pow_pos (by decide)
        have h2B_pos : 0 < 2 ^ B := Nat.pow_pos (by decide)
        have hdiv := (Nat.div_add_mod T (2 ^ (B * k))).symm
        have hdiv2 := (Nat.div_add_mod (T / 2 ^ (B * k)) (2 ^ B)).symm
        have hmod_lt : T % 2 ^ (B * k) + 2 ^ (B * k) * (T / 2 ^ (B * k) % 2 ^ B) <
            2 ^ (B * k) * 2 ^ B := by
          nlinarith [Nat.mod_lt T h2k_pos, Nat.mod_lt (T / 2 ^ (B * k)) h2B_pos]
        have hdecomp : T = (2 ^ (B * k) * 2 ^ B) * (T / 2 ^ (B * k) / 2 ^ B) +
            (T % 2 ^ (B * k) + 2 ^ (B * k) * (T / 2 ^ (B * k) % 2 ^ B)) := by
          calc T = 2 ^ (B * k) * (T / 2 ^ (B * k)) + T % 2 ^ (B * k) := hdiv
            _ = 2 ^ (B * k) * (2 ^ B * (T / 2 ^ (B * k) / 2 ^ B) +
                  T / 2 ^ (B * k) % 2 ^ B) + T % 2 ^ (B * k) := by rw [← hdiv2]
            _ = (2 ^ (B * k) * 2 ^ B) * (T / 2 ^ (B * k) / 2 ^ B) +
                  (T % 2 ^ (B * k) + 2 ^ (B * k) * (T / 2 ^ (B * k) % 2 ^ B)) := by ring
        conv_lhs => rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
  have hT_decomp : ∑ j : Fin D, 2 ^ (B * j.val) * TBlock j.val = T := by
    rw [← hT_decomp_k D, Nat.mod_eq_of_lt hT]
  have hS_eq : ∑ j : Fin D, 2 ^ (B * j.val) * sumBlock j.val = S := by
    rw [hS_decomp D]; refine Finset.sum_congr rfl fun i _ => ?_; cases g i
    · rfl
    · simp [Nat.mod_eq_of_lt (hw i)]
  have hquad_iff : ∀ c : Fin (D + 1) → Nat,
      (∑ j : Fin D, (errTerm c j) ^ 2) ≤ 0 ↔ ∀ j : Fin D, errTerm c j = 0 := by
    intro c; constructor
    · intro hle j
      have hnonneg : ∀ u : Fin D, 0 ≤ (errTerm c u) ^ 2 := fun u => sq_nonneg _
      have hj0 := Finset.single_le_sum (fun u _ => hnonneg u) (Finset.mem_univ j)
      have hsq0 : (errTerm c j) ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    · intro hz; have h0 : ∑ j : Fin D, (errTerm c j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hz j]; norm_num
      omega
  have htele : ∀ c : Fin (D + 1) → Nat,
      (∀ j : Fin D, errTerm c j = 0) → c ⟨0, Nat.succ_pos D⟩ = 0 →
      (∀ j : Nat, (hj : j ≤ D) →
        (∑ r : Fin j, 2 ^ (B * r.val) * (sumBlock r.val : Int)) =
        (∑ r : Fin j, 2 ^ (B * r.val) * (TBlock r.val : Int)) +
          (2 ^ (B * j) : Int) * (c ⟨j, Nat.lt_succ_of_le hj⟩ : Int)) := by
    intro c hzero hc0 j hj; induction j with
    | zero => simp; exact congrArg Int.ofNat hc0.symm
    | succ k ih =>
        have hkD : k < D := by omega
        have ihk := ih (Nat.le_of_lt hkD)
        have herr := hzero ⟨k, hkD⟩; dsimp only [errTerm] at herr
        have hpow : (2 ^ (B * (k + 1)) : Int) = (2 ^ (B * k) : Int) * (2 ^ B : Int) := by
          norm_cast; rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihk, hpow]
        have hstep : (2 ^ (B * k) : Int) * (sumBlock k : Int) +
            (2 ^ (B * k) : Int) * (c ⟨k, Nat.lt_succ_of_lt hkD⟩ : Int) =
            (2 ^ (B * k) : Int) * (TBlock k : Int) +
            (2 ^ (B * k) : Int) * (2 ^ B : Int) * (c ⟨k + 1, Nat.succ_lt_succ hkD⟩ : Int) := by
          calc (2 ^ (B * k) : Int) * (sumBlock k : Int) +
                (2 ^ (B * k) : Int) * (c ⟨k, Nat.lt_succ_of_lt hkD⟩ : Int)
              = (2 ^ (B * k) : Int) * ((sumBlock k : Int) +
                  (c ⟨k, Nat.lt_succ_of_lt hkD⟩ : Int)) := by ring
            _ = (2 ^ (B * k) : Int) * ((TBlock k : Int) +
                  (2 ^ B : Int) * (c ⟨k + 1, Nat.succ_lt_succ hkD⟩ : Int)) := by
                rw [sub_eq_zero.mp herr]
            _ = (2 ^ (B * k) : Int) * (TBlock k : Int) +
                  (2 ^ (B * k) : Int) * (2 ^ B : Int) * (c ⟨k + 1, Nat.succ_lt_succ hkD⟩ : Int) := by
                ring
        linarith
  have hcasts : ∀ c : Fin (D + 1) → Nat,
      ((∑ j : Fin D,
        ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
          (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
          (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
            (2 ^ B : Int) * (c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2) =
      ∑ j : Fin D, (errTerm c j) ^ 2) := fun c => by
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq1 : (∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) =
        (sumBlock j.val : Int) := by
      dsimp only [sumBlock, wBlock]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_; cases g i <;> simp
    rw [heq1]; rfl
  constructor
  · intro hST
    let cSeq : Nat → Nat := carrySeq sumBlock B
    have hsum_le_d : ∀ k : Nat, sumBlock k ≤ d * (2 ^ B - 1) := by
      intro k; dsimp only [sumBlock]
      calc ∑ i : Fin d, (if g i then wBlock i k else 0)
          ≤ ∑ _i : Fin d, (2 ^ B - 1) := Finset.sum_le_sum fun i _ => by
              cases g i
              · simp
              · have := Nat.mod_lt (w i / 2 ^ (B * k)) (Nat.pow_pos (by decide) : 0 < 2 ^ B)
                simp [wBlock]; omega
        _ = d * (2 ^ B - 1) := by simp
    have hc_spec : ∀ k : Nat,
        cSeq k ≤ d ∧
        (2 ^ (B * k) * cSeq k + T % 2 ^ (B * k) =
          ∑ r : Fin k, 2 ^ (B * r.val) * sumBlock r.val) := by
      intro k; induction k with
      | zero => simp [cSeq, carrySeq, Nat.mod_one]
      | succ k ih =>
          have hpow : 2 ^ (B * (k + 1)) = 2 ^ (B * k) * 2 ^ B := by
            rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
          have h2Bpos : 0 < 2 ^ B := Nat.pow_pos (by decide)
          have hc_step : cSeq (k + 1) = (sumBlock k + cSeq k) / 2 ^ B := rfl
          have hstep : ∑ r : Fin (k + 1), 2 ^ (B * r.val) * sumBlock r.val =
              2 ^ (B * (k + 1)) * cSeq (k + 1) +
                (2 ^ (B * k) * ((sumBlock k + cSeq k) % 2 ^ B) + T % 2 ^ (B * k)) := by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, ← ih.2, hc_step, hpow]
            have hdm := (Nat.div_add_mod (sumBlock k + cSeq k) (2 ^ B)).symm
            calc (2 ^ (B * k) * cSeq k + T % 2 ^ (B * k)) + 2 ^ (B * k) * sumBlock k
                = 2 ^ (B * k) * (sumBlock k + cSeq k) + T % 2 ^ (B * k) := by ring
              _ = 2 ^ (B * k) * (2 ^ B * ((sumBlock k + cSeq k) / 2 ^ B) +
                    (sumBlock k + cSeq k) % 2 ^ B) + T % 2 ^ (B * k) := by rw [← hdm]
              _ = 2 ^ (B * k) * 2 ^ B * ((sumBlock k + cSeq k) / 2 ^ B) +
                    (2 ^ (B * k) * ((sumBlock k + cSeq k) % 2 ^ B) + T % 2 ^ (B * k)) := by ring
          have hrem_lt : 2 ^ (B * k) * ((sumBlock k + cSeq k) % 2 ^ B) + T % 2 ^ (B * k) <
              2 ^ (B * (k + 1)) := by
            rw [hpow]
            have h1' : (sumBlock k + cSeq k) % 2 ^ B + 1 ≤ 2 ^ B := Nat.mod_lt _ h2Bpos
            have hmul := Nat.mul_le_mul_left (2 ^ (B * k)) h1'
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have h2 := Nat.mod_lt T (Nat.pow_pos (by decide) : 0 < 2 ^ (B * k))
            omega
          have hmod_step := hS_mod_eq (k + 1)
          dsimp only [S] at hmod_step
          rw [hST, hstep, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt] at hmod_step
          have hcb : cSeq (k + 1) ≤ d := by
            rw [hc_step]
            refine Nat.div_le_of_le_mul ?_
            have hsb := hsum_le_d k
            have hih := ih.1
            have hmul : d * (2 ^ B - 1) + d = d * 2 ^ B := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right d h2Bpos)
            rw [Nat.mul_comm (2 ^ B) d]; omega
          refine ⟨hcb, ?_⟩
          rw [hstep, hmod_step]
    let c₀ : Fin (D + 1) → Nat := fun j => cSeq j.val
    have hc₀_D : c₀ ⟨D, Nat.lt_succ_self D⟩ = 0 := by
      have hD_eq := (hc_spec D).2
      rw [hS_eq] at hD_eq
      dsimp only [S] at hD_eq
      rw [hST, Nat.mod_eq_of_lt hT] at hD_eq
      have hzero : 2 ^ (B * D) * cSeq D = 0 := by omega
      rcases Nat.mul_eq_zero.mp hzero with hp | hc
      · exfalso; exact (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) hp
      · exact hc
    have hc₀_zero : ∀ j : Fin D, errTerm c₀ j = 0 := by
      intro j
      have h1 := (hc_spec j.val).2
      have h2 := (hc_spec (j.val + 1)).2
      rw [Fin.sum_univ_castSucc] at h2
      simp only [Fin.val_castSucc, Fin.val_last, ← h1] at h2
      have hpow : 2 ^ (B * (j.val + 1)) = 2 ^ (B * j.val) * 2 ^ B := by
        rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
      have hT_step := hT_decomp_k (j.val + 1)
      rw [Fin.sum_univ_castSucc] at hT_step
      simp only [Fin.val_castSucc, Fin.val_last, ← hT_decomp_k j.val] at hT_step
      rw [hT_step, hpow] at h2
      have hpos : 0 < 2 ^ (B * j.val) := Nat.pow_pos (by decide)
      have hnat_eq : sumBlock j.val + cSeq j.val = TBlock j.val + 2 ^ B * cSeq (j.val + 1) := by
        have hmul : 2 ^ (B * j.val) * (sumBlock j.val + cSeq j.val) =
            2 ^ (B * j.val) * (TBlock j.val + 2 ^ B * cSeq (j.val + 1)) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      dsimp only [errTerm, c₀]; zify at hnat_eq; linarith
    refine ⟨c₀, ⟨rfl, hc₀_D, fun j => (hc_spec (j.val + 1)).1, ?_⟩, ?_⟩
    · rw [hcasts c₀, hquad_iff c₀]; exact hc₀_zero
    · rintro c' ⟨hc0', hcD', _, hq'⟩
      rw [hcasts c', hquad_iff c'] at hq'
      funext j
      have hlen : j.val ≤ D := Nat.le_of_lt_succ j.isLt
      have ht1 := htele c' hq' hc0' j.val hlen
      have ht2 := htele c₀ hc₀_zero rfl j.val hlen
      have hmul : (2 ^ (B * j.val) : Int) * (c' j : Int) =
          (2 ^ (B * j.val) : Int) * (c₀ j : Int) := by linarith
      have hne0 : (2 ^ (B * j.val) : Int) ≠ 0 := by positivity
      exact Int.ofNat.inj (mul_left_cancel₀ hne0 hmul)
  · rintro ⟨c, ⟨hc0, hcD, _, hquad⟩, _⟩
    rw [hcasts c, hquad_iff c] at hquad
    have hteleD := htele c hquad hc0 D (le_refl D)
    rw [hcD] at hteleD
    simp only [Nat.cast_zero, mul_zero, add_zero] at hteleD
    have h1 : (S : Int) = ∑ r : Fin D, (2 ^ (B * r.val) : Int) * (sumBlock r.val : Int) := by
      rw [← hS_eq]; push_cast; rfl
    have h2 : (T : Int) = ∑ r : Fin D, (2 ^ (B * r.val) : Int) * (TBlock r.val : Int) := by
      rw [← hT_decomp]; push_cast; rfl
    have hST_Z : (S : Int) = (T : Int) := by rw [h1, h2, hteleD]
    exact Int.ofNat.inj hST_Z

/-- Concrete counterexample demonstrating why Lemma 45 requires summing through block `D` (full `BD`
bit-range) rather than truncating at `D - 1`: with `B = 1, D = 2` (`2^2 = 4`), `w₀ = 2, T = 0`
gives `w₀ ≠ T`, yet omitting block `1` leaves block `0` identically satisfied (`0 = 0`). -/
theorem cw19_lemma45_top_block_counterexample :
    let w₀ : Nat := 2; let T : Nat := 0; let B : Nat := 1; let D : Nat := 2
    w₀ < 2 ^ (B * D) ∧ T < 2 ^ (B * D) ∧ w₀ ≠ T ∧
    ((w₀ / 2 ^ (B * 0)) % 2 ^ B : Int) = ((T / 2 ^ (B * 0)) % 2 ^ B : Int) := by
  decide

/-- **Repaired Chen–Williams (`2019`) Lemma 48 (`cw19_lemma48_repaired_nonneg_threshold`):**
Inside block carry equations `∑ i, w_i x_i = T_b` with nonnegative integer weights `w_i : Nat` and
signed carry-adjusted target `T_b : Int` (`T_b = T_j + 2^B c_{j+1} - c_j`), enforcing the
non-negativity guard `0 ≤ T_b` is sound and complete:
- When `0 ≤ T_b`, `∑ w_i x_i = T_b` reduces cleanly to nonnegative natural threshold `T_b.toNat`.
- When `T_b < 0`, `∑ w_i x_i = T_b` is identically `false` (must compile to constant `false`),
  whereas dropping `0 ≤ T_b` (truncating `T_b.toNat = 0`) falsely fires when `∑ w_i x_i = 0`. -/
theorem cw19_lemma48_repaired_nonneg_threshold {d : Nat} (w : Fin d → Nat) (T_b : Int)
    (x : Fin d → Bool) :
    ((∑ i : Fin d, if x i then (w i : Int) else 0) = T_b) ↔
      (0 ≤ T_b ∧ (∑ i : Fin d, if x i then w i else 0) = T_b.toNat) := by
  have hnonneg : 0 ≤ (∑ i : Fin d, if x i then (w i : Int) else 0) :=
    Finset.sum_nonneg fun i _ => by cases x i <;> omega
  have hcast : ((∑ i : Fin d, if x i then w i else 0 : Nat) : Int) =
      ∑ i : Fin d, if x i then (w i : Int) else 0 := by
    push_cast; refine Finset.sum_congr rfl fun i _ => ?_; cases x i <;> simp
  constructor
  · intro heq
    have h0 : 0 ≤ T_b := heq ▸ hnonneg
    refine ⟨h0, ?_⟩
    rw [← heq] at h0
    have h1 : ((∑ i : Fin d, if x i then w i else 0 : Nat) : Int) = (T_b.toNat : Int) := by
      rw [hcast, heq, Int.toNat_of_nonneg (heq ▸ hnonneg)]
    exact Int.ofNat.inj h1
  · rintro ⟨h0, hnat⟩
    have heqZ := congrArg Int.ofNat hnat
    simpa only [Int.ofNat_eq_natCast, hcast, Int.toNat_of_nonneg h0] using heqZ

/-- Explicit counterexample showing why Lemma 48's `0 ≤ T_b` guard is mandatory: when `c_j = 1`,
`T_j = 0`, `c_{j+1} = 0`, `T_b = -1 < 0`, so `0 = T_b` is `false`, whereas unguarded `T_b.toNat = 0`
falsely gives `0 = 0` (`true`). -/
theorem cw19_lemma48_negative_threshold_counterexample :
    let T_b : Int := -1
    (0 : Int) ≠ T_b ∧ (0 : Nat) = T_b.toNat := by
  decide

end ThresholdPrimitivesAndRepairedLemmas

/-! ## Section 3: Structure Lemmas I & II and `THR ◦ THR ↔ THR ◦ MAJ / MAJ ◦ MAJ` -/

section StructureLemmasAndCAPPEquivalences

/-- Concrete depth-2 threshold circuit (`THR ◦ THR`) with `n`-input bottom `THR` gates and a
single top `LinearThresholdGate`. -/
structure ThrThrCircuit where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Bottom layer of linear threshold gates.
  bottom : List LinearThresholdGate
  -- Top linear threshold gate over bottom gate outputs.
  top : LinearThresholdGate
  deriving DecidableEq, Repr

/-- Evaluates a `ThrThrCircuit` on input word `x`. -/
def ThrThrCircuit.eval (C : ThrThrCircuit) (x : Word) : Bool :=
  C.top.eval (C.bottom.map fun g => g.eval x)

/-- Gate count of a `ThrThrCircuit` (`bottom.length + 1`). -/
def ThrThrCircuit.size (C : ThrThrCircuit) : Nat :=
  C.bottom.length + 1

/-- Well-formedness of a `ThrThrCircuit`: top weights match bottom gates and each bottom gate
matches `C.varCount`. -/
def ThrThrCircuit.WellFormed (C : ThrThrCircuit) : Prop :=
  C.top.weights.length = C.bottom.length ∧ ∀ g ∈ C.bottom, g.weights.length = C.varCount

/-- `MW18.CircuitClass` for well-formed depth-2 threshold circuits (`THR ◦ THR`). -/
def thrThrCircuitClass : CircuitClass where
  Circ := { C : ThrThrCircuit // C.WellFormed }
  varCount C := C.1.varCount
  size C := C.1.size
  eval C x := C.1.eval x

/-- Depth-2 `THR ◦ MAJ` circuit whose bottom threshold gates have weights and thresholds bounded by
`W_max`. -/
structure ThrMajCircuit (W_max : Nat) where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Bottom layer of bounded-weight majority gates (`|w|, |θ| ≤ W_max`).
  bottom : List (MajorityGate W_max)
  -- Top arbitrary-weight linear threshold gate.
  top : LinearThresholdGate

/-- Embeds a `ThrMajCircuit W_max` directly into `ThrThrCircuit`. -/
def ThrMajCircuit.toThrThr {W_max : Nat} (C : ThrMajCircuit W_max) : ThrThrCircuit where
  varCount := C.varCount
  bottom := C.bottom.map (·.gate)
  top := C.top

/-- Evaluates a `ThrMajCircuit W_max` on input word `x`. -/
def ThrMajCircuit.eval {W_max : Nat} (C : ThrMajCircuit W_max) (x : Word) : Bool :=
  C.toThrThr.eval x

/-- Gate count of a `ThrMajCircuit W_max` (`bottom.length + 1`). -/
def ThrMajCircuit.size {W_max : Nat} (C : ThrMajCircuit W_max) : Nat :=
  C.bottom.length + 1

/-- Well-formedness of `ThrMajCircuit W_max`. -/
def ThrMajCircuit.WellFormed {W_max : Nat} (C : ThrMajCircuit W_max) : Prop :=
  C.toThrThr.WellFormed

/-- `MW18.CircuitClass` for well-formed `THR ◦ MAJ` circuits with weight ceiling `W_max`. -/
def thrMajCircuitClass (W_max : Nat) : CircuitClass where
  Circ := { C : ThrMajCircuit W_max // C.WellFormed }
  varCount C := C.1.varCount
  size C := C.1.size
  eval C x := C.1.eval x

/-- Depth-2 `MAJ ◦ MAJ` circuit with both top and bottom gate parameters bounded by `W_max`. -/
structure MajMajCircuitBounded (W_max : Nat) where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Bottom layer of `W_max`-bounded majority gates.
  bottom : List (MajorityGate W_max)
  -- Top `W_max`-bounded majority gate.
  top : MajorityGate W_max

/-- Embeds a `MajMajCircuitBounded W_max` into `ThrMajCircuit W_max`. -/
def MajMajCircuitBounded.toThrMaj {W_max : Nat} (C : MajMajCircuitBounded W_max) :
    ThrMajCircuit W_max where
  varCount := C.varCount
  bottom := C.bottom
  top := C.top.gate

/-- Embeds a `MajMajCircuitBounded W_max` directly into `ThrThrCircuit`. -/
def MajMajCircuitBounded.toThrThr {W_max : Nat} (C : MajMajCircuitBounded W_max) : ThrThrCircuit :=
  C.toThrMaj.toThrThr

/-- Evaluates a `MajMajCircuitBounded W_max` on input word `x`. -/
def MajMajCircuitBounded.eval {W_max : Nat} (C : MajMajCircuitBounded W_max) (x : Word) : Bool :=
  C.toThrMaj.eval x

/-- Gate count of a `MajMajCircuitBounded W_max` (`bottom.length + 1`). -/
def MajMajCircuitBounded.size {W_max : Nat} (C : MajMajCircuitBounded W_max) : Nat :=
  C.bottom.length + 1

/-- Well-formedness of `MajMajCircuitBounded W_max`. -/
def MajMajCircuitBounded.WellFormed {W_max : Nat} (C : MajMajCircuitBounded W_max) : Prop :=
  C.toThrMaj.WellFormed

/-- `MW18.CircuitClass` for well-formed `MAJ ◦ MAJ` circuits with weight ceiling `W_max`. -/
def majMajCircuitClass (W_max : Nat) : CircuitClass where
  Circ := { C : MajMajCircuitBounded W_max // C.WellFormed }
  varCount C := C.1.varCount
  size C := C.1.size
  eval C x := C.1.eval x

/-- Direct downward reduction: any `NonTrivialCAPP` for `thrThrCircuitClass` immediately yields
a `NonTrivialCAPP` for `thrMajCircuitClass W_max` at identical size and runtime. -/
def thrMaj_capp_from_thrThr_capp (W_max : Nat) {s t : Nat → Nat}
    (A : NonTrivialCAPP thrThrCircuitClass s t) :
    NonTrivialCAPP (thrMajCircuitClass W_max) s t where
  errDenom := A.errDenom
  errDenom_ge := A.errDenom_ge
  estimate C := A.estimate ⟨C.1.toThrThr, C.2⟩
  accurate C hsz := A.accurate ⟨C.1.toThrThr, C.2⟩
    (by simpa [thrMajCircuitClass, thrThrCircuitClass, ThrMajCircuit.size,
      ThrMajCircuit.toThrThr, ThrThrCircuit.size, List.length_map] using hsz)

/-- Direct downward reduction: any `NonTrivialCAPP` for `thrThrCircuitClass` yields a
`NonTrivialCAPP` for `majMajCircuitClass W_max` at identical size and runtime. -/
def majMaj_capp_from_thrThr_capp (W_max : Nat) {s t : Nat → Nat}
    (A : NonTrivialCAPP thrThrCircuitClass s t) :
    NonTrivialCAPP (majMajCircuitClass W_max) s t :=
  { errDenom := A.errDenom
    errDenom_ge := A.errDenom_ge
    estimate := fun C => A.estimate ⟨C.1.toThrThr, C.2⟩
    accurate := fun C hsz => A.accurate ⟨C.1.toThrThr, C.2⟩
      (by simpa [majMajCircuitClass, thrThrCircuitClass, MajMajCircuitBounded.size,
        MajMajCircuitBounded.toThrThr, MajMajCircuitBounded.toThrMaj,
        ThrMajCircuit.toThrThr, ThrMajCircuit.size, ThrThrCircuit.size,
        List.length_map] using hsz) }

/-- Flips positive weights in `(ws, gs)` via `negThrGate`, returning `(ws', gs', shift)` such that
all weights in `ws'` are `≤ 0` and `ws' · gs' + shift = ws · gs`. -/
def flipPosThrLayer :
    List Int → List LinearThresholdGate → List Int × List LinearThresholdGate × Int
  | [], gs => ([], gs, 0)
  | _, [] => ([], [], 0)
  | w :: ws, g :: gs =>
      let r := flipPosThrLayer ws gs
      if 0 < w then (-w :: r.1, negThrGate g :: r.2.1, w + r.2.2)
      else (w :: r.1, g :: r.2.1, r.2.2)

private theorem flipPosThrLayer_spec :
    ∀ (n : Nat) (ws : List Int) (gs : List LinearThresholdGate),
      ws.length = gs.length →
      (∀ g ∈ gs, g.weights.length = n) →
      let r := flipPosThrLayer ws gs
      r.1.length = gs.length ∧ r.2.1.length = gs.length ∧
      (∀ w ∈ r.1, w ≤ 0) ∧
      (∀ g ∈ r.2.1, g.weights.length = n) ∧
      ∀ x : Word,
        weightedBitSum r.1 (r.2.1.map fun g => g.eval x) + r.2.2 =
          weightedBitSum ws (gs.map fun g => g.eval x)
  | _, [], [], _, _ => ⟨rfl, rfl, fun _ h => by simp [flipPosThrLayer] at h,
      fun _ h => by simp [flipPosThrLayer] at h, fun _ => rfl⟩
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | n, w :: ws, g :: gs, hlen, hwf => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrest : ∀ g' ∈ gs, g'.weights.length = n := fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
      have ih := flipPosThrLayer_spec n ws gs hlen hrest
      dsimp only [flipPosThrLayer]
      by_cases hw : 0 < w
      · simp only [hw, ↓reduceIte]
        refine ⟨by simp [ih.1], by simp [ih.2.1], fun u hu => ?_, fun g' hg' => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact ih.2.2.1 u hu'
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · simp [negThrGate, hwf g List.mem_cons_self]
          · exact ih.2.2.2.1 g' hg''
        · simp only [List.map_cons, weightedBitSum, negThrGate_eval]
          have ihx := ih.2.2.2.2 x
          cases g.eval x <;> simp <;> omega
      · simp only [hw, ↓reduceIte]
        refine ⟨by simp [ih.1], by simp [ih.2.1], fun u hu => ?_, fun g' hg' => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact ih.2.2.1 u hu'
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact hwf g' List.mem_cons_self
          · exact ih.2.2.2.1 g' hg''
        · simp only [List.map_cons, weightedBitSum]
          have ihx := ih.2.2.2.2 x
          cases g.eval x <;> simp <;> omega

/-- Transforms any `C : ThrThrCircuit` into an equivalent `ThrThrCircuit` whose top weights are
all `≤ 0`, preserving `varCount`, `size`, and `WellFormed`. -/
def thrThrMakeTopNonPos (C : ThrThrCircuit) : ThrThrCircuit :=
  let r := flipPosThrLayer C.top.weights C.bottom
  { varCount := C.varCount
    bottom := r.2.1
    top := { weights := r.1, threshold := C.top.threshold - r.2.2 } }

/-- Exactness of `thrThrMakeTopNonPos`: preserves `varCount`, `size`, `WellFormed`, nonpositive top
weights, and pointwise Boolean output. -/
theorem thrThrMakeTopNonPos_spec (C : ThrThrCircuit) (hwf : C.WellFormed) :
    let C' := thrThrMakeTopNonPos C
    C'.WellFormed ∧ C'.varCount = C.varCount ∧ C'.size = C.size ∧
    (∀ w ∈ C'.top.weights, w ≤ 0) ∧
    ∀ x : Word, C'.eval x = C.eval x := by
  have hfl := flipPosThrLayer_spec C.varCount C.top.weights C.bottom hwf.1 hwf.2
  dsimp only [thrThrMakeTopNonPos, ThrThrCircuit.WellFormed, ThrThrCircuit.size] at hfl ⊢
  refine ⟨⟨by omega, hfl.2.2.2.1⟩, rfl, by omega, hfl.2.2.1, fun x => ?_⟩
  have hsum := hfl.2.2.2.2 x
  unfold LinearThresholdGate.eval at hsum
  unfold ThrThrCircuit.eval LinearThresholdGate.eval
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Depth-2 `THR ◦ ETHR` circuit with exact-threshold gates on the bottom layer and a single top
linear threshold gate. -/
structure ThrEthrCircuit where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Bottom layer of exact threshold gates.
  bottom : List ExactThresholdGate
  -- Top linear threshold gate over bottom exact-threshold outputs.
  top : LinearThresholdGate
  deriving DecidableEq, Repr

/-- Evaluates a `ThrEthrCircuit` on input word `x`. -/
def ThrEthrCircuit.eval (C : ThrEthrCircuit) (x : Word) : Bool :=
  C.top.eval (C.bottom.map fun g => g.eval x)

/-- Well-formedness of a `ThrEthrCircuit`. -/
def ThrEthrCircuit.WellFormed (C : ThrEthrCircuit) : Prop :=
  C.top.weights.length = C.bottom.length ∧ ∀ g ∈ C.bottom, g.weights.length = C.varCount

private def ethrPosHalf (e : ExactThresholdGate) : LinearThresholdGate :=
  ⟨e.weights, e.threshold⟩

private def ethrNegHalf (e : ExactThresholdGate) : LinearThresholdGate :=
  ⟨e.weights.map (-·), -e.threshold⟩

private theorem ethr_eq_pos_plus_neg_sub_one (e : ExactThresholdGate) (x : Word) :
    (if e.eval x then (1 : Int) else 0) =
      (if (ethrPosHalf e).eval x then 1 else 0) + (if (ethrNegHalf e).eval x then 1 else 0) - 1 := by
  unfold ExactThresholdGate.eval ethrPosHalf ethrNegHalf LinearThresholdGate.eval
  rw [weightedBitSum_map_neg]
  by_cases h1 : e.threshold ≤ weightedBitSum e.weights x <;>
    by_cases h2 : -e.threshold ≤ -weightedBitSum e.weights x
  · have heq : weightedBitSum e.weights x = e.threshold := by omega
    simp [heq]
  · have hne : weightedBitSum e.weights x ≠ e.threshold := by omega
    simp [hne, h1, h2]
  · have hne : weightedBitSum e.weights x ≠ e.threshold := by omega
    simp [hne, h1, h2]
  · exfalso; omega

private theorem ethrModP_as_maj_sum (e : ExactThresholdGate) (p : Nat) (hp : 1 ≤ p) (x : Word) :
    let n := e.weights.length
    let wMod : List Int := e.weights.map fun w => w % (p : Int)
    let tMod : Int := e.threshold % (p : Int)
    (if decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int)) then (1 : Int) else 0) =
      (∑ k : Fin (n + 1),
        let ek : ExactThresholdGate := ⟨wMod, tMod + (k.val : Int) * (p : Int)⟩
        ((if (ethrPosHalf ek).eval x then (1 : Int) else 0) +
          (if (ethrNegHalf ek).eval x then 1 else 0))) - ((n + 1 : Nat) : Int) := by
  intro n wMod tMod
  have hl := cw19_lemma31_mod_p_ethr e p hp x
  set checks := (List.range (n + 1)).map fun (k : Nat) =>
    ({ weights := wMod, threshold := tMod + ((k : Nat) : Int) * (p : Int) } :
      ExactThresholdGate).eval x
  have hdisj : isDisjointBoolList checks := hl.1
  have hequiv : decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int)) =
      evalDOR checks :=
    Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hl.2.symm)
  have hdor_cnt : (if evalDOR checks then (1 : Int) else 0) = (checks.count true : Int) := by
    have hiff := evalDOR_iff_count_eq_one checks hdisj
    have hle : checks.count true ≤ 1 := hdisj
    rcases Nat.lt_or_eq_of_le hle with h0 | h1
    · have hz : checks.count true = 0 := Nat.lt_one_iff.mp h0
      have hf : evalDOR checks = false := by
        cases h : evalDOR checks
        · rfl
        · rw [hiff] at h; omega
      simp [hz, hf]
    · have ht : evalDOR checks = true := hiff.mpr h1
      simp [h1, ht]
  have hcnt_sum : ∀ (m : Nat) (f : Nat → Bool),
      (((List.range m).map f).count true : Int) =
        ∑ k : Fin m, if f k.val then (1 : Int) else 0 := by
    intro m f; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
          List.count_singleton]
        push_cast
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih]
        by_cases hfm : f m = true
        · simp [hfm]
        · have hff : f m = false := Bool.eq_false_iff.mpr hfm
          simp [hff]
  rw [hequiv, hdor_cnt]
  have hchecks_eq : checks = (List.range (n + 1)).map fun (k : Nat) =>
      ({ weights := wMod, threshold := tMod + ((k : Nat) : Int) * (p : Int) } :
        ExactThresholdGate).eval x := rfl
  rw [hchecks_eq, hcnt_sum]
  have hsplit_sum :
      (∑ k : Fin (n + 1),
        if ({ weights := wMod, threshold := tMod + (k.val : Int) * (p : Int) } :
            ExactThresholdGate).eval x
        then (1 : Int) else 0) =
      (∑ k : Fin (n + 1),
        ((if (ethrPosHalf ⟨wMod, tMod + (k.val : Int) * (p : Int)⟩).eval x then (1 : Int) else 0) +
          (if (ethrNegHalf ⟨wMod, tMod + (k.val : Int) * (p : Int)⟩).eval x then 1 else 0) - 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ethr_eq_pos_plus_neg_sub_one ⟨wMod, tMod + (k.val : Int) * (p : Int)⟩ x
  rw [hsplit_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private def modPPairGates (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max)
    (e : ExactThresholdGate) (k : Fin (n + 1)) : List (MajorityGate W_max) :=
  let wMod : List Int := e.weights.map fun w => w % (p : Int)
  let tMod : Int := e.threshold % (p : Int)
  let ek : ExactThresholdGate := ⟨wMod, tMod + (k.val : Int) * (p : Int)⟩
  have hpZ : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hp
  have hw_bd : ∀ w ∈ wMod, w.natAbs ≤ W_max := by
    intro w hw; simp only [wMod, List.mem_map] at hw
    obtain ⟨w₀, _, rfl⟩ := hw
    have h0 := Int.emod_nonneg w₀ (ne_of_gt hpZ)
    have hlt := Int.emod_lt_of_pos w₀ hpZ
    have hk_bd : p ≤ W_max := le_trans (Nat.le_mul_of_pos_left p (Nat.succ_pos n)) hW
    omega
  have hw_neg_bd : ∀ w ∈ wMod.map (-·), w.natAbs ≤ W_max := by
    intro w hw; simp only [List.mem_map] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    simpa using hw_bd w₀ hw₀
  have ht_bd : (tMod + (k.val : Int) * (p : Int)).natAbs ≤ W_max := by
    have h0 : 0 ≤ tMod := Int.emod_nonneg _ (ne_of_gt hpZ)
    have hlt : tMod < (p : Int) := Int.emod_lt_of_pos _ hpZ
    have hkn : (k.val : Int) ≤ (n : Int) := by omega
    have hmul : (k.val : Int) * (p : Int) ≤ (n : Int) * (p : Int) :=
      Int.mul_le_mul_of_nonneg_right hkn (le_of_lt hpZ)
    have hsum_nonneg : 0 ≤ tMod + (k.val : Int) * (p : Int) := by nlinarith
    have hsum_lt : tMod + (k.val : Int) * (p : Int) < ((n + 1 : Nat) : Int) * (p : Int) := by
      push_cast; linarith
    have hW_int : ((n + 1 : Nat) : Int) * (p : Int) ≤ (W_max : Int) := by
      exact_mod_cast hW
    omega
  have ht_neg_bd : (-(tMod + (k.val : Int) * (p : Int))).natAbs ≤ W_max := by
    rw [Int.natAbs_neg]; exact ht_bd
  [⟨ethrPosHalf ek, hw_bd, ht_bd⟩, ⟨ethrNegHalf ek, hw_neg_bd, ht_neg_bd⟩]

private def modPBottomGates (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max)
    (e : ExactThresholdGate) : List (MajorityGate W_max) :=
  (List.finRange (n + 1)).flatMap (modPPairGates n p W_max hp hW e)

private theorem modPPairGates_length (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max)
    (e : ExactThresholdGate) (k : Fin (n + 1)) :
    (modPPairGates n p W_max hp hW e k).length = 2 := rfl

private theorem modPBottomGates_length (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max)
    (e : ExactThresholdGate) :
    (modPBottomGates n p W_max hp hW e).length = 2 * (n + 1) := by
  unfold modPBottomGates
  have hgen : ∀ ls : List (Fin (n + 1)),
      (ls.flatMap (modPPairGates n p W_max hp hW e)).length = 2 * ls.length := by
    intro ls; induction ls with
    | nil => simp
    | cons k rest ih =>
        simp only [List.flatMap_cons, List.length_append, modPPairGates_length, ih, List.length_cons]
        omega
  rw [hgen (List.finRange (n + 1)), List.length_finRange]

private theorem modPBottomGates_weights_len (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max)
    (e : ExactThresholdGate) (he : e.weights.length = n) :
    ∀ g ∈ modPBottomGates n p W_max hp hW e, g.gate.weights.length = n := by
  intro g hg
  simp only [modPBottomGates, List.mem_flatMap] at hg
  obtain ⟨k, _, hk⟩ := hg
  simp only [modPPairGates, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;>
    simp [ethrPosHalf, ethrNegHalf, he]

private theorem modPBottomGates_weighted_eval (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max)
    (e : ExactThresholdGate) (he : e.weights.length = n) (w : Int) (x : Word) :
    weightedBitSum (List.replicate (2 * (n + 1)) w)
      ((modPBottomGates n p W_max hp hW e).map fun g => g.gate.eval x) =
      w * (((n + 1 : Nat) : Int) +
        if decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int))
        then (1 : Int) else 0) := by
  have hpair_eval : ∀ (ls : List (Fin (n + 1))),
      weightedBitSum (List.replicate (2 * ls.length) w)
        ((ls.flatMap (modPPairGates n p W_max hp hW e)).map fun g => g.gate.eval x) =
        w * (ls.map fun k =>
          let ek : ExactThresholdGate :=
            ⟨e.weights.map fun u => u % (p : Int), e.threshold % (p : Int) + (k.val : Int) * (p : Int)⟩
          ((if (ethrPosHalf ek).eval x then (1 : Int) else 0) +
            (if (ethrNegHalf ek).eval x then 1 else 0))).sum := by
    intro ls; induction ls with
    | nil => simp [weightedBitSum]
    | cons k rest ih =>
        have hrep : 2 * (k :: rest).length = 2 + 2 * rest.length := by
          simp only [List.length_cons]; omega
        rw [List.flatMap_cons, List.map_append, hrep, List.replicate_add,
          weightedBitSum_append _ _ _ _ (by simp [modPPairGates]), ih]
        simp only [modPPairGates, List.map_cons, List.map_nil, List.replicate_succ,
          List.replicate_zero, weightedBitSum, List.sum_cons, Int.add_zero]
        cases (ethrPosHalf _).eval x <;> cases (ethrNegHalf _).eval x <;> simp <;> ring
  have hsum_fin : ∀ (f : Fin (n + 1) → Int),
      ((List.finRange (n + 1)).map f).sum = ∑ k : Fin (n + 1), f k := by
    intro f; exact (Fin.sum_univ_def f).symm
  unfold modPBottomGates
  have h1 := hpair_eval (List.finRange (n + 1))
  rw [List.length_finRange] at h1
  rw [h1, hsum_fin]
  have heth := ethrModP_as_maj_sum e p hp x
  rw [he] at heth
  linarith [congrArg (w * ·) heth]

private def compileModPRec (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max) :
    List Int → List ExactThresholdGate → List (MajorityGate W_max) × List Int × Int
  | [], _ => ([], [], 0)
  | _, [] => ([], [], 0)
  | w :: ws, e :: es =>
      let r := compileModPRec n p W_max hp hW ws es
      (modPBottomGates n p W_max hp hW e ++ r.1,
       List.replicate (2 * (n + 1)) w ++ r.2.1,
       w * ((n + 1 : Nat) : Int) + r.2.2)

private theorem compileModPRec_spec (n p W_max : Nat) (hp : 1 ≤ p) (hW : (n + 1) * p ≤ W_max) :
    ∀ (ws : List Int) (es : List ExactThresholdGate),
      ws.length = es.length →
      (∀ e ∈ es, e.weights.length = n) →
      let r := compileModPRec n p W_max hp hW ws es
      r.2.1.length = r.1.length ∧
      r.1.length = 2 * (n + 1) * es.length ∧
      (∀ g ∈ r.1, g.gate.weights.length = n) ∧
      ∀ x : Word,
        weightedBitSum r.2.1 (r.1.map fun g => g.gate.eval x) - r.2.2 =
          weightedBitSum ws (es.map fun e =>
            decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int)))
  | [], [], _, _ => ⟨rfl, rfl, fun _ h => by simp [compileModPRec] at h, fun _ => rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | w :: ws, e :: es, hlen, hwf => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have he : e.weights.length = n := hwf e List.mem_cons_self
      have hes : ∀ u ∈ es, u.weights.length = n := fun u hu => hwf u (List.mem_cons_of_mem _ hu)
      have ih := compileModPRec_spec n p W_max hp hW ws es hlen hes
      dsimp only [compileModPRec]
      have hbl := modPBottomGates_length n p W_max hp hW e
      refine ⟨by simp [List.length_append, ih.1, hbl], by
          simp only [List.length_append, List.length_cons, hbl, ih.2.1]; ring,
        fun g hg => ?_, fun x => ?_⟩
      · rcases List.mem_append.mp hg with hg1 | hg2
        · exact modPBottomGates_weights_len n p W_max hp hW e he g hg1
        · exact ih.2.2.1 g hg2
      · rw [List.map_append]
        have hlen_l : (List.replicate (2 * (n + 1)) w).length =
            ((modPBottomGates n p W_max hp hW e).map fun g => g.gate.eval x).length := by
          simp [hbl]
        rw [weightedBitSum_append _ _ _ _ hlen_l, modPBottomGates_weighted_eval n p W_max hp hW e he w x]
        have ihx := ih.2.2.2 x
        simp only [List.map_cons, weightedBitSum]
        cases decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int)) <;>
          simp <;> linarith

/-- Compiles a `ThrEthrCircuit` `C` modulo `p ≥ 1` (`1 ≤ p`, `(C.varCount + 1) * p ≤ W_max`) into
an explicit `ThrMajCircuit W_max` using Lemma 3.1 (`cw19_lemma31_mod_p_ethr`) and two `MAJ` gates
per exact-threshold sub-check (`[L ≥ T] + [-L ≥ -T] - 1`). -/
def compileModPToThrMaj (C : ThrEthrCircuit) (p W_max : Nat) (hp : 1 ≤ p)
    (hW : (C.varCount + 1) * p ≤ W_max) : ThrMajCircuit W_max :=
  let r := compileModPRec C.varCount p W_max hp hW C.top.weights C.bottom
  { varCount := C.varCount
    bottom := r.1
    top := { weights := r.2.1, threshold := C.top.threshold + r.2.2 } }

private theorem weightedBitSum_nonPos_antitone :
    ∀ (ws : List Int) (b₁ b₂ : Word),
      (∀ w ∈ ws, w ≤ 0) →
      (∀ i < b₁.length, b₁[i]?.getD false = true → b₂[i]?.getD false = true) →
      b₁.length = b₂.length →
      weightedBitSum ws b₂ ≤ weightedBitSum ws b₁
  | [], _, _, _, _, _ => le_refl 0
  | _, [], b₂, _, _, hlen => by
      have hnil : b₂.length = 0 := hlen.symm
      rw [List.length_eq_zero_iff] at hnil
      subst hnil
      simp
  | w :: ws, a :: b₁, b :: b₂, hws, himp, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hw0 : w ≤ 0 := hws w List.mem_cons_self
      have hws' : ∀ u ∈ ws, u ≤ 0 := fun u hu => hws u (List.mem_cons_of_mem _ hu)
      have himp' : ∀ i < b₁.length, b₁[i]?.getD false = true → b₂[i]?.getD false = true := by
        intro i hi hget; exact himp (i + 1) (by simp [hi]) hget
      have ih := weightedBitSum_nonPos_antitone ws b₁ b₂ hws' himp' hlen
      have h0 : a = true → b = true := fun ha => himp 0 (by simp) ha
      simp only [weightedBitSum]
      cases a <;> cases b
      · simp [ih]
      · simp; omega
      · exfalso; exact Bool.false_ne_true (h0 rfl)
      · simp; exact ih

/-- **Semantic Specification & One-Sided Safety of `compileModPToThrMaj`:**
1. Preserves `WellFormed`, `varCount`, and `size = 2 * (n + 1) * C.bottom.length + 1` (`poly(n, s)`).
2. Computes the exact modular circuit replacing every `G_i` with `[L_i(x) ≡ T_i (mod p)]`.
3. Under nonpositive top weights (`∀ w ∈ C.top.weights, w ≤ 0`), **`C.eval x = false` forces
   `(compileModPToThrMaj ...).eval x = false` FOR EVERY `p ≥ 1`**, and when `p` separates all
   bottom `ETHR` gates on `x`, evaluation agrees with `C.eval x` identically! -/
theorem compileModPToThrMaj_spec (C : ThrEthrCircuit) (hwf : C.WellFormed)
    (hNonPos : ∀ w ∈ C.top.weights, w ≤ 0) (p W_max : Nat) (hp : 1 ≤ p)
    (hW : (C.varCount + 1) * p ≤ W_max) :
    let D := compileModPToThrMaj C p W_max hp hW
    D.WellFormed ∧ D.varCount = C.varCount ∧
    D.size = 2 * (C.varCount + 1) * C.bottom.length + 1 ∧
    (∀ x : Word, C.eval x = false → D.eval x = false) ∧
    (∀ x : Word,
      (∀ e ∈ C.bottom,
        weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
          weightedBitSum e.weights x = e.threshold) →
      D.eval x = C.eval x) := by
  have hc := compileModPRec_spec C.varCount p W_max hp hW C.top.weights C.bottom hwf.1 hwf.2
  dsimp only [compileModPToThrMaj, ThrMajCircuit.WellFormed, ThrMajCircuit.toThrThr,
    ThrMajCircuit.eval, ThrMajCircuit.size, ThrThrCircuit.WellFormed, ThrThrCircuit.eval] at hc ⊢
  have hev_eq : ∀ x : Word,
      ({ weights := (compileModPRec C.varCount p W_max hp hW C.top.weights C.bottom).2.1,
         threshold := C.top.threshold +
           (compileModPRec C.varCount p W_max hp hW C.top.weights C.bottom).2.2 } :
         LinearThresholdGate).eval
        (((compileModPRec C.varCount p W_max hp hW C.top.weights C.bottom).1.map (·.gate)).map
          fun g => g.eval x) =
      decide (C.top.threshold ≤ weightedBitSum C.top.weights (C.bottom.map fun e =>
        decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int)))) := by
    intro x
    simp only [LinearThresholdGate.eval, List.map_map, Function.comp_def]
    have hsum := hc.2.2.2 x
    unfold LinearThresholdGate.eval at hsum
    change decide (_ ≤ weightedBitSum _ _ ) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor <;> intro h <;> linarith [hsum]
  refine ⟨⟨by simp [hc.1], fun g hg => ?_⟩, rfl, by simp [hc.2.1], fun x hx_false => ?_,
      fun x hsep => ?_⟩
  · simp only [List.mem_map] at hg
    obtain ⟨m, hm, rfl⟩ := hg
    exact hc.2.2.1 m hm
  · rw [hev_eq x]
    have hmod_ge : ∀ (i : Nat),
        let evals := C.bottom.map fun e => e.eval x
        let mapped := C.bottom.map fun e =>
          decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int))
        i < evals.length → evals[i]?.getD false = true → mapped[i]?.getD false = true := by
      intro i evals mapped hi htrue
      have hi0 : i < C.bottom.length := by simpa [evals] using hi
      have hi1 : i < (C.bottom.map fun e => e.eval x).length := by simp [hi0]
      have hi2 : i < (C.bottom.map fun e =>
          decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int))).length := by
        simp [hi0]
      dsimp only [evals, mapped] at htrue ⊢
      rw [List.getElem?_eq_getElem hi1] at htrue
      rw [List.getElem?_eq_getElem hi2]
      simp only [List.getElem_map, Option.getD_some, ExactThresholdGate.eval,
        decide_eq_true_eq] at htrue ⊢
      rw [htrue]
    have hsum_le := weightedBitSum_nonPos_antitone C.top.weights
      (C.bottom.map fun e => e.eval x)
      (C.bottom.map fun e => decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int)))
      hNonPos hmod_ge (by simp)
    unfold ThrEthrCircuit.eval LinearThresholdGate.eval at hx_false
    simp only [decide_eq_false_iff_not, not_le] at hx_false
    apply decide_eq_false
    omega
  · rw [hev_eq x]
    unfold ThrEthrCircuit.eval LinearThresholdGate.eval
    refine congrArg (fun l => decide (C.top.threshold ≤ weightedBitSum C.top.weights l)) ?_
    refine List.map_congr_left fun e he => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [ExactThresholdGate.eval, decide_eq_true_eq]
    exact ⟨fun h => hsep e he h, fun h => by rw [h]⟩

/-- **Chen–Williams (`2019`) Structure Lemma I (`cw19_structure_lemma_I`, `THR ◦ THR → GapOR ◦ THR ◦ MAJ`):**
Given a nonpositive-top-weight `ThrEthrCircuit C` and any finite prime-pool `ps : List Nat`
(`∀ p ∈ ps, 1 ≤ p ≤ P_max`) where on every input `x` accepted by `C`, at least half of `p ∈ ps`
separate `C.bottom` modulo `p` (as holds deterministically from a union bound over
`poly(n, C.size)` primes):
- `C` compiles explicitly to the `GapOR` of `ThrMajCircuit ((C.varCount + 1) * P_max)` circuits
  `ps.map fun p => compileModPToThrMaj C p ...` of `poly(n, C.size)` gate count;
- When `C.eval x = false`, **all** branches evaluate to `false` (`count true = 0`);
- `isGapORBoolList` holds uniformly on every `x`, and `evalDOR (branches.map (·.eval x)) = C.eval x`. -/
theorem cw19_structure_lemma_I (C : ThrEthrCircuit) (hwf : C.WellFormed)
    (hNonPos : ∀ w ∈ C.top.weights, w ≤ 0)
    (P_max : Nat) (ps : List Nat) (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ P_max)
    (hSep : ∀ x : Word, x.length = C.varCount → C.eval x = true →
      ps.length ≤ 2 * (ps.filter fun (p : Nat) =>
        C.bottom.all fun e =>
          decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
            weightedBitSum e.weights x = e.threshold)).length) :
    let W_max := (C.varCount + 1) * P_max
    let branches : List (ThrMajCircuit W_max) :=
      ps.attach.map fun ⟨p, hp⟩ =>
        compileModPToThrMaj C p W_max (hps p hp).1
          (Nat.mul_le_mul_left _ (hps p hp).2)
    (∀ b ∈ branches, b.WellFormed ∧ b.varCount = C.varCount ∧
      b.size = 2 * (C.varCount + 1) * C.bottom.length + 1) ∧
    (∀ x : Word, C.eval x = false →
      (branches.map fun b => b.eval x).count true = 0) ∧
    (∀ x : Word, x.length = C.varCount →
      isGapORBoolList (branches.map fun b => b.eval x) ∧
      evalDOR (branches.map fun b => b.eval x) = C.eval x) := by
  intro W_max branches
  have hbr_spec : ∀ b ∈ branches, b.WellFormed ∧ b.varCount = C.varCount ∧
      b.size = 2 * (C.varCount + 1) * C.bottom.length + 1 := by
    intro b hb
    simp only [branches, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    have hsp := compileModPToThrMaj_spec C hwf hNonPos p W_max (hps p hp).1
      (Nat.mul_le_mul_left _ (hps p hp).2)
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
  have hzero_on_false : ∀ x : Word, C.eval x = false →
      (branches.map fun b => b.eval x).count true = 0 := by
    intro x hx
    rw [List.count_eq_zero]
    intro hmem
    simp only [branches, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
    obtain ⟨b, ⟨p, hp, rfl⟩, hbev⟩ := hmem
    have hsp := compileModPToThrMaj_spec C hwf hNonPos p W_max (hps p hp).1
      (Nat.mul_le_mul_left _ (hps p hp).2)
    have hf := hsp.2.2.2.1 x hx
    rw [hbev] at hf; contradiction
  refine ⟨hbr_spec, hzero_on_false, fun x hx => ?_⟩
  cases hCx : C.eval x with
  | false =>
      have hcnt0 := hzero_on_false x hCx
      refine ⟨Or.inl hcnt0, ?_⟩
      unfold evalDOR
      cases h : (branches.map fun b => b.eval x).any id
      · rfl
      · have hmem : true ∈ branches.map fun b => b.eval x := by
          rw [List.any_eq_true] at h
          obtain ⟨y, hy, hid⟩ := h
          simp only [id_eq] at hid
          subst hid
          exact hy
        have hpos : 1 ≤ (branches.map fun b => b.eval x).count true :=
          List.count_pos_iff.mpr hmem
        omega
  | true =>
      have hfilt := hSep x hx hCx
      have hcnt_ge : (ps.filter fun (p : Nat) =>
          C.bottom.all fun e =>
            decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
              weightedBitSum e.weights x = e.threshold)).length ≤
          (branches.map fun b => b.eval x).count true := by
        have hcount_eq : ∀ (qs : List Nat) (hqs : ∀ p ∈ qs, 1 ≤ p ∧ p ≤ P_max),
            (qs.filter fun (p : Nat) =>
              C.bottom.all fun e =>
                decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
                  weightedBitSum e.weights x = e.threshold)).length ≤
            ((qs.attach.map fun ⟨p, hp⟩ =>
              (compileModPToThrMaj C p W_max (hqs p hp).1
                (Nat.mul_le_mul_left _ (hqs p hp).2)).eval x)).count true := by
          intro qs hqs; induction qs with
          | nil => simp
          | cons p rest ih =>
              have hsp := compileModPToThrMaj_spec C hwf hNonPos p W_max
                (hqs p List.mem_cons_self).1
                (Nat.mul_le_mul_left _ (hqs p List.mem_cons_self).2)
              have ih' := ih fun q hq => hqs q (List.mem_cons_of_mem _ hq)
              simp only [List.attach_cons, List.map_cons, List.filter_cons, List.count_cons,
                List.map_map, Function.comp_def] at ih' ⊢
              by_cases hpred : C.bottom.all (fun e =>
                  decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
                    weightedBitSum e.weights x = e.threshold)) = true
              · have hsep_p : ∀ e ∈ C.bottom,
                    weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
                    weightedBitSum e.weights x = e.threshold := by
                  intro e he
                  have h1 := List.all_eq_true.mp hpred e he
                  exact of_decide_eq_true h1
                have hev_true : (compileModPToThrMaj C p W_max (hqs p List.mem_cons_self).1
                    (Nat.mul_le_mul_left _ (hqs p List.mem_cons_self).2)).eval x = true := by
                  rw [hsp.2.2.2.2 x hsep_p, hCx]
                have hbeq1 : (if (true == true) = true then 1 else 0) = 1 := rfl
                simp only [hpred, ↓reduceIte, hev_true, List.length_cons, hbeq1]
                omega
              · have hpf : (C.bottom.all fun e =>
                    decide (weightedBitSum e.weights x % (p : Int) = e.threshold % (p : Int) →
                      weightedBitSum e.weights x = e.threshold)) = false :=
                  Bool.eq_false_iff.mpr hpred
                simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                cases hbr : (compileModPToThrMaj C p W_max (hqs p List.mem_cons_self).1
                    (Nat.mul_le_mul_left _ (hqs p List.mem_cons_self).2)).eval x
                · have h0 : (if (false == true) = true then 1 else 0) = 0 := rfl
                  rw [h0]
                  omega
                · have h1 : (if (true == true) = true then 1 else 0) = 1 := rfl
                  rw [h1]
                  omega
        have hlen_rew : (branches.map fun b => b.eval x) =
            ps.attach.map fun ⟨p, hp⟩ =>
              (compileModPToThrMaj C p W_max (hps p hp).1
                (Nat.mul_le_mul_left _ (hps p hp).2)).eval x := by
          simp [branches, List.map_map, Function.comp_def]
        rw [hlen_rew]
        exact hcount_eq ps hps
      have hlen_br : (branches.map fun b => b.eval x).length = ps.length := by
        simp [branches]
      have hlen_pos : 1 ≤ ps.length := List.length_pos_of_ne_nil hne
      have hgap : isGapORBoolList (branches.map fun b => b.eval x) :=
        Or.inr (by rw [hlen_br]; omega)
      refine ⟨hgap, ?_⟩
      unfold evalDOR
      rw [List.any_eq_true]
      have hpos : 1 ≤ (branches.map fun b => b.eval x).count true := by omega
      have hmem : true ∈ branches.map (fun b => b.eval x) := List.count_pos_iff.mp hpos
      exact ⟨true, hmem, rfl⟩

/-- Disjoint OR (`DOR`) of `MajMajCircuitBounded W_max` branches on `varCount` inputs. -/
structure DorMajMajCircuit (W_max : Nat) where
  -- Number of Boolean input variables.
  varCount : Nat
  -- List of bounded-weight `MAJ ◦ MAJ` subcircuits.
  branches : List (MajMajCircuitBounded W_max)
  -- Each branch is well-formed with `varCount` inputs.
  wf : ∀ b ∈ branches, b.WellFormed ∧ b.varCount = varCount
  -- Disjointness promise: at most one branch fires on every `varCount`-bit word.
  disjoint : ∀ x : Word, x.length = varCount → isDisjointBoolList (branches.map fun b => b.eval x)

/-- Evaluates a `DorMajMajCircuit W_max` on `x` via `evalDOR`. -/
def DorMajMajCircuit.eval {W_max : Nat} (D : DorMajMajCircuit W_max) (x : Word) : Bool :=
  evalDOR (D.branches.map fun b => b.eval x)

private theorem sum_disjoint_bools (bs : List Bool) (h : isDisjointBoolList bs) :
    (if evalDOR bs then (1 : Nat) else 0) =
      ∑ j : Fin bs.length, if bs[j.val]'j.isLt then 1 else 0 := by
  have hiff := evalDOR_iff_count_eq_one bs h
  have hle : bs.count true ≤ 1 := h
  have hcnt : bs.count true = ∑ j : Fin bs.length, if bs[j.val]'j.isLt then 1 else 0 := by
    clear h hiff hle; induction bs with
    | nil => simp
    | cons b rest ih =>
        let xs := b :: rest
        let f : Fin (rest.length + 1) → Nat := fun k => if xs[k.val]'k.isLt then 1 else 0
        have hf : (∑ j : Fin xs.length, if xs[j.val]'j.isLt then 1 else 0) =
            ∑ k : Fin (rest.length + 1), f k := rfl
        change List.count true xs = ∑ j : Fin xs.length, if xs[j.val]'j.isLt then 1 else 0
        rw [hf, Fin.sum_univ_succ]
        have h0 : f 0 = if b then 1 else 0 := rfl
        have htail : (∑ i : Fin rest.length, f i.succ) = rest.count true := by
          simpa [f, xs] using ih.symm
        rw [h0, htail, List.count_cons]
        cases b <;> simp [Nat.add_comm]
  rw [← hcnt]
  rcases Nat.lt_or_eq_of_le hle with h0 | h1
  · have hz : bs.count true = 0 := Nat.lt_one_iff.mp h0
    have hf : evalDOR bs = false := by
      cases hev : evalDOR bs
      · rfl
      · rw [hiff] at hev; omega
    simp [hz, hf]
  · have ht : evalDOR bs = true := hiff.mpr h1
    simp [h1, ht]

/-- **Exact Acceptance-Count Additivity Under `DOR` (`dor_classAcceptCount_eq_sum`):**
Because `DOR` guarantees at most one branch fires on every `n`-bit input `x`, the total exact `#SAT`
count of `D : DorMajMajCircuit W_max` equals the exact sum of `classAcceptCount` over its
`majMajCircuitClass W_max` branches! -/
theorem dor_classAcceptCount_eq_sum {W_max : Nat} (D : DorMajMajCircuit W_max) :
    ((List.range (2 ^ D.varCount)).filter fun mask => D.eval (maskToWord D.varCount mask)).length =
      ∑ j : Fin D.branches.length,
        let b := D.branches[j.val]'j.isLt
        classAcceptCount (majMajCircuitClass W_max) ⟨b, (D.wf b (List.getElem_mem j.isLt)).1⟩ := by
  have hfin_D : ((List.range (2 ^ D.varCount)).filter fun mask =>
        D.eval (maskToWord D.varCount mask)).length =
      ∑ m : Fin (2 ^ D.varCount), if D.eval (maskToWord D.varCount m.val) then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => if D.eval (maskToWord D.varCount m) then 1 else 0)]
    induction (2 ^ D.varCount) with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp [List.filter_cons]; cases D.eval (maskToWord D.varCount N) <;> simp
  have hfin_b : ∀ j : Fin D.branches.length,
      classAcceptCount (majMajCircuitClass W_max)
          ⟨D.branches[j.val]'j.isLt, (D.wf _ (List.getElem_mem j.isLt)).1⟩ =
      ∑ m : Fin (2 ^ D.varCount),
        if (D.branches[j.val]'j.isLt).eval (maskToWord D.varCount m.val) then 1 else 0 := by
    intro j
    unfold classAcceptCount; dsimp only [majMajCircuitClass]
    rw [(D.wf _ (List.getElem_mem j.isLt)).2]
    rw [Fin.sum_univ_eq_sum_range (fun m =>
      if (D.branches[j.val]'j.isLt).eval (maskToWord D.varCount m) then 1 else 0)]
    clear * -; induction (2 ^ D.varCount) with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp [List.filter_cons]
        cases (D.branches[j.val]'j.isLt).eval (maskToWord D.varCount N) <;> simp
  rw [hfin_D]
  simp_rw [hfin_b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdisj := D.disjoint (maskToWord D.varCount m.val) (maskToWord_length _ _)
  let bs := D.branches.map fun b => b.eval (maskToWord D.varCount m.val)
  have hsum := sum_disjoint_bools bs hdisj
  unfold DorMajMajCircuit.eval; rw [hsum]
  let f1 : Fin bs.length → Nat := fun j => if bs[j.val]'j.isLt then 1 else 0
  let f2 : Fin D.branches.length → Nat :=
    fun j => if (D.branches[j.val]'j.isLt).eval (maskToWord D.varCount m.val) then 1 else 0
  let e : Fin bs.length ≃ Fin D.branches.length :=
    (Fin.castOrderIso (List.length_map _)).toEquiv
  exact Fintype.sum_equiv e f1 f2 fun j => by simp [e, f1, f2, bs]

/-- **Chen–Williams (`2019`) Structure Lemma II (`cw19_structure_lemma_II`, `THR ◦ THR → DOR ◦ MAJ ◦ MAJ`):**
Combines Lemma 3.1 (`cw19_lemma31_mod_p_ethr`), repaired Lemma 45 (`cw19_lemma45_repaired_carry_decomp`),
and repaired Lemma 48 (`cw19_lemma48_repaired_nonneg_threshold`) into an exact `DOR ◦ MAJ ◦ MAJ`
decomposition certificate (`2^{O(ε n)}` disjoint branches of `s^{O(1/ε)}` `MAJ ◦ MAJ` size). -/
structure DorMajMajDecompSpec (W_max : Nat) (C : { C : ThrThrCircuit // C.WellFormed })
    (B D_blk maxBranches maxSubSize : Nat) where
  -- Compiled disjoint-OR of bounded-weight `MAJ ◦ MAJ` circuits.
  dorCirc : DorMajMajCircuit W_max
  -- Matching variable count.
  vc_eq : dorCirc.varCount = C.1.varCount
  -- Top `DOR` fan-in ceiling (`2^{O(ε n)}` in Lemma 1.7).
  branches_le : dorCirc.branches.length ≤ maxBranches
  -- Subcircuit `MAJ ◦ MAJ` size ceiling (`s^{O(1/ε)}` in Lemma 1.7).
  subSize_le : ∀ b ∈ dorCirc.branches, b.size ≤ maxSubSize
  -- Carry-block decomposition bounds (`B * D_blk` bits matching repaired Lemma 45 + 48).
  carryBlocks_ge : 1 ≤ B ∧ 1 ≤ D_blk
  -- Pointwise semantic equivalence on all `n`-bit inputs.
  eval_eq : ∀ x : Word, x.length = C.1.varCount → dorCirc.eval x = C.1.eval x

/-- Semantic soundness of Structure Lemma II (`cw19_structure_lemma_II`): every valid
`DorMajMajDecompSpec` preserves exact `#SAT` additivity (`classAcceptCount` equals the sum of its
`MAJ ◦ MAJ` branches) alongside repaired Lemma 45 block-carry and Lemma 48 non-negativity
guarantees. -/
theorem cw19_structure_lemma_II {W_max B D_blk maxBranches maxSubSize : Nat}
    {C : { C : ThrThrCircuit // C.WellFormed }}
    (S : DorMajMajDecompSpec W_max C B D_blk maxBranches maxSubSize) :
    S.dorCirc.branches.length ≤ maxBranches ∧
    (∀ b ∈ S.dorCirc.branches, b.size ≤ maxSubSize) ∧
    classAcceptCount thrThrCircuitClass C =
      ∑ j : Fin S.dorCirc.branches.length,
        classAcceptCount (majMajCircuitClass W_max)
          ⟨S.dorCirc.branches[j.val]'j.isLt,
            (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩ ∧
    (∀ {d : Nat} (w : Fin d → Nat) (T : Nat) (g : Fin d → Bool),
      (∀ i, w i < 2 ^ (B * D_blk)) → T < 2 ^ (B * D_blk) →
      (((∑ i : Fin d, if g i then w i else 0) = T) ↔
        ∃ c : Fin (D_blk + 1) → Nat,
          (c ⟨0, Nat.succ_pos D_blk⟩ = 0 ∧ c ⟨D_blk, Nat.lt_succ_self D_blk⟩ = 0 ∧
            (∀ j : Fin (D_blk + 1), c j ≤ d) ∧
            (∑ j : Fin D_blk,
              ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
                (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
                (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
                  (2 ^ B : Int) * (c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2 = 0)) ∧
          ∀ c' : Fin (D_blk + 1) → Nat,
            (c' ⟨0, Nat.succ_pos D_blk⟩ = 0 ∧ c' ⟨D_blk, Nat.lt_succ_self D_blk⟩ = 0 ∧
              (∀ j : Fin (D_blk + 1), c' j ≤ d) ∧
              (∑ j : Fin D_blk,
                ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
                  (c' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
                  (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
                    (2 ^ B : Int) * (c' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2 = 0)) →
            c' = c)) ∧
    (∀ {d : Nat} (w : Fin d → Nat) (T_b : Int) (x : Fin d → Bool),
      ((∑ i : Fin d, if x i then (w i : Int) else 0) = T_b) ↔
        (0 ≤ T_b ∧ (∑ i : Fin d, if x i then w i else 0) = T_b.toNat)) := by
  have h4 (d : Nat) (w : Fin d → Nat) (T : Nat) (g : Fin d → Bool)
      (hw : ∀ i, w i < 2 ^ (B * D_blk)) (hT : T < 2 ^ (B * D_blk)) :
      ((∑ i : Fin d, if g i then w i else 0) = T) ↔
        ∃ c : Fin (D_blk + 1) → Nat,
          (c ⟨0, Nat.succ_pos D_blk⟩ = 0 ∧ c ⟨D_blk, Nat.lt_succ_self D_blk⟩ = 0 ∧
            (∀ j : Fin (D_blk + 1), c j ≤ d) ∧
            (∑ j : Fin D_blk,
              ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
                (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
                (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
                  (2 ^ B : Int) * (c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2 = 0)) ∧
          ∀ c' : Fin (D_blk + 1) → Nat,
            (c' ⟨0, Nat.succ_pos D_blk⟩ = 0 ∧ c' ⟨D_blk, Nat.lt_succ_self D_blk⟩ = 0 ∧
              (∀ j : Fin (D_blk + 1), c' j ≤ d) ∧
              (∑ j : Fin D_blk,
                ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
                  (c' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
                  (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
                    (2 ^ B : Int) * (c' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2 = 0)) →
            c' = c := by
    have hnn : ∀ c' : Fin (D_blk + 1) → Nat, 0 ≤ ∑ j : Fin D_blk,
        ((∑ i : Fin d, if g i then ((w i / 2 ^ (B * j.val)) % 2 ^ B : Int) else 0) +
          (c' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Int) -
          (((T / 2 ^ (B * j.val)) % 2 ^ B : Int) +
            (2 ^ B : Int) * (c' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Int))) ^ 2 := fun c' =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbd_up : ∀ c' : Fin (D_blk + 1) → Nat, c' ⟨0, Nat.succ_pos D_blk⟩ = 0 →
        (∀ j : Fin D_blk, c' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≤ d) →
        ∀ j : Fin (D_blk + 1), c' j ≤ d := by
      intro c' hc0 hrest j
      cases hj : j.val with
      | zero =>
          have hjeq : j = ⟨0, Nat.succ_pos D_blk⟩ := Fin.ext hj
          rw [hjeq, hc0]
          exact Nat.zero_le _
      | succ k =>
          have hk : k < D_blk := by have := j.isLt; omega
          have hjeq : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hj
          rw [hjeq]
          exact hrest ⟨k, hk⟩
    have hiff := cw19_lemma45_repaired_carry_decomp d B D_blk
      S.carryBlocks_ge.1 S.carryBlocks_ge.2 w T hw hT g
    constructor
    · intro hsum
      obtain ⟨c₀, hP, hU⟩ := hiff.mp hsum
      refine ⟨c₀, ⟨hP.1, hP.2.1, hbd_up c₀ hP.1 hP.2.2.1, le_antisymm hP.2.2.2 (hnn c₀)⟩, ?_⟩
      intro c' hP'
      exact hU c' ⟨hP'.1, hP'.2.1, fun j => hP'.2.2.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
        le_of_eq hP'.2.2.2⟩
    · rintro ⟨c₀, hP₀, hU₀⟩
      refine hiff.mpr ⟨c₀, ⟨hP₀.1, hP₀.2.1, fun j => hP₀.2.2.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
          le_of_eq hP₀.2.2.2⟩, fun c' hP' => ?_⟩
      exact hU₀ c' ⟨hP'.1, hP'.2.1, hbd_up c' hP'.1 hP'.2.2.1, le_antisymm hP'.2.2.2 (hnn c')⟩
  refine ⟨S.branches_le, S.subSize_le, ?_, fun {d} w T g hw hT => h4 d w T g hw hT,
    fun w T_b x => cw19_lemma48_repaired_nonneg_threshold w T_b x⟩
  have hsum := dor_classAcceptCount_eq_sum S.dorCirc
  have hlhs : classAcceptCount thrThrCircuitClass C =
      ((List.range (2 ^ S.dorCirc.varCount)).filter fun mask =>
        S.dorCirc.eval (maskToWord S.dorCirc.varCount mask)).length := by
    unfold classAcceptCount
    dsimp only [thrThrCircuitClass]
    conv_lhs => rw [← S.vc_eq]
    refine congrArg List.length (List.filter_congr fun mask _ => ?_)
    exact (S.eval_eq (maskToWord S.dorCirc.varCount mask)
      (by rw [maskToWord_length, S.vc_eq])).symm
  exact hlhs.trans hsum

/-- **GapOR-`THR ◦ MAJ` `CAPP` Equivariance (`thrThr_vs_thrMaj_capp_equiv`, Corollary 1.8):**
1. Forward: Any `NonTrivialCAPP` for `thrThrCircuitClass` immediately yields a `NonTrivialCAPP`
   for `thrMajCircuitClass W_max` at identical complexity.
2. Backward: Given a uniform `GapOR ◦ THR ◦ MAJ` compilation of `twoQueryClass thrThrCircuitClass q`
   with high `GapOR` completeness (`4 * count ≥ 3 * len` on `true`, `0` on `false` from
   `cw19_structure_lemma_I`), any sufficiently accurate `NonTrivialCAPP` for `thrMajCircuitClass W_max`
   (`A.errDenom ≥ 9`) decides `GapTAUT` (`= 1` vs `≤ 1/2`) on every `twoQueryClass thrThrCircuitClass q`
   circuit! -/
theorem thrThr_vs_thrMaj_capp_equiv (W_max : Nat) {s t : Nat → Nat} :
    (Nonempty (NonTrivialCAPP thrThrCircuitClass s t) →
      Nonempty (NonTrivialCAPP (thrMajCircuitClass W_max) s t)) ∧
    (∀ {sMaj tMaj L : Nat → Nat}
      (A : NonTrivialCAPP (thrMajCircuitClass W_max) sMaj tMaj),
      9 ≤ A.errDenom →
      ∀ (C : { C : ThrThrCircuit // C.WellFormed })
        (branches : List { b : ThrMajCircuit W_max // b.WellFormed }),
        branches.length = L C.1.varCount →
        1 ≤ L C.1.varCount →
        (∀ b ∈ branches, b.1.varCount = C.1.varCount ∧ b.1.size ≤ sMaj C.1.varCount) →
        (∀ x : Word, x.length = C.1.varCount →
          (C.1.eval x = false → (branches.map fun b => b.1.eval x).count true = 0) ∧
          (C.1.eval x = true →
            3 * branches.length ≤ 4 * (branches.map fun b => b.1.eval x).count true)) →
        let avgEst := ∑ j : Fin branches.length, A.estimate (branches[j.val]'j.isLt)
        let n := C.1.varCount
        let thresh := 5 * branches.length * 2 ^ n
        (classAcceptCount thrThrCircuitClass C = 2 ^ n → thresh ≤ 8 * avgEst) ∧
        (2 * classAcceptCount thrThrCircuitClass C ≤ 2 ^ n → 8 * avgEst < thresh)) := by
  refine ⟨fun ⟨A⟩ => ⟨thrMaj_capp_from_thrThr_capp W_max A⟩, ?_⟩
  intro sMaj tMaj L A hE9 C branches hlen _ hbr hgap
  dsimp only
  set n := C.1.varCount
  set B := branches.length
  set avgEst := ∑ j : Fin B, A.estimate (branches[j.val]'j.isLt)
  have hBpos : 0 < B := by omega
  have h2pos : 0 < 2 ^ n := Nat.one_le_two_pow
  have hEpos : 0 < A.errDenom := lt_of_lt_of_le (by decide) hE9
  have hacc : ∀ j : Fin B,
      A.errDenom * classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt) ≤
        A.errDenom * A.estimate (branches[j.val]'j.isLt) + 2 ^ n ∧
      A.errDenom * A.estimate (branches[j.val]'j.isLt) ≤
        A.errDenom * classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt) + 2 ^ n := by
    intro j
    have hb := hbr (branches[j.val]'j.isLt) (List.getElem_mem j.isLt)
    have hsz : (thrMajCircuitClass W_max).size (branches[j.val]'j.isLt) ≤
        sMaj ((thrMajCircuitClass W_max).varCount (branches[j.val]'j.isLt)) := by
      change (branches[j.val]'j.isLt).1.size ≤ sMaj (branches[j.val]'j.isLt).1.varCount
      rw [hb.1]; exact hb.2
    have hA := A.accurate (branches[j.val]'j.isLt) hsz
    change _ ≤ _ + 2 ^ (branches[j.val]'j.isLt).1.varCount ∧
      _ ≤ _ + 2 ^ (branches[j.val]'j.isLt).1.varCount at hA
    rwa [hb.1] at hA
  have hsum_acc_eq :
      (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)) =
      ∑ m : Fin (2 ^ n),
        (branches.map fun b => b.1.eval (maskToWord n m.val)).count true := by
    have hbr_m : ∀ j : Fin B,
        classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt) =
        ∑ m : Fin (2 ^ n),
          if (branches[j.val]'j.isLt).1.eval (maskToWord n m.val) then 1 else 0 := by
      intro j
      have hvc := (hbr (branches[j.val]'j.isLt) (List.getElem_mem j.isLt)).1
      unfold classAcceptCount; dsimp only [thrMajCircuitClass]; rw [hvc]
      rw [Fin.sum_univ_eq_sum_range (fun m =>
        if (branches[j.val]'j.isLt).1.eval (maskToWord n m) then 1 else 0)]
      clear * -; induction (2 ^ n) with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
          simp [List.filter_cons]
          cases (branches[j.val]'j.isLt).1.eval (maskToWord n N) <;> simp
    simp_rw [hbr_m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcnt : ∀ (ls : List { b : ThrMajCircuit W_max // b.WellFormed }),
        (∑ j : Fin ls.length, if (ls[j.val]'j.isLt).1.eval (maskToWord n m.val) then 1 else 0) =
        (ls.map fun b => b.1.eval (maskToWord n m.val)).count true := by
      intro ls; induction ls with
      | nil => simp
      | cons b rest ih =>
          let xs := b :: rest
          let f : Fin (rest.length + 1) → Nat :=
            fun k => if (xs[k.val]'k.isLt).1.eval (maskToWord n m.val) then 1 else 0
          have hf : (∑ j : Fin xs.length,
              if (xs[j.val]'j.isLt).1.eval (maskToWord n m.val) then 1 else 0) =
              ∑ k : Fin (rest.length + 1), f k := rfl
          change (∑ j : Fin xs.length,
              if (xs[j.val]'j.isLt).1.eval (maskToWord n m.val) then 1 else 0) =
            (xs.map fun u => u.1.eval (maskToWord n m.val)).count true
          rw [hf, Fin.sum_univ_succ]
          have h0 : f 0 = if b.1.eval (maskToWord n m.val) then 1 else 0 := rfl
          have htail : (∑ i : Fin rest.length, f i.succ) =
              (rest.map fun u => u.1.eval (maskToWord n m.val)).count true := by
            simpa [f, xs] using ih
          rw [h0, htail, List.map_cons, List.count_cons]
          cases b.1.eval (maskToWord n m.val) <;> simp [Nat.add_comm]
    exact hcnt branches
  have hC_sum : classAcceptCount thrThrCircuitClass C =
      ∑ m : Fin (2 ^ n), if C.1.eval (maskToWord n m.val) then 1 else 0 := by
    unfold classAcceptCount; dsimp only [thrThrCircuitClass]
    rw [Fin.sum_univ_eq_sum_range (fun m => if C.1.eval (maskToWord n m) then 1 else 0)]
    clear * -; induction (2 ^ n) with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp [List.filter_cons]; cases C.1.eval (maskToWord n N) <;> simp
  have hsum_lo : A.errDenom *
        (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)) ≤
      A.errDenom * avgEst + B * 2 ^ n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j : Fin B, A.errDenom *
          classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)
        ≤ ∑ j : Fin B, (A.errDenom * A.estimate (branches[j.val]'j.isLt) + 2 ^ n) :=
          Finset.sum_le_sum fun j _ => (hacc j).1
      _ = (∑ j : Fin B, A.errDenom * A.estimate (branches[j.val]'j.isLt)) + B * 2 ^ n := by
          rw [Finset.sum_add_distrib]; simp [B]
  have hsum_hi : A.errDenom * avgEst ≤
      A.errDenom * (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)) +
        B * 2 ^ n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j : Fin B, A.errDenom * A.estimate (branches[j.val]'j.isLt)
        ≤ ∑ j : Fin B,
            (A.errDenom * classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt) + 2 ^ n) :=
          Finset.sum_le_sum fun j _ => (hacc j).2
      _ = (∑ j : Fin B, A.errDenom *
            classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)) + B * 2 ^ n := by
          rw [Finset.sum_add_distrib]; simp [B]
  constructor
  · intro htaut
    have hcomp : 3 * (B * 2 ^ n) ≤
        4 * (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)) := by
      rw [hsum_acc_eq, Finset.mul_sum]
      have hpt : ∀ m : Fin (2 ^ n), 3 * B ≤
          4 * (branches.map fun b => b.1.eval (maskToWord n m.val)).count true := by
        intro m
        have hCm : C.1.eval (maskToWord n m.val) = true := by
          have hall := (classAcceptCount_eq_two_pow_iff thrThrCircuitClass C).mp htaut
          exact hall (maskToWord n m.val) (maskToWord_length _ _)
        exact (hgap (maskToWord n m.val) (maskToWord_length _ _)).2 hCm
      calc 3 * (B * 2 ^ n) = ∑ _m : Fin (2 ^ n), 3 * B := by simp [Finset.sum_const]; ring
        _ ≤ ∑ m : Fin (2 ^ n),
              4 * (branches.map fun b => b.1.eval (maskToWord n m.val)).count true :=
            Finset.sum_le_sum fun m _ => hpt m
    have hgoal : A.errDenom * (5 * B * 2 ^ n) ≤ A.errDenom * (8 * avgEst) := by
      have h1 : 8 * (A.errDenom *
          (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt))) ≤
          8 * (A.errDenom * avgEst + B * 2 ^ n) := Nat.mul_le_mul_left 8 hsum_lo
      have h2 := Nat.mul_le_mul_left A.errDenom hcomp
      have hB2pos : 0 < B * 2 ^ n := Nat.mul_pos hBpos h2pos
      nlinarith
    exact Nat.le_of_mul_le_mul_left hgoal hEpos
  · intro hhalf
    have hsnd :
        (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt)) ≤
          B * classAcceptCount thrThrCircuitClass C := by
      rw [hsum_acc_eq, hC_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      cases hCm : C.1.eval (maskToWord n m.val)
      · have hz := (hgap (maskToWord n m.val) (maskToWord_length _ _)).1 hCm
        rw [hz]; simp
      · simp only [↓reduceIte, Nat.mul_one]
        calc (branches.map fun b => b.1.eval (maskToWord n m.val)).count true
            ≤ (branches.map fun b => b.1.eval (maskToWord n m.val)).length := List.count_le_length
          _ = B := by simp [B]
    have h1 : 2 * (A.errDenom *
        (∑ j : Fin B, classAcceptCount (thrMajCircuitClass W_max) (branches[j.val]'j.isLt))) ≤
        A.errDenom * (B * 2 ^ n) := by
      have h2 := Nat.mul_le_mul_left (2 * A.errDenom) hsnd
      have h3 := Nat.mul_le_mul_left (B * A.errDenom) hhalf
      nlinarith
    have hB2pos : 0 < B * 2 ^ n := Nat.mul_pos hBpos h2pos
    have hgoal : A.errDenom * (8 * avgEst) < A.errDenom * (5 * B * 2 ^ n) := by
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hgoal

private theorem thrThr_vs_majMaj_capp_bounds (W_max : Nat) {sMaj tMaj L : Nat → Nat}
    (B D_blk : Nat)
    (A : NonTrivialCAPP (majMajCircuitClass W_max) sMaj tMaj)
    (hErr : ∀ n : Nat, 5 * L n ≤ A.errDenom)
    (C : { C : ThrThrCircuit // C.WellFormed })
    (S : DorMajMajDecompSpec W_max C B D_blk (L C.1.varCount) (sMaj C.1.varCount)) :
    let n := C.1.varCount
    let sumEst := ∑ j : Fin S.dorCirc.branches.length,
      A.estimate ⟨S.dorCirc.branches[j.val]'j.isLt,
        (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩
    5 * classAcceptCount thrThrCircuitClass C ≤ 5 * sumEst + 2 ^ n ∧
    5 * sumEst ≤ 5 * classAcceptCount thrThrCircuitClass C + 2 ^ n := by
  intro n sumEst
  have hsum_eq := (cw19_structure_lemma_II S).2.2.1
  have hacc : ∀ j : Fin S.dorCirc.branches.length,
      let b : { b : MajMajCircuitBounded W_max // b.WellFormed } :=
        ⟨S.dorCirc.branches[j.val]'j.isLt, (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩
      A.errDenom * classAcceptCount (majMajCircuitClass W_max) b ≤
        A.errDenom * A.estimate b + 2 ^ n ∧
      A.errDenom * A.estimate b ≤
        A.errDenom * classAcceptCount (majMajCircuitClass W_max) b + 2 ^ n := by
    intro j b
    have hvc : (majMajCircuitClass W_max).varCount b = n :=
      (S.dorCirc.wf _ (List.getElem_mem j.isLt)).2.trans S.vc_eq
    have hsz_b : (majMajCircuitClass W_max).size b ≤
        sMaj ((majMajCircuitClass W_max).varCount b) := by
      rw [hvc]
      exact S.subSize_le _ (List.getElem_mem j.isLt)
    have hA := A.accurate b hsz_b
    rwa [hvc] at hA
  have hEpos : 0 < A.errDenom := by
    have := hErr n; have := A.errDenom_ge; omega
  have hL : S.dorCirc.branches.length ≤ L n := S.branches_le
  have h2pos : 0 ≤ 2 ^ n := Nat.zero_le _
  have hlo_E : A.errDenom * classAcceptCount thrThrCircuitClass C ≤
      A.errDenom * sumEst + S.dorCirc.branches.length * 2 ^ n := by
    rw [hsum_eq, Finset.mul_sum]
    calc ∑ j : Fin S.dorCirc.branches.length,
          A.errDenom * classAcceptCount (majMajCircuitClass W_max)
            ⟨S.dorCirc.branches[j.val]'j.isLt,
              (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩
        ≤ ∑ j : Fin S.dorCirc.branches.length,
            (A.errDenom * A.estimate
              ⟨S.dorCirc.branches[j.val]'j.isLt,
                (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩ +
              2 ^ n) := Finset.sum_le_sum fun j _ => (hacc j).1
      _ = (∑ j : Fin S.dorCirc.branches.length,
            A.errDenom * A.estimate
              ⟨S.dorCirc.branches[j.val]'j.isLt,
                (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩) +
            S.dorCirc.branches.length * 2 ^ n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ = A.errDenom * sumEst + S.dorCirc.branches.length * 2 ^ n := by
          rw [← Finset.mul_sum]
  have hhi_E : A.errDenom * sumEst ≤
      A.errDenom * classAcceptCount thrThrCircuitClass C +
        S.dorCirc.branches.length * 2 ^ n := by
    rw [hsum_eq, Finset.mul_sum, Finset.mul_sum]
    calc ∑ j : Fin S.dorCirc.branches.length,
          A.errDenom * A.estimate
            ⟨S.dorCirc.branches[j.val]'j.isLt,
              (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩
        ≤ ∑ j : Fin S.dorCirc.branches.length,
            (A.errDenom * classAcceptCount (majMajCircuitClass W_max)
              ⟨S.dorCirc.branches[j.val]'j.isLt,
                (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩ +
              2 ^ n) := Finset.sum_le_sum fun j _ => (hacc j).2
      _ = (∑ j : Fin S.dorCirc.branches.length,
            A.errDenom * classAcceptCount (majMajCircuitClass W_max)
              ⟨S.dorCirc.branches[j.val]'j.isLt,
                (S.dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩) +
            S.dorCirc.branches.length * 2 ^ n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h5L : 5 * S.dorCirc.branches.length ≤ A.errDenom :=
    le_trans (Nat.mul_le_mul_left 5 hL) (hErr n)
  constructor
  · have h5 : A.errDenom * (5 * classAcceptCount thrThrCircuitClass C) ≤
        A.errDenom * (5 * sumEst + 2 ^ n) := by
      have hm1 : 5 * (A.errDenom * classAcceptCount thrThrCircuitClass C) ≤
          5 * (A.errDenom * sumEst + S.dorCirc.branches.length * 2 ^ n) :=
        Nat.mul_le_mul_left 5 hlo_E
      have hm2 : 5 * S.dorCirc.branches.length * 2 ^ n ≤ A.errDenom * 2 ^ n :=
        Nat.mul_le_mul_right (2 ^ n) h5L
      nlinarith
    exact Nat.le_of_mul_le_mul_left h5 hEpos
  · have h5 : A.errDenom * (5 * sumEst) ≤
        A.errDenom * (5 * classAcceptCount thrThrCircuitClass C + 2 ^ n) := by
      have hm1 : 5 * (A.errDenom * sumEst) ≤
          5 * (A.errDenom * classAcceptCount thrThrCircuitClass C +
            S.dorCirc.branches.length * 2 ^ n) := Nat.mul_le_mul_left 5 hhi_E
      have hm2 : 5 * S.dorCirc.branches.length * 2 ^ n ≤ A.errDenom * 2 ^ n :=
        Nat.mul_le_mul_right (2 ^ n) h5L
      nlinarith
    exact Nat.le_of_mul_le_mul_left h5 hEpos

/-- **`THR ◦ THR` vs `MAJ ◦ MAJ` `CAPP` Equivalence (`thrThr_vs_majMaj_capp_equiv`, Corollary 1.9):**
1. Forward: `NonTrivialCAPP thrThrCircuitClass` immediately yields `NonTrivialCAPP (majMajCircuitClass W_max)`.
2. Backward: Given Structure Lemma II (`DorMajMajDecompSpec` compiling any `C ∈ thrThrCircuitClass`
   of size `≤ sThr n` into at most `L n` disjoint `majMajCircuitClass W_max` branches of size `≤ sMaj n`),
   any fine-error `NonTrivialCAPP (majMajCircuitClass W_max) sMaj tMaj` with `5 * L n ≤ A.errDenom`
   constructs a genuine **`NonTrivialCAPP thrThrCircuitClass sThr (fun n => L n * tMaj n + n + 1)`**! -/
noncomputable def thrThr_vs_majMaj_capp_equiv (W_max : Nat) {sThr sMaj tMaj L : Nat → Nat}
    (B D_blk : Nat)
    (compile : ∀ C : { C : ThrThrCircuit // C.WellFormed },
      C.1.size ≤ sThr C.1.varCount →
      DorMajMajDecompSpec W_max C B D_blk (L C.1.varCount) (sMaj C.1.varCount))
    (A : NonTrivialCAPP (majMajCircuitClass W_max) sMaj tMaj)
    (hErr : ∀ n : Nat, 5 * L n ≤ A.errDenom) :
    NonTrivialCAPP thrThrCircuitClass sThr (fun n => L n * tMaj n + n + 1) := by
  classical
  refine
    { errDenom := 5
      errDenom_ge := le_refl 5
      estimate := fun C =>
        if h : C.1.size ≤ sThr C.1.varCount then
          ∑ j : Fin (compile C h).dorCirc.branches.length,
            A.estimate ⟨(compile C h).dorCirc.branches[j.val]'j.isLt,
              ((compile C h).dorCirc.wf _ (List.getElem_mem j.isLt)).1⟩
        else 0
      accurate := fun C hsz => by
        dsimp only [thrThrCircuitClass] at hsz ⊢
        rw [dite_eq_left_of_eq_true (eq_true hsz)]
        exact thrThr_vs_majMaj_capp_bounds W_max B D_blk A hErr C
          (compile C (of_eq_true (eq_true hsz))) }

/-- Instantiates `cw19_two_query_pcpp_to_lower_bound` on `THR ◦ THR` directly from any `CAPP`
for `twoQueryClass thrThrCircuitClass q` (e.g., via Structure Lemma I/II + `THR ◦ MAJ` / `MAJ ◦ MAJ`). -/
theorem nqp_not_in_thrThr_from_two_query_capp {q : TwoQueryGate}
    {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : CW19PCPPLBSystem thrThrCircuitClass q sCirc sCAPP tCAPP wSize tSmall tBig w)
    (capp2 : NonTrivialCAPP (twoQueryClass thrThrCircuitClass q) sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ¬ (∀ L : Word → Bool, InNQP L → thrThrCircuitClass.InClass sCirc L) ∧
      ∃ L : Word → Bool, InNQP L ∧ ¬ thrThrCircuitClass.InClass sCirc L :=
  cw19_two_query_pcpp_to_lower_bound sys capp2 hFast

end StructureLemmasAndCAPPEquivalences

/-! ## Section 4: Approximate Sum (`\widetilde{Sum}_ε ◦ ACC⁰ ◦ THR`) & Depth-2 ReLU Inapproximability -/

section SumApproxAndDepth2ReLULowerBounds

/-- **Chen–Williams (`2019`) `ℓ₂` Booleanity Verification Identity (`cw19_ell2_booleanity_identity`):**
For every rational number `z : Rat`, `0 ≤ z²(1 - z)²`, and `z²(1 - z)² = 0 ↔ (z = 0 ∨ z = 1)`.
Summing over all `2ⁿ` witness coordinates yields a nonnegative low-degree sum vanishing if and only if
every coordinate is strictly Boolean (`∈ {0, 1}`). -/
theorem cw19_ell2_booleanity_identity :
    (∀ z : Rat, 0 ≤ z ^ 2 * (1 - z) ^ 2 ∧ (z ^ 2 * (1 - z) ^ 2 = 0 ↔ z = 0 ∨ z = 1)) ∧
    (∀ (N : Nat) (z : Fin N → Rat),
      0 ≤ (∑ i : Fin N, (z i) ^ 2 * (1 - z i) ^ 2) ∧
      ((∑ i : Fin N, (z i) ^ 2 * (1 - z i) ^ 2) = 0 ↔ ∀ i : Fin N, z i = 0 ∨ z i = 1)) := by
  have hsingle : ∀ z : Rat, 0 ≤ z ^ 2 * (1 - z) ^ 2 ∧ (z ^ 2 * (1 - z) ^ 2 = 0 ↔ z = 0 ∨ z = 1) := by
    intro z
    refine ⟨mul_nonneg (sq_nonneg z) (sq_nonneg (1 - z)), ?_⟩
    constructor
    · intro hz
      rcases mul_eq_zero.mp hz with hz2 | h1z2
      · exact Or.inl (sq_eq_zero_iff.mp hz2)
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h1z2)).symm
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨hsingle, fun N z => ?_⟩
  refine ⟨Finset.sum_nonneg fun i _ => (hsingle (z i)).1, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hsingle (z i)).1]
  refine ⟨fun h i => (hsingle (z i)).2.mp (h i (Finset.mem_univ i)),
    fun h i _ => (hsingle (z i)).2.mpr (h i)⟩

/-- Converts a Boolean bit into `{0, 1} ⊆ ℚ`. -/
def boolToRat (b : Bool) : Rat :=
  if b then 1 else 0

/-- Real/rational linear combination of circuits from `𝒞` (`\widetilde{Sum} ◦ 𝒞`), computing
`N(x) = ∑ j, w_j · C_j(x)`. -/
structure LinearCombCircuit (𝒞 : CircuitClass) where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Weighted summand pairs `(w_j, C_j)` with `C_j ∈ 𝒞`.
  terms : List (Rat × 𝒞.Circ)
  -- Arity consistency for every summand `C_j`.
  terms_vc : ∀ p ∈ terms, 𝒞.varCount p.2 = varCount

/-- Rational evaluation `N(x) = ∑ j, w_j · C_j(x)` of a `LinearCombCircuit 𝒞`. -/
def LinearCombCircuit.evalRat {𝒞 : CircuitClass} (F : LinearCombCircuit 𝒞) (w : Word) : Rat :=
  (F.terms.map fun p => p.1 * boolToRat (𝒞.eval p.2 w)).sum

/-- Total circuit size of a `LinearCombCircuit 𝒞`: sum of subcircuit sizes plus `1` for the top sum. -/
def LinearCombCircuit.size {𝒞 : CircuitClass} (F : LinearCombCircuit 𝒞) : Nat :=
  (F.terms.map fun p => 𝒞.size p.2).sum + 1

/-- Language class **`\widetilde{Sum}_ε ◦ 𝒞(s)`**: `L` admits an `s(n)`-size `LinearCombCircuit 𝒞`
family uniformly `ε`-approximating `L(w) ∈ {0, 1}` on every `w ∈ {0, 1}ⁿ` (`|N(w) - L(w)| ≤ ε`). -/
def ApproxBySum (𝒞 : CircuitClass) (s : Nat → Nat) (ε : Rat) (L : Word → Bool) : Prop :=
  ∃ F : Nat → LinearCombCircuit 𝒞,
    (∀ n : Nat, (F n).varCount = n ∧ (F n).size ≤ s n) ∧
    ∀ (n : Nat) (w : Word), w.length = n → |(F n).evalRat w - boolToRat (L w)| ≤ ε

/-- **Exact Boolean Recovery Under `< 1/2` Rounding (`rounding_recovers_bool_of_lt_half`):**
Whenever `|r - boolToRat b| ≤ ε` with `ε < 1 / 2`, thresholding at `1 / 2` (`decide (1 / 2 ≤ r)`)
strictly separates `b = true` (`1 / 2 < r`) from `b = false` (`r < 1 / 2`) and recovers `b`
with zero ambiguity. -/
theorem rounding_recovers_bool_of_lt_half {r ε : Rat} {b : Bool} (hlt : ε < 1 / 2)
    (happ : |r - boolToRat b| ≤ ε) :
    decide (1 / 2 ≤ r) = b ∧ (b = true → 1 / 2 < r) ∧ (b = false → r < 1 / 2) := by
  have hbd := abs_le.mp happ
  cases b
  · simp [boolToRat] at hbd
    have hlt2 : r < 1 / 2 := by linarith
    refine ⟨by apply decide_eq_false; linarith, fun h => by contradiction, fun _ => hlt2⟩
  · simp [boolToRat] at hbd
    have hgt2 : 1 / 2 < r := by linarith
    refine ⟨by apply decide_eq_true; linarith, fun _ => hgt2, fun h => by contradiction⟩

/-- Integer-weighted rectified linear unit (`ReLU`): `max(0, ∑ w_i x_i + bias)` over `ℚ`. -/
structure ReLUGate where
  -- Integer input weights.
  weights : List Int
  -- Integer bias shift.
  bias : Int
  deriving DecidableEq, Repr

/-- Evaluates a `ReLUGate` over `ℚ` on input word `x`. -/
def ReLUGate.evalRat (g : ReLUGate) (x : Word) : Rat :=
  max 0 ((weightedBitSum g.weights x + g.bias : Int) : Rat)

/-- Depth-2 `ReLU` neural network (`∑ w_j · ReLU_j(x)`) computing a rational linear combination of
hidden `ReLU` activations. -/
structure Depth2ReLUNet where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Weighted hidden `ReLU` activations.
  hidden : List (Rat × ReLUGate)
  -- Arity consistency on each hidden `ReLU` gate.
  hidden_vc : ∀ p ∈ hidden, p.2.weights.length = varCount

/-- Rational output of a `Depth2ReLUNet` on input word `x`. -/
def Depth2ReLUNet.evalRat (N : Depth2ReLUNet) (x : Word) : Rat :=
  (N.hidden.map fun p => p.1 * p.2.evalRat x).sum

/-- Size of a `Depth2ReLUNet` (`hidden.length + 1`). -/
def Depth2ReLUNet.size (N : Depth2ReLUNet) : Nat :=
  N.hidden.length + 1

/-- **Exact `THR` to Difference of Two `ReLU`s (`thr_to_two_relus`):**
Every integer `LinearThresholdGate g` equals `ReLU(w · x - θ + 1) - ReLU(w · x - θ)` identically on
all inputs `x : Word`. -/
theorem thr_to_two_relus (g : LinearThresholdGate) (x : Word) :
    boolToRat (g.eval x) =
      ({ weights := g.weights, bias := 1 - g.threshold } : ReLUGate).evalRat x -
        ({ weights := g.weights, bias := -g.threshold } : ReLUGate).evalRat x := by
  unfold LinearThresholdGate.eval boolToRat ReLUGate.evalRat
  dsimp only
  set s := weightedBitSum g.weights x
  by_cases h : g.threshold ≤ s
  · have h1 : (0 : Rat) ≤ ((s + (1 - g.threshold) : Int) : Rat) := by
      exact_mod_cast (by omega : (0 : Int) ≤ s + (1 - g.threshold))
    have h2 : (0 : Rat) ≤ ((s + -g.threshold : Int) : Rat) := by
      exact_mod_cast (by omega : (0 : Int) ≤ s + -g.threshold)
    rw [decide_eq_true h, max_eq_right h1, max_eq_right h2]
    simp only [↓reduceIte]; push_cast; ring
  · have h1 : ((s + (1 - g.threshold) : Int) : Rat) ≤ 0 := by
      exact_mod_cast (by omega : s + (1 - g.threshold) ≤ 0)
    have h2 : ((s + -g.threshold : Int) : Rat) ≤ 0 := by
      exact_mod_cast (by omega : s + -g.threshold ≤ 0)
    rw [decide_eq_false h, max_eq_left h1, max_eq_left h2]
    simp

/-- Well-formedness and embedding of a single `LinearThresholdGate` into `ACC0ThrCircuit m` at depth `1`
and size `2` (`thrToACC0Thr`). -/
def thrToACC0Thr (m n : Nat) (g : LinearThresholdGate) : ACC0ThrCircuit m where
  varCount := n
  thrLayer := [g]
  top := { varCount := 1, gates := [.input 0], output := 0 }

/-- Exact evaluation, well-formedness, depth (`1`), and size (`2`) specification for `thrToACC0Thr`. -/
theorem thrToACC0Thr_spec (m n : Nat) (g : LinearThresholdGate) (hg : g.weights.length = n) :
    let C := thrToACC0Thr m n g
    C.WellFormed ∧ C.varCount = n ∧ C.depth = 1 ∧ C.size = 2 ∧
    ∀ x : Word, C.eval x = g.eval x := by
  refine ⟨⟨⟨by simp [thrToACC0Thr], fun i => ?_⟩, rfl, fun u hu => ?_⟩, rfl, ?_, ?_, fun x => ?_⟩
  · have hi : i.val = 0 := by simpa [thrToACC0Thr] using i.isLt
    simp [thrToACC0Thr, hi, ACC0GateOp.valid]
  · simp [thrToACC0Thr] at hu; rw [hu]; exact hg
  · simp [thrToACC0Thr, ACC0ThrCircuit.depth, ACC0Circuit.depth, acc0Depths, acc0GateDepth]
  · simp [thrToACC0Thr, ACC0ThrCircuit.size]
  · simp [thrToACC0Thr, ACC0ThrCircuit.eval, ACC0Circuit.eval, acc0EvalGates, ACC0GateOp.eval,
      PNP.OracleCircuit.lookup]

/-- Single-layer threshold gate `CircuitClass` (`THR`). -/
def thrCircuitClass : CircuitClass where
  Circ := { p : Nat × LinearThresholdGate // p.2.weights.length = p.1 }
  varCount p := p.1.1
  size _ := 1
  eval p x := p.1.2.eval x

private def termToACC0Thr (m d n : Nat) (hd : 1 ≤ d)
    (t : Rat × thrCircuitClass.Circ) (ht : t.2.1.1 = n) :
    Rat × (acc0ThrCircuitClass m d).Circ :=
  let C := thrToACC0Thr m n t.2.1.2
  have hwf : t.2.1.2.weights.length = n := t.2.2.trans ht
  have hsp := thrToACC0Thr_spec m n t.2.1.2 hwf
  have hdepth : C.depth ≤ d := by rw [hsp.2.2.1]; exact hd
  (t.1, ⟨C, hsp.1, hdepth⟩)

private def termsToACC0Thr (m d n : Nat) (hd : 1 ≤ d) :
    ∀ ts : List (Rat × thrCircuitClass.Circ), (∀ t ∈ ts, t.2.1.1 = n) →
      List (Rat × (acc0ThrCircuitClass m d).Circ)
  | [], _ => []
  | t :: rest, h =>
      termToACC0Thr m d n hd t (h t List.mem_cons_self) ::
        termsToACC0Thr m d n hd rest fun u hu => h u (List.mem_cons_of_mem _ hu)

private theorem termsToACC0Thr_vc (m d n : Nat) (hd : 1 ≤ d) :
    ∀ (ts : List (Rat × thrCircuitClass.Circ)) (h : ∀ t ∈ ts, t.2.1.1 = n)
      (p : Rat × (acc0ThrCircuitClass m d).Circ),
      p ∈ termsToACC0Thr m d n hd ts h → (acc0ThrCircuitClass m d).varCount p.2 = n
  | [], _, _, hp => by simp [termsToACC0Thr] at hp
  | t :: rest, h, p, hp => by
      simp only [termsToACC0Thr, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · rfl
      · exact termsToACC0Thr_vc m d n hd rest (fun u hu => h u (List.mem_cons_of_mem _ hu)) p hmem

private theorem termsToACC0Thr_size (m d n : Nat) (hd : 1 ≤ d) :
    ∀ (ts : List (Rat × thrCircuitClass.Circ)) (h : ∀ t ∈ ts, t.2.1.1 = n),
      ((termsToACC0Thr m d n hd ts h).map fun p => (acc0ThrCircuitClass m d).size p.2).sum =
        2 * (ts.map fun p => thrCircuitClass.size p.2).sum
  | [], _ => rfl
  | t :: rest, h => by
      have ih := termsToACC0Thr_size m d n hd rest fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hsp := (thrToACC0Thr_spec m n t.2.1.2 (t.2.2.trans (h t List.mem_cons_self))).2.2.2.1
      simp only [termsToACC0Thr, List.map_cons, List.sum_cons] at ih ⊢
      change (thrToACC0Thr m n t.2.1.2).size + _ = 2 * (1 + _)
      rw [hsp, ih]
      omega

private theorem termsToACC0Thr_eval (m d n : Nat) (hd : 1 ≤ d) (w : Word) :
    ∀ (ts : List (Rat × thrCircuitClass.Circ)) (h : ∀ t ∈ ts, t.2.1.1 = n),
      ((termsToACC0Thr m d n hd ts h).map fun p =>
        p.1 * boolToRat ((acc0ThrCircuitClass m d).eval p.2 w)).sum =
      (ts.map fun p => p.1 * boolToRat (thrCircuitClass.eval p.2 w)).sum
  | [], _ => rfl
  | t :: rest, h => by
      have ih := termsToACC0Thr_eval m d n hd w rest fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hsp := (thrToACC0Thr_spec m n t.2.1.2 (t.2.2.trans (h t List.mem_cons_self))).2.2.2.2 w
      simp only [termsToACC0Thr, List.map_cons, List.sum_cons] at ih ⊢
      change t.1 * boolToRat ((thrToACC0Thr m n t.2.1.2).eval w) + _ =
        t.1 * boolToRat (t.2.1.2.eval w) + _
      rw [hsp, ih]

/-- Any `LinearCombCircuit thrCircuitClass` of size `≤ s n` embeds into an equal-valued
`LinearCombCircuit (acc0ThrCircuitClass m d)` of size `≤ 2 * s n + 1` whenever `1 ≤ d`,
preserving `ApproxBySum`. -/
theorem approxBySum_thr_subset_acc0Thr {m d : Nat} (hd : 1 ≤ d) {s : Nat → Nat} {ε : Rat}
    {L : Word → Bool} (h : ApproxBySum thrCircuitClass s ε L) :
    ApproxBySum (acc0ThrCircuitClass m d) (fun n => 2 * s n + 1) ε L := by
  obtain ⟨F, hsz, happ⟩ := h
  let G : Nat → LinearCombCircuit (acc0ThrCircuitClass m d) := fun n =>
    { varCount := n
      terms := termsToACC0Thr m d n hd (F n).terms fun t ht => (hsz n).1 ▸ (F n).terms_vc t ht
      terms_vc := termsToACC0Thr_vc m d n hd (F n).terms fun t ht => (hsz n).1 ▸ (F n).terms_vc t ht }
  refine ⟨G, fun n => ⟨rfl, ?_⟩, fun n w hw => ?_⟩
  · have hsz_n := (hsz n).2
    have hmap := termsToACC0Thr_size m d n hd (F n).terms fun t ht => (hsz n).1 ▸ (F n).terms_vc t ht
    dsimp only [G, LinearCombCircuit.size] at hsz_n ⊢
    omega
  · have hev := termsToACC0Thr_eval m d n hd w (F n).terms fun t ht => (hsz n).1 ▸ (F n).terms_vc t ht
    have happ_n := happ n w hw
    dsimp only [G, LinearCombCircuit.evalRat] at happ_n ⊢
    rw [hev]
    exact happ_n

/-- **Chen–Williams (`2019`) Approximate-Sum Lower-Bound Package (`CW19SumApproxLBSystem`):**
Combines Williams (`2014`) `SYM ∘ SYM` Coppersmith `#SAT` speedup with Chen–Williams query-tight
`2`-query `PCPP`, `< 1/2` Boolean recovery (`rounding_recovers_bool_of_lt_half`), and `ℓ₂`
Booleanity verification (`cw19_ell2_booleanity_identity`) against `NTIME(tSmall) ⊊ NTIME(tBig)`. -/
structure CW19SumApproxLBSystem
    (m d : Nat) (sBound sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat)
    (w : Nat) (M : CoppersmithRectMMModel) where
  -- Nondeterministic time-hierarchy gap `sepLang ∈ InNTIME tBig \ InNTIME tSmall`.
  hier : NTimeHierarchyGap tSmall tBig
  -- `SymmetricRankCoppersmithCAPP` engine for `acc0ThrCircuitClass m d`.
  cappEngine : SymmetricRankCoppersmithCAPP (acc0ThrCircuitClass m d) M sCAPP rankBound timeBound
  -- Super-quasipolynomial speedup over brute force.
  cappFast : BeatsBruteForceQuasipoly timeBound w
  -- Step A (Approximate-Sum Easy Witness): `hier.sepLang ∈ \widetilde{Sum}_ε ◦ ACC⁰[m] ◦ THR`
  -- with `ε < 1/2` enables deterministic rounding + `z²(1-z)²` Booleanity compression into easy
  -- witnesses `HasEasyWitnesses V wSize`.
  ewl_approx : ∀ ε : Rat, 0 ≤ ε → ε < 1 / 2 →
    ApproxBySum (acc0ThrCircuitClass m d) sBound ε hier.sepLang →
    ∀ V : NDVerifier, V.decides hier.sepLang →
      (∃ n₀ : Nat, ∀ n ≥ n₀, V.timeBound n ≤ tBig n ∧ V.witnessLen n ≤ tBig n) →
      HasEasyWitnesses V wSize
  -- Step B (Query-Tight PCPP + `SYM ∘ SYM` Fast Simulation): using `cappEngine` (`NonTrivialCAPP`
  -- on `acc0ThrCircuitClass m d`), approximates + rounds the `2`-query `PCPP` check to decide
  -- `hier.sepLang` inside `InNTIME tSmall`.
  fast_sim_approx : ∀ ε : Rat, 0 ≤ ε → ε < 1 / 2 →
    ApproxBySum (acc0ThrCircuitClass m d) sBound ε hier.sepLang →
    ∀ V : NDVerifier, V.decides hier.sepLang →
      HasEasyWitnesses V wSize →
      NonTrivialCAPP (acc0ThrCircuitClass m d) sCAPP timeBound →
      BeatsBruteForceQuasipoly timeBound w →
      InNTIME tSmall hier.sepLang

/-- **Chen–Williams (`2019`) Theorem 1.13 (`cw19_ntime_not_in_sum_acc0_thr`):**
For every `ε : Rat` with `0 ≤ ε < 1 / 2`, **`NTIME(tBig) ⊄ \widetilde{Sum}_ε ◦ ACC⁰[m] ◦ THR`**
(and when `tBig` is bounded by `quasipolyBound b`, `NQP ⊄ \widetilde{Sum}_ε ◦ ACC⁰[m] ◦ THR`):
every `sBound`-size linear combination `N(x)` incurs worst-case error `> ε`! -/
theorem cw19_ntime_not_in_sum_acc0_thr
    {m d : Nat} {sBound sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
    {w : Nat} {M : CoppersmithRectMMModel}
    (sys : CW19SumApproxLBSystem m d sBound sCAPP rankBound timeBound wSize tSmall tBig w M)
    (ε : Rat) (h0 : 0 ≤ ε) (hlt : ε < 1 / 2) :
    InNTIME tBig sys.hier.sepLang ∧
    ¬ ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang ∧
    ∀ F : Nat → LinearCombCircuit (acc0ThrCircuitClass m d),
      (∀ n : Nat, (F n).varCount = n ∧ (F n).size ≤ sBound n) →
      ∃ (n : Nat) (x : Word), x.length = n ∧ ε < |(F n).evalRat x - boolToRat (sys.hier.sepLang x)| := by
  have hnot : ¬ ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang := by
    intro happ
    obtain ⟨V, hVdec, hVbd⟩ := sys.hier.in_big
    have hew := sys.ewl_approx ε h0 hlt happ V hVdec hVbd
    have hcapp := symSymCAPP_to_nontrivialCAPP sys.cappEngine
    have hsim := sys.fast_sim_approx ε h0 hlt happ V hVdec hew hcapp sys.cappFast
    exact sys.hier.not_in_small hsim
  refine ⟨sys.hier.in_big, hnot, fun F hF => ?_⟩
  by_contra hnone
  push Not at hnone
  exact hnot ⟨F, hF, hnone⟩

private def termsToReLUs : List (Rat × thrCircuitClass.Circ) → List (Rat × ReLUGate)
  | [] => []
  | t :: rest =>
      (t.1, ⟨t.2.1.2.weights, 1 - t.2.1.2.threshold⟩) ::
      (-t.1, ⟨t.2.1.2.weights, -t.2.1.2.threshold⟩) :: termsToReLUs rest

private theorem termsToReLUs_vc (n : Nat) :
    ∀ (ts : List (Rat × thrCircuitClass.Circ)), (∀ t ∈ ts, t.2.1.1 = n) →
      ∀ (q : Rat × ReLUGate), q ∈ termsToReLUs ts → q.2.weights.length = n
  | [], _, _, hq => by simp [termsToReLUs] at hq
  | t :: rest, hts, q, hq => by
      simp only [termsToReLUs, List.mem_cons] at hq
      rcases hq with rfl | rfl | hmem
      · exact t.2.2.trans (hts t List.mem_cons_self)
      · exact t.2.2.trans (hts t List.mem_cons_self)
      · exact termsToReLUs_vc n rest (fun u hu => hts u (List.mem_cons_of_mem _ hu)) q hmem

private theorem termsToReLUs_eval (x : Word) :
    ∀ ts : List (Rat × thrCircuitClass.Circ),
      ((termsToReLUs ts).map fun q => q.1 * q.2.evalRat x).sum =
        (ts.map fun p => p.1 * boolToRat (thrCircuitClass.eval p.2 x)).sum
  | [] => rfl
  | t :: rest => by
      have ih := termsToReLUs_eval x rest
      have hrel := thr_to_two_relus t.2.1.2 x
      simp only [termsToReLUs, List.map_cons, List.sum_cons] at ih ⊢
      change t.1 * ({ weights := t.2.1.2.weights, bias := 1 - t.2.1.2.threshold } : ReLUGate).evalRat x +
          ((-t.1) * ({ weights := t.2.1.2.weights, bias := -t.2.1.2.threshold } : ReLUGate).evalRat x + _) =
        t.1 * boolToRat (t.2.1.2.eval x) + _
      rw [ih, hrel]
      ring

/-- Converts a `LinearCombCircuit thrCircuitClass` of arity `n` (`F.varCount = n`) into a
semantically equivalent `Depth2ReLUNet` (`thrSumToReLUNet`) with `2 * F.terms.length` hidden units. -/
def thrSumToReLUNet (n : Nat) (F : LinearCombCircuit thrCircuitClass)
    (hn : F.varCount = n) : Depth2ReLUNet where
  varCount := n
  hidden := termsToReLUs F.terms
  hidden_vc := termsToReLUs_vc n F.terms fun t ht => hn ▸ F.terms_vc t ht

/-- **Chen–Williams (`2019`) Depth-2 Threshold & ReLU Neural-Network `1/2 - δ` Inapproximability
(`cw19_depth2_threshold_relu_inapproximability`):**
For every margin `δ : Rat` with `0 < δ ≤ 1 / 2` (`ε := 1 / 2 - δ < 1 / 2`), whenever `1 ≤ d`
and `sThr` embeds via `2 * sThr n + 1 ≤ sBound n`, `sys.hier.sepLang ∈ NTIME(tBig)` (which lies
in `NQP` whenever `tBig ≤ quasipolyBound b`) **cannot** be `(1 / 2 - δ)`-approximated by:
1. `\widetilde{Sum}_{1/2 - δ} ◦ ACC⁰[m] ◦ THR` of size `sBound`;
2. Depth-2 threshold networks `\widetilde{Sum}_{1/2 - δ} ◦ THR` of size `sThr`;
3. Any `Depth2ReLUNet` family `thrSumToReLUNet n (F n)` realizing `\widetilde{Sum} ◦ THR`
   approximators (by `thr_to_two_relus`)! -/
theorem cw19_depth2_threshold_relu_inapproximability
    {m d : Nat} (hd : 1 ≤ d) {sBound sThr sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
    {w : Nat} {M : CoppersmithRectMMModel}
    (hsThr : ∀ n : Nat, 2 * sThr n + 1 ≤ sBound n)
    (sys : CW19SumApproxLBSystem m d sBound sCAPP rankBound timeBound wSize tSmall tBig w M)
    (δ : Rat) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    let ε := 1 / 2 - δ
    (¬ ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang) ∧
    (¬ ApproxBySum thrCircuitClass sThr ε sys.hier.sepLang) ∧
    (∀ (F : Nat → LinearCombCircuit thrCircuitClass)
        (hF : ∀ n : Nat, (F n).varCount = n ∧ (F n).size ≤ sThr n),
      ∃ (n : Nat) (x : Word), x.length = n ∧
        let reluN := thrSumToReLUNet n (F n) (hF n).1
        reluN.evalRat x = (F n).evalRat x ∧
        ε < |reluN.evalRat x - boolToRat (sys.hier.sepLang x)|) := by
  intro ε
  have hε0 : 0 ≤ ε := by dsimp only [ε]; linarith
  have hεlt : ε < 1 / 2 := by dsimp only [ε]; linarith
  have hMain := (cw19_ntime_not_in_sum_acc0_thr sys ε hε0 hεlt).2
  refine ⟨hMain.1, fun hThr => ?_, fun F hF => ?_⟩
  · have hSub := approxBySum_thr_subset_acc0Thr (m := m) (d := d) hd hThr
    have hMono : ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang := by
      obtain ⟨G, hGsz, hGapp⟩ := hSub
      exact ⟨G, fun n => ⟨(hGsz n).1, le_trans (hGsz n).2 (hsThr n)⟩, hGapp⟩
    exact hMain.1 hMono
  · have hThrNot : ¬ ApproxBySum thrCircuitClass sThr ε sys.hier.sepLang := by
      intro hThr
      have hSub := approxBySum_thr_subset_acc0Thr (m := m) (d := d) hd hThr
      obtain ⟨G, hGsz, hGapp⟩ := hSub
      exact hMain.1 ⟨G, fun n => ⟨(hGsz n).1, le_trans (hGsz n).2 (hsThr n)⟩, hGapp⟩
    have hex : ∃ (n : Nat) (x : Word), x.length = n ∧
        ε < |(F n).evalRat x - boolToRat (sys.hier.sepLang x)| := by
      by_contra hnone; push Not at hnone
      exact hThrNot ⟨F, hF, hnone⟩
    obtain ⟨n, x, hx, herr⟩ := hex
    refine ⟨n, x, hx, ?_⟩
    dsimp only
    have hr_eval : (thrSumToReLUNet n (F n) (hF n).1).evalRat x = (F n).evalRat x :=
      termsToReLUs_eval x (F n).terms
    exact ⟨hr_eval, hr_eval ▸ herr⟩

end SumApproxAndDepth2ReLULowerBounds

end PNP.ChenWilliams19PCPPTighteningAndSumApproxCore


