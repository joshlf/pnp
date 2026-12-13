/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNPW17UniversalRelationSketchCore
import PNP.KNPW17OneWayUnivRelLBCore
import PNP.KNPW17StreamingDuplicateSamplerTheorem
import PNP.UniversalRelationKRWLowerBound
import PNP.RandomizedQueryAndCommCore
import PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
import PNP.AlgebrizationBarrier
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis

/-!
# KNPW17 One-Way Universal Relation & Streaming Lower Bounds Atlas

This capstone atlas unifies the three-module formalization of Kapralov, Nelson, Pachocki, Wang,
Woodruff, and Yahyazadeh (*"Optimal Lower Bounds for Universal Relation, and for Samplers and
Finding Duplicates in Streams"*, *FOCS 2017*, `doi:10.1109/FOCS.2017.50`,
`https://arxiv.org/abs/1704.00633`, scoped strictly to `Proof 1`, `§§3.1–3.2`, `Claims 1–3`,
and `Appendix A.1–A.2`, excluding the `[JST11]` `0 < p < 2` `\ell_p`-sampler upper bound and
`[JST11]` `Lemma 8` `§4.2`) with live `PNP` complexity-theoretic pillars:

1. **Concrete `decide` Witnesses & Refutations (`Section 1`):**
   - Certifies the exact `[KNPW17-E1]` binary-entropy counterexample inequalities
     (`2 ^ 31 < 15 ^ 8` and `183 < 256`), the `[KNPW17-E2]` small-`K` refutation arithmetic
     (`K = 1, 2`), the `[KNPW17-E7]` `n = 3` duplicate-padding counterexample `[0, 1, 2, 2]`, and
     an explicit `F_3` sparse linear sketch recovery test via `recoverKSparse` (`Corollary 4`).
2. **Unified `KNPW17OneWayStreamingPackage` & Live `PNP` Communication Bridges (`Section 2`):**
   - Bundles `Lemma 9`, `Corollary 4`, `Appendix A.1` `O(min{n, t log₂²(n/t)})` upper bound,
     repaired `Lemma 1` (`[KNPW17-E1]`), `Lemma 2` (arbitrary drop cap `D`), exact `(encTrace,
     decTrace)` `Lemma 3`, `Lemma 4` (binomial saving + mutual information `≤ 6K`), repaired
     `Lemma 5` (`K ≥ 3` + `K = 1, 2` refutations, `[KNPW17-E2]`), `Lemma 6`, repaired `Theorem 2`
     (`1 / 2048` over uniform/arbitrary seeds via `1 / 9`, `[KNPW17-E3]`), repaired `Theorem 3`
     (`(1 / 200)(1 - δ) k log₂²(n/k)`, `[KNPW17-E4]`), `Claims 1–3` (`FindDuplicate(n)`,
     `support-finding_k`, `ℓ_p`-sampling`_k`), and `Main Theorem 1` (`Θ(min{n, t log₂²(n/t)})`).
   - Bridges directly to `AlgebrizationBarrier.isPrimeModulus_3`,
     `UniversalRelationKRWLowerBound` (`SolvesUnivRelProm` and `U_m ⋄ U_n`),
     `RandomizedQueryAndCommCore` (Yao's minimax equivalences), and
     `BooleanHiddenHypermatchingAndMaxCutLBCore` (`RandOnePassStreamAlgo`, `BHH_t`, `KKS '15`).
3. **Clocked `Type 0` `BinaryMachine` Sketch Decoder & Peano-Free Barriers (`Section 3`):**
   - Constructs the universal clocked `Type 0` bounded-search linear-sketch decoder
     `knpw17SketchSearchRaw`, proves it lies in `BMPolyTimeFn2` and `CorePolyTimeFn` via
     `bmPolyTimeFn_listSearch` and `bmPolyTimeFn_evalBMCodeBounded`, certifies physical Mathlib
     `Turing.TM0.step` transitions + exact `F_3` sparse recovery (`knpw17SketchSearchRaw_recover`),
     and unites the Peano-free `BinaryMachine` Heyting lattice, choice-free separations, and
     `7`-way `¬InP satWord` equivalence (`GrandBarrierSynthesis`).
4. **Isolated `Peano`-Consistent Capstone (`Section 4`):**
   - Places `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively on the
     final synthesis theorem `knpw17_grand_barrier_and_escape_capstone`.

## Honest Scope Notes

- **Repaired textbook bounds (`[KNPW17-E1..E7]`):** Every subtle gap identified during audit of the
  paper proof is explicitly handled and paired with finite counterexamples where the unguarded
  statement fails (`Lemma 1` `H_2(δ) → 1`, `Lemma 5` `K ≥ 3`, `Theorem 2` `1 / 9` safe factor,
  `Theorem 3` unconditional `G_r`, `Alg 10` `j ≥ j*` + `P(¬E ∨ ¬F)`, arbitrary `Out : Type`, and
  distinct padding in `Claim 1`). Note `Theorem 2` resides in `Section 1` of
  `PNP.KNPW17StreamingDuplicateSamplerTheorem` (`[KNPW17-LOC]`), imported above.
- **Excluded items:** `[JST11]` `0 < p < 2` `\ell_p`-sampler upper bound and `[JST11]`
  `Lemma 8` (`§4.2`) are outside this formalization's scope.
-/

set_option autoImplicit false

namespace PNP.KNPW17OneWayStreamingAtlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment Formula)
open PNP.KNPW17UniversalRelationSketchCore
open PNP.KNPW17OneWayUnivRelLBCore
open PNP.KNPW17StreamingDuplicateSamplerTheorem
open PNP.AlgebrizationBarrier (IsPrimeModulus isPrimeModulus_3)
open PNP.HeytingRefutationLattice (Word pairWord fstWord sndWord encodeWordList listSearchRaw
  listSearchRaw_spec fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn BMPolyTimeFn2 BMPolyTimeBoolFn2 CorePolyTimeFn
  evalBMCodeBounded evalBMCodeBounded_eq evalTransducer_actual_transitions encBMProg
  corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_id bmPolyTimeFn_fst bmPolyTimeFn_snd
  bmPolyTimeFn_comp bmPolyTimeFn_pair bmPolyTimeFn_eq bmPolyTimeFn_listSearch
  bmPolyTimeFn_evalBMCodeBounded bm_heyting_search_lattice_synthesis)
open PNP.MNSW98RoundEliminationCore (IsDist unifDist entropy)
open PNP.ST13DiscreteGridIsoperimetricCore (pairMargA pairMargB condEntropyPair)
open PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem (binaryEntropy)

/-! ## Section 1: Constructive `decide` Witnesses & Refutations -/

/-- Exact integer arithmetic (`2 ^ 31 < 15 ^ 8 ∧ 183 < 256`) backing `[KNPW17-E1]`, the
`16`-element counterexample refuting the printed `H_2(δ)` numerator in `Lemma 1`. -/
theorem knpw17_decide_e1_arithmetic : 2 ^ 31 < 15 ^ 8 ∧ 183 < 256 := by
  decide

/-- Exact integer arithmetic refuting `Lemma 5` (`≤ 2 ^ K`) at `K = 1` (`8 / 3 > 2`) and `K = 2`
(`(9 / 8) / √2 > 3 / 4`, i.e., `2 * (3 * 8) ^ 2 < (4 * 9) ^ 2`), establishing necessity of
`K ≥ 3` in `[KNPW17-E2]`. -/
theorem knpw17_decide_e2_small_k_natural :
    3 * 2 ^ 1 < 8 ∧ 2 * (3 * 8) ^ 2 < (4 * 9) ^ 2 := by
  decide

/-- Concrete `2 × 2` full-rank linear sketch over `F_3` (`q = 3`) for `Corollary 4` unit testing. -/
def unitF3SketchMat : Fin 2 → Fin 2 → ZMod 3 :=
  fun r j => if r.1 = j.1 then 1 else 0

/-- Concrete `1`-sparse target vector `(2, 0)` over `F_3`. -/
def unitF3SparseVec : Fin 2 → ZMod 3 :=
  fun i => if i.1 = 0 then 2 else 0

/-- Constructive `decide` verification of `recoverKSparse` (`Corollary 4`) over `F_3` on
`unitF3SketchMat` and `unitF3SparseVec`. -/
theorem knpw17_decide_f3_recoverKSparse_unit :
    isKSparseBool 1 unitF3SparseVec = true ∧
    zmodMatVecMul unitF3SketchMat unitF3SparseVec 0 = 2 ∧
    zmodMatVecMul unitF3SketchMat unitF3SparseVec 1 = 0 ∧
    recoverKSparse (by decide : 1 ≤ 3) unitF3SketchMat 1
      (zmodMatVecMul unitF3SketchMat unitF3SparseVec) 0 = 2 ∧
    recoverKSparse (by decide : 1 ≤ 3) unitF3SketchMat 1
      (zmodMatVecMul unitF3SketchMat unitF3SparseVec) 1 = 0 := by
  decide

/-- Kernel-checked `[KNPW17-E1, E2, E7]` & `Corollary 4` combined diagnostic bundle. -/
theorem knpw17_e1_e2_e7_and_f3_unit_bundle :
    (2 ^ 31 < 15 ^ 8 ∧ 183 < 256) ∧
    (3 * 2 ^ 1 < 8 ∧ 2 * (3 * 8) ^ 2 < (4 * 9) ^ 2) ∧
    (let p : Fin 16 × Fin 16 → ℝ := fun xy => if xy.1 = xy.2 then 1 / 32 else 1 / 480
      let pYX : Fin 16 × Fin 16 → ℝ := fun yx => p (yx.2, yx.1)
      let f : Fin 16 → Fin 16 → Bool := fun x y => decide (x = y)
      let I_nat := entropy (pairMargB pYX) - condEntropyPair pYX
      let q := ∑ xy : Fin 16 × Fin 16, if f xy.1 xy.2 = true then p xy else 0
      IsDist p ∧ pairMargA p = @unifDist (Fin 16) _ ∧
        (∀ y : Fin 16, (∑ x : Fin 16, if f x y = true then @unifDist (Fin 16) _ x else 0) ≤
          1 / 16) ∧
        q = 1 / 2 ∧
        I_nat / Real.log 2 + binaryEntropy (1 / 16) / Real.log 2 <
          q * (Real.log 16 / Real.log 2)) ∧
    ((1 / (1 - (1 + 1 / (4 * (1 : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / 1)) > (2 : ℝ) ^ 1) ∧
      (1 / (1 - (1 + 1 / (4 * (2 : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) > (2 : ℝ) ^ 2)) ∧
    (let x : Assignment 3 := indAssign ({0, 1} : Finset (Fin 3))
      let y : Assignment 3 := indAssign ({0} : Finset (Fin 3))
      let σ : List (Fin 3) := [0, 1, 2, 2]
      suppSet y ⊂ suppSet x ∧ σ.length = 4 ∧ HasDuplicate σ 2 ∧ ¬ URSubsetSizeRel 3 x (y, 2) 2) ∧
    (recoverKSparse (by decide : 1 ≤ 3) unitF3SketchMat 1
      (zmodMatVecMul unitF3SketchMat unitF3SparseVec) 0 = 2 ∧
     recoverKSparse (by decide : 1 ≤ 3) unitF3SketchMat 1
      (zmodMatVecMul unitF3SketchMat unitF3SparseVec) 1 = 0) :=
  ⟨knpw17_decide_e1_arithmetic, knpw17_decide_e2_small_k_natural,
   knpw17_lemma1_h2_counterexample, knpw17_lemma5_small_k_counterexamples,
   knpw17_claim1_unguarded_spurious_counterexample,
   knpw17_decide_f3_recoverKSparse_unit.2.2.2⟩

/-! ## Section 2: Unified KNPW17 Package & Live Communication Bridges -/

/-- **Unified KNPW17 One-Way Universal Relation & Streaming Lower Bounds Package:**
Collects `Lemma 9`, `Corollary 4`, `Appendix A.1` `O(min{n, t log₂²(n/t)})` protocol,
`Lemmas 1–6` (with `[KNPW17-E1]`/`[KNPW17-E2]` repairs & counterexamples), `Theorem 2`
(`[KNPW17-E3]`), `Theorem 3` (`[KNPW17-E4]`), `Claims 1–3` (`FindDuplicate(n)` with
`[KNPW17-E7]`, `support-finding_k`, `ℓ_p`-sampling`_k`), and `Main Theorem 1`. -/
structure KNPW17OneWayStreamingPackage : Prop where
  -- `Lemma 9`: `F_3` (`q = 3`) `k`-sparse separating linear sketch existence.
  lemma9_f3_sketch :
    ∀ {n k : Nat}, 1 ≤ k → 2 * k ≤ n →
      let m := 2 * k * Nat.clog 3 (3 * (3 * n / (2 * k) + 1))
      ∃ M : Fin m → Fin n → ZMod 3,
        ∀ w w' : Fin n → ZMod 3,
          zmodHammingWeight w ≤ k → zmodHammingWeight w' ≤ k → w ≠ w' →
          zmodMatVecMul M w ≠ zmodMatVecMul M w'
  -- `Corollary 4`: exact `Type 0` sparse recovery `recoverKSparse`.
  corollary4_recover :
    ∀ {m n q : Nat} (hq : 1 ≤ q) (M : Fin m → Fin n → ZMod q) (k : Nat),
      (∀ w w' : Fin n → ZMod q,
        zmodHammingWeight w ≤ k → zmodHammingWeight w' ≤ k → w ≠ w' →
        zmodMatVecMul M w ≠ zmodMatVecMul M w') →
      ∀ wStar : Fin n → ZMod q, zmodHammingWeight wStar ≤ k →
        recoverKSparse hq M k (zmodMatVecMul M wStar) = wStar
  -- `Appendix A.1`: `O(min{n, t log₂²(n/t)})` upper bound for `URKRel`, `URSubsetKRel`,
  -- and `URSubsetSizeKRel`.
  appendixA1_urK_ub :
    ∀ {n k : Nat}, 1 ≤ k → 1 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let t := max k (Nat.ceil (4 * (Real.log (1 / δ) + 2)))
      ∃ c, c ≤ min n (64 * t * (Nat.log 2 (n / t) + 1) ^ 2) ∧
        HasOneWayRandRelCost (URKRel n k) c δ ∧
        HasOneWayRandRelCost (URSubsetKRel n k) c δ ∧
        HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ
  -- Repaired `Lemma 1` (`[KNPW17-E1]`): `q ≤ (I_2(X; Y) + 1) / log_2(1 / δ)`.
  lemma1_repaired_adaptivity :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      [DecidableEq X] [DecidableEq Y]
      (p : X × Y → ℝ), IsDist p → pairMargA p = @unifDist X _ →
      ∀ (f : X → Y → Bool) {δ : ℝ}, 0 < δ → δ < 1 →
        (∀ y : Y, (∑ x : X, if f x y = true then (@unifDist X _ x) else 0) ≤ δ) →
        let pYX : Y × X → ℝ := fun yx => p (yx.2, yx.1)
        let I_nat : ℝ := entropy (pairMargB pYX) - condEntropyPair pYX
        let q : ℝ := ∑ xy : X × Y, if f xy.1 xy.2 = true then p xy else 0
        q * Real.log (1 / δ) ≤ I_nat + Real.log 2 ∧
          q ≤ (I_nat / Real.log 2 + 1) / (Real.log (1 / δ) / Real.log 2)
  -- `Lemma 2` (`gen`): source coding lower bound for arbitrary drop cap `D`.
  lemma2_source_coding :
    ∀ {n m s R D seeds : Nat}, m ≤ n →
      ∀ (μ : Fin seeds → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      ∀ (msg : Fin seeds → {S : Finset (Fin n) // S.card = m} → Fin (2 ^ s))
        (B : Fin seeds → {S : Finset (Fin n) // S.card = m} → Finset (Fin n))
        (b : Fin seeds → {S : Finset (Fin n) // S.card = m} → Fin (2 ^ R)),
        (∀ x S, (B x S).card ≤ m) →
        (∀ x S, m - D ≤ (B x S).card) →
        ∀ (dec : Fin seeds → Fin (2 ^ s) → Finset (Fin n) → Fin (2 ^ R) → Finset (Fin n)),
          (∀ x S, dec x (msg x S) (B x S) (b x S) = S.1) →
          let SubM := {S : Finset (Fin n) // S.card = m}
          Real.log (Nat.choose n m : ℝ) / Real.log 2 ≤
            (s : ℝ) + (R : ℝ) + (Nat.clog 2 (D + 1) : ℝ) + 1 +
              ∑ x : Fin seeds, μ x *
                ((1 / (Nat.choose n m : ℝ)) *
                  ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2)
  -- `Lemma 3`: exact lossless `(encTrace, decTrace)` privacy-masking reconstruction.
  lemma3_enc_dec :
    ∀ {n R : Nat} (queryOn : Finset (Fin n) → Fin n) (perm : Equiv.Perm (Fin n))
      (nr : Nat → Nat) (S0 : Finset (Fin n)),
      nr 0 = S0.card → (∀ j < R, nr (j + 1) + 2 ≤ nr j) →
      let enc := encTrace queryOn perm nr S0 R
      let B := S0 \ enc.2.1
      let dec := decTrace queryOn perm nr S0.card B enc.2.2 R
      (∀ t ≤ R,
        (decTrace queryOn perm nr S0.card B enc.2.2 t).1 = S0 \ (encTrace queryOn perm nr S0 t).1 ∧
        (decTrace queryOn perm nr S0.card B enc.2.2 t).2 = (encTrace queryOn perm nr S0 t).2.1) ∧
      B ∪ dec.2 = S0
  -- `Lemma 4`: binomial saving in expectation & mutual information bound `I(X; S_r) ≤ 6K`.
  lemma4_saving_and_mi :
    (∀ {Ω : Type} [Fintype Ω] {n m : Nat},
      1 ≤ m → m < n → 2 * m ≤ n →
      ∀ (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → (∑ ω, μ ω = 1) →
      ∀ (W : Ω → Nat), (∀ ω, W ω ≤ m) →
      ∀ {d : ℝ}, ∑ ω, μ ω * (W ω : ℝ) ≤ (m : ℝ) - d →
        d * (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2) ≤
          ∑ ω, μ ω * ((Real.log (Nat.choose n m : ℝ) -
            Real.log (Nat.choose n (W ω) : ℝ)) / Real.log 2)) ∧
    (∀ {n numCoins K r : Nat} [Nonempty (Fin numCoins)], 3 ≤ K →
      ∀ (queryOn : Fin numCoins → Finset (Fin n) → Fin n) (S0 : Finset (Fin n)),
        0 < S0.card → 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (S0.card : ℝ) →
        let nr : Nat → Nat := fun i => Nat.floor ((S0.card : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
        let SubT := {T : Finset (Fin n) // T ⊆ S0 ∧ T.card = nr r}
        let pXS : Fin numCoins × SubT → ℝ := fun xT =>
          ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
              (encTrace (queryOn xT.1) perm nr S0 r).1 = xT.2.1).card : ℝ) /
            ((numCoins : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
        let pSX : SubT × Fin numCoins → ℝ := fun Tx => pXS (Tx.2, Tx.1)
        IsDist pXS ∧ pairMargA pXS = @unifDist (Fin numCoins) _ ∧
          entropy (pairMargB pSX) - condEntropyPair pSX ≤ ((6 * K : Nat) : ℝ) * Real.log 2)
  -- `Lemma 5` & `Lemma 6`: Weierstrass step contraction (`K ≥ 3`, `[KNPW17-E2]`) & finite Pochhammer.
  lemma5_and_lemma6 :
    (∀ {K : Nat}, 3 ≤ K →
      1 / (1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ))) ≤ (2 : ℝ) ^ K) ∧
    (∀ {K : Nat}, 1 ≤ K → ∀ r : Nat,
      ∏ j ∈ Finset.range r, (1 / (1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)))) ≤
        (2 : ℝ) ^ (5 * K))
  -- Repaired `Theorem 2` (`[KNPW17-E3]`): `URSubsetSizeRel`, `URSubsetRel`, `URRel`.
  theorem2_lbs :
    ∀ {n c : Nat} {δ : ℝ}, 0 < δ → 64 ≤ Real.log (1 / δ) / Real.log 2 →
      64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
      (HasOneWayRandRelCost (URSubsetSizeRel n) c δ ∨
        HasOneWayRandRelCost (URSubsetRel n) c δ ∨
        HasOneWayRandRelCost (URRel n) c δ) →
      (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
        (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (c : ℝ)
  -- Repaired `Theorem 3` (`[KNPW17-E4]`): `URSubsetSizeKRel`, `URSubsetKRel`, `URKRel`.
  theorem3_lbs :
    ∀ {n k c : Nat} {δ : ℝ}, 1 ≤ k → 1024 * k ≤ n → 0 ≤ δ →
      50 * (Real.log (n : ℝ) / Real.log 2) ≤
        (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
      (HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ ∨
        HasOneWayRandRelCost (URSubsetKRel n k) c δ ∨
        HasOneWayRandRelCost (URKRel n k) c δ) →
      (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
        (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (c : ℝ)
  -- `Claim 1`: `FindDuplicate(n)` space lower bound (`[KNPW17-E7]`).
  claim1_find_duplicate :
    ∀ {n S : Nat} {δ : ℝ}, 0 < δ → 64 ≤ Real.log (1 / δ) / Real.log 2 →
      64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
      ∀ (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo (Fin n) (Fin n) S),
        SolvesFindDuplicate n S A δ →
        (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
          (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (S : ℝ)
  -- `Claim 2`: `support-finding_k` space lower bounds.
  claim2_support_finding :
    ∀ {n k S : Nat} {δ : ℝ}, 1 ≤ k →
      ∀ (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo
          (TurnstileUpdate n) (Finset (Fin n)) S),
        SolvesSupportFindingK n k S A δ →
        ((1024 * k ≤ n → 0 ≤ δ →
            50 * (Real.log (n : ℝ) / Real.log 2) ≤
              (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
            (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
              (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (S : ℝ)) ∧
         (0 < δ → 64 ≤ Real.log (1 / δ) / Real.log 2 →
            64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
            (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
              (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤
                (S : ℝ)))
  -- `Claim 3`: `ℓ_p`-sampling`_k` (`p ≥ 0`) lower bounds & `{0,1}^n` uniform weight property.
  claim3_lp_sampler :
    (∀ {n : Nat} {σ : List (TurnstileUpdate n)}, IsStrictTurnstile01 σ → ∀ p : ℝ,
      ∀ i ∈ turnstileSupp σ, ((|(turnstileFreq σ i : ℝ)|) ^ p = 1)) ∧
    (∀ {p δ : ℝ} {n k S : Nat}, 1 ≤ k →
      ∀ (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo
          (TurnstileUpdate n) (Finset (Fin n)) S),
        SolvesLpSamplerK p n k S A δ →
        ((1024 * k ≤ n → 0 ≤ δ →
            50 * (Real.log (n : ℝ) / Real.log 2) ≤
              (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
            (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
              (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (S : ℝ)) ∧
         (0 < δ → 64 ≤ Real.log (1 / δ) / Real.log 2 →
            64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
            (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
              (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤
                (S : ℝ))))
  -- `Main Theorem 1`: tight `Θ(min{n, t log₂²(n/t)})` characterization of `URKRel`.
  main_theorem1_tight :
    ∀ {n k : Nat}, 1 ≤ k → 1 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let t := max k (Nat.ceil (4 * (Real.log (1 / δ) + 2)))
      (∃ c, c ≤ min n (64 * t * (Nat.log 2 (n / t) + 1) ^ 2) ∧
        HasOneWayRandRelCost (URKRel n k) c δ ∧
        HasOneWayRandRelCost (URSubsetKRel n k) c δ ∧
        HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ) ∧
      (∀ c, HasOneWayRandRelCost (URKRel n k) c δ →
        (1024 * k ≤ n →
          50 * (Real.log (n : ℝ) / Real.log 2) ≤
            (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
          (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
            (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (c : ℝ)) ∧
        (64 ≤ Real.log (1 / δ) / Real.log 2 →
          64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
          (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
            (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (c : ℝ)) ∧
        (16384 ≤ n → n / 1024 ≤ k → δ ≤ 1 / 2 → (n : ℝ) / 8192 ≤ (c : ℝ)))

/-- **Master KNPW17 Package Witness (`knpw17_oneWayStreaming_package`):**
Certifies every component of `KNPW17OneWayStreamingPackage` unconditionally. -/
theorem knpw17_oneWayStreaming_package : KNPW17OneWayStreamingPackage where
  lemma9_f3_sketch := fun hk hkn => knpw17_lemma9_linear_sketch_f3 hk hkn
  corollary4_recover := fun hq M k hsep wStar hw =>
    knpw17_corollary4_sparse_recovery hq M k hsep wStar hw
  appendixA1_urK_ub := @knpw17_appendixA1_urK_ub
  lemma1_repaired_adaptivity := @knpw17_lemma1_adaptivity
  lemma2_source_coding := @knpw17_lemma2_source_coding_gen
  lemma3_enc_dec := @knpw17_lemma3_enc_dec_exact
  lemma4_saving_and_mi := ⟨@knpw17_lemma4_bits_saving, @knpw17_lemma4_mutual_info_le_6K⟩
  lemma5_and_lemma6 := ⟨@knpw17_lemma5_step_one_bound, @knpw17_lemma6_pochhammer_finite⟩
  theorem2_lbs := fun hδ0 ht hnt h => by
    rcases h with h1 | h2 | h3
    · exact knpw17_theorem2_urSubsetSize_lb hδ0 ht hnt h1
    · exact knpw17_theorem2_urSubset_lb hδ0 ht hnt h2
    · exact knpw17_theorem2_urRel_lb hδ0 ht hnt h3
  theorem3_lbs := fun hk hnk hδ0 hl h => by
    rcases h with h1 | h2 | h3
    · exact knpw17_theorem3_urSubsetSizeK_lb hk hnk hδ0 hl h1
    · exact knpw17_theorem3_urSubsetK_lb hk hnk hδ0 hl h2
    · exact knpw17_theorem3_urK_lb hk hnk hδ0 hl h3
  claim1_find_duplicate := @knpw17_claim1_findDuplicate_lb
  claim2_support_finding := @knpw17_claim2_supportFindingK_lb
  claim3_lp_sampler := ⟨@turnstile01_lp_weight_uniform, @knpw17_claim3_lpSampler_lb⟩
  main_theorem1_tight := @knpw17_main_theorem1_tight_ur_k

/-- **Cross-Pillar Communication, Streaming, & Prime-Field Bridge Structure:**
Unites `KNPW17` with four live `PNP` pillars:
1. `AlgebrizationBarrier.isPrimeModulus_3` (`F_3` prime field for `Lemma 9`);
2. `UniversalRelationKRWLowerBound` (`urRel_det_to_univRelProm_depth_lb`, `U_m ⋄ U_n` bounds);
3. `RandomizedQueryAndCommCore` (two-party randomized communication & Yao minimax equivalences);
4. `BooleanHiddenHypermatchingAndMaxCutLBCore` (1-pass `RandOnePassStreamAlgo`, `VY '11`, `KKS '15`). -/
structure KNPW17CrossPillarBridge : Prop where
  -- `F_3` prime modulus (`q = 3`).
  prime_f3 : IsPrimeModulus 3
  -- Deterministic `URRel` lower bound via `SolvesUnivRelProm`.
  det_univ_rel_prom :
    ∀ {n c : Nat}, 0 < n →
      ∀ P : OneWayDetRelProtocol (Assignment n) (Assignment n) (Fin n) c,
        (∀ x y : Assignment n, x ≠ y → x (P.bob (P.alice x) y) ≠ y (P.bob (P.alice x) y)) →
        n - 1 ≤ c + Nat.clog 2 n
  -- `UnivRel n` embeds zero-cost into `compUnivRel g n` for non-constant `g`.
  univ_rel_comp :
    ∀ {m n : Nat} (g : Assignment m → Bool),
      PNP.KRWBlockCompositionCore.NonConstant g →
      ∀ p : PNP.KRWBlockCompositionCore.CommProtocol
        ((Fin m → Assignment n) × Assignment m) ((Fin m → Assignment n) × Assignment m)
        (Option (Fin m × Fin n)),
      PNP.UniversalRelationKRWLowerBound.SolvesCompUnivRel g n p →
      2 ^ n ≤ p.leafCount ∧ n ≤ p.depth
  -- `U_m ⋄ U_n` deterministic protocol upper bound.
  univ_comp_ub :
    ∀ m n : Nat,
      ∃ p : PNP.KRWBlockCompositionCore.CommProtocol
        ((Fin m → Assignment n) × Assignment m) ((Fin m → Assignment n) × Assignment m)
        (Option (Fin m × Fin n)),
      p.depth ≤ m + Nat.clog 2 (m + 1) + n + Nat.clog 2 (n + 1) ∧
      ∀ ax by_, PNP.UniversalRelationKRWLowerBound.univCompRel n ax by_ (p.run ax by_)
  -- `GMWW18` unconditional lower bound for `U_m ⋄ U_n`.
  univ_comp_lb :
    ∀ {m n : Nat}, 3 ≤ m → 1 ≤ n →
      ∀ p : PNP.KRWBlockCompositionCore.CommProtocol
        ((Fin m → Assignment n) × Assignment m) ((Fin m → Assignment n) × Assignment m)
        (Option (Fin m × Fin n)),
      (∀ ax by_, PNP.UniversalRelationKRWLowerBound.univCompRel n ax by_ (p.run ax by_)) →
      m + n ≤ p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) +
        Nat.clog 2 (Nat.clog 2 (m + 1) + 6) + 2
  -- Generic one-way randomized protocol to two-party communication bridge.
  one_way_to_rand_cc :
    ∀ {X Y Out : Type} [Fintype Out] [Nonempty Out]
      (R : X → Y → Out → Prop) {c : Nat} {δ : ℝ}, 0 ≤ δ →
      HasOneWayRandRelCost R c δ →
      PNP.RandomizedQueryAndCommCore.HasRandRelCCCost
        (fun x y out => (∃ o, R x y o) → R x y out) δ (c + Nat.clog 2 (Fintype.card Out))
  -- Yao's minimax principle for communication relations.
  yao_minimax_rel :
    ∀ {X Y α : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty α]
      (R : X → Y → α → Prop) (ε : ℝ) (c : Nat),
      PNP.RandomizedQueryAndCommCore.HasRandRelCCCost R ε c ↔
        ∀ ν : PNP.RandomizedQueryAndCommCore.InputDist (X × Y),
          PNP.RandomizedQueryAndCommCore.HasDistRelCCCost R ν ε c
  -- Yao's minimax principle for communication functions.
  yao_minimax_fn :
    ∀ {X Y α : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty α]
      (F : X → Y → α) (ε : ℝ) (c : Nat),
      PNP.RandomizedQueryAndCommCore.HasRandCCCost F ε c ↔
        ∀ ν : PNP.RandomizedQueryAndCommCore.InputDist (X × Y),
          PNP.RandomizedQueryAndCommCore.HasDistCCCost F ν ε c
  -- Single-pass streaming to generic one-way relational communication reduction.
  stream_to_one_way :
    ∀ {X Y Item Out : Type} {S : Nat}
      (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo Item Out S)
      (streamA : X → List Item) (streamB : Y → List Item)
      (R : X → Y → Out → Prop) {δ : ℝ},
      (∀ x y, (∃ out, R x y out) →
        1 - δ ≤ RandOnePassStreamAlgo.successProbPred A (streamA x ++ streamB y) (R x y)) →
      HasOneWayRandRelCost R S δ
  -- `VY '11` classical one-way `BHH_t` lower bound.
  vy11_bhh_lb :
    ∀ (n t k c : Nat), 3 ≤ t → 128 * t * k ≤ n →
      PNP.GKKRWHiddenMatchingQuantumCore.HasRandOneWayCost
        (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.BHHPromise (n := n) (t := t) (k := k))
        c (1 / 3) →
      n ^ (t - 1) < (16 * (c + 3)) ^ t
  -- `KKS '15` `Ω(√n)` single-pass `MAX-CUT` streaming space lower bound.
  kks15_maxcut_lb :
    ∀ {n k S : Nat}, 64 * k ≤ n →
      ∀ (expGraph : (Fin n → Bool) →
          PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.UndirGraph
            (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.KKS2Vert n)),
        (∀ x, PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.IsBipartiteCutExpander (expGraph x)
          (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.balancedCut x) 2) →
        ∀ (A : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.RandOnePassStreamAlgo
            (Sym2 (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.KKS2Vert n)) Bool S)
          (streamA : (Fin n → Bool) →
            List (Sym2 (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.KKS2Vert n)))
          (streamB : PNP.GKKRWHiddenMatchingQuantumCore.BHMInput n k →
            List (Sym2 (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.KKS2Vert n))),
          A.SolvesTwoParty streamA streamB
            (fun x y b => b = false ∧
              (expGraph x).cutSize (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.balancedCut x) +
                (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kksBobGraph
                  ⟨PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.Hypermatching.ofMatching y.M,
                   y.w⟩).cutSize
                    (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.balancedCut x) ≥
                (expGraph x).edges.card + 2 * k ∨
              b = true ∧ ∀ C,
                (expGraph x).cutSize C +
                  (PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kksBobGraph
                    ⟨PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.Hypermatching.ofMatching y.M,
                     y.w⟩).cutSize C ≤
                  (expGraph x).edges.card) (1 / 3) →
          n < 128 * (S + 3) ^ 2 + 256

/-- **Cross-Pillar Communication, Streaming, & Prime-Field Witness:**
Certifies every bridge in `KNPW17CrossPillarBridge`. -/
theorem knpw17_cross_pillar_comm_bridge : KNPW17CrossPillarBridge where
  prime_f3 := isPrimeModulus_3
  det_univ_rel_prom := fun hn P hP => urRel_det_to_univRelProm_depth_lb hn P hP
  univ_rel_comp := fun g hg p hp =>
    PNP.UniversalRelationKRWLowerBound.univRel_reduces_to_compUnivRel g hg p hp
  univ_comp_ub := fun m n => PNP.UniversalRelationKRWLowerBound.univCompRel_depth_ub m n
  univ_comp_lb := fun hm hn p hp =>
    PNP.UniversalRelationKRWLowerBound.univCompRel_depth_lb hm hn p hp
  one_way_to_rand_cc := @oneWayRandRel_to_randComm
  yao_minimax_rel := @PNP.RandomizedQueryAndCommCore.minimax_randRelCC_iff_distRelCC
  yao_minimax_fn := @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC
  stream_to_one_way := @onePassStream_to_oneWayRandRel
  vy11_bhh_lb := PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.vy11_bhh_classical_one_way_lb
  kks15_maxcut_lb := @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kks15_maxcut_sqrt_streaming_lb

/-! ## Section 3: Clocked `Type 0` `BinaryMachine` Sketch Decoder & Peano-Free Synthesis -/

/-- Bounded `BinaryMachine` sketch-matching predicate of clock degree `d`:
`hdr = pairWord (pairWord progCode clockW) targetW` encodes a `BinaryMachine.Program` code,
coefficient word `clockW`, and target syndrome `targetW`, and tests whether simulating `progCode`
on candidate `cand` for `(|clockW| + 1) * (|cand| + 1) ^ d` physical steps yields `targetW`. -/
def knpw17SketchMatchBool (d : Nat) (hdr cand : Word) : Bool :=
  evalBMCodeBounded (sndWord (fstWord hdr)).length d (fstWord (fstWord hdr)) cand == sndWord hdr

/-- Clocked `Type 0` bounded-list universal sparse-sketch decoder: scans an `encodeWordList` of
candidate vectors `candList` for the first candidate satisfying `knpw17SketchMatchBool d hdr`,
returning `tagRight cand` (whose `.tail` is `cand`). -/
def knpw17SketchSearchRaw (d : Nat) (candList hdr : Word) : Word :=
  listSearchRaw (knpw17SketchMatchBool d) (fun _ cand => cand) candList hdr

/-- **Physical `BinaryMachine` Polynomial-Time Complexity of `knpw17SketchSearchRaw`:**
For every fixed clock degree `d : Nat`, `knpw17SketchSearchRaw d` is uniformly polynomial-time
computable by a physical clocked `BinaryMachine` transducer (`BMPolyTimeFn2`) and equivalently in
the pure functional `CoreWordExpr` fragment (`CorePolyTimeFn`). -/
theorem knpw17SketchSearchRaw_bmPolyTimeFn (d : Nat) :
    BMPolyTimeFn2 (knpw17SketchSearchRaw d) ∧
    CorePolyTimeFn (fun z => knpw17SketchSearchRaw d (fstWord z) (sndWord z)) := by
  have hfc : BMPolyTimeFn (fun z => fstWord (fstWord (fstWord z))) :=
    bmPolyTimeFn_comp bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst)
  have hfcw : BMPolyTimeFn (fun z => sndWord (fstWord (fstWord z))) :=
    bmPolyTimeFn_comp bmPolyTimeFn_snd (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst)
  have hsim : BMPolyTimeFn (fun z =>
      evalBMCodeBounded (sndWord (fstWord (fstWord z))).length d
        (fstWord (fstWord (fstWord z))) (sndWord z)) :=
    bmPolyTimeFn_evalBMCodeBounded hfc bmPolyTimeFn_snd hfcw d
  have hok : BMPolyTimeBoolFn2 (knpw17SketchMatchBool d) :=
    bmPolyTimeFn_eq hsim (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_fst)
  have hbm : BMPolyTimeFn2 (knpw17SketchSearchRaw d) :=
    bmPolyTimeFn_listSearch hok bmPolyTimeFn_snd
  exact ⟨hbm, (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hbm⟩

/-- **Exact `F_3` Linear-Sketch Recovery & Mathlib `Turing.TM0` Transition Certificate:**
Whenever a `BinaryMachine.Program` `sketchProg` computes an injective encoding
`encSyn (zmodMatVecMul M w)` from `encVec w` within `(c + 1) * (|encVec w| + 1) ^ d` steps on
every `k`-sparse vector `w ∈ ws`, and `M` separates `k`-sparse vectors (`Lemma 9`):
1. `evalTransducer_actual_transitions` certifies a physical Mathlib `Turing.TM0.step` derivation
   halting on `encSyn (zmodMatVecMul M wStar)`; and
2. `(knpw17SketchSearchRaw d (encodeWordList (ws.map encVec)) hdr).tail = encVec wStar`. -/
theorem knpw17SketchSearchRaw_recover_cert {m n k c d : Nat}
    (M : Fin m → Fin n → ZMod 3)
    (hsep : ∀ w w' : Fin n → ZMod 3,
      zmodHammingWeight w ≤ k → zmodHammingWeight w' ≤ k → w ≠ w' →
      zmodMatVecMul M w ≠ zmodMatVecMul M w')
    (encVec : (Fin n → ZMod 3) → Word) (encSyn : (Fin m → ZMod 3) → Word)
    (hSyn_inj : Function.Injective encSyn)
    (sketchProg : PNP.BinaryMachine.Program)
    (ws : List (Fin n → ZMod 3)) (hws_sp : ∀ w ∈ ws, zmodHammingWeight w ≤ k)
    (hrun : ∀ w ∈ ws,
      PNP.HeytingFPBinaryBridge.evalTransducer sketchProg (encVec w)
        ((c + 1) * ((encVec w).length + 1) ^ d) = some (encSyn (zmodMatVecMul M w)))
    (wStar : Fin n → ZMod 3) (hwStar : wStar ∈ ws) :
    let hdr := pairWord (pairWord (encBMProg sketchProg) (List.replicate c true))
      (encSyn (zmodMatVecMul M wStar))
    (∃ t ≤ (c + 1) * ((encVec wStar).length + 1) ^ d, ∃ final,
      PNP.ClockedSearch.Executes
        (Turing.TM0.step (PNP.BinaryMachine.machine sketchProg))
        (Turing.TM0.init ((encVec wStar).map some)) t final ∧
      Turing.TM0.step (PNP.BinaryMachine.machine sketchProg) final = none) ∧
    (knpw17SketchSearchRaw d (encodeWordList (ws.map encVec)) hdr).tail = encVec wStar := by
  intro hdr
  have htm0 := evalTransducer_actual_transitions sketchProg (encVec wStar)
    ((c + 1) * ((encVec wStar).length + 1) ^ d) (hrun wStar hwStar)
  refine ⟨htm0, ?_⟩
  dsimp only [knpw17SketchSearchRaw]
  rw [listSearchRaw_spec]
  have hmatch_w : ∀ w ∈ ws,
      knpw17SketchMatchBool d hdr (encVec w) = true ↔ w = wStar := by
    intro w hw
    dsimp only [knpw17SketchMatchBool, hdr]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate, evalBMCodeBounded_eq, hrun w hw, Option.getD_some, beq_iff_eq]
    constructor
    · intro heq
      have hsyn := hSyn_inj heq
      by_contra hne
      exact hsep w wStar (hws_sp w hw) (hws_sp wStar hwStar) hne hsyn
    · intro hweq
      subst hweq
      rfl
  cases hfind : (ws.map encVec).find? (knpw17SketchMatchBool d hdr) with
  | none =>
      have hmem : encVec wStar ∈ ws.map encVec := List.mem_map.mpr ⟨wStar, hwStar, rfl⟩
      have hfalse := List.find?_eq_none.mp hfind (encVec wStar) hmem
      have htrue : knpw17SketchMatchBool d hdr (encVec wStar) = true :=
        (hmatch_w wStar hwStar).mpr rfl
      exact absurd htrue hfalse
  | some cand =>
      have hmem : cand ∈ ws.map encVec := List.mem_of_find?_eq_some hfind
      rcases List.mem_map.mp hmem with ⟨w, hw, rfl⟩
      have hok : knpw17SketchMatchBool d hdr (encVec w) = true := List.find?_some hfind
      rw [(hmatch_w w hw).mp hok]

/-- **Peano-Free Unconditional Atlas (`knpw17_peano_free_barriers_and_equivalence`):**
Unites the entire KNPW17 one-way streaming framework, cross-pillar communication bridges,
clocked `Type 0` `BinaryMachine` sketch-search decoder, `BinaryMachine` Heyting refutation
lattice, `[propext, Quot.sound]` constructive separations, and `7`-way `¬InP satWord`
equivalence without any Peano consistency assumption. -/
theorem knpw17_peano_free_barriers_and_equivalence :
    KNPW17OneWayStreamingPackage ∧
    KNPW17CrossPillarBridge ∧
    (∀ d : Nat, BMPolyTimeFn2 (knpw17SketchSearchRaw d) ∧
      CorePolyTimeFn (fun z => knpw17SketchSearchRaw d (fstWord z) (sndWord z))) ∧
    ((∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
      (∀ I J K : PNP.HeytingFPBinaryBridge.BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) ∧
      (∀ (R : PNP.HeytingRefutationLattice.SearchProblem)
        (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem)
        (T : PNP.HeytingRefutationLattice.SearchProblem),
        PNP.HeytingFPBinaryBridge.BMPolyReduces
          (PNP.HeytingRefutationLattice.searchMeet R S.toSearchProblem) T ↔
          ∃ d : Nat, PNP.HeytingFPBinaryBridge.BMPolyReduces R
            (PNP.HeytingFPBinaryBridge.bmSearchImplDeg d S.toSearchProblem T)) ∧
      (∀ (R : PNP.HeytingRefutationLattice.SearchProblem)
        (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.BMPolyReduces R S.toSearchProblem →
        PNP.HeytingFPBinaryBridge.BMPolyReduces R
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem) →
        PNP.HeytingFPBinaryBridge.InBMFP R) ∧
      (∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d m : Nat),
        (∃ a : Word, a.length ≤ 3 * (m + 1) ^ 2 ∧
          ∀ x : Word, x.length = m → S.rel x (PNP.HeytingFPBinaryBridge.bmUnivCombiner S d a x)) ∨
        ∃ a' : Word, a'.length ≤ 3 * (m + 1) ^ 2 ∧
          ∀ M : Word, M.length = m →
            (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem).rel M
              (PNP.HeytingFPBinaryBridge.bmUnivRefuter S d a' M)) ∧
      (∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.InBMFPPolyIO S.toSearchProblem ∨
        PNP.HeytingFPBinaryBridge.InBMFPPolyAE
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem)) ∧
      (∀ φ : FFL.Propositional.Formula Nat,
        (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ →
        ∀ ρ : Nat → PNP.HeytingRefutationLattice.SearchProblem,
          PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch φ ρ = ⊤) ∧
      (PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0))
        (fun _ => PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ≠ ⊤) ∧
      (PNP.HeytingFPBinaryBridge.bmEvalIPCOnSearch
        (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
        (fun _ => PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ≠ ⊤) ∧
      (¬ PNP.HeytingFPBinaryBridge.InBMFP PNP.HeytingRefutationLattice.diagSearch.toSearchProblem ∧
        ∀ d : Nat, ¬ PNP.HeytingFPBinaryBridge.InBMFP
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d
            PNP.HeytingRefutationLattice.diagSearch.toSearchProblem))) ∧
    (∀ {n : Nat} (f : Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
      (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
        ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
      (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) :=
  ⟨knpw17_oneWayStreaming_package,
   knpw17_cross_pillar_comm_bridge,
   knpw17SketchSearchRaw_bmPolyTimeFn,
   bm_heyting_search_lattice_synthesis,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-! ## Section 4: Isolated `Peano`-Consistent Grand Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated `Peano`-Consistent KNPW17 & Grand Barrier Escape Capstone:**
Unites `KNPW17OneWayStreamingPackage`, the Peano-free synthesis, `computableTableCode`,
subexponential active-variable `SAT`, `BinaryMachine` crossing lower bounds on `satWord`,
`Friedman Π₂⁰` conservativity vs. `ClassLevelPolyAdvice`, syntactic `TFNP_Q4` vs. `¬TFNP_Q1..Q3`,
`k`-induction phase transitions, `QBF` collapsing-oracle refutations, and the four-barrier
synthesis (`Relativization`, `Natural Proofs`, `Indirect Diagonalization`, `Williams / Kt`). -/
theorem knpw17_grand_barrier_and_escape_capstone
    [Entailment.Consistent Peano] :
    KNPW17OneWayStreamingPackage ∧
    KNPW17CrossPillarBridge ∧
    (∀ d : Nat, BMPolyTimeFn2 (knpw17SketchSearchRaw d) ∧
      CorePolyTimeFn (fun z => knpw17SketchSearchRaw d (fstWord z) (sndWord z))) ∧
    ((∀ (ws : List Word) (input : Word) (fuel : Nat), input.length + 1 ≤ fuel →
        PNP.BinaryMachine.evalCode (PNP.ComputableTableCompiler.computableTableCode ws)
          input fuel = some (decide (input ∈ ws))) ∧
      (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f ∧
        PNP.SATCertificate.satWord (PNP.SATCertificate.encodeFormula f) =
          PNP.WhiteBoxTableauDiagonal.satActiveVars f ∧
        PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
          (PNP.WhiteBoxTableauDiagonal.activeVarsList f) ≤
            2 ^ Nat.sqrt (2 * (PNP.SATCertificate.encodeFormula f).length))) ∧
    ((¬ ∃ (p : PNP.BinaryMachine.Program) (c : Nat),
        ∀ x : Word, PNP.BinaryMachine.evaluate p x (c * (x.length + 1) ^ 0) =
          some (PNP.SATCertificate.satWord x)) ∧
      (¬ ∃ (p : PNP.BinaryMachine.Program) (c : Nat),
        ∀ x : Word, PNP.BinaryMachine.evaluate p x (c * (x.length + 1) ^ 1) =
          some (PNP.SATCertificate.satWord x)) ∧
      (¬ ∃ (p : PNP.BinaryMachine.Program) (c : Nat),
        ∀ x : Word, PNP.BinaryMachine.evaluate p x
          (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
          some (PNP.SATCertificate.satWord x))) ∧
    ((∀ (R : ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
      (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
      (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
      (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
    (PNP.TFNPUniversalQ4.TFNP_Q4 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q1 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q2 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q3 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    ((∀ k : Nat, Peano ⊬
        PNP.UnextractableInvariants.kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)]) ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis
          B S D_bound T_fast → False) ∧
      (∀ {M : Nat} (f : Formula M) (n : Nat),
        PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
          (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
          (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨knpw17_oneWayStreaming_package, knpw17_cross_pillar_comm_bridge,
    knpw17SketchSearchRaw_bmPolyTimeFn,
    hpan.1.2, hpan.2.1, hpan.2.2.1, hpan.2.2.2.1, hpan.2.2.2.2, hbar⟩

end PeanoCapstone

end PNP.KNPW17OneWayStreamingAtlas
