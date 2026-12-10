/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ROABPAndEvalDimensionCore
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.KNS16MultilinearDepth3VsROABPTheorem
import PNP.KS01IsolatingWeightCore
import PNP.SchwartzZippelAndPITCore
import PNP.AFSSV16ReadKOABPCore
import PNP.AFSSV16SumROABPAndReadKLowerBounds
import PNP.AFSSV16InterleavingAndReadKPIT
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Read-`k` Oblivious Algebraic Branching Programs: Lower Bounds, Inlined `GG '20` PIT, & Barrier Atlas

This zero-direct-Mathlib-import atlas module unifies the complete self-contained formalization of:

- Matthew Anderson, Michael A. Forbes, Ramprasad Saptharishi, Amir Shpilka, and Ben Lee Volk,
  *Identity Testing and Lower Bounds for Read-k Oblivious Algebraic Branching Programs*,
  *CCC '16* (`https://doi.org/10.4230/LIPIcs.CCC.2016.30`), *ACM Transactions on Computation Theory*
  10(2), 2018 (`https://doi.org/10.1145/3170709`), `ECCC TR15-184`,
- inlining Zeyu Guo and Rohit Gurjar, *Improved Explicit Hitting-Sets for Polynomials Computed by
  Constant-Depth Circuits and Read-Once Oblivious ABPs*, *APPROX/RANDOM '20*
  (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.4`, Definition 7 & Lemmas 8–9) directly atop
  `PNP.KS01IsolatingWeightCore.ks01_prime_mod_isolation`
  (`https://doi.org/10.1145/380752.380801`),

and bridges it to the live `PNP` algebraic-circuit stack (`ROABPAndEvalDimensionCore`,
`KNS16MultilinearDepth3VsROABPTheorem` — `https://doi.org/10.4230/LIPIcs.STACS.2016.46`,
`https://doi.org/10.1145/3369928` — `KS01IsolatingWeightCore`) and the multi-barrier landscape.

## Verified Scope & Errata Incorporation (`0` Black-Boxes, `0` External Specs)

1. **Core Read-`k` OABP Algebra (`PNP.AFSSV16ReadKOABPCore`):**
   - `ReadKOABP`, `IsReadK`, `IsExactReadK`, `IsKPass`, `IsKPassVarying`, `foldInactive`,
     `gapCount`, `evalDim` and boolean `evalMatrix` rank bounds (working over every `[Field F]`,
     including `𝔽_2`), `afssv16_lemma_2_10` (compilation to width-`w^(2*k)` ROABP with
     `maxLayerLen ≤ k * d + 1`), `afssv16_lemma_2_6`, `afssv16_lemma_2_5`, and the explicit
     width-`2`, 2-pass varying-order OABP for `P_n` (`polyPnTwoPassOABP`).
2. **Sum-of-ROABPs & Read-`k` Exponential Lower Bounds (`PNP.AFSSV16SumROABPAndReadKLowerBounds`):**
   - Repaired Theorem 3.2 with `t = ⌈log_2(w + 1)⌉^2` and kernel-checked `w = 15` witness
     (`afssv16_thm32_w15_counterexample`) showing why unpatched `t = log_2(w + 1)` fails at `w = 15`;
     `afssv16_lemma_3_6` with explicit last-variable scalar fixing over `|F| ≥ 3`.
   - Cyclic-shift matching polynomial `Q_n` computed by a multilinear `ΣΠΣ` circuit of top fan-in
     `n` and wire count `n * (3 * n + 3)` (`qnDepth3Circuit_spec`), characteristic-free Lemma 4.2
     over every `[Field F]`, and Theorems 4.3–4.4 (`2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k^2)^k)`).
3. **Regularly Interleaving Sequences, Inlined `GG '20` ROABP PIT, & Read-`k` PIT
   (`PNP.AFSSV16InterleavingAndReadKPIT`):**
   - Erdős–Szekeres (`erdos_szekeres_finset`), iterated per-read-monotone extraction
     (`afssv16_lemma_5_5`), opposite-monotonicity separation (`afssv16_lemma_5_7_separation`),
     exact `1/3`-density pruning (`afssv16_lemma_5_8`, `afssv16_corollary_5_10`), full mixed-block
     `gapCount ≤ k` (`afssv16_lemma_5_11`), and extension-field compilation (`afssv16_corollary_5_14`).
   - Kernel-checked `GG '20` `u = 1` zero-weight counterexample at `(n = 2, d = 1, p = 2)`
     (`gg20_u1_zero_weight_counterexample`) and uniform-radix repair
     `ggWeight m D h u ps i = h ^ u + ∑_j w_{p_j}(i) * h ^ (u - 1 - j)`.
   - Arbitrary-characteristic `GG '20` Lemmas 8–9 over `FractionRing (MvPolynomial (Fin n) F)`,
     order-oblivious quasipolynomial ROABP and `k`-pass hitting sets (`gg20_roabp_hitting_set_spec`,
     `afssv16_corollary_5_1`), zero-calculus rational/real Bernoulli Lemma 5.16
     (`afssv16_lemma_5_16_bernoulli_rat`, `afssv16_lemma_5_16`), and Algorithm 1 order-aware
     subexponential read-`k` OABP PIT (`afssv16_theorem_5_15`).
4. **Consistency Hygiene:**
   - All AFSSV '16, GG '20, KNS '16, KS '01, and five-barriers synthesis theorems are completely
     unconditional; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated
     solely in the final capstone `afssv16_readk_oabp_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.ReadKOABPLowerBoundsAndPITAtlas

open scoped BigOperators
open PNP.ROABPAndEvalDimension
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.KNS16MultilinearDepth3VsROABPTheorem
open PNP.KS01IsolatingWeightCore
open PNP.AFSSV16ReadKOABPCore
open PNP.AFSSV16SumROABPAndReadKLowerBounds
open PNP.AFSSV16InterleavingAndReadKPIT

/-! ## Section 1: Kernel-Checked Concrete Errata & Small-Circuit Witnesses -/

/-- Concrete kernel-verified arithmetic witnesses for the two key errata repairs:
1. At `w = 15`, `Nat.clog 2 16 = 4` and `2 ^ Nat.sqrt 4 ≤ 15 < 2 ^ Nat.sqrt 16`, confirming why
   Theorem 3.2 requires `t = ⌈log_2(w + 1)⌉^2 = 16` rather than unpatched `t = log_2(w + 1) = 4`.
2. At `(n = 2, d = 1, p = 2)`, `modKroneckerWeight 2 1 2 1 = 0` collapses `X_1` onto `1`, while
   the repaired uniform-radix weight `ggWeight 2 1 (ggRadix 2 1 2) 1 (fun _ => 2) 1 = 5 ≥ 1`
   remains strictly positive.
3. Exact small-instance circuit witnesses for `P_2` (2-pass width-`2` varying-order OABP) and
   `Q_2` (multilinear `ΣΠΣ` circuit of top fan-in `2` and wire count `18`). -/
theorem afssv16_concrete_errata_and_circuit_witnesses :
    -- (1) Theorem 3.2 `w = 15` threshold witness
    (Nat.clog 2 (15 + 1) = 4 ∧
      2 ^ Nat.sqrt (Nat.clog 2 (15 + 1)) ≤ 15 ∧
      15 < 2 ^ Nat.sqrt ((Nat.clog 2 (15 + 1)) ^ 2)) ∧
    -- (2) GG '20 `u = 1` zero-weight bug witness & uniform-radix positivity repair
    ((modKroneckerWeight 2 1 2 0 = 1 ∧ modKroneckerWeight 2 1 2 1 = 0) ∧
      (Finsupp.single (1 : Fin 2) 1 ≠ (0 : Fin 2 →₀ Nat) ∧
        monomialWeight (modKroneckerWeight 2 1 2) (Finsupp.single 1 1) =
          monomialWeight (modKroneckerWeight 2 1 2) 0) ∧
      ggWeight 2 1 (ggRadix 2 1 2) 1 (fun _ => 2) 1 = 5 ∧
      1 ≤ ggWeight 2 1 (ggRadix 2 1 2) 1 (fun _ => 2) 1) ∧
    -- (3) Concrete `P_2` 2-pass width-2 OABP witness over `ℚ`
    (IsKPassVarying (polyPnTwoPassOABP ℚ 2).readSeq 2 ![rowMajorOrder 2, colMajorOrder 2] ∧
      (∀ ℓ : Fin (2 * (2 * 2)), ((polyPnTwoPassOABP ℚ 2).layers ℓ).length = 2) ∧
      (polyPnTwoPassOABP ℚ 2).toMvPoly = polyPn ℚ 2) ∧
    -- (4) Concrete `Q_2` multilinear `ΣΠΣ` circuit witness over `ℚ`
    ((qnDepth3Circuit ℚ 2).toMvPoly = polyQn ℚ 2 ∧
      IsMultilinearSPS (qnDepth3Circuit ℚ 2) ∧
      (qnDepth3Circuit ℚ 2).topFanIn = 2 ∧
      (qnDepth3Circuit ℚ 2).wireCount = 18) := by
  have hgg := gg20_u1_zero_weight_counterexample
  have hqn := qnDepth3Circuit_spec ℚ 2
  refine ⟨afssv16_thm32_w15_counterexample,
    ⟨⟨by decide, by decide⟩, ⟨hgg.1, hgg.2.2.2.2⟩, by decide, by decide⟩,
    ⟨polyPnTwoPassOABP_isKPassVarying ℚ 2, polyPnTwoPassOABP_layerLen ℚ 2,
      polyPnTwoPassOABP_toMvPoly ℚ 2⟩,
    ⟨hqn.1, hqn.2.1, hqn.2.2.1, hqn.2.2.2⟩⟩

/-! ## Section 2: Unconditional Master Atlas (`AFSSV '16` + `GG '20` + `KNS '16` + `KS '01`) -/

/-- **Unconditional Read-`k` OABP Lower Bounds & PIT Master Atlas (`afssv16_readk_oabp_master_atlas`):**
Packages the complete verified theorem graph across `ROABPAndEvalDimensionCore`,
`KNS16MultilinearDepth3VsROABPTheorem`, `KS01IsolatingWeightCore`, and all three AFSSV '16 / GG '20
core modules with zero consistency assumptions and zero black-box assumptions:

1. **Live Anchors (`ROABP`, `KNS '16`, `KS '01`):**
   - Nisan's `2 ^ m` ROABP width lower bound for `pairEqPoly` (`roabp_exp_width_lower_bound`);
   - KNS '16 sharp `6 → 2^{Ω(n)}` multilinear `ΣΠΣ` vs. ROABP phase transition over every `[Field F]`
     (`kns16_direction1_sharp_phase_transition`);
   - Klivans–Spielman modular Kronecker isolation (`ks01_prime_mod_isolation`).
2. **AFSSV '16 §2 Core (`AFSSV16ReadKOABPCore`):**
   - Characteristic-free `evalDim` and boolean `evalMatrix` rank bounds from `gapCount`,
     gap-bounded compilation to width-`w^(2*k)` ROABP (`afssv16_lemma_2_10`), `k`-pass compilation
     (`afssv16_lemma_2_6`), and width-`2` 2-pass varying-order OABP for `P_n` (`polyPnTwoPassOABP`).
3. **AFSSV '16 §§3–4 Lower Bounds (`AFSSV16SumROABPAndReadKLowerBounds`):**
   - Repaired Theorem 3.2 sum-of-`c`-ROABPs lower bound for `P_n` over every field with
     `2 * n < |E|` (`afssv16_theorem_3_2`, `afssv16_theorem_3_2_real`);
   - Multilinear `ΣΠΣ` upper bound (`qnDepth3Circuit_spec`) and characteristic-free exponential
     read-`k` OABP width lower bound `2^(3*n) ≤ w^(40*k*(20*k^2)^k)` for `Q_n` over EVERY `[Field F]`
     (`afssv16_theorem_4_4`, `afssv16_theorem_4_4_real`).
4. **AFSSV '16 §5 & Inlined `GG '20` PIT (`AFSSV16InterleavingAndReadKPIT`):**
   - Iterated Erdős–Szekeres (`afssv16_lemma_5_5`), `3^(k*(k-1)/2)` regularly-interleaving pruning
     (`afssv16_corollary_5_10`), mixed-block `gapCount ≤ k` (`afssv16_lemma_5_11`), and extension-field
     compilation (`afssv16_corollary_5_14`);
   - Inlined `GG '20` Lemmas 8–9 basis isolation and explicit quasipolynomial order-oblivious ROABP
     and `k`-pass hitting sets (`gg20_roabp_hitting_set_spec`, `afssv16_corollary_5_1`);
   - Zero-calculus rational/real Bernoulli Lemma 5.16 (`afssv16_lemma_5_16_bernoulli_rat`,
     `afssv16_lemma_5_16`) and order-aware subexponential read-`k` OABP hitting sets over arbitrary
     characteristic (`afssv16_theorem_5_15`). -/
theorem afssv16_readk_oabp_master_atlas :
    -- (1) Live anchors: Nisan ROABP LB, KNS '16 6 -> 2^{Ω(n)} phase transition, KS '01 isolation
    ((∀ {F : Type} [Field F] {m w : Nat} (B : ROABP F (2 * m) w),
        B.order = VarOrder.id (2 * m) →
        (∀ a : Fin (2 * m) → Bool,
          MvPolynomial.eval (boolVec a) (pairEqPoly m F) = MvPolynomial.eval (boolVec a) B.toMvPoly) →
        2 ^ m ≤ B.width ∧ 2 ^ m ≤ B.size) ∧
      (∀ (F : Type) [Field F],
        (∀ (n : Nat) (C : Depth3SPSCircuit F n),
          IsMultilinearSPS C → C.topFanIn ≤ 2 →
          (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) →
          ∃ B : ROABP F n 6, B.toMvPoly = C.toMvPoly) ∧
        (∀ k : Nat,
          let n := 3 * 2 ^ (k + 1)
          ∃ C : Depth3SPSCircuit F (2 * n),
            C.topFanIn = 3 ∧ IsMultilinearSPS C ∧
            (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) ∧
            C.wireCount = 3 + 12 * n ∧ HasSuperpositionBaseSets C 2 ∧
            ∀ (w : Nat) (B : ROABP F (2 * n) w), B.toMvPoly = C.toMvPoly → 2 ^ (n / 360) ≤ w)) ∧
      (∀ {n d s : Nat} {M : Finset (Fin n →₀ Nat)},
        M.card ≤ s → (∀ m ∈ M, ∀ i : Fin n, m i ≤ d) →
        ∃ p ∈ Nat.primesLE (ks01KroneckerPrimeBound n d s),
          p.Prime ∧ p ≤ ks01KroneckerPrimeBound n d s ∧
          IsIsolatingWeight (modKroneckerWeight n d p) M)) ∧
    -- (2) Module 1: gapCount evalDim/evalMatrix rank, Lemma 2.10, Lemma 2.6, 2-pass P_n
    ((∀ {F : Type} [Field F] {n L w k : Nat} (B : ReadKOABP F n L w) (σ : VarOrder n) (i : Nat),
        gapCount (roabpPrefixSet σ i) B.readSeq ≤ k →
        evalDim F (roabpPrefixSet σ i) B.toMvPoly ≤ w ^ (2 * k) ∧
        (evalMatrix σ (t := i) B.toMvPoly).rank ≤ w ^ (2 * k)) ∧
      (∀ {F : Type} [Field F] {n L w k d : Nat} (B : ReadKOABP F n L w) (σ : VarOrder n),
        (∀ i : Nat, i ≤ n → gapCount (roabpPrefixSet σ i) B.readSeq ≤ k) →
        IsIndivDegLe B.toMvPoly (k * d) →
        ∃ B' : ROABP F n (w ^ (2 * k)),
          B'.order = σ ∧ B'.toMvPoly = B.toMvPoly ∧ B'.maxLayerLen ≤ k * d + 1) ∧
      (∀ (F : Type) [CommRing F] (n : Nat),
        IsKPassVarying (polyPnTwoPassOABP F n).readSeq 2 ![rowMajorOrder n, colMajorOrder n] ∧
        (∀ ℓ : Fin (2 * (n * n)), ((polyPnTwoPassOABP F n).layers ℓ).length = 2) ∧
        (polyPnTwoPassOABP F n).toMvPoly = polyPn F n)) ∧
    -- (3) Module 2: Repaired Theorem 3.2 (P_n vs sum of c ROABPs) & Theorems 4.3-4.4 (Q_n vs read-k OABP)
    ((∀ {F : Type} [Field F] {n c w : Nat},
        1 ≤ c → ∀ (E : Finset F), 2 * n < E.card →
        ∀ (Bs : Fin c → ROABP F (n * n) w),
          polyPn F n = (∑ j : Fin c, (Bs j).toMvPoly) →
          1 ≤ w ∧
          3 * (n - c) ≤ (4 ^ c - 1) * (Nat.clog 2 (w + 1)) ^ 2 ∧
          (2 : ℝ) ^ Real.sqrt ((3 * ((n - c : Nat) : ℝ)) / ((4 ^ c - 1 : Nat) : ℝ)) ≤
            2 * (w : ℝ)) ∧
      (∀ (F : Type) [Field F] (n : Nat),
        (qnDepth3Circuit F n).toMvPoly = polyQn F n ∧
        IsMultilinearSPS (qnDepth3Circuit F n) ∧
        (qnDepth3Circuit F n).topFanIn = n ∧
        (qnDepth3Circuit F n).wireCount = n * (3 * n + 3)) ∧
      (∀ {F : Type} [Field F] {n L w k : Nat}, 1 ≤ k → 10 * k ≤ n →
        ∀ (B : ReadKOABP F (3 * n) L w),
          IsReadK B.readSeq k → B.toMvPoly = polyQn F n →
          1 ≤ w ∧
          2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k ^ 2) ^ k) ∧
          (2 : ℝ) ^ ((3 * (n : ℝ)) / ((40 * k * (20 * k ^ 2) ^ k : Nat) : ℝ)) ≤ (w : ℝ))) ∧
    -- (4) Module 3: Interleaving pruning, inlined GG '20 ROABP & k-pass PIT, Lemma 5.16, & Thm 5.15
    ((∀ {n k : Nat} (hk : 1 ≤ k) (occur : Fin n → Fin k → Nat),
        IsValidOccurMap occur → ∀ X : Finset (Fin n),
          let ord : Fin n → Nat := fun v => occur v ⟨0, hk⟩
          ∃ X' : Finset (Fin n), X' ⊆ X ∧
            X.card ≤ X'.card ^ (2 ^ (k - 1)) ∧
            IsIncRead occur X' ord ⟨0, hk⟩ ∧
            IsPerReadMonotone occur X' ord) ∧
      (∀ {n k : Nat} {occur : Fin n → Fin k → Nat},
        IsValidOccurMap occur → ∀ {X : Finset (Fin n)} {ord : Fin n → Nat},
          IsPerReadMonotone occur X ord →
          ∃ X' : Finset (Fin n), X' ⊆ X ∧
            X.card ≤ 3 ^ (k * (k - 1) / 2) * X'.card ∧
            IsPerReadMonotone occur X' ord ∧
            IsKRegularlyInterleaving occur X') ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n L w k d : Nat} (EvalPts : Finset F),
        ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card →
        let H := ggRoabpHittingSet n (w ^ (2 * k)) (k * d) EvalPts
        H.card ≤ (Nat.primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))).card ^ ggDepth n *
          EvalPts.card ∧
        ∀ (B : ReadKOABP F n L w) (σ : VarOrder n),
          IsKPass B.readSeq k σ →
          (∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) →
          B.toMvPoly ≠ 0 →
          ∃ a ∈ H, MvPolynomial.eval a B.toMvPoly ≠ 0) ∧
      (∀ {q : Nat}, 2 ≤ q → ∀ {r x : ℝ}, 1 ≤ r → 1 ≤ x →
        (1 - 1 / (q : ℝ)) / r ≤
          x ^ (1 - 1 / (q : ℝ)) - (x - x ^ (1 / (q : ℝ)) / r) ^ (1 - 1 / (q : ℝ))) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n L w k d : Nat}, 1 ≤ k →
        ∀ (readSeq : Fin L → Fin n), IsExactReadK readSeq k →
        ∀ (EvalPts : Finset F), ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card →
        ∃ (H : Finset (Fin n → F)) (t : Nat),
          (t : ℝ) ≤ 2 * (3 ^ (k * (k - 1) / 2) : ℝ) * (n : ℝ) ^ (1 - 1 / (2 ^ (k - 1) : ℝ)) ∧
          H.card ≤ ((Nat.primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))).card ^ ggDepth n *
            EvalPts.card) ^ t ∧
          ∀ B : ReadKOABP F n L w,
            B.readSeq = readSeq →
            (∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) →
            B.toMvPoly ≠ 0 →
            ∃ a ∈ H, MvPolynomial.eval a B.toMvPoly ≠ 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro F _ m w B hord hagree
    exact roabp_exp_width_lower_bound B hord hagree
  · intro F _
    have hkns := kns16_direction1_sharp_phase_transition F
    exact ⟨hkns.1, hkns.2.1⟩
  · intro n d s M hcard hdeg
    exact ks01_prime_mod_isolation hcard hdeg
  · intro F _ n L w k B σ i hgap
    exact ⟨evalDim_le_of_gapCount B (roabpPrefixSet σ i) hgap,
      evalMatrix_rank_le_of_gapCount B σ i hgap⟩
  · intro F _ n L w k d B σ hgap hindiv
    exact afssv16_lemma_2_10 B σ hgap hindiv
  · intro F _ n
    exact ⟨polyPnTwoPassOABP_isKPassVarying F n, polyPnTwoPassOABP_layerLen F n,
      polyPnTwoPassOABP_toMvPoly F n⟩
  · intro F _ n c w hc1 E hE Bs hsum
    have h32 := afssv16_theorem_3_2 E hE Bs hsum
    exact ⟨h32.1, h32.2, afssv16_theorem_3_2_real hc1 E hE Bs hsum⟩
  · intro F _ n
    exact qnDepth3Circuit_spec F n
  · intro F _ n L w k hk hn B hread hpoly
    have h44 := afssv16_theorem_4_4 B hread hpoly hk hn
    exact ⟨h44.1, h44.2, afssv16_theorem_4_4_real B hread hpoly hk hn⟩
  · intro n k hk occur hval X
    exact afssv16_lemma_5_5 hk occur hval X
  · intro n k occur hval X ord hmono
    exact afssv16_corollary_5_10 hval hmono
  · intro F _ _ n L w k d EvalPts hEval
    exact afssv16_corollary_5_1 EvalPts hEval
  · intro q hq r x hr hx
    exact afssv16_lemma_5_16 hq hr hx
  · intro F _ _ n L w k d hk readSeq hExact EvalPts hEval
    exact afssv16_theorem_5_15 hk readSeq hExact EvalPts hEval

/-! ## Section 3: Unconditional Five-Barriers Synthesis & Isolated `Peano` Capstone -/

/-- **Unconditional AFSSV '16 & Five-Barriers Grand Synthesis (Zero Consistency Assumptions):**
Unifies the AFSSV '16 / GG '20 read-`k` OABP lower bounds (`P_n`, `Q_n`), explicit quasipolynomial
`k`-pass and subexponential read-`k` PIT hitting sets, and concrete errata witnesses with the
unconditional barrier syntheses across Relativization, Boolean Natural Proofs, Algebrization,
Bounded Arithmetic (`V⁰`, `VTC⁰`, `VNC¹`), and Algebraic Natural Proofs (zero `Peano` assumption). -/
theorem afssv16_five_barriers_grand_synthesis :
    -- (1) AFSSV '16 exponential read-`k` OABP lower bound & sum-of-ROABPs separation
    ((∀ {F : Type} [Field F] {n L w k : Nat}, 1 ≤ k → 10 * k ≤ n →
        ∀ (B : ReadKOABP F (3 * n) L w),
          IsReadK B.readSeq k → B.toMvPoly = polyQn F n →
          2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k ^ 2) ^ k)) ∧
      (∀ {F : Type} [Field F] {n c w : Nat} (E : Finset F),
        2 * n < E.card →
        ∀ (Bs : Fin c → ROABP F (n * n) w),
          polyPn F n = (∑ j : Fin c, (Bs j).toMvPoly) →
          3 * (n - c) ≤ (4 ^ c - 1) * (Nat.clog 2 (w + 1)) ^ 2)) ∧
    -- (2) Inlined GG '20 `k`-pass & AFSSV '16 Algorithm 1 read-`k` PIT + errata witnesses
    ((∀ {F : Type} [Field F] [DecidableEq F] {n L w k d : Nat}, 1 ≤ k →
        ∀ (readSeq : Fin L → Fin n), IsExactReadK readSeq k →
        ∀ (EvalPts : Finset F), ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card →
        ∃ (H : Finset (Fin n → F)) (t : Nat),
          (t : ℝ) ≤ 2 * (3 ^ (k * (k - 1) / 2) : ℝ) * (n : ℝ) ^ (1 - 1 / (2 ^ (k - 1) : ℝ)) ∧
          H.card ≤ ((Nat.primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))).card ^ ggDepth n *
            EvalPts.card) ^ t ∧
          ∀ B : ReadKOABP F n L w,
            B.readSeq = readSeq →
            (∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) →
            B.toMvPoly ≠ 0 →
            ∃ a ∈ H, MvPolynomial.eval a B.toMvPoly ≠ 0) ∧
      (15 < 2 ^ Nat.sqrt ((Nat.clog 2 (15 + 1)) ^ 2) ∧
        ggWeight 2 1 (ggRadix 2 1 2) 1 (fun _ => 2) 1 = 5)) ∧
    -- (3) Unconditional five classical, algebraic, & bounded-arithmetic barriers
    (PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P_b : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  let hw := afssv16_concrete_errata_and_circuit_witnesses
  let h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  let hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  ⟨⟨fun hk hn B hread hpoly => (afssv16_theorem_4_4 B hread hpoly hk hn).2,
    fun E hE Bs hsum => (afssv16_theorem_3_2 E hE Bs hsum).2⟩,
   ⟨fun hk readSeq hExact EvalPts hEval => afssv16_theorem_5_15 hk readSeq hExact EvalPts hEval,
    ⟨hw.1.2.2, hw.2.1.2.2.1⟩⟩,
   ⟨h5.1.2.2.2, h5.1.2.1, h5.1.2.2.1.2, h5.2.2.2.2.2.1, hv.1.2.2.2.2.2, hv.1.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone (`afssv16_readk_oabp_peano_capstone`):**
Combines `afssv16_five_barriers_grand_synthesis` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem afssv16_readk_oabp_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {F : Type} [Field F] {n L w k : Nat}, 1 ≤ k → 10 * k ≤ n →
      ∀ (B : ReadKOABP F (3 * n) L w),
        IsReadK B.readSeq k → B.toMvPoly = polyQn F n →
        2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k ^ 2) ^ k)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n L w k d : Nat}, 1 ≤ k →
      ∀ (readSeq : Fin L → Fin n), IsExactReadK readSeq k →
      ∀ (EvalPts : Finset F), ggMaxDeg n (w ^ (2 * k)) (k * d) < EvalPts.card →
      ∃ (H : Finset (Fin n → F)) (t : Nat),
        (t : ℝ) ≤ 2 * (3 ^ (k * (k - 1) / 2) : ℝ) * (n : ℝ) ^ (1 - 1 / (2 ^ (k - 1) : ℝ)) ∧
        H.card ≤ ((Nat.primesLE (ggPrimeBound n (w ^ (2 * k)) (k * d))).card ^ ggDepth n *
          EvalPts.card) ^ t ∧
        ∀ B : ReadKOABP F n L w,
          B.readSeq = readSeq →
          (∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) →
          B.toMvPoly ≠ 0 →
          ∃ a ∈ H, MvPolynomial.eval a B.toMvPoly ≠ 0) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let h5 := afssv16_five_barriers_grand_synthesis
  ⟨h5.1.1, h5.2.1.1, ⟨hg.1.1.1, hg.1.1.2.2.2.2.2.2⟩, hg.2.2.2.1, hg.2.2.2.2.2.1⟩

end PNP.ReadKOABPLowerBoundsAndPITAtlas
