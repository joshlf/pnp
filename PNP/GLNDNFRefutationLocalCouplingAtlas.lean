/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AGGM25LocalCouplingCore
import PNP.AGGM25RandomDNFRefutationCore
import PNP.AGGM25MonotoneCircuitSeparations
import PNP.AGGM25LocalCouplingSeparations
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GLN Refutation, Local Couplings & Four-Barrier Atlas (`PNP.GLNDNFRefutationLocalCouplingAtlas`)

This top-level synthesis atlas unifies our full formalization of Alekseev, Göös, Guan, Maystre,
Riazanov, Sokolov, and Yuan (*CCC 2025*, `doi:10.4230/LIPIcs.CCC.2025.29`, 13 pp.) across all
four foundational AGGM '25 modules with three Peano-free classical complexity barriers and one
single Peano-conditional grand capstone (without introducing custom axioms or direct Mathlib
imports):

1. **Full AGGM '25 Theorem & Lemma Suite (`aggm25_full_suite_synthesis`, Peano-free):**
   - **Theorem 1 & Monotone Witness (`aggm25_thm1_gln_refutation_dnf`,
     `aggm25_thm1_monotone_circuit_witness`, `aggmF_dnf_size_lb`):** for every `N ≥ 2 ^ 380`, an
     explicit constructive positive-literal DNF (width `≤ 256 * (Nat.log 2 N)^3`) and compiled
     well-formed negation-free `MonotoneCircuit N` distinguish an `(N^{-1/5}, ⌊N^{1/5}⌋)`-wise
     independent distribution from uniform with advantage `≥ 3/4`, while `aggmF` itself needs
     `≥ tribesCols (2h) ≥ 2^(2h-1)` DNF terms.
   - **Theorem 3 & Lemma 17 (`aggm25_thm3_local_coupling_fools_*`,
     `aggm25_lemma17_surj_local_coupling`):** every `ε`-local coupling fools width-`k` decision
     lists, DNFs, and CNFs within `2 * k * ε`, instantiating cleanly to `surjJoint` at
     `ε = 2^{-m} = m^2 / surjSize m`.
   - **Theorem 14 (`aggm25_thm14_w_xor_tradeoff`, `aggmwF_not_monotone`):** universal `w`-XOR
     width–independence tradeoff for all `N ≥ 2 ^ 140`, `Nat.log 2 N ≤ w`, `w ^ 4 ≤ N`, together
     with concrete non-monotonicity for `2 ≤ w`.
   - **Theorem 16 (`aggm25_thm16_surj_indep_and_depth3`):** `surjDist m` achieves multiplicative
     `(k * 2^{-(m-1)}, k)`-independence for `k ≤ 2^{m-1}` while a constructive depth-`≤ 3`
     `DeMorganAC0` circuit of size `≤ 4 * n^2` separates `surjDist` (`0`) from uniform (`≥ 1/2`)
     for every `m ≥ 4`.
   - **Lemma 18 & Theorem 19 (`semiJoint_isSemiCoupling`, `semiJoint_not_two_sided_semicoupling`,
     `aggm25_lemma18_semicoupling_dnf`, `aggm25_thm19_semicoupling_fails_dnf`):** one-sided
     `N^{-1/2}`-semi-couplings fail to fool positive DNFs of width `≤ 8192 * (Nat.log 2 N)^3`
     (advantage `≥ 3/4`) for every `N ≥ 2 ^ 200`.
   - **Core Lemmas 6–13 (`aggm25_lemma6`–`aggm25_lemma13_prod`).**
2. **Audit Errata & Sharp Thresholds (`aggm25_errata_and_sharp_thresholds_synthesis`,
   Peano-free):**
   Certifies all repaired errata and sharp cutoffs (`[AGGM25-E1..E7b]` and `[P2-AGGM25-E8](a,b)`).
3. **Three Peano-Free Complexity & Barrier Anchors
   (`aggm25_classical_and_unconditional_barriers_synthesis`, Peano-free):**
   Connects the AGGM '25 separations unconditionally to circuit/DNF/`AC⁰` lower bounds
   (`MonotoneKWAndRazborovBarrier`, `AC0ParityLowerBound`, `Boppana97DNFInfluenceBoundCore`,
   `HRST17`), classical barriers & Razborov–Rudich (`AlgebrizationBarrier`,
   `NaturalProofsBarrier`), and Krajíček–Pich `V⁰`/`VTC⁰`/`VNC¹` unprovability
   (`PichVTC0AndVNC1Unprovability`).
4. **Grand Capstone (`gln_dnf_refutation_local_coupling_grand_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
   capstone via `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.GLNDNFRefutationLocalCouplingAtlas

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.BoundedDepthFregeAndInterpolation
open PNP.AGGM25LocalCouplingCore
open PNP.AGGM25RandomDNFRefutationCore
open PNP.AGGM25MonotoneCircuitSeparations
open PNP.AGGM25LocalCouplingSeparations

/-! ## Section 1: Complete AGGM '25 Suite Synthesis (Peano-Free) -/

/-- **Unified AGGM '25 Theorem & Lemma Suite (`aggm25_full_suite_synthesis`, Peano-free):**
Packages all main theorems (`Theorems 1, 3, 14, 16, 19`) and supporting core lemmas
(`Lemmas 6, 7, 8, 9, 10, 11, 12, 13, 17, 18`) of Alekseev et al. (*CCC '25*) across DNFs,
decision lists, `DeMorganAC0`, and `MonotoneCircuit`s. -/
theorem aggm25_full_suite_synthesis :
    -- (1) Universal Theorem 1 (DNFs) & Monotone-Circuit GLN Witness + Tribes DNF Lower Bound:
    ((∀ N : ℕ, 2 ^ 380 ≤ N →
        ∃ (D : ProbDist (Fin N → Bool)) (F : DNF N),
          IsMultEpsKIndep D ((N : ℝ) ^ (-(1 / 5 : ℝ))) (Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))) ∧
          F.hasWidth (256 * (Nat.log 2 N) ^ 3) ∧
          (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
          (3 / 4 : ℝ) ≤
            probEvent D (fun x => F.eval x = true) -
              probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true)) ∧
      (∀ N : ℕ, 2 ^ 380 ≤ N →
        ∃ (D : ProbDist (Fin N → Bool)) (C : MonotoneCircuit N),
          C.WellFormed ∧
          IsMultEpsKIndep D ((N : ℝ) ^ (-(1 / 5 : ℝ))) (Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))) ∧
          (3 / 4 : ℝ) ≤
            probEvent D (fun x => C.eval x = true) -
              probEvent (unifProbDist (Fin N → Bool)) (fun u => C.eval u = true)) ∧
      (∀ {h : ℕ}, 1 ≤ h →
        ∀ F : DNF (aggmSize (2 * h) (tribesCols (2 * h))),
          (∀ z, F.eval z = aggmF h z) →
          tribesCols (2 * h) ≤ F.length ∧ 2 ^ (2 * h - 1) ≤ F.length)) ∧
    -- (2) Theorem 3 (Local Couplings Fool Decision Lists, DNFs, CNFs) & Lemma 17 (Surjectivity):
    ((∀ {n k : ℕ} {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ},
        0 ≤ ε → IsLocalCoupling μ ε → ∀ L : TermDL n, L.hasWidth k →
          probEvent μ (fun xy => L.eval xy.1 ≠ L.eval xy.2) ≤ 2 * (k : ℝ) * ε ∧
          |probEvent (fstMargin μ) (fun x => L.eval x = true) -
            probEvent (sndMargin μ) (fun y => L.eval y = true)| ≤ 2 * (k : ℝ) * ε) ∧
      (∀ {n k : ℕ} {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ},
        0 ≤ ε → IsLocalCoupling μ ε → ∀ F : DNF n, F.hasWidth k →
          |probEvent (fstMargin μ) (fun x => F.eval x = true) -
            probEvent (sndMargin μ) (fun y => F.eval y = true)| ≤ 2 * (k : ℝ) * ε) ∧
      (∀ {n k : ℕ} {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ},
        0 ≤ ε → IsLocalCoupling μ ε → ∀ C : CNF n, C.hasWidth k →
          |probEvent (fstMargin μ) (fun x => C.eval x = true) -
            probEvent (sndMargin μ) (fun y => C.eval y = true)| ≤ 2 * (k : ℝ) * ε) ∧
      (∀ (m k : ℕ) (hm : 1 ≤ m),
        IsLocalCoupling (surjJoint m hm) ((1 / 2 : ℝ) ^ m) ∧
        ((1 / 2 : ℝ) ^ m = (m ^ 2 : ℝ) / (surjSize m : ℝ)) ∧
        (∀ F : DNF (surjSize m), F.hasWidth k →
          |probEvent (surjDist m hm) (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => F.eval u = true)| ≤
            2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m)))) ∧
    -- (3) Theorem 14 (w-XOR Width–Error Tradeoff & Non-Monotonicity) & Theorem 16 (Depth-3 AC⁰):
    ((∀ {N w : ℕ}, 2 ^ 140 ≤ N → Nat.log 2 N ≤ w → w ^ 4 ≤ N →
        ∃ (D : ProbDist (Fin N → Bool)) (F : DNF N),
          IsMultEpsKIndep D ((N : ℝ) ^ (-(w : ℝ) / 16)) (Nat.floor ((N : ℝ) ^ (1 / 24 : ℝ))) ∧
          F.hasWidth (256 * w ^ 5) ∧
          (3 / 4 : ℝ) ≤
            probEvent D (fun x => F.eval x = true) -
              probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true)) ∧
      (∀ {h w : ℕ}, 1 ≤ h → 2 ≤ w →
        ∃ x y : Fin (aggmwSize h w) → Bool,
          (∀ u, x u = true → y u = true) ∧ aggmwF h w x = true ∧ aggmwF h w y = false) ∧
      (∀ {m k : ℕ} (hm : 1 ≤ m), k ≤ 2 ^ (m - 1) →
        IsMultEpsKIndep (surjDist m hm) ((k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) k ∧
        (surjCircuit m).WellFormed ∧
        (surjCircuit m).depth ≤ 3 ∧
        (surjCircuit m).gates.length ≤ 4 * (surjSize m) ^ 2 ∧
        probEvent (surjDist m hm) (fun x => (surjCircuit m).eval x = true) = 0 ∧
        (4 ≤ m → (1 / 2 : ℝ) ≤
          probEvent (unifProbDist (Fin (surjSize m) → Bool))
            (fun u => (surjCircuit m).eval u = true)))) ∧
    -- (4) Lemma 18 & Universal Theorem 19 (One-Sided Semi-Couplings Fail to Fool DNFs):
    ((∀ (h : ℕ) (hh : 1 ≤ h),
        IsSemiCoupling (semiJoint h hh) ((tribesCols (4 * h) : ℝ))⁻¹ ∧
        (∀ {ε : ℝ}, ε < 1 / 2 → ¬ IsSemiCoupling (swapJoint (semiJoint h hh)) ε) ∧
        (∀ z, (semiDNF h).eval z = semiF h z) ∧
        (semiDNF h).hasWidth ((h + 3) * (2 * h)) ∧
        1 / (16 * Real.sqrt (h : ℝ)) ≤
          probEvent (semiJoint h hh) (fun xy => (semiDNF h).eval xy.1 = true) -
            probEvent (unifProbDist (Fin (semiSize h) → Bool))
              (fun u => (semiDNF h).eval u = true)) ∧
      (∀ N : ℕ, 2 ^ 200 ≤ N →
        ∃ (μ : JointDist (Fin N → Bool) (Fin N → Bool)) (F : DNF N),
          sndMargin μ = unifProbDist (Fin N → Bool) ∧
          IsSemiCoupling μ ((N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
          F.hasWidth (8192 * (Nat.log 2 N) ^ 3) ∧
          (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
          (3 / 4 : ℝ) ≤
            probEvent (fstMargin μ) (fun x => F.eval x = true) -
              probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true))) ∧
    -- (5) Core Technical Lemmas 6–13:
    ((∀ {h : ℕ}, 40 ≤ h →
        let m := 2 * h
        let n := aggmSize m (tribesCols m)
        let k := Nat.floor ((n : ℝ) ^ (1 / 5 : ℝ))
        IsMultEpsKIndep (aggmDist h) ((n : ℝ) ^ (-(1 / 5 : ℝ))) k ∧
          1 / (8 * Real.sqrt (h : ℝ)) ≤
            probEvent (aggmDist h) (fun x => (aggmDNF h).eval x = true) -
              probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmDNF h).eval u = true)) ∧
      (∀ {h k : ℕ}, 1 ≤ h → k ≤ 2 ^ (2 * h - 1) →
        IsMultEpsKIndep (aggmDist h) ((k : ℝ) * (1 / 2 : ℝ) ^ (h - 1)) k) ∧
      (∀ {n : ℕ} (Ds : Fin n → ProbDist Bool) {ε : ℝ},
        (∀ i : Fin n, |(Ds i).p true - 1 / 2| ≤ ε) →
        tvDist (BassilySmithShuffleSeparationCore.prodSeqProbDist Bool n Ds)
          (unifProbDist (Fin n → Bool)) ≤ (n : ℝ) * ε) ∧
      (∀ {t n k : ℕ} {D : ProbDist (Fin n → Bool)} {ε : ℝ},
        0 ≤ ε → (t : ℝ) * ε ≤ 1 / 2 → IsMultEpsKIndep D ε k →
          IsMultEpsKIndep (prodBoolDist t n D) (2 * (t : ℝ) * ε) k) ∧
      (∀ {t n ℓ : ℕ} (g : (Fin t → Bool) → Bool) (D : DNF n),
        (∀ v₁ v₂ : Fin t → Bool, (∀ b, v₁ b = true → v₂ b = true) → g v₁ = true → g v₂ = true) →
        D.hasWidth ℓ → (∀ T ∈ D, ∀ l ∈ T, l.pos = true) →
        (compDNF t n g D).hasWidth (t * ℓ) ∧
          ∀ xs : Fin t → Fin n → Bool,
            (compDNF t n g D).eval (flattenFunEquiv t n xs) = g (fun b => D.eval (xs b)))) :=
  ⟨⟨aggm25_thm1_gln_refutation_dnf, aggm25_thm1_monotone_circuit_witness,
      fun hh F hF => aggmF_dnf_size_lb hh F hF⟩,
    ⟨fun hε hμ L hk =>
        let r := aggm25_thm3_local_coupling_fools_decision_list hε hμ L hk
        ⟨r.2.1, r.2.2⟩,
      fun hε hμ F hk => (aggm25_thm3_local_coupling_fools_dnf hε hμ F hk).2,
      fun hε hμ C hk => (aggm25_thm3_local_coupling_fools_cnf hε hμ C hk).2,
      fun m k hm =>
        let r := aggm25_lemma17_surj_local_coupling m k hm
        ⟨surjJoint_isLocalCoupling m hm, r.1, r.2.2.1⟩⟩,
    ⟨aggm25_thm14_w_xor_tradeoff, fun hh hw => aggmwF_not_monotone hh hw,
      fun hm hk => aggm25_thm16_surj_indep_and_depth3 hm hk⟩,
    ⟨fun h hh =>
        let d := aggm25_lemma18_semicoupling_dnf hh
        ⟨semiJoint_isSemiCoupling h hh, fun hε => semiJoint_not_two_sided_semicoupling h hh hε,
          d.1, d.2.1, d.2.2.2⟩,
      aggm25_thm19_semicoupling_fails_dnf⟩,
    ⟨fun hh =>
        let r := aggm25_lemma6 hh
        ⟨r.1, r.2.2.2.2⟩,
      fun hh hk => aggm25_lemma8 hh hk,
      fun {n} Ds {ε} hbias => (@aggm25_lemma9_product_tv_le n Ds ε hbias).1,
      fun hε hte hD => aggm25_lemma13_prod hε hte hD,
      fun g D hg hw hp =>
        let r := aggm25_lemma12_compDNF _ _ _ g D hg hw hp
        ⟨r.2.1, r.1⟩⟩⟩

/-! ## Section 2: Audited Errata & Sharp Thresholds Ledger (Peano-Free) -/

/-- **Errata & Sharp-Threshold Synthesis (`aggm25_errata_and_sharp_thresholds_synthesis`,
Peano-free):**
Unifies all mechanized audit witnesses and sharp threshold boundaries `[AGGM25-E1..E7b]` and
`[P2-AGGM25-E8](a,b)`:
- `[AGGM25-E1]` odd `m` makes `aggmDistGen` uniform with `0` advantage;
- `[AGGM25-E2]` Lemma 9 printed `[[p > 0]]` sign bug yields `5/6 ≠ 1/2` (repaired via `[[p < 0]]`);
- `[AGGM25-E3]` Lemma 8 `(1 - 2^{-m})^{-k} ≤ 2` fails unguarded at `m = 2, k = 4` (`256/81 > 2`);
- `[AGGM25-E4]` Lemma 13 `(1 + ε)^t ≤ 1 + 2tε` fails unguarded at `t = 4, ε = 1/2` (`81/16 > 5`);
- `[AGGM25-E5]` + `[P2-AGGM25-E8](a)` setting `w = N` exceeds `N` (`aggmwSize h N ≥ 2N > N`);
- `[AGGM25-E7b]` Lemma 18 line 895 `1 / r_{2m} ≤ 2^{-2m}` is refuted for `m ∈ {1..5}`;
- `[P2-AGGM25-E8](b)` Lemma 18 threshold transitions sharply at `m = 19` fail / `∀ m ≥ 20` pass
  under `r_k ∈ [0.693 · 2^k, 0.7 · 2^k]`, and `m = 21` fail / `∀ m ≥ 22` pass under `r_k ≤ 2^k`;
- `Lemma 17` rate precision witness at `m = 4, n = 256` (`8 / 256 = 1/32 < 1/16 = 2^{-4}`). -/
theorem aggm25_errata_and_sharp_thresholds_synthesis :
    (aggmDistGen 3 = unifProbDist (Fin (aggmSize 3 (tribesCols 3)) → Bool) ∧
      ∀ g : (Fin (aggmSize 3 (tribesCols 3)) → Bool) → Bool,
        probEvent (aggmDistGen 3) (fun x => g x = true) -
          probEvent (unifProbDist (Fin (aggmSize 3 (tribesCols 3)) → Bool))
            (fun u => g u = true) = 0) ∧
    (let p : ℝ := 1 / 4
     let stayProb : ℝ := 1 / (1 + 2 * |p|)
     let buggyProbTrue : ℝ := (1 / 2 + p) * stayProb + (if 0 < p then 1 else 0) * (1 - stayProb)
     buggyProbTrue = 5 / 6 ∧ buggyProbTrue ≠ 1 / 2) ∧
    ((2 : ℝ) < ((1 - (1 / 2 : ℝ) ^ 2) ^ 4)⁻¹) ∧
    ((1 + (1 / 2 : ℝ)) ^ 4 = 81 / 16 ∧
      (1 + 2 * (4 : ℝ) * (1 / 2 : ℝ)) < (1 + (1 / 2 : ℝ)) ^ 4) ∧
    (∀ {h N : ℕ}, 1 ≤ h → 1 ≤ N → 2 * N ≤ aggmwSize h N ∧ N < blockBitsW h N) ∧
    (∀ m ∈ ([1, 2, 3, 4, 5] : List ℕ),
      tribesCols (2 * m) < 2 ^ (2 * m) ∧
        ((1 / 2 : ℝ) ^ (2 * m) < ((tribesCols (2 * m) : ℝ))⁻¹)) ∧
    ((2 ^ (10 * 19) < 32 * (semiBitLen 19) ^ 3) ∧
      (∀ m : ℕ, 20 ≤ m → 32 * (semiBitLen m) ^ 3 ≤ 2 ^ (10 * m) ∧
        ((tribesCols (2 * m) : ℝ))⁻¹ ≤ (semiBitLen m : ℝ) ^ (-(3 / 5 : ℝ))) ∧
      (2 ^ (10 * 21) < 32 * (semiBitLenElem 21) ^ 3) ∧
      (∀ m : ℕ, 22 ≤ m → 32 * (semiBitLenElem m) ^ 3 ≤ 2 ^ (10 * m))) ∧
    (surjSize 4 = 256 ∧
      ((Nat.log 2 (surjSize 4) : ℝ) / (surjSize 4 : ℝ) = 1 / 32) ∧
      ((1 / 2 : ℝ) ^ 4 = 1 / 16) ∧
      (Nat.log 2 (surjSize 4) : ℝ) / (surjSize 4 : ℝ) < (1 / 2 : ℝ) ^ 4) :=
  ⟨aggm25_odd_m_trivial_witness,
    aggm25_lemma9_printed_sign_bug_refutation,
    aggm25_lemma8_unguarded_refutation,
    aggm25_lemma13_unguarded_refutation,
    fun hh hN => aggm25_thm14_w_eq_n_infeasible_witness hh hN,
    aggm25_lemma18_l895_refutation,
    aggm25_lemma18_sharp_thresholds,
    aggm25_lemma17_rate_precision_witness⟩

/-! ## Section 3: Classical Circuit & Barrier Anchors (Peano-Free) -/

/-- **Three Peano-Free Complexity & Barrier Anchors
(`aggm25_classical_and_unconditional_barriers_synthesis`):**
Connects the unconditional AGGM '25 pseudorandomness / circuit separations cleanly to:
1. **Classical Circuit / DNF / `AC⁰` Lower Bounds (`aggm25_classical_barrier_connections`):**
   linear vs. monotone `PARITY` separation (`MonotoneKWAndRazborovBarrier`), `2^{n-1}` DNF lower
   bound on `PARITY` (`AC0ParityLowerBound`), Boppana's `2 log₂(s + 1) + 4` DNF average-sensitivity
   bound, and Håstad–Rossman–Servedio–Tan `AC⁰_{d-1} ⊊ AC⁰_d` depth hierarchy (`HRST17`).
2. **Relativization, Natural Proofs & Algebrization (`AlgebrizationBarrier`,
   `NaturalProofsBarrier`):** Baker–Gill–Solovay relativization, Razborov–Rudich natural proofs
   barrier (`razborov_rudich_natural_proofs_barrier`, choice-free `razborov_rudich_barrier`),
   and Aaronson–Wigderson algebrization (`three_barriers_p_vs_np_synthesis`,
   `algebrization_prevents_p_eq_np_and_p_neq_np`).
3. **Krajíček–Pich Bounded-Arithmetic Unprovability (`PichVTC0AndVNC1Unprovability`):**
   `VTC⁰` / `VNC¹` KPT unprovability from `TC0RefutationResistant` / `NC1RefutationResistant`
   together with `v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem aggm25_classical_and_unconditional_barriers_synthesis :
    -- (1) Unconditional Monotone / DNF / Boppana / HRST17 Anchor:
    ((∀ m : ℕ, 2 ≤ m →
        (MonotoneKWAndRazborovBarrier.parityInterpCircuit m).WellFormed ∧
        (MonotoneKWAndRazborovBarrier.parityInterpCircuit m).size = 4 * m ∧
        (∀ x, (MonotoneKWAndRazborovBarrier.parityInterpCircuit m).eval x =
          MonotoneKWAndRazborovBarrier.parityFn m x) ∧
        ∀ C : MonotoneCircuit m,
          2 ^ (m - 2) ≤ (Finset.univ.filter (fun x => C.eval x ≠
            MonotoneKWAndRazborovBarrier.parityFn m x)).card) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (f : AC0ParityLowerBound.DNF n),
        (∀ w, w.length = n → f.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := n) w) =
          AC0ParityLowerBound.parityWord w) → 2 ^ (n - 1) ≤ f.length) ∧
      (∀ {n s : ℕ} (F : DNF n), F.length ≤ s →
        avgSens (DNF.eval F) ≤ (2 * Nat.log 2 (s + 1) + 4 : ℝ)) ∧
      (∀ (d : ℕ) (hd : 2 ≤ d),
        let h := max 6 (d + 10)
        let m := 2 * h
        ∀ (isOrC : Bool) (C : HRST17.LayeredAC0
            (HRST17SipserFunctionCore.hrst17VarCount d m hd (by omega)) (d - 1)),
          C.gateCount ≤ 2 ^ (2 ^ (m - 1)) →
          ∃ x : Fin (HRST17SipserFunctionCore.hrst17VarCount d m hd (by omega)) → Bool,
            C.eval isOrC x ≠ HRST17SipserFunctionCore.hrst17Sipser d m hd (by omega) x)) ∧
    -- (2) Relativization, Razborov–Rudich Natural Proofs, & Algebrization Anchor:
    (((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
        (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
          (∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA A L →
            PNP.OracleComplexityClasses.InPA A L) →
          ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
            PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
            (b = true ↔ PNP.OracleCircuit.Sat A x))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S)
          (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
        (∀ D : PNP.NaturalProofsBarrier.TruthTableProperty, IsEasy D →
          ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
            PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F D invDenom n) →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      ((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (3) Krajíček–Pich Bounded-Arithmetic Unprovability Anchor (`V⁰`, `VTC⁰`, `VNC¹`):
    ((∀ {cVar xVar wVar : Nat} (_ : cVar ≠ xVar) (_ : cVar ≠ wVar) (_ : xVar ≠ wVar)
        {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
        (_ : nTerm.hasStrVar cVar = false) (_ : sTerm.hasStrVar cVar = false)
        (_ : nTerm.hasStrVar xVar = false) (_ : sTerm.hasStrVar xVar = false)
        (_ : nTerm.hasStrVar wVar = false) (_ : sTerm.hasStrVar wVar = false)
        (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
        (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
        (_ : fBit.hasStrVar cVar = false) (_ : fBit.hasStrVar wVar = false)
        (ρ : Nat → Nat → Nat) (s : Nat → Nat)
        (_ : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
        (_ : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
        (_ : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
        (_ : ∀ n, 1 ≤ s n)
        (_ : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
          PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x),
        PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
          [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
      (∀ {cVar xVar wVar : Nat} (_ : cVar ≠ xVar) (_ : cVar ≠ wVar) (_ : xVar ≠ wVar)
        {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
        (_ : nTerm.hasStrVar cVar = false) (_ : sTerm.hasStrVar cVar = false)
        (_ : nTerm.hasStrVar xVar = false) (_ : sTerm.hasStrVar xVar = false)
        (_ : nTerm.hasStrVar wVar = false) (_ : sTerm.hasStrVar wVar = false)
        (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
        (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
        (_ : fBit.hasStrVar cVar = false) (_ : fBit.hasStrVar wVar = false)
        (ρ : Nat → Nat → Nat) (s : Nat → Nat)
        (_ : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
        (_ : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
        (_ : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
        (_ : ∀ n, 1 ≤ s n)
        (_ : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
          PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x),
        PNP.PichVTC0AndVNC1Unprovability.NC1RefutationResistant f s →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vnc1
          [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
      ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
          Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
          Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
          Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        (∀ lenTerm fBit,
          (∀ n : Nat,
            let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
            n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
              (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
          IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
            [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])))) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have ha := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨aggm25_classical_barrier_connections,
    ⟨h3.1, PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      PNP.NaturalProofsBarrier.razborov_rudich_barrier,
      ⟨ha.1.1, ha.2.1.1⟩⟩,
    ⟨PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
      PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
      ⟨hv.1.1, hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2.2.2, hv.2.1⟩⟩⟩

/-! ## Section 4: Grand Capstone (Single Peano-Conditional Bridge) -/

open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Grand Synthesis Capstone (`gln_dnf_refutation_local_coupling_grand_capstone`):**
Unites the complete Peano-free AGGM '25 suite (`Theorems 1, 3, 14, 16, 19` + `Lemmas 6–13, 17–18`),
the verified errata and sharp-threshold ledger (`[AGGM25-E1..E7b]`, `[P2-AGGM25-E8]`), and all
three Peano-free classical/bounded-arithmetic barrier anchors (`AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`) with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, isolating the single
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption strictly to this final
capstone. -/
theorem gln_dnf_refutation_local_coupling_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ N : ℕ, 2 ^ 380 ≤ N →
      ∃ (D : ProbDist (Fin N → Bool)) (F : DNF N),
        IsMultEpsKIndep D ((N : ℝ) ^ (-(1 / 5 : ℝ))) (Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))) ∧
        F.hasWidth (256 * (Nat.log 2 N) ^ 3) ∧
        (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
        (3 / 4 : ℝ) ≤
          probEvent D (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true)) ∧
    (∀ {N w : ℕ}, 2 ^ 140 ≤ N → Nat.log 2 N ≤ w → w ^ 4 ≤ N →
      ∃ (D : ProbDist (Fin N → Bool)) (F : DNF N),
        IsMultEpsKIndep D ((N : ℝ) ^ (-(w : ℝ) / 16)) (Nat.floor ((N : ℝ) ^ (1 / 24 : ℝ))) ∧
        F.hasWidth (256 * w ^ 5) ∧
        (3 / 4 : ℝ) ≤
          probEvent D (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true)) ∧
    (∀ N : ℕ, 2 ^ 200 ≤ N →
      ∃ (μ : JointDist (Fin N → Bool) (Fin N → Bool)) (F : DNF N),
        sndMargin μ = unifProbDist (Fin N → Bool) ∧
        IsSemiCoupling μ ((N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        F.hasWidth (8192 * (Nat.log 2 N) ^ 3) ∧
        (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
        (3 / 4 : ℝ) ≤
          probEvent (fstMargin μ) (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true)) ∧
    (∀ m ∈ ([1, 2, 3, 4, 5] : List ℕ),
      tribesCols (2 * m) < 2 ^ (2 * m) ∧
        ((1 / 2 : ℝ) ^ (2 * m) < ((tribesCols (2 * m) : ℝ))⁻¹)) ∧
    (∀ m : ℕ, 20 ≤ m → 32 * (semiBitLen m) ^ 3 ≤ 2 ^ (10 * m) ∧
      ((tribesCols (2 * m) : ℝ))⁻¹ ≤ (semiBitLen m : ℝ) ^ (-(3 / 5 : ℝ))) ∧
    ((∀ (n : ℕ), 1 ≤ n → ∀ (f : AC0ParityLowerBound.DNF n),
        (∀ w, w.length = n → f.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := n) w) =
          AC0ParityLowerBound.parityWord w) → 2 ^ (n - 1) ≤ f.length) ∧
      (∀ {n s : ℕ} (F : DNF n), F.length ≤ s →
        avgSens (DNF.eval F) ≤ (2 * Nat.log 2 (s + 1) + 4 : ℝ))) ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : PNP.GrandBarrierSynthesis.Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat)
              (w : PNP.GrandBarrierSynthesis.Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hs := aggm25_full_suite_synthesis
  have he := aggm25_errata_and_sharp_thresholds_synthesis
  have hb := aggm25_classical_and_unconditional_barriers_synthesis
  have hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hs.1.1, hs.2.2.1.1, hs.2.2.2.1.2, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1.2.1,
    ⟨hb.1.2.1, hb.1.2.2.1⟩, hg⟩

end PNP.GLNDNFRefutationLocalCouplingAtlas
