/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PSW25CatalyticCommAndF2RankCore
import PNP.PSW25FullRuzsaSzemerediEqualityCore
import PNP.PSW25DivisiveIndexingAndTC0Core
import PNP.BCKLS14CatalyticSpaceTheorem
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Catalytic Communication Complexity Atlas (`PSW '25`, `BCKLS '14`, & Complexity Barriers)

Master synthesis bridging all formal results from Edward Pyne, Nathan S. Sheffield, and
William Wang, *Catalytic Communication*, *ITCS 2025* (LIPIcs Vol. 325, pp. 79:1–79:24,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.79`) and *ECCC* TR24-188
(`https://eccc.weizmann.ac.il/report/2024/188/`), into `BCKLS '14` (`TC¹ ⊆ CL`),
`ThresholdAndNaturalProofsFrontier` (`InTC0`, `IP_2`, discrepancy natural proofs),
`PichVTC0AndVNC1Unprovability` (`VTC⁰` witnessed lower-bound collapse), `AlgebrizationBarrier`,
`NaturalProofsBarrier`, and `GrandBarrierSynthesis`.

All direct `Mathlib.*` imports are omitted; every foundational declaration is inherited from
the imported `PNP.*` modules. The Peano consistency assumption `[Entailment.Consistent Peano]`
is isolated exclusively to the final capstone theorem in `section PeanoCapstone`.
-/

namespace PNP.CatalyticCommunicationComplexityAtlas

open PNP.PSW25CatalyticCommAndF2RankCore
open PNP.PSW25FullRuzsaSzemerediEqualityCore
open PNP.PSW25DivisiveIndexingAndTC0Core

/-! ## Section 1: `PSW '25` `§1–§3` & `App. A–B` Foundations, `𝔽₂`-Rank, & `[F-PSW25-2..3]` -/

/-- **Atlas 1 (`PSW '25 §1–§3` Round Collapse, `𝔽₂`-Rank Characterization, & Harper Audit):**
Combines Propositions 1–3 (`r ≤ 2` collapse, `2^{min}` general upper bound, `CC_{3,1}(IP_n) ≤ n`),
repaired Lemma 6 (`[F-PSW25-3]` `1/(2^s + 1)`), Theorem 1 (`CC_{3,1}(f) = Θ(rk_{𝔽₂}(f))`),
the exponential `IP_n` vs `EQ_n` separation, and the `[F-PSW25-2]` explicit Claim-2/Footnote-3
counterexamples with repaired expansion above the sharp threshold `r₀ = 110`. -/
theorem psw25_foundations_and_f2_rank_atlas :
    (∀ {X Y : Type*} {f : X → Y → Bool} {s c : ℕ},
      HasCatProtocol f 1 s c → HasCatProtocol f 1 s 0) ∧
    (∀ {X Y : Type*} [Nonempty Y] {f : X → Y → Bool} {s c : ℕ},
      HasCatProtocol f 2 s c → HasCatProtocol f 2 s 0) ∧
    (∀ (n_a n_b : ℕ) (f : BitStr n_a → BitStr n_b → Bool),
      HasCatProtocol f 3 1 (2 ^ min n_a n_b)) ∧
    (∀ n : ℕ, HasCatProtocol (ipFn n) 3 1 n) ∧
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty Y]
        {f : X → Y → Bool} {s c : ℕ},
      HasCatProtocol f 3 s c →
      ∃ Q : SometimesOneWayProtocol X Y s c,
        open Classical in
        (2 ^ s + 1) * (Finset.univ.filter fun p : X × BitStr c =>
          Q.IsBad f p.1 p.2).card ≤ 2 ^ s * (Fintype.card X * 2 ^ c)) ∧
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Y → Bool),
      HasCatProtocol f 3 1 (f2Rank f) ∧
      (∀ c, HasCatProtocol f 3 1 c → f2Rank f ≤ 6 * c + 109) ∧
      (110 ≤ f2Rank f → ∀ c, HasCatProtocol f 3 1 c → f2Rank f ≤ 6 * c)) ∧
    (∀ n : ℕ,
      HasCatProtocol (ipFn n) 3 1 n ∧
      (∀ c, HasCatProtocol (eqFn n) 3 1 c → 2 ^ n ≤ 6 * c + 109) ∧
      (7 ≤ n → ∀ c, HasCatProtocol (eqFn n) 3 1 c → 2 ^ n ≤ 6 * c)) ∧
    ((extBoundary (initSeg 5 6)).card * 7 < (extBoundary (initSeg 5 7)).card * 6 ∧
      (1000 - 47 : ℕ) ≤ 10 * (2 * (47 + 1)) ∧ 47 < (1000 - 19) / 20 ∧
      Nat.choose 109 (109 / 22 - 1) ≤ 2 ^ (109 / 6) ∧
      2 ^ (110 / 6) < Nat.choose 110 (110 / 22 - 1) ∧
      ∀ {r : ℕ}, 110 ≤ r → ∀ S : Finset (BitStr r),
        S.Nonempty → S.card ≤ 2 ^ (r / 6) → 10 * S.card < (openNeighbors S).card) := by
  refine ⟨fun h => prop1_one_round_useless h, fun h => prop1_two_round_useless h,
    prop2_three_round_upper_bound, prop3_ip_protocol,
    fun h => lemma6_sometimes_one_way h, fun f => thm1_cc31_f2Rank_char f,
    separation_ip_vs_eq, ?_⟩
  exact ⟨footnote3_monotone_refuted_r5.1, claim2_l558_dropped_l_refuted.1,
    claim2_l558_dropped_l_refuted.2, threshold_109_fails_110_passes.1,
    threshold_109_fails_110_passes.2, fun hr S hne hle => repaired_claim2_expansion hr S hne hle⟩

/-! ## Section 2: `PSW '25` `§4` Full-RS Graphs, `EQ_n` Upper Bound, & Conditional Fox '11 Lower Bound -/

/-- **Atlas 2 (`PSW '25 §4` Equality, Full-RS Graphs, `[F-PSW25-1]`, `[F-PSW25-4]`, & Fox '11):**
Packages the `[F-PSW25-1]` `ℓ = 2^r` repair (`6 ∤ 2^r`, `k = 4` full-RS family), Theorem 2
(`CC_{3,2}(EQ_n) ≤ O(n log n)`), the `[F-PSW25-4]` Lemma 5 refutation and repaired `Ω(2^{c-2s})`
extraction, and Corollaries 1–2 connecting `EQ_n` catalytic communication with Fox '11 RS bounds
and dense bipartite Ruzsa–Szemerédi decompositions. -/
theorem psw25_eq_and_fullRS_atlas :
    ((∀ r : ℕ, ¬ (6 ∣ 2 ^ r)) ∧ (4 / 8 = 0 ∧ ¬ (6 ∣ 4)) ∧
      ∀ r : ℕ, 3 ≤ r →
        let ℓ := 2 ^ r
        let m := ℓ / 8
        ∃ (t : ℕ) (_ : 2 ^ (m / 2 + 2) ≤ t)
          (_ : Nonempty (FullRSBipartite (Fin ℓ → Fin ℓ) (Fin ℓ → Fin ℓ) 4 t)),
          Fintype.card (Fin ℓ → Fin ℓ) + Fintype.card (Fin ℓ → Fin ℓ) = 2 ^ (1 + r * ℓ)) ∧
    (∀ n : ℕ,
      ccCat (eqFn n) 3 2 ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4) ∧
      ∃ c : ℕ, c ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4) ∧
        HasCatProtocol (eqFn n) 3 2 c) ∧
    (∃ (M : Fin 32 → ℕ),
      (∀ i, M i = 11) ∧ 2 ^ (4 + 6) ≤ (2 ^ 1 + 1) * ∑ i, M i ∧
      ∀ i, M i < 2 ^ (6 - 2 * 1) ∧ 2 * M i < 2 ^ (6 - 1)) ∧
    (∀ {n s c : ℕ},
      HasCatProtocol (eqFn n) 3 s c →
      2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ c →
      2 * (2 ^ s + 1) ≤ 2 ^ n →
      1 ≤ 2 ^ c / (2 ^ (s + 1) * (2 ^ s + 1)) ∧
      1 ≤ 2 ^ n / (2 * (2 ^ s + 1)) ∧
      Nonempty (RSBipartite (BitStr c) (BitStr (c + s * (2 ^ s + 1)))
        (2 ^ c / (2 ^ (s + 1) * (2 ^ s + 1))) (2 ^ n / (2 * (2 ^ s + 1))))) ∧
    (∀ {tower : ℕ → ℕ},
      Fox11RSUpperBound tower →
      (∀ M : ℕ, ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → M ≤ tower N) →
      ∀ s gap : ℕ, ∃ n₀ : ℕ, ∀ n c : ℕ,
        n₀ ≤ n → HasCatProtocol (eqFn n) 3 s c → n + gap ≤ c) ∧
    (∀ s K : ℕ, 1 ≤ K →
      (∃ n₀ : ℕ, ∀ n, n₀ ≤ n → HasCatProtocol (eqFn n) 3 s (K * n)) →
      let α := 2 * (1 + 2 ^ (s * (2 ^ s + 1))) * (2 ^ (s + 1) * (2 ^ s + 1))
      let β := (1 + 2 ^ (s * (2 ^ s + 1))) * (4 * (2 ^ s + 1)) ^ K
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        ∃ (L R : Type) (_ : Fintype L) (_ : Fintype R) (_ : DecidableEq L) (_ : DecidableEq R)
          (r t : ℕ) (_G : RSBipartite L R r t),
          1 ≤ r ∧ 1 ≤ t ∧
          Fintype.card L + Fintype.card R ≤ α * r ∧
          Fintype.card L + Fintype.card R ≤ β * t ^ K) :=
  ⟨⟨lemma3_six_not_div_pow2, lemma3_ell4_degenerate, lemma3_pow2_fullRS⟩,
    fun n => ⟨ccCat_eqFn_le n, thm2_eq_3round_2clean_upper_bound n⟩,
    lemma5_claim_2c_minus_s_refuted,
    fun hc hcg hng => lemma5_repaired_catEq_to_rsGraph hc hcg hng,
    fun hFox htow s gap => cor1_eq_conditional_lower_bound hFox htow s gap,
    cor2_linear_eq_implies_dense_rs⟩

/-! ## Section 3: `PSW '25` `§§5–6` (`s = 3` Uniform `TC^0`), `VTC⁰` Collapse, & Natural Proofs -/

private theorem wordOfPair_length {na nb : ℕ} (x : BitStr na) (y : BitStr nb) :
    (wordOfPair na nb x y).length = na + nb := by
  simp only [wordOfPair, List.length_append, List.length_map, List.length_finRange]

/-- **Uniform `TC^0` → Constant-Round `s = 3` Catalytic Communication (`[P2-PSW25-E7]`):**
Every language `L` in `ThresholdAndNaturalProofsFrontier.InTC0` (bounded depth `≤ d`, poly-size
and poly-weight `≤ A * (m + 2)^k`) compiles at *every* bipartite input partition `(na m, nb m)`
with `na m + nb m = m` into a genuine constant-round (`≤ 2 * 4^{2 * max 1 d}`), **`s = 3`** clean-bit
catalytic protocol via an odd Bertrand prime `p ≤ 2 * max F_m 2`. -/
theorem inTC0_uniform_catComm_s3
    {L : PNP.ThresholdAndNaturalProofsFrontier.Word → Bool}
    (hL : PNP.ThresholdAndNaturalProofsFrontier.InTC0 L)
    (na nb : ℕ → ℕ) (hsplit : ∀ m : ℕ, na m + nb m = m) :
    ∃ d A k : ℕ, ∀ m : ℕ,
      ∃ C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit,
        C.WellFormed ∧ C.varCount = na m + nb m ∧
        C.depth ≤ d ∧ C.gates.length ≤ A * (m + 2) ^ k ∧
        C.maxAbsWeight ≤ A * (m + 2) ^ k ∧
        ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧
          Nat.max (tc0MaxExpandedFanin C) 1 < p ∧
          p ≤ 2 * Nat.max (Nat.max (tc0MaxExpandedFanin C) 1) 2 ∧
          2 * 8 ^ Nat.max 1 C.depth + 1 ≤ 2 * 4 ^ (2 * Nat.max 1 d) ∧
          HasCatProtocol (fun x : BitStr (na m) => fun y : BitStr (nb m) =>
            L (wordOfPair (na m) (nb m) x y))
            (2 * 8 ^ Nat.max 1 C.depth + 1) 3
            (Nat.clog 2 (p ^ ((Nat.max 1 C.depth + 1) *
              (Nat.max (na m + nb m + C.gates.length) 1 * (p + 2))))) := by
  obtain ⟨d, A, k, C, hWF, hvc, hdep, hsz, hmaw, hev⟩ := hL
  refine ⟨d, A, k, fun m => ?_⟩
  have hvc_m : (C m).varCount = na m + nb m := (hvc m).trans (hsplit m).symm
  obtain ⟨p, hp, hp3, hFp, hp_le, hround, hprot⟩ :=
    thm5_inTC0_constant_round_s3 (C m) (hWF m) hvc_m
  have hD_le : Nat.max 1 (C m).depth ≤ Nat.max 1 d :=
    Nat.max_le.mpr ⟨Nat.le_max_left 1 d, le_trans (hdep m) (Nat.le_max_right 1 d)⟩
  have hpow8 : 8 ^ Nat.max 1 (C m).depth ≤ 8 ^ Nat.max 1 d :=
    Nat.pow_le_pow_right (by decide : 0 < 8) hD_le
  have hround_ub : 2 * 8 ^ Nat.max 1 (C m).depth + 1 ≤ 2 * 4 ^ (2 * Nat.max 1 d) := by
    have hD_pos : 1 ≤ Nat.max 1 d := Nat.le_max_left 1 d
    have h4_eq : 4 ^ (2 * Nat.max 1 d) = 16 ^ Nat.max 1 d := by rw [Nat.pow_mul]
    have h16 : 8 ^ Nat.max 1 d * 2 ≤ 16 ^ Nat.max 1 d := by
      calc 8 ^ Nat.max 1 d * 2 ≤ 8 ^ Nat.max 1 d * 2 ^ Nat.max 1 d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hD_pos)
        _ = (8 * 2) ^ Nat.max 1 d := (Nat.mul_pow 8 2 (Nat.max 1 d)).symm
        _ = 16 ^ Nat.max 1 d := rfl
    have h8_pos : 1 ≤ 8 ^ Nat.max 1 d := Nat.one_le_pow _ 8 (by decide)
    omega
  have heval_eq : (fun x : BitStr (na m) => fun y : BitStr (nb m) =>
      L (wordOfPair (na m) (nb m) x y)) =
      (fun x : BitStr (na m) => fun y : BitStr (nb m) =>
        (C m).eval (wordOfPair (na m) (nb m) x y)) := by
    funext x y
    have hw_len : (wordOfPair (na m) (nb m) x y).length = m := by
      rw [wordOfPair_length, hsplit m]
    exact (hev m _ ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff m _).mpr hw_len)).symm
  refine ⟨C m, hWF m, hvc_m, hdep m, hsz m, hmaw m, p, hp, hp3, hFp, hp_le, hround_ub, ?_⟩
  rw [heval_eq]
  exact hprot

/-- **Krajíček–Pich `VTC⁰` Witnessed Lower-Bound Collapse into Constant-Round `s = 3` Protocols:**
If `VTC⁰` proves `∃ Y (|Y| = lenTerm), witnessedCircuitLBMatrix fBit`, then *every* language `L`
decided by a polynomial-size family of general `BoolCircuitDAG`s collapses into `InTC0 L` (by
`vtc0_witnessed_lb_collapses_to_tc0`) and consequently admits constant-round, **`s = 3`** catalytic
protocols across *every* input partition `(na m, nb m)`. -/
theorem vtc0_witnessed_lb_collapses_poly_to_catComm_s3
    (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
    (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
    (π : PNP.SecondOrderBoundedArith.VTC0Proof [] []
      [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])
    (L : PNP.ThresholdAndNaturalProofsFrontier.Word → Bool)
    (P_A P_k : ℕ) (hPA : 1 ≤ P_A)
    (B : ℕ → PNP.SecondOrderBoundedArith.BoolCircuitDAG)
    (hBwf : ∀ n, (B n).WellFormed) (hBvc : ∀ n, (B n).varCount = n)
    (hBsz : ∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k)
    (hBeval : ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x)
    (hLenBig : ∀ n : ℕ,
      let s := (B n).gates.length
      let N := n + s + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n s
      n + s ≤ lenTerm.evalLen (fun _ => 0)
        (PNP.ParisWilkieAC0FregeIndependence.singleLen N))
    (na nb : ℕ → ℕ) (hsplit : ∀ m : ℕ, na m + nb m = m) :
    PNP.ThresholdAndNaturalProofsFrontier.InTC0 L ∧
    ∃ d A k : ℕ, ∀ m : ℕ,
      ∃ C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit,
        C.WellFormed ∧ C.varCount = na m + nb m ∧
        C.depth ≤ d ∧ C.gates.length ≤ A * (m + 2) ^ k ∧
        C.maxAbsWeight ≤ A * (m + 2) ^ k ∧
        ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧
          Nat.max (tc0MaxExpandedFanin C) 1 < p ∧
          p ≤ 2 * Nat.max (Nat.max (tc0MaxExpandedFanin C) 1) 2 ∧
          2 * 8 ^ Nat.max 1 C.depth + 1 ≤ 2 * 4 ^ (2 * Nat.max 1 d) ∧
          HasCatProtocol (fun x : BitStr (na m) => fun y : BitStr (nb m) =>
            L (wordOfPair (na m) (nb m) x y))
            (2 * 8 ^ Nat.max 1 C.depth + 1) 3
            (Nat.clog 2 (p ^ ((Nat.max 1 C.depth + 1) *
              (Nat.max (na m + nb m + C.gates.length) 1 * (p + 2))))) := by
  have hTC0 := PNP.PichVTC0AndVNC1Unprovability.vtc0_witnessed_lb_collapses_to_tc0
    lenTerm fBit π L P_A P_k hPA B hBwf hBvc hBsz hBeval hLenBig
  exact ⟨hTC0, inTC0_uniform_catComm_s3 hTC0 na nb hsplit⟩

/-- **`IP_2` Discrepancy Natural-Proofs Frontier Meets Catalytic Round Tradeoffs:**
Unifies four complementary views of inner product mod 2:
1. In `(r = 3, s = 1)`, `ipFn n` has `c = n` catalytic communication (`prop3_ip_protocol`),
   whereas any `2`-round catalytic protocol uses `0` catalytic space (`prop1_two_round_useless`);
2. On arbitrary partition `(na m, nb m)` with `na m + nb m = m`, the depth-`≤ 3`, linear-size
   `ip2TC0Depth3Circuit` witness (`ip2Word_in_TC0`) compiles via `inTC0_uniform_catComm_s3` into
   constant-round (`≤ 2 * 4^6 = 8192`), `s = 3` catalytic protocols for `ip2Word`;
3. `highDiscrepancyProp` proves an exponential `2^{n/2}` lower bound against depth-2 `MAJ ∘ LTF`
   while failing on `ip2TC0Depth3Circuit` at depth `≤ 3`, yet distinguishes `PRFEnsemble`s with
   `0` false positives (`discrepancy_razborov_rudich_barrier`). -/
theorem ip2_discrepancy_and_round_tradeoff
    (na nb : ℕ → ℕ) (hsplit : ∀ m : ℕ, na m + nb m = m)
    (S : ℕ → ℕ) (hS : ∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    (∀ n : ℕ, HasCatProtocol (ipFn n) 3 1 n) ∧
    (∀ {n s c : ℕ}, HasCatProtocol (ipFn n) 2 s c → HasCatProtocol (ipFn n) 2 s 0) ∧
    (∃ d A k : ℕ, ∀ m : ℕ,
      ∃ C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit,
        C.WellFormed ∧ C.varCount = na m + nb m ∧
        C.depth ≤ d ∧ C.gates.length ≤ A * (m + 2) ^ k ∧
        C.maxAbsWeight ≤ A * (m + 2) ^ k ∧
        ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧
          Nat.max (tc0MaxExpandedFanin C) 1 < p ∧
          p ≤ 2 * Nat.max (Nat.max (tc0MaxExpandedFanin C) 1) 2 ∧
          2 * 8 ^ Nat.max 1 C.depth + 1 ≤ 2 * 4 ^ (2 * Nat.max 1 d) ∧
          HasCatProtocol (fun x : BitStr (na m) => fun y : BitStr (nb m) =>
            PNP.ThresholdAndNaturalProofsFrontier.ip2Word
              (wordOfPair (na m) (nb m) x y))
            (2 * 8 ^ Nat.max 1 C.depth + 1) 3
            (Nat.clog 2 (p ^ ((Nat.max 1 C.depth + 1) *
              (Nat.max (na m + nb m + C.gates.length) 1 * (p + 2)))))) ∧
    (PNP.NaturalProofsBarrier.LargeDensity
        PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) ∧
      (∀ n : ℕ,
        (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
        (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (2 * n)
          (PNP.ThresholdAndNaturalProofsFrontier.ip2Table n) = true) ∧
      (∀ (F : PNP.NaturalProofsBarrier.PRFEnsemble (fun m => m + m / 4)),
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F
            PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) n)) := by
  have hb := PNP.ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier S hS
  refine ⟨prop3_ip_protocol, fun h => prop1_two_round_useless h,
    inTC0_uniform_catComm_s3 PNP.ThresholdAndNaturalProofsFrontier.ip2Word_in_TC0 na nb hsplit,
    hb.1, fun n => let hn := hb.2.2.2.1 n; ⟨hn.1, hn.2.1, hn.2.2.2.2⟩, hb.2.2.2.2.1⟩

section ClassicalAtlas

open Classical

/-- **Atlas 3 (`PSW '25 §§5–6` Indexing, `[F-PSW25-5..6]`, `[P2-PSW25-E7]`, & `BCKLS '14`):**
Packages `Theorem 4` (`[F-PSW25-5]` KST indexing lower bound), `Proposition 4` (`BipAmortizedBP`),
the `[F-PSW25-6]` `Alg. 2`/`§6.2` impossibility witnesses (`odd_cycle_no_two_coloring`,
`odd_prime_parity_trick_fails`, `uncomputed_P_breaks_reset`, `odd_prime_pow_ne_two_pow`),
the `[P2-PSW25-E7]` `s = 3` repair (`s2_insufficient_for_phase_two_states`, `thm5_tc0_constant_round_s3`,
`thm5_inTC0_constant_round_s3`, `maj3_s3_17round_witness`), and the underlying `BCKLS '14`
(`TC¹ ⊆ CL`, `NL ⊆ TC¹ ⊆ CL`, `CatMachine.time_bound`) theorems. -/
theorem psw25_indexing_phase2_and_bckls14_atlas :
    (∀ s n c : ℕ, HasCatProtocol (indFn n) 3 s c →
      (let k := 2 ^ (2 ^ s + s)
       let t := 3 * k ^ 2
       let C := t * (s * (2 ^ s + 1) + s + 2) + 2 * (2 ^ s + s) + 2
       (2 * 2 ^ s + 3 * s + 4 ≤ n → t * n ≤ (t - 1) * c + C) ∧
       (Nat.max (2 * 2 ^ s + 3 * s + 4) (2 * C) ≤ n →
         2 * (t - 1) * n + n ≤ 2 * (t - 1) * c ∧ n + n / (2 * (t - 1)) ≤ c))) ∧
    (∀ {X Y : Type*} (f : X → Y → Bool) (r s c : ℕ),
      HasCatProtocol f r s c ↔
        ∃ P : BipAmortizedBP X Y (2 ^ s) r (2 ^ c), P.Alternating ∧ P.Computes f) ∧
    (∀ {p : ℕ}, 3 ≤ p → p % 2 = 1 →
      ((¬ ∃ col : ZMod p → Fin 2, ∀ z : ZMod p, col z ≠ col (z + 1)) ∧
       ((0 : ZMod p).val % 2 ≠ p % 2) ∧
       (∀ τ : ZMod p, τ + 1 ≠ τ))) ∧
    ((∀ {p m c : ℕ}, p % 2 = 1 → 1 ≤ c → p ^ m ≠ 2 ^ c) ∧
      ((¬ ∃ enc : Fin 5 → BitStr 2, Function.Injective enc) ∧
       (∃ M c : ℕ, M ≤ 2 ^ c ∧ 2 ^ c < 2 * M ∧
         ∃ τ₁ τ₂ : Fin (2 ^ c), τ₁.val < M ∧ M ≤ τ₂.val ∧
           ∀ enc : Fin 5 → Fin 4, ∃ a b : Fin 5, a ≠ b ∧ enc a = enc b))) ∧
    (HasCatProtocol (fun x : BitStr 2 => fun y : BitStr 1 =>
      ({ inputs := 3, layers := [[⟨[(0, true), (1, true), (2, true)], 2⟩]] } :
        PNP.BCKLS14.LayeredTC).eval (splitInputBool 2 1 x y) 0) 17 3 (Nat.clog 2 (5 ^ 42)) ∧
      Nat.clog 2 (5 ^ 42) ≤ 98) ∧
    ((∀ {p : ℕ} [Fact p.Prime] (C : PNP.BCKLS14.LayeredTC) {W : ℕ},
        C.WidthLE W → C.FaninLT p → ∀ g : ℕ,
        (∀ (b : ℕ → Bool) (τ : PNP.BCKLS14.Reg → ZMod p),
          (PNP.BCKLS14.catStep (PNP.BCKLS14.compileTC p C)
              (C.depth, g, PNP.BCKLS14.Role.out)
              (fun i => PNP.BCKLS14.encB (b i)))^[2 * (PNP.BCKLS14.compileTC p C).length + 2]
            ⟨0, 0, τ⟩ =
            ⟨2 * (PNP.BCKLS14.compileTC p C).length + 2,
              PNP.BCKLS14.encB (C.eval b g), τ⟩)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ (p : ℕ) (_ : Fact p.Prime), n + 2 < p ∧ p ≤ 2 * (n + 2) ∧
          (∀ (b : ℕ → Bool) (τ : PNP.BCKLS14.Reg → ZMod p) (s t : ℕ), s < n → t < n →
            (PNP.BCKLS14.catStep (PNP.BCKLS14.compileTC p (PNP.BCKLS14.stconnTC n (Nat.clog 2 n)))
                (2 * Nat.clog 2 n + 1, n * s + t, PNP.BCKLS14.Role.out)
                (fun i => PNP.BCKLS14.encB (b i)))^[
                2 * (PNP.BCKLS14.compileTC p (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2]
              ⟨0, 0, τ⟩ =
              ⟨2 * (PNP.BCKLS14.compileTC p (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2,
                PNP.BCKLS14.encB
                  (decide (PNP.BCKLS14.Reach n (fun i j => b (n * i + j) = true) s t)), τ⟩))) :=
  ⟨thm4_indexing_lower_bound, prop4_catProtocol_iff_bipAmortizedBP,
    fun {_} hp3 hp_odd => ⟨odd_cycle_no_two_coloring hp_odd,
      odd_prime_parity_trick_fails hp3 hp_odd, fun τ => uncomputed_P_breaks_reset (by omega) τ⟩,
    ⟨fun hpo hc => odd_prime_pow_ne_two_pow hpo hc, s2_insufficient_for_phase_two_states⟩,
    maj3_s3_17round_witness,
    ⟨fun {_} [_] C {_} hW hfan g => (PNP.BCKLS14.bckls14_tc1_subset_cl C hW hfan g).1,
      fun n hn => let ⟨p, hfp, hlt, hle, hrun, _⟩ := PNP.BCKLS14.bckls14_nl_subset_tc1_subset_cl n hn
        ⟨p, hfp, hlt, hle, hrun⟩⟩⟩

end ClassicalAtlas

/-! ## Section 4: Isolated `Peano` Consistency & Complexity Barriers Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Grand Capstone: `PSW '25` Catalytic Communication Synthesis Under `[Entailment.Consistent Peano]`:**
Isolates `[Entailment.Consistent Peano]` exclusively to this final synthesis theorem, uniting:
1. Unconditional `PSW '25` `§1–§6` results (`psw25_foundations_and_f2_rank_atlas`,
   `psw25_eq_and_fullRS_atlas`, `psw25_indexing_phase2_and_bckls14_atlas`, and
   `inTC0_uniform_catComm_s3`);
2. Conditional & bounded-arithmetic barriers (`V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing contrast
   `v0_vtc0_vnc1_unconditional_witnessing_contrast` and `VTC⁰` collapse
   `vtc0_witnessed_lb_collapses_poly_to_catComm_s3`, plus `IP_2` discrepancy natural proofs);
3. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` +
   `three_barriers_with_nonextensional_counterexample` +
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem psw25_grand_catalytic_and_barriers_capstone
    [Entailment.Consistent Peano] :
    (∀ {X Y : Type*} [Nonempty Y] {f : X → Y → Bool} {s c : ℕ},
      HasCatProtocol f 2 s c → HasCatProtocol f 2 s 0) ∧
    (∀ n : ℕ,
      HasCatProtocol (ipFn n) 3 1 n ∧
      (∀ c, HasCatProtocol (eqFn n) 3 1 c → 2 ^ n ≤ 6 * c + 109) ∧
      ccCat (eqFn n) 3 2 ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4)) ∧
    (∀ {tower : ℕ → ℕ}, Fox11RSUpperBound tower →
      (∀ M : ℕ, ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → M ≤ tower N) →
      ∀ s gap : ℕ, ∃ n₀ : ℕ, ∀ n c : ℕ,
        n₀ ≤ n → HasCatProtocol (eqFn n) 3 s c → n + gap ≤ c) ∧
    (∀ s n c : ℕ, HasCatProtocol (indFn n) 3 s c →
      let k := 2 ^ (2 ^ s + s)
      let t := 3 * k ^ 2
      let C := t * (s * (2 ^ s + 1) + s + 2) + 2 * (2 ^ s + s) + 2
      Nat.max (2 * 2 ^ s + 3 * s + 4) (2 * C) ≤ n → n + n / (2 * (t - 1)) ≤ c) ∧
    (∀ (L : PNP.ThresholdAndNaturalProofsFrontier.Word → Bool),
      PNP.ThresholdAndNaturalProofsFrontier.InTC0 L →
      ∀ na nb : ℕ → ℕ, (∀ m, na m + nb m = m) →
      ∃ d A k : ℕ, ∀ m : ℕ,
        ∃ C : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit,
          C.WellFormed ∧ C.varCount = na m + nb m ∧
          C.depth ≤ d ∧ C.gates.length ≤ A * (m + 2) ^ k ∧
          C.maxAbsWeight ≤ A * (m + 2) ^ k ∧
          ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧
            Nat.max (tc0MaxExpandedFanin C) 1 < p ∧
            p ≤ 2 * Nat.max (Nat.max (tc0MaxExpandedFanin C) 1) 2 ∧
            2 * 8 ^ Nat.max 1 C.depth + 1 ≤ 2 * 4 ^ (2 * Nat.max 1 d) ∧
            HasCatProtocol (fun x : BitStr (na m) => fun y : BitStr (nb m) =>
              L (wordOfPair (na m) (nb m) x y))
              (2 * 8 ^ Nat.max 1 C.depth + 1) 3
              (Nat.clog 2 (p ^ ((Nat.max 1 C.depth + 1) *
                (Nat.max (na m + nb m + C.gates.length) 1 * (p + 2)))))) ∧
    HasCatProtocol (fun x : BitStr 2 => fun y : BitStr 1 =>
      ({ inputs := 3, layers := [[⟨[(0, true), (1, true), (2, true)], 2⟩]] } :
        PNP.BCKLS14.LayeredTC).eval (splitInputBool 2 1 x y) 0) 17 3 (Nat.clog 2 (5 ^ 42)) ∧
    (∀ lenTerm fBit,
      PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
      ∀ (L : PNP.ThresholdAndNaturalProofsFrontier.Word → Bool) (P_A P_k : ℕ), 1 ≤ P_A →
        ∀ B : ℕ → PNP.SecondOrderBoundedArith.BoolCircuitDAG,
        (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
        (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
        (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
        (∀ n, n + (B n).gates.length ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen
            (n + (B n).gates.length + 2 +
              PNP.SecondOrderBoundedArith.circuitEncLen n (B n).gates.length))) →
        PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    ((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) := by
  have h2 := psw25_eq_and_fullRS_atlas
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have h3bar := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  have h4bar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun h => prop1_two_round_useless h,
    fun n => ⟨prop3_ip_protocol n, (separation_ip_vs_eq n).2.1, (h2.2.1 n).1⟩,
    h2.2.2.2.2.1, fun s n c hc hn => (thm4_indexing_lower_bound s n c hc).2 hn |>.2,
    fun L hL na nb hsp => inTC0_uniform_catComm_s3 hL na nb hsp,
    maj3_s3_17round_witness.1, hv.2.2.1, h4bar.1.1.2.2.2.2.2.2, h3bar.1⟩

end PeanoCapstone

end PNP.CatalyticCommunicationComplexityAtlas
