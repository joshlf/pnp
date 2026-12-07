/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lovett18GMMDSZeroPatternCore
import PNP.BGM23HigherOrderMDSSingletonCore
import PNP.AGL24LinearFieldRSListDecodingTheorem
import PNP.STV01ReedSolomonListDecodingCore
import PNP.Dvir09MultiplicityKakeyaCore
import PNP.HiraharaBerlekampWelchCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Higher-Order `MDS(L)`, `GM-MDS`, Generalized Singleton Bound, & Reed–Solomon Capacity Atlas

This unifying module connects the three algebraic coding-theory foundations with the repository's
list-decoding, finite-field Kakeya multiplicity, Berlekamp–Welch unique-decoding, and
circuit-complexity barrier modules, without introducing direct `Mathlib.*` imports or custom axioms:

1. **Zero-Pattern Realizability & Higher-Order MDS Duality (`Section 1`):**
   - Bridges Lovett's `GM-MDS` theorem (`Lovett18GMMDSZeroPatternCore`: Hall admissibility
     `IsHallAdmissible` ↔ Vandermonde MDS realization for `q ≥ n + k - 1`, plus concrete `𝔽₁₁`
     witnesses `zGood_3_6` / `zBad_3_6`) with Brakensiek–Gopi–Makam (`BGM23HigherOrderMDSSingletonCore`:
     `GZP(L) ⇔ MDS(L)`, `MDS(L + 1) ⇔ LD-MDS(≤ L)`, Generalized Singleton list-size bound, and
     strict gap beyond `1 - √R`), and specializes duality directly to plain Reed–Solomon evaluation
     codes `rsEvalCode k' α`.
2. **Threshold Landscape: Unique Decoding, Johnson, Strictly Beyond-Johnson RS Capacity, & Kakeya
   (`Section 2`):**
   - Synthesizes unique decoding (`HiraharaBerlekampWelchCore.bwDecodeZ_eq_of_errors_le` and
     deterministic `L = 1` RS decodability `rs_one_list_decodable_deterministic`), Sudan/Johnson
     (`STV01ReedSolomonListDecodingCore.sudan_list_size_bound`, `johnson_list_size_bound`, and
     inapplicability at Generalized Singleton equality `stv01_johnson_inapplicable_at_gsb`), the
     Dvir–Kopparty–Saraf–Sudan finite-field Kakeya multiplicity bound
     (`Dvir09MultiplicityKakeyaCore.dkss_kakeya_half_pow_nat`), and the `GZ23`/`AGL24` quadratic-
     and linear-field randomized Reed–Solomon list-decoding capacity theorems alongside the
     concrete `𝔽₁₃` sequential `[0..5]` failure witness vs. `𝔽₂₉` `[1, 2, 4, 10, 12, 20]`
     positive witness (`ExplicitDeterministicPolyFieldRSCapacityOpen` kept explicitly open).
3. **Constructive Barrier Bridge & Single `Peano` Consistency Capstone (`Section 3` – `Section 4`):**
   - Connects the choice-free Razborov–Rudich natural-proofs barrier and non-extensional tableau
     compilation (`NaturalProofsBarrier`), constructive circuit lower bounds and seven-way
     `¬InP satWord` equivalences (`GrandBarrierSynthesis`), and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
     capstone `higher_order_mds_rs_capacity_and_peano_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.HigherOrderMDSAndRSCapacityAtlas

open PNP.Lovett18GMMDS
open PNP.BGM23HigherOrderMDSSingletonCore
open PNP.AGL24LinearFieldRSListDecodingTheorem
open PNP.GrandBarrierSynthesis (Word)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-! ## Section 1: Zero Patterns (`GM-MDS`), Higher-Order `MDS(L)`, & Plain RS Duality -/

section CodingAlgebraicSynthesis

/-- **Unifying `GM-MDS ⇔ MDS(L) ⇔ LD-MDS(≤ L)` Duality Atlas:**
1. Necessity (`mds_realizes_implies_hall`) and Lovett's sufficient condition (`q ≥ n + k - 1`,
   `lovett_gm_mds_theorem`), plus the explicit `𝔽₁₁` separation (`zGood_3_6` realized as MDS vs.
   `zBad_3_6` unrealizable as MDS over any field);
2. Generic Zero Pattern equivalence `IsGZP L G ↔ IsMDSOrder L G` (`1 ≤ L`);
3. Dual list-decodability `IsMDSOrder (L + 1) G ↔ IsLDMDSLe L (dualCode G)` and plain
   Reed–Solomon specialization `IsMDSOrder (L + 1) (vandermondeRect (n - k') α) ↔ IsLDMDSLe L (rsEvalCode k' α)`. -/
theorem gm_mds_higher_order_mds_duality_atlas :
    (∀ (F : Type) [Field F] {k n : ℕ} {G : Matrix (Fin k) (Fin n) F} {Z : ZeroPattern k n},
      IsMDSMatrix G → RealizesZeroPattern G Z → IsHallAdmissible Z) ∧
    (∀ (F : Type) [Field F] [Fintype F] {k n : ℕ}, 1 ≤ k → k ≤ n → n + k - 1 ≤ Fintype.card F →
      ∀ {Z : ZeroPattern k n}, IsHallAdmissible Z →
        ∃ (α : Fin n → F) (T : Matrix (Fin k) (Fin k) F), Function.Injective α ∧ T.det ≠ 0 ∧
          IsMDSMatrix (T * vandermondeRect k α) ∧ RealizesZeroPattern (T * vandermondeRect k α) Z) ∧
    (IsHallAdmissible zGood_3_6 ∧ IsMDSMatrix G_good_11 ∧ RealizesZeroPatternExact G_good_11 zGood_3_6 ∧
      ¬ IsHallAdmissible zBad_3_6 ∧
      ∀ (F : Type) [Field F] (G : Matrix (Fin 3) (Fin 6) F), RealizesZeroPattern G zBad_3_6 → ¬ IsMDSMatrix G) ∧
    (∀ (F : Type) [Field F] {L k n : ℕ}, 1 ≤ L → ∀ (G : Matrix (Fin k) (Fin n) F),
      IsGZP L G ↔ IsMDSOrder L G) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {L k n : ℕ}, k ≤ n → 1 ≤ L →
      ∀ {G : Matrix (Fin k) (Fin n) F}, IsMDSMatrix G →
        (IsMDSOrder (L + 1) G ↔ IsLDMDSLe L (dualCode G))) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {L k' n : ℕ}, 1 ≤ L → k' ≤ n →
      ∀ {α : Fin n → F}, Function.Injective α →
        (IsMDSOrder (L + 1) (vandermondeRect (n - k') α) ↔ IsLDMDSLe L (rsEvalCode k' α))) := by
  refine ⟨fun F _ _ _ _ _ hMDS hReal => mds_realizes_implies_hall hMDS hReal,
    fun F _ _ _ _ hk hkn hq _ hZ => lovett_gm_mds_theorem F hk hkn hq hZ,
    ⟨zGood_3_6_hall, G_good_11_isMDS, G_good_11_realizes_exact, zBad_3_6_not_hall,
      fun F _ G hReal => zBad_3_6_unrealizable_mds G hReal⟩,
    fun F _ _ _ _ hL G => isGZP_iff_isMDSOrder hL,
    fun F _ _ _ _ _ hkn hL G hG => isMDSOrder_succ_iff_dual_isLDMDSLe hkn hL hG,
    fun F _ _ _ _ _ hL hk' α hα => isMDSOrder_vandermonde_iff_rs_isLDMDSLe hL hk' hα⟩

/-- Direct consequence of `GM-MDS` / `MDS(L)` duality for any `LD-MDS(≤ L)` linear code at the
Generalized Singleton threshold `(r : ℚ) ≤ (L / (L + 1)) * (n - dim C)`: every Hamming ball
contains at most `L` codewords, and over rate `R ∈ (1 / L^2, 1)` this radius strictly exceeds every
Johnson-admissible radius `τ ≤ 1 - √R`. -/
theorem generalized_singleton_and_strict_johnson_gap_atlas :
    (∀ (F : Type) [Field F] [DecidableEq F] {L n r : ℕ}, 1 ≤ L →
      ∀ {C : Submodule F (Fin n → F)}, IsLDMDSLe L C →
      (r : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (Module.finrank F C : ℚ)) →
      ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ C ∧ hammingDist y c ≤ r) → S.card ≤ L) ∧
    (∀ {L : ℕ}, 1 ≤ L → ∀ {R τ : ℚ}, (1 : ℚ) / (L : ℚ) ^ 2 < R → R < 1 → 0 ≤ τ → τ ≤ 1 →
      R ≤ (1 - τ) ^ 2 → τ < ((L : ℚ) / ((L : ℚ) + 1)) * (1 - R)) :=
  ⟨fun _ _ _ _ _ _ hL _ hLD hr y S hS => generalized_singleton_list_size_bound_rat hL hLD hr y S hS,
   fun {_} hL _ _ hRlo hRhi hτ0 hτ1 hJ => generalized_singleton_strict_gap_over_johnson hL hRlo hRhi hτ0 hτ1 hJ⟩

end CodingAlgebraicSynthesis

/-! ## Section 2: Threshold Landscape (`BW`, `STV01`, `DKSS`, `GZ23`, `AGL24`, & Guards) -/

section ThresholdLandscape

/-- **Algebraic Coding & Multiplicity Capacity Synthesis:**
unifies all four error-correction regimes alongside finite-field Kakeya multiplicity bounds:
1. **Unique decoding (`L = 1`):** algebraic Berlekamp–Welch (`bwDecodeZ_eq_of_errors_le` for
   `n + 2 * e < q`) and deterministic `L = 1` plain RS decoding at half minimum distance;
2. **Johnson / Sudan regime (`1 - √R`):** Johnson combinatorial list-size bound
   (`johnson_list_size_bound`) and inapplicability at `[18, 9]` Generalized Singleton equality
   (`stv01_johnson_inapplicable_at_gsb`);
3. **Capacity regime (`(L / (L + 1)) (1 - R - ε)`):** `GZ23` quadratic-field bound, `AGL24` linear-field
   bound (`q ≥ n + k' · 2^{⌊10 L / ε⌋}`), concrete `𝔽₂₉` `[1, 2, 4, 10, 12, 20]` positive witness vs.
   `𝔽₁₃` sequential `[0..5]` negative witness (`randomized_puncturing_does_not_derandomize_explicit_rs`,
   keeping `ExplicitDeterministicPolyFieldRSCapacityOpen` explicitly open);
4. **Polynomial-method Kakeya sibling (`Dvir09MultiplicityKakeyaCore`):** tight `q^n ≤ 2^n |K|`
   multiplicity bound (`dkss_kakeya_half_pow_nat`). -/
theorem beyond_johnson_rs_capacity_vs_stv01_atlas :
    (∀ {q : ℕ}, Nat.Prime q → ∀ (n e : ℕ), n + 2 * e < q → ∀ (P ys : List (ZMod q)),
      P.length = n → ys.length = q →
      ((List.range q).filter fun i =>
        decide (ys.getD i 0 ≠ PNP.HardnessVsRandomnessNW.evalZModPoly P (i : ZMod q))).length ≤ e →
      PNP.HiraharaBerlekampWelchCore.bwDecodeZ n e ys = P) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {k' n r : ℕ}, k' ≤ n → ∀ {α : Fin n → F},
      Function.Injective α → 2 * r ≤ n - k' → ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ r) → S.card ≤ 1) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (S : Finset F) (r : F → F) {d t : ℕ},
      d * S.card < t ^ 2 → ∀ (L : Finset (Polynomial F)),
        (∀ p ∈ L, p.natDegree ≤ d ∧ t ≤ PNP.STV01ReedSolomonListDecodingCore.rsAgreeCount S r p) →
        L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {C : Submodule F (Fin 18 → F)},
      Module.finrank F C = 9 → IsLDMDSLe 2 C →
        ¬ (8 * 18 < (18 - 6) ^ 2) ∧ (2 + 1) * 6 ≤ 2 * (18 - Module.finrank F C) ∧
        ∀ (y : Fin 18 → F) (Lset : Finset (Fin 18 → F)),
          (∀ c ∈ Lset, c ∈ C ∧ hammingDist y c ≤ 6) → Lset.card ≤ 2) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}, 0 < n →
      ∀ {K : Finset (Fin n → F)}, PNP.Dvir09FiniteFieldKakeyaCore.IsKakeyaSet K →
        (Fintype.card F) ^ n ≤ 2 ^ n * K.card) ∧
    ((∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {L k' n rad : ℕ},
      1 ≤ L → 1 ≤ k' → k' ≤ n → ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 →
      (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
      n + k' * 2 ^ (Nat.floor (10 * (L : ℚ) / ε)) ≤ Fintype.card F →
      ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {L k' n rad : ℕ},
      1 ≤ L → 1 ≤ k' → k' ≤ n → ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 →
      (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
      n + L * k' * n * 2 ^ (Nat.floor (3 * ((L : ℚ) + 1) / ε) + 3) ≤ Fintype.card F →
      ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L) ∧
    (∀ (y : Fin 6 → ZMod 29) (S : Finset (Fin 6 → ZMod 29)),
      (∀ c ∈ S, c ∈ rsEvalCode 2 alpha29Punctured ∧ hammingDist y c ≤ 3) → S.card ≤ 3) ∧
    ¬ (∀ (α : Fin 6 → ZMod 13), Function.Injective α →
      ∀ (y : Fin 6 → ZMod 13) (S : Finset (Fin 6 → ZMod 13)),
        (∀ c ∈ S, c ∈ rsEvalCode 2 α ∧ hammingDist y c ≤ 3) → S.card ≤ 3)) := by
  refine ⟨fun {q} hq n e hle P ys hP hys hbad =>
      PNP.HiraharaBerlekampWelchCore.bwDecodeZ_eq_of_errors_le hq n e hle P ys hP hys hbad,
    fun F _ _ k' n r hk' α hα hr y S hS => rs_one_list_decodable_deterministic hk' hα hr y S hS,
    fun F _ _ S r d t ht L hL => PNP.STV01ReedSolomonListDecodingCore.johnson_list_size_bound S r ht L hL,
    fun F _ _ C hdim hLD => by
      have h := stv01_johnson_inapplicable_at_gsb hdim hLD
      exact ⟨h.1, h.2.1, h.2.2.1⟩,
    fun F _ _ _ _ hn K hK => PNP.Dvir09MultiplicityKakeyaCore.dkss_kakeya_half_pow_nat hn hK,
    randomized_puncturing_does_not_derandomize_explicit_rs⟩

end ThresholdLandscape

/-! ## Section 3: Constructive Complexity Barriers & Non-Black-Box Synthesis -/

section ComplexityBarrierBridge

/-- **Algebraic Coding & Choice-Free Complexity Barrier Synthesis:**
combines the algebraic higher-order MDS / Reed–Solomon capacity atlas with the repository's
`Peano`-free barrier and constructive circuit-lower-bound theorems (`diagonalHardLang ∉ P/poly`,
Kannan infinitely-often lower bounds, Razborov–Rudich natural proofs, `isFirstHardProp`
anti-largeness, and non-extensional tableau compilation). -/
theorem algebraic_capacity_and_non_black_box_barriers :
    (IsHallAdmissible zGood_3_6 ∧ IsMDSMatrix G_good_11 ∧ ¬ IsHallAdmissible zBad_3_6) ∧
    (IsLDMDSLe 3 (rsEvalCode 2 alpha29Punctured) ∧
      Function.Injective alpha13Seq ∧
      ∃ S : Finset (Fin 6 → ZMod 13), S.card = 4 ∧
        ∀ c ∈ S, c ∈ rsEvalCode 2 alpha13Seq ∧ hammingDist y13Seq c ≤ 3) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  obtain ⟨p₁, p₂, hp_eq, _, hp_ne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  exact ⟨⟨zGood_3_6_hall, G_good_11_isMDS, zBad_3_6_not_hall⟩,
    ⟨f29_punctured_isLDMDSLe, f13_sequential_rs_list_decoding_failure⟩,
    ⟨hcons.2.1, fun c k => (hcons.2.2.2 c k).2⟩,
    ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
        ⟨h.1, h.2.1⟩,
      ⟨p₁, p₂, hp_eq, hp_ne⟩⟩⟩

end ComplexityBarrierBridge

/-! ## Section 4: Single `Peano` Consistency Capstone -/

section PeanoConsistencyCapstone

/-- **Unified Higher-Order `MDS(L)`, Reed–Solomon Capacity, & Complexity-Barrier Capstone:**
the unique declaration in this module taking `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting:
1. Lovett's `GM-MDS` theorem (`lovett_gm_mds_theorem`), `GZP(L) ⇔ MDS(L) ⇔ LD-MDS(≤ L)`,
   and the Generalized Singleton Bound strictly beyond Johnson (`generalized_singleton_strict_gap_over_johnson`);
2. Linear-field `AGL24` and quadratic-field `GZ23` randomized plain Reed–Solomon list-decoding
   capacity alongside the `𝔽₁₃`/`𝔽₂₉` puncturing guard (`randomized_puncturing_does_not_derandomize_explicit_rs`),
   `STV01` Johnson bound, `DKSS` Kakeya multiplicity bound, and Berlekamp–Welch unique decoding;
3. The full Peano-consistent barrier, conservativity, seven-way `¬InP satWord` equivalence, and
   Gödel incompleteness obstruction (`unconditional_proved_separations_and_conservativity_panorama`,
   `four_barrier_and_escape_route_synthesis`, `pa_cannot_prove_no_contradiction_trigger`). -/
theorem higher_order_mds_rs_capacity_and_peano_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type) [Field F] [Fintype F] {k n : ℕ}, 1 ≤ k → k ≤ n → n + k - 1 ≤ Fintype.card F →
      ∀ {Z : ZeroPattern k n}, IsHallAdmissible Z →
        ∃ (α : Fin n → F) (T : Matrix (Fin k) (Fin k) F), Function.Injective α ∧ T.det ≠ 0 ∧
          IsMDSMatrix (T * vandermondeRect k α) ∧ RealizesZeroPattern (T * vandermondeRect k α) Z) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {L k n : ℕ}, k ≤ n → 1 ≤ L →
      ∀ {G : Matrix (Fin k) (Fin n) F}, IsMDSMatrix G →
        ((IsGZP (L + 1) G ↔ IsMDSOrder (L + 1) G) ∧
          (IsMDSOrder (L + 1) G ↔ IsLDMDSLe L (dualCode G)))) ∧
    (∀ {L : ℕ}, 1 ≤ L → ∀ {R τ : ℚ}, (1 : ℚ) / (L : ℚ) ^ 2 < R → R < 1 → 0 ≤ τ → τ ≤ 1 →
      R ≤ (1 - τ) ^ 2 → τ < ((L : ℚ) / ((L : ℚ) + 1)) * (1 - R)) ∧
    ((∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {L k' n rad : ℕ},
      1 ≤ L → 1 ≤ k' → k' ≤ n → ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 →
      (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
      n + k' * 2 ^ (Nat.floor (10 * (L : ℚ) / ε)) ≤ Fintype.card F →
      ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {L k' n rad : ℕ},
      1 ≤ L → 1 ≤ k' → k' ≤ n → ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 →
      (rad : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (k' : ℚ) - ε * (n : ℚ)) →
      n + L * k' * n * 2 ^ (Nat.floor (3 * ((L : ℚ) + 1) / ε) + 3) ≤ Fintype.card F →
      ∃ α : Fin n → F, Function.Injective α ∧ ∀ (y : Fin n → F) (S : Finset (Fin n → F)),
        (∀ c ∈ S, c ∈ rsEvalCode k' α ∧ hammingDist y c ≤ rad) → S.card ≤ L) ∧
    (∀ (y : Fin 6 → ZMod 29) (S : Finset (Fin 6 → ZMod 29)),
      (∀ c ∈ S, c ∈ rsEvalCode 2 alpha29Punctured ∧ hammingDist y c ≤ 3) → S.card ≤ 3) ∧
    ¬ (∀ (α : Fin 6 → ZMod 13), Function.Injective α →
      ∀ (y : Fin 6 → ZMod 13) (S : Finset (Fin 6 → ZMod 13)),
        (∀ c ∈ S, c ∈ rsEvalCode 2 α ∧ hammingDist y c ≤ 3) → S.card ≤ 3)) ∧
    ((∀ (F : Type) [Field F] [DecidableEq F] (S : Finset F) (r : F → F) {d t : ℕ},
      d * S.card < t ^ 2 → ∀ (L : Finset (Polynomial F)),
        (∀ p ∈ L, p.natDegree ≤ d ∧ t ≤ PNP.STV01ReedSolomonListDecodingCore.rsAgreeCount S r p) →
        L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d)) ∧
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}, 0 < n →
        ∀ {K : Finset (Fin n → F)}, PNP.Dvir09FiniteFieldKakeyaCore.IsKakeyaSet K →
          (Fintype.card F) ^ n ≤ 2 ^ n * K.card) ∧
      (∀ {q : ℕ}, Nat.Prime q → ∀ (n e : ℕ), n + 2 * e < q → ∀ (P ys : List (ZMod q)),
        P.length = n → ys.length = q →
        ((List.range q).filter fun i =>
          decide (ys.getD i 0 ≠ PNP.HardnessVsRandomnessNW.evalZModPoly P (i : ZMod q))).length ≤ e →
        PNP.HiraharaBerlekampWelchCore.bwDecodeZ n e ys = P)) ∧
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (ws : List Word) (input : Word) (fuel : Nat), input.length + 1 ≤ fuel →
        BinaryMachine.evalCode (PNP.ComputableTableCompiler.computableTableCode ws) input fuel =
          some (decide (input ∈ ws))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      ((∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
        (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence))) := by
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  refine ⟨fun F _ _ _ _ hk hkn hq _ hZ => lovett_gm_mds_theorem F hk hkn hq hZ,
    fun F _ _ _ _ _ hkn hL G hG => ⟨isGZP_iff_isMDSOrder (by omega), isMDSOrder_succ_iff_dual_isLDMDSLe hkn hL hG⟩,
    fun {L} hL R τ hRlo hRhi hτ0 hτ1 hJ => generalized_singleton_strict_gap_over_johnson hL hRlo hRhi hτ0 hτ1 hJ,
    randomized_puncturing_does_not_derandomize_explicit_rs,
    ⟨fun F _ _ S r d t ht L hL => PNP.STV01ReedSolomonListDecodingCore.johnson_list_size_bound S r ht L hL,
     fun F _ _ _ _ hn K hK => PNP.Dvir09MultiplicityKakeyaCore.dkss_kakeya_half_pow_nat hn hK,
     fun {q} hq n e hle P ys hP hys hbad =>
       PNP.HiraharaBerlekampWelchCore.bwDecodeZ_eq_of_errors_le hq n e hle P ys hP hys hbad⟩,
    ⟨h7.1, hpan.1.2.1, h4.2.1.1, ⟨hpa.1, hpa.2.2.2.1⟩⟩⟩

end PeanoConsistencyCapstone

end PNP.HigherOrderMDSAndRSCapacityAtlas
