/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH22GSimulatesFullQRATTheorem
import PNP.QRATSimulatesQEFAndSeparations
import PNP.IndExtFregeUniversalRedSimulationAtlas
import PNP.QuantifiedFregeGEquiv
import PNP.ViToQuantifiedFregeGi
import PNP.DAGResolutionVerifier
import PNP.HeytingFPBinaryBridge
import PNP.OptimalProofSystems
import PNP.GrandBarrierSynthesis

/-!
# Chew–Heule `SAT 2022` `QRAT` and Quantified Sequent Calculus `G` Master Atlas

Synthesis module uniting the Section 3–6 formalization of Chew and Heule (*Relating Existing
Powerful Proof Systems for QBF*, SAT 2022, LIPIcs Vol. 236, `doi:10.4230/LIPIcs.SAT.2022.10`)
with the live `PNP` QBF proof complexity, bounded arithmetic, verifier, and complexity-barrier
infrastructure using zero direct `import Mathlib.*` lines and isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly on the single final
capstone theorem.

## Modules & Bridges United

1. **Polynomial-Size Refutation & Truth Families (`Section 1`):**
   `HasPolyFullG`, `HasPolyFullGTrue`, `HasPolyFullQRAT`, `HasPolyFullQRATTrue`, together with
   polynomial simulation transfers `hasPolyFullG_of_hasPolyFullQRAT`,
   `hasPolyFullGTrue_of_hasPolyFullQRATTrue`, and superpolynomial lower-bound contrapositives.
2. **Chew–Heule `SAT 2022` Rules, `Thms 1–5`, & Separations (`Section 2`):**
   `ch22_qrat_and_eur_g_simulation_atlas`, uniting `ATA`, `QRATA`, clause deletion, reverse
   true-QBF steps (`ATE`, `QRATE`, `clauseAdd`), `QRATU` and direct `UR` (`∀-red`), Resolution-Path
   Independence (`Thm 3`) plus counterexample repairs, `EUR` (`Thm 4`) plus the strict 5-variable
   `EUR` vs `UR` / `QRATU` witness, and Full `QRAT (+ EUR)` simulation (`Thm 5`) + soundness.
3. **Unconditional Peano-Free QBF & Barrier Master Atlas (`Section 3`):**
   `qrat_quantified_sequent_g_unconditional_master_atlas`, uniting `FullQRAT ≤_p FullGProof` with
   `QRATSimulatesQEFAndSeparations` (`QEF`/`QFrege ≤_p ExtQRAT`, strict separations below `QRAT`,
   BBCP transfer barrier), `IndExtFrege + ∀-red` (`9`-way atlas & `6` QBF proof-space bridges),
   `G` hierarchy + `S¹₂` / `T¹₂` (`QuantifiedFregeGEquiv`), `V = ⋃_i V^i → G` and `G_i` lower-bound
   transfers (`ViToQuantifiedFregeGi`), `dagResVerifier`, the physical `BinaryMachine` Heyting
   search lattice (`HeytingFPBinaryBridge`), and the `7`-way `P ≠ NP` equivalence
   (`GrandBarrierSynthesis`).
4. **Isolated Peano-Conditional Capstone (`Section 4`):**
   `qrat_quantified_sequent_g_peano_capstone`, adding `[Entailment.Consistent Peano]` strictly to
   integrate the Gödel II consistency-switched verifier barrier (`OptimalProofSystems`), four
   complexity barriers (`GrandBarrierSynthesis`), and the `IndExtFrege` Peano capstone.
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: Polynomial-Size `FullGProof` / `FullQRAT` Complexity Families -/

/-- A closed `PCNF` family `Φ` admits polynomial-size refutations in Krajíček–Pudlák quantified
sequent calculus `G` (`FullGProof [pcnfToQForm (Φ n)] []`). -/
def HasPolyFullG (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat, ∃ π : FullGProof [pcnfToQForm (Φ n)] [], gDagSize π ≤ C * (n + 2) ^ k

/-- A closed `PCNF` family `Φ` admits polynomial-size truth proofs in quantified sequent calculus
`G` (`FullGProof [] [pcnfToQForm (Φ n)]`). -/
def HasPolyFullGTrue (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat, ∃ π : FullGProof [] [pcnfToQForm (Φ n)], gDagSize π ≤ C * (n + 2) ^ k

/-- A closed `PCNF` family `Φ` admits polynomial-size `FullQRATRefutation`s (with polynomial
prefix-extension and syntactic clause/hint symbol size `fullQRATRefuteSymSize`). -/
def HasPolyFullQRAT (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat,
    ∃ π : FullQRATRefutation (Φ n), fullQRATRefuteSymSize π ≤ C * (n + 2) ^ k

/-- A closed `PCNF` family `Φ` admits polynomial-size `FullQRATTrueProof`s (true-QBF mode with
polynomial syntactic symbol size `fullQRATTrueSymSize`). -/
def HasPolyFullQRATTrue (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat,
    ∃ π : FullQRATTrueProof (Φ n), fullQRATTrueSymSize π ≤ C * (n + 2) ^ k

/-- Polynomial-size `FullQRATRefutation` families compile constructively to polynomial-size
`FullGProof` refutation families (`Chew–Heule '22`, Theorem 5). -/
theorem hasPolyFullG_of_hasPolyFullQRAT (Φ : Nat → PCNF) (h : HasPolyFullQRAT Φ) :
    HasPolyFullG Φ := by
  obtain ⟨C, k, hQ⟩ := h
  refine ⟨10 ^ 7 * C ^ 7, 7 * k, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hQ n
  refine ⟨fullG_theorem5_refute π, Nat.le_trans (fullG_theorem5_refute_size π) ?_⟩
  calc
    10 ^ 7 * (fullQRATRefuteSymSize π) ^ 7 ≤ 10 ^ 7 * (C * (n + 2) ^ k) ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hπ 7)
    _ = 10 ^ 7 * C ^ 7 * (n + 2) ^ (7 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 7, Nat.mul_assoc]

/-- Polynomial-size `FullQRATTrueProof` families compile constructively to polynomial-size
`FullGProof` truth-proof families (`Chew–Heule '22`, Theorem 5 true-QBF mode). -/
theorem hasPolyFullGTrue_of_hasPolyFullQRATTrue (Φ : Nat → PCNF) (h : HasPolyFullQRATTrue Φ) :
    HasPolyFullGTrue Φ := by
  obtain ⟨C, k, hQ⟩ := h
  refine ⟨10 ^ 7 * C ^ 7, 7 * k, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hQ n
  refine ⟨fullG_theorem5_true π, Nat.le_trans (fullG_theorem5_true_size π) ?_⟩
  calc
    10 ^ 7 * (fullQRATTrueSymSize π) ^ 7 ≤ 10 ^ 7 * (C * (n + 2) ^ k) ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hπ 7)
    _ = 10 ^ 7 * C ^ 7 * (n + 2) ^ (7 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 7, Nat.mul_assoc]

/-- Contrapositive lower-bound transfer: superpolynomial `FullGProof` refutation lower bounds
imply superpolynomial `FullQRAT` refutation lower bounds. -/
theorem fullG_superpoly_lb_implies_fullQRAT_superpoly_lb (Φ : Nat → PCNF)
    (hlb : ¬ HasPolyFullG Φ) : ¬ HasPolyFullQRAT Φ :=
  fun hq => hlb (hasPolyFullG_of_hasPolyFullQRAT Φ hq)

/-- Contrapositive lower-bound transfer: superpolynomial `FullGProof` truth-proof lower bounds
imply superpolynomial `FullQRATTrueProof` lower bounds. -/
theorem fullGTrue_superpoly_lb_implies_fullQRATTrue_superpoly_lb (Φ : Nat → PCNF)
    (hlb : ¬ HasPolyFullGTrue Φ) : ¬ HasPolyFullQRATTrue Φ :=
  fun hq => hlb (hasPolyFullGTrue_of_hasPolyFullQRATTrue Φ hq)

/-! ## Section 2: Unified Chew–Heule (`SAT 2022`) `FullQRAT ≤_p G` Atlas -/

/-- **Complete Chew–Heule (`SAT 2022` §4.5 / `doi:10.4230/LIPIcs.SAT.2022.10`) `FullQRAT ≤_p G`
Synthesis:** packages all five paper theorems, rule-by-rule DAG size bounds (`ATA`, `QRATA`,
clause deletion, reverse true-QBF rules, `QRATU`, `UR`), Resolution-Path Independence plus
counterexample repairs, Extended Universal Reduction (`EUR`) with its strict 5-variable witness
separating `EUR` from `UR` and `QRATU`, full `ExtQRAT` / `PaddedQRAT` / `QRAT` / `FullQRAT`
refutation and true-QBF simulations in `FullGProof`, polynomial-family transfers, and soundness. -/
theorem ch22_qrat_and_eur_g_simulation_atlas :
    -- (1) Theorem 1: ATA, QRATA, Deletion, and True-QBF Reverse Rules
    ((∀ (P : Prefix) (F : List QClause) (C : QClause) (hs : List QClause),
        atCheck F C hs = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm (F ++ [C]))],
          gDagSize d ≤
            10 ^ 5 * (qSize (matrixToQForm F) + C.length + hs.length + P.length + 2) ^ 5) ∧
     (∀ (P : Prefix), (prefixVars P).Nodup → ∀ (F : List QClause) (C : QClause) (l : QLit)
        (H : List (QClause × List QClause)),
        quantOf P l.var = some .exist → l ∈ C → hasQRAT P F C l H = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm F)] [wrapPrefix P (matrixToQForm (F ++ [C]))],
          gDagSize d ≤
            10 ^ 6 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 6) ∧
     (∀ (P : Prefix) (M₁ M₂ : List QClause), (∀ c ∈ M₂, c ∈ M₁) →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm M₁)] [wrapPrefix P (matrixToQForm M₂)],
          gDagSize d ≤
            100 * (qSize (matrixToQForm M₁) + qSize (matrixToQForm M₂) + P.length + 2) ^ 3) ∧
     (∀ (P : Prefix) (F : List QClause) (C : QClause) (hs : List QClause),
        atCheck (F.erase C) C hs = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm (F.erase C))]
            [wrapPrefix P (matrixToQForm F)],
          gDagSize d ≤
            2 * 10 ^ 5 * (qSize (matrixToQForm F) + C.length + hs.length + P.length + 2) ^ 5) ∧
     (∀ (P : Prefix), (prefixVars P).Nodup → ∀ (F : List QClause) (C : QClause) (l : QLit)
        (H : List (QClause × List QClause)),
        quantOf P l.var = some .exist → l ∈ C → hasQRAT P (F.erase C) C l H = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm (F.erase C))]
            [wrapPrefix P (matrixToQForm F)],
          gDagSize d ≤
            2 * 10 ^ 6 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 6) ∧
     (∀ (P : Prefix) (F : List QClause) (C : QClause),
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm (F ++ [C]))] [wrapPrefix P (matrixToQForm F)],
          gDagSize d ≤ 10 ^ 4 * (qSize (matrixToQForm F) + C.length + P.length + 2) ^ 3)) ∧
    -- (2) Theorem 2: QRATU (append and replace) and direct Universal Reduction (UR)
    ((∀ (P : Prefix), (prefixVars P).Nodup → ∀ (F : List QClause) (C : QClause) (l : QLit)
        (H : List (QClause × List QClause)),
        quantOf P l.var = some .univ → C ∈ F → qlitNeg l ∉ C →
        hasQRAT P F (reduceLit C l) l H = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm F)]
            [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))],
          gDagSize d ≤
            2 * 10 ^ 5 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 5) ∧
     (∀ (P : Prefix), (prefixVars P).Nodup → ∀ (F : List QClause) (C : QClause) (l : QLit)
        (H : List (QClause × List QClause)),
        quantOf P l.var = some .univ → C ∈ F → qlitNeg l ∉ C →
        hasQRAT P F (reduceLit C l) l H = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm F)]
            [wrapPrefix P (matrixToQForm (F.erase C ++ [reduceLit C l]))],
          gDagSize d ≤
            3 * 10 ^ 5 * (qSize (matrixToQForm F) + C.length + totalHints H + P.length + 2) ^ 5) ∧
     (∀ (P : Prefix), (prefixVars P).Nodup → ∀ (F : List QClause) (C : QClause) (l : QLit),
        quantOf P l.var = some .univ → C ∈ F → qlitNeg l ∉ C → univRedOk P C l = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm F)]
            [wrapPrefix P (matrixToQForm (F ++ [reduceLit C l]))],
          gDagSize d ≤ 10 ^ 4 * (qSize (matrixToQForm F) + C.length + P.length + 2) ^ 3)) ∧
    -- (3) Theorem 3: Resolution-Path Independence & Published Claim Repairs
    ((∀ (P₂ : Prefix), (prefixVars P₂).Nodup → ∀ (ϕ χ₁ : List QClause) (S : Nat → Bool),
        (∀ c ∈ χ₁, c ∈ ϕ) → (∀ p ∈ P₂, p.1 = .exist → S p.2 = true) →
        (∀ p ∈ P₂, p.1 = .univ → S p.2 = false) → (∀ v, S v = true → v ∈ prefixVars P₂) →
        ∃ d : FullGProof
            [wrapPrefix P₂ (matrixToQForm (resPathClauses ϕ χ₁ S)),
             wrapPrefix P₂ (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁)))]
            [wrapPrefix P₂ (matrixToQForm ϕ)],
          gDagSize d ≤ 10 ^ 3 * (qSize (matrixToQForm ϕ) + P₂.length + 2) ^ 5) ∧
     (let C₁ : QClause := [⟨1, true⟩, ⟨2, true⟩]
      let D₂ : QClause := [⟨1, false⟩, ⟨2, true⟩]
      let ϕ : List QClause := [C₁, D₂]
      let χ₁ : List QClause := [C₁]
      let S : Nat → Bool := fun v => v == 2
      let ϕ₁ := resPathClauses ϕ χ₁ S
      let χ₂ := ϕ.filter fun D => !decide (D ∈ ϕ₁)
      let ϕ₂ := resPathClauses ϕ χ₂ S
      let L₁ := resPathLits ϕ χ₁ S
      let L₂ := resPathLits ϕ χ₂ S
      C₁ ∈ ϕ₁ ∧ C₁ ∉ ϕ₂ ∧ ⟨2, true⟩ ∈ C₁ ∧ ⟨2, true⟩ ∈ L₁ ∧ ⟨2, true⟩ ∈ L₂ ∧
        qlitNeg ⟨2, true⟩ ∉ L₂ ∧ combVarForm L₁ L₂ 2 12 22 = .or (.fvar 12) (.fvar 22)) ∧
     (let P : Prefix := [(.exist, 1)]
      let ϕ : List QClause := [[⟨1, true⟩], [⟨1, false⟩]]
      let χ₁ : List QClause := [[⟨1, true⟩]]
      let S : Nat → Bool := fun _ => false
      ¬ SeqValid
          [wrapPrefix P (matrixToQForm (resPathClauses ϕ χ₁ S)),
           wrapPrefix P (matrixToQForm (ϕ.filter fun D => !decide (D ∈ χ₁)))]
          [wrapPrefix P (matrixToQForm ϕ)])) ∧
    -- (4) Theorem 4: Extended Universal Reduction (EUR) & 5-Variable Strict Separation
    ((∀ (P : Prefix), (prefixVars P).Nodup → ∀ (F : List QClause) (C₀ : QClause) (l : QLit),
        eurCheck P F C₀ l = true →
        ∃ d : FullGProof [wrapPrefix P (matrixToQForm F)]
            [wrapPrefix P (matrixToQForm (F.erase C₀ ++ [reduceLit C₀ l]))],
          gDagSize d ≤ 10 ^ 6 * (qSize (matrixToQForm F) + P.length + 2) ^ 5) ∧
     (evalPCNF eurSepPCNF = false ∧
      eurCheck eurSepPrefix eurSepMatrix eurSepTargetClause eurSepTargetLit = true ∧
      (∀ C ∈ eurSepMatrix, ∀ l ∈ C, quantOf eurSepPrefix l.var = some .univ →
        univRedOk eurSepPrefix C l = false) ∧
      (∀ H : List (QClause × List QClause),
        hasQRAT eurSepPrefix eurSepMatrix
          (reduceLit eurSepTargetClause eurSepTargetLit) eurSepTargetLit H = false) ∧
      gDagSize eurSep_fullG_refutation ≤
        10 ^ 7 * (fullQRATRefuteSymSize eurSep_fullQRAT_refutation) ^ 7)) ∧
    -- (5) Theorem 5: Full QRAT (+ EUR) Refutation/Truth Simulations & Soundness
    ((∀ {Φ : PCNF} (π : FullQRATRefutation Φ),
        ∃ p : FullGProof [pcnfToQForm Φ] [],
          gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize π) ^ 7) ∧
     (∀ {Φ : PCNF} (π : FullQRATTrueProof Φ),
        ∃ p : FullGProof [] [pcnfToQForm Φ],
          gDagSize p ≤ 10 ^ 7 * (fullQRATTrueSymSize π) ^ 7) ∧
     (∀ {Φ : PCNF} (π : ExtQRATProof Φ),
        ∃ p : FullGProof [pcnfToQForm Φ] [],
          gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize (extQRATToFull π)) ^ 7) ∧
     (∀ {Φ : PCNF} (π : PaddedQRATProof Φ),
        ∃ p : FullGProof [pcnfToQForm Φ] [],
          gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize (paddedQRATToFull π)) ^ 7) ∧
     (∀ {Φ : PCNF} (π : QRATProof Φ),
        ∃ p : FullGProof [pcnfToQForm Φ] [],
          gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize (qratToFull π)) ^ 7) ∧
     (∀ {Φ : PCNF}, FullQRATRefutation Φ → evalPCNF Φ = false) ∧
     (∀ {Φ : PCNF}, FullQRATTrueProof Φ → evalPCNF Φ = true) ∧
     (∀ Φ : Nat → PCNF, HasPolyFullQRAT Φ → HasPolyFullG Φ) ∧
     (∀ Φ : Nat → PCNF, HasPolyFullQRATTrue Φ → HasPolyFullGTrue Φ)) :=
  ⟨⟨fun P F C hs hat => ⟨fullG_theorem1_ata P F C hs hat, fullG_theorem1_ata_size P F C hs hat⟩,
    fun P hnd F C l H hex hlC hqr =>
      ⟨fullG_theorem1_qrata P hnd F C l H hex hlC hqr,
       fullG_theorem1_qrata_size P hnd F C l H hex hlC hqr⟩,
    fun P M₁ M₂ hsub => ⟨fullG_theorem1_delete P M₁ M₂ hsub, fullG_theorem1_delete_size P M₁ M₂ hsub⟩,
    fun P F C hs hat =>
      ⟨fullG_theorem1_ate_rev P F C hs hat, fullG_theorem1_ate_rev_size P F C hs hat⟩,
    fun P hnd F C l H hex hlC hqr =>
      ⟨fullG_theorem1_qrate_rev P hnd F C l H hex hlC hqr,
       fullG_theorem1_qrate_rev_size P hnd F C l H hex hlC hqr⟩,
    fun P F C => ⟨fullG_theorem1_clauseAdd_rev P F C, fullG_theorem1_clauseAdd_rev_size P F C⟩⟩,
   ⟨fun P hnd F C l H hu hCF hnl hqr =>
      ⟨fullG_theorem2_qratu P hnd F C l H hu hCF hnl hqr,
       fullG_theorem2_qratu_size P hnd F C l H hu hCF hnl hqr⟩,
    fun P hnd F C l H hu hCF hnl hqr =>
      ⟨fullG_theorem2_qratu_replace P hnd F C l H hu hCF hnl hqr,
       fullG_theorem2_qratu_replace_size P hnd F C l H hu hCF hnl hqr⟩,
    fun P hnd F C l hu hCF hnl hok =>
      ⟨fullG_theorem2_univRed P hnd F C l hu hCF hnl hok,
       fullG_theorem2_univRed_size P hnd F C l hu hCF hnl hok⟩⟩,
   ⟨fun P₂ hnd ϕ χ₁ S hsub hS1 hS2 hS3 =>
      ⟨fullG_resPath_independence P₂ hnd ϕ χ₁ S hsub hS1 hS2 hS3,
       fullG_resPath_independence_size P₂ hnd ϕ χ₁ S hsub hS1 hS2 hS3⟩,
    th3_line697_counterexample, th3_unrestricted_prefix_counterexample⟩,
   ⟨fun P hnd F C₀ l heur =>
      ⟨fullG_theorem4_eur P hnd F C₀ l heur, fullG_theorem4_eur_size P hnd F C₀ l heur⟩,
    ⟨eurSep_false, eurSep_eurCheck, eurSep_no_univRed, eurSep_not_qratu, eurSep_fullG_refutation_size⟩⟩,
   ⟨fun π => ⟨fullG_theorem5_refute π, fullG_theorem5_refute_size π⟩,
    fun π => ⟨fullG_theorem5_true π, fullG_theorem5_true_size π⟩,
    @extQRAT_p_simulated_by_fullG, @paddedQRAT_p_simulated_by_fullG, @qrat_p_simulated_by_fullG,
    @fullQRATRefutation_sound, @fullQRATTrueProof_sound,
    hasPolyFullG_of_hasPolyFullQRAT, hasPolyFullGTrue_of_hasPolyFullQRATTrue⟩⟩

/-! ## Section 3: Unconditional (Peano-Free) QBF & Complexity-Barrier Master Atlas -/

/-- **Unconditional Peano-Free QBF Proof Complexity & Barrier Master Atlas:**
Combines `ch22_qrat_and_eur_g_simulation_atlas` (`FullQRAT (+ EUR) ≤_p FullGProof`, `Thms 1–5`,
strict `EUR` witness) without Peano consistency assumptions against all core `PNP` subsystems:
1. `QRATSimulatesQEFAndSeparations`: `QEF` / `QFrege ≤_p ExtQRAT`, strict separations of
   `Q-Res`, `QU-Res`, `LD-Q-Res`, `IR-calc`, `∀Exp+Res`, and `AC⁰-Frege + ∀-red` below `QRAT`,
   and the unconditional BBCP transfer barrier (`qrat_superpoly_lb_implies_ef_or_circuit_lb`);
2. `IndExtFregeUniversalRedSimulationAtlas`: the `9`-way `IndExtFrege + ∀-red` simulation atlas
   and the `6`-pillar QBF proof-space and complexity-barrier bridge;
3. `QuantifiedFregeG`: `G_0 ≡_p Frege`, `G_1^* ≡_p EF`, full `G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G`,
   `S¹₂ → G_1^* ≡_p EF`, `T¹₂ → G_1 ≤_p G_2^*`, and `EF ↔ G_1^*` / `G_2^* ⟹ G_1` LB transfers;
4. `SecondOrderPHHierarchy`: `V = ⋃_i V^i → G` polynomial translation and `G_i → V^i`
   lower-bound independence transfers (`Σ^B_i ∪ Π^B_i`, `Σ^B_0`, `Π^B_1`);
5. `DAGResolutionVerifier`: `CorePolyTimeFn` canonical `DAGRes` verifier soundness/completeness;
6. `HeytingFPBinaryBridge`: exact `CorePolyTimeFn ↔ BMPolyTimeFn` equivalence, physical
   Heyting search algebra (`BMSearchIdeal`), classical `LEM` / Peirce failure, and diagonal
   refutation unsolvability;
7. `GrandBarrierSynthesis`: `7`-way neutral equivalence for `¬ SATCertificate.InP satWord`. -/
theorem qrat_quantified_sequent_g_unconditional_master_atlas :
    -- (1) FullQRAT (+ EUR) <=_p G, true-QBF simulation, soundness, and EUR separation
    ((∀ {Φ : PCNF} (π : FullQRATRefutation Φ),
        ∃ p : FullGProof [pcnfToQForm Φ] [],
          gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize π) ^ 7) ∧
     (∀ {Φ : PCNF} (π : FullQRATTrueProof Φ),
        ∃ p : FullGProof [] [pcnfToQForm Φ],
          gDagSize p ≤ 10 ^ 7 * (fullQRATTrueSymSize π) ^ 7) ∧
     (evalPCNF eurSepPCNF = false ∧
      eurCheck eurSepPrefix eurSepMatrix eurSepTargetClause eurSepTargetLit = true ∧
      (∀ H : List (QClause × List QClause),
        hasQRAT eurSepPrefix eurSepMatrix
          (reduceLit eurSepTargetClause eurSepTargetLit) eurSepTargetLit H = false)) ∧
     (∀ {Φ : PCNF}, FullQRATRefutation Φ → evalPCNF Φ = false) ∧
     (∀ {Φ : PCNF}, FullQRATTrueProof Φ → evalPCNF Φ = true) ∧
     (∀ Φ : Nat → PCNF, HasPolyFullQRAT Φ → HasPolyFullG Φ) ∧
     (∀ Φ : Nat → PCNF, HasPolyFullQRATTrue Φ → HasPolyFullGTrue Φ)) ∧
    -- (2) EF/Frege + forall-red <=_p ExtQRAT, strict separations, & BBCP barrier
    ((∀ {Φ : PCNF} (π : PNP.QBFFregeStrategyCore.QEFProof Φ),
        ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2) ∧
     (∀ {Φ : PCNF} (π : PNP.QBFFregeStrategyCore.QFregeProof Φ),
        ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2) ∧
     (∀ n : Nat,
        (∃ π : ExtQRATProof (PNP.QBFSemanticHardFamilies.equalityQBF n), π.size ≤ 3 * n + 1) ∧
        (∀ π : QResProof (PNP.QBFSemanticHardFamilies.equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : QUResProof (PNP.QBFSemanticHardFamilies.equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : ForallExpResProof (PNP.QBFSemanticHardFamilies.equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : PNP.IRMCalcCore.IRCalcProof (PNP.QBFSemanticHardFamilies.equalityQBF n),
          2 ^ n ≤ π.size)) ∧
     (∀ n : Nat, 1 ≤ n →
        ∃ π : ExtQRATProof (PNP.QBFStrategyLowerBounds.qparityPCNF n), π.size ≤ 10 * n) ∧
     (∀ d A k : Nat, ∀ π : (n : Nat) → 1 ≤ n →
        PNP.QBFFregeStrategyCore.QAC0FregeProof d (PNP.QBFStrategyLowerBounds.qparityPCNF n),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).symbolSize ≤ A * (n + 2) ^ k)) ∧
     (∀ Φ : Nat → PCNF,
        (∃ (C₀ k₀ : Nat), ∀ n : Nat,
          (Φ n).qprefix.length +
            PNP.ExtendedAndSubstitutionFrege.PForm.listFormSize
              (PNP.QBFFregeStrategyCore.pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀) →
        ¬ PNP.QRATSimulatesQEFAndSeparations.HasPolyExtQRAT Φ →
        ¬ PNP.QBFFregeGenuineTransfer.HasPolyQEF Φ ∧
        ¬ PNP.QBFFregeGenuineTransfer.HasPolyCircuitStrategyAndEF Φ)) ∧
    -- (3) 9-way IndExtFrege + forall-red atlas & 6 QBF proof-space bridges
    ((∀ {Φ : PCNF} (π : QRATProof Φ),
        ∃ π' : PNP.ImplicationFreeDependencySchemesCore.IndExtFregeProof
            (PNP.HenkinDQBFAndDependencyCalc.pcnfToDQBF Φ),
          π'.proofSize ≤
            10 ^ 60 * (PNP.IndExtFregeUniversalRedSimulationAtlas.qratSymSize π) ^ 19) ∧
     (∀ {Φ : PCNF} (π : PNP.IRMCalcCore.IRCalcProof Φ),
        ∃ π' : PNP.ImplicationFreeDependencySchemesCore.IndExtFregeProof
            (PNP.HenkinDQBFAndDependencyCalc.pcnfToDQBF Φ),
          π'.proofSize ≤
            10 ^ 30 * (PNP.IndExtFregeUniversalRedSimulationAtlas.irCalcSymSize π) ^ 12) ∧
     (∀ {Φ : PCNF},
        PNP.ImplicationFreeDependencySchemesCore.IndExtFregeProof
            (PNP.HenkinDQBFAndDependencyCalc.pcnfToDQBF Φ) →
          evalPCNF Φ = false) ∧
     (∀ n : Nat, ∀ π : PNP.QBFBlackboardSpaceCore.QResSpaceProof
        (PNP.QBFQuantifierGatedSpaceLB.qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
     (∀ n : Nat, ∀ π : PNP.QBFBlackboardSpaceCore.QResSpaceProof
        (PNP.QBFSemanticHardFamilies.equalityQBF n), n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length)) ∧
    -- (4) Krajicek-Pudlak G hierarchy, S^1_2 / T^1_2, and V = union V^i -> G
    ((∀ {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ),
        ∃ p : FullGProof Γ Δ, gDagSize p = gDagSize π) ∧
     (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n}
        (π : PNP.ExtendedFregeTFNPWitnessing.EFProof cnf),
        ∃ p : GStarProof 1
          (cnf.map fun c =>
            fregeToQForm (PNP.BoundedDepthFregeAndInterpolation.clauseToFrege c)) [],
          gStarStepCount p ≤ 14 * π.size + 3) ∧
     (∀ {L : List (Nat × PNP.ParisWilkieAC0FregeIndependence.NumTerm)}
        {Γ Δ : List PNP.SecondOrderPHHierarchy.SOFormula},
        PNP.SecondOrderPHHierarchy.VFullProof L Γ Δ →
        ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ Lenv : Nat → Nat),
          PNP.SecondOrderPHHierarchy.ValidLenEnv L ρ Lenv →
          ∃ p : FullGProof (Γ.map (PNP.SecondOrderPHHierarchy.translateSOForm ρ Lenv))
              (Δ.map (PNP.SecondOrderPHHierarchy.translateSOForm ρ Lenv)),
            ∀ B : Nat, 2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, Lenv X ≤ B) →
              gDagSize p ≤ C * B ^ E) ∧
     (∀ {i : Nat}, 1 ≤ i →
        ∀ {L : List (Nat × PNP.ParisWilkieAC0FregeIndependence.NumTerm)}
          {φ : PNP.SecondOrderPHHierarchy.SOFormula},
          PNP.SecondOrderPHHierarchy.IsSigmaOrPiB i φ = true →
          ∀ (ρ_fam L_fam : Nat → Nat → Nat) (d : Nat),
            (∀ n, PNP.SecondOrderPHHierarchy.ValidLenEnv L (ρ_fam n) (L_fam n)) →
            (∀ n y, ρ_fam n y ≤ (n + 2) ^ d) →
            (∀ n X, L_fam n X ≤ (n + 2) ^ d) →
            (∀ C E : Nat, ∃ n : Nat,
              ∀ p : GDAGProof i [] [PNP.SecondOrderPHHierarchy.translateSOForm
                  (ρ_fam n) (L_fam n) φ],
                C * (n + 2) ^ E < gDagSize p) →
            PNP.SecondOrderPHHierarchy.ViProof i L [] [φ] → False)) ∧
    -- (5) Canonical DAG-Res Cook-Reckhow verifier, Physical Heyting Lattice, & 7-way P != NP
    ((∀ {n : Nat} (φ : PNP.FiniteSearch.Formula n) (pf : PNP.ProofAutomatabilityCore.BWord),
        PNP.DAGResolutionVerifier.dagResVerifier.accepts
          (PNP.SATCertificate.encodeFormula φ) pf = true ↔
          PNP.DAGResolutionVerifier.checkDAGProofWord
            (PNP.SATCertificate.encodeFormula φ) pf = true) ∧
     (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n}
        {pf : PNP.ProofAutomatabilityCore.BWord},
        PNP.DAGResolutionVerifier.dagResVerifier.accepts
          (PNP.SATCertificate.encodeFormula cnf.toFormula) pf = true →
        ∃ π : PNP.DAGResolutionWidthSize.DAGResProof cnf, π.size ≤ pf.length) ∧
     (∀ f : PNP.BinaryMachine.Word → PNP.BinaryMachine.Word,
        PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔
          PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
     (∀ I J K : PNP.HeytingFPBinaryBridge.BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) ∧
     (¬ PNP.HeytingFPBinaryBridge.InBMFP
          PNP.HeytingRefutationLattice.diagSearch.toSearchProblem ∧
      ∀ d : Nat, ¬ PNP.HeytingFPBinaryBridge.InBMFP
        (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d
          PNP.HeytingRefutationLattice.diagSearch.toSearchProblem)) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hc := ch22_qrat_and_eur_g_simulation_atlas
  have hi := PNP.IndExtFregeUniversalRedSimulationAtlas.indExtFrege_nine_way_simulation_atlas
  have hb := PNP.IndExtFregeUniversalRedSimulationAtlas.indExtFrege_qbf_space_barriers_bridge
  have hg := g_hierarchy_and_bounded_arith_synthesis
  have hh := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  refine ⟨⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1,
      ⟨hc.2.2.2.1.2.1, hc.2.2.2.1.2.2.1, hc.2.2.2.1.2.2.2.2.1⟩,
      hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨@PNP.QRATSimulatesQEFAndSeparations.qef_p_simulated_by_extQRAT,
     @PNP.QRATSimulatesQEFAndSeparations.qfrege_p_simulated_by_extQRAT,
     fun n => ⟨PNP.QRATSimulatesQEFAndSeparations.qRes_strictly_below_qrat.2.2.1 n,
       PNP.QRATSimulatesQEFAndSeparations.qRes_strictly_below_qrat.2.2.2.2 n,
       PNP.QRATSimulatesQEFAndSeparations.quRes_strictly_below_qrat.2.2.2.2 n,
       PNP.QRATSimulatesQEFAndSeparations.ldQRes_irCalc_forallExp_beaten_by_qrat.2.2.2.1 n,
       PNP.QRATSimulatesQEFAndSeparations.ldQRes_irCalc_forallExp_beaten_by_qrat.2.2.2.2 n⟩,
     PNP.QRATSimulatesQEFAndSeparations.ac0FregeForallRed_strictly_below_qrat.2.1,
     PNP.QRATSimulatesQEFAndSeparations.ac0FregeForallRed_strictly_below_qrat.2.2,
     fun Φ hp hlb =>
       let t := PNP.QRATSimulatesQEFAndSeparations.qrat_superpoly_lb_implies_ef_or_circuit_lb Φ hp hlb
       ⟨t.1, t.2.1⟩⟩,
    ⟨hi.1.2.2.2.2.2.2.2.2.2, hi.1.2.2.2.2.2.2.2.1, hi.2.1.2.1, hb.2.1.2.1, hb.2.2.1.1⟩,
    ⟨hg.2.2.1.2.2, hg.2.1.1, fun {_ _ _} π =>
        PNP.SecondOrderPHHierarchy.vFull_translates_to_poly_fullG π,
     @PNP.SecondOrderPHHierarchy.gi_superpoly_lb_implies_vi_unprovable⟩,
    ⟨@PNP.DAGResolutionVerifier.dagResVerifier_accepts_formula_iff,
     @PNP.DAGResolutionVerifier.dagResVerifier_accepts_cnf_sound,
     hh.1, hh.2.1, hh.2.2.2.2.2.2.2.2.2, hb.2.2.2.2.2⟩⟩

/-! ## Section 4: Isolated Peano-Conditional Grand Capstone -/

/-- **Final Peano-Conditional Grand Capstone (`CH '22` `QRAT`/`G` + `IndExtFrege` + `PNP`):**
Sole theorem in this file assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the unconditional Peano-free QBF and complexity-barrier master atlas with the
Gödel II unprovable soundness of `switchedUnsatPred` (`OptimalProofSystems`), the four formal
complexity barriers (`GrandBarrierSynthesis`), and the `IndExtFrege + ∀-red` Peano capstone. -/
theorem qrat_quantified_sequent_g_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional FullQRAT (+ EUR) <=_p FullGProof & EF/QEF simulations
    ((∀ {Φ : PCNF} (π : FullQRATRefutation Φ),
        ∃ p : FullGProof [pcnfToQForm Φ] [],
          gDagSize p ≤ 10 ^ 7 * (fullQRATRefuteSymSize π) ^ 7) ∧
     (∀ {Φ : PCNF} (π : FullQRATTrueProof Φ),
        ∃ p : FullGProof [] [pcnfToQForm Φ],
          gDagSize p ≤ 10 ^ 7 * (fullQRATTrueSymSize π) ^ 7) ∧
     (∀ {Φ : PCNF} (π : PNP.QBFFregeStrategyCore.QEFProof Φ),
        ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- (2) Godel II consistency-switched OptimalProofSystems barrier
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OptimalProofSystems.switchedSoundnessSentence) ∧
    -- (3) IndExtFrege + forall-red Peano capstone (PA bounds & Natural Proofs switch)
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S))
          n S) ∧
     (∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢
        ∼PNP.FiniteObstruction.boundedProofLE K) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    -- (4) Relativization, white-box non-extensionality, Natural Proofs, & Williams barriers
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  let m := qrat_quantified_sequent_g_unconditional_master_atlas
  let ic := PNP.IndExtFregeUniversalRedSimulationAtlas.indExtFrege_universal_simulation_and_barriers_peano_capstone
  let g := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨m.1.1, m.1.2.1, m.2.1.1, m.2.2.2.2.2.2.2.2.2⟩,
   PNP.OptimalProofSystems.consistency_switched_verifier_unprovable_soundness,
   ic.2.2.1,
   ⟨ic.2.2.2, g.2.2.2.1⟩⟩

end PNP.CH22QRAT
