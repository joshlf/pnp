/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE / LICENSE-MIT.
-/
import PNP.Egidy23BHPrelimCore
import PNP.Egidy23DPCoDPUpwardTheorem
import PNP.Egidy23BHCollapseAndConSatTheorem

/-!
# Atlas for Upward Translation of `p`-Optimal Proof Systems (`Egidy23` §§2–3, 5 + Cor. 41)

Unified entry point exporting the complete `0`-black-box formalization of Sections 2, 3, and 5
(through universal and concrete Corollary 41, excluding Section 4 oracle constructions) of
Egidy, Glaßer, and Herold (*Upward Translation of Optimal and P-Optimal Proof Systems in the
Boolean Hierarchy over NP*, MFCS 2023, `arXiv:2304.14702`, `doi:10.4230/LIPIcs.MFCS.2023.44`):

1. `decide`-verified finite boundary witnesses (`egidy23_encoding_sanity_witness`,
   `egidy23_zero_exponent_boundary_witness`, `egidy23_claim25_delimiter_witness`,
   `egidy23_sec5_distributive_truth_table_witness`, `egidy23_markedJoin_empty_witness`).
2. `Egidy23UpwardTranslationPackage` and `egidy23_upward_translation_atlas` bundling all
   KMT03/Egidy23 Section 2–3–5 upward translation theorems and repo-anchor bridges to
   `ExistsPOptimal`, `ExistsPOptimalSAT`, `ProofSystemsWithAdvice.InBM_BHLevel`, and `BF99.InBH`.
-/

namespace PNP.Egidy23UpwardTranslationAtlas

open PNP.Egidy23BHPrelimCore hiding Word markedJoin
open PNP.Egidy23DPCoDPUpwardTheorem hiding Word
open PNP.Egidy23BHCollapseAndConSatTheorem
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.SATCertificate hiding Word
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word
open PNP.BKM09AdviceAndSparseOracleProofCore hiding Word
open PNP.BKM09OptimalAdviceAndNICCharTheorem hiding Word
open PNP.SecondOrderPHHierarchy (InBM_SigmaP)
open PNP.FiniteDomainIncompletenessConjecturesCore (ExistsPOptimal ExistsPOptimalSAT)

/-- Concrete `decide`-verified round-trip witness for delimiter encodings and capped exponent padding
(`EGIDY23-E1`). -/
theorem egidy23_encoding_sanity_witness :
    isEncPair3 (encPair3 [] [false] [true]) = true ∧
      decPair_1 (encPair3 [] [false] [true]) = [] ∧
      decPair_2 (encPair3 [] [false] [true]) = [false] ∧
      decPair_3 (encPair3 [] [false] [true]) = [true] ∧
      cappedCExpCheck [false] [] [] [] = true ∧
      cappedCExpCheck [false, false] [] [] [false] = true ∧
      allFalse [false, false] = true := by
  decide

/-- Concrete `decide`-verified boundary witness for `Obs 8/10/15/18` at `a = 0` and `b = 0`
(`EGIDY23-E2`). -/
theorem egidy23_zero_exponent_boundary_witness :
    max 1 (3 * 0) = 1 ∧
      max 1 (3 * 1) = 3 ∧
      (0 + 2) ^ max 1 0 ≤ (0 + 4) ^ max 1 (3 * 0) ∧
      9 * (max 1 0) ^ 2 * (max 1 0) + 1 = 10 ∧
      9 * (max 1 1) ^ 2 * (max 1 0) + 1 = 10 ∧
      max 1 (bijNatToWord 0).length = 1 := by
  decide

/-- Concrete `decide`-verified witness of the `Claim 25` / `z(y')` delimiter padding gap at
`a = 0, b = 0, y' = []` (`EGIDY23-E3` / `EGIDY23-E4`). -/
theorem egidy23_claim25_delimiter_witness :
    (false :: encPair3 (bijNatToWord 0) (bijNatToWord 0) []).length = 7 ∧
      (false :: ([] : List Bool)).length = 1 ∧
      (false :: ([] : List Bool)).length <
        (false :: encPair3 (bijNatToWord 0) (bijNatToWord 0) []).length := by
  decide

/-- Exhaustive Boolean truth-table witness (`decide`) for the Section 5 Boolean Hierarchy
distributive identity `!(c₀ || d₀) || a = (!d₀ || a) && !(c₀ && !a)` (`EGIDY23-E5`). -/
theorem egidy23_sec5_distributive_truth_table_witness :
    ∀ c₀ d₀ a : Bool, (!(c₀ || d₀) || a) = ((!d₀ || a) && !(c₀ && !a)) := by
  decide

/-- Concrete `decide` boundary check for `markedJoin satWord coSatWord` on malformed input `[]`
(`EGIDY23-E6`). -/
theorem egidy23_markedJoin_empty_witness :
    markedJoin satWord coSatWord [] = false ∧
      markedJoin satWord coSatWord (false :: []) = false ∧
      markedJoin satWord coSatWord (true :: []) = true := by
  decide

/-- Complete formalized package covering Sections 2, 3, and 5 (including universal and concrete
`SAT`/`coSAT` Corollary 41, excluding Section 4 oracle constructions) of `[Egidy23]`. -/
structure Egidy23UpwardTranslationPackage : Prop where
  -- Universal polynomial-time evaluator completeness (`Prop 1`).
  univ_eval_complete :
    ∀ {f : Word → Word}, CorePolyTimeFn f → ∃ a : Nat, ∀ y : Word, univEvalF a y = f y
  -- `KMT03` Proposition 2 (`p`-optimal closure under `≤_m^p`).
  kmt03_prop2 :
    ∀ {A B : Word → Bool}, ManyOnePolyReduces A B → TotalPS A → HasPOptimalPS B → HasPOptimalPS A
  -- `KMT03` Corollary 3 (`p`-optimal completeness criterion).
  kmt03_cor3 :
    ∀ {𝒞 : (Word → Bool) → Prop} {K : Word → Bool},
      IsClassComplete 𝒞 K → (∃ x, K x = true) →
      (∀ L, 𝒞 L → (∃ x, L x = true) → Nonempty (TotalPS L)) →
      (HasPOptimalPS K ↔ ClassHasPOptimalPS 𝒞)
  -- `KMT03` Proposition 4 (`p`-optimal marked disjoint union).
  kmt03_prop4_disjoint_union :
    ∀ {A B : Word → Bool},
      HasPOptimalPS A → HasPOptimalPS B → HasPOptimalPS (Egidy23BHPrelimCore.markedJoin A B)
  -- `KMT03` Corollary 5 (`p`-optimal invariance under finite differences).
  kmt03_cor5_finite_diff :
    ∀ {A B : Word → Bool} (N : Nat),
      (∀ x : Word, N ≤ x.length → A x = B x) →
      ∀ {xA xB : Word}, A xA = true → B xB = true → (HasPOptimalPS A ↔ HasPOptimalPS B)
  -- `Egidy23` Proposition 6 (clocked padded normal form for every `TotalPS`).
  prop6_padded_normal_form :
    ∀ {L : Word → Bool} (f : TotalPS L),
      ∃ f_pad : TotalPS L, f_pad.PSimulates f ∧
        ∃ p : BinaryMachine.Program, ∃ c d : Nat,
          ∀ w : Word, f_pad.fn w =
            if isEncPair2 w && cappedCExpCheck (decPair_2 w) (List.replicate c false)
                (List.replicate d false) (decPair_1 w) then
              (evalBMCodeOutput (encBMProg p) (decPair_1 w) (decPair_2 w).length).getD (f.fn [])
            else f.fn []
  -- Cold-P2 fix (`Obs 8/10`, `Obs 15/18`, `Claim 24`, `Claim 25` delimiter & `c = 0` bound).
  boundary_fixes_verified :
    (∀ a n : Nat,
      1 ≤ max 1 (3 * a) ∧ 3 * a ≤ max 1 (3 * a) ∧ (n + 2) ^ 1 ≤ (n + 2) ^ max 1 (3 * a)) ∧
    (∀ a b : Nat,
      1 ≤ 9 * (max 1 a) ^ 2 * (max 1 b) + 1 ∧
        3 * max 1 a + max 1 b + 1 ≤ 9 * (max 1 a) ^ 2 * (max 1 b) + 1) ∧
    (∀ f : TotalPS D_lang, ∀ z : Word, (∃ pf : Word, f.fn pf = z) ↔ D_lang z = true) ∧
    (∀ a b : Nat, ∀ y' : Word,
      let q_c := false :: encPair3 (bijNatToWord a) (bijNatToWord b) y'
      q_c.length = 2 * ((bijNatToWord a).length + (bijNatToWord b).length + y'.length) + 7 ∧
        (false :: y').length ≤ q_c.length) ∧
    (∀ c : Nat, 1 ≤ max 1 (bijNatToWord c).length ∧ max 1 (bijNatToWord c).length ≤ c + 1)
  -- `Egidy23` Theorem 7 (`D_lang` → `coD_lang` `p`-optimal upward translation).
  theorem7_dp_to_codp : HasPOptimalPS D_lang → HasPOptimalPS coD_lang
  -- `Egidy23` Corollary 26 (`DP ↔ coDP` `p`-optimal upward translation).
  corollary26_dp_iff_codp : ClassHasPOptimalPS InBM_DP ↔ ClassHasPOptimalPS InBM_coDP
  -- Intersection preserves `p`-optimal proof systems on nonempty overlaps.
  inter_preserves_pOptimal :
    ∀ {A B : Word → Bool}, HasPOptimalPS A → HasPOptimalPS B →
      ∀ {x₀ : Word}, A x₀ = true ∧ B x₀ = true → HasPOptimalPS (fun x => A x && B x)
  -- Section 5 Wagner inclusion `BH_k(𝒞) ⊆ coBH_{k+1}(𝒞)` and distributive identity
  -- `coDP(𝒞) ∧ coBH_k(𝒞) ⊇ coBH_{k+1}(𝒞)`.
  sec5_bh_distributive_identity :
    ∀ {𝒞 : (Word → Bool) → Prop},
      (∀ {A B : Word → Bool}, (∀ x, A x = B x) → 𝒞 A → 𝒞 B) →
      𝒞 (fun _ => false) → 𝒞 (fun _ => true) →
      (∀ {X Y : Word → Bool}, 𝒞 X → 𝒞 Y → 𝒞 (fun x => X x || Y x)) →
      (∀ {k : Nat} {L : Word → Bool}, BH_over 𝒞 k L → CoBH_over 𝒞 (k + 1) L) ∧
      (∀ {k : Nat} {L : Word → Bool}, CoBH_over 𝒞 (k + 1) L →
        ∃ X Y : Word → Bool, CoDP_over 𝒞 X ∧ CoBH_over 𝒞 k Y ∧ ∀ x, L x = (X x && Y x))
  -- `Egidy23` Section 5 universal `BH_k(𝒞)` six-way equivalence.
  sec5_universal_bh_equiv :
    ∀ {𝒞 : (Word → Bool) → Prop}, ClassClosedUnderClosure 𝒞 →
      (ClassHasPOptimalPS (DP_over 𝒞) → ClassHasPOptimalPS (CoDP_over 𝒞)) →
      (ClassHasPOptimalPS (fun L => 𝒞 L ∨ CoBH_over 𝒞 1 L) ↔
        (ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1))) ∧
      ((ClassHasPOptimalPS (BH_over 𝒞 1) ∧ ClassHasPOptimalPS (CoBH_over 𝒞 1)) ↔
        ClassHasPOptimalPS (DP_over 𝒞)) ∧
      (ClassHasPOptimalPS (DP_over 𝒞) ↔ ClassHasPOptimalPS (CoDP_over 𝒞)) ∧
      (ClassHasPOptimalPS (CoDP_over 𝒞) ↔ ∀ k : Nat, ClassHasPOptimalPS (CoBH_over 𝒞 k)) ∧
      ((∀ k : Nat, ClassHasPOptimalPS (CoBH_over 𝒞 k)) ↔
        (∀ k : Nat, ClassHasPOptimalPS (BH_over 𝒞 k)))
  -- `Egidy23` Universal Corollary 41 (`markedJoin K₁ K₂ ↔ 𝒞 ∪ co𝒞`).
  universal_corollary41 :
    ∀ {𝒞 : (Word → Bool) → Prop}, ClassClosedUnderClosure 𝒞 →
      (ClassHasPOptimalPS (DP_over 𝒞) → ClassHasPOptimalPS (CoDP_over 𝒞)) →
      ∀ {K₁ K₂ : Word → Bool},
        IsClassComplete 𝒞 K₁ → IsClassComplete (CoBH_over 𝒞 1) K₂ →
        TotalPS K₁ → TotalPS K₂ → (∃ x₁, K₁ x₁ = true) → (∃ x₂, K₂ x₂ = true) →
        (HasPOptimalPS (markedJoin K₁ K₂) ↔ ClassHasPOptimalPS (fun L => 𝒞 L ∨ CoBH_over 𝒞 1 L))
  -- `Egidy23` Concrete Corollary 41 (`markedJoin satWord coSatWord ↔ ExistsPOptimalSAT ∧
  -- ExistsPOptimal ↔ ∀ k, BH_k(NP) & coBH_k(NP)`).
  concrete_corollary41_sat_cosat :
    (HasPOptimalPS (markedJoin satWord coSatWord) ↔ (ExistsPOptimalSAT ∧ ExistsPOptimal)) ∧
    ((ExistsPOptimalSAT ∧ ExistsPOptimal) ↔
      (∀ k : Nat, ClassHasPOptimalPS (BH_over (InBM_SigmaP 1) k) ∧
        ClassHasPOptimalPS (CoBH_over (InBM_SigmaP 1) k)))
  -- Bridge to existing repo hierarchies (`ProofSystemsWithAdvice.InBM_BHLevel` & `BF99.InBH`).
  repo_hierarchy_bridges :
    ((ExistsPOptimalSAT ∧ ExistsPOptimal) ↔
      ∀ k : Nat, ClassHasPOptimalPS (ProofSystemsWithAdvice.InBM_BHLevel (k + 1))) ∧
    ((∀ k : Nat, ClassHasPOptimalPS (ProofSystemsWithAdvice.InBM_BHLevel (k + 1))) ↔
      ∀ k : Nat, ClassHasPOptimalPS (BF99.InBH k))

/-- Constructive inhabitant of `Egidy23UpwardTranslationPackage` (`0`-BB). -/
theorem egidy23_upward_translation_atlas : Egidy23UpwardTranslationPackage where
  univ_eval_complete := prop1_univEvalF_complete
  kmt03_prop2 := kmt03_prop2_pOptimal
  kmt03_cor3 := kmt03_cor3_complete_pOptimal
  kmt03_prop4_disjoint_union := kmt03_prop4_disjointUnion_pOptimal
  kmt03_cor5_finite_diff := kmt03_cor5_finiteDiff_pOptimal
  prop6_padded_normal_form := egidy23_prop6_padded_ps
  boundary_fixes_verified :=
    ⟨obs8_exponent_bound, obs15_exponent_bound, claim24_img_f_eq_D,
     claim25_z_delimiter_length_bound, fun c =>
       ⟨(h_pad_nonzero_at_c_zero c).1, (h_pad_nonzero_at_c_zero c).2.2⟩⟩
  theorem7_dp_to_codp := dp_to_codp_pOptimal
  corollary26_dp_iff_codp := cor26_DP_iff_coDP_pOptimal
  inter_preserves_pOptimal := fun {_ _} hA hB {_} hx => hasPOptimalPS_inter hA hB hx
  sec5_bh_distributive_identity := fun hext hF hT hU =>
    ⟨fun h => bh_over_subset_coBH_succ hT h,
     fun h => coDP_and_coBH_superset_coBH_succ hext hF hU h⟩
  sec5_universal_bh_equiv := fun hC hT => universal_bh_upward_equiv hC hT
  universal_corollary41 := fun {_} hC hT {_ _} hK1 hK2 f1 f2 h1 h2 =>
    universal_cor41 hC hT hK1 hK2 f1 f2 h1 h2
  concrete_corollary41_sat_cosat := cor41_sat_coSat_iff_BH
  repo_hierarchy_bridges := ⟨cor41_iff_all_repo_bh_levels.2.1, cor41_iff_all_repo_bh_levels.2.2⟩

end PNP.Egidy23UpwardTranslationAtlas
