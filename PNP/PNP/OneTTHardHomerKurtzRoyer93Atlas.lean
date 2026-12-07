/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HKR93OneTTReducibilityCore
import PNP.HKR93SelfDiagonalizingECore
import PNP.HKR93OneTTCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Homer–Kurtz–Royer (`1993`) 1-Truth-Table Hardness Collapse Atlas

Unified capstone atlas synthesizing our concrete formalization of Steven Homer, Stuart A. Kurtz,
and James S. Royer, *"On 1-truth-table-hard languages"*, *Theoretical Computer Science*
115(2):383–389 (July 1993), `doi:10.1016/0304-3975(93)90126-e`, and bridging it to five live
repository modules:

1. **Concrete 1-Truth-Table Reducibility & Clocked Transducers
   (`PNP.HKR93OneTTReducibilityCore`):**
   - Exact 4-way classification `OneTTMode` (`constFalse`, `posId`, `negNot`, `constTrue`),
     `TwoTTTable` (`xorTable`, `andTable`), concrete step-counted word transducers (`WProg`,
     `evalProg`, `PolyTransducer`), explicit Gödel coding (`encodeProg`/`decodeProg`), and
     concrete classes `InP`, `InNP`, `InE`, `InEXP`.
   - Concrete reducibilities `RedM`, `Red1TT` (with pair-form equivalence `red1TT_iff_pair_form`),
     `Red1TTDeg`, `Red2TT`, plus `oneTT_pos_or_const_imp_manyOne`.
2. **Self-Diagonalizing `E`/`EXP` Core (`PNP.HKR93SelfDiagonalizingECore`):**
   - Flagship Theorem 1 (`hkr93_1tt_hard_iff_m_hard_E`, `hkr93_1tt_complete_iff_m_complete_E`,
     `hkr93_1tt_hard_iff_m_hard_EXP`, `hkr93_1tt_complete_iff_m_complete_EXP`,
     `hkr93_general_class_1tt_eq_m`): every `≤_{1-tt}^p`-hard language for `E` or `EXP` (or any
     `auxDiagLang`-closed class) is automatically `≤_m^p`-hard.
   - Degree-bounded self-diagonalization (`auxDiagLangDeg`,
     `hkr93_general_complement_closed_deg_collapse`) for any `ClosedUnderPDispatch` class.
3. **General Collapse, Sharpness Contrasts, & Kernel Witnesses
   (`PNP.HKR93OneTTCollapseAndSharpnessTheorem`):**
   - Flagship Theorem 2 (`hkr93_general_complement_closed_collapse`), concrete `InE`-complete
     `boundedHaltE`, concrete `P ⊊ E` separation (`diagNotInP_inE`, `diagNotInP_not_inP`).
   - Contrast 1 (`np_1tt_hard_collapse_iff_np_eq_conp`): why complement closure is essential
     (`coBoundedHaltNP` is unconditionally `≤_{1-tt}^p`-hard for `InNP`, and is `≤_m^p`-hard for
     `InNP` iff `InNP = co-InNP`).
   - Contrast 2 (`twoTT_hard_strictly_weaker_than_m_hard_in_E`): stagewise XOR-splitting
     diagonalization `h2SplitLang` proving `≤_{2-tt}^p`-hardness is strictly weaker than
     `≤_{1-tt}^p`-hardness and `≤_m^p`-hardness in `InE`, plus algebraic `XOR`/`AND` single-query
     obstructions.
   - Flagship Theorem 3 (`hkr93_four_mode_cancellation_decide`,
     `hkr93_twoTT_xor_and_obstruction_decide`, `hkr93_mode_codec_roundtrip_rfl`,
     `hkr93_concrete_evalProg_rfl`).
4. **Five Live Cross-Module Bridges (this module):**
   - **`PNP.FiniteAutomata` (`hkr93_finiteAutomata_bridge`):** Every compiled finite regular
     language `FiniteAutomata.compile words` has indicator `FiniteAutomata.decideWord words` in
     `InP ⊆ InE ⊆ InEXP`, hence reduces via a concrete polynomial-time many-one reduction to
     every `≤_{1-tt}^p`-hard language for `InE` or `InEXP`.
   - **`PNP.ComputablePeanoProof` (`hkr93_computablePeanoProof_bridge`):** Pairs the explicit
     effective Gödel enumeration `encodeProg`/`decodeProg` of `WProg` transducers with
     primitive-recursive Peano proof verification (`checkProofPeanoNat_primrec`,
     `checkProofPeanoNat_iff`).
   - **`PNP.CKSAPTimeEqPSPACETheorem` (`hkr93_cks_aptime_pspace_bridge`):** Pairs
     Chandra–Kozen–Stockmeyer `APTIME = PSPACE` complement closure (`aptime_pspace_simulations`)
     with our general complement-closed collapse (`hkr93_general_complement_closed_deg_collapse`)
     and `E`/`EXP` collapse.
   - **`PNP.SelfReduciblePSPACE` (`hkr93_selfReduciblePSPACE_tqbf_bridge`):** Bridges the
     primitive-recursive `TQBF` language `SelfReduciblePSPACE.qbfWord` and its polynomial-depth
     evaluator (`qbf_in_dspace`) with HKR's `1-tt`-to-many-one hardness collapse on
     `ClosedUnderPDispatch` and `auxDiagLang`-closed classes.
   - **`PNP.GrandBarrierSynthesis` (`oneTT_hard_homer_kurtz_royer93_grand_atlas`):** Grand atlas
     synthesis uniting HKR (`1993`), all four bridges, constructive choice-free circuit separations
     (`unconditional_constructive_separations_choice_free`), and the `NP`/`co-NP` polarity
     equivalence in `four_barrier_and_escape_route_synthesis`.

## Honest Prior-Art & Scope Disclosures

- **Prior art credited:**
  - Steven Homer, Stuart A. Kurtz, and James S. Royer, *"On 1-truth-table-hard languages"*,
    *Theoretical Computer Science* 115(2):383–389 (July 1993),
    `doi:10.1016/0304-3975(93)90126-e`.
  - Osamu Watanabe, *"A comparison of polynomial time completeness notions"*, *Theoretical
    Computer Science* 54(2–3):249–265 (1987), `doi:10.1016/0304-3975(87)90132-0`, who posed
    the `≤_{1-tt}^p` vs. `≤_m^p` completeness question on `E` and proved the `≤_{2-tt}^p`
    completeness separation in `E`.
- **Scope boundaries:**
  1. Our `twoTT_hard_strictly_weaker_than_m_hard_in_E` constructs `h2SplitLang` by classical
     stagewise diagonalization over `boundedHaltE`, proving `Is2TTHard InE h2SplitLang` and
     `¬ Is1TTHard InE h2SplitLang ∧ ¬ IsMHard InE h2SplitLang` (hardness separation); placing the
     separating language itself inside `InE` (`Is2TTComplete InE`) requires an additional
     time-bounded priority construction not formalized here.
  2. For `PSPACE` and `NP` (assuming `NP = co-NP`), polynomial-time mode inspection yields
     unconditional collapse of every fixed-degree `≤_{1-tt}^{O(n^d)}`-hardness to `≤_m^p`-hardness
     (`hkr93_general_complement_closed_deg_collapse`); whether *unrestricted* `≤_{1-tt}^p`-hardness
     collapses on `PSPACE` or `NP` is oracle-sensitive and is not claimed. Compiling `WProg`
     into `CKSAlternatingTMCore.TapeATM` transition tables is likewise outside scope, matching
     the explicit scope boundary of `PNP.CKSAPTimeEqPSPACETheorem`.
  3. This formalization makes no claim toward resolving `P vs NP` or `NP vs co-NP`.
-/

set_option autoImplicit false

namespace PNP.OneTTHardHomerKurtzRoyer93Atlas

open PNP.HKR93
open FFL
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular DFA Languages Reducing to `1-tt`-Hard Sets -/

/-- The finite-automaton decision function `FiniteAutomata.decideWord words` coincides pointwise
with `fun w => decide (w ∈ words)`. -/
theorem decideWord_eq_mem_list (words : List Word) :
    PNP.FiniteAutomata.decideWord words = fun w => decide (w ∈ words) := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [PNP.FiniteAutomata.decideWord_iff]

/-- Every compiled finite-language DFA indicator `FiniteAutomata.decideWord words` belongs to
`InP` (and hence to `InE` and `InEXP`). -/
theorem compiledDFADecideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  rw [decideWord_eq_mem_list words]
  exact finite_lang_inP words

/-- **Bridge 1 (`hkr93_finiteAutomata_bridge`):**
For every finite word list `words : List Word`, the language accepted by
`FiniteAutomata.compile words` is regular (`Language.IsRegular`), its indicator
`FiniteAutomata.decideWord words` lies in `InP ⊆ InE ⊆ InEXP`, and therefore reduces via a
concrete polynomial-time many-one reduction `RedM` (compiled by HKR self-diagonalization) to EVERY
`≤_{1-tt}^p`-hard language `H` for `InE` or `InEXP`. -/
theorem hkr93_finiteAutomata_bridge (words : List Word) :
    Language.IsRegular (PNP.FiniteAutomata.compile words).accepts ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InE (PNP.FiniteAutomata.decideWord words) ∧
    (∀ H : Lang, Is1TTHard InE H → RedM (PNP.FiniteAutomata.decideWord words) H) ∧
    (∀ H : Lang, Is1TTHard InEXP H → RedM (PNP.FiniteAutomata.decideWord words) H) := by
  have hreg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts := by
    have heq : (PNP.FiniteAutomata.compile words).accepts = {w | w ∈ words} := by
      ext w
      exact PNP.FiniteAutomata.compile_accepts words w
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular words
  have hP := compiledDFADecideWord_inP words
  have hE := inP_subset_inE hP
  have hEXP := inE_subset_inEXP hE
  refine ⟨hreg, hP, hE, fun H hH => ?_, fun H hH => ?_⟩
  · exact (hkr93_1tt_hard_iff_m_hard_E H).mp hH _ hE
  · exact (hkr93_1tt_hard_iff_m_hard_EXP H).mp hH _ hEXP

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Enumeration & Primitive-Recursive Proofs -/

/-- `encodeProg` is injective (immediate from left inverse `decodeProg_encodeProg`). -/
theorem encodeProg_injective : Function.Injective encodeProg :=
  Function.LeftInverse.injective decodeProg_encodeProg

/-- **Bridge 2 (`hkr93_computablePeanoProof_bridge`):**
Pairs the effective bijective Gödel coding `encodeProg`/`decodeProg` and universal transducer
enumeration `enumPolyFn` powering HKR's self-diagonalization (`E`/`EXP` collapse) with
primitive-recursive `Peano` proof verification (`ComputablePeanoProof.checkProofPeanoNat_primrec`,
`checkProofPeanoNat_iff`). -/
theorem hkr93_computablePeanoProof_bridge :
    Function.Injective encodeProg ∧
    (∀ p : WProg, decodeProg (encodeProg p) = p) ∧
    (∀ T : PolyTransducer, ∀ x : Word,
      enumPolyFn (Nat.pair (encodeProg T.prog) (Nat.pair T.c T.k)) x = T.fn x) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof (V := ℕ) Peano d φ) ∧
    (∀ H : Lang, Is1TTHard InE H ↔ IsMHard InE H) :=
  ⟨encodeProg_injective, decodeProg_encodeProg, enumPolyFn_code,
   PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   hkr93_1tt_hard_iff_m_hard_E⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `APTIME = PSPACE` Complement Closure & HKR -/

/-- **Bridge 3 (`hkr93_cks_aptime_pspace_bridge`):**
Pairs Chandra–Kozen–Stockmeyer's alternating-time/space theorem (`aptime_pspace_simulations`,
establishing `APTIME` complement closure and `PSPACE ⊆ NPSPACE` alongside `qbfATM_eval`) with
Homer–Kurtz–Royer's general complement-closed collapse: every class satisfying
`ClosedUnderPDispatch` collapses fixed-degree `≤_{1-tt}^{O(n^d)}`-hardness to `≤_m^p`-hardness,
while `auxDiagLang`-closed classes (`InE`, `InEXP`) collapse full `≤_{1-tt}^p`-hardness. -/
theorem hkr93_cks_aptime_pspace_bridge :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (𝒞 : Lang → Prop), ClosedUnderPDispatch 𝒞 → ∀ (d : Nat) (H : Lang),
      Is1TTDegHard 𝒞 d H → IsMHard 𝒞 H) ∧
    (∀ H : Lang, Is1TTHard InEXP H ↔ IsMHard InEXP H) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   fun _ h𝒞 d _ hH => hkr93_general_complement_closed_deg_collapse h𝒞 d hH,
   hkr93_1tt_hard_iff_m_hard_EXP⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `TQBF` Under HKR Hardness Collapse -/

/-- **Bridge 4 (`hkr93_selfReduciblePSPACE_tqbf_bridge`):**
Bridges the canonical `PSPACE`-complete `TQBF` language `SelfReduciblePSPACE.qbfWord`
(`qbfWord_primrec`, `qbf_in_dspace`, `decodeQBF_sound`) with HKR's hardness collapse:
- in any `ClosedUnderPDispatch` class `𝒞`, if `qbfWord` is degree-`d` `1-tt`-hard for `𝒞`, then
  `qbfWord` is automatically `≤_m^p`-hard for `𝒞`, and if `qbfWord ∈ 𝒞`, then `qbfWord` reduces
  via `RedM` to every degree-`d` `1-tt`-hard set for `𝒞`;
- in any `auxDiagLang`-closed class `𝒞` (such as `InE` or `InEXP`), `qbfWord` being
  `≤_{1-tt}^p`-hard for `𝒞` is equivalent to `qbfWord` being `≤_m^p`-hard for `𝒞`. -/
theorem hkr93_selfReduciblePSPACE_tqbf_bridge :
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (𝒞 : Lang → Prop), ClosedUnderPDispatch 𝒞 → ∀ d : Nat,
      (Is1TTDegHard 𝒞 d PNP.SelfReduciblePSPACE.qbfWord →
        IsMHard 𝒞 PNP.SelfReduciblePSPACE.qbfWord) ∧
      (𝒞 PNP.SelfReduciblePSPACE.qbfWord → ∀ H : Lang,
        Is1TTDegHard 𝒞 d H → RedM PNP.SelfReduciblePSPACE.qbfWord H)) ∧
    (∀ (𝒞 : Lang → Prop), (∀ L, 𝒞 L → 𝒞 (auxDiagLang L)) →
      (Is1TTHard 𝒞 PNP.SelfReduciblePSPACE.qbfWord ↔
        IsMHard 𝒞 PNP.SelfReduciblePSPACE.qbfWord)) := by
  refine ⟨PNP.SelfReduciblePSPACE.qbfWord_primrec,
    fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
    fun _ h𝒞 d => ⟨fun h1 => hkr93_general_complement_closed_deg_collapse h𝒞 d h1,
      fun hmem _ hH => hkr93_general_complement_closed_deg_collapse h𝒞 d hH _ hmem⟩,
    fun _ hcl => (hkr93_general_class_1tt_eq_m hcl PNP.SelfReduciblePSPACE.qbfWord).1⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas Capstone -/

/-- **Bridge 5 (`oneTT_hard_homer_kurtz_royer93_grand_atlas`):**
Grand capstone uniting:
1. Homer–Kurtz–Royer (`1993`) Theorem 1 for `InE`, `InEXP`, and every `auxDiagLang`-closed class,
2. General complement-closed fixed-degree collapse (`ClosedUnderPDispatch`),
3. Contrast 1: `NP` complement-closure necessity (`np_1tt_hard_collapse_iff_np_eq_conp`),
4. Contrast 2: unconditional `≤_{2-tt}^p` vs. `≤_{1-tt}^p`/`≤_m^p` strict separation in `InE`
   (`twoTT_hard_strictly_weaker_than_m_hard_in_E`) and algebraic `XOR`/`AND` obstructions,
5. Kernel-checked `decide`/`rfl` witnesses,
6. Live bridges to `FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`,
   `SelfReduciblePSPACE`, and clean non-quantifier-wrapper projections from
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem oneTT_hard_homer_kurtz_royer93_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Flagship Theorem 1: HKR (1993) 1-tt = m collapse on E, EXP, and general classes
    ((∀ H : Lang, (Is1TTHard InE H ↔ IsMHard InE H) ∧ (Is1TTComplete InE H ↔ IsMComplete InE H)) ∧
      (∀ H : Lang, (Is1TTHard InEXP H ↔ IsMHard InEXP H) ∧
        (Is1TTComplete InEXP H ↔ IsMComplete InEXP H)) ∧
      (∀ (𝒞 : Lang → Prop), (∀ L, 𝒞 L → 𝒞 (auxDiagLang L)) → ∀ H : Lang,
        Is1TTHard 𝒞 H ↔ IsMHard 𝒞 H)) ∧
    -- (2) Flagship Theorem 2: General complement-closed collapse & NP = co-NP contrast
    ((∀ (𝒞 : Lang → Prop), ClosedUnderPDispatch 𝒞 → ∀ (d : Nat) (H : Lang),
        Is1TTDegHard 𝒞 d H → IsMHard 𝒞 H) ∧
      Is1TTHard InNP coBoundedHaltNP ∧
      (IsMHard InNP coBoundedHaltNP ↔ (∀ L : Lang, InNP L → InNP (complLang L)))) ∧
    -- (3) Sharpness Contrast 2: 2-tt strictly weaker than 1-tt = m in E + XOR/AND obstructions
    ((∃ H₂ : Lang, Is2TTHard InE H₂ ∧ ¬ Is1TTHard InE H₂ ∧ ¬ IsMHard InE H₂) ∧
      (∀ m : OneTTMode, ¬ ∀ b₁ b₂ : Bool, evalTwoTT xorTable b₁ b₂ = evalMode m b₁) ∧
      (∀ m : OneTTMode, ¬ ∀ b₁ b₂ : Bool, evalTwoTT andTable b₁ b₂ = evalMode m b₁)) ∧
    -- (4) Flagship Theorem 3: Kernel-checked `decide` / `rfl` witnesses
    ((([OneTTMode.constFalse, .posId, .negNot, .constTrue].all fun m =>
        [false, true].all fun lVal =>
          [false, true].all fun hVal =>
            if hkrModeDiagValue m lVal == evalMode m hVal then
              (m != .constFalse) && (m != .constTrue) && (lVal == hVal)
            else true) = true) ∧
      (evalProg (.append (.const (encodeModeBits .negNot)) .id) [true] 10 =
        some ([true, false, true], 8))) ∧
    -- (5) Live Bridges 1–4 (FiniteAutomata, Peano proofs, CKS APTIME = PSPACE, TQBF)
    ((∀ words : List Word, ∀ H : Lang,
        Is1TTHard InE H → RedM (PNP.FiniteAutomata.decideWord words) H) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    -- (6) Clean projections from `GrandBarrierSynthesis`
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  refine ⟨⟨fun H => ⟨hkr93_1tt_hard_iff_m_hard_E H, hkr93_1tt_complete_iff_m_complete_E H⟩,
      fun H => ⟨hkr93_1tt_hard_iff_m_hard_EXP H, hkr93_1tt_complete_iff_m_complete_EXP H⟩,
      fun _ hcl H => (hkr93_general_class_1tt_eq_m hcl H).1⟩,
    ⟨fun _ h𝒞 d _ hH => hkr93_general_complement_closed_deg_collapse h𝒞 d hH,
      np_1tt_hard_collapse_iff_np_eq_conp.1,
      np_1tt_hard_collapse_iff_np_eq_conp.2.1⟩,
    ⟨twoTT_hard_strictly_weaker_than_m_hard_in_E,
      twoTT_xor_no_single_query_factor.1,
      twoTT_and_no_single_query_factor.1⟩,
    ⟨hkr93_four_mode_cancellation_decide,
      hkr93_concrete_evalProg_rfl.1⟩,
    ⟨fun words H hH => (hkr93_finiteAutomata_bridge words).2.2.2.1 H hH,
      PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
      PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.2.2.2⟩⟩

end PNP.OneTTHardHomerKurtzRoyer93Atlas
