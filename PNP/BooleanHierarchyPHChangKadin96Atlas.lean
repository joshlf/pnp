/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CK96PHToBHSigma2AndSharpnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Chang–Kadin (1996) Boolean Hierarchy & Polynomial Hierarchy Collapse Atlas

This top-level atlas integrates the complete Chang–Kadin (1996) formalization
(*The Boolean Hierarchy and the Polynomial Hierarchy: A Closer Connection*,
SIAM J. Comput. 25(2):340–354, doi:10.1137/s0097539790178069) with five live public modules of
the repository:

1. **`PNP.ConstructiveKarpLipton`:** Pairs constructive `P/poly` → `Σ_2` Karp–Lipton collapse and
   the unconditional Shannon-counting language outside `P/poly` (`diagonalHardLang_not_inPPoly`)
   alongside Kadin's `co-NP ⊆ NP/poly` intermediate advice theorem and Chang–Kadin's full
   `PH = BH_{2k-1}(Σ_2^P)` collapse.
2. **`PNP.FiniteAutomata`:** Unconditionally embeds every finite-list regular language
   `FiniteAutomata.decideWord words` into `CK96.InP ⊆ InBH InP 1 ⊆ InBH InNP k ⊆ InBH (InSigmaP 2) k`
   for all `k ≥ 1`, and places finite-list differences into `InBH InP 2` (`DP` over `P`).
3. **`PNP.ComputablePeanoProof`:** Links primitive-recursive Peano proof checking
   (`checkProofPeanoNat`, `primrecRel_proof_peano`) with `DP`-shaped bounded proof-existence
   difference predicates (`BH_2`).
4. **`PNP.CKSAPTimeEqPSPACETheorem`:** Connects 3-alternation quantifier-block evaluation
   (`QPred m V 3 true []`) and alternating polynomial-time / `PSPACE` containment
   (`sigma_in_dspace`, `aptime_pspace_simulations`) with Chang–Kadin's collapse of `Σ_3^P` and all
   of `PH` into `BH_{2k-1}(Σ_2^P)`.
5. **`PNP.GrandBarrierSynthesis`:** Places the Chang–Kadin Boolean/Polynomial Hierarchy collapse
   and exact `⌈log₂(k + 1)⌉` query-sharpness results alongside the repository's seven-way
   `¬ SATCertificate.InP satWord` equivalence and four-barrier synthesis, while keeping `P` vs `NP`
   completely neutral.

## Scope & Model Notes

The core Chang–Kadin collapse theorems are proved within the self-contained, first-principles
`WordProg` polynomial-time model (`PNP.CK96WordAndPHModelCore` through
`PNP.CK96PHToBHSigma2AndSharpnessTheorem`). Unconditionally from `co-BH_k(NP) ⊆ BH_k(NP)`
(`k ≥ 1`), the formalization proves `PH = BH_{2k-1}(Σ_2^P) ⊆ P^{Σ_2^P[⌈log₂(2k)⌉]} ⊆ Δ_3^P`;
under the lifted hypothesis `co-BH_k(Σ_2^P) ⊆ BH_k(Σ_2^P)`, it tightens further to exact
`PH = BH_k(Σ_2^P) ⊆ P^{Σ_2^P[⌈log₂(k+1)⌉]} ⊆ Δ_3^P`.
-/

namespace PNP.CK96.Atlas

open PNP.CK96
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open PNP.CKSAlternatingTimeVsSpaceCore

/-! ## Bridge 1: Constructive Karp–Lipton (`P/poly`) & Non-Uniform Diagonalization -/

/-- **Bridge 1 (`ck96_karp_lipton_bridge`):**
Synthesizes non-uniform circuit/advice collapse routes across `PNP.ConstructiveKarpLipton` and
`PNP.CK96`:
1. Constructive Karp–Lipton (`ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`):
   `SAT ∈ P/poly` collapses `evalPi2` to polynomial-size circuit-list witnesses (`Σ_2`);
2. Unconditional non-uniform separation (`ConstructiveKarpLipton.diagonalHardLang_not_inPPoly`):
   `diagonalHardLang ∉ P/poly`;
3. Chang–Kadin collapse (`ck96_bh_collapse_collapses_full_ph`): for every `k ≥ 1`,
   `co-BH_k(NP) ⊆ BH_k(NP)` yields `co-NP ⊆ NP/poly` (Kadin's sparse advice) and collapses all
   of `PH` to `BH_{2k-1}(Σ_2^P) ⊆ P^{Σ_2^P[⌈log₂(2k)⌉]} ⊆ Δ_3^P`. -/
theorem ck96_karp_lipton_bridge :
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {k : Nat}, 1 ≤ k →
      (∀ L : Lang, InCoBH InNP k L → InBH InNP k L) →
      (∀ L : Lang, InCoNP L → InNPPoly L) ∧
      (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) (2 * k - 1) L) ∧
      (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (2 * k)) L) ∧
      (∀ L : Lang, InPH L → InDeltaP 3 L)) := by
  refine ⟨PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly, ?_⟩
  intro k hk hCol
  have hFull := ck96_bh_collapse_collapses_full_ph hk hCol
  exact ⟨hFull.1, hFull.2.2.2.1, hFull.2.2.2.2.1, hFull.2.2.2.2.2⟩

/-! ## Bridge 2: Finite Automata (`decideWord`) Unconditional Embedding into `CK96.InP` & `BH` -/

/-- Exact singleton-word equality language belongs to `CK96.InP`. -/
theorem singletonWord_inP (w : Word) : InP (fun x : Word => x == w) :=
  polyFn_eq polyFn_id (polyFn_const w)

/-- **Unconditional Regular-to-`InP` Embedding (`finiteAutomata_decideWord_inP`):**
Every finite-list DFA decision function `PNP.FiniteAutomata.decideWord words` belongs
unconditionally to `CK96.InP` (decidable by an explicit oracle-free `WordProg` in polynomial
time). -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  induction words with
  | nil =>
      have hEq : PNP.FiniteAutomata.decideWord ([] : List Word) = constFalseLang := by
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [PNP.FiniteAutomata.decideWord_iff]
        simp [constFalseLang]
      rw [hEq]
      exact inP_constFalse
  | cons w ws ih =>
      have hEq : PNP.FiniteAutomata.decideWord (w :: ws) =
          unionLang (fun x : Word => x == w) (PNP.FiniteAutomata.decideWord ws) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [PNP.FiniteAutomata.decideWord_iff]
        simp only [unionLang, Bool.or_eq_true, beq_iff_eq,
          PNP.FiniteAutomata.decideWord_iff, List.mem_cons]
      rw [hEq]
      exact inP_union (singletonWord_inP w) ih

/-- **Bridge 2 (`ck96_finite_automata_bridge`):**
For every finite word list `words : List Word`:
1. `FiniteAutomata.decideWord words` recognizes a regular language (`list_language_regular`);
2. `FiniteAutomata.decideWord words` lies unconditionally in `CK96.InP = InBH InP 1`;
3. For every `k ≥ 1`, it lies in `InBH InNP k` and `InBH (InSigmaP 2) k`;
4. For any two finite word lists `words₁ words₂`, their difference lies in `InBH InP 2`
   (as well as `InBH InNP 2`). -/
theorem ck96_finite_automata_bridge (words words₁ words₂ : List Word) :
    Language.IsRegular {input : Word | input ∈ words} ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InBH InP 1 (PNP.FiniteAutomata.decideWord words) ∧
    (∀ k : Nat, 1 ≤ k → InBH InNP k (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ k : Nat, 1 ≤ k → InBH (InSigmaP 2) k (PNP.FiniteAutomata.decideWord words)) ∧
    InBH InP 2 (diffLang (PNP.FiniteAutomata.decideWord words₁)
      (PNP.FiniteAutomata.decideWord words₂)) := by
  have hP := finiteAutomata_decideWord_inP words
  have hNP : InNP (PNP.FiniteAutomata.decideWord words) := closedBoolClass_inNP.inPSubset hP
  have hS2 : InSigmaP 2 (PNP.FiniteAutomata.decideWord words) :=
    closedBoolClass_inSigma2.inPSubset hP
  have hDiff : InBH InP 2 (diffLang (PNP.FiniteAutomata.decideWord words₁)
      (PNP.FiniteAutomata.decideWord words₂)) := by
    unfold InBH
    simp only [show (2 : Nat) % 2 = 0 from rfl, ↓reduceIte]
    exact ⟨PNP.FiniteAutomata.decideWord words₁, PNP.FiniteAutomata.decideWord words₂,
      finiteAutomata_decideWord_inP words₁, finiteAutomata_decideWord_inP words₂, fun _ => rfl⟩
  refine ⟨PNP.FiniteAutomata.list_language_regular words, hP, hP, ?_, ?_, hDiff⟩
  · intro k hk
    exact inBH_mono closedBoolClass_inNP hk hNP
  · intro k hk
    exact inBH_mono closedBoolClass_inSigma2 hk hS2

/-! ## Bridge 3: Computable Peano Proof Checking & `DP` (`BH_2`) Difference Predicates -/

/-- Bounded Peano provability predicate: returns `true` iff there exists a proof code `d ≤ B`
satisfying `PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true`. -/
def peanoBoundedProvable (φ B : Nat) : Bool :=
  (List.range (B + 1)).any fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Semantic characterization of `peanoBoundedProvable` against `Proof Peano`. -/
theorem peanoBoundedProvable_iff (φ B : Nat) :
    peanoBoundedProvable φ B = true ↔
      ∃ d : Nat, d ≤ B ∧ Proof (V := Nat) Peano d φ := by
  simp only [peanoBoundedProvable, List.any_eq_true, List.mem_range,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]
  constructor
  · rintro ⟨d, hd, hp⟩; exact ⟨d, Nat.lt_succ_iff.mp hd, hp⟩
  · rintro ⟨d, hd, hp⟩; exact ⟨d, Nat.lt_succ_of_le hd, hp⟩

/-- `DP`-shaped bounded Peano provability difference: `φ₁` has a Peano proof of code `≤ B` while
`φ₂` has no Peano proof of code `≤ B`. -/
def peanoBoundedProofDiff (φ₁ φ₂ B : Nat) : Bool :=
  peanoBoundedProvable φ₁ B && !peanoBoundedProvable φ₂ B

/-- Exact characterization of `peanoBoundedProofDiff` in terms of `Proof Peano`. -/
theorem peanoBoundedProofDiff_iff (φ₁ φ₂ B : Nat) :
    peanoBoundedProofDiff φ₁ φ₂ B = true ↔
      (∃ d : Nat, d ≤ B ∧ Proof (V := Nat) Peano d φ₁) ∧
      (¬ ∃ d : Nat, d ≤ B ∧ Proof (V := Nat) Peano d φ₂) := by
  simp only [peanoBoundedProofDiff, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, peanoBoundedProvable_iff]

/-- **Bridge 3 (`ck96_computable_peano_proof_bridge`):**
Pairs the primitive-recursive Peano proof checker (`PNP.ComputablePeanoProof`) with the
Boolean Hierarchy difference level `DP = InBH InNP 2`:
1. The Peano proof relation is primitive recursive (`primrecRel_proof_peano`);
2. `peanoBoundedProofDiff` exactly captures bounded Peano proof existence minus non-existence;
3. Every difference `diffLang L₁ L₂` of two `CK96.InNP` languages lies in `DP = InBH InNP 2`,
   and if `co-DP ⊆ DP` (`co-BH_2(NP) ⊆ BH_2(NP)`), then `PH = BH_3(Σ_2^P) ⊆ P^{Σ_2^P[2]} ⊆ Δ_3^P`. -/
theorem ck96_computable_peano_proof_bridge :
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ φ₁ φ₂ B : Nat, peanoBoundedProofDiff φ₁ φ₂ B = true ↔
      (∃ d : Nat, d ≤ B ∧ Proof (V := Nat) Peano d φ₁) ∧
      (¬ ∃ d : Nat, d ≤ B ∧ Proof (V := Nat) Peano d φ₂)) ∧
    (∀ L₁ L₂ : Lang, InNP L₁ → InNP L₂ → InBH InNP 2 (diffLang L₁ L₂)) ∧
    ((∀ L : Lang, InCoBH InNP 2 L → InBH InNP 2 L) →
      (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) 3 L) ∧
      (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) 2 L) ∧
      (∀ L : Lang, InPH L → InDeltaP 3 L)) := by
  refine ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    peanoBoundedProofDiff_iff, ?_, ck96_k2_dp_eq_codp_collapses_ph⟩
  intro L₁ L₂ h₁ h₂
  unfold InBH
  simp only [show (2 : Nat) % 2 = 0 from rfl, ↓reduceIte]
  exact ⟨L₁, L₂, h₁, h₂, fun _ => rfl⟩

/-! ## Bridge 4: Alternating Polynomial Time (`APTIME` / `PSPACE`) & 3-Alternation `QPred` -/

/-- Explicit 3-block `Σ_3` expansion of `CKSAPTimeEqPSPACETheorem.QPred m V 3 true []`:
`∃ y₁ ∈ {0,1}^m, ∀ y₂ ∈ {0,1}^m, ∃ y₃ ∈ {0,1}^m, V [y₁, y₂, y₃] = true`. -/
theorem qpred3_iff_exists_forall_exists (m : Nat) (V : List (List Bool) → Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.QPred m V 3 true [] ↔
      ∃ y₁ : List Bool, y₁.length = m ∧
        ∀ y₂ : List Bool, y₂.length = m →
          ∃ y₃ : List Bool, y₃.length = m ∧ V [y₁, y₂, y₃] = true := by
  simp [PNP.CKSAPTimeEqPSPACETheorem.QPred]

/-- **Bridge 4 (`ck96_cks_aptime_pspace_bridge`):**
Connects `PNP.CKSAPTimeEqPSPACETheorem` with the Chang–Kadin collapse of `Σ_3^P` and `PH`:
1. Every 3-alternation `Σ_3` fixed-width quantifier instance `QPred m V 3 true []` is evaluated
   exactly by `dfsEval (sigmaATM m V) ⟨3, true, [], []⟩ (3 * (m + 1)) []` within stack depth
   `≤ 3 * (m + 1)` and binary branching (`sigma_in_dspace`);
2. `APTIME` evaluates within polynomial-depth DFS (`aptime_pspace_simulations`), `PSPACE ⊆ NPSPACE`,
   and `APTIME` is closed under complement;
3. Under `co-BH_k(NP) ⊆ BH_k(NP)` (`k ≥ 1`), every `CK96.InSigmaP 3` language—and indeed every
   language in `CK96.InPH`—collapses into `BH_{2k-1}(Σ_2^P) ⊆ Σ_3^P ∩ Π_3^P`. -/
theorem ck96_cks_aptime_pspace_bridge :
    (∀ (m : Nat) (V : List (List Bool) → Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨3, true, [], []⟩ (3 * (m + 1)) [] = true ↔
        ∃ y₁ : List Bool, y₁.length = m ∧
          ∀ y₂ : List Bool, y₂.length = m →
            ∃ y₃ : List Bool, y₃.length = m ∧ V [y₁, y₂, y₃] = true) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨3, true, [], []⟩ (3 * (m + 1)) [] t' q →
        q.length ≤ 3 * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ {k : Nat}, 1 ≤ k →
      (∀ L : Lang, InCoBH InNP k L → InBH InNP k L) →
      ∀ L : Lang, InPH L →
        InBH (InSigmaP 2) (2 * k - 1) L ∧ InSigmaP 3 L ∧ InPiP 3 L) := by
  refine ⟨?_, ⟨fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl⟩, ?_⟩
  · intro m V
    have hsig := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 3 true
    exact ⟨hsig.1.trans (qpred3_iff_exists_forall_exists m V), hsig.2⟩
  · intro k hk hCol L hL
    have hFull := ck96_bh_collapse_collapses_full_ph hk hCol
    have hBH := (hFull.2.2.2.1 L).mp hL
    have hSP := ck96_bh_sigma2_subset_sigma3_inter_pi3 hBH
    exact ⟨hBH, hSP.1, hSP.2⟩

/-! ## Bridge 5: Grand Barrier Synthesis & Master Chang–Kadin Atlas Theorem -/

/-- **Bridge 5 (`ck96_grand_barrier_bridge`):**
Places the Chang–Kadin Boolean/Polynomial Hierarchy collapse alongside the repository's
seven-way `¬ SATCertificate.InP satWord` characterization (`seven_way_not_inP_satWord_equivalence`),
keeping `SATCertificate.InP satWord` completely neutral while combining:
1. Unconditional `BH` collapse algebra (`bh_eq_cobh_collapses_all_higher_levels`);
2. Exact `⌈log₂(k + 1)⌉` adaptive query tightness (`ck96_threshold_query_complexity_tight`);
3. Seven-way `¬ SATCertificate.InP satWord` equivalence (`GrandBarrierSynthesis`). -/
theorem ck96_grand_barrier_bridge :
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (∀ {C : CompClass}, ClosedBoolClass C → ∀ {k : Nat}, 1 ≤ k →
      (∀ L : Lang, InCoBH C k L → InBH C k L) →
      ∀ m : Nat, k ≤ m →
        ∀ L : Lang, (InBH C m L ↔ InBH C k L) ∧ (InCoBH C m L ↔ InBH C k L)) ∧
    (∀ k : Nat,
      (ThresholdQueryTree.buildThresholdTree k).depth = Nat.clog 2 (k + 1) ∧
      (∀ t : Fin (k + 1),
        (ThresholdQueryTree.buildThresholdTree k).eval t = decide (t.1 % 2 = 1)) ∧
      (∀ T : ThresholdQueryTree k,
        (∀ t : Fin (k + 1), T.eval t = decide (t.1 % 2 = 1)) →
        Nat.clog 2 (k + 1) ≤ T.depth)) :=
  ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    fun {_} hC {_} hk hCol => bh_eq_cobh_collapses_all_higher_levels hC hk hCol,
    ThresholdQueryTree.ck96_threshold_query_complexity_tight⟩

/-- **Master Chang–Kadin (1996) Atlas Theorem (`ck96_master_atlas_theorem`):**
Unified single-theorem entry point certifying all major deliverables of the Chang–Kadin (1996)
formalization and its five repository bridges:
1. **Unconditional Chang–Kadin Collapse:** For every `k ≥ 1`, `co-BH_k(NP) ⊆ BH_k(NP)` implies
   `co-NP ⊆ NP/poly`, `Σ_3^P = Π_3^P`, `PH = BH_{2k-1}(Σ_2^P)`,
   `PH ⊆ P^{Σ_2^P[⌈log₂(2k)⌉]}`, and `PH ⊆ Δ_3^P`.
2. **Lifted Sharp `BH_k(Σ_2^P)` Collapse:** When additionally `co-BH_k(Σ_2^P) ⊆ BH_k(Σ_2^P)`,
   `PH = BH_k(Σ_2^P) ⊆ P^{Σ_2^P[⌈log₂(k+1)⌉]} ⊆ Δ_3^P`.
3. **Boundary Specializations:** `k = 1` (`NP = co-NP ⇒ PH = NP`) and `k = 2`
   (`DP = co-DP ⇒ PH = BH_3(Σ_2^P) ⊆ P^{Σ_2^P[2]} ⊆ Δ_3^P`).
4. **Sharpness Lower Bounds & `decide` Witnesses:** Monotone-chain mind-change lower bound, exact
   `⌈log₂(k + 1)⌉` adaptive query complexity tightness, and finite `decide` witnesses for
   `k = 2, 3, 4` binary search and the `k = 3` hard-sequence telescope.
5. **Five Live Public Bridges:** `ConstructiveKarpLipton`, `FiniteAutomata`,
   `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis` (parametric
   in `[Entailment.Consistent Peano]` for the four-barrier synthesis). -/
theorem ck96_master_atlas_theorem [Entailment.Consistent Peano] :
    -- (1) Full Chang–Kadin PH collapse for every k ≥ 1:
    (∀ {k : Nat}, 1 ≤ k →
      (∀ L : Lang, InCoBH InNP k L → InBH InNP k L) →
      (∀ L : Lang, InCoNP L → InNPPoly L) ∧
      (∀ L : Lang, InSigmaP 3 L ↔ InPiP 3 L) ∧
      (∀ m : Nat, ∀ L : Lang,
        (InSigmaP m L → InBH (InSigmaP 2) (2 * k - 1) L) ∧
        (InPiP m L → InBH (InSigmaP 2) (2 * k - 1) L)) ∧
      (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) (2 * k - 1) L) ∧
      (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (2 * k)) L) ∧
      (∀ L : Lang, InPH L → InDeltaP 3 L)) ∧
    -- (2) Lifted sharp BH_k(Σ_2^P) collapse:
    (∀ {k : Nat}, 1 ≤ k →
      (∀ L : Lang, InCoBH InNP k L → InBH InNP k L) →
      (∀ L : Lang, InCoBH (InSigmaP 2) k L → InBH (InSigmaP 2) k L) →
      (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) k L) ∧
      (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (k + 1)) L) ∧
      (∀ L : Lang, InPH L → InDeltaP 3 L)) ∧
    -- (3) Boundary specializations k = 1 and k = 2:
    (((∀ L : Lang, InCoNP L → InNP L) →
        (∀ L : Lang, InPH L ↔ InNP L) ∧ (∀ L : Lang, InPH L → InBH (InSigmaP 2) 1 L)) ∧
      ((∀ L : Lang, InCoBH InNP 2 L → InBH InNP 2 L) →
        (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) 3 L) ∧
        (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) 2 L) ∧
        (∀ L : Lang, InPH L → InDeltaP 3 L))) ∧
    -- (4) Exact adaptive query tightness, mind-change barrier, and finite decide witnesses:
    ((∀ k : Nat,
        (ThresholdQueryTree.buildThresholdTree k).depth = Nat.clog 2 (k + 1) ∧
        (∀ t : Fin (k + 1),
          (ThresholdQueryTree.buildThresholdTree k).eval t = decide (t.1 % 2 = 1)) ∧
        (∀ T : ThresholdQueryTree k,
          (∀ t : Fin (k + 1), T.eval t = decide (t.1 % 2 = 1)) →
          Nat.clog 2 (k + 1) ≤ T.depth)) ∧
      (¬ ∃ g : Fin 1 → Fin 3 → Bool,
        (∀ j a b, a ≤ b → g j a = true → g j b = true) ∧
        (∀ i : Fin 3, decide (monotoneChainCount g i % 2 = 1) = decide (i.1 % 2 = 1))) ∧
      ((ThresholdQueryTree.buildThresholdTree 2).depth = 2 ∧
        (ThresholdQueryTree.buildThresholdTree 3).depth = 2 ∧
        (ThresholdQueryTree.buildThresholdTree 4).depth = 3) ∧
      (∀ (jStar : Fin 3) (ans : Bool),
        decide ((Finset.univ.filter fun i : Fin 5 =>
          finiteCK96Chain 3 jStar ans i = true).card % 2 = 1) = ans)) ∧
    -- (5) Five live public repository bridges:
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words)) ∧
      PrimrecRel (Proof (V := Nat) Peano) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨fun {_} hk hCol => ck96_bh_collapse_collapses_full_ph hk hCol,
   fun {_} hk hNP hS2 => ck96_lifted_bh_k_sigma2_collapse hk hNP hS2,
   ⟨ck96_k1_np_eq_conp_collapses_ph_to_np, ck96_k2_dp_eq_codp_collapses_ph⟩,
   ⟨ThresholdQueryTree.ck96_threshold_query_complexity_tight,
    xor2_not_single_monotone_layer,
    ⟨ck96_decide_binsearch_k2_trace.1,
     ck96_decide_binsearch_k3_trace.1,
     ck96_decide_binsearch_k4_trace.1⟩,
    fun jStar ans => (ck96_decide_hard_sequence_telescope_k3 jStar ans).2.2⟩,
   ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    finiteAutomata_decideWord_inP,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.CK96.Atlas
