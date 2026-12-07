/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AR88PPrintableAndKolmogorovCore
import PNP.AR88TallyIsomorphismAndUECore
import PNP.AR88OneWayInversionAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Allender–Rubinstein (1988) `P`-Printable Sets Atlas

This atlas module packages the complete formalization of Eric W. Allender and Roy S. Rubinstein,
"`P`-Printable Sets", *SIAM Journal on Computing* 17(6):1193–1202 (1988),
`doi:10.1137/0217075`, across the three core modules (`PNP.AR88PPrintableAndKolmogorovCore`,
`PNP.AR88TallyIsomorphismAndUECore`, `PNP.AR88OneWayInversionAndSharpnessTheorem`), and connects
them to five public repository modules:

1. `PNP.FiniteAutomata`: every finite compiled DFA `(compile words).accepts` is regular,
   `P`-printable, in `P`, of `K^p[O(log n), poly]` Kolmogorov complexity, `P`-isomorphic to a
   tally set in `P`, and `P`-invertibly `1-1` reducible to a tally set in `P`; single-word DFAs
   `wordDFA w₀` are additionally `1`-sparse.
2. `PNP.ComputablePeanoProof`: canonical shortest-proof witness sets for Peano Arithmetic are
   unconditionally `1`-sparse and interface directly with the `E = UE` `1`-sparse `P`-printability
   characterization.
3. `PNP.CKSAPTimeEqPSPACETheorem`: bridges the alternating polynomial-time / `PSPACE` simulation
   package (`aptime_pspace_simulations`, `qbf_in_dspace`) with the `E = UE`, `P = UP`, and
   one-way inversion theorems for `1`-sparse `P`-printability.
4. `PNP.SelfReduciblePSPACE`: bridges local `QBF` self-reducibility tests and the non-existence of
   uniform `QBF`-collapsing oracle solvers with `P`-printability, tally isomorphism, and
   super-logarithmic Kolmogorov density refutation.
5. `PNP.GrandBarrierSynthesis`: unifies all four Allender–Rubinstein flagship theorems, all
   unconditional sharpness separations, and the four bridges above with non-wrapper constructive
   separations (`satActiveVars`, `¬InPPoly diagonalHardLang`), `seven_way_not_inP_satWord_equivalence`,
   and `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.PPrintableSetsAllenderRubinstein88Atlas

open PNP.AR88PPrintableAndKolmogorovCore
open PNP.AR88TallyIsomorphismAndUECore
open PNP.AR88OneWayInversionAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Filtering a fixed finite list of words `S` to entries of length at most `u.length` and
encoding the resulting list lies in `FP`. -/
theorem inFP_encodeList_filter_le_len (S : List Word) :
    InFP (fun u => encodeList (S.filter (fun w => decide (w.length ≤ u.length)))) := by
  induction S with
  | nil =>
      exact inFP_of_eq (inFP_const []) (fun _ => rfl)
  | cons a as ih =>
      have hCond : InFP (fun u => boolWord (decide (a.length ≤ u.length))) :=
        inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin a.length)) inFP_lenBin) inFP_natLe)
          (fun u => by simp only [evalPrim_natLe, evalPrim_lenBin, binToNat_natToBin])
      have hCons := inFP_pair (inFP_const a) ih
      refine inFP_of_eq (inFP_if hCond hCons ih) fun u => ?_
      by_cases h : a.length ≤ u.length
      · simp [h, boolWord, encodeList]
      · simp [h, boolWord]

/-- Canonical duplicate-free shortlex-sorted deduplication of a finite list of words. -/
def sortDedupWords (words : List Word) : List Word :=
  words.foldl (fun acc w => insertSortedDedup w acc) []

/-- `sortDedupWords words` is strictly sorted under `wordLt` and contains exactly the elements of
`words`. -/
theorem sortDedupWords_spec (words : List Word) :
    (sortDedupWords words).Pairwise (fun a b => wordLt a b = true) ∧
    ∀ w : Word, w ∈ sortDedupWords words ↔ w ∈ words := by
  have hgen : ∀ (ws acc : List Word),
      acc.Pairwise (fun a b => wordLt a b = true) →
      (ws.foldl (fun a w => insertSortedDedup w a) acc).Pairwise (fun a b => wordLt a b = true) ∧
      ∀ w : Word, w ∈ ws.foldl (fun a w => insertSortedDedup w a) acc ↔ w ∈ acc ∨ w ∈ ws := by
    intro ws
    induction ws with
    | nil =>
        intro acc hacc
        exact ⟨hacc, fun w => by simp⟩
    | cons x xs ih =>
        intro acc hacc
        have hacc' := pairwise_wordLt_insertSortedDedup x hacc
        obtain ⟨hpw, hmem⟩ := ih (insertSortedDedup x acc) hacc'
        refine ⟨hpw, fun w => ?_⟩
        rw [List.foldl_cons, hmem, mem_insertSortedDedup]
        simp only [List.mem_cons]
        tauto
  obtain ⟨hpw, hmem⟩ := hgen words [] List.Pairwise.nil
  refine ⟨hpw, fun w => ?_⟩
  simpa [sortDedupWords] using hmem w

/-- Every finite language `{w | w ∈ words}` is `P`-printable. -/
theorem finite_list_isPPrintable (words : List Word) :
    IsPPrintable (fun w : Word => w ∈ words) := by
  let S := sortDedupWords words
  obtain ⟨hSpw, hSmem⟩ := sortDedupWords_spec words
  obtain ⟨p, c, d, hp⟩ := inFP_encodeList_filter_le_len S
  refine ⟨p, c, d, fun n => ?_⟩
  let Ln := S.filter (fun w => decide (w.length ≤ n))
  refine ⟨Ln, hSpw.filter _, fun w => ?_, ?_⟩
  · simp only [Ln, List.mem_filter, decide_eq_true_eq, and_comm]
    exact and_congr_right (fun _ => hSmem w)
  · simpa [Ln, unary_length] using hp (unary n)

/-- **Bridge 1a (`PNP.FiniteAutomata.compile`):**
Every finite compiled DFA `(PNP.FiniteAutomata.compile words)` recognizes a language that is
simultaneously regular, `P`-printable, in `P`, of `K^p[O(log n), poly]` Kolmogorov complexity,
`P`-isomorphic to a tally set in `P`, and `P`-invertibly `1-1` reducible to a tally set in `P`. -/
theorem finiteAutomata_compile_pPrintable_and_kolmogorov (words : List Word) :
    let L : Lang := fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts
    Language.IsRegular (PNP.FiniteAutomata.compile words).accepts ∧
    IsPPrintable L ∧
    InP L ∧
    HasLogPolyKolmogorov L ∧
    (∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic L T) ∧
    (∃ T : Lang, IsTally T ∧ InP T ∧ PInvertibleOneOneRed L T) := by
  intro L
  have hEq : L = fun w : Word => w ∈ words := by
    funext w; exact propext (PNP.FiniteAutomata.compile_accepts words w)
  have hReg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts := by
    have h := PNP.FiniteAutomata.list_language_regular words
    have hSet : (PNP.FiniteAutomata.compile words).accepts = ({w | w ∈ words} : Language Bool) := by
      ext w; exact PNP.FiniteAutomata.compile_accepts words w
    rw [hSet]; exact h
  have hPrint : IsPPrintable L := by rw [hEq]; exact finite_list_isPPrintable words
  have hPK := (ar88_pPrintable_iff_inP_and_logKolm L).1 hPrint
  have hIso := (ar88_pPrintable_tally_isomorphism L).1.1 hPrint
  have hRed := (ar88_pPrintable_tally_isomorphism L).2.1 hPrint
  exact ⟨hReg, hPrint, hPK.1, hPK.2, hIso, hRed⟩

/-- **Bridge 1b (`PNP.FiniteAutomata.wordDFA`):**
Every single-word DFA `(PNP.FiniteAutomata.wordDFA w₀)` recognizes a `1`-sparse, regular,
`P`-printable language in `P` with `K^p[O(log n), poly]` complexity. -/
theorem finiteAutomata_wordDFA_oneSparse_pPrintable (w₀ : Word) :
    let L : Lang := fun w => w ∈ (PNP.FiniteAutomata.wordDFA w₀).accepts
    IsOneSparse L ∧ IsPPrintable L ∧ InP L ∧ HasLogPolyKolmogorov L := by
  intro L
  have hEq : L = fun w : Word => w ∈ ([w₀] : List Word) := by
    funext w; simp [L, PNP.FiniteAutomata.wordDFA_accepts]
  have h1 : IsOneSparse L := by
    intro _ w₁ w₂ _ _ h₁ h₂
    rw [hEq] at h₁ h₂
    simp only [List.mem_singleton] at h₁ h₂
    exact h₁.trans h₂.symm
  have hPrint : IsPPrintable L := by rw [hEq]; exact finite_list_isPPrintable [w₀]
  have hPK := (ar88_pPrintable_iff_inP_and_logKolm L).1 hPrint
  exact ⟨h1, hPrint, hPK.1, hPK.2⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Canonical shortest-proof word language for a Peano sentence code `φ`: accepts `w` iff
`wordToNat w` is the least natural-number Peano proof code of `φ`. -/
def PeanoShortestProofLang (φ : ℕ) : Lang :=
  fun w =>
    Proof (V := Nat) Peano (wordToNat w) φ ∧
    ∀ u : Word, Proof (V := Nat) Peano (wordToNat u) φ → wordToNat w ≤ wordToNat u

/-- For every Peano sentence code `φ`, `PeanoShortestProofLang φ` is unconditionally `1`-sparse
(indeed, it contains at most one word across all lengths). -/
theorem peanoShortestProofLang_isOneSparse (φ : ℕ) :
    IsOneSparse (PeanoShortestProofLang φ) := by
  intro _ w₁ w₂ _ _ h₁ h₂
  exact wordToNat_inj (le_antisymm (h₁.2 w₂ h₂.1) (h₂.2 w₁ h₁.1))

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Unites the primitive-recursive Peano proof checker (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`) and unconditional `1`-sparseness of shortest Peano proofs with the
Allender–Rubinstein `E = UE` characterization of `1`-sparse `P`-printability. -/
theorem peano_proof_and_ar88_oneSparse_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ φ : ℕ, IsOneSparse (PeanoShortestProofLang φ)) ∧
    ((∀ L : Lang, InUE L ↔ InE L) →
      ∀ φ : ℕ, InP (PeanoShortestProofLang φ) → IsPPrintable (PeanoShortestProofLang φ)) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    peanoShortestProofLang_isOneSparse,
    fun hEUE φ hP =>
      ar88_E_eq_UE_iff_oneSparseP_pPrintable.1 hEUE _ (peanoShortestProofLang_isOneSparse φ) hP⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs the Chandra–Kozen–Stockmeyer `APTIME`/`PSPACE` and `QBF` depth-first space simulations with
the Allender–Rubinstein `E = UE` and `P = UP` `1`-sparse `P`-printability theorems. -/
theorem cks_aptime_pspace_ar88_bridge :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
          qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    ((∀ L : Lang, InUE L ↔ InE L) ↔ ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) ∧
    ((∀ L : Lang, InUP L → InP L) → ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
    ar88_E_eq_UE_iff_oneSparseP_pPrintable,
    ar88_P_eq_UP_implies_oneSparseP_pPrintable⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs the local self-reducibility characterization of `QBF` solvers and the impossibility of a
uniform `QBF`-collapsing oracle solver with the Allender–Rubinstein Kolmogorov and
super-logarithmic density theorems. -/
theorem selfReducible_qbf_ar88_bridge :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ S : Lang, IsPPrintable S ↔ InP S ∧ HasLogPolyKolmogorov S) ∧
    (InP sqrtDenseLang ∧ ¬ HasLogPolyKolmogorov sqrtDenseLang ∧ ¬ IsPPrintable sqrtDenseLang) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    ar88_pPrintable_iff_inP_and_logKolm,
    ar88_superLog_density_refutes_logKolm⟩

/-! ## Section 5: Grand Unified Atlas (`PNP.GrandBarrierSynthesis`) -/

/-- **Grand Unified Atlas (`pPrintable_sets_allender_rubinstein88_atlas`):**
Unites all four flagship theorems of Allender & Rubinstein (1988), all three unconditional
sharpness separations, all four specialized public `PNP` bridges, and non-wrapper constructive
separations from `PNP.GrandBarrierSynthesis`. -/
theorem pPrintable_sets_allender_rubinstein88_atlas :
    -- (1) Flagship Theorem 1: `P`-printable ↔ `P ∩ K^p[O(log n), poly]`
    (∀ S : Lang, IsPPrintable S ↔ InP S ∧ HasLogPolyKolmogorov S) ∧
    -- (2) Flagship Theorem 2: Tally `P`-isomorphism & `P`-invertible `1-1` reduction
    (∀ S : Lang,
      (IsPPrintable S ↔ ∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic S T) ∧
      (IsPPrintable S ↔ ∃ T : Lang, IsTally T ∧ InP T ∧ PInvertibleOneOneRed S T)) ∧
    -- (3) Flagship Theorem 3 & Corollary: `E = UE ↔` 1-sparse `P` is `P`-printable; `P = UP →` same
    (((∀ L : Lang, InUE L ↔ InE L) ↔ ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) ∧
      ((∀ L : Lang, InUP L → InP L) → ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S)) ∧
    -- (4) Flagship Theorem 4: Honest `1-1` tally one-way inversion equivalence & refutation
    (((∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) ↔
        (∀ f : Word → Word, IsPolyHonestInj f → PolyInvertibleOnTally f)) ∧
      ((∃ f : Word → Word, IsTallyOneWayInj f) →
        (∃ S : Lang, IsOneSparse S ∧ InP S ∧ ¬ IsPPrintable S) ∧
        (¬ ∀ L : Lang, InUE L ↔ InE L) ∧
        (¬ ∀ L : Lang, InUP L → InP L))) ∧
    -- (5) Unconditional sharpness separations
    ((InP UnivLang ∧ IsPRankable UnivLang ∧ ¬ IsSparse UnivLang ∧ ¬ IsPPrintable UnivLang) ∧
      (∃ S : Lang, IsTally S ∧ IsOneSparse S ∧ HasLogPolyKolmogorov S ∧
        ¬ InP S ∧ ¬ IsPPrintable S) ∧
      (InP sqrtDenseLang ∧ ¬ HasLogPolyKolmogorov sqrtDenseLang ∧ ¬ IsPPrintable sqrtDenseLang)) ∧
    -- (6) Bridges to `FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`,
    --     `SelfReduciblePSPACE`, and non-wrapper `GrandBarrierSynthesis`
    ((∀ words : List Word,
        Language.IsRegular (PNP.FiniteAutomata.compile words).accepts ∧
        IsPPrintable (fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts)) ∧
      (∀ φ : ℕ, IsOneSparse (PeanoShortestProofLang φ)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) :=
  ⟨ar88_pPrintable_iff_inP_and_logKolm,
    ar88_pPrintable_tally_isomorphism,
    ⟨ar88_E_eq_UE_iff_oneSparseP_pPrintable, ar88_P_eq_UP_implies_oneSparseP_pPrintable⟩,
    ⟨ar88_oneSparseP_pPrintable_iff_all_tallyInj_invertible,
      ar88_owf_refutes_oneSparseP_pPrintable⟩,
    ⟨ar88_univ_pRankable_inP_not_pPrintable,
      exists_oneSparse_outside_P,
      ar88_superLog_density_refutes_logKolm⟩,
    ⟨fun words =>
        let h := finiteAutomata_compile_pPrintable_and_kolmogorov words
        ⟨h.1, h.2.1⟩,
      peanoShortestProofLang_isOneSparse,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Barrier-Synthesis Companion Atlas (`pPrintable_sets_allender_rubinstein88_barrier_atlas`):**
Under consistency of Peano Arithmetic, pairs the Allender–Rubinstein atlas with the
seven-way `¬InP satWord` equivalence and the four-barrier synthesis from
`PNP.GrandBarrierSynthesis` (with zero legacy complexity wrappers). -/
theorem pPrintable_sets_allender_rubinstein88_barrier_atlas [Entailment.Consistent Peano] :
    ((∀ S : Lang, IsPPrintable S ↔ InP S ∧ HasLogPolyKolmogorov S) ∧
      ((∀ L : Lang, InUE L ↔ InE L) ↔ ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S)) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨⟨ar88_pPrintable_iff_inP_and_logKolm, ar88_E_eq_UE_iff_oneSparseP_pPrintable⟩,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩

end PNP.PPrintableSetsAllenderRubinstein88Atlas
