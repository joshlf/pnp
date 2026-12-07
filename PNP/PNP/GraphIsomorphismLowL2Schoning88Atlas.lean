/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sch88OracleMachineCore
import PNP.Sch88AMProtocolAndGNICore
import PNP.Sch88LowHierarchyL2AndPHCollapseCore
import PNP.Sch88SharpnessAndWitnessTheorem
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Schöning (1988) Atlas: Graph Isomorphism in the Low Hierarchy (`GI ∈ L₂`) and Five Repository Bridges

This module assembles the complete formalization of Uwe Schöning,
*"Graph isomorphism is in the low hierarchy"*, *Journal of Computer and System Sciences*
**37**(3):312–323, 1988 (`doi:10.1016/0022-0000(88)90010-4`; conference version in *STACS '87*,
LNCS 247, pp. 114–124, Springer, 1987, `doi:10.1007/bfb0039599`), and bridges it to five
existing modules in `PNP`:

1. **Bridge 1 (`PNP.MerlinArthurProofSystemsAndCollapse`):**
   Unites Schöning's `NP ∩ co-AM ⊆ L₂`, `GI ∈ NP ∩ co-AM ⊆ L₂`, and
   `GI` `NP`-complete `⇒ PH = Σ₂ᵖ = Π₂ᵖ` with the repository's Boppana–Håstad–Zachos
   `AM ⊆ Π₂ᵖ` and `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ` collapse theorems.
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
   Contrasts Karp–Lipton's non-uniform collapse (`SAT ∈ P/poly ⇒ Π₂ ↔ Σ₂`) and Shannon's
   unconditional `diagonalHardLang ∉ P/poly` with Schöning's uniform collapse
   (`GI` `NP`-hard `⇒ PH = Σ₂ᵖ = Π₂ᵖ`).
3. **Bridge 3 (`PNP.FiniteAutomata`):**
   Explicitly compiles every finite-list DFA decider `PNP.FiniteAutomata.decideWord words` into an
   oracle-free `OracleBoolProg`, proving unconditionally that every finite-list regular language
   lies in `P = L₀ ⊆ L₁ ⊆ L₂`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Constructs an exact fixed-width surjection translating `evalAlt` bounded-length quantifier
   blocks into `PNP.CKSAPTimeEqPSPACETheorem.QPred`, proving that every `Σ_k^{P, A}` language —
   and in particular every oracle-eliminated `Σ_2^{P, GI} = Σ_2^P` language — is decided by
   `sigmaATM` and the deterministic space-bounded path-replay evaluator `dfsEval` in stack depth
   `k * (m + 2)` alongside `aptime_pspace_simulations`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
   bridge and the unified Atlas theorem, combining Schöning's `GI ∈ L₂` and conditional PH
   collapse with the choice-free constructive separations (active-variable SAT equivalence and
   Shannon non-uniform lower bound) and `four_barrier_and_escape_route_synthesis`.

## Honest Scope Boundary
- Every complexity class (`InP0`, `InNP0`, `InCoNP0`, `InAM`, `InAM1`, `InSigmaK`, `InPiK`, `InPH`,
  `InLow`) in `PNP.Sch88` is defined over concrete clocked programs (`OracleWordProg` /
  `OracleBoolProg`) with explicit polynomial step, query, and witness bounds.
- Whether `GI ∈ P` (`GI ∈ L₀`), `GI ∈ co-NP` (`GI ∈ L₁`), `GI` is `NP`-complete, or `PH`
  collapses unconditionally remain open problems and are not resolved here.
-/

namespace PNP.Sch88

/-! ## Section 1: Bridge 1 — Merlin–Arthur Proof Systems and Boppana–Håstad–Zachos Collapse -/

/-- **Bridge 1 (`MerlinArthurProofSystemsAndCollapse`):**
Unites Schöning's `NP ∩ co-AM ⊆ L₂` (`sch88_np_inter_coam_in_L2`), `GI ∈ NP ∩ co-AM`
(`sch88_gi_in_NP_inter_coAM`), `GI ∈ L₂` (`sch88_gi_in_L2`), and `GI` `NP`-hard `⇒ PH = Σ₂ᵖ`
with the Boppana–Håstad–Zachos collapse (`inBM_AM_subset_inBM_PiP2`,
`coNP_in_AM_implies_ph_collapse_sigma2`, and `pBounded_maProofSystem_implies_ph_collapse_sigma2`). -/
theorem sch88_bridge_merlin_arthur_bhz :
    -- (1) Schöning (1988) `NP ∩ co-AM ⊆ L₂` and `GI ∈ NP ∩ co-AM ⊆ L₂`:
    (∀ L : Word → Bool, InNP0 L → InCoAM L → InLow 2 L) ∧
    (InNP0 giLang ∧ InCoAM giLang ∧ InLow 2 giLang) ∧
    -- (2) Schöning conditional PH collapse from `GI` being `NP`-hard:
    (IsNPHardTuring giLang →
      (∀ B : Word → Bool, InPH B → InSigma2 emptyOracle B) ∧
      (∀ B : Word → Bool, InSigma2 emptyOracle B ↔ InPi2 emptyOracle B)) ∧
    -- (3) Boppana–Håstad–Zachos `AM ⊆ Π₂ᵖ` and `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`:
    (∀ L : Word → Bool,
      PNP.MerlinArthurProofSystems.InBM_AM L →
      PNP.SecondOrderPHHierarchy.InBM_PiP 2 L) ∧
    ((∀ K : Word → Bool,
        PNP.BogdanovTrevisanAMDerandCore.InCoNP K →
        PNP.MerlinArthurProofSystems.InBM_AM K) →
      (∀ L : Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_PH L →
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
        PNP.SecondOrderPHHierarchy.InBM_PiP 2 L)) ∧
    ((∃ M : PNP.MerlinArthurProofSystems.MAProofSystem PNP.OptimalProofSystems.unSatWord,
        PNP.MerlinArthurProofSystems.PolyBoundedMAProofs M) →
      (∀ L : Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_PH L →
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L)) := by
  refine ⟨fun _ hNP hCoAM => sch88_np_inter_coam_in_L2 hNP hCoAM,
    ⟨sch88_gi_in_NP, sch88_gi_in_coAM, sch88_gi_in_L2⟩,
    fun hHard =>
      let h := sch88_gi_np_complete_collapses_ph_to_sigma2 hHard
      ⟨h.2.2, fun B => (h.2.1 B).symm⟩,
    fun _ hAM => PNP.MerlinArthurProofSystems.inBM_AM_subset_inBM_PiP2 hAM,
    fun hCoAM =>
      let h := PNP.MerlinArthurProofSystems.coNP_in_AM_implies_ph_collapse_sigma2 hCoAM
      ⟨h.1, h.2.2.1⟩,
    fun hMA =>
      (PNP.MerlinArthurProofSystems.pBounded_maProofSystem_implies_ph_collapse_sigma2 hMA).1⟩

/-! ## Section 2: Bridge 2 — Constructive Karp–Lipton Collapse vs. Schöning's Uniform Collapse -/

/-- **Bridge 2 (`ConstructiveKarpLipton`):**
Contrasts Karp–Lipton's non-uniform circuit collapse (`SAT ∈ P/poly ⇒ Π₂ ↔ Σ₂`) and Shannon's
unconditional separation `diagonalHardLang ∉ P/poly` with Schöning's uniform collapse under
`GI` being `NP`-complete (both many-one and Turing). -/
theorem sch88_bridge_constructive_karp_lipton :
    -- (1) Schöning uniform collapse: `GI` `NP`-complete (many-one or Turing) ⇒ `PH = Σ₂ᵖ = Π₂ᵖ`:
    (IsNPCompleteManyOne giLang →
      (∀ B : Word → Bool, InPH B → InSigma2 emptyOracle B) ∧
      (∀ B : Word → Bool, InSigma2 emptyOracle B ↔ InPi2 emptyOracle B)) ∧
    (IsNPCompleteTuring giLang →
      (∀ B : Word → Bool, InPH B → InSigma2 emptyOracle B) ∧
      (∀ B : Word → Bool, InSigma2 emptyOracle B ↔ InPi2 emptyOracle B)) ∧
    -- (2) Karp–Lipton non-uniform collapse: `SAT ∈ P/poly ⇒ Π₂ ↔ Σ₂`:
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    -- (3) Unconditional constructive Shannon separation `diagonalHardLang ∉ P/poly`:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang := by
  refine ⟨fun h =>
      let r := sch88_gi_np_complete_collapses_ph_to_sigma2 (isNPHardManyOne_to_turing h.2)
      ⟨sch88_gi_np_complete_manyOne_collapses_ph h, fun B => (r.2.1 B).symm⟩,
    fun h =>
      let r := sch88_gi_np_complete_collapses_ph_to_sigma2 h.2
      ⟨r.2.2, fun B => (r.2.1 B).symm⟩,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 3: Bridge 3 — Regular Finite-List DFAs Inside `P = L₀ ⊆ L₁ ⊆ L₂` -/

/-- Compiles a finite list of bitstrings `words : List Word` into an oracle-free `OracleBoolProg`
that checks exact membership `x ∈ words`. -/
def wordListProg : List Word → OracleBoolProg
  | [] => .const false
  | w :: ws => bOr (.eq .id (.const w)) (wordListProg ws)

/-- `wordListProg words` is syntactically oracle-free. -/
theorem isOracleFreeB_wordListProg : ∀ words : List Word, IsOracleFreeB (wordListProg words)
  | [] => trivial
  | _ :: ws => by
    dsimp only [wordListProg, bOr]
    exact ⟨⟨trivial, trivial⟩, isOracleFreeB_wordListProg ws⟩

/-- `wordListProg words` evaluates to `decide (x ∈ words)` on every bitstring `x`. -/
theorem evalB_wordListProg (words : List Word) (x : Word) :
    evalB emptyOracle (wordListProg words) x = decide (x ∈ words) := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordListProg, evalB_bOr, evalB, evalW, ih, List.mem_cons]
    apply Bool.eq_iff_iff.mpr
    simp

/-- Every compiled finite-list DFA decider `PNP.FiniteAutomata.decideWord words` belongs to `P`
(`InP0`). -/
theorem sch88_finiteAutomata_decideWord_in_P0 (words : List Word) :
    InP0 (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨wordListProg words, 0, 0, fun x => ?_⟩
  simp only [evalAlt, evalB_wordListProg, decide_eq_true_eq]
  exact PNP.FiniteAutomata.decideWord_iff words x

/-- **Bridge 3 (`FiniteAutomata`):**
Every finite-list regular language compiled by `PNP.FiniteAutomata.compile` / `decideWord` lies in
`P = L₀`, and hence in every level `L_k` (`L₀ ⊆ L₁ ⊆ L₂`) of Schöning's low hierarchy. -/
theorem sch88_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ x : Word, x ∈ (PNP.FiniteAutomata.compile words).accepts ↔
      PNP.FiniteAutomata.decideWord words x = true) ∧
    InP0 (PNP.FiniteAutomata.decideWord words) ∧
    InLow 0 (PNP.FiniteAutomata.decideWord words) ∧
    InLow 1 (PNP.FiniteAutomata.decideWord words) ∧
    InLow 2 (PNP.FiniteAutomata.decideWord words) := by
  have hP0 := sch88_finiteAutomata_decideWord_in_P0 words
  refine ⟨PNP.FiniteAutomata.list_language_regular words,
    fun x => (PNP.FiniteAutomata.compile_accepts words x).trans
      (PNP.FiniteAutomata.decideWord_iff words x).symm,
    hP0, sch88_inLow_of_inP0 0 hP0, sch88_inLow_of_inP0 1 hP0, sch88_inLow_of_inP0 2 hP0⟩

/-! ## Section 4: Bridge 4 — `Σ_k^{P, A}` and `Σ_2^{P, GI} = Σ_2^P` Inside `CKS` `APTIME = PSPACE` -/

/-- Encodes any bitstring `w` of length `≤ m` into a fixed-length `(m + 1)`-bit block
`0^{m - |w|} 1 w`. -/
def encodeFixedBlock (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ true :: w

/-- Decodes a fixed-length block back to its payload by stripping leading `false` bits and the
delimiter `true` bit. -/
def decodeFixedBlock (y : Word) : Word :=
  (y.dropWhile fun b => b == false).tail

/-- Helper: `dropWhile` never increases list length. -/
private theorem dropWhile_length_le (p : Bool → Bool) :
    ∀ l : List Bool, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [List.dropWhile_cons]
    split_ifs
    · exact (dropWhile_length_le p bs).trans (Nat.le_succ _)
    · exact Nat.le_refl _

/-- `encodeFixedBlock m w` has exact length `m + 1` whenever `w.length ≤ m`. -/
theorem encodeFixedBlock_length {m : Nat} {w : Word} (h : w.length ≤ m) :
    (encodeFixedBlock m w).length = m + 1 := by
  simp only [encodeFixedBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- `decodeFixedBlock` is an exact left inverse of `encodeFixedBlock m`. -/
@[simp] theorem decodeFixedBlock_encodeFixedBlock (m : Nat) (w : Word) :
    decodeFixedBlock (encodeFixedBlock m w) = w := by
  simp [decodeFixedBlock, encodeFixedBlock]

/-- Every `(m + 1)`-bit block decodes to a word of length at most `m`. -/
theorem decodeFixedBlock_length_le {m : Nat} {y : Word} (hy : y.length = m + 1) :
    (decodeFixedBlock y).length ≤ m := by
  unfold decodeFixedBlock
  have hle : (y.dropWhile fun b => b == false).length ≤ m + 1 :=
    (dropWhile_length_le _ y).trans (le_of_eq hy)
  cases h : y.dropWhile fun b => b == false with
  | nil => simp
  | cons b bs =>
    rw [h, List.length_cons] at hle
    simp only [List.tail_cons]; omega

/-- Folds a list of fixed-width quantifier blocks onto base input `x` via `pairWord`. -/
def foldFixedBlocks (x : Word) (ys : List Word) : Word :=
  ys.foldl (fun acc y => pairWord acc (decodeFixedBlock y)) x

/-- Appending one fixed-width block pairs its decoded payload onto the folded input. -/
@[simp] theorem foldFixedBlocks_append_singleton (x : Word) (ys : List Word) (y : Word) :
    foldFixedBlocks x (ys ++ [y]) = pairWord (foldFixedBlocks x ys) (decodeFixedBlock y) := by
  simp [foldFixedBlocks]

/-- **Exact Quantifier-Block Translation (`evalAlt ↔ CKS.QPred`):**
Bounded-length alternating quantification `evalAlt A p m k ex` over words of length `≤ m`
matches `PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1)` over exact `(m + 1)`-bit blocks. -/
theorem evalAlt_iff_cks_QPred (A : Word → Bool) (p : OracleBoolProg) (m : Nat) (x : Word) :
    ∀ (k : Nat) (ex : Bool) (ys : List Word),
      evalAlt A p m k ex (foldFixedBlocks x ys) ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1)
          (fun zs => evalB A p (foldFixedBlocks x zs)) k ex ys
  | 0, _, _ => Iff.rfl
  | k + 1, false, ys => by
    simp only [evalAlt, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    constructor
    · intro h y hy
      exact (evalAlt_iff_cks_QPred A p m x k true (ys ++ [y])).mp <| by
        rw [foldFixedBlocks_append_singleton]
        exact h (decodeFixedBlock y) (decodeFixedBlock_length_le hy)
    · intro h w hw
      have h' := (evalAlt_iff_cks_QPred A p m x k true (ys ++ [encodeFixedBlock m w])).mpr
        (h (encodeFixedBlock m w) (encodeFixedBlock_length hw))
      simpa only [foldFixedBlocks_append_singleton, decodeFixedBlock_encodeFixedBlock] using h'
  | k + 1, true, ys => by
    simp only [evalAlt, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨encodeFixedBlock m w, encodeFixedBlock_length hw,
        (evalAlt_iff_cks_QPred A p m x k false (ys ++ [encodeFixedBlock m w])).mp ?_⟩
      simpa only [foldFixedBlocks_append_singleton, decodeFixedBlock_encodeFixedBlock] using h
    · rintro ⟨y, hy, h⟩
      refine ⟨decodeFixedBlock y, decodeFixedBlock_length_le hy, ?_⟩
      have h' := (evalAlt_iff_cks_QPred A p m x k false (ys ++ [y])).mpr h
      simpa only [foldFixedBlocks_append_singleton] using h'

/-- Every `Σ_k^{P, A}` language is decided by `CKSAPTimeEqPSPACETheorem.sigmaATM` and its
deterministic space-bounded path-replay evaluator `dfsEval` with binary stack depth `k * (m + 2)`. -/
theorem sch88_sigmaK_in_cks_dspace {k : Nat} {A L : Word → Bool} (hL : InSigmaK k A L) :
    ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
      let m := c * (x.length + 1) ^ d
      let V : List (List Bool) → Bool := fun zs => evalB A p (foldFixedBlocks x zs)
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
          ⟨k, true, [], []⟩ (k * (m + 2)) [] = true ↔ L x = true) ∧
      ∀ t' q,
        PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
          ⟨k, true, [], []⟩ (k * (m + 2)) [] t' q →
          q.length ≤ k * (m + 2) ∧ ∀ i ∈ q, i < 2 := by
  rcases hL with ⟨p, c, d, hp⟩
  refine ⟨p, c, d, fun x => ?_⟩
  set m := c * (x.length + 1) ^ d
  set V : List (List Bool) → Bool := fun zs => evalB A p (foldFixedBlocks x zs)
  have hds := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1) V k true
  have htr := evalAlt_iff_cks_QPred A p m x k true []
  simp only [foldFixedBlocks, List.foldl_nil] at htr
  refine ⟨?_, hds.2⟩
  exact hds.1.trans (htr.symm.trans (hp x).symm)

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem`):**
Combining Schöning's `GI ∈ L₂` (`Σ₂^{P, GI} = Σ₂^P`) with `sch88_sigmaK_in_cks_dspace` shows
that every `Σ₂^{P, GI}` language admits an **oracle-free** `2`-block alternating machine and
deterministic polynomial-space path-replay evaluator (`dfsEval` depth `2 * (m + 2)`), paired with
the full CKS `APTIME = PSPACE` two-way simulation theorem. -/
theorem sch88_bridge_cks_aptime_pspace :
    (∀ L : Word → Bool, InSigma2Oracle giLang L →
      ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
        let m := c * (x.length + 1) ^ d
        let V : List (List Bool) → Bool := fun zs => evalB emptyOracle p (foldFixedBlocks x zs)
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
            ⟨2, true, [], []⟩ (2 * (m + 2)) [] = true ↔ L x = true) ∧
        ∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
            ⟨2, true, [], []⟩ (2 * (m + 2)) [] t' q →
            q.length ≤ 2 * (m + 2) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
            ∀ t' q,
              PNP.CKSAlternatingTimeVsSpaceCore.Calls
                (M.toATM x) M.init (x.length ^ k + k) [] t' q →
                q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                  ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                    d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) :=
  ⟨fun _ hL => sch88_sigmaK_in_cks_dspace (sch88_gi_in_L2 _ hL),
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis & Unified Schöning (1988) Atlas -/

/-- **Bridge 5 (`GrandBarrierSynthesis`):**
Unites Schöning's `GI ∈ L₂` & conditional PH collapse with the choice-free active-variable SAT
equivalence, Shannon's unconditional `diagonalHardLang ∉ P/poly`, and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified Atlas theorem below. -/
theorem sch88_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    InLow 2 giLang ∧
    (IsNPCompleteTuring giLang →
      (∀ B : Word → Bool, InPH B → InSigma2 emptyOracle B) ∧
      (∀ B : Word → Bool, InSigma2 emptyOracle B ↔ InPi2 emptyOracle B)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨sch88_gi_in_L2,
    fun h =>
      let r := sch88_gi_np_complete_collapses_ph_to_sigma2 h.2
      ⟨r.2.2, fun B => (r.2.1 B).symm⟩,
    hcf.1, hcf.2.1,
    ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.2.1.1, hfb.2.2.2.1⟩⟩

/-- **Unified Schöning (1988) Atlas Structure:**
Packages all flagship results of the five-module formalization:
1. GMW `IP[2]` completeness/soundness, orbit–stabilizer counting, and `GI ∈ NP ∩ co-AM`;
2. FGMZ perfect-completeness `AM = AM₁`, Schöning's master `NP ∩ co-AM ⊆ L₂`, `GI ∈ L₂`, and
   `GI` `NP`-complete `⇒ PH = Σ₂ᵖ = Π₂ᵖ`;
3. Sharpness (`L₀ = P`, `L₁ ∩ NP = NP ∩ co-NP`, `L₀ ⊆ L₁ ⊆ L₂`, union-bound sharpness) and all
   four `decide`-verified witnesses;
4. All five live public `PNP` bridges. -/
structure Schoning88GILowL2Atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] : Prop where
  -- `GI ∈ NP`, `GNI ∈ AM`, `GI ∈ co-AM`, and `AM = AM₁`.
  gi_in_np_inter_coam : InNP0 giLang ∧ InAM gniLang ∧ InCoAM giLang ∧
    (∀ L : Word → Bool, InAM L → InAM1 L)
  -- Schöning's master theorem (`NP ∩ co-AM ⊆ L₂`) and flagship `GI ∈ L₂` (`Σ₂^{P, GI} = Σ₂^P`).
  np_inter_coam_and_gi_in_L2 :
    (∀ L : Word → Bool, InNP0 L → InCoAM L → InLow 2 L) ∧
    InLow 2 giLang ∧
    (∀ B : Word → Bool, InSigma2Oracle giLang B ↔ InSigma2 emptyOracle B)
  -- Conditional Polynomial Hierarchy collapse under `GI` being `NP`-complete (Turing or many-one).
  ph_collapse_of_gi_np_complete :
    (IsNPCompleteTuring giLang →
      (∀ B : Word → Bool, InPH B → InSigma2 emptyOracle B) ∧
      (∀ B : Word → Bool, InSigma2 emptyOracle B ↔ InPi2 emptyOracle B)) ∧
    (IsNPCompleteManyOne giLang →
      (∀ B : Word → Bool, InPH B → InSigma2 emptyOracle B) ∧
      (∀ B : Word → Bool, InSigma2 emptyOracle B ↔ InPi2 emptyOracle B))
  -- Exact low-hierarchy characterizations `L₀ = P` and `L₁ ∩ NP = NP ∩ co-NP`, plus sharpness
  -- counterexample for `error = 1/k`.
  sharpness_and_levels :
    (∀ L : Word → Bool, InLow 0 L ↔ InP0 L) ∧
    (∀ L : Word → Bool, InNP0 L → (InLow 1 L ↔ InNP0 L ∧ InCoNP0 L)) ∧
    (InLow 0 giLang ↔ InP0 giLang) ∧
    (InLow 1 giLang ↔ InCoNP0 giLang) ∧
    ((List.finRange 4).filter fun r =>
      !(List.finRange 4).any fun i => sharpCounterBranch i r).length = 0
  -- All four `decide`-checked witnesses (`K₃` vs `P₃` `12/12`, `P₃` vs `P₃'` `≤ 6/12`,
  -- `2`-round parallel `≤ 36/144`, union bound `13/16`).
  four_decide_witnesses :
    (gmwChallenges3.filter fun c =>
      proverK3P3 (gmwChallenge k3Graph p3Graph c) == c.1).length = 12 ∧
    (∀ P : SimpleGraphFin 3 → Bool, 2 * gmwAcceptCount p3Graph p3Shift P ≤ 12) ∧
    (∀ P : (Fin 2 → SimpleGraphFin 3) → (Fin 2 → Bool),
      4 * gmwParallelAcceptCount p3Graph p3Shift P ≤ 144) ∧
    ((List.finRange 16).filter fun r =>
      !(List.finRange 3).any fun i => unionWitnessBranch i r).length = 13
  -- Bridge 1 (`MerlinArthurProofSystemsAndCollapse`): BHZ `AM ⊆ Π₂ᵖ` & `coNP ⊆ AM ⇒ PH = Σ₂ᵖ`.
  bridge_merlin_arthur_bhz :
    (∀ L : Word → Bool,
      PNP.MerlinArthurProofSystems.InBM_AM L →
      PNP.SecondOrderPHHierarchy.InBM_PiP 2 L) ∧
    ((∀ K : Word → Bool,
        PNP.BogdanovTrevisanAMDerandCore.InCoNP K →
        PNP.MerlinArthurProofSystems.InBM_AM K) →
      (∀ L : Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_PH L →
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L))
  -- Bridge 2 (`ConstructiveKarpLipton`): `diagonalHardLang ∉ P/poly` and `SAT ∈ P/poly ⇒ Π₂ ↔ Σ₂`.
  bridge_karp_lipton :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)
  -- Bridge 3 (`FiniteAutomata`): every compiled finite-list DFA language lies in `P = L₀ ⊆ L₂`.
  bridge_finite_automata :
    ∀ words : List Word,
      InP0 (PNP.FiniteAutomata.decideWord words) ∧
      InLow 0 (PNP.FiniteAutomata.decideWord words) ∧
      InLow 2 (PNP.FiniteAutomata.decideWord words)
  -- Bridge 4 (`CKSAPTimeEqPSPACETheorem`): `Σ₂^{P, GI} = Σ₂^P` inside deterministic space
  -- `dfsEval` over `sigmaATM`.
  bridge_cks_pspace :
    ∀ L : Word → Bool, InSigma2Oracle giLang L →
      ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
        let m := c * (x.length + 1) ^ d
        let V : List (List Bool) → Bool := fun zs => evalB emptyOracle p (foldFixedBlocks x zs)
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
            ⟨2, true, [], []⟩ (2 * (m + 2)) [] = true ↔ L x = true)
  -- Bridge 5 (`GrandBarrierSynthesis`): choice-free active-variable SAT equivalence and
  -- relativization/natural-proofs/Williams barrier synthesis.
  bridge_grand_barrier :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1)

/-- **Master Capstone (`schoning88_gi_low_l2_atlas`):**
Constructs the complete `Schoning88GILowL2Atlas` uniting Schöning's (1988) `GI ∈ L₂` and
conditional Polynomial Hierarchy collapse theorems, sharpness characterizations, four executable
`decide` witnesses, and all five live public `PNP` bridges. -/
theorem schoning88_gi_low_l2_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Schoning88GILowL2Atlas where
  gi_in_np_inter_coam :=
    ⟨sch88_gi_in_NP, sch88_gni_in_AM, sch88_gi_in_coAM, fun _ h => fgmzs_inAM_to_inAM1 h⟩
  np_inter_coam_and_gi_in_L2 :=
    ⟨fun _ hNP hCoAM => sch88_np_inter_coam_in_L2 hNP hCoAM, sch88_gi_in_L2,
     sch88_sigma2_gi_eq_sigma2⟩
  ph_collapse_of_gi_np_complete :=
    ⟨fun h =>
      let r := sch88_gi_np_complete_collapses_ph_to_sigma2 h.2
      ⟨r.2.2, fun B => (r.2.1 B).symm⟩,
     fun h =>
      let r := sch88_gi_np_complete_collapses_ph_to_sigma2 (isNPHardManyOne_to_turing h.2)
      ⟨sch88_gi_np_complete_manyOne_collapses_ph h, fun B => (r.2.1 B).symm⟩⟩
  sharpness_and_levels :=
    ⟨fun _ => sch88_L0_eq_P, fun _ hNP => sch88_L1_iff_np_inter_conp hNP,
     sch88_gi_in_L0_iff_P, sch88_gi_in_L1_iff_coNP,
     sch88_union_bound_sharpness_counterexample.2⟩
  four_decide_witnesses :=
    ⟨sch88_witness1_k3_p3_completeness_decide.2.1,
     sch88_witness2_p3_iso_flip_soundness_decide.2.2,
     sch88_witness3_parallel2_soundness_decide.2.2.2,
     sch88_witness4_union_bound_16_decide.2.1⟩
  bridge_merlin_arthur_bhz :=
    ⟨sch88_bridge_merlin_arthur_bhz.2.2.2.1,
     fun h => (sch88_bridge_merlin_arthur_bhz.2.2.2.2.1 h).1⟩
  bridge_karp_lipton :=
    ⟨sch88_bridge_constructive_karp_lipton.2.2.2,
     sch88_bridge_constructive_karp_lipton.2.2.1⟩
  bridge_finite_automata := fun words =>
    let b := sch88_bridge_finite_automata words
    ⟨b.2.2.1, b.2.2.2.1, b.2.2.2.2.2⟩
  bridge_cks_pspace := fun L hL => by
    obtain ⟨p, c, d, h⟩ := sch88_bridge_cks_aptime_pspace.1 L hL
    exact ⟨p, c, d, fun x => (h x).1⟩
  bridge_grand_barrier :=
    ⟨sch88_bridge_grand_barrier_synthesis.2.2.1,
     ⟨sch88_bridge_grand_barrier_synthesis.2.2.2.2.1,
      sch88_bridge_grand_barrier_synthesis.2.2.2.2.2.1⟩⟩

end PNP.Sch88
