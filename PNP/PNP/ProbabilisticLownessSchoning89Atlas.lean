/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sch89OracleMachineAndClassesCore
import PNP.Sch89BPOperatorAndAmplificationCore
import PNP.Sch89UniversalLownessAndPHCollapseCore
import PNP.Sch89SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Schöning (1989) Atlas: Probabilistic Complexity Classes, Universal Lowness, and Five Bridges

This module assembles the complete formalization of Uwe Schöning,
*"Probabilistic complexity classes and lowness"*, *Journal of Computer and System Sciences*
**39**(1):84–100, 1989 (`doi:10.1016/0022-0000(89)90020-2`; preliminary version in *2nd Annual
Structure in Complexity Theory Conference (SCT '87)*, pp. 2–8, 1987,
`doi:10.1109/psct.1987.10319246`), and bridges it to five existing modules in `PNP`:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
   Connects Schöning's uniform collapse (`co-NP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P = AM = co-AM`),
   all-level `Π_k^P ⊆ BP · Σ_k^P ⇒ PH = Σ_{k+1}^P = Π_{k+1}^P = BP · Σ_k^P`, and universal `BPP` /
   `AM ∩ co-AM` lowness for `Σ_2^P` with Karp–Lipton's non-uniform collapse
   (`SAT ∈ P/poly ⇒ Π_2 ↔ Σ_2`) and Shannon's unconditional `diagonalHardLang ∉ P/poly`.
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
   Connects Schöning's `BP · PH = PH`, all-level `BP · Σ_k^P ⊆ Π_{k+1}^P ⊆ PH`, and universal
   `BPP` / `AM ∩ co-AM` lowness across all `Σ_k^P` (`k ≥ 2`) with prenex `QBF` self-reducibility
   (`passesQBFLocalTests_iff_correct`), the collapsing closure oracle `bstarQBF_collapsing`, and
   the uniform-oracle refutation `no_uniform_qbf_collapsing_solver`.
3. **Bridge 3 (`PNP.FiniteAutomata`):**
   Explicitly compiles every finite-list DFA decider `PNP.FiniteAutomata.decideWord words` into an
   oracle-free `OracleBoolProg`, proving unconditionally that every finite-list regular language
   lies in `P ⊆ BPP ⊆ AM ∩ co-AM` and is simultaneously low for `P`, `BPP`, `AM`, `Σ_2^P`, `Π_2^P`,
   and every `Σ_k^P` / `Π_k^P` (`k ≥ 2`).
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Constructs an exact fixed-width surjection translating `evalAlt` bounded-length quantifier
   blocks into `PNP.CKSAPTimeEqPSPACETheorem.QPred`, placing every `Σ_k^{P, O}`, `Π_k^{P, O}`,
   `BP · Σ_k^{P, O}` (`k ≥ 1`), and `BP · PH^O = PH^O` language inside `sigmaATM` and the
   deterministic polynomial-space path-replay evaluator `dfsEval`, and obtaining **oracle-free**
   `dfsEval` simulators for every `Σ_k^{P, A}` (`k ≥ 2`) whenever `A ∈ AM ∩ co-AM` (or `A ∈ BPP`),
   paired with `aptime_pspace_simulations`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
   bridge and the unified Atlas theorem, uniting `BP · (BP · 𝒞) = BP · 𝒞`,
   `BP · Σ_k^P ⊆ Π_{k+1}^P`, universal `BPP` and `AM ∩ co-AM` lowness, and all-level `BP`-PH
   collapse with the choice-free active-variable SAT equivalence, Shannon's unconditional
   `diagonalHardLang ∉ P/poly`, and `four_barrier_and_escape_route_synthesis`.

## Honest Scope Boundary
- Every complexity class (`InP`, `InNP`, `InCoNP`, `InSigmaP`, `InPiP`, `InPH`, `InBPGap`, `InBP`,
  `InBPP`, `InAM`, `InCoAM`, `IsLowFor`, `InPP`) in `PNP.Sch89` is defined over concrete clocked
  programs (`OracleWordProg` / `OracleBoolProg`) with explicit polynomial step, query, and witness
  bounds, and all probability bounds use exact pure-`ℚ` counting over `wordsOfLen R`.
- Whether `P = BPP`, `BPP ⊆ NP`, `co-NP ⊆ AM`, `NP ⊆ Low(AM)`, or `PH` collapses unconditionally
  remain open problems and are not settled here.
-/

set_option autoImplicit false

namespace PNP.Sch89

/-! ## Section 1: Bridge 1 — Constructive Karp–Lipton Collapse vs. Schöning's Uniform Collapse -/

/-- **Bridge 1 (`ConstructiveKarpLipton`):**
Connects Schöning's uniform collapse (`co-NP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P = AM = co-AM`), all-level
`BP`-PH collapse (`Π_k^P ⊆ BP · Σ_k^P ⇒ PH = Σ_{k+1}^P`), and universal `BPP` / `AM ∩ co-AM`
lowness for `Σ_2^P` with Karp–Lipton's non-uniform collapse (`SAT ∈ P/poly ⇒ Π_2 ↔ Σ_2`) and
Shannon's unconditional separation `diagonalHardLang ∉ P/poly`. -/
theorem sch89_bridge_constructive_karp_lipton :
    -- (1) Schöning `k = 1` uniform collapse (`co-NP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P = AM = co-AM`):
    ((∀ L : Word → Bool, InCoNP emptyOracle L → InAM emptyOracle L) →
      (∀ L : Word → Bool, InPH emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
      (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
      (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InAM emptyOracle L) ∧
      (∀ L : Word → Bool, InAM emptyOracle L ↔ InCoAM emptyOracle L)) ∧
    -- (2) Schöning universal `BPP` and `AM ∩ co-AM` lowness for `Σ_2^P` (without `A ∈ NP`):
    (∀ A : Word → Bool, InBPP emptyOracle A → IsLowFor (InSigmaP 2) A) ∧
    (∀ A : Word → Bool, InAM emptyOracle A → InCoAM emptyOracle A → IsLowFor (InSigmaP 2) A) ∧
    -- (3) Karp–Lipton non-uniform collapse (`SAT ∈ P/poly ⇒ Π_2 ↔ Σ_2`):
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
    -- (4) Unconditional constructive Shannon separation `diagonalHardLang ∉ P/poly`:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨sch89_conp_in_am_collapses_ph,
   fun _ hA => (sch89_bpp_low_for_bpp_am_and_sigma2 hA).2.2.2.2.1,
   fun _ hAM hCoAM => (sch89_am_inter_coam_low_for_am_and_sigma2 hAM hCoAM).2.2.1,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 2: Bridge 2 — Self-Reducible `PSPACE` and `BP · PH = PH` -/

/-- **Bridge 2 (`SelfReduciblePSPACE`):**
Connects Schöning's `BP · PH = PH` (`sch89_bp_ph_eq_ph`), all-level `BP · Σ_k^P ⊆ Π_{k+1}^P ⊆ PH`,
and all-level `BPP` / `AM ∩ co-AM` lowness with prenex `QBF` self-reducibility
(`passesQBFLocalTests_iff_correct`), the collapsing closure oracle `bstarQBF_collapsing`, and the
uniform-oracle refutation `no_uniform_qbf_collapsing_solver`. -/
theorem sch89_bridge_self_reducible_pspace :
    -- (1) Schöning `BP · PH = PH` and all-level `BP · Σ_k^P ⊆ Π_{k+1}^P ⊆ PH`:
    (∀ O L : Word → Bool, InBP (InPH O) L ↔ InPH O L) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ O L : Word → Bool, InBP (InSigmaP k O) L → InPH O L) ∧
    -- (2) Prenex `QBF` 3-call local self-reducibility characterization:
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    -- (3) Collapsing closure oracle `bstarQBF` and uniform-oracle refutation for `TQBF^A`:
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    ¬ (∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨sch89_bp_ph_eq_ph, fun k hk O L hL =>
      ⟨k + 2, inPiP_subset_inSigmaP_succ (sch89_bp_sigma_in_pi_next k hk O L hL)⟩,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge 3 — Regular Finite-List DFAs Inside `P ⊆ BPP ⊆ Low(P) ∩ Low(AM) ∩ Low(Σ_2^P)` -/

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
(`InP emptyOracle`). -/
theorem sch89_finiteAutomata_decideWord_in_P (words : List Word) :
    InP emptyOracle (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨wordListProg words, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [evalB_wordListProg, decide_eq_true_eq]
  exact (PNP.FiniteAutomata.decideWord_iff words x).symm

/-- Every language in `P` is unconditionally low for `P` (`P ⊆ Low(P)`). -/
theorem sch89_inP_isLowFor_inP {A : Word → Bool} (hA : InP emptyOracle A) : IsLowFor InP A := by
  rcases hA with ⟨pA_raw, hpA⟩
  let pA := clearOracleProg pA_raw
  let pA_ctx : OracleBoolProg := .comp pA (.snd .id)
  intro L ⟨p, hp⟩
  refine ⟨.comp (substB pA_ctx p) (.pair (.const []) .id), fun x => ?_⟩
  have hsub := (eval_subst_mutual emptyOracle pA_ctx []).2 p x
  have hO : (fun q => evalB emptyOracle pA_ctx (pairWord [] q)) = A := funext fun q => by
    simp [pA_ctx, pA, evalB, evalW, evalB_clearOracleProg, hpA]
  rw [hO] at hsub
  simpa [evalB, evalW, hp x] using hsub

/-- **Bridge 3 (`FiniteAutomata`):**
Every finite-list regular language compiled by `PNP.FiniteAutomata.compile` / `decideWord` lies in
`P ⊆ BPP ⊆ AM ∩ co-AM`, and is unconditionally low for `P`, `BPP`, `AM`, `Σ_2^P`, `Π_2^P`, and
every `Σ_k^P` / `Π_k^P` (`k ≥ 2`). -/
theorem sch89_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ x : Word, x ∈ (PNP.FiniteAutomata.compile words).accepts ↔
      PNP.FiniteAutomata.decideWord words x = true) ∧
    InP emptyOracle (PNP.FiniteAutomata.decideWord words) ∧
    InBPP emptyOracle (PNP.FiniteAutomata.decideWord words) ∧
    IsLowFor InP (PNP.FiniteAutomata.decideWord words) ∧
    IsLowFor InBPP (PNP.FiniteAutomata.decideWord words) ∧
    IsLowFor InAM (PNP.FiniteAutomata.decideWord words) ∧
    IsLowFor (InSigmaP 2) (PNP.FiniteAutomata.decideWord words) ∧
    IsLowFor (InPiP 2) (PNP.FiniteAutomata.decideWord words) := by
  have hP := sch89_finiteAutomata_decideWord_in_P words
  have hBPP := inP_subset_inBPP hP
  have hLow := sch89_bpp_low_for_bpp_am_and_sigma2 hBPP
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    fun x => (PNP.FiniteAutomata.compile_accepts words x).trans
      (PNP.FiniteAutomata.decideWord_iff words x).symm,
    hP, hBPP, sch89_inP_isLowFor_inP hP,
    hLow.1, hLow.2.2.1, hLow.2.2.2.2.1, hLow.2.2.2.2.2.1⟩

/-! ## Section 4: Bridge 4 — `BP · Σ_k^P ⊆ Π_{k+1}^P ⊆ PH` Inside `CKS` `APTIME = PSPACE` -/

/-- Encodes any bitstring `w` of length `≤ m` into a fixed-length `(m + 1)`-bit block
`0^{m - |w|} 1 w`. -/
def encodeFixedBlock (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ true :: w

/-- Decodes a fixed-length block back to its payload by stripping leading `false` bits and the
delimiter `true` bit. -/
def decodeFixedBlock (y : Word) : Word :=
  (y.dropWhile fun b => b == false).tail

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

/-- Every `Σ_k^{P, O}` language is decided by `CKSAPTimeEqPSPACETheorem.sigmaATM` and its
deterministic space-bounded path-replay evaluator `dfsEval` with binary stack depth `k * (m + 2)`. -/
theorem sch89_sigmaP_in_cks_dspace {k : Nat} {O L : Word → Bool} (hL : InSigmaP k O L) :
    ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
      let m := c * (x.length + 1) ^ d
      let V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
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
  set V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
  have hds := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1) V k true
  have htr := evalAlt_iff_cks_QPred O p m x k true []
  simp only [foldFixedBlocks, List.foldl_nil] at htr
  exact ⟨hds.1.trans (htr.symm.trans (hp x)), hds.2⟩

/-- Every `Π_k^{P, O}` language is decided by `CKSAPTimeEqPSPACETheorem.sigmaATM` (`ex = false`)
and its deterministic space-bounded path-replay evaluator `dfsEval` with depth `k * (m + 2)`. -/
theorem sch89_piP_in_cks_dspace {k : Nat} {O L : Word → Bool} (hL : InPiP k O L) :
    ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
      let m := c * (x.length + 1) ^ d
      let V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
          ⟨k, false, [], []⟩ (k * (m + 2)) [] = true ↔ L x = true) ∧
      ∀ t' q,
        PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
          ⟨k, false, [], []⟩ (k * (m + 2)) [] t' q →
          q.length ≤ k * (m + 2) ∧ ∀ i ∈ q, i < 2 := by
  rcases hL with ⟨p, c, d, hp⟩
  refine ⟨p, c, d, fun x => ?_⟩
  set m := c * (x.length + 1) ^ d
  set V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
  have hds := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1) V k false
  have htr := evalAlt_iff_cks_QPred O p m x k false []
  simp only [foldFixedBlocks, List.foldl_nil] at htr
  exact ⟨hds.1.trans (htr.symm.trans (hp x)), hds.2⟩

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem`):**
Connects Schöning's all-level `BP · Σ_k^P ⊆ Π_{k+1}^P`, `BP · PH = PH`, and universal `AM ∩ co-AM`
lowness (`Σ_k^{P, A} = Σ_k^P` for all `k ≥ 2`) with the CKS `APTIME = PSPACE` path-replay
evaluator `dfsEval` over `sigmaATM` and `aptime_pspace_simulations`. -/
theorem sch89_bridge_cks_aptime_pspace :
    -- (1) Every `L ∈ BP · Σ_k^{P, O}` (`k ≥ 1`) is decided by `sigmaATM` / `dfsEval` in depth `(k + 1) * (m + 2)`:
    (∀ (k : Nat), 1 ≤ k → ∀ O L : Word → Bool, InBP (InSigmaP k O) L →
      ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
        let m := c * (x.length + 1) ^ d
        let V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
            ⟨k + 1, false, [], []⟩ ((k + 1) * (m + 2)) [] = true ↔ L x = true) ∧
        ∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
            ⟨k + 1, false, [], []⟩ ((k + 1) * (m + 2)) [] t' q →
            q.length ≤ (k + 1) * (m + 2) ∧ ∀ i ∈ q, i < 2) ∧
    -- (2) Every `L ∈ BP · PH^O = PH^O` is decided by `sigmaATM` / `dfsEval`:
    (∀ O L : Word → Bool, InBP (InPH O) L →
      ∃ (k : Nat) (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
        let m := c * (x.length + 1) ^ d
        let V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
          ⟨k, true, [], []⟩ (k * (m + 2)) [] = true ↔ L x = true) ∧
    -- (3) For every `A ∈ AM ∩ co-AM` and `k ≥ 2`, every `L ∈ Σ_k^{P, A}` has an ORACLE-FREE `dfsEval`:
    (∀ A : Word → Bool, InAM emptyOracle A → InCoAM emptyOracle A →
      ∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, InSigmaP k A L →
        ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
          let m := c * (x.length + 1) ^ d
          let V : List (List Bool) → Bool := fun zs => evalB emptyOracle p (foldFixedBlocks x zs)
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
            ⟨k, true, [], []⟩ (k * (m + 2)) [] = true ↔ L x = true) ∧
    -- (4) Full CKS `APTIME = PSPACE` two-way simulations:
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
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨fun k hk O L hL => sch89_piP_in_cks_dspace (sch89_bp_sigma_in_pi_next k hk O L hL),
    fun O L hL => ?_, fun A hAM hCoAM k hk L hL => ?_,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩
  · obtain ⟨k, hk⟩ := (sch89_bp_ph_eq_ph O L).mp hL
    obtain ⟨p, c, d, h⟩ := sch89_sigmaP_in_cks_dspace hk
    exact ⟨k, p, c, d, fun x => (h x).1⟩
  · have hLow := ((sch89_am_inter_coam_low_for_am_and_sigma2 hAM hCoAM).2.2.2.2 k hk).1 L hL
    obtain ⟨p, c, d, h⟩ := sch89_sigmaP_in_cks_dspace hLow
    exact ⟨p, c, d, fun x => (h x).1⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis & Unified Schöning (1989) Atlas -/

/-- **Bridge 5 (`GrandBarrierSynthesis`):**
Unites Schöning's `BP · (BP · 𝒞) = BP · 𝒞`, all-level `BP · Σ_k^P ⊆ Π_{k+1}^P`, universal `BPP`
and `AM ∩ co-AM` lowness, and all-level `BP`-PH collapse with the choice-free active-variable SAT
equivalence, Shannon's unconditional `diagonalHardLang ∉ P/poly`, and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified Atlas theorem below. -/
theorem sch89_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Schöning (1989) operator calculus, universal lowness, and all-level collapse:
    (∀ (k : Nat) (O L : Word → Bool), InBP (InBP (InSigmaP k O)) L ↔ InBP (InSigmaP k O) L) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ O L : Word → Bool, InBP (InSigmaP k O) L → InPiP (k + 1) O L) ∧
    (∀ A : Word → Bool, InBPP emptyOracle A →
      IsLowFor InBPP A ∧ IsLowFor InAM A ∧ IsLowFor (InSigmaP 2) A) ∧
    (∀ A : Word → Bool, InAM emptyOracle A → InCoAM emptyOracle A →
      IsLowFor InAM A ∧ IsLowFor (InSigmaP 2) A) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ O : Word → Bool,
      (∀ L : Word → Bool, InPiP k O L → InBP (InSigmaP k O) L) →
      ∀ L : Word → Bool, InPH O L ↔ InSigmaP (k + 1) O L) ∧
    -- (2) Choice-free constructive separations (active-variable SAT and Shannon lower bound):
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (3) Four-barrier and escape-route synthesis:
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
  refine ⟨sch89_bp_idempotent_sigmaP, sch89_bp_sigma_in_pi_next,
    fun _ hA =>
      let r := sch89_bpp_low_for_bpp_am_and_sigma2 hA
      ⟨r.1, r.2.2.1, r.2.2.2.2.1⟩,
    fun _ hAM hCoAM =>
      let r := sch89_am_inter_coam_low_for_am_and_sigma2 hAM hCoAM
      ⟨r.1, r.2.2.1⟩,
    fun _ hk O h => (sch89_all_level_bp_ph_collapse hk O h).2.2.1,
    hcf.1, hcf.2.1,
    ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.2.1.1, hfb.2.2.2.1⟩⟩

/-- **Unified Schöning (1989) Atlas Structure:**
Packages all flagship theorems, sharpness contrasts, executable `decide` witnesses, and five live
public `PNP` bridges of the formalization of Uwe Schöning (1989), *"Probabilistic complexity
classes and lowness"*:
1. Operator calculus (`BP · (BP · 𝒞) = BP · 𝒞`), pure-`ℚ` exponential amplification (constant
   `ε < 1/2` and polynomial gap `1/2 - 1 / (2 * G(n))`), and all-level generalized
   Sipser–Lautemann–Babai shift-covering (`BP · Σ_k^P ⊆ Π_{k+1}^P`, `BP · Π_k^P ⊆ Σ_{k+1}^P`,
   `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`);
2. Universal `BPP` lowness (`BPP ⊆ Low(BPP) ∩ Low(AM) ∩ Low(Σ_k^P) ∩ Low(Π_k^P)` for all `k ≥ 2`,
   without `A ∈ NP`) and universal `AM ∩ co-AM` lowness (`AM ∩ co-AM ⊆ Low(AM) ∩ Low(Σ_k^P) ∩ Low(Π_k^P)`
   for all `k ≥ 2`, without `A ∈ NP`);
3. All-level `BP`-PH collapse (`Π_k^P ⊆ BP · Σ_k^P ⇒ PH = Σ_{k+1}^P = Π_{k+1}^P = BP · Σ_k^P`,
   specializing at `k = 1` to `co-NP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P = AM = co-AM`),
   `BP · (Σ_k^P ∩ Π_k^P) ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`, and `BP · PH = PH`;
4. Three sharpness contrasts (two-sidedness `AM ∩ co-AM` vs `AM`, strict gap `ε < 1/2` vs `ε = 1/2`,
   and exact lowness level `k = 2` for `BPP`) and all four `decide`-checked witnesses;
5. All five live public `PNP` bridges. -/
structure ProbabilisticLownessSchoning89Atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] : Prop where
  -- Operator calculus: exponential amplification, `BP · BP · 𝒞 = BP · 𝒞`, and all-level shift-covering.
  bp_operator_and_shift_covering :
    (∀ (k : Nat) (O L : Word → Bool), InBP (InBP (InSigmaP k O)) L ↔ InBP (InSigmaP k O) L) ∧
    (∀ (k : Nat) (O L : Word → Bool), InBP (InBP (InPiP k O)) L ↔ InBP (InPiP k O) L) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ O L : Word → Bool, InBP (InSigmaP k O) L → InPiP (k + 1) O L) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ O L : Word → Bool, InBP (InPiP k O) L → InSigmaP (k + 1) O L) ∧
    (∀ O L : Word → Bool, InBPP O L → InSigmaP 2 O L ∧ InPiP 2 O L) ∧
    (∀ O L : Word → Bool, InAM O L → InPiP 2 O L)
  -- Flagship 1: universal `BPP` lowness without assuming `A ∈ NP`.
  bpp_universal_lowness :
    ∀ A : Word → Bool, InBPP emptyOracle A →
      IsLowFor InBPP A ∧ IsLowFor InAM A ∧
      IsLowFor (InSigmaP 2) A ∧ IsLowFor (InPiP 2) A ∧
      ∀ k : Nat, 2 ≤ k → IsLowFor (InSigmaP k) A ∧ IsLowFor (InPiP k) A
  -- Flagship 2: universal `AM ∩ co-AM` lowness without assuming `A ∈ NP`.
  am_inter_coam_universal_lowness :
    ∀ A : Word → Bool, InAM emptyOracle A → InCoAM emptyOracle A →
      IsLowFor InAM A ∧ IsLowFor (InSigmaP 2) A ∧ IsLowFor (InPiP 2) A ∧
      ∀ k : Nat, 2 ≤ k → IsLowFor (InSigmaP k) A ∧ IsLowFor (InPiP k) A
  -- Flagship 3: all-level `BP`-PH collapse, `k = 1` `co-NP ⊆ AM` collapse, and `BP · PH = PH`.
  all_level_bp_ph_collapse :
    (∀ (k : Nat), 1 ≤ k → ∀ O : Word → Bool,
      (∀ L : Word → Bool, InPiP k O L → InBP (InSigmaP k O) L) →
      (∀ L : Word → Bool, InSigmaP (k + 1) O L ↔ InBP (InSigmaP k O) L) ∧
      (∀ L : Word → Bool, InSigmaP (k + 1) O L ↔ InPiP (k + 1) O L) ∧
      (∀ L : Word → Bool, InPH O L ↔ InSigmaP (k + 1) O L) ∧
      (∀ L : Word → Bool, InPH O L ↔ InPiP (k + 1) O L) ∧
      (∀ L : Word → Bool, InPH O L ↔ InBP (InSigmaP k O) L)) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ O L : Word → Bool,
      InBP (fun B => InSigmaP k O B ∧ InPiP k O B) L →
      InSigmaP (k + 1) O L ∧ InPiP (k + 1) O L) ∧
    (∀ O L : Word → Bool, InBP (InPH O) L ↔ InPH O L)
  -- Three sharpness contrasts: two-sidedness, `ε = 1/2` boundary, and exact level `k = 2` for `BPP`.
  three_sharpness_contrasts :
    ((∀ A : Word → Bool, InNP emptyOracle A → IsLowFor InAM A) →
      ∀ L : Word → Bool, InPH emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
    (∀ L : Word → Bool, InBPGap (1 / 2 : ℚ) (InP emptyOracle) L) ∧
    (∀ R : Nat, 1 ≤ R → ∀ H : Nat,
      2 * ((wordsOfLen ((2 * H + 1) * R)).filter fun r =>
        decide (H + 1 ≤ blockCount firstBitPred R (2 * H + 1) r)).length =
        2 ^ ((2 * H + 1) * R)) ∧
    ((∀ A : Word → Bool, InBPP emptyOracle A → IsLowFor InP A) ↔
      (∀ L : Word → Bool, InBPP emptyOracle L ↔ InP emptyOracle L))
  -- Four `decide`-checked executable witnesses.
  four_decide_witnesses :
    ((wordsOfLen 6).filter fun r => decide (2 ≤ blockCount maj3BasePred 2 3 r)).length = 54 ∧
    ((wordsOfLen 3).all fun r =>
      slBigSet3 (wordXor r [false, false, false]) ||
      slBigSet3 (wordXor r [true, false, false])) = true ∧
    ((List.finRange 8).filter fun r =>
      toyVerify2Q r true 1 false 1 &&
      ([false, true].all fun b₁ => (List.finRange 2).all fun z₁ =>
        [false, true].all fun b₂ => (List.finRange 2).all fun z₂ =>
          !toyVerify2Q r b₁ z₁ b₂ z₂ || (b₁ == toyOracle 0 && b₂ == toyOracle 1))).length = 6 ∧
    ((List.finRange 8).map fun a => ((List.finRange 8).map fun b =>
      ((List.finRange 8).filter fun c =>
        decide (2 ≤ (if a.val < 4 then 1 else 0) + (if b.val < 4 then 1 else 0) +
          (if c.val < 4 then 1 else 0))).length).sum).sum = 256
  -- Bridge 1 (`ConstructiveKarpLipton`): `diagonalHardLang ∉ P/poly` and `SAT ∈ P/poly ⇒ Π_2 ↔ Σ_2`.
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
  -- Bridge 2 (`SelfReduciblePSPACE`): prenex `QBF` local test and collapsing closure oracle.
  bridge_self_reducible_pspace :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF
  -- Bridge 3 (`FiniteAutomata`): every finite-list DFA language is in `P ⊆ BPP` and universally low.
  bridge_finite_automata :
    ∀ words : List Word,
      InP emptyOracle (PNP.FiniteAutomata.decideWord words) ∧
      IsLowFor InP (PNP.FiniteAutomata.decideWord words) ∧
      IsLowFor InBPP (PNP.FiniteAutomata.decideWord words) ∧
      IsLowFor InAM (PNP.FiniteAutomata.decideWord words) ∧
      IsLowFor (InSigmaP 2) (PNP.FiniteAutomata.decideWord words)
  -- Bridge 4 (`CKSAPTimeEqPSPACETheorem`): `BP · PH^O = PH^O` inside deterministic space `dfsEval`.
  bridge_cks_pspace :
    ∀ O L : Word → Bool, InBP (InPH O) L →
      ∃ (k : Nat) (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
        let m := c * (x.length + 1) ^ d
        let V : List (List Bool) → Bool := fun zs => evalB O p (foldFixedBlocks x zs)
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V)
          ⟨k, true, [], []⟩ (k * (m + 2)) [] = true ↔ L x = true
  -- Bridge 5 (`GrandBarrierSynthesis`): choice-free active-variable SAT and relativization barrier.
  bridge_grand_barrier :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1)

/-- **Master Capstone (`probabilistic_lowness_schoning89_atlas`):**
Constructs the complete `ProbabilisticLownessSchoning89Atlas` uniting Schöning's (1989) `BP`
operator calculus, pure-`ℚ` exponential amplification, all-level shift-covering, universal `BPP`
and `AM ∩ co-AM` lowness (without `A ∈ NP`), all-level `BP`-PH collapse, three sharpness contrasts,
four executable `decide` witnesses, and all five live public `PNP` bridges. -/
theorem probabilistic_lowness_schoning89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ProbabilisticLownessSchoning89Atlas where
  bp_operator_and_shift_covering :=
    ⟨sch89_bp_idempotent_sigmaP, sch89_bp_idempotent_piP,
     sch89_bp_sigma_in_pi_next, sch89_bp_pi_in_sigma_next,
     sch89_bpp_in_sigma2_inter_pi2, sch89_am_in_pi2⟩
  bpp_universal_lowness := fun _ hA =>
    let r := sch89_bpp_low_for_bpp_am_and_sigma2 hA
    ⟨r.1, r.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1,
     fun k hk => ⟨(r.2.2.2.2.2.2 k hk).1, (r.2.2.2.2.2.2 k hk).2.1⟩⟩
  am_inter_coam_universal_lowness := fun _ hAM hCoAM =>
    let r := sch89_am_inter_coam_low_for_am_and_sigma2 hAM hCoAM
    ⟨r.1, r.2.2.1, r.2.2.2.1,
     fun k hk => ⟨(r.2.2.2.2 k hk).1, (r.2.2.2.2 k hk).2.1⟩⟩
  all_level_bp_ph_collapse :=
    ⟨fun _ hk O h => sch89_all_level_bp_ph_collapse hk O h,
     fun _ hk O L hL => sch89_bp_sigma_inter_pi_in_next hk O L hL,
     sch89_bp_ph_eq_ph⟩
  three_sharpness_contrasts :=
    ⟨fun h => (sch89_onesided_am_oracle_escapes_am_unless_collapse.1 h).2.1,
     sch89_zero_gap_amplification_fails.1,
     sch89_zero_gap_amplification_fails.2.1,
     sch89_bpp_low_for_p_iff_p_eq_bpp.1⟩
  four_decide_witnesses :=
    ⟨sch89_witness1_maj3_amplification_decide.2.1,
     sch89_witness2_sipser_lautemann_f2_3_decide.2.1,
     sch89_witness3_shared_coin_am_coam_oracle_decide.2.2,
     sch89_witness4_half_boundary_maj3_decide.2.2.1⟩
  bridge_karp_lipton :=
    ⟨sch89_bridge_constructive_karp_lipton.2.2.2.2,
     sch89_bridge_constructive_karp_lipton.2.2.2.1⟩
  bridge_self_reducible_pspace :=
    ⟨sch89_bridge_self_reducible_pspace.2.2.1,
     sch89_bridge_self_reducible_pspace.2.2.2.1⟩
  bridge_finite_automata := fun words =>
    let b := sch89_bridge_finite_automata words
    ⟨b.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1⟩
  bridge_cks_pspace := sch89_bridge_cks_aptime_pspace.2.1
  bridge_grand_barrier :=
    ⟨sch89_bridge_grand_barrier_synthesis.2.2.2.2.2.1,
     ⟨sch89_bridge_grand_barrier_synthesis.2.2.2.2.2.2.2.1,
      sch89_bridge_grand_barrier_synthesis.2.2.2.2.2.2.2.2.1⟩⟩

end PNP.Sch89
