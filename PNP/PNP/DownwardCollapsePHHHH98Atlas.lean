/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.HHH98SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Atlas: A Downward Collapse within the Polynomial Hierarchy (Hemaspaandra–Hemaspaandra–Hempel 1998)

This capstone atlas unifies our four-module formalization of Edith Hemaspaandra, Lane A.
Hemaspaandra, and Harald Hempel (1998), *"A Downward Collapse within the Polynomial Hierarchy"*,
*SIAM Journal on Computing* **28**(2):383–393, 1998 (`doi:10.1137/s0097539796306474`; 14th STACS
'97, LNCS 1200, pp. 319–328, `doi:10.1007/bfb0023469`), and connects it via five structural bridges
to live companion modules in `PNP`:

- `PNP.HHH98QueryHierAndPHModelCore`: concrete clocked polynomial-time word transducers
  (`WordProg`, `PolyWordProg`), concrete Polynomial Hierarchy classes (`InP`, `InNP`, `InCoNP`,
  `InSigmaP k`, `InPiP k`, `InPH`), adaptive and parallel bounded-query oracle classes
  (`InPSigmaKBounded k q`, `InPSigmaKParallel k q`), stateful `Δ_{k+1}^P` (`OracleWordProg`,
  `InDeltaP`), Boolean difference hierarchy (`InDiffHier k m`, `InCoDiffHier k m`), and the full
  structural lattice (`hhh98_structural_lattice`).
- `PNP.HHH98EasyHardTranslationAndCollapseCore`: Beigel–Wagner partition
  (`inPSigmaKParallel_iff_pPartition_diffHier`), Kadin easy–hard string dichotomy and advice
  collapse (`hhh98_easy_hard_string_dichotomy`, `diff2_eq_codiff2_implies_piP_in_sigmaP_advice`,
  `piP_in_sigmaP_advice_implies_ph_collapse`), Flagship Theorem 1 (`k ≥ 3` downward collapse
  `P^{Σ_k^P[1]} = P^{Σ_k^P[2]} → Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}`), and Flagship Theorem 2
  (general `m`-vs-`m+1` parallel queries and `DIFF_m(Σ_k^P)` downward collapse for `k ≥ 3, m ≥ 1`).
- `PNP.HHH98SharpnessAndWitnessTheorem`: Kadin upward collapses at `k = 1, 2`, exact `k ≥ 3`
  quantifier-budget sharpness (`hhh98_k1_k2_quantifier_budget_sharpness`), contrapositive strict
  query separations (`hhh98_query_separation_if_ph_infinite`,
  `hhh98_parallel_m_separation_if_diff_hier_strict`), unconditional black-box `1`-vs-`2` and
  `m`-vs-`m+1` query lower bounds, and four kernel-checked `decide` witnesses.
- `PNP.DownwardCollapsePHHHH98Atlas` (this module): five live structural bridges to
  `PNP.ConstructiveKarpLipton`, `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
  `PNP.CKSAPTimeEqPSPACETheorem`, and `PNP.GrandBarrierSynthesis`, plus the unified atlas theorem
  `downward_collapse_ph_hhh98_atlas`.

## Honest Scope Notes

- **Concrete Computational Model:** All polynomial-time transducers, oracle query generators,
  post-processors, and base verifiers are grounded in clocked `WordProg` / `PolyWordProg` programs
  over binary words `Word := List Bool` with verified step-count bounds and non-vacuity
  (`no_wordProg_exp_output`).
- **Sharp Level Threshold (`k ≥ 3` vs `k = 1, 2`):** HHH98's selector-simulation predicate
  `SimL(y)` has alternation depth `Π_2^P`, fitting inside `Σ_k^P` strictly for `k ≥ 3`. At `k = 1`
  (`P^{NP[1]} = P^{NP[2]}`) and `k = 2` (`P^{Σ_2^P[1]} = P^{Σ_2^P[2]}`), our Kadin–Yap proofs yield
  the upward collapses `PH = Σ_3^P` and `PH = Σ_4^P`, respectively (the `k = 2` downward refinement
  belongs to Buhrman–Fortnow 1999).
- **Isolated Consistency Hypothesis:** Bridges 1–4 and all core HHH98 theorems carry zero external
  consistency assumptions; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated
  strictly to Bridge 5 and `downward_collapse_ph_hhh98_atlas` for `GrandBarrierSynthesis`.
-/

set_option autoImplicit false

namespace PNP.HHH98.Atlas

open PNP.HHH98

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` (Upward Non-Uniform Collapses vs. HHH98 Downward Collapse) -/

/-- **Bridge 1 (`bridge_karp_lipton_upward_vs_hhh98_downward_collapse`):**
Contrasts non-uniform circuit/advice upward collapses in `PNP.ConstructiveKarpLipton` and Kadin
(1988) at `k = 1` with HHH98's strictly downward uniform query collapse at `k ≥ 3`:
1. In `PNP.ConstructiveKarpLipton`, `InPPoly satWord` collapses `Π_2` formulas into polynomial
   circuit-list `Σ_2` witnesses (`inPPoly_satWord_imp_pi2_iff_sigma2`), while `diagonalHardLang`
   unconditionally lies outside `InPPoly` (`diagonalHardLang_not_inPPoly`);
2. At `k = 1`, `P^{NP[1]} = P^{NP[2]}_{||}` collapses `DIFF_2(NP) = co-DIFF_2(NP)`, places
   `co-NP ⊆ NP / poly`, and collapses `PH` *upward* to `Σ_3^P`;
3. For every `k ≥ 3`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}` collapses `PH` strictly *downward* to
   `Σ_k^P = Π_k^P = P^{Σ_k^P[1]}`, and for every `k ≥ 3, m ≥ 1`,
   `P^{Σ_k^P[m]}_{||} = P^{Σ_k^P[m+1]}_{||}` collapses `DIFF_m(Σ_k^P) = co-DIFF_m(Σ_k^P)` and
   every `DIFF_r(Σ_k^P)` downward into `DIFF_m(Σ_k^P)`. -/
theorem bridge_karp_lipton_upward_vs_hhh98_downward_collapse :
    ((PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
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
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((∀ L : Word → Bool, InPSigmaKBounded 1 1 L ↔ InPSigmaKParallel 1 2 L) →
      (∀ L : Word → Bool, InCoNP L → InSigmaPAdvice 1 L) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) ∧
    (∀ k : Nat, 3 ≤ k →
      (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) →
      (∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) ∧
      (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InSigmaP k L)) ∧
    (∀ k m : Nat, 3 ≤ k → 1 ≤ m →
      (∀ L : Word → Bool, InPSigmaKParallel k m L ↔ InPSigmaKParallel k (m + 1) L) →
      (∀ L : Word → Bool, InDiffHier k m L ↔ InCoDiffHier k m L) ∧
      (∀ r : Nat, ∀ L : Word → Bool, InDiffHier k r L → InDiffHier k m L)) :=
  ⟨⟨PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩,
   fun heq => let hk1 := kadin_k1_upward_collapse_from_1_vs_2_queries heq; ⟨hk1.2.2.1, hk1.2.2.2.2⟩,
   fun _ hk heq => hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k hk heq,
   fun _ _ hk hm heq => let h := hhh98_diff_hier_downward_collapse hk hm heq; ⟨h.1, h.2.1⟩⟩

/-! ## Bridge 2: `PNP.FiniteAutomata` (Regular Languages at Level `0` Inside `P ⊆ Σ_k^P ⊆ P^{Σ_k^P[1]}`) -/

/-- Membership in any explicit finite list of binary words is decidable in `InP`. -/
theorem inP_mem_wordList (words : List Word) :
    InP (fun input : Word => decide (input ∈ words)) := by
  induction words with
  | nil => exact inP_const false
  | cons w ws ih =>
      refine inP_of_eq (inP_or (inP_eqWord PolyWordProg.id (PolyWordProg.const w)) ih) fun input => ?_
      dsimp only [PolyWordProg.run_id, PolyWordProg.run_const]
      by_cases h : input = w <;> simp [h]

/-- Every compiled finite-word-list DFA decider `PNP.FiniteAutomata.decideWord words` lies in
`InP = Σ_0^P`. -/
theorem decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine inP_of_eq (inP_mem_wordList words) fun input => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- **Bridge 2 (`bridge_finite_automata_level0_in_hhh98_hierarchy`):**
Places `PNP.FiniteAutomata`'s compiled DFAs at level `0` of our HHH98 hierarchy:
1. For every finite word list `words` and every level `k : Nat`,
   `PNP.FiniteAutomata.decideWord words` lies in
   `InP ⊆ Σ_k^P ∩ Π_k^P ⊆ DIFF_1(Σ_k^P) ⊆ P^{Σ_k^P[1]} ⊆ P^{Σ_k^P[2]}_{||}`;
2. Every explicit finite word list (`list_language_regular`) and finite diagonal support
   (`diagonal_language_regular`) is recognized by an actual compiled DFA;
3. Contrasting with level-0 regular languages, black-box `andNot2` unconditionally separates `1`
   query from `2` queries, and `(m + 1)`-bit parity separates `m` from `m + 1` parallel queries. -/
theorem bridge_finite_automata_level0_in_hhh98_hierarchy :
    (∀ (k : Nat) (words : List Word),
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InSigmaP k (PNP.FiniteAutomata.decideWord words) ∧
      InPiP k (PNP.FiniteAutomata.decideWord words) ∧
      InDiffHier k 1 (PNP.FiniteAutomata.decideWord words) ∧
      InPSigmaKBounded k 1 (PNP.FiniteAutomata.decideWord words) ∧
      InPSigmaKParallel k 2 (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (α : Type) [DecidableEq α] (words : List (List α)),
      Language.IsRegular ({ input : List α | input ∈ words } : Language α)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input : List Bool |
        PNP.FiniteDiagonal.language run p input = true } : Language Bool)) ∧
    ((∀ (q : Fin 2) (p : Bool → Bool), ∃ world : Fin 2 → Bool, p (world q) ≠ andNot2 world) ∧
      (∀ (m : Nat) (queries : Fin m → Fin (m + 1)) (post : (Fin m → Bool) → Bool),
        ∃ w : Fin (m + 1) → Bool, post (fun i => w (queries i)) ≠ xorVec w)) := by
  refine ⟨fun k words => ?_, fun α _ words => PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.diagonal_language_regular,
    ⟨blackbox_one_query_cannot_decide_andNot, blackbox_m_parallel_queries_cannot_decide_parity⟩⟩
  have hp := decideWord_inP words
  have hs := inP_subset_inSigmaP (k := k) hp
  have hpi := inP_subset_inPiP (k := k) hp
  have hd1 := (inDiffHier_one_iff k _).mpr hs
  have hb1 := inSigmaP_subset_pSigmaKBounded1 hs
  have hp2 := inPSigmaKBounded1_subset_parallel2 hb1
  exact ⟨hp, hs, hpi, hd1, hb1, hp2⟩

/-! ## Bridge 3: `PNP.ComputablePeanoProof` (Bounded-Query Peano Proof Oracles & `Σ_k^P` Collapses) -/

/-- Concrete Peano proof-checking oracle on self-delimiting binary word pairs `(d, φ)`: accepts `z`
iff `checkProofPeanoNat (wordVal (fstWord z)) (wordVal (sndWord z)) = true`. -/
def peanoProofOracle (z : Word) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat (wordVal (fstWord z)) (wordVal (sndWord z))

/-- Concrete 2-query difference language over `peanoProofOracle`: accepts `pairWord z₁ z₂` iff `z₁`
encodes a valid Peano proof pair and `z₂` does not. -/
def peanoProofDiff (p : Word) : Bool :=
  peanoProofOracle (fstWord p) && !peanoProofOracle (sndWord p)

/-- `peanoProofOracle` is decided by `1` adaptive query to itself (`InPBoundedOracle 1`). -/
theorem peanoProofOracle_inBounded1 :
    InPBoundedOracle 1 peanoProofOracle peanoProofOracle :=
  ⟨.query PolyWordProg.id (.halt (PolyWordProg.const [false])) (.halt (PolyWordProg.const [true])),
   fun x => by
     simp only [AdaptiveQueryProg.eval, PolyWordProg.run_id, PolyWordProg.run_const]
     by_cases h : peanoProofOracle x = true <;> simp [h, wordToBool]⟩

/-- `peanoProofOracle` is decided by `1` parallel query to itself (`InPParallelOracle 1`). -/
theorem peanoProofOracle_inParallel1 :
    InPParallelOracle 1 peanoProofOracle peanoProofOracle :=
  ⟨⟨fun _ => PolyWordProg.id, fun v => PolyWordProg.const (boolToWord (v ⟨0, by omega⟩))⟩,
   fun _ => by simp [ParallelQueryProg.eval]⟩

/-- `peanoProofDiff` is decided by `2` parallel queries to `peanoProofOracle`. -/
theorem peanoProofDiff_inParallel2 :
    InPParallelOracle 2 peanoProofOracle peanoProofDiff :=
  ⟨⟨fun i => if i.val = 0 then PolyWordProg.id.fstW else PolyWordProg.id.sndW,
    fun v => PolyWordProg.const (boolToWord (v ⟨0, by omega⟩ && !v ⟨1, by omega⟩))⟩,
   fun _ => by simp [ParallelQueryProg.eval, peanoProofDiff]⟩

/-- `peanoProofDiff` is also decided by `2` adaptive queries to `peanoProofOracle`. -/
theorem peanoProofDiff_inBounded2 :
    InPBoundedOracle 2 peanoProofOracle peanoProofDiff := by
  rcases peanoProofDiff_inParallel2 with ⟨M, hM⟩
  exact ⟨M.toAdaptive, fun x => (M.eval_toAdaptive peanoProofOracle x).trans (hM x)⟩

/-- **Bridge 3 (`bridge_peano_proof_bounded_query_oracle`):**
Connects `PNP.ComputablePeanoProof`'s primitive-recursive Peano proof verifier with bounded-query
oracle classes and HHH98's `k ≥ 3` downward collapse:
1. `peanoProofOracle` exactly decides `Bootstrapping.Proof Peano` on decoded `(d, φ)` word pairs
   and lies in `InPBoundedOracle 1` and `InPParallelOracle 1`;
2. `peanoProofDiff` lies in `InPParallelOracle 2` and `InPBoundedOracle 2`;
3. `checkProofPeanoNat` is primitive recursive (`Primrec₂`), matches `Proof Peano`
   (`checkProofPeanoNat_iff`), and recognizes `FiniteObstruction.badCode` at Gödel code `13 = ⌜⊥⌝`;
4. Whenever `peanoProofOracle ∈ Σ_k^P` (`k ≥ 3`) and `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}`, `peanoProofDiff`
   collapses downward directly into `Σ_k^P = Π_k^P`. -/
theorem bridge_peano_proof_bounded_query_oracle :
    ((∀ d φ : Word,
        peanoProofOracle (pairWord d φ) = true ↔
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano
            (wordVal d) (wordVal φ)) ∧
      InPBoundedOracle 1 peanoProofOracle peanoProofOracle ∧
      InPParallelOracle 1 peanoProofOracle peanoProofOracle ∧
      InPParallelOracle 2 peanoProofOracle peanoProofDiff ∧
      InPBoundedOracle 2 peanoProofOracle peanoProofDiff) ∧
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
      (∀ m : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
        PNP.FiniteObstruction.badCode m)) ∧
    (∀ k : Nat, 3 ≤ k →
      InSigmaP k peanoProofOracle →
      (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) →
      InSigmaP k peanoProofDiff ∧ InPiP k peanoProofDiff) := by
  refine ⟨⟨fun d φ => ?_, peanoProofOracle_inBounded1, peanoProofOracle_inParallel1,
      peanoProofDiff_inParallel2, peanoProofDiff_inBounded2⟩,
    ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
     PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
     PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff⟩,
    fun k hk hOra heq => ?_⟩
  · simp only [peanoProofOracle, fstWord_pairWord, sndWord_pairWord]
    exact PNP.ComputablePeanoProof.checkProofPeanoNat_iff (wordVal d) (wordVal φ)
  · have hcol := hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k hk heq
    have hb2 : InPSigmaKBounded k 2 peanoProofDiff := ⟨peanoProofOracle, hOra, peanoProofDiff_inBounded2⟩
    have hb1 : InPSigmaKBounded k 1 peanoProofDiff := (heq peanoProofDiff).mpr hb2
    have hsig : InSigmaP k peanoProofDiff := (hcol.2.2 peanoProofDiff).mp hb1
    exact ⟨hsig, (hcol.1 peanoProofDiff).mp hsig⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`PH` & `P^{Σ_k^P[q]}` Inside `PSPACE = APTIME`) -/

/-- **Bridge 4 (`bridge_hhh98_ph_inside_cks_aptime_pspace`):**
Places our bounded-query hierarchy and HHH98 downward collapses alongside Chandra–Kozen–Stockmeyer's
`APTIME = PSPACE` theorems in `PNP.CKSAPTimeEqPSPACETheorem`:
1. For every `k ≥ 1` and `q : Nat`, `P^{Σ_k^P[q]} ⊆ Δ_{k+1}^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`, and for
   every `k ≥ 3`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}` collapses `PH` strictly downward to `Σ_k^P`;
2. CKS `APTIME = PSPACE` two-way simulations (`aptime_pspace_simulations`) and `APTIME` complement
   closure hold unconditionally;
3. `TQBF` is evaluated by `qbfATM` (`qbfATM_eval`), and every `k`-alternation quantified predicate
   `QPred` lies in `DSPACE(k(m + 1)) ⊆ PSPACE` (`sigma_in_dspace`). -/
theorem bridge_hhh98_ph_inside_cks_aptime_pspace :
    ((∀ k q : Nat, 1 ≤ k → ∀ L : Word → Bool,
        InPSigmaKBounded k q L →
        InDeltaP (k + 1) L ∧ InSigmaP (k + 1) L ∧ InPiP (k + 1) L) ∧
      (∀ k : Nat, 3 ≤ k →
        (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) →
        ∀ L : Word → Bool, InPH L ↔ InSigmaP k L)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : Nat), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨⟨fun _ _ hk _ h =>
      let hd := inPSigmaKBounded_subset_deltaP h
      let hsp := inDeltaP_succ_subset_sigmaP_inter_piP hk hd
      ⟨hd, hsp.1, hsp.2⟩,
    fun _ hk heq => (hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k hk heq).2.1⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` & Unified HHH98 Downward-Collapse Atlas -/

/-- **Bridge 5 (`bridge_hhh98_grand_barrier_synthesis`):**
Unites HHH98's downward collapse at `k ≥ 3` with the concrete non-wrapper circuit lower bounds of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the four-barrier
synthesis `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. The consistency
hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
this bridge and the unified atlas below. -/
theorem bridge_hhh98_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Concrete non-wrapper choice-free constructive separations:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    -- (2) Four-barrier synthesis (relativization/white-box, natural proofs, quartic tableau, Williams & coSat):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) ∧
    -- (3) HHH98 downward collapse at `k ≥ 3` and contrapositive strict query separation:
    ((∀ k : Nat, 3 ≤ k →
        (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) →
        (∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) ∧
        (∀ L : Word → Bool, InPH L ↔ InSigmaP k L)) ∧
      (∀ k : Nat, 3 ≤ k →
        (∃ L : Word → Bool, InPiP k L ∧ ¬InSigmaP k L) →
        ∃ L : Word → Bool, InPSigmaKParallel k 2 L ∧ ¬InPSigmaKBounded k 1 L)) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hunc.1, hunc.2.1, fun c k => (hunc.2.2.1 c k).2, fun c k => (hunc.2.2.2 c k).2⟩,
    ⟨⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1, hfour.1.1.2.2.2.2.1⟩,
      hfour.2.1.1⟩,
     ⟨hfour.2.2.1.1, hfour.2.2.2.1, hfour.2.2.2.2.2.2⟩⟩,
    ⟨fun _ hk heq => let h := hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k hk heq; ⟨h.1, h.2.1⟩,
     fun _ hk hsep => (hhh98_query_separation_if_ph_infinite hk hsep).1⟩⟩

/-- **Unified Hemaspaandra–Hemaspaandra–Hempel (1998) Downward-Collapse Atlas
(`downward_collapse_ph_hhh98_atlas`):**
Master capstone theorem uniting all four modules and all five live public `PNP` bridges:
1. Complete concrete bounded-query and difference-hierarchy structural lattice for every `k ≥ 1`,
   plus the Beigel–Wagner exact partition `P^{Σ_k^P[m]}_{||} = DIFF_m(Σ_k^P) ⊕_P co-DIFF_m(Σ_k^P)`;
2. Flagship Theorem 1 (`k ≥ 3` downward collapse from `1` vs `2` queries to
   `Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}`) and Flagship Theorem 2 (general `m`-vs-`m+1` parallel
   downward collapse to `DIFF_m(Σ_k^P) = co-DIFF_m(Σ_k^P) = BH(Σ_k^P)`);
3. Sharpness contrasts (`k ≥ 3` quantifier budget vs Kadin upward collapses at `k = 1, 2`,
   contrapositive strict query separations under `Σ_k^P ≠ Π_k^P` / `DIFF_m ≠ co-DIFF_m`, and
   unconditional black-box lower bounds);
4. All four kernel-checked `decide` witnesses (`witness_1query_postproc_vs_andNot`,
   `witness_fin4_easy_hard_matrix`, `witness_quantifier_budget_k_ge_3`,
   `witness_fin4_diff1_diff2_parallel2`);
5. All five live public `PNP` bridges (`ConstructiveKarpLipton`, `FiniteAutomata`,
   `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem downward_collapse_ph_hhh98_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Structural lattice & Beigel–Wagner partition:
    ((∀ k : Nat, 1 ≤ k →
        (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPPartitionSigmaPi k L) ∧
        (∀ L : Word → Bool, InDiffHier k 2 L → InPSigmaKParallel k 2 L) ∧
        (∀ L : Word → Bool, InPSigmaKBounded k 2 L → InDeltaP (k + 1) L) ∧
        (∀ L : Word → Bool, InDeltaP (k + 1) L → InSigmaP (k + 1) L ∧ InPiP (k + 1) L)) ∧
      (∀ k m : Nat, 1 ≤ m → ∀ L : Word → Bool,
        InPSigmaKParallel k m L ↔ InPPartitionDiffHier k m L)) ∧
    -- (2) Flagship Theorems 1 & 2 (HHH98 downward collapses at `k ≥ 3`):
    ((∀ k : Nat, 3 ≤ k →
        (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) →
        (∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) ∧
        (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) ∧
        (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InSigmaP k L)) ∧
      (∀ k m : Nat, 3 ≤ k → 1 ≤ m →
        (∀ L : Word → Bool, InPSigmaKParallel k m L ↔ InPSigmaKParallel k (m + 1) L) →
        (∀ L : Word → Bool, InDiffHier k m L ↔ InCoDiffHier k m L) ∧
        (∀ r : Nat, ∀ L : Word → Bool, InDiffHier k r L → InDiffHier k m L) ∧
        (∀ r : Nat, ∀ L : Word → Bool, InPSigmaKParallel k r L → InDiffHier k m L))) ∧
    -- (3) Sharpness contrasts & contrapositive separations:
    (((∀ k : Nat, hhh98BudgetHolds k = true ↔ 3 ≤ k) ∧
        ((∀ L : Word → Bool, InPSigmaKBounded 1 1 L ↔ InPSigmaKParallel 1 2 L) →
          (∀ L : Word → Bool, InCoNP L → InSigmaPAdvice 1 L) ∧
          (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) ∧
        (∀ k : Nat, 3 ≤ k →
          (∃ L : Word → Bool, InPiP k L ∧ ¬InSigmaP k L) →
          (∃ L : Word → Bool, InPSigmaKParallel k 2 L ∧ ¬InPSigmaKBounded k 1 L) ∧
          (∃ L : Word → Bool, InDiffHier k 2 L ∧ ¬InPSigmaKBounded k 1 L)) ∧
        (∀ k m : Nat, 3 ≤ k → 1 ≤ m →
          (∃ L : Word → Bool, InCoDiffHier k m L ∧ ¬InDiffHier k m L) →
          ∃ L : Word → Bool, InPSigmaKParallel k (m + 1) L ∧ ¬InPSigmaKParallel k m L))) ∧
    -- (4) Executable `decide`-checked finite witnesses:
    ((∀ q : Fin 2,
        oneQueryFailsAndNot2 q .constFalse = true ∧
        oneQueryFailsAndNot2 q .constTrue = true ∧
        oneQueryFailsAndNot2 q .idBit = true ∧
        oneQueryFailsAndNot2 q .negBit = true) ∧
      (∀ x y : Fin 4, fin4PairDiff x y = (fin4UHard x y || fin4VHard x y)) ∧
      (hhh98BudgetHolds 2 = false ∧ hhh98BudgetHolds 3 = true) ∧
      (inFin4Diff2 fin4Interval12 ∧ ¬inFin4Diff1 fin4Interval12 ∧
        inFin4Parallel2 fin4Endpoints03 ∧ ¬inFin4Diff2 fin4Endpoints03)) ∧
    -- (5) Live public `PNP` bridges (Karp–Lipton, FiniteAutomata, PeanoProof, CKS, GrandBarrier):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (k : Nat) (words : List Word), InPSigmaKBounded k 1 (PNP.FiniteAutomata.decideWord words)) ∧
      (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
        InPParallelOracle 2 peanoProofOracle peanoProofDiff) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  have hb1 := bridge_karp_lipton_upward_vs_hhh98_downward_collapse
  have hb2 := bridge_finite_automata_level0_in_hhh98_hierarchy
  have hb3 := bridge_peano_proof_bounded_query_oracle
  have hb4 := bridge_hhh98_ph_inside_cks_aptime_pspace
  have hb5 := bridge_hhh98_grand_barrier_synthesis
  have hw2 := witness_fin4_easy_hard_matrix
  have hw3 := witness_quantifier_budget_k_ge_3
  have hw4 := witness_fin4_diff1_diff2_parallel2
  refine ⟨⟨fun _ hk => let hl := hhh98_structural_lattice hk
      ⟨hl.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩,
      fun _ _ hm L => inPSigmaKParallel_iff_pPartition_diffHier hm L⟩,
    ⟨fun _ hk heq => hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k hk heq,
      fun _ _ hk hm heq => hhh98_diff_hier_downward_collapse hk hm heq⟩,
    ⟨hhh98BudgetHolds_iff_ge_three, hb1.2.1,
      fun _ hk hsep => let hs := hhh98_query_separation_if_ph_infinite hk hsep; ⟨hs.1, hs.2.2⟩,
      fun _ _ hk hm hsep => hhh98_parallel_m_separation_if_diff_hier_strict hk hm hsep⟩,
    ⟨witness_1query_postproc_vs_andNot, hw2.1, ⟨hw3.2.2.2.1, hw3.2.2.2.2.1⟩,
      ⟨hw4.2.1.1, hw4.2.1.2, hw4.2.2.2.1, hw4.2.2.2.2⟩⟩,
    ⟨hb1.1.2, fun k words => (hb2.1 k words).2.2.2.2.1, ⟨hb3.2.1.1, hb3.1.2.2.2.1⟩,
      hb4.2.2.1, hb5.1.2.2.1⟩⟩

end PNP.HHH98.Atlas
