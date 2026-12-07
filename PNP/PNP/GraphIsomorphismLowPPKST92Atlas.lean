/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KST92StabilizerTowerAndGapPCore
import PNP.KST92GAInSPPAndGIInLWPPCore
import PNP.KST92LownessForPPAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Grand Graph Isomorphism `PP`-Lowness Atlas (Köbler–Schöning–Torán 1992)

Unified Lean 4 synthesis of Johannes Köbler, Uwe Schöning, and Jacobo Torán, *"Graph isomorphism
is low for PP"* (*Computational Complexity* 2(4):301–330, 1992, `doi:10.1007/bf01200427`),
together with five structural complexity-theory bridges across the repository:

1. **Stabilizer-Tower Coset Theory & Concrete `GapP` Algebra
   (`PNP.KST92StabilizerTowerAndGapPCore`):**
   - Concrete decidable simple graphs `Graph n`, isomorphism-count coset dichotomy
     (`kst92_isoSet_card_dichotomy`: `|isoSet G H| = |autSet G|` if `G ≅ H`, else `0`), and
     round-trip `n²`-bit / `2 n²`-bit codecs for `GA`, `co-GA`, and `GI`;
   - Pointwise stabilizer tower `autStab G i` and transporter cosets `autTrans G i j` with
     exact coset dichotomy (`kst92_autTrans_card_dichotomy`), stabilizer tower product
     (`kst92_lagrange_stabilizer_tower`), and Lagrange divisibility
     (`kst92_autStab_card_dvd_factorial`: `|autStab G k| ∣ (n - k)! ∣ n!`);
   - Concrete polynomial-width signed-branch machines `SignedNTM`, adaptive `OracleSignedNTM`,
     and `GapPBasis` closure algebra (`InGapP`, `InSPP`, `InLWPP`, `InPP`, `InCEqP`, `InParityP`)
     with standard inclusions `P ⊆ SPP ⊆ LWPP ⊆ PP ∩ C=P` and `SPP ⊆ ⊕P`.

2. **The Two Algebraic Counting Upper Bounds (`PNP.KST92GAInSPPAndGIInLWPPCore`):**
   - **`GA, co-GA ∈ SPP` (`kst92_ga_and_coga_in_SPP`, `kst92_graph_automorphism_in_SPP`):**
     The polynomial-depth rigidity product `rigidGap G = ∏_{i < j} dGap G i j` takes value `1` on
     rigid graphs and `0` on graphs with nontrivial automorphisms, placing `GA ∈ SPP ⊆ ⊕P ∩ C=P ∩
     PP` and `co-GA ∈ SPP`;
   - **`GI ∈ LWPP` (`kst92_gi_in_LWPP`, `kst92_graph_isomorphism_in_LWPP`):**
     The orbit-pinning product `orbitPinWeight` (`kst92_orbit_pin_unique`) and Lagrange-normalized
     sum `giGapFunc` compile to a concrete polynomial-width `SignedNTM` taking the exact
     vertex-count-only value `M(n) = (n!)^(1 + n(n-1)/2) > 0` when `G₀ ≅ G₁` and `0` when
     `G₀ ≇ G₁`.

3. **General `LWPP` / `SPP` Lowness, `NP`-Hardness Barrier, Sharpness, & `decide` Witnesses
   (`PNP.KST92LownessForPPAndSharpnessTheorem`):**
   - **Adaptive Oracle Elimination (`kst92_certSum_eq_scaled_eval`, `elimOracleNTM_gap`):**
     Compiles any adaptive `OracleSignedNTM` querying an `LWPP` oracle into a single oracle-free
     `SignedNTM` scaled by `H(|x|)^{q(|x|)} > 0`;
   - **Flagship Lowness Theorems (`kst92_LWPP_low_for_PP_and_CEqP`,
     `kst92_SPP_low_for_SPP_and_ParityP`):** `∀ A ∈ LWPP, PP^A = PP ∧ C=P^A = C=P ∧ LWPP^A = LWPP`,
     and `∀ A ∈ SPP, SPP^A = SPP ∧ ⊕P^A = ⊕P ∧ PP^A = PP ∧ C=P^A = C=P`, yielding `PP^{GI} = PP`,
     `C=P^{GI} = C=P`, `SPP^{GA} = SPP`, and `⊕P^{GA} = ⊕P`;
   - **`NP`-Completeness Barrier (`kst92_gi_turing_hard_collapses_np_low_pp`):** Any language
     `L ≤_T^p GI` lies in `LWPP` and satisfies `PP^L = PP ∧ C=P^L = C=P`;
   - **Sharpness & Concrete Witnesses:** `raw_iso_count_varies_on_n3` (`6 ≠ 2` on `n = 3`),
     `even_target_kills_parity` (`2 ∣ M(n)` for `n ≥ 2`), rigid 6-vertex simple graph
     `asymmetricGraph6`, and kernel-checked `decide` evaluations (`kst92_decide_witnesses`).

4. **Five Live Public Repository Bridges:**
   - `PNP.FiniteAutomata`: compiled finite-list DFAs embed directly into `InDetP ⊆ InSPP ⊆ InLWPP`
     via the concrete zero-witness machine `dfaSignedNTM`;
   - `PNP.ComputablePeanoProof`: primitive-recursive Peano proof verification juxtaposed with
     KST92's concrete signed-path `GapP` certificates;
   - `PNP.CKSAPTimeEqPSPACETheorem`: `APTIME = PSPACE` and `Σ_k ⊆ APTIME ⊆ PSPACE` context
     framing `P ⊆ SPP ⊆ LWPP ⊆ PP ⊆ PSPACE = APTIME`;
   - `PNP.SelfReduciblePSPACE`: contrasting `GI`'s stabilizer-chain self-reducibility inside
     `LWPP` with `QBF`'s `PSPACE`-complete self-reducibility and uniform collapsing-oracle
     refutation (`no_uniform_qbf_collapsing_solver`);
   - `PNP.GrandBarrierSynthesis`: 7-way `SAT ∉ P` equivalence and 4-barrier synthesis.

## Scope & Attribution

- **Leaf-Computability Basis Abstraction (`GapPBasis`):** All combinatorial witness-length
  bounds, permutation-matrix encodings, stabilizer-tower identities, orbit-pinning sums, adaptive
  oracle-tree eliminations, and concrete `SignedNTM` compilations (`rigidGapNTM`, `gaGapNTM`,
  `giGapNTM`, `elimOracleNTM`) are proved unconditionally. Leaf-level polynomial-time
  computability is factored through the explicit closure structure `GapPBasis` (instantiated by
  `combinatorialGapPBasis` and `KSTGraphBasis`), cleanly separating the algebraic KST92 proof from
  low-level Turing-machine step accounting.
- **Related Ecosystem Context:** The `cslib-frontier` repository independently defines
  `GraphIsomorphism ∈ NP`; the present development focuses on the complementary counting-complexity
  upper bounds (`GA ∈ SPP`, `GI ∈ LWPP`) and oracle-lowness theory (`PP^{GI} = PP`,
  `C=P^{GI} = C=P`) of Köbler–Schöning–Torán (1992).
-/

set_option autoImplicit false

namespace PNP.KST92Atlas

open PNP
open PNP.KST92
open PNP.FiniteAutomata
open PNP.ComputablePeanoProof
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.SelfReduciblePSPACE
open PNP.GrandBarrierSynthesis
open PNP.SATTimeSpaceTradeoff
open PNP.NaturalProofsBarrier
open PNP.FiniteSearch (Formula)
open PNP.CKSAlternatingTMCore (TapeATM)
open PNP.CKSAlternatingTimeVsSpaceCore (dfsEval Calls follow)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping (Proof)

/-! ## Section 1: Concrete Regular-Language Bridge (`PNP.FiniteAutomata` → `P ⊆ SPP ⊆ LWPP`) -/

/-- Zero-witness `SignedNTM` evaluating the compiled finite-list DFA
`PNP.FiniteAutomata.compile words` via its executable decider `decideWord words`. -/
def dfaSignedNTM (words : List KST92.Word) : SignedNTM where
  wLen := fun _ => 0
  wLen_poly := polyBound_const 0
  leaf := fun x _ => if FiniteAutomata.decideWord words x then .accept else .neutral

/-- Exact `{0, 1}` gap of `dfaSignedNTM words` matching DFA acceptance in `PNP.FiniteAutomata`. -/
theorem dfaSignedNTM_gap_iff (words : List KST92.Word) (x : KST92.Word) :
    (x ∈ (FiniteAutomata.compile words).accepts → (dfaSignedNTM words).gap x = 1) ∧
      (x ∉ (FiniteAutomata.compile words).accepts → (dfaSignedNTM words).gap x = 0) := by
  have hGap : (dfaSignedNTM words).gap x =
      if FiniteAutomata.decideWord words x then 1 else 0 := by
    unfold SignedNTM.gap dfaSignedNTM
    dsimp only
    rw [Fintype.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
      (fun f hf => absurd (funext fun i => Fin.elim0 i) hf)]
    cases FiniteAutomata.decideWord words x <;> rfl
  rw [hGap]
  have hIff : FiniteAutomata.decideWord words x = true ↔
      x ∈ (FiniteAutomata.compile words).accepts :=
    (FiniteAutomata.decideWord_iff words x).trans (FiniteAutomata.compile_accepts words x).symm
  constructor
  · intro hx
    rw [hIff.mpr hx]
    rfl
  · intro hnx
    have hf : FiniteAutomata.decideWord words x = false :=
      Bool.eq_false_iff.mpr fun ht => hnx (hIff.mp ht)
    rw [hf]
    rfl

/-- **Regular-Language Bridge (`dfa_word_list_in_detP_spp_lwpp`):**
Every explicit finite word-list language compiled by `PNP.FiniteAutomata.compile` is regular and
embeds into `P ⊆ SPP ⊆ LWPP` via the zero-witness machine `dfaSignedNTM` (and is low for `PP`,
`C=P`, `SPP`, and `⊕P`). -/
theorem dfa_word_list_in_detP_spp_lwpp (words : List KST92.Word) :
    Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
      InDetP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) ∧
      InSPP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) ∧
      InLWPP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) := by
  have hDet : InDetP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) :=
    ⟨dfaSignedNTM words, trivial, fun _ => rfl, dfaSignedNTM_gap_iff words⟩
  have hSPP : InSPP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) :=
    inDetP_subset_inSPP hDet
  exact ⟨FiniteAutomata.list_language_regular words, hDet, hSPP, inSPP_subset_inLWPP hSPP⟩

/-! ## Section 2: Unified KST92 Grand Atlas Package -/

/-- Unified Köbler–Schöning–Torán (1992) stabilizer-tower, `GA ∈ SPP`, `GI ∈ LWPP`, `PP`/`C=P`
lowness, `NP`-hardness barrier, sharpness, and five-bridge repository synthesis package. -/
structure GraphIsomorphismLowPPKST92Atlas [Entailment.Consistent Peano] : Type 1 where
  -- Stabilizer-tower coset dichotomy (`|autTrans G i j| = |autStab G (i + 1)|` or `0`),
  -- Lagrange tower product (`|autStab G k| = ∏_{i ≥ k} |orbitSet G i|`), and factorial
  -- divisibility (`|autStab G k| ∣ (n - k)! ∣ n!`).
  stabilizer_tower_core :
    (∀ {n : ℕ} (G H : Graph n),
      (AreIso G H → (isoSet G H).card = (autSet G).card) ∧
        (¬ AreIso G H → (isoSet G H).card = 0)) ∧
    (∀ {n : ℕ} (G : Graph n) (i j : Fin n),
      (j ∈ orbitSet G i → (autTrans G i j).card = (autStab G (i.val + 1)).card) ∧
        (j ∉ orbitSet G i → (autTrans G i j).card = 0)) ∧
    (∀ {n : ℕ} (G : Graph n) (k : ℕ), k ≤ n →
      (autStab G k).card =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (orbitSet G i).card) ∧
    (∀ {n : ℕ} (G : Graph n) (k : ℕ), k ≤ n →
      (autStab G k).card ∣ (n - k).factorial ∧ (autStab G k).card ∣ n.factorial)
  -- Concrete `GA` rigidity product dichotomy (`rigidGap ∈ {0, 1}`) and `GA, co-GA ∈ SPP`.
  ga_in_SPP_theorem :
    (∀ {n : ℕ} (G : Graph n),
      (IsRigid G → rigidGap G = 1) ∧ (HasNontrivialAut G → rigidGap G = 0)) ∧
    (∀ {ℬ : GapPBasis}, KSTGraphBasis ℬ →
      InSPP ℬ gaLang ∧ InSPP ℬ coGaLang ∧ InSPP ℬ (fun x => ¬ gaLang x) ∧
        InParityP ℬ gaLang ∧ InCEqP ℬ gaLang ∧ InPP ℬ gaLang)
  -- Orbit-pinning uniqueness (`kst92_orbit_pin_unique`), exact Lagrange divisibility
  -- (`D(O) ∣ M(n)`), exact `GI` gap value `M(n)` vs. `0`, and `GI ∈ LWPP`.
  gi_in_LWPP_theorem :
    (∀ {n : ℕ} (G : Graph n) (i : Fin n) (B : UpperMask n),
      (maskSet B i ≠ upperOrbitSet G i → orbitPinWeight G i B = 0) ∧
        (maskSet B i = upperOrbitSet G i →
          orbitPinWeight G i B = ((autStab G (i.val + 1)).card : ℤ) ^ (n - 1 - i.val))) ∧
    (∀ {n : ℕ} (G : Graph n), normDenom (trueUpperMask G) ∣ giTarget n) ∧
    (∀ {n : ℕ} (G₀ G₁ : Graph n),
      (AreIso G₀ G₁ → giGapFunc G₀ G₁ = (giTarget n : ℤ)) ∧
        (¬ AreIso G₀ G₁ → giGapFunc G₀ G₁ = 0)) ∧
    (∀ {ℬ : GapPBasis}, KSTGraphBasis ℬ →
      InLWPP ℬ giLang ∧ InLWPP ℬ (fun x => ¬ giLang x) ∧ InPP ℬ giLang ∧ InCEqP ℬ giLang)
  -- Flagship lowness theorems: `LWPP` is low for `PP`, `C=P`, and `LWPP`; `SPP` is low for
  -- `SPP`, `⊕P`, `PP`, and `C=P`; instantiated for `GI` and `GA`.
  lowness_theorems :
    (∀ {ℬ : GapPBasis} (A : KST92.Word → Prop), InLWPP ℬ A →
      InPPOracle ℬ A = InPP ℬ ∧ InCEqPOracle ℬ A = InCEqP ℬ ∧ InLWPPOracle ℬ A = InLWPP ℬ) ∧
    (∀ {ℬ : GapPBasis} (A : KST92.Word → Prop), InSPP ℬ A →
      InSPPOracle ℬ A = InSPP ℬ ∧ InParityPOracle ℬ A = InParityP ℬ ∧
        InPPOracle ℬ A = InPP ℬ ∧ InCEqPOracle ℬ A = InCEqP ℬ) ∧
    (∀ {ℬ : GapPBasis}, KSTGraphBasis ℬ →
      InPPOracle ℬ giLang = InPP ℬ ∧ InCEqPOracle ℬ giLang = InCEqP ℬ ∧
        InLWPPOracle ℬ giLang = InLWPP ℬ ∧
      InSPPOracle ℬ gaLang = InSPP ℬ ∧ InParityPOracle ℬ gaLang = InParityP ℬ ∧
        InPPOracle ℬ gaLang = InPP ℬ ∧ InCEqPOracle ℬ gaLang = InCEqP ℬ)
  -- `NP`-completeness barrier: any class Turing-reducible to `GI` collapses into `LWPP` and is
  -- low for `PP` and `C=P`.
  np_hardness_barrier :
    ∀ {ℬ : GapPBasis} (_ : KSTGraphBasis ℬ) (𝒞 : (KST92.Word → Prop) → Prop),
      (∀ L, 𝒞 L → PolyTuringRed ℬ L giLang) →
      ∀ L, 𝒞 L → InLWPP ℬ L ∧ InPPOracle ℬ L = InPP ℬ ∧ InCEqPOracle ℬ L = InCEqP ℬ
  -- Sharpness counterexamples (`6 ≠ 2` raw `#Iso` on `n = 3`, `2 ∣ M(n)` killing parity on
  -- `n ≥ 2`), explicit 6-vertex rigid simple graph `asymmetricGraph6`, and `decide` witnesses.
  sharpness_and_witnesses :
    (AreIso (emptyGraph 3) (emptyGraph 3) ∧ AreIso singleEdge3 singleEdge3 ∧
      (encodeGraphPair (emptyGraph 3) (emptyGraph 3)).length =
        (encodeGraphPair singleEdge3 singleEdge3).length ∧
      (isoSet (emptyGraph 3) (emptyGraph 3)).card = 6 ∧
      (isoSet singleEdge3 singleEdge3).card = 2 ∧
      (isoSet (emptyGraph 3) (emptyGraph 3)).card ≠ (isoSet singleEdge3 singleEdge3).card) ∧
    (∀ {n : ℕ}, 2 ≤ n → 2 ∣ giTarget n ∧ ∀ G₀ G₁ : Graph n, giGapFunc G₀ G₁ % 2 = 0) ∧
    (IsRigid asymmetricGraph6 ∧ rigidGap asymmetricGraph6 = 1 ∧ gaGap asymmetricGraph6 = 0) ∧
    ((rigidGap (emptyGraph 1) = 1 ∧ gaGap (emptyGraph 1) = 0 ∧
        giGapFunc (emptyGraph 1) (emptyGraph 1) = (giTarget 1 : ℤ)) ∧
      (rigidGap (completeGraph 3) = 0 ∧ gaGap (completeGraph 3) = 1 ∧
        rigidGap path3 = 0 ∧ gaGap path3 = 1) ∧
      (giTarget 3 = 1296 ∧
        giGapFunc (completeGraph 3) (completeGraph 3) = (giTarget 3 : ℤ) ∧
        giGapFunc path3 path3Alt = (giTarget 3 : ℤ) ∧
        giGapFunc path3 (completeGraph 3) = 0 ∧
        giGapFunc singleEdge3 (emptyGraph 3) = 0) ∧
      ((digraphAutSet transitiveTournament3).card = 1 ∧
        digraphRigidGap transitiveTournament3 = 1 ∧
        (digraphAutSet cyclicTournament3).card = 3 ∧
        digraphRigidGap cyclicTournament3 = 0))
  -- Bridge 1 (`PNP.FiniteAutomata`): finite-list DFAs embed into `P ⊆ SPP ⊆ LWPP`.
  finite_automata_bridge :
    (∀ words : List KST92.Word,
      Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
        InDetP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) ∧
        InSPP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts) ∧
        InLWPP combinatorialGapPBasis (fun x => x ∈ (FiniteAutomata.compile words).accepts)) ∧
    (∀ (run : FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | FiniteDiagonal.language run p input = true} : Language Bool))
  -- Bridge 2 (`PNP.ComputablePeanoProof`): primitive-recursive Peano proof checker and
  -- `PR.Blueprint` soundness juxtaposed with concrete `GapP` path-difference certificates.
  computable_peano_proof_bridge :
    Primrec₂ checkProofPeanoNat ∧
      PrimrecRel (Proof (V := Nat) Peano) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      (∀ d φ : Nat,
        checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ)
  -- Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`): `APTIME = PSPACE`, `TQBF ∈ ATIME(n)`, and
  -- `Σ_k ⊆ APTIME ⊆ PSPACE` context framing `LWPP ⊆ PP ⊆ PSPACE = APTIME`.
  cks_aptime_pspace_bridge :
    ((∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PSPACE L → NPSPACE L) ∧ (∀ L, APTIME L → APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = SelfReduciblePSPACE.evalQBF qs f)
  -- Bridge 4 (`PNP.SelfReduciblePSPACE`): contrasting `GI`'s stabilizer-chain self-reducibility
  -- inside `LWPP` with `QBF`'s `PSPACE`-complete self-reducibility and uniform collapsing-oracle
  -- refutation.
  self_reducible_pspace_bridge :
    Primrec qbfWord ∧
      QBFCollapsingOracle bstarQBF ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool, QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleQBF.Sat A x)) ∧
      (OrdinaryPSPACE_Q2 → OrdinaryPSPACE_Q1) ∧
      (OrdinaryPSPACE_Q3 → OrdinaryPSPACE_Q1)
  -- Bridge 5 (`PNP.GrandBarrierSynthesis`): 7-way `SAT ∉ P` equivalence and 4-barrier synthesis.
  grand_barrier_bridge :
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        CounterexampleSearch.HasComputableBound SATPerturbation.satCheck) ∧
      (CounterexampleSearch.HasComputableBound SATPerturbation.satCheck ↔
        ComputablePred (CounterexampleSearch.Correct SATPerturbation.satCheck)) ∧
      (ComputablePred (CounterexampleSearch.Correct SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    (((OracleComplexityClasses.InPA OracleCounterexample.counterexampleOracle
          (CircuitClosureOracle.satBool OracleCounterexample.counterexampleOracle) ∧
        ¬ OracleCounterexample.RelativizedQ1 ∧ ¬ OracleCounterexample.RelativizedQ2 ∧
        ¬ OracleCounterexample.RelativizedQ3 ∧ ¬ OracleCounterexample.RelativizedQ4 ∧
        (∀ q : List Bool,
          OracleCounterexample.counterexampleOracle q = CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
          NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : NaturalProofsBarrier.TruthTableProperty,
            ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
              NaturalProofsBarrier.LargeDensity P invDenom ∧
              NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          NaturalProofsBarrier.UsefulAgainstBitSize (NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            NaturalProofsBarrier.uniformHits (NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
          20 * T ^ 2 ≤ (WhiteBoxTableauDiagonal.usedVars
            (SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        SATInDTIMESpace barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          WhiteBoxTableauDiagonal.evalOverVarsCount
            (WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (ConstructiveKarpLipton.firstHardTable n S)) ∧
        (SATCertificate.InNP (fun x => ! SATCertificate.satWord x) ↔
          CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])))

/-- **Grand Graph Isomorphism `PP`-Lowness Synthesis (`graph_isomorphism_low_pp_kst92_grand_atlas`):**
Constructive master inhabitant of `GraphIsomorphismLowPPKST92Atlas` uniting Köbler–Schöning–Torán
(1992) (`GA, co-GA ∈ SPP`, `GI ∈ LWPP`, `PP^{GI} = PP`, `C=P^{GI} = C=P`, `SPP^{GA} = SPP`,
`⊕P^{GA} = ⊕P`, `NP ≤_T^p GI` lowness collapse, sharpness counterexamples, and concrete `decide`
witnesses) with all five live public repository bridges. -/
def graph_isomorphism_low_pp_kst92_grand_atlas [Entailment.Consistent Peano] :
    GraphIsomorphismLowPPKST92Atlas where
  stabilizer_tower_core :=
    ⟨fun G H => kst92_isoSet_card_dichotomy G H,
     fun G i j => kst92_autTrans_card_dichotomy G i j,
     fun G k hk => kst92_lagrange_stabilizer_tower G k hk,
     fun G k hk => kst92_autStab_card_dvd_factorial G k hk⟩
  ga_in_SPP_theorem :=
    ⟨fun G => kst92_rigidGap_dichotomy G,
     fun hG =>
       let h1 := kst92_ga_and_coga_in_SPP hG
       let h2 := kst92_graph_automorphism_in_SPP hG
       ⟨h1.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2.1, h2.2.2.2⟩⟩
  gi_in_LWPP_theorem :=
    ⟨fun G i B => kst92_orbit_pin_unique G i B,
     fun G => kst92_true_normDenom_dvd_giTarget G,
     fun G₀ G₁ => kst92_gi_gap_exact G₀ G₁,
     fun hG => kst92_gi_in_LWPP hG⟩
  lowness_theorems :=
    ⟨fun A hA => kst92_LWPP_low_for_PP_and_CEqP A hA,
     fun A hA => kst92_SPP_low_for_SPP_and_ParityP A hA,
     fun hG =>
       let hGI := kst92_gi_low_for_PP_and_CEqP hG
       let hGA := kst92_ga_low_for_counting_classes hG
       ⟨hGI.1, hGI.2.1, hGI.2.2, hGA.1, hGA.2.1, hGA.2.2.1, hGA.2.2.2⟩⟩
  np_hardness_barrier := fun hG 𝒞 hHard => kst92_gi_turing_hard_collapses_np_low_pp hG 𝒞 hHard
  sharpness_and_witnesses :=
    ⟨raw_iso_count_varies_on_n3,
     fun hn => even_target_kills_parity hn,
     asymmetricGraph6_rigid_and_gap,
     kst92_decide_witnesses⟩
  finite_automata_bridge :=
    ⟨dfa_word_list_in_detP_spp_lwpp, diagonal_language_regular⟩
  computable_peano_proof_bridge :=
    ⟨checkProofPeanoNat_primrec, primrecRel_proof_peano, primrecPred_badCode,
     checkProofBlueprint_eval_nat⟩
  cks_aptime_pspace_bridge :=
    ⟨aptime_pspace_simulations, qbfATM_eval⟩
  self_reducible_pspace_bridge :=
    ⟨qbfWord_primrec, bstarQBF_collapsing, no_uniform_qbf_collapsing_solver,
     ordinaryPSPACE_Q2_imp_Q1, ordinaryPSPACE_Q3_imp_Q1⟩
  grand_barrier_bridge :=
    ⟨seven_way_not_inP_satWord_equivalence, four_barrier_and_escape_route_synthesis⟩

end PNP.KST92Atlas
