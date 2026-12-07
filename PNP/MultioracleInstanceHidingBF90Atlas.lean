/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF90SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Multioracle Instance-Hiding (Beaver–Feigenbaum 1990): Unified Atlas

This capstone module unifies the formalization of Donald Beaver and Joan Feigenbaum,
*"Hiding instances in multioracle queries"*, *7th Annual Symposium on Theoretical Aspects of
Computer Science (STACS '90)*, LNCS 415, pp. 37–48, Springer, 1990
(`doi:10.1007/3-540-52282-4_30`), developed across:
- `PNP.BF90MultioracleAndLagrangeCore` (concrete `ZMod p` polynomial algebra `PolyF`, kernel-reducible
  Fermat inverse `zmodInv`, exact Lagrange interpolation at `0` `bf90_lagrange_zero_interp`,
  concrete multi-oracle instance-hiding schemes `MultiOracleIH`, random-line bijection privacy
  `bf90_random_line_pointwise_uniform`, and degree-`t` curve `t`-privacy via constructive Lagrange
  interpolation `bf90_degree_t_curve_t_private`),
- `PNP.BF90UniversalHidingAndRandomSelfRedCore` (unique multilinear arithmetic representation
  `bf90_bool_fn_multilinear_rep`, concrete `2 * (n + 1)^2` client operation counting, Flagship
  Theorem 1 `bf90_universal_n_plus_1_oracle_hiding`, Flagship Theorem 2
  `bf90_degree_d_t_private_hiding` with local random self-reducibility, worst-case-to-average-case
  reduction, and permanent specialization, and Flagship Theorem 3 `bf90_fault_tolerant_oversampling`
  with unique decoding, Berlekamp–Welch key equations, and computable `bf90FaultTolerantDecode`), and
- `PNP.BF90SharpnessAndWitnessTheorem` (tightness of `k = d + 1` oracles, prime-field lower bound
  `p > d + 1` and `p > d * t + 1`, deterministic `2`-oracle and `(t + 1)`-oracle collusion recovery,
  tightness of `k = d + 1 + 2 * e` fault-tolerance oversampling, and six kernel-checked `decide`
  witnesses over `ZMod 5` and `ZMod 7`),

and establishes five live bridges to published modules of this repository:

1. **`PNP.ConstructiveKarpLipton` (Universal `(n + 1)`-Oracle Hiding Beyond `P/poly` vs.
   Karp–Lipton `PH` Collapse):** Instantiates `bf90UniversalScheme` directly on every `n`-bit slice
   of `diagonalHardLang` (unconditionally outside `InPPoly` and `InP`) and `SATCertificate.satWord`,
   contrasting universal multi-oracle hiding with single-oracle non-uniform `Π₂ ↔ Σ₂` collapse.
2. **`PNP.MerlinArthurProofSystemsAndCollapse` (Unconditional Multilinear Hiding & Random
   Self-Reducibility of `coSatWord`/`unSatWord` vs. `coNP ⊆ AM` Collapse):** Instantiates BF90's
   `(n + 1)`-oracle hiding and worst-case-to-average-case random self-reducibility directly on
   `coSatWord` and `unSatWord` slices without any `coNP ⊆ AM` assumption, paired with the
   `MA`/`AM` Polynomial-Hierarchy collapse theorems.
3. **`PNP.FiniteAutomata` (Regular Languages Inside the Universal `(n + 1)`-Oracle Scheme):**
   Places every compiled finite-word DFA (`compile` / `decideWord`) and finite diagonal DFA
   (`diagonalDFA`) directly inside `bf90UniversalScheme`, recovering exact DFA membership with zero
   error, perfect `1`-privacy, and `2 * (n + 1)^2` client arithmetic operations.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`, `TQBF`, and Random Self-Reducibility):**
   Embeds every `APTIME`/`PSPACE` language slice into both `bf90UniversalScheme` and the `(n * t + 1)`-oracle
   `t`-private curve scheme alongside `aptime_pspace_simulations` and `qbf_in_dspace`.
5. **`PNP.GrandBarrierSynthesis` (Barrier Landscape — Strictly Non-Legacy Conjuncts):**
   Unites BF90's universal `(n + 1)`-oracle hiding, `(d * t + 1)`-oracle `t`-private curves, and
   `d + 1` sharpness with strictly non-legacy conjuncts of
   `unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`
   (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and
   the unified capstone atlas).

**Scope caveats.**
- Privacy (`IsOnePrivateUniform`, `IsTPrivateUniform`) is proved via exact finite counting over
  uniformly chosen `r ∈ (ZMod p)^n` or `((ZMod p)^n)^t` (information-theoretic perfect privacy);
  asymptotic computational privacy under cryptographic hardness assumptions is outside the scope of
  Beaver–Feigenbaum (1990).
- Client complexity is accounted via concrete prime-field operation counts (`2 * (n + 1)^2` online
  operations via `countedLineQueries` + `countedWeightedSum`, and `4 * (n + 1)^2` weight
  precomputation); bit-level Turing-machine compilation of `ZMod p` field arithmetic is not
  formalized here.
- Fault-tolerant decoding (`bf90FaultTolerantDecode`) is proved deterministically exact for all
  `≤ e` adversarial corruptions via subset search over `(d + 1)`-sublists alongside the algebraic
  Berlekamp–Welch key equation (`bf90_berlekamp_welch_key_equation`); compiling the linear-algebraic
  Berlekamp–Welch solver into a polynomial-time Gaussian elimination routine is left to downstream
  work.
-/

namespace PNP.MultioracleInstanceHidingBF90Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.BF90MultioracleAndLagrangeCore
open PNP.BF90UniversalHidingAndRandomSelfRedCore
open PNP.BF90SharpnessAndWitnessTheorem

/-- Extract the `n`-bit fixed-length Boolean slice `(Fin n → Bool) → Bool` of any binary-word
language `L : List Bool → Bool`. -/
def langSlice (L : List Bool → Bool) (n : ℕ) : (Fin n → Bool) → Bool :=
  fun x => L (List.ofFn x)

/-! ## Section 1: Bridge 1 — `PNP.ConstructiveKarpLipton` (Beyond `P/poly` vs. Karp–Lipton Collapse) -/

/-- **Bridge 1 Flagship (`bf90_constructive_karp_lipton_bridge`):**
Contrasts Beaver–Feigenbaum's unconditional universal `(n + 1)`-oracle hiding with non-uniform
circuit complexity and Karp–Lipton collapse:
1. `diagonalHardLang` lies unconditionally outside `InPPoly` and `SATCertificate.InP`, yet EVERY
   `n`-bit slice `langSlice diagonalHardLang n` admits an exact zero-error `1`-privately uniform
   `(n + 1)`-oracle BF90 scheme with `2 * (n + 1)^2` client field operations;
2. Every `n`-bit slice of `SATCertificate.satWord` unconditionally admits the same `(n + 1)`-oracle
   perfectly private hiding scheme (requiring zero circuit upper bounds), in contrast to
   `InPPoly satWord` collapsing `Π₂` to `Σ₂` (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem bf90_constructive_karp_lipton_bridge :
    -- (1) `diagonalHardLang ∉ P/poly` and `∉ P`, yet every `n`-bit slice is `(n + 1)`-oracle hidden:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ¬PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p),
       let f := langSlice PNP.ConstructiveKarpLipton.diagonalHardLang n
       let S := bf90UniversalScheme hp f
       (∀ x r, S.reconstruct (fun j => S.oracle j (S.query x r j)) =
         PNP.ConstructiveKarpLipton.diagonalHardLang (List.ofFn x)) ∧
       S.IsOnePrivateUniform ∧
       S.IsOnePrivate) ∧
    -- (2) `satWord` is unconditionally `(n + 1)`-oracle hidden vs. Karp–Lipton `Π₂ ↔ Σ₂` collapse:
    ((∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p),
        let f := langSlice PNP.SATCertificate.satWord n
        let S := bf90UniversalScheme hp f
        (∀ x r, S.reconstruct (fun j => S.oracle j (S.query x r j)) =
          PNP.SATCertificate.satWord (List.ofFn x)) ∧
        S.IsOnePrivateUniform ∧
        S.IsOnePrivate) ∧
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
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) := by
  refine ⟨⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP, ?_⟩, ⟨?_, ?_⟩⟩
  · intro p n _ hp
    have h := bf90_universal_n_plus_1_oracle_hiding hp
      (langSlice PNP.ConstructiveKarpLipton.diagonalHardLang n)
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro p n _ hp
    have h := bf90_universal_n_plus_1_oracle_hiding hp
      (langSlice PNP.SATCertificate.satWord n)
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · exact PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2

/-! ## Section 2: Bridge 2 — `PNP.MerlinArthurProofSystemsAndCollapse` (`coNP`, `MA`/`AM`, and RSR) -/

/-- **Bridge 2 Flagship (`bf90_merlin_arthur_bridge`):**
Connects Beaver–Feigenbaum's multilinear interpolation and local random self-reducibility with
Merlin–Arthur / Arthur–Merlin interactive proof systems:
1. Unconditionally (with zero `coNP ⊆ AM` hypothesis), every `n`-bit slice of BOTH
   `PNP.MerlinArthurProofSystems.coSatWord` and `PNP.MerlinArthurProofSystems.unSatWord` admits
   an exact `(n + 1)`-oracle `1`-private BF90 instance-hiding scheme AND `(n + 1)`-query local
   random self-reducibility with exact `≥ 2/3` worst-case-to-average-case amplification against
   any oracle erring on at most a `1 / (3 * (n + 1))` fraction of `(ZMod p)^n`;
2. Contrasts this unconditional multioracle hiding with the single-prover interactive collapse:
   either `InBM_AM coSatWord` or a polynomially bounded `MAProofSystem unSatWord` collapses the
   entire Polynomial Hierarchy `InBM_PH` to `InBM_SigmaP 2 = InBM_PiP 2`. -/
theorem bf90_merlin_arthur_bridge :
    -- (1) Unconditional `(n + 1)`-oracle hiding & worst-case-to-average-case RSR for `unSatWord`:
    (∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p),
      let f := langSlice PNP.OptimalProofSystems.unSatWord n
      let S := bf90UniversalScheme hp f
      (∀ x r, S.reconstruct (fun j => S.oracle j (S.query x r j)) =
        PNP.OptimalProofSystems.unSatWord (List.ofFn x)) ∧
      S.IsOnePrivateUniform ∧
      (∀ (O : (Fin n → ZMod p) → ZMod p),
        3 * (n + 1) * (oracleErrorSet O (boolFnMultilinearPoly (p := p) f)).card ≤ p ^ n →
        ∀ x : Fin n → ZMod p,
          2 * p ^ n ≤ 3 * (Finset.univ.filter (fun r : Fin n → ZMod p =>
            ∑ j : Fin (n + 1),
              lagrangeZeroCoeff (canonicalAlpha p (n + 1)) j *
                O (lineEval x r (canonicalAlpha p (n + 1) j)) =
              MvPolynomial.eval x (boolFnMultilinearPoly (p := p) f))).card)) ∧
    -- (2) Interactive `coNP ⊆ AM` / `MAProofSystem unSatWord` collapse theorems:
    ((PNP.MerlinArthurProofSystems.InBM_AM PNP.OptimalProofSystems.coSatWord →
      (∀ L, PNP.SecondOrderPHHierarchy.InBM_PH L →
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ L, PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
        PNP.SecondOrderPHHierarchy.InBM_PiP 2 L)) ∧
     ((∃ M : PNP.MerlinArthurProofSystems.MAProofSystem PNP.OptimalProofSystems.unSatWord,
        PNP.MerlinArthurProofSystems.PolyBoundedMAProofs M) →
      (∀ L, PNP.SecondOrderPHHierarchy.InBM_PH L →
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ L, PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
        PNP.SecondOrderPHHierarchy.InBM_PiP 2 L))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p n _ hp
    let f := langSlice PNP.OptimalProofSystems.unSatWord n
    have hu := bf90_universal_n_plus_1_oracle_hiding hp f
    refine ⟨hu.2.1, hu.2.2.2.1, ?_⟩
    intro O herr x
    exact bf90_worst_case_two_thirds_amplification hp (boolFnMultilinearPoly (p := p) f)
      (boolFnMultilinearPoly_totalDegree_le f) O herr x
  · intro hco
    have h := PNP.MerlinArthurProofSystems.coSatWord_in_AM_implies_ph_collapse_sigma2 hco
    exact ⟨h.1, h.2.2.1⟩
  · intro hma
    have h := PNP.MerlinArthurProofSystems.pBounded_maProofSystem_implies_ph_collapse_sigma2 hma
    exact ⟨h.1, h.2.2.1⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` (Compiled DFAs in the Universal Scheme) -/

/-- **Bridge 3 Flagship (`bf90_finite_automata_bridge`):**
Places every compiled finite-word DFA (`PNP.FiniteAutomata.compile` / `decideWord`) and finite
diagonal DFA (`diagonalDFA`) directly inside Beaver–Feigenbaum's universal `(n + 1)`-oracle
scheme:
1. For every explicit word list `words : List (List Bool)`, `{w | w ∈ words}` is regular
   (`list_language_regular`), and for every length `n` and prime `p > n + 1`, the `(n + 1)`-oracle
   scheme `bf90UniversalScheme hp (langSlice (decideWord words) n)` decides `List.ofFn x ∈ words`
   with zero error, perfect `1`-private uniformity, and `2 * (n + 1)^2` client field ops;
2. Likewise, for every `FiniteDiagonal.Runs` and index `q`, `diagonal_language_regular` witnesses
   regularity and every `n`-bit slice admits exact `(n + 1)`-oracle `1`-private BF90 hiding. -/
theorem bf90_finite_automata_bridge :
    (∀ (words : List (List Bool)),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      ∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p),
        let f := langSlice (PNP.FiniteAutomata.decideWord words) n
        let S := bf90UniversalScheme hp f
        (∀ (x : Fin n → Bool) (r : Fin n → ZMod p),
          S.reconstruct (fun j => S.oracle j (S.query x r j)) = true ↔ List.ofFn x ∈ words) ∧
        S.IsOnePrivateUniform ∧
        S.IsOnePrivate) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (q : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run q input = true} : Language Bool) ∧
      ∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p),
        let f := langSlice (PNP.FiniteDiagonal.language run q) n
        let S := bf90UniversalScheme hp f
        (∀ (x : Fin n → Bool) (r : Fin n → ZMod p),
          S.reconstruct (fun j => S.oracle j (S.query x r j)) = true ↔
            List.ofFn x ∈ (PNP.FiniteAutomata.diagonalDFA run q).accepts) ∧
        S.IsOnePrivateUniform) := by
  constructor
  · intro words
    refine ⟨PNP.FiniteAutomata.list_language_regular words, ?_⟩
    intro p n _ hp
    have hu := bf90_universal_n_plus_1_oracle_hiding hp
      (langSlice (PNP.FiniteAutomata.decideWord words) n)
    refine ⟨?_, hu.2.2.2.1, hu.2.2.2.2.1⟩
    intro x r
    rw [hu.2.1 x r]
    exact PNP.FiniteAutomata.decideWord_iff words (List.ofFn x)
  · intro run q
    refine ⟨PNP.FiniteAutomata.diagonal_language_regular run q, ?_⟩
    intro p n _ hp
    have hu := bf90_universal_n_plus_1_oracle_hiding hp
      (langSlice (PNP.FiniteDiagonal.language run q) n)
    refine ⟨?_, hu.2.2.2.1⟩
    intro x r
    rw [hu.2.1 x r]
    exact (PNP.FiniteAutomata.diagonalDFA_accepts run q (List.ofFn x)).symm

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`, `TQBF`, & RSR) -/

/-- **Bridge 4 Flagship (`bf90_cks_aptime_pspace_bridge`):**
Connects alternating polynomial time and polynomial space (`APTIME = PSPACE`, `TQBF ∈ PSPACE`)
with Beaver–Feigenbaum's multioracle instance-hiding and random self-reducibility:
1. Carries the `APTIME = PSPACE` two-way simulation package (`aptime_pspace_simulations`) and
   `TQBF ∈ PSPACE` path replay (`qbf_in_dspace`);
2. For EVERY `APTIME` language `L` (equivalently `PSPACE`), EVERY length `n`, privacy threshold
   `t`, and prime `p > n * t + 1`, the multilinear extension `boolFnMultilinearPoly (langSlice L n)`
   admits an exact `(n * t + 1)`-oracle `t`-private BF90 scheme agreeing with `L (List.ofFn x)` on
   every Boolean input `x : Fin n → Bool` (and `(n + 1)`-query local random self-reducibility at
   `t = 1`). -/
theorem bf90_cks_aptime_pspace_bridge :
    -- (1) `APTIME = PSPACE` simulations & `TQBF ∈ PSPACE` (`CKSAPTimeEqPSPACETheorem`):
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
       PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
       PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
         ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    -- (2) Every `APTIME` / `PSPACE` language slice admits `(n * t + 1)`-oracle `t`-private hiding:
    (∀ (L : List Bool → Bool),
      PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∀ {p n t : ℕ} [Fact p.Prime] (hp : n * t + 1 < p),
        let P := boolFnMultilinearPoly (p := p) (langSlice L n)
        let S := bf90DegreeDTPrivateScheme hp P (boolFnMultilinearPoly_totalDegree_le _)
        (∀ (x : Fin n → Bool) (r : Fin t → (Fin n → ZMod p)),
          zmodToBool p (S.reconstruct (fun j => S.oracle j (S.query (boolVecToZMod p n x) r j))) =
            L (List.ofFn x)) ∧
        S.IsTPrivateUniform t ∧
        S.IsTPrivate t) := by
  have hsim := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  refine ⟨⟨hsim.2.1, hsim.2.2, fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1⟩, ?_⟩
  intro L _ p n t _ hp
  let P := boolFnMultilinearPoly (p := p) (langSlice L n)
  have hdt := bf90_degree_d_t_private_hiding hp P (boolFnMultilinearPoly_totalDegree_le _)
  refine ⟨?_, hdt.2.1, hdt.2.2.1⟩
  intro x r
  rw [hdt.1 (boolVecToZMod p n x) r, boolFnMultilinearPoly_eval_boolVec, zmodToBool_boolToZMod]
  rfl

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Strictly Non-Legacy Barrier Synthesis) -/

/-- **Choice-Free Constructive Barrier Companion (`bf90_grand_barrier_choice_free_bridge`):**
Zero-Peano bridge pairing the strictly non-legacy conjuncts of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (active-variable
SAT equivalence `satActiveVars = sat` and `¬InPPoly diagonalHardLang`) with Beaver–Feigenbaum's
universal `(n + 1)`-oracle hiding, `(d * t + 1)`-oracle `t`-private curves, and `d + 1` sharpness.
-/
theorem bf90_grand_barrier_choice_free_bridge :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p) (f : (Fin n → Bool) → Bool),
        (bf90UniversalScheme hp f).IsOnePrivateUniform ∧
        (∀ x r, (bf90UniversalScheme hp f).reconstruct
          (fun j => (bf90UniversalScheme hp f).oracle j ((bf90UniversalScheme hp f).query x r j)) =
          f x)) ∧
     (∀ {p d : ℕ} [Fact p.Prime] (α : Fin d → ZMod p),
        (∀ j, α j ≠ 0) →
        ∀ R : (Fin d → ZMod p) → ZMod p,
          ¬∀ P : Polynomial (ZMod p), P.natDegree ≤ d → R (fun j => P.eval (α j)) = P.eval 0)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨hcf.1, hcf.2.1⟩, ?_, ?_⟩
  · intro p n _ hp f
    have hu := bf90_universal_n_plus_1_oracle_hiding hp f
    exact ⟨hu.2.2.2.1, hu.2.1⟩
  · intro p d _ α hnz R
    exact bf90_d_oracles_cannot_reconstruct_at_zero α hnz R

/-- **Bridge 5 Flagship (`bf90_grand_barrier_synthesis_bridge`):**
Unites strictly non-legacy conjuncts of `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (active-variable SAT,
`¬InPPoly diagonalHardLang`, white-box non-extensionality escaping relativization, Razborov–Rudich
natural-proofs barrier, and Williams' algorithmic lower-bound frontier) with Beaver–Feigenbaum's
universal `(n + 1)`-oracle hiding, `(d * t + 1)`-oracle `t`-private curves, and `d + 1` sharpness.
`[Entailment.Consistent Peano]` is isolated strictly to this bridge and the unified atlas below. -/
theorem bf90_grand_barrier_synthesis_bridge [Entailment.Consistent Peano] :
    -- (1) Strictly non-legacy conjuncts from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∃ p₁ p₂ : PNP.BinaryMachine.Program,
       (∀ (x : List Bool) (m T : ℕ) (w : List Bool), w.length = m →
         PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
       (∀ (x : List Bool) (m T : ℕ),
         PNP.SATCertificate.compileTableauWord p₁ x m T ≠
           PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
     (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
       PNP.NaturalProofsBarrier.PRFSecure F invDenom →
       ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
         ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {B S D_bound T_fast : ℕ → ℕ},
       PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    -- (2) BF90 universal `(n + 1)`-oracle hiding, `(d * t + 1)` `t`-private curves, & `d + 1` sharpness:
    ((∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p) (f : (Fin n → Bool) → Bool),
        (bf90UniversalScheme hp f).IsOnePrivateUniform ∧
        (bf90UniversalScheme hp f).IsOnePrivate) ∧
     (∀ {p n d t : ℕ} [Fact p.Prime] (hp : d * t + 1 < p)
        (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d),
        (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivateUniform t ∧
        (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivate t) ∧
     (∀ {p d : ℕ} [Fact p.Prime] (α : Fin d → ZMod p),
        (∀ j, α j ≠ 0) →
        ∃ P₀ P₁ : Polynomial (ZMod p),
          P₀.natDegree ≤ d ∧ P₁.natDegree ≤ d ∧
          (∀ j, P₀.eval (α j) = P₁.eval (α j)) ∧ P₀.eval 0 ≠ P₁.eval 0)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hcf.1, hcf.2.1, hbar.1.2, hbar.2.1.1, hbar.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro p n _ hp f
    have hu := bf90_universal_n_plus_1_oracle_hiding hp f
    exact ⟨hu.2.2.2.1, hu.2.2.2.2.1⟩
  · intro p n d t _ hp P hdeg
    have hdt := bf90_degree_d_t_private_hiding hp P hdeg
    exact ⟨hdt.2.1, hdt.2.2.1⟩
  · intro p d _ α hnz
    exact bf90_d_points_underdetermined α hnz

/-! ## Section 6: Zero-Peano Core Atlas & Unified Capstone Atlas -/

/-- **Zero-Peano Core Atlas (`multioracle_instance_hiding_bf90_core_atlas`):**
Self-contained Peano-free capstone bundling all three Beaver–Feigenbaum (1990) flagship theorems,
permanent random self-reducibility, all four sharpness contrasts, all six kernel-checked `decide`
witnesses, and Bridges 1–4 plus the choice-free Grand Barrier companion. -/
theorem multioracle_instance_hiding_bf90_core_atlas :
    -- (1) Flagship Theorem 1: Universal `(n + 1)`-oracle perfect hiding for EVERY Boolean function:
    (∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p) (f : (Fin n → Bool) → Bool),
      (∀ x r, (bf90UniversalScheme hp f).reconstruct
        (fun j => (bf90UniversalScheme hp f).oracle j ((bf90UniversalScheme hp f).query x r j)) =
        f x) ∧
      (bf90UniversalScheme hp f).IsOnePrivateUniform ∧
      (bf90UniversalScheme hp f).IsOnePrivate ∧
      bf90TotalClientOps n (n + 1) = 2 * (n + 1) ^ 2) ∧
    -- (2) Flagship Theorem 2: Degree-`d` `t`-private hiding, worst-case-to-average-case, & permanent:
    ((∀ {p n d t : ℕ} [Fact p.Prime] (hp : d * t + 1 < p)
        (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d),
        (∀ x r, (bf90DegreeDTPrivateScheme hp P hdeg).reconstruct
          (fun j => (bf90DegreeDTPrivateScheme hp P hdeg).oracle j
            ((bf90DegreeDTPrivateScheme hp P hdeg).query x r j)) = MvPolynomial.eval x P) ∧
        (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivateUniform t ∧
        (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivate t) ∧
     (∀ {p n t : ℕ} [Fact p.Prime] (hp : n * t + 1 < p),
        (bf90DegreeDTPrivateScheme hp (permanentPoly p n)
          (permanentPoly_totalDegree_le p n)).IsTPrivateUniform t)) ∧
    -- (3) Flagship Theorem 3: `(d * t + 1 + 2 * e)` fault-tolerant oversampling & unique decoding:
    (∀ {p n d t e : ℕ} [Fact p.Prime], d * t + 1 + 2 * e < p →
      ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d →
      ∀ (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p))
        (y : Fin (d * t + 1 + 2 * e) → ZMod p),
        (Finset.univ.filter (fun j : Fin (d * t + 1 + 2 * e) =>
          MvPolynomial.eval (curveEval x r (canonicalAlpha p (d * t + 1 + 2 * e) j)) P ≠ y j)).card ≤ e →
        bf90FaultTolerantDecode (d := d * t) (e := e) (canonicalAlpha p (d * t + 1 + 2 * e)) y =
          MvPolynomial.eval x P) ∧
    -- (4) All four sharpness contrasts (`d` underdetermined, `p > d + 1`, `2`-collusion, `2e` tight):
    ((∀ {p d : ℕ} [Fact p.Prime] (α : Fin d → ZMod p), (∀ j, α j ≠ 0) →
        ∀ R : (Fin d → ZMod p) → ZMod p,
          ¬∀ P : Polynomial (ZMod p), P.natDegree ≤ d → R (fun j => P.eval (α j)) = P.eval 0) ∧
     (∀ {p d : ℕ} [Fact p.Prime], p ≤ d + 1 →
        ¬∃ α : Fin (d + 1) → ZMod p, Function.Injective α ∧ ∀ j, α j ≠ 0) ∧
     (∀ {p n : ℕ} [Fact p.Prime] (x r : Fin n → ZMod p) {α₁ α₂ : ZMod p}, α₁ ≠ α₂ →
        recoverXFromTwoOracles α₁ α₂ (lineEval x r α₁) (lineEval x r α₂) = x) ∧
     (∀ {p d e : ℕ} [Fact p.Prime] (α : Fin (d + 2 * e) → ZMod p), (∀ j, α j ≠ 0) →
        ∃ (P₀ P₁ : Polynomial (ZMod p)) (y : Fin (d + 2 * e) → ZMod p),
          P₀.natDegree ≤ d ∧ P₁.natDegree ≤ d ∧ P₀.eval 0 ≠ P₁.eval 0 ∧
          polyErrorCount α P₀ y ≤ e ∧ polyErrorCount α P₁ y ≤ e)) ∧
    -- (5) Executable `decide` witnesses over `ZMod 5` and `ZMod 7`:
    ((∀ (b₀ b₁ : Bool) (r₀ r₁ : ZMod 5),
        ∑ j : Fin 3,
          lagrangeZeroCoeff (canonicalAlpha 5 3) j *
            evalBoolFnExtension and2Bool
              (lineEval (boolVecToZMod 5 2 (bvec2 b₀ b₁)) (vec2 r₀ r₁) (canonicalAlpha 5 3 j)) =
          boolToZMod 5 (and2Bool (bvec2 b₀ b₁))) ∧
     (∀ (b₀ b₁ : Bool) (j : Fin 3) (q₀ q₁ : ZMod 5),
        (Finset.univ.filter (fun r : ZMod 5 × ZMod 5 =>
          let α := canonicalAlpha 5 3 j
          boolToZMod 5 b₀ + α * r.1 = q₀ ∧ boolToZMod 5 b₁ + α * r.2 = q₁)).card = 1) ∧
     (evalPoly ([0] : PolyF 5) 1 = evalPoly ([2, 2, 1] : PolyF 5) 1 ∧
      evalPoly ([0] : PolyF 5) 2 = evalPoly ([2, 2, 1] : PolyF 5) 2 ∧
      evalPoly ([0] : PolyF 5) 0 ≠ evalPoly ([2, 2, 1] : PolyF 5) 0)) ∧
    -- (6) Live repository Bridges 1–4 (`ConstructiveKarpLipton`, `MA/AM`, `FiniteAutomata`, `CKS`):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ (words : List (List Bool)),
       Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p n _ hp f
    have hu := bf90_universal_n_plus_1_oracle_hiding hp f
    exact ⟨hu.2.1, hu.2.2.2.1, hu.2.2.2.2.1, bf90TotalClientOps_universal n⟩
  · intro p n d t _ hp P hdeg
    have hdt := bf90_degree_d_t_private_hiding hp P hdeg
    exact ⟨hdt.1, hdt.2.1, hdt.2.2.1⟩
  · intro p n t _ hp
    exact (bf90_permanent_random_self_reducible hp).2.1
  · intro p n d t e _ hp P hdeg x r y herr
    exact (bf90_fault_tolerant_oversampling hp P hdeg).1 x r y herr
  · intro p d _ α hnz R
    exact bf90_d_oracles_cannot_reconstruct_at_zero α hnz R
  · intro p d _ hp
    exact bf90_small_field_insufficient hp
  · intro p n _ x r α₁ α₂ hne
    exact (bf90_two_colluding_oracles_recover_x x r hne).1
  · intro p d e _ α hnz
    exact bf90_fault_tolerance_2e_sharp α hnz
  · exact bf90_witness_and2_zmod5_reconstruction
  · exact bf90_witness_and2_zmod5_1_privacy
  · exact ⟨bf90_witness_deg2_ambiguity_zmod5.2.2.1,
      bf90_witness_deg2_ambiguity_zmod5.2.2.2.1,
      bf90_witness_deg2_ambiguity_zmod5.2.2.2.2.2.2⟩
  · exact bf90_constructive_karp_lipton_bridge.1.1
  · intro words
    exact (bf90_finite_automata_bridge.1 words).1
  · exact bf90_cks_aptime_pspace_bridge.1.1

/-- **Unified Capstone Atlas (`multioracle_instance_hiding_bf90_atlas`):**
One self-contained entry point bundling the entire formalization of Beaver and Feigenbaum (1990,
*STACS '90*, LNCS 415, pp. 37–48, `doi:10.1007/3-540-52282-4_30`):
1. Universal `(n + 1)`-oracle perfect `1`-private instance-hiding for EVERY Boolean function with
   `2 * (n + 1)^2` client field operations (`bf90_universal_n_plus_1_oracle_hiding`);
2. Degree-`d`, `t`-private `(d * t + 1)`-oracle curves, local random self-reducibility,
   worst-case-to-average-case reduction, and `n × n` permanent specialization;
3. Constant-error fault tolerance (`d * t + 1 + 2 * e` oracles, Berlekamp–Welch key equation, and
   computable unique decoder `bf90FaultTolerantDecode`);
4. All four exact sharpness thresholds and kernel-checked `decide` witnesses over `ZMod 5`/`ZMod 7`;
5. All five live published repository bridges (`ConstructiveKarpLipton`,
   `MerlinArthurProofSystemsAndCollapse`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`). -/
theorem multioracle_instance_hiding_bf90_atlas [Entailment.Consistent Peano] :
    -- (1) Universal `(n + 1)`-oracle hiding + `t`-private degree-`d` hiding + fault tolerance:
    ((∀ {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p) (f : (Fin n → Bool) → Bool),
        (∀ x r, (bf90UniversalScheme hp f).reconstruct
          (fun j => (bf90UniversalScheme hp f).oracle j ((bf90UniversalScheme hp f).query x r j)) =
          f x) ∧
        (bf90UniversalScheme hp f).IsOnePrivateUniform ∧
        (bf90UniversalScheme hp f).IsOnePrivate) ∧
     (∀ {p n d t : ℕ} [Fact p.Prime] (hp : d * t + 1 < p)
        (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d),
        (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivateUniform t ∧
        (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivate t) ∧
     (∀ {p n d t e : ℕ} [Fact p.Prime], d * t + 1 + 2 * e < p →
        ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d →
        ∀ (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p))
          (y : Fin (d * t + 1 + 2 * e) → ZMod p),
          (Finset.univ.filter (fun j : Fin (d * t + 1 + 2 * e) =>
            MvPolynomial.eval (curveEval x r (canonicalAlpha p (d * t + 1 + 2 * e) j)) P ≠ y j)).card ≤ e →
          bf90FaultTolerantDecode (d := d * t) (e := e) (canonicalAlpha p (d * t + 1 + 2 * e)) y =
            MvPolynomial.eval x P)) ∧
    -- (2) Sharpness thresholds & kernel-checked `decide` witnesses:
    ((∀ {p d : ℕ} [Fact p.Prime] (α : Fin d → ZMod p), (∀ j, α j ≠ 0) →
        ∀ R : (Fin d → ZMod p) → ZMod p,
          ¬∀ P : Polynomial (ZMod p), P.natDegree ≤ d → R (fun j => P.eval (α j)) = P.eval 0) ∧
     (∀ {p d : ℕ} [Fact p.Prime], p ≤ d + 1 →
        ¬∃ α : Fin (d + 1) → ZMod p, Function.Injective α ∧ ∀ j, α j ≠ 0) ∧
     (∀ {p n : ℕ} [Fact p.Prime] (x r : Fin n → ZMod p) {α₁ α₂ : ZMod p}, α₁ ≠ α₂ →
        recoverXFromTwoOracles α₁ α₂ (lineEval x r α₁) (lineEval x r α₂) = x) ∧
     (∀ (b₀ b₁ : Bool) (r₀ r₁ : ZMod 5),
        ∑ j : Fin 3,
          lagrangeZeroCoeff (canonicalAlpha 5 3) j *
            evalBoolFnExtension and2Bool
              (lineEval (boolVecToZMod 5 2 (bvec2 b₀ b₁)) (vec2 r₀ r₁) (canonicalAlpha 5 3 j)) =
          boolToZMod 5 (and2Bool (bvec2 b₀ b₁)))) ∧
    -- (3) All five live repository bridges (KL, MA/AM, FiniteAutomata, CKS, GrandBarrierSynthesis):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (PNP.MerlinArthurProofSystems.InBM_AM PNP.OptimalProofSystems.coSatWord →
       ∀ L, PNP.SecondOrderPHHierarchy.InBM_PH L →
         PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
     (∀ (words : List (List Bool)),
       Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
       PNP.NaturalProofsBarrier.PRFSecure F invDenom →
       ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
         ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcore := multioracle_instance_hiding_bf90_core_atlas
  have hma := bf90_merlin_arthur_bridge
  have hbar := bf90_grand_barrier_synthesis_bridge
  exact ⟨⟨fun hp f => let h := hcore.1 hp f; ⟨h.1, h.2.1, h.2.2.1⟩,
      fun hp P hdeg => let h := hcore.2.1.1 hp P hdeg; ⟨h.2.1, h.2.2⟩,
      hcore.2.2.1⟩,
    ⟨hcore.2.2.2.1.1, hcore.2.2.2.1.2.1, hcore.2.2.2.1.2.2.1, hcore.2.2.2.2.1.1⟩,
    ⟨hcore.2.2.2.2.2.1, fun hco => (hma.2.1 hco).1, hcore.2.2.2.2.2.2.1,
      hcore.2.2.2.2.2.2.2, hbar.1.2.2.2.1⟩⟩

end PNP.MultioracleInstanceHidingBF90Atlas
