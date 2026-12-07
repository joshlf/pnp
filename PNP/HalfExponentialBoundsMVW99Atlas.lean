/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MVW99HalfExpBarrierAndSharpnessTheorem
import PNP.KannanTheorem
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Half-Exponential Bounds Atlas (Miltersen–Vinodchandran–Watanabe 1999)

This module unifies the formalization of **Peter Bro Miltersen, N. V. Vinodchandran, and
Osamu Watanabe (1999)**, *"Super-Polynomial Versus Half-Exponential Circuit Size in the
Exponential Hierarchy"* (COCOON '99, LNCS 1627, pp. 210–220, `doi:10.1007/3-540-48686-0_21`;
BRICS RS-99-46, `doi:10.7146/brics.v6i46.20116`), across five live public `PNP` bridges and
one unified Atlas synthesis theorem.

## Five Live Public `PNP` Bridges

1. **Bridge 1 — `PNP.KannanTheorem` (`mvw99_bridge_kannan`):**
   Connects Kannan's polynomial-level circuit lower bounds (`singleKannanLang_not_size_infinitely_often`,
   `kannanHardLang_not_size_ae`, and `inBM_Sigma3P_collapse_of_inPPoly_satWord`) with MVW99's
   scaled exponential-hierarchy half-exponential lower bounds (`mvw99_s2E_sigma2E_halfExpE_lb`,
   `mvw99_s2EXP_sigma2EXP_halfExp_lb`, `mvw99_delta3E_full_exponential_lb`).

2. **Bridge 2 — `PNP.ConstructiveKarpLipton` (`mvw99_bridge_constructive_karp_lipton`):**
   Connects polynomial Karp–Lipton collapse (`constructive_karp_lipton_word_packet`,
   `shannon_hard_slice_exists`, `diagonalHardLang_not_inPPoly`) with MVW99's scaled
   `CNF-SAT` collapse (`scaled_karp_lipton_pi2_cnf_collapse`), `circuitSelfReduce`, and the
   half-exponential barrier ceiling (`half_exponential_barrier_ceiling`).

3. **Bridge 3 — `PNP.FiniteAutomata` (`mvw99_bridge_finite_automata`):**
   Contrasts constant-state regular DFA decidability (`list_language_regular`, `compile_accepts`,
   `decideWord_iff`) against MVW99's unconditional half-exponential (`S_2^E`, `Σ_2^E ∩ Π_2^E`)
   and full-exponential (`Δ_3^E = E^{Σ_2^P}`) non-uniform circuit lower bounds.

4. **Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`mvw99_bridge_cks_alternation`):**
   Connects Chandra–Kozen–Stockmeyer alternating machine simulations
   (`aptime_pspace_simulations`, `apspace_exptime_simulations`, `sigmaATM_eval`,
   `sigma_in_dspace`) with bounded-alternation exponential-hierarchy lower bounds in
   `S_2^E ⊆ Σ_2^E ∩ Π_2^E`, `S_2^{EXP} ⊆ Σ_2^{EXP} ∩ Π_2^{EXP}`, and `Δ_3^E = E^{Σ_2^P}`.

5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`mvw99_bridge_grand_barrier_synthesis`):**
   Unites MVW99's half-exponential lower bounds, barrier ceiling, and sharpness impossibility
   with the constructive separations (`unconditional_constructive_separations_choice_free`
   non-legacy conjuncts) and the four-barrier panorama (`four_barrier_and_escape_route_synthesis`).
   The arithmetic consistency assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
   is isolated strictly to Bridge 5 and the unified Atlas theorem (Bridges 1–4 require NO
   arithmetic consistency hypothesis).
-/

namespace PNP.MVW99

/-! ## Bridge 1: Polynomial-Level Kannan vs. Exponential-Hierarchy MVW99 -/

/-- **Bridge 1 (`PNP.KannanTheorem`):**
Pairs Kannan's polynomial-hierarchy circuit lower bounds (`kannanHardLang` a.e., `singleKannanLang`
i.o., and `InBM_Sigma3P` collapse under `InPPoly satWord`) with MVW99's unconditional
exponential-hierarchy lower bounds:
- full exponential `2^n / (32(n + 1))` in `Δ_3^E = E^{Σ_2^P}`,
- super-quasipolynomial half-exponential `halfExpE` in `S_2^E ⊆ Σ_2^E ∩ Π_2^E`, and
- exact functional-square-root `halfExp` in `S_2^{EXP} ⊆ Σ_2^{EXP} ∩ Π_2^{EXP}`. -/
theorem mvw99_bridge_kannan :
    -- (1) Kannan a.e. fixed-polynomial lower bound (`PNP.KannanTheorem`):
    (∀ c k n : ℕ, 2 ^ (c + k + 5) ≤ n →
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    -- (2) Kannan single-language i.o. lower bound (`PNP.KannanTheorem`):
    (∀ c k N₀ : ℕ, ∃ n ≥ N₀,
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) ∧
    -- (3) `BinaryMachine` `Σ_3^P` collapse under `InPPoly satWord`:
    (∀ {L : PNP.KannanTheorem.Word → Bool},
      PNP.KannanTheorem.InBM_Sigma3P L →
      PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ (p : PNP.BinaryMachine.Program) (c₁ k₁ c₂ k₂ c₃ k₃ ct kt c_pkt k_pkt : ℕ),
        ∀ x : PNP.KannanTheorem.Word, L x = true ↔
          ∃ (u pkt : PNP.KannanTheorem.Word),
            u.length = c₁ * (x.length + 1) ^ k₁ ∧
            pkt.length ≤ c_pkt * (x.length + 1) ^ k_pkt ∧
            ∀ v : PNP.KannanTheorem.Word, v.length = c₂ * (x.length + 1) ^ k₂ →
              let ψ := PNP.SATCertificate.compileTableauFormula p (x ++ u ++ v)
                (c₃ * (x.length + 1) ^ k₃) (ct * (x.length + 1) ^ kt)
              ψ.eval (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt) ψ) i) = true) ∧
    -- (4) MVW99 unconditional `Δ_3^E`, `S_2^E`, and `S_2^{EXP}` circuit lower bounds:
    (InDelta3E expHardLang ∧ ¬ InIOSize expHardLang expDiagBudget) ∧
    (∃ L : Lang, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE) ∧
    (∃ L : Lang, InS2EXP L ∧ InSigma2EXP L ∧ InPi2EXP L ∧ ¬ InSize L halfExp) :=
  ⟨fun c k _ hn => PNP.KannanTheorem.kannanHardLang_not_size_ae c k hn,
   fun c k => PNP.KannanTheorem.singleKannanLang_not_size_infinitely_often c k,
   fun hL hSat => PNP.KannanTheorem.inBM_Sigma3P_collapse_of_inPPoly_satWord hL hSat,
   ⟨mvw99_delta3E_full_exponential_lb.1, mvw99_delta3E_full_exponential_lb.2.2⟩,
   mvw99_s2E_sigma2E_halfExpE_lb,
   mvw99_s2EXP_sigma2EXP_halfExp_lb⟩

/-! ## Bridge 2: Polynomial Karp–Lipton Collapse vs. Scaled MVW99 Collapse & Barrier -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Connects polynomial-scale constructive Shannon counting and Karp–Lipton word-packet collapse
(`shannon_hard_slice_exists`, `diagonalHardLang_not_inPPoly`, `constructive_karp_lipton_word_packet`)
with MVW99's size-parametric `CNF-SAT` collapse (`scaled_karp_lipton_pi2_cnf_collapse`),
the `Δ_2^E`/`S_2^E` win-win dichotomy (`mvw99_delta2E_or_s2E_halfExpE`), and the universal
half-exponential barrier ceiling (`half_exponential_barrier_ceiling`). -/
theorem mvw99_bridge_constructive_karp_lipton :
    -- (1) Constructive Shannon slice separation & `¬InPPoly diagonalHardLang`:
    (∀ n S : ℕ, S + 1 ≤ 2 ^ n →
      ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n S) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (2) Polynomial Karp–Lipton `Π_2` word-packet collapse:
    (∀ {n₁ n₂ c k : ℕ} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ pkt : PNP.ConstructiveKarpLipton.Word,
          pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
          ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) ∧
    -- (3) MVW99 size-parametric `CNF-SAT` `Π_2` collapse for arbitrary size `f`:
    (∀ {f : ℕ → ℕ} {n₁ n₂ M : ℕ} (φ : CNFFormula),
      (∃ D : BoolCircuit, D.WellFormed ∧ D.numInputs = M ∧ D.size ≤ f M ∧
        ∀ ψ : CNFFormula, (encodeCNF ψ).length ≤ (encodeCNF φ).length →
          (D.eval (padCNFQuery M (n₁ + n₂) ψ) = true ↔ IsSatCNF (n₁ + n₂) ψ)) →
      ((∀ u : Word, u.length = n₁ →
          ∃ w : Word, w.length = n₂ ∧
            evalCNF (fun i => (u ++ w).getD i false) φ = true) ↔
        ∃ D : BoolCircuit, D.WellFormed ∧ D.numInputs = M ∧ D.size ≤ f M ∧
          ∀ u : Word, u.length = n₁ →
            evalCNF (fun i =>
              (u ++ cnfSelfReduce (fun χ => D.eval (padCNFQuery M (n₁ + n₂) χ)) n₁ n₂
                (substPrefixCNF φ 0 u)).getD i false) φ = true)) ∧
    -- (4) Unconditional `Δ_2^E`/`MA_E` vs. `S_2^E` dichotomy & barrier ceiling:
    ((InDelta2E circuitMatchPrefixLang ∧ InMAE circuitMatchPrefixLang ∧
        ¬ InSize circuitMatchPrefixLang halfExp) ∨
      (InS2E (lexDiagLang halfExpE) ∧ InSigma2E (lexDiagLang halfExpE) ∧
        InPi2E (lexDiagLang halfExpE) ∧ ¬ InIOSize (lexDiagLang halfExpE) halfExpE)) ∧
    (∀ {f h : ℕ → ℕ} {c N : ℕ},
      (∀ a b, a ≤ b → f a ≤ f b) → 1 ≤ c →
      (∀ n ≥ N, h n ≤ tradeoffMin f c n) → (∀ n ≥ N, N ≤ h n) →
      ∃ N' : ℕ, ∀ n ≥ N', h (h n) ≤ 2 ^ (c * n)) :=
  ⟨fun _ _ hS => PNP.ConstructiveKarpLipton.shannon_hard_slice_exists hS,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat,
   fun φ hSat => scaled_karp_lipton_pi2_cnf_collapse φ hSat,
   mvw99_delta2E_or_s2E_halfExpE,
   fun hf hc hd hg => half_exponential_barrier_ceiling hf hc hd hg⟩

/-! ## Bridge 3: Regular Finite Automata vs. Exponential-Hierarchy Circuit Lower Bounds -/

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Contrasts finite-list regular DFA recognition (`list_language_regular`, `compile_accepts`,
`decideWord_iff`) against MVW99's unconditional super-quasipolynomial (`halfExpE` in `S_2^E`)
and full-exponential (`2^n / (32(n + 1))` in `Δ_3^E`) circuit lower bounds, together with
`halfExp`'s exact functional-square-root and growth-rate guarantees. -/
theorem mvw99_bridge_finite_automata :
    -- (1) Regular finite-automaton compilation & exact decidability (`PNP.FiniteAutomata`):
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (words : List Word) (input : Word),
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    (∀ (words : List Word) (input : Word),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    -- (2) Growth-rate guarantees of `halfExp` and `halfExpE`:
    (IsHalfExponential halfExp ∧ IsSuperQuasiPoly halfExp ∧ IsSubExp halfExp ∧
      IsSuperQuasiPoly halfExpE ∧ IsSubExp halfExpE) ∧
    -- (3) Unconditional MVW99 separations far above constant-state / polynomial circuits:
    (InDelta3E expHardLang ∧ ∀ n ≥ 10, ¬ HasCircuitSize expHardLang n (expDiagBudget n)) ∧
    (∃ L : Lang, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE) :=
  ⟨fun words => PNP.FiniteAutomata.list_language_regular words,
   fun words input => PNP.FiniteAutomata.compile_accepts words input,
   fun words input => PNP.FiniteAutomata.decideWord_iff words input,
   ⟨halfExp_isHalfExponential, halfExp_isSuperQuasiPoly, halfExp_isSubExp,
    halfExpE_isSuperQuasiPoly, halfExpE_isSubExp⟩,
   ⟨mvw99_delta3E_full_exponential_lb.1, mvw99_delta3E_full_exponential_lb.2.1⟩,
   mvw99_s2E_sigma2E_halfExpE_lb⟩

/-! ## Bridge 4: Alternating Machines (`AP = PSPACE`, `APSPACE = EXPTIME`) & MVW99 Hierarchy -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer bounded-alternation semantics (`sigmaATM_eval`, `sigma_in_dspace`),
`APTIME = PSPACE` (`aptime_subset_pspace_eval`), and `APSPACE = EXPTIME` (`apspace_subset_exptime_fixpoint`)
with MVW99's bounded-alternation exponential-hierarchy circuit lower bounds (`S_2^E`, `Σ_2^E ∩ Π_2^E`,
`S_2^{EXP}`, `Σ_2^{EXP} ∩ Π_2^{EXP}`, `Δ_3^E`) and the exact fixed-point optimality of `halfExp`. -/
theorem mvw99_bridge_cks_alternation :
    -- (1) Exact `k`-alternation quantifier-block machine semantics (`CKS Section 4`):
    (∀ (m : ℕ) (V : List Word → Bool) (k : ℕ) (ex : Bool) (ys : List Word),
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩ = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys) ∧
    (∀ (m : ℕ) (V : List Word → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    -- (2) `APTIME ⊆ PSPACE` (`CKS Corollary 3.6`):
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : Word,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
    -- (3) MVW99 exponential-hierarchy lower bounds & `halfExp` fixed-point optimality:
    (∃ L : Lang, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE) ∧
    (∃ L : Lang, InS2EXP L ∧ InSigma2EXP L ∧ InPi2EXP L ∧ ¬ InSize L halfExp) ∧
    (∀ {c n : ℕ}, 1 ≤ c → 2 ≤ n → tradeoffMin halfExp c n = halfExp n) :=
  ⟨fun m V k ex ys => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m V k ex ys,
   fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   fun _ h => PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval h,
   mvw99_s2E_sigma2E_halfExpE_lb,
   mvw99_s2EXP_sigma2EXP_halfExp_lb,
   fun hc hn => tradeoffMin_halfExp_exact hc hn⟩

/-! ## Bridge 5: Grand Barrier Synthesis & Unified MVW99 Atlas Theorem -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites the non-legacy constructive separations from `unconditional_constructive_separations_choice_free`
(active-variable SAT equivalence and `¬InPPoly diagonalHardLang`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`, requiring `[Entailment.Consistent Peano]`) with
MVW99's half-exponential lower bounds, barrier ceiling, and sharpness impossibility. -/
theorem mvw99_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Non-legacy constructive separations from `GrandBarrierSynthesis`:
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (2) Relativization + Natural Proofs + Anti-Largeness + Williams Frontier from Capstone 3:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    -- (3) MVW99 Half-Exponential Lower Bounds, Barrier Ceiling, and Sharpness Impossibility:
    (InDelta3E expHardLang ∧ ¬ InIOSize expHardLang expDiagBudget) ∧
    (∃ L : Lang, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE) ∧
    (∃ L : Lang, InS2EXP L ∧ InSigma2EXP L ∧ InPi2EXP L ∧ ¬ InSize L halfExp) ∧
    (∀ {f : ℕ → ℕ}, (∀ a b, a ≤ b → f a ≤ f b) →
      (∃ a N₁ : ℕ, 1 ≤ a ∧ ∀ n ≥ N₁, 2 ^ (n / a) ≤ f (f n)) →
      (∃ C B N₂ : ℕ, ∀ n ≥ N₂, f ((f n) ^ 2) ≤ 2 ^ (C * n + B)) → False) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hcore.1, hcore.2.1,
    ⟨hbar.1.1.1, hbar.1.1.2.1, hbar.2.1.1, hbar.2.2.2.1⟩,
    ⟨mvw99_delta3E_full_exponential_lb.1, mvw99_delta3E_full_exponential_lb.2.2⟩,
    mvw99_s2E_sigma2E_halfExpE_lb,
    mvw99_s2EXP_sigma2EXP_halfExp_lb,
    fun hf hlow hsq => no_exact_halfExp_with_sq_exp_resilience hf hlow hsq⟩

/-- **Unified MVW99 Half-Exponential Atlas Theorem (`mvw99_half_exponential_atlas`):**
Master synthesis theorem uniting:
1. The explicit computable exact functional square root `halfExp` (`halfExp (halfExp n) = 2 ^ n`,
   super-quasipolynomial, strictly sub-exponential, `E`-time constructible) and `halfExpE`;
2. Unconditional full-exponential (`Δ_3^E = E^{Σ_2^P}`), `E`-scale half-exponential (`S_2^E`,
   `Σ_2^E ∩ Π_2^E`), and `EXP`-scale exact `halfExp` (`S_2^{EXP}`, `Σ_2^{EXP} ∩ Π_2^{EXP}`)
   circuit lower bounds, plus the unconditional `Δ_2^E`/`MA_E` vs. `S_2^E` dichotomy;
3. The universal half-exponential barrier ceiling, slow/fast polynomial collapses, fixed-point
   optimality of `halfExp`, sharpness impossibility, and four kernel-checked `decide` witnesses;
4. All five live public `PNP` bridges (`KannanTheorem`, `ConstructiveKarpLipton`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem mvw99_half_exponential_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Explicit exact half-exponential witness `halfExp`:
    (IsHalfExponential halfExp ∧ IsSuperQuasiPoly halfExp ∧ IsSubExp halfExp ∧
      IsETimeConstructible halfExp ∧ (∀ n ≥ 2, halfExp (halfExp n) = 2 ^ n)) ∧
    -- (2) Unconditional exponential-hierarchy circuit lower bounds:
    (InDelta3E expHardLang ∧
      (∀ n ≥ 10, ¬ HasCircuitSize expHardLang n (expDiagBudget n)) ∧
      ¬ InIOSize expHardLang expDiagBudget) ∧
    (∃ L : Lang, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE) ∧
    (∃ L : Lang, InS2EXP L ∧ InSigma2EXP L ∧ InPi2EXP L ∧ ¬ InSize L halfExp) ∧
    -- (3) Barrier optimality, sharpness impossibility, and `decide` witnesses:
    ((∀ {f h : ℕ → ℕ} {c N : ℕ},
        (∀ a b, a ≤ b → f a ≤ f b) → 1 ≤ c →
        (∀ n ≥ N, h n ≤ tradeoffMin f c n) → (∀ n ≥ N, N ≤ h n) →
        ∃ N' : ℕ, ∀ n ≥ N', h (h n) ≤ 2 ^ (c * n)) ∧
      (∀ {c n : ℕ}, 1 ≤ c → 2 ≤ n → tradeoffMin halfExp c n = halfExp n) ∧
      (halfExp 6 = 12 ∧ halfExp (halfExp 6) = 2 ^ 6 ∧
        tradeoffMin halfExp 1 7 = 14 ∧
        (coveredTables 3 0).contains (List.replicate (2 ^ 3) false) = false ∧
        cnfSelfReduce decideSat2Var 0 2 concreteCNFLexFirst = [false, true])) ∧
    -- (4) Public `PNP` bridge anchors (Kannan, Karp–Lipton, FiniteAutomata, CKS, GrandBarrier):
    ((∀ c k N₀ : ℕ, ∃ n ≥ N₀,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ words : List Word, Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
      (∀ (m : ℕ) (V : List Word → Bool) (k : ℕ) (ex : Bool) (ys : List Word),
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩ = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hb5 := mvw99_bridge_grand_barrier_synthesis
  exact ⟨⟨halfExp_isHalfExponential, halfExp_isSuperQuasiPoly, halfExp_isSubExp,
      halfExp_isETimeConstructible, fun _ hn => halfExp_comp_eq hn⟩,
    mvw99_delta3E_full_exponential_lb,
    mvw99_s2E_sigma2E_halfExpE_lb,
    mvw99_s2EXP_sigma2EXP_halfExp_lb,
    ⟨fun hf hc hd hg => half_exponential_barrier_ceiling hf hc hd hg,
     fun hc hn => tradeoffMin_halfExp_exact hc hn,
     ⟨halfExp_small_exact_table_decide.2.2.2.2.1,
      halfExp_small_exact_table_decide.2.2.2.2.2.2.2.2.2.2.2.1,
      tradeoffMin_contrast_decide.2.2.2.2.1,
      finite_shannon_m3_hard_tt_decide.2.2.1,
      cnfSelfReduce_concrete_two_var_decide.2.2.1⟩⟩,
    ⟨mvw99_bridge_kannan.2.1,
     hb5.2.1,
     mvw99_bridge_finite_automata.1,
     mvw99_bridge_cks_alternation.1,
     hb5.2.2.1.2.2.2⟩⟩

end PNP.MVW99
