/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Berman80AlternatingComplexityTheorem
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.AlternationCKS81Atlas
import PNP.ConsFreeFirstOrderPTimeEquiv
import PNP.GrandBarrierSynthesis

/-!
# Presburger Arithmetic Alternating Complexity Upper Bound (Berman 1980): Atlas

This capstone assembles the formalization of Leonard Berman, *The complexity of logical theories*
(Theoretical Computer Science 11(1):71–77, 1980, `doi:10.1016/0304-3975(80)90037-7`), developed
in `PNP.Berman80LinearFormulaCore`, `PNP.Berman80SmallWitnessElimCore`, and
`PNP.Berman80AlternatingComplexityTheorem`, and bridges it to five published modules of this
repository:

1. **Decidable `Th(ℕ, +)` vs. Peano proof verification (`PNP.ComputablePeanoProof`):**
   Pairs our sound and complete computable decision procedures `decidePresburger` and
   `decideNatPresburger` for first-order additive arithmetic `(ℤ, +, <, ∣)` and `(ℕ, +, <, =)`
   with the repository's primitive-recursive proof checker `checkProofPeanoNat` /
   `primrecPred_proof_peano` for full Peano arithmetic `Peano` (`Th(ℕ, +, ×)`).
2. **CKS Alternation and Path-Replay Space (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Connects Berman's bit-by-bit alternating Presburger evaluator `presburgerATM` and its
   path-replay deterministic space bound `DSPACE(2^{2^{O(n)}})` (`berman80_presburger_in_2expspace`)
   with Chandra–Kozen–Stockmeyer's bounded-alternation quantifier-block machine `sigmaATM` /
   `sigma_in_dspace` (`Σ_k ⊆ APTIME ⊆ PSPACE`) and `APTIME = PSPACE` (`aptime_subset_pspace_eval`).
3. **CKS Duality and Alternation Landscape (`PNP.AlternationCKS81Atlas`):**
   Shows directly via `ATM.eval_dual` that `presburgerATM` is closed under negation at identical
   alternating depth and alternation count (`presburger_neg_in_sta`), pairing `cks81_atlas` and
   `cks81_identities` with Berman's `STA(*, 2^{2^{O(n)}}, n)` upper bound.
4. **First-Order Complexity Spectrum (`PNP.ConsFreeFirstOrderPTimeEquiv`):**
   Places first-order Presburger arithmetic (`STA(*, 2^{2^{O(n)}}, n)`, collapsing to polynomial
   alternating time for fixed quantifier count `k`) alongside Jones's characterization of
   deterministic polynomial time by first-order `CONS`-free programs (`consFreeFO_iff_inBM_P`).
5. **Grand Synthesis (`PNP.GrandBarrierSynthesis`):**
   Bundles Berman's full decidability, small-witness equivalence, `STA(*, 2^{2^{O(n)}}, n)`,
   `DSPACE(2^{2^{O(n)}})`, `DTIME(2^{2^{2^{O(n)}}})`, fixed-`k` polynomial collapse, and
   kernel-checked witnesses alongside the repository's constructive separations and barrier
   syntheses (`presburger_berman80_atlas`).

## Scope Caveats

* **Upper-bound scope:** This chain formalizes the *upper-bound* direction of Berman (1980) —
  full decidability via Cooper (1972) quantifier elimination, the Ferrante–Rackoff (1975) /
  Berman (1980) small-witness bound, `Th(ℤ, +), Th(ℕ, +) ∈ STA(*, 2^{2^{O(n)}}, n)`,
  `DSPACE(2^{2^{O(n)}})`, `DTIME(2^{2^{2^{O(n)}}})` (matching Oppen 1978), and fixed-quantifier
  polynomial alternating depth. The matching `2^{2^{Ω(n)}}` Fischer–Rabin (1974) / Berman (1980)
  hardness lower bound is not formalized in this chain.
* **Machine-model scope:** `InSTA_Pres` and `InSTA_NatPres` are stated over binary-branching
  configuration-graph alternating machines (`PNP.CKSAlternatingTMCore.ATM`) with explicit depth
  and path-alternation accounting, and deterministic space/time corollaries are stated via
  `PNP.CKSAlternatingTimeVsSpaceCore.dfsEval` and `evalSteps`. Compiling `presburgerATM` into a
  concrete multi-tape `TapeATM` transition table with constant-factor overhead is left as the
  standard unformalized compilation step, matching the convention of `PNP.AlternationCKS81Atlas`.
* **Open separations:** No open complexity separations (such as `P ≠ PSPACE` or `P ≠ NP`) are
  claimed or assumed.
-/

namespace PNP.PresburgerUpperBoundBerman80Atlas

open PNP.Berman80LinearFormulaCore
open PNP.Berman80SmallWitnessElimCore
open PNP.Berman80AlternatingComplexityTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem (APTIME APSPACE)

/-! ## Section 1: Bridge to `PNP.ComputablePeanoProof` (`Th(ℕ, +)` vs. `Peano`) -/

/-- **Additive Decidability vs. Peano Proof Checking:**
First-order additive arithmetic `Th(ℕ, +)` (`NatPresForm`) and `Th(ℤ, +)` (`PresForm`) are
completely decided by computable Boolean functions (`decideNatPresburger`, `decidePresburger`),
whereas for full Peano arithmetic `Peano` (`Th(ℕ, +, ×)`) the repository provides a primitive-
recursive proof recognizer (`checkProofPeanoNat`, `primrecPred_proof_peano`). -/
theorem additive_decidability_vs_peano_proof_check :
    (∀ φ : NatPresForm, decideNatPresburger φ = true ↔ φ.eval (fun _ => 0)) ∧
    (∀ φ : PresForm, decidePresburger φ = true ↔ φ.eval (fun _ => 0)) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨decideNatPresburger_iff_evalNatPres,
   decidePresburger_iff_evalPres,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 2: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Path-Replay Space Bridge (`berman80_cks_space_bridge`):**
Places Berman's doubly-exponential alternating-time / path-replay space upper bound for
Presburger arithmetic alongside CKS's bounded-alternation quantifier-block space theorem
(`sigma_in_dspace`) and the `APTIME ⊆ PSPACE` path-replay simulation. -/
theorem berman80_cks_space_bridge :
    (∀ φ : PresForm,
      let M := presburgerATM (toPrenexClosed φ).matrix
      let root : PresCfg := ⟨presSchedule φ, fun _ => 0, none, []⟩
      let D := schedDepth (presSchedule φ)
      D ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4)) ∧
      (dfsEval M root D [] = true ↔ φ.eval (fun _ => 0)) ∧
      (∀ t' q, Calls M root D [] t' q → q.length ≤ D ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] =
          true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩
          (k * (m + 1)) [] t' q → q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) :=
  ⟨berman80_presburger_in_2expspace,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   fun _ h => PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval h⟩

/-! ## Section 3: Bridge to `PNP.AlternationCKS81Atlas` (Duality & Alternation Hierarchy) -/

/-- Dualizing an `ATM` preserves active mode-alternation counts along every indexed path. -/
theorem traceAlts_dual {C : Type} (M : ATM C) :
    ∀ (path : List ℕ) (c : C), traceAlts M.dual c path = traceAlts M c path
  | [], _ => rfl
  | i :: is, c => by
    simp only [traceAlts, ATM.dual]
    split
    · rfl
    · rename_i d _
      have hne : (M.mode c).dual ≠ (M.mode d).dual ↔ M.mode c ≠ M.mode d := by
        constructor
        · intro h heq; exact h (congrArg Mode.dual heq)
        · intro h heq
          have h2 := congrArg Mode.dual heq
          simp only [Mode.dual_dual] at h2
          exact h h2
      have hih : traceAlts { mode := fun c => (M.mode c).dual, next := M.next } d is =
          traceAlts M d is := traceAlts_dual M is d
      simp only [Mode.isActive_dual, hne, hih]

/-- **Complement Closure of Presburger Alternating Evaluation (`presburger_dual_complement`):**
By CKS duality (`ATM.eval_dual`), dualizing `presburgerATM` decides the negation `¬φ` of every
Presburger sentence `φ` at the exact same alternating depth `≤ 2 ^ (2 ^ (4 * φ.bitSize + 4))`
and exact same alternation count `≤ φ.bitSize`. -/
theorem presburger_dual_complement (φ : PresForm) :
    let M := (presburgerATM (toPrenexClosed φ).matrix).dual
    let root : PresCfg := ⟨presSchedule φ, fun _ => 0, none, []⟩
    let D := schedDepth (presSchedule φ)
    D ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4)) ∧
    (∀ path : List ℕ, traceAlts M root path ≤ φ.bitSize) ∧
    (M.eval D root = true ↔ ¬φ.eval (fun _ => 0)) := by
  refine ⟨schedDepth_presSchedule_le φ, ?_, ?_⟩
  · intro path
    rw [traceAlts_dual]
    have h1 := presburgerATM_traceAlts_le (toPrenexClosed φ).matrix path
      ⟨presSchedule φ, fun _ => 0, none, []⟩
    have h2 : cfgRemAlts ⟨presSchedule φ, fun _ => 0, none, []⟩ ≤ (presSchedule φ).length := by
      have hle := PrenexForm.altCount_le_length ((presSchedule φ).map Prod.fst)
      simpa [cfgRemAlts, List.length_map] using hle
    have hlen : (presSchedule φ).length = φ.qCount := by
      suffices ∀ (stepW idx : ℕ) (qs : List Quant),
          (mkWidthSchedule stepW idx qs).length = qs.length by
        rw [presSchedule, this, (toPrenexClosed_spec φ).1]
      intro stepW idx qs
      induction qs generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [mkWidthSchedule, ih]
    exact Nat.le_trans h1 (Nat.le_trans h2 (hlen ▸ φ.qCount_le_bitSize))
  · rw [presburgerATM_dual, Bool.not_eq_true']
    have hiff := presburgerATM_presForm_iff φ
    cases hval : (presburgerATM (toPrenexClosed φ).matrix).eval
        (schedDepth (presSchedule φ)) ⟨presSchedule φ, fun _ => 0, none, []⟩ <;>
      simp [hval] at hiff ⊢
    · exact hiff
    · exact hiff

/-- **CKS Alternation Atlas Bridge:**
Combines Berman's `STA(*, 2^{2^{O(n)}}, n)` upper bound and dual complement closure with the
repository's CKS (1981) duality and class-identity theorems (`cks81_atlas`, `cks81_identities`). -/
theorem berman80_cks81_alternation_bridge :
    InSTA_Pres (fun n => 2 ^ (2 ^ (4 * n + 4))) (fun n => n) ∧
    InSTA_NatPres (fun n => 2 ^ (2 ^ (64 * n + 4))) (fun n => n) ∧
    (∀ (C : Type) (M : ATM C) (t : ℕ) (c : C), M.HaltsIn t c → M.dual.eval t c = !M.eval t c) ∧
    (∀ L, APTIME L → APTIME (fun x => !L x)) ∧
    (∀ L, APSPACE L → APSPACE (fun x => !L x)) :=
  ⟨berman80_presburger_in_sta_2exp_lin.1,
   berman80_presburger_in_sta_2exp_lin.2,
   PNP.AlternationCKS81Atlas.cks81_atlas.1,
   PNP.AlternationCKS81Atlas.cks81_identities.2.2.2.1,
   PNP.AlternationCKS81Atlas.cks81_identities.2.2.2.2.2⟩

/-! ## Section 4: Bridge to `PNP.ConsFreeFirstOrderPTimeEquiv` -/

/-- **First-Order Complexity Spectrum Bridge:**
Pairs Jones's exact characterization of deterministic polynomial time by first-order `CONS`-free
programs (`CF₁ = P`, `consFreeFO_iff_inBM_P`) with Berman's doubly-exponential alternating-time
upper bound for full first-order Presburger arithmetic and its polynomial-depth collapse for any
fixed quantifier count `k`. -/
theorem first_order_complexity_spectrum_bridge :
    (∀ L : PNP.ConsFreePrograms.Word → Bool,
      PNP.ConsFreePrograms.InConsFreeFO L ↔ PNP.ClockedAlternationCore.InBM_P L) ∧
    InSTA_Pres (fun n => 2 ^ (2 ^ (4 * n + 4))) (fun n => n) ∧
    (∀ (k : ℕ) (φ : PresForm), φ.qCount ≤ k →
      schedDepth (presSchedule φ) ≤
        k * (k * (φ.bitSize + 3 + φ.bitSize * (128 * φ.bitSize) ^ (2 ^ k)) + 2)) :=
  ⟨PNP.ConsFreePrograms.consFreeFO_iff_inBM_P,
   berman80_presburger_in_sta_2exp_lin.1,
   fun k φ hk => (berman80_fixed_quantifiers_poly_depth k φ hk).1⟩

/-! ## Section 5: Unified Berman (1980) Presburger Atlas & Grand Barrier Synthesis -/

/-- **Unified Berman (1980) Presburger Upper-Bound Atlas (`presburger_berman80_atlas`):**
Bundles the complete formalization of Berman's (1980) upper bound for Presburger arithmetic
together with its five live repository bridges:
1. Full computable decidability of `Th(ℤ, +)` and `Th(ℕ, +)`;
2. Berman's alternating complexity upper bound `STA(*, 2^{2^{O(n)}}, n)` for both `Th(ℤ, +)` and
   `Th(ℕ, +)`;
3. Ferrante–Rackoff / Berman deterministic space `DSPACE(2^{2^{O(n)}})` via CKS path replay;
4. Oppen deterministic time `DTIME(2^{2^{2^{O(n)}}})` via game-tree evaluation size;
5. Fixed-quantifier polynomial alternating-depth collapse;
6. Kernel-checked concrete witnesses (Frobenius `(3, 5)` coin theorem, `z = 7` sharpness, integer
   parity, `2x = 3` refutation, and `∀∃` vs. `∃∀` separation);
7. Cross-repository bridges to `ComputablePeanoProof`, `AlternationCKS81Atlas`,
   `ConsFreeFirstOrderPTimeEquiv`, and `GrandBarrierSynthesis`. -/
theorem presburger_berman80_atlas :
    -- (1) Full computable decidability of `Th(ℤ, +)` and `Th(ℕ, +)`:
    ((∀ φ : PresForm, decidePresburger φ = true ↔ φ.eval (fun _ => 0)) ∧
     (∀ φ : NatPresForm, decideNatPresburger φ = true ↔ φ.eval (fun _ => 0))) ∧
    -- (2) Berman's `STA(*, 2^{2^{O(n)}}, n)` alternating upper bound:
    (InSTA_Pres (fun n => 2 ^ (2 ^ (4 * n + 4))) (fun n => n) ∧
     InSTA_NatPres (fun n => 2 ^ (2 ^ (64 * n + 4))) (fun n => n)) ∧
    -- (3) Deterministic `DSPACE(2^{2^{O(n)}})` path-replay corollary & `DTIME(2^{2^{2^{O(n)}}})`:
    ((∀ φ : PresForm,
        let M := presburgerATM (toPrenexClosed φ).matrix
        let root : PresCfg := ⟨presSchedule φ, fun _ => 0, none, []⟩
        let D := schedDepth (presSchedule φ)
        D ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4)) ∧
        (dfsEval M root D [] = true ↔ φ.eval (fun _ => 0)) ∧
        (∀ t' q, Calls M root D [] t' q → q.length ≤ D ∧ ∀ i ∈ q, i < 2)) ∧
     (∀ φ : PresForm,
        evalSteps (presburgerATM (toPrenexClosed φ).matrix)
          (schedDepth (presSchedule φ)) ⟨presSchedule φ, fun _ => 0, none, []⟩ ≤
          2 ^ (2 ^ (2 ^ (4 * φ.bitSize + 4)) + 1))) ∧
    -- (4) Fixed-quantifier polynomial alternating depth:
    (∀ (k : ℕ) (φ : PresForm), φ.qCount ≤ k →
      schedDepth (presSchedule φ) ≤
        k * (k * (φ.bitSize + 3 + φ.bitSize * (128 * φ.bitSize) ^ (2 ^ k)) + 2) ∧
      (∀ path : List ℕ,
        traceAlts (presburgerATM (toPrenexClosed φ).matrix)
          ⟨presSchedule φ, fun _ => 0, none, []⟩ path ≤ k)) ∧
    -- (5) Kernel-checked witnesses (Frobenius `(3, 5)`, sharpness at `7`, parity, `2x = 3`, order):
    ((∀ z : ℕ, 8 ≤ z → ∃ a b : ℕ, 3 * a + 5 * b = z) ∧
     (¬∃ a b : ℕ, 3 * a + 5 * b = 7) ∧
     decidePresburger parityForm = true ∧
     decidePresburger twoXEqThreeForm = false ∧
     decidePresburger altOrderTrueForm = true ∧
     decidePresburger altOrderFalseForm = false) ∧
    -- (6) Bridges to Peano proof recognition, CKS81, `CF₁ = P`, and GrandBarrierSynthesis:
    (PrimrecPred (fun p : Nat × Nat =>
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
     (∀ L : PNP.ConsFreePrograms.Word → Bool,
        PNP.ConsFreePrograms.InConsFreeFO L ↔ PNP.ClockedAlternationCore.InBM_P L) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨berman80_presburger_decidable_full,
   berman80_presburger_in_sta_2exp_lin,
   ⟨berman80_presburger_in_2expspace, berman80_presburger_in_3exptime⟩,
   berman80_fixed_quantifiers_poly_depth,
   ⟨frobenius35_verified, frobenius7_unrepresentable, decide_parityForm,
    decide_twoXEqThreeForm, decide_altOrder_separation.1, decide_altOrder_separation.2⟩,
   ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ConsFreePrograms.consFreeFO_iff_inBM_P,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Grand Synthesis Companion (`presburger_berman80_grand_synthesis`):**
Connects Berman's Presburger upper bound directly with the four-barrier synthesis of
`PNP.GrandBarrierSynthesis` under `Entailment.Consistent Peano`. -/
theorem presburger_berman80_grand_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    InSTA_Pres (fun n => 2 ^ (2 ^ (4 * n + 4))) (fun n => n) ∧
    InSTA_NatPres (fun n => 2 ^ (2 ^ (64 * n + 4))) (fun n => n) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1) :=
  ⟨berman80_presburger_in_sta_2exp_lin.1,
   berman80_presburger_in_sta_2exp_lin.2,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1⟩⟩

end PNP.PresburgerUpperBoundBerman80Atlas
