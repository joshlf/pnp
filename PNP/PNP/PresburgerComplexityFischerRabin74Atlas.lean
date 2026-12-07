/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR74PresburgerFormulaCore
import PNP.FR74ShortMultiplicationCore
import PNP.FR74SuperExpLowerBoundTheorem
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.ConsFreeFirstOrderPTimeEquiv
import PNP.GrandBarrierSynthesis

/-!
# Fischer–Rabin (1974) Presburger Complexity Atlas

This atlas synthesizes the complete Lean 4 formalization of Theorem 1 of Michael J. Fischer and
Michael O. Rabin, *"Super-Exponential Complexity of Presburger Arithmetic"*, *Complexity of
Computation* (SIAM–AMS Proceedings, Vol. 7, ed. Richard M. Karp), pp. 27–41 (1974), reprinted
in *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Texts and Monographs in
Symbolic Computation, Springer Vienna, pp. 122–135 (1998), `doi:10.1007/978-3-7091-9459-1_5`,
and connects it to five companion complexity-theoretic and logical pillars of the repository:

1. **Peano Proof Checking vs. Presburger Arithmetic (`PNP.ComputablePeanoProof`):**
   Contrasts the primitive-recursive proof checker for first-order `Peano` arithmetic (`Th(ℕ, +, ×)`)
   with the super-exponential `2^{2^{c n}}` lower bound for `Th(ℕ, +)` and the non-definability of
   unbounded squaring `{n² | n : ℕ}` in Presburger arithmetic.
2. **Alternation and Space Hierarchies (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Places `PresburgerLang ∉ NTIME(2^{2^{c n}})` alongside the Chandra–Kozen–Stockmeyer
   alternating-space / exponential-time simulation (`APSPACE = EXPTIME`) and `Σ_k` depth-bounded
   evaluation, highlighting why Presburger's unbounded quantifier alternation exceeds `PSPACE`.
3. **Sub-Quadratic `SAT` Time-Space vs. Super-Exponential `Th(ℕ, +)` (`PNP.SATTimeSpaceTradeoff`):**
   Contrasts Fortnow–Van Melkebeek indirect diagonalization (`c² < 2` time-space lower bounds for
   `SAT` and the `c ≥ 2` indirect-diagonalization ceiling) with direct succinct-arithmetization
   diagonalization for `Th(ℕ, +)`, which breaks every `2^{2^{c n}}` nondeterministic time bound
   with no space restriction.
4. **Polynomial-Time First-Order Programs vs. Quantified Presburger (`PNP.ConsFreeFirstOrderPTimeEquiv`):**
   Contrasts `CONS`-free first-order programs characterizing deterministic `P` and linear-time
   quantifier-free Presburger evaluation (`evalQFBool_decides_closed_qf`) against full quantified
   `Th(ℕ, +)` (`¬ InDTIME (2^{2^{n / fr74Denom}}) PresburgerLang`).
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   Integrates the unconditional Fischer–Rabin lower bound into the repository's choice-free
   constructive separation landscape while recording honest scope boundaries.

## Honest Scope Notes

- All lower bounds, bounded-multiplication formulas, prime-indexed CRT computation encodings,
  two-tape machine transducers, and diagonalization arguments in the four-module chain are proved
  without extra axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`)
  and without uninstantiated bridge hypotheses.
- Quantifier-free closed Presburger evaluation is mechanized via `evalQFBool_decides_closed_qf`.
  Full quantified upper bounds for `Th(ℕ, +)` — Oppen's `2^{2^{2^{O(n)}}}` deterministic quantifier
  elimination and Berman's `2^{2^{O(n)}}` alternating-time upper bound — are not formalized here
  and remain natural future companion work.
-/

namespace PNP.FR74PresburgerAtlas

open PNP.FR74Presburger
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-- Bridge 1: Primitive-recursive `Peano` proof checking (`Th(ℕ, +, ×)`) contrasted with
Presburger arithmetic (`Th(ℕ, +)`), where bounded multiplication up to `2^{2^k}` is definable in
linear formula size `O(k)`, unbounded squaring `{n²}` is non-semilinear, and deciding `Th(ℕ, +)`
lies outside `NTIME(2^{2^{n / fr74Denom}})`. -/
def PeanoVsPresburgerBridge : Prop :=
  PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
  PrimrecRel (Proof (V := Nat) Peano) ∧
  ¬ IsSemilinear squareSet ∧
  (∀ k : Nat, (∀ ρ, evalForm (multForm k) ρ ↔
      ρ 0 < pow22 k ∧ ρ 1 < pow22 k ∧ ρ 2 = ρ 0 * ρ 1) ∧
    formSize (multForm k) ≤ powMultStepDelta * k + 200) ∧
  ¬ InNTIME (fun n => 2 ^ (2 ^ (n / fr74Denom))) PresburgerLang

/-- Proof of Bridge 1 connecting `PNP.ComputablePeanoProof` and Fischer–Rabin (1974). -/
theorem peano_vs_presburger_bridge : PeanoVsPresburgerBridge := by
  refine ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    squares_not_semilinear,
    (unbounded_mult_vs_bounded_mult_contrast).2,
    presburger_not_in_NTIME_superexp⟩

/-- Bridge 2: Alternation/space context from `PNP.CKSAPTimeEqPSPACETheorem` (`APSPACE`/`EXPTIME`
simulations and bounded-alternation `Σ_k` DSPACE evaluation) paired with Fischer–Rabin's
unconditional `2^{2^{c n}}` nondeterministic lower bound for full quantified Presburger arithmetic. -/
def AlternationSpacePresburgerBridge : Prop :=
  (∀ m V k ex,
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
    ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
      q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
  (0 : ℚ) < fr74Const ∧
  (∀ D : FR74Machine, DecidesLang D PresburgerLang → ∀ N₀ : Nat,
    ∃ φ : PreForm, IsClosed φ ∧ PresburgerTruth φ ∧
      N₀ ≤ formSize φ ∧ N₀ ≤ (encodeForm φ).length ∧
      ¬ AcceptsInTime D (encodeForm φ)
          (2 ^ (2 ^ Nat.floor (fr74Const * ((encodeForm φ).length : ℚ)))))

/-- Proof of Bridge 2 connecting `PNP.CKSAPTimeEqPSPACETheorem` and Fischer–Rabin (1974). -/
theorem alternation_space_presburger_bridge : AlternationSpacePresburgerBridge :=
  ⟨fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
    fr74Const_pos,
    fischer_rabin_1974_infinitely_often⟩

/-- Bridge 3: Contrast between indirect-diagonalization `SAT` time-space bounds and ceilings in
`PNP.SATTimeSpaceTradeoff` and direct succinct-arithmetization diagonalization for `Th(ℕ, +)`,
which rules out every `NTIME(2^{2^{n / fr74Denom}})` decider with no space restriction. -/
def DirectVsIndirectDiagBridge : Prop :=
  (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
    sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
  (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
    (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
    (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
    ¬ (D ^ 2 * c * (c + ε) < 2) ∧
    ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
    ¬ (c ^ 2 < c + 1)) ∧
  ¬ InNTIME (fun n => 2 ^ (2 ^ (n / fr74Denom))) PresburgerLang ∧
  ¬ InDTIME (fun n => 2 ^ (2 ^ (n / fr74Denom))) PresburgerLang

/-- Proof of Bridge 3 connecting `PNP.SATTimeSpaceTradeoff` and Fischer–Rabin (1974). -/
theorem direct_vs_indirect_diag_bridge : DirectVsIndirectDiagBridge :=
  ⟨fun {_Lang} sys hD1 {_c} hc hsat hc2 =>
      PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD1 hc hsat hc2,
    PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
    presburger_not_in_NTIME_superexp,
    presburger_not_in_DTIME_superexp⟩

/-- Bridge 4: Contrast between polynomial-time first-order characterizations
(`PNP.ConsFreePrograms.consFreeFO_iff_inBM_P`), linear-time quantifier-free Presburger evaluation
(`evalQFBool_decides_closed_qf`), and the doubly-exponential lower bound for full quantified
Presburger arithmetic (`presburger_not_in_DTIME_superexp`). -/
def FirstOrderPTimeVsPresburgerBridge : Prop :=
  (∀ L, PNP.ConsFreePrograms.InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L) ∧
  (∀ φ : PreForm, IsQuantifierFree φ → IsClosed φ → ∀ ρ : Nat → Nat,
    evalQFBool φ ρ = true ↔ PresburgerTruth φ) ∧
  ¬ InDTIME (fun n => 2 ^ (2 ^ (n / fr74Denom))) PresburgerLang

/-- Proof of Bridge 4 connecting `PNP.ConsFreeFirstOrderPTimeEquiv` and Fischer–Rabin (1974). -/
theorem first_order_ptime_vs_presburger_bridge : FirstOrderPTimeVsPresburgerBridge :=
  ⟨PNP.ConsFreePrograms.consFreeFO_iff_inBM_P,
    evalQFBool_decides_closed_qf,
    presburger_not_in_DTIME_superexp⟩

/-- Bridge 5: Concrete verified bounded-multiplication witnesses (`multForm 0`, `1`, `2`),
succinct linear-size computation encoding (`encodeAccept`), and alignment with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
def GrandBarrierPresburgerBridge : Prop :=
  (evalForm (multForm 0) (fun i => match i with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) ∧
    formSize (multForm 0) ≤ 250) ∧
  (evalForm (multForm 1) (fun i => match i with | 0 => 2 | 1 => 3 | 2 => 6 | _ => 0) ∧
    formSize (multForm 1) ≤ 800) ∧
  (evalForm (multForm 2) (fun i => match i with | 0 => 3 | 1 => 5 | 2 => 15 | _ => 0) ∧
    formSize (multForm 2) ≤ 1400) ∧
  (∀ M x k, IsClosed (encodeAccept M x k) ∧
    (PresburgerTruth (encodeAccept M x k) ↔ AcceptsInTime M x (pow22 k)) ∧
    formSize (encodeAccept M x k) ≤
      fr74SizeCoeff * (machineTokens M + x.length + k) + 120000) ∧
  ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang

/-- Proof of Bridge 5 connecting `PNP.GrandBarrierSynthesis` and Fischer–Rabin (1974). -/
theorem grand_barrier_presburger_bridge : GrandBarrierPresburgerBridge :=
  ⟨witness_multForm_0,
    witness_multForm_1,
    witness_multForm_2,
    fun M x k => ⟨encodeAccept_closed M x k,
      presburgerTruth_encodeAccept_iff M x k,
      formSize_encodeAccept_le M x k⟩,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- Unified Fischer–Rabin (1974) Presburger arithmetic complexity atlas packaging all five
repository bridges, concrete bounded-multiplication witnesses, succinct computation reduction,
quantifier-free decidability contrast, and unconditional `NTIME`/`DTIME(2^{2^{c n}})` lower bounds. -/
def PresburgerComplexityFischerRabin74Atlas : Prop :=
  PeanoVsPresburgerBridge ∧
  AlternationSpacePresburgerBridge ∧
  DirectVsIndirectDiagBridge ∧
  FirstOrderPTimeVsPresburgerBridge ∧
  GrandBarrierPresburgerBridge

/-- Master atlas theorem witnessing `PresburgerComplexityFischerRabin74Atlas`. -/
theorem presburger_complexity_fischer_rabin_74_atlas :
    PresburgerComplexityFischerRabin74Atlas :=
  ⟨peano_vs_presburger_bridge,
    alternation_space_presburger_bridge,
    direct_vs_indirect_diag_bridge,
    first_order_ptime_vs_presburger_bridge,
    grand_barrier_presburger_bridge⟩

end PNP.FR74PresburgerAtlas
