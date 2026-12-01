/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFSemanticHardFamilies
import PNP.QBFFregeGenuineTransfer

/-!
# Grand Atlas of Semantic Cost–Capacity vs. Circuit-Complexity QBF Lower Bounds (`PNP.QBFSemanticLowerBoundGrandAtlas`)

This module synthesizes the two orthogonal QBF proof-complexity lower-bound paradigms in a single
unified Lean 4 atlas:

1. **Purely Semantic Cost–Capacity Paradigm** — Olaf Beyersdorff, Joshua Blinkhorn, and Luke Hinde
   (*STACS 2018* / *Log. Methods Comput. Sci. (LMCS)* 15(1):13, 2019,
   DOI `10.23638/LMCS-15(1:13)2019`) and Beyersdorff, Blinkhorn, and Meena Mahajan
   (*STACS 2019* / *TOCT*):
   - Arbitrary-alternation semantic cost `qbfCost Φ` and total cost `qbfTotalCost Φ`
     (`PNP.QBFCostAndCapacityCore`).
   - Unconditional capacity lower bounds across `Q-Res`, `QU-Res`, `∀Exp+Res`, `Tree-∀Exp+Res`,
     `Π_2` `IR-calc`, and star-width-bounded `Σ_3` `LD-Q-Res` (`PNP.QBFCapacityQResLowerBounds`).
   - Concrete hard families (`equalityQBF`, `twinEqualityQBF`, `completionQBF`, `parityGadgetQBF`)
     and explicit polynomial refutations in `LD-Q-Res`, `IR(M)-calc`, and depth-`2`
     `AC⁰-Frege + ∀-red` (`PNP.QBFSemanticHardFamilies`).
   - Purely semantic strict domination `Q-Res ⊊_p AC⁰-Frege + ∀-red` and
     `QU-Res ⊊_p AC⁰-Frege + ∀-red` (`quRes_strictly_p_dominated_by_qAC0Frege_semantic`),
     established with zero Boolean circuit lower bounds.
2. **Circuit-Complexity Strategy-Extraction Paradigm** — Beyersdorff, Chew, and Janota
   (*STACS 2015* / *SAT 2015* / *ACM Trans. Comput. Theory (TOCT)* 11(4):26, 2019,
   DOI `10.1145/3352155`) and Beyersdorff, Bonacina, Chew, and Pich (*ITCS 2016* /
   *J. ACM* 67(2):9, 2020):
   - Complete 6-system resolution–expansion lattice (`PNP.QBFLatticeCompleteSeparations`).
   - Genuine QBF Frege hierarchy `Q-Res ≤_p QU-Res ⊊_p AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red ≤_p
     Frege + ∀-red ≤_p EF + ∀-red` and BBCP circuit-vs-propositional transfer
     (`PNP.QBFFregeGenuineTransfer`).
   - Exact contrast on `QParity_n`: constant semantic cost `qbfCost = qbfTotalCost = 2` yet
     superpolynomial hardness for `Q-Res`, `QU-Res`, and `AC⁰-Frege + ∀-red` via `PARITY ∉ AC⁰`.

## Prior-Art Context

Propositional resolution and QBF syntax infrastructure in Lean 4 appears in
`cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/*`,
`Logics/Propositional/QBF/*`). This module combines the complete semantic cost–capacity chain
(`PNP.QBFCostAndCapacityCore`, `PNP.QBFCapacityQResLowerBounds`, `PNP.QBFSemanticHardFamilies`)
with the circuit-extraction lattice and Frege transfer modules (`PNP.QBFLatticeCompleteSeparations`,
`PNP.QBFFregeGenuineTransfer`).
-/

namespace PNP.QBFSemanticLowerBoundGrandAtlas

open PNP.OracleCircuit
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFLatticeCompleteSeparations
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeHierarchySim
open PNP.QBFFregeGenuineTransfer
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.QBFSemanticHardFamilies

/-- **Purely Semantic Strict Separation `Q-Res ≤_p QU-Res ⊊_p AC⁰-Frege + ∀-red`:**
Both `Q-Res` and `QU-Res` are p-simulated by depth-`1` `AC⁰-Frege + ∀-red`, whereas on
`equalityQBF n` depth-`2` `AC⁰-Frege + ∀-red` admits `≤ 46 * n + 4` steps and
`≤ 1200 * (n + 1) ^ 2` symbol size while every `Q-Res` and `QU-Res` refutation requires `≥ 2 ^ n`
steps purely via BBH semantic cost (`qbfCost = 2 ^ n`), ruling out any polynomial simulation of
`AC⁰-Frege + ∀-red` by `QU-Res` or `Q-Res` with zero Boolean circuit lower bounds. -/
theorem quRes_strictly_p_dominated_by_qAC0Frege_semantic :
    (∀ {Φ : PCNF} (π : QUResProof Φ),
      ∃ π' : QAC0FregeProof 1 Φ,
        π'.symbolSize ≤
          π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
            (4 * qbfResMaxClauseLen π.steps + 6) + 2) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ),
      ∃ π' : QAC0FregeProof 1 Φ,
        π'.symbolSize ≤
          π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
            (4 * qbfResMaxClauseLen π.steps + 6) + 2) ∧
    (∀ n : Nat,
      ∃ π : QAC0FregeProof 2 (equalityQBF n),
        π.steps.length ≤ 46 * n + 4 ∧ π.symbolSize ≤ 1200 * (n + 1) ^ 2) ∧
    (∀ n : Nat,
      (∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
    (∀ C K : Nat,
      ¬ (∀ n : Nat, ∀ π : QAC0FregeProof 2 (equalityQBF n),
        ∃ π' : QUResProof (equalityQBF n),
          π'.size ≤ C * (π.symbolSize + n + 2) ^ K)) ∧
    (∀ C K : Nat,
      ¬ (∀ n : Nat, ∀ π : QAC0FregeProof 2 (equalityQBF n),
        ∃ π' : QResProof (equalityQBF n),
          π'.size ≤ C * (π.symbolSize + n + 2) ^ K)) := by
  have hno_qures : ∀ C K : Nat,
      ¬ (∀ n : Nat, ∀ π : QAC0FregeProof 2 (equalityQBF n),
        ∃ π' : QUResProof (equalityQBF n),
          π'.size ≤ C * (π.symbolSize + n + 2) ^ K) := by
    intro C K hsim
    apply exp_two_not_poly (C * 1202 ^ K) (2 * K) (fun n => 2 ^ n) (fun _ => Nat.le_refl _)
    intro n
    obtain ⟨π, _, hsym⟩ := qAC0Frege_equalityQBF_poly_refutation n
    obtain ⟨π', hsz⟩ := hsim n π
    have hlb : 2 ^ n ≤ π'.size := (equalityQBF_exp_lb_qRes_quRes_expRes n).2.1 π'
    have hbase : π.symbolSize + n + 2 ≤ 1202 * (n + 2) ^ 2 := by
      have h1 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : n + 2 ≤ (n + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (n + 2) (by omega)
      omega
    have hpow : (π.symbolSize + n + 2) ^ K ≤ 1202 ^ K * (n + 2) ^ (2 * K) := by
      calc (π.symbolSize + n + 2) ^ K
          ≤ (1202 * (n + 2) ^ 2) ^ K := Nat.pow_le_pow_left hbase K
        _ = 1202 ^ K * ((n + 2) ^ 2) ^ K := Nat.mul_pow 1202 ((n + 2) ^ 2) K
        _ = 1202 ^ K * (n + 2) ^ (2 * K) := by rw [← Nat.pow_mul]
    calc 2 ^ n
        ≤ π'.size := hlb
      _ ≤ C * (π.symbolSize + n + 2) ^ K := hsz
      _ ≤ C * (1202 ^ K * (n + 2) ^ (2 * K)) := Nat.mul_le_mul_left C hpow
      _ = C * 1202 ^ K * (n + 2) ^ (2 * K) := (Nat.mul_assoc C (1202 ^ K) _).symm
  have hno_qres : ∀ C K : Nat,
      ¬ (∀ n : Nat, ∀ π : QAC0FregeProof 2 (equalityQBF n),
        ∃ π' : QResProof (equalityQBF n),
          π'.size ≤ C * (π.symbolSize + n + 2) ^ K) := by
    intro C K hsim
    apply hno_qures C K
    intro n π
    obtain ⟨π', hsz⟩ := hsim n π
    exact ⟨π'.toQURes, hsz⟩
  exact ⟨fun π => qures_p_simulates_in_qAC0Frege π,
    fun π => qres_p_simulates_in_qAC0Frege π,
    fun n => qAC0Frege_equalityQBF_poly_refutation n,
    fun n => ⟨(equalityQBF_exp_lb_qRes_quRes_expRes n).1,
      (equalityQBF_exp_lb_qRes_quRes_expRes n).2.1⟩,
    hno_qures, hno_qres⟩

/-- **Complete Semantic Separation Package on `equalityQBF n` (`Σ_3`):**
On the linear-size `Σ_3` family `equalityQBF n` (`qbfCost = qbfTotalCost = 2 ^ n` for `1 ≤ n`),
`LD-Q-Res` (`5 * n + 1`), `IR(M)-calc` (`≤ 200 * (n + 1) ^ 3`), and depth-`2` `AC⁰-Frege + ∀-red`
(`≤ 46 * n + 4` steps, `≤ 1200 * (n + 1) ^ 2` symbol size) exponentially separate simultaneously
from all four of `Q-Res`, `QU-Res`, `∀Exp+Res` (and `Tree-∀Exp+Res`), and `IR-calc` (`≥ 2 ^ n`),
`LD-Q-Res` is forced to use `Ω(n)` merged `.star` width (`2 ^ n ≤ π.size * 2 ^ ldMaxStarWidth`),
and every fixed counterexample play `(x, u = x)` has a linear `6 * n + 1` propositional `DAGRes`
refutation. -/
theorem equalityQBF_semantic_separations :
    (∀ n : Nat, 1 ≤ n →
      qbfCost (equalityQBF n) = 2 ^ n ∧ qbfTotalCost (equalityQBF n) = 2 ^ n) ∧
    (∀ n : Nat,
      (∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : TreeForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
    (∀ n : Nat, ∀ π : LDQResProof (equalityQBF n),
      2 ^ n ≤ π.size * 2 ^ ldMaxStarWidth (eqSplit n).varsU π.steps) ∧
    (∀ n : Nat,
      (∃ π : LDQResProof (equalityQBF n), π.size = 5 * n + 1) ∧
      (∃ π : IRMCalcProof (equalityQBF n), π.size ≤ 200 * (n + 1) ^ 3) ∧
      (∃ π : QAC0FregeProof 2 (equalityQBF n),
        π.steps.length ≤ 46 * n + 4 ∧ π.symbolSize ≤ 1200 * (n + 1) ^ 2) ∧
      (∃ π : QTC0FregeProof 2 (equalityQBF n), π.symbolSize ≤ 1200 * (n + 1) ^ 2) ∧
      Nonempty (QFregeProof (equalityQBF n)) ∧
      Nonempty (QEFProof (equalityQBF n))) ∧
    (∀ n : Nat, ∀ x : List Bool,
      ∃ π : DAGResProof (equalityFixedXUCNF n x), π.size = 6 * n + 1) ∧
    (∀ (A k : Nat) (π : (n : Nat) → QResProof (equalityQBF n)),
      ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k)) ∧
    (∀ (A k : Nat) (π : (n : Nat) → QUResProof (equalityQBF n)),
      ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k)) ∧
    (∀ (A k : Nat) (π : (n : Nat) → ForallExpResProof (equalityQBF n)),
      ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k)) ∧
    (∀ (A k : Nat) (π : (n : Nat) → IRCalcProof (equalityQBF n)),
      ¬ (∀ n : Nat, (π n).size ≤ A * (n + 2) ^ k)) :=
  ⟨fun _ hn => ⟨equalityQBF_qbfCost_eq_two_pow hn, equalityQBF_qbfTotalCost_eq_two_pow _⟩,
   fun n =>
     let h := equalityQBF_exp_lb_qRes_quRes_expRes n
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, irCalc_equalityQBF_exp_lower_bound n⟩,
   fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.2.2.2,
   fun n => equalityQBF_poly_ldQRes_and_ac0Frege n,
   fun n x => equalityQBF_fixed_xu_poly_dagRes n x,
   fun A k π => exp_two_not_poly A k (fun n => (π n).size)
     (fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).1 (π n)),
   fun A k π => exp_two_not_poly A k (fun n => (π n).size)
     (fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.1 (π n)),
   fun A k π => exp_two_not_poly A k (fun n => (π n).size)
     (fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.2.1 (π n)),
   fun A k π => exp_two_not_poly A k (fun n => (π n).size)
     (fun n => irCalc_equalityQBF_exp_lower_bound n (π n))⟩

/-- **Single-Block Cost (`qbfCost`) vs. Joint Total Cost (`qbfTotalCost`) Separations:**
Demonstrates why block-wise `qbfCost` governs `Q-Res`/`QU-Res` whereas joint `qbfTotalCost` governs
`∀Exp+Res`/`Tree-∀Exp+Res` across arbitrary quantifier alternation:
1. On `Σ_5` `twinEqualityQBF n`, `qbfCost = 2 ^ n` while `qbfTotalCost = 2 ^ (2 * n) = 4 ^ n`,
   forcing `Q-Res`/`QU-Res ≥ 2 ^ n` and `∀Exp+Res`/`Tree-∀Exp+Res ≥ 2 ^ (2 * n)`.
2. On alternating `completionQBF n` (`2 * n + 1` blocks), `qbfCost = 2` while
   `qbfTotalCost = 2 ^ n`, matching linear `≤ 7 * n + 1` `Q-Res` refutations against `≥ 2 ^ n`
   `∀Exp+Res` lower bounds. -/
theorem qbf_block_vs_total_cost_separations :
    ((∀ n : Nat, 1 ≤ n →
        qbfCost (twinEqualityQBF n) = 2 ^ n ∧ qbfTotalCost (twinEqualityQBF n) = 2 ^ (2 * n)) ∧
     (∀ n : Nat,
        (∀ π : QResProof (twinEqualityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : QUResProof (twinEqualityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : ForallExpResProof (twinEqualityQBF n), 2 ^ (2 * n) ≤ π.size) ∧
        (∀ π : TreeForallExpResProof (twinEqualityQBF n), 2 ^ (2 * n) ≤ π.size))) ∧
    ((∀ n : Nat, 1 ≤ n →
        qbfCost (completionQBF n) = 2 ∧ qbfTotalCost (completionQBF n) = 2 ^ n) ∧
     (∀ n : Nat,
        (∃ π : QResProof (completionQBF n), π.size ≤ 7 * n + 1) ∧
        (∀ π : ForallExpResProof (completionQBF n), 2 ^ n ≤ π.size))) :=
  ⟨⟨fun _ hn => ⟨twinEqualityQBF_qbfCost_eq_two_pow hn, twinEqualityQBF_qbfTotalCost_eq_four_pow _⟩,
    fun n => twinEqualityQBF_exp_lbs n⟩,
   ⟨fun _ hn => completionQBF_cost_and_totalCost hn,
    fun n => ⟨qres_jms_poly_refutation n, completionQBF_exp_lb_forallExpRes n⟩⟩⟩

/-- **Orthogonal QBF Lower-Bound Dichotomy: Semantic Cost vs. Strategy Circuit Complexity:**
Formally exhibits all three regimes side by side:
1. **Pure Semantic Cost (`equalityQBF n`):** `qbfCost = 2 ^ n`, trivial depth-`0` identity winning
   strategy `u_i = x_i`, polynomial depth-`2` `AC⁰-Frege + ∀-red`, yet `≥ 2 ^ n` in `Q-Res`,
   `QU-Res`, `∀Exp+Res`, and `IR-calc`.
2. **Pure Circuit Complexity (`qparityPCNF n`):** constant semantic cost
   `qbfCost = qbfTotalCost = 2` (`1 ≤ n`), yet superpolynomial lower bounds in `Q-Res`, `QU-Res`,
   and every constant-depth `AC⁰-Frege + ∀-red` via `PARITY ∉ AC⁰`, versus polynomial refutations
   in `∀Exp+Res`, `LD-Q-Res`, and `TC⁰-Frege + ∀-red`.
3. **Combined High-Cost Prefix-Parity (`parityGadgetQBF n`):** `qbfCost = 2 ^ n` yielding `≥ 2 ^ n`
   across `Q-Res`, `QU-Res`, `∀Exp+Res`, and `Tree-∀Exp+Res` purely via BBH capacity. -/
theorem qbf_semantic_vs_circuit_dichotomy :
    -- 1. Pure semantic cost regime: equalityQBF n
    ((∀ n : Nat, 1 ≤ n → qbfCost (equalityQBF n) = 2 ^ n) ∧
     (∀ n : Nat, ∀ S : UnivStrategy (equalityQBF n), S.falsifies →
        ∀ (e : QAssign) (i : Nat), i < n → S.resp (n + i) e = e i) ∧
     (∀ n : Nat, ∃ π : QAC0FregeProof 2 (equalityQBF n),
        π.steps.length ≤ 46 * n + 4 ∧ π.symbolSize ≤ 1200 * (n + 1) ^ 2) ∧
     (∀ n : Nat,
        (∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size))) ∧
    -- 2. Pure circuit-complexity regime: QParity_n (constant semantic cost 2!)
    ((∀ n : Nat, 1 ≤ n → qbfCost (qparityPCNF n) = 2 ∧ qbfTotalCost (qparityPCNF n) = 2) ∧
     (∀ n : Nat, 1 ≤ n →
        (∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
        (∃ π : LDQResProof (qparityPCNF n), π.size ≤ 10 * n + 2) ∧
        (∃ π : QTC0FregeProof 4 (qparityPCNF n), π.symbolSize ≤ 10 ^ 8 * (n + 4) ^ 7)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) ∧
     (∀ d n ℓ, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1 →
        ∀ π : QAC0FregeProof d (qparityPCNF n), 3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2))) ∧
    -- 3. Hybrid high-cost prefix-parity gadget: parityGadgetQBF n
    ((∀ n : Nat, 1 ≤ n → qbfCost (parityGadgetQBF n) = 2 ^ n) ∧
     (∀ n : Nat,
        (∀ π : QResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : QUResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : ForallExpResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : TreeForallExpResProof (parityGadgetQBF n), 2 ^ n ≤ π.size))) := by
  have hlat := qbf_resolution_expansion_complete_lattice_atlas
  have hfr := qbf_frege_genuine_transfer_master
  refine ⟨⟨fun _ hn => equalityQBF_qbfCost_eq_two_pow hn,
      fun n S hS e _ hi => equalityQBF_unique_winning_strategy n S hS e hi,
      fun n => qAC0Frege_equalityQBF_poly_refutation n,
      fun n =>
        let h := equalityQBF_exp_lb_qRes_quRes_expRes n
        ⟨h.1, h.2.1, h.2.2.1, irCalc_equalityQBF_exp_lower_bound n⟩⟩,
    ⟨fun _ hn => qparity_qbfCost_eq_two hn,
      fun n hn => ⟨forallExpRes_qparity_poly_refutation hn, ldQRes_qparity_poly_refutation hn,
        hfr.2.2.2.1.2.1 n hn⟩,
      fun A k π => qres_qparity_superpoly_lower_bound A k π,
      fun A k π => hlat.2.2.2.2.2.2.2.2.2.1.1.2.2 A k π,
      hfr.2.2.2.1.2.2.1⟩,
    ⟨fun _ hn => parityGadgetQBF_qbfCost_eq_two_pow hn,
      fun n => parityGadgetQBF_exp_lb_qRes_quRes_expRes n⟩⟩

/-- **Grand Synthesis Atlas of Semantic Cost–Capacity vs. Circuit-Complexity QBF Lower Bounds:**
Combines in a single top-level theorem:
1. All six Beyersdorff–Blinkhorn–Hinde semantic capacity lower bounds across `Q-Res`, `QU-Res`,
   `∀Exp+Res`, `Tree-∀Exp+Res`, `Π_2` `IR-calc`, and star-width-bounded `Σ_3` `LD-Q-Res`.
2. Purely semantic strict domination `Q-Res ≤_p QU-Res ⊊_p AC⁰-Frege + ∀-red` on `equalityQBF n`.
3. Complete `equalityQBF n` simultaneous separation package (`LD-Q-Res`/`IR(M)-calc`/`AC⁰-Frege+∀-red`
   vs. `Q-Res`/`QU-Res`/`∀Exp+Res`/`IR-calc`, plus `Ω(n)` `LD-Q-Res` star-width and linear fixed-input
   propositional `DAGRes`).
4. Block-cost vs. total-cost separations on `Σ_5` `twinEqualityQBF n` and alternating
   `completionQBF n`.
5. The orthogonal semantic-cost vs. circuit-complexity lower-bound dichotomy (`equalityQBF n` vs.
   `qparityPCNF n` vs. `parityGadgetQBF n`).
6. The complete 6-system QBF resolution–expansion lattice (`qbf_resolution_expansion_complete_lattice_atlas`)
   and genuine BBCP QBF Frege transfer master (`qbf_frege_genuine_transfer_master`). -/
theorem qbf_semantic_vs_circuit_lb_grand_atlas :
    -- 1. General BBH semantic capacity lower bounds
    ((∀ (Φ : PCNF) (π : QResProof Φ), qbfCost Φ ≤ π.size) ∧
     (∀ (Φ : PCNF) (π : QUResProof Φ), qbfCost Φ ≤ π.size) ∧
     (∀ (Φ : PCNF) (π : ForallExpResProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
     (∀ (Φ : PCNF) (π : TreeForallExpResProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
     (∀ (Φ : PCNF), IsPi2PCNF Φ →
        ∀ (π : IRCalcProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
     (∀ (Φ : PCNF) (sp : Sigma3Split Φ) (π : LDQResProof Φ),
        qbfCost Φ ≤ π.size * 2 ^ ldMaxStarWidth sp.varsU π.steps)) ∧
    -- 2. Purely semantic QU-Res ⊊_p AC⁰-Frege + ∀-red
    ((∀ {Φ : PCNF} (π : QUResProof Φ),
        ∃ π' : QAC0FregeProof 1 Φ,
          π'.symbolSize ≤
            π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
              (4 * qbfResMaxClauseLen π.steps + 6) + 2) ∧
     (∀ C K : Nat,
        ¬ (∀ n : Nat, ∀ π : QAC0FregeProof 2 (equalityQBF n),
          ∃ π' : QUResProof (equalityQBF n),
            π'.size ≤ C * (π.symbolSize + n + 2) ^ K))) ∧
    -- 3. Simultaneous equalityQBF n separations & propositional easiness
    ((∀ n : Nat, 1 ≤ n →
        qbfCost (equalityQBF n) = 2 ^ n ∧ qbfTotalCost (equalityQBF n) = 2 ^ n) ∧
     (∀ n : Nat,
        (∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
     (∀ n : Nat,
        (∃ π : LDQResProof (equalityQBF n), π.size = 5 * n + 1) ∧
        (∃ π : IRMCalcProof (equalityQBF n), π.size ≤ 200 * (n + 1) ^ 3) ∧
        (∃ π : QAC0FregeProof 2 (equalityQBF n),
          π.steps.length ≤ 46 * n + 4 ∧ π.symbolSize ≤ 1200 * (n + 1) ^ 2)) ∧
     (∀ n : Nat, ∀ x : List Bool,
        ∃ π : DAGResProof (equalityFixedXUCNF n x), π.size = 6 * n + 1)) ∧
    -- 4. Multi-block cost vs. total cost separations (twinEqualityQBF & completionQBF)
    ((∀ n : Nat, 1 ≤ n →
        qbfCost (twinEqualityQBF n) = 2 ^ n ∧ qbfTotalCost (twinEqualityQBF n) = 2 ^ (2 * n)) ∧
     (∀ n : Nat, 1 ≤ n →
        qbfCost (completionQBF n) = 2 ∧ qbfTotalCost (completionQBF n) = 2 ^ n) ∧
     (∀ n : Nat,
        (∀ π : ForallExpResProof (twinEqualityQBF n), 2 ^ (2 * n) ≤ π.size) ∧
        (∃ π : QResProof (completionQBF n), π.size ≤ 7 * n + 1) ∧
        (∀ π : ForallExpResProof (completionQBF n), 2 ^ n ≤ π.size))) ∧
    -- 5. Orthogonal semantic-cost vs. circuit-complexity dichotomy on QParity_n & parityGadgetQBF
    ((∀ n : Nat, 1 ≤ n → qbfCost (qparityPCNF n) = 2 ∧ qbfTotalCost (qparityPCNF n) = 2) ∧
     (∀ d n ℓ, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1 →
        ∀ π : QAC0FregeProof d (qparityPCNF n), 3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2)) ∧
     (∀ n : Nat, 1 ≤ n → qbfCost (parityGadgetQBF n) = 2 ^ n) ∧
     (∀ n : Nat,
        (∀ π : QResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : QUResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
        (∀ π : ForallExpResProof (parityGadgetQBF n), 2 ^ n ≤ π.size))) ∧
    -- 6. Genuine QBF Frege transfer (AC⁰-Frege ⊊_p TC⁰-Frege & EF strategy-plus-propositional transfer)
    ((∀ d₀ C K, ¬ (∀ n, 1 ≤ n → ∀ π : QTC0FregeProof 4 (qparityPCNF n),
        ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
          π'.symbolSize ≤ C * (π.symbolSize + n + 2) ^ K)) ∧
     (∀ Φ : Nat → PCNF,
        (∃ C₀ k₀, ∀ n, (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤
          C₀ * (n + 2) ^ k₀) →
        (HasPolyQEF Φ ↔ HasPolyCircuitStrategyAndEF Φ) ∧
        (¬ HasPolyQEF Φ ↔ ¬ HasPolyCircuitStrategyAndEF Φ))) := by
  have hsem := quRes_strictly_p_dominated_by_qAC0Frege_semantic
  have heq := equalityQBF_semantic_separations
  have hblk := qbf_block_vs_total_cost_separations
  have hdich := qbf_semantic_vs_circuit_dichotomy
  have hfr := qbf_frege_genuine_transfer_master
  exact ⟨bbh_semantic_capacity_lower_bounds,
    ⟨hsem.1, hsem.2.2.2.2.1⟩,
    ⟨heq.1, fun n => ⟨(heq.2.1 n).1, (heq.2.1 n).2.1, (heq.2.1 n).2.2.1, (heq.2.1 n).2.2.2.2⟩,
      fun n => ⟨(heq.2.2.2.1 n).1, (heq.2.2.2.1 n).2.1, (heq.2.2.2.1 n).2.2.1⟩,
      heq.2.2.2.2.1⟩,
    ⟨hblk.1.1, hblk.2.1,
      fun n => ⟨(hblk.1.2 n).2.2.1, (hblk.2.2 n).1, (hblk.2.2 n).2⟩⟩,
    ⟨hdich.2.1.1, hdich.2.1.2.2.2.2, hdich.2.2.1,
      fun n => ⟨(hdich.2.2.2 n).1, (hdich.2.2.2 n).2.1, (hdich.2.2.2 n).2.2.1⟩⟩,
    ⟨hfr.2.2.2.1.2.2.2, hfr.2.2.2.2.2.2.2⟩⟩

end PNP.QBFSemanticLowerBoundGrandAtlas
