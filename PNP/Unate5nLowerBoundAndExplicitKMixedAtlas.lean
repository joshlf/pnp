/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KMixedStronglyTwoDepCore
import PNP.LachishRaz45nUnateGateElimCore
import PNP.IwamaMorizumi5nUnateLBTheorem
import PNP.Zwick91FourNCircuitLowerBoundTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Explicit `5n - o(n)` Unate-Basis Lower Bounds, `k`-Mixed Functions, and Complexity-Barrier Atlas

Capstone atlas module unifying the explicit `4.5n - o(n)` (Lachish–Raz, *STOC* 2001,
`doi:10.1145/380752.380832`) and `5n - o(n)` (Iwama–Morizumi, *MFCS* 2002,
`doi:10.1007/3-540-45687-2_29`) circuit lower bounds over the unate dyadic basis `U_2` with the
repository's explicit linear-circuit, natural-proofs, algebrization, bounded-arithmetic, and
grand-barrier infrastructure.

## Main Definitions and Results

1. **Complete `U_2` Explicit Lower-Bound Ladder & Symmetric Separation (`Section 1`):**
   - `u2Circuit_lachishRaz01_fourPointFive_n_lb` and `u2Circuit_iwamaMorizumi02_five_n_lb`:
     direct instantiations on `Zwick91.U2Circuit n` matching `zwick91_four_n_lower_bound`.
   - `unate_basis_explicit_lb_ladder`: places `PARITY_n` (`3n - 3`), Zwick's `MOD_3^r` (`4n - 9`,
     `≤ 6n`), Lachish–Raz (`4.5n - o(n)`), and Iwama–Morizumi (`5n - o(n)`) on a single ladder
     together with `symFn_not_twoDependent` (separating `IsTwoDependent` from all symmetric
     functions on `n ≥ 3` variables).
2. **Exact 1-to-1 Compilers to `U_2` from `OracleCircuit.Circuit` and `BoolCircuitDAG`
   (`Section 2`):**
   - `oracleCircuitToU2`: compiles every oracle-free `OracleCircuit.Circuit` of `G` gates into a
     semantically equivalent `U_2` `B2Circuit` of exact size `G`, yielding explicit `5n - o(n)`
     gate and `15n - o(n)` encoded bit-size lower bounds (`oracleCircuit_iwamaMorizumi02_five_n_lb`,
     `oracleCircuit_explicit_fifteen_n_bitSize_lb`).
   - `boolCircuitDAGToU2`: compiles every `BoolCircuitDAG` (the fan-in-2 `{0, 1, ¬, ∧, ∨}` circuit
     model of `PichVTC0AndVNC1Unprovability`) of `G` gates into a semantically equivalent `U_2`
     `B2Circuit` of exact size `G`, transferring `5n - o(n)` directly onto `BoolCircuitDAG`
     (`boolCircuitDAG_iwamaMorizumi02_five_n_lb`, `boolCircuitDAG_explicit_five_n_asymptotic`).
3. **Complexity-Barrier Bridges (`Section 3`):**
   - `unate5n_natural_proofs_and_algebrization_bridge`: links the explicit `5n - o(n)` /
     `15n - o(n)`-bit bounds against `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `firstHardTable_useful_yet_anti_large`, and `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`.
   - `unate5n_pich_bounded_arithmetic_bridge`: links the `5n - o(n)` `BoolCircuitDAG` lower bound
     and tight `Case 4.4.3.3` witness (`ΔSD = 10 = 5 · 2`) to `V⁰`'s unconditional witnessed-LB
     impossibility right at `5n + 1` gates (`v0_vtc0_vnc1_unconditional_witnessing_contrast`) and
     conditional `VTC⁰` / `VNC¹` unprovability.
4. **Master Atlas & Isolated `Consistent Peano` Capstone (`Section 4`):**
   - `unate_5n_lower_bound_and_explicit_k_mixed_atlas`: unconditional master synthesis.
   - `unate5n_grand_barrier_synthesis_capstone`: isolated `[FFL.Entailment.Consistent Peano]`
     capstone uniting the atlas with `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`
     and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.Unate5nLowerBoundAndExplicitKMixedAtlas

open PNP.NearMaxCircuitAndLinearBounds
open PNP.Zwick91
open PNP.KMixedStronglyTwoDepCore
open PNP.LachishRaz45nUnateGateElimCore
open PNP.IwamaMorizumi5nUnateLBTheorem
open PNP.NaturalProofsBarrier hiding Word
open PNP.AlgebrizationBarrier
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis hiding Word

/-! ## Section 1: Complete `U_2` Explicit Lower-Bound Ladder & Symmetric Separation -/

/-- **Strict Separation Over Lachish–Raz `4.5n` (`iwamaMorizumi02_explicit_beats_fourPointFive_n`):**
There exists an explicit `N₀` such that for all `n ≥ N₀`, every `U_2` circuit computing
`explicitSavickyZakFn n` strictly exceeds `4.5n` (`9 * n < 2 * C.size`, in fact `19 * n ≤ 4 * C.size`). -/
theorem iwamaMorizumi02_explicit_beats_fourPointFive_n :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : B2Circuit,
      C.WellFormed → C.varCount = n → C.IsU2 →
      (∀ z, z.length = n → C.eval z = explicitSavickyZakFn n z) →
      9 * n < 2 * C.size := by
  obtain ⟨N₀, hN₀⟩ := iwamaMorizumi02_explicit_five_n_asymptotic (ε_num := 1) (ε_den := 4)
    (by omega) (by omega)
  refine ⟨max N₀ 1, fun n hn C hwf hvc hu hcomp => ?_⟩
  have h1 := hN₀ n (le_trans (le_max_left _ _) hn) C hwf hvc hu hcomp
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  omega

/-- **Strict Separation Over Zwick '91 `4n` (`iwamaMorizumi02_beats_zwick91_four_n`):**
There exists an explicit `N₀` such that for all `n ≥ N₀`, every `U_2` circuit computing
`explicitSavickyZakFn n` satisfies `4 * n < C.size` (exceeding Zwick's `4n - 9` unate lower bound
by a linear margin `> 0.5n`). -/
theorem iwamaMorizumi02_beats_zwick91_four_n :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : B2Circuit,
      C.WellFormed → C.varCount = n → C.IsU2 →
      (∀ z, z.length = n → C.eval z = explicitSavickyZakFn n z) →
      4 * n < C.size := by
  obtain ⟨N₀, hN₀⟩ := iwamaMorizumi02_explicit_beats_fourPointFive_n
  refine ⟨N₀, fun n hn C hwf hvc hu hcomp => ?_⟩
  have h := hN₀ n hn C hwf hvc hu hcomp; omega

/-- Concrete `U_2` circuit on `n = 6` variables (`x₁=0, x₂=1, x₄=2, x₅=3, y₁=4, y₂=5`)
realizing the exact tight **`Case 4.4.3.3`** configuration (`15` gates, `degeneracy = 0`,
`sdMeasure = 15`). -/
def case4433_tight_witness_circuit : B2Circuit :=
  { varCount := 6
    gates :=
      [ ⟨B2Op.andOp, 0, 1⟩    -- g0 = v₁ = x₁ ∧ x₂
      , ⟨B2Op.orOp,  0, 4⟩    -- g1 = v₂ = x₁ ∨ y₁
      , ⟨B2Op.orOp,  1, 5⟩    -- g2 = v₃ = x₂ ∨ y₂
      , ⟨B2Op.andOp, 2, 3⟩    -- g3 = v₅ = x₄ ∧ x₅
      , ⟨B2Op.orOp,  2, 4⟩    -- g4 = v₆ = x₄ ∨ y₁
      , ⟨B2Op.orOp,  3, 5⟩    -- g5 = v₇ = x₅ ∨ y₂
      , ⟨B2Op.orOp,  6, 9⟩    -- g6 = v₄ = v₁ ∨ v₅
      , ⟨B2Op.andOp, 7, 4⟩    -- g7 = v₈ = v₂ ∧ y₁
      , ⟨B2Op.andOp, 8, 5⟩    -- g8 = v₉ = v₃ ∧ y₂
      , ⟨B2Op.andOp, 12, 4⟩   -- g9 = v₁₀ = v₄ ∧ y₁
      , ⟨B2Op.orOp,  13, 14⟩  -- g10 = v₈ ∨ v₉
      , ⟨B2Op.orOp,  15, 10⟩  -- g11 = v₁₀ ∨ v₆
      , ⟨B2Op.orOp,  11, 5⟩   -- g12 = v₇ ∨ y₂
      , ⟨B2Op.andOp, 16, 17⟩  -- g13 = g10 ∧ g11
      , ⟨B2Op.andOp, 19, 18⟩  -- g14 = g13 ∧ g12
      ]
    out := .wire 20 false }

/-- The 4-variable circuit obtained from `case4433_tight_witness_circuit` by applying the
`Case 4.4.3.3` two-variable elimination (`x₁ := true`, `x₂ := true`, removing `8` ND gates
`{v₁, v₂, v₃, v₅, v₄, v₈, v₉, v₁₀}` with `v₅` dead and gaining `2` bonus degenerate variables
`{x₄, x₅}`). -/
def case4433_tight_witness_reduced : B2Circuit :=
  { varCount := 4
    gates :=
      [ ⟨B2Op.orOp,  0, 2⟩    -- g0 = v₆ = x₄ ∨ y₁
      , ⟨B2Op.orOp,  1, 3⟩    -- g1 = v₇ = x₅ ∨ y₂
      , ⟨B2Op.orOp,  2, 3⟩    -- g2 = v₈ ∨ v₉ = y₁ ∨ y₂
      , ⟨B2Op.orOp,  2, 4⟩    -- g3 = v₁₀ ∨ v₆ = y₁ ∨ v₆
      , ⟨B2Op.orOp,  5, 3⟩    -- g4 = v₇ ∨ y₂
      , ⟨B2Op.andOp, 6, 7⟩    -- g5 = g10 ∧ g11
      , ⟨B2Op.andOp, 9, 8⟩    -- g6 = g13 ∧ g12
      ]
    out := .wire 10 false }

/-- **Executable `Case 4.4.3.3` Tightness Witness (`ΔSD = 8 + 2 = 10 = 5 · 2`):**
Kernel-verified concrete receipt confirming `case4433_tight_witness_circuit` is a well-formed `U_2`
circuit of size `15` (`degeneracy = 0`, `sdMeasure = 15`), and eliminating `(x₁ := true, x₂ := true)`
produces a semantically equivalent `4`-variable `U_2` circuit of size `7` (`ΔSize = 8`),
`degeneracy = 2` (`ΔDeg = +2`), and `sdMeasure = 5`, achieving the exact `5n` amortized bottleneck
`ΔSD = 10 = 5 · 2`. -/
theorem case4433_tight_witness_delta_sd :
    case4433_tight_witness_circuit.WellFormed ∧
    case4433_tight_witness_circuit.IsU2 ∧
    case4433_tight_witness_circuit.size = 15 ∧
    degeneracy case4433_tight_witness_circuit = 0 ∧
    sdMeasure case4433_tight_witness_circuit = 15 ∧
    case4433_tight_witness_reduced.WellFormed ∧
    case4433_tight_witness_reduced.IsU2 ∧
    case4433_tight_witness_reduced.varCount = 4 ∧
    case4433_tight_witness_reduced.size = 7 ∧
    degeneracy case4433_tight_witness_reduced = 2 ∧
    sdMeasure case4433_tight_witness_reduced = 5 ∧
    sdMeasure case4433_tight_witness_reduced + 10 = sdMeasure case4433_tight_witness_circuit ∧
    (∀ b0 b1 b2 b3 : Bool,
      case4433_tight_witness_reduced.eval [b0, b1, b2, b3] =
        case4433_tight_witness_circuit.eval [true, true, b0, b1, b2, b3]) := by
  refine ⟨by unfold B2Circuit.WellFormed; decide,
    by unfold B2Circuit.IsU2; decide,
    rfl, by decide, by decide,
    by unfold B2Circuit.WellFormed; decide,
    by unfold B2Circuit.IsU2; decide,
    rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- **Lachish–Raz (`4.5n - o(n)`) on `Zwick91.U2Circuit n`:**
Direct instantiation of `lachishRaz01_explicit_fourPointFive_n_lb` on the `U2Circuit n` wrapper
used by `PNP.Zwick91`. -/
theorem u2Circuit_lachishRaz01_fourPointFive_n_lb (n : Nat) (C : U2Circuit n)
    (hcomp : C.Computes (explicitSavickyZakFn n)) :
    9 * (n - (2 * szDepParam n + 4)) ≤ 2 * C.size + 2 * szDepParam n :=
  lachishRaz01_explicit_fourPointFive_n_lb n C.wellFormed C.varCount_eq C.isU2 hcomp

/-- **Iwama–Morizumi (`5n - o(n)`) on `Zwick91.U2Circuit n`:**
Direct instantiation of `iwamaMorizumi02_explicit_five_n_lb` on the `U2Circuit n` wrapper used by
`PNP.Zwick91`. -/
theorem u2Circuit_iwamaMorizumi02_five_n_lb (n : Nat) (C : U2Circuit n)
    (hcomp : C.Computes (explicitSavickyZakFn n)) :
    5 * (n - (2 * szDepParam n + 4)) ≤ C.size + szDepParam n :=
  iwamaMorizumi02_explicit_five_n_lb n C.wellFormed C.varCount_eq C.isU2 hcomp

/-- **Strict Asymptotic Separation Over Zwick '91 (`4n - 9`) and `PARITY` (`3n - 3`) on
`U2Circuit n`:**
There exists an explicit threshold `N₀` such that for every `n ≥ N₀` and every `U2Circuit n`
computing `explicitSavickyZakFn n`, `C.size` strictly exceeds `4.5n`, `4n`, and
`(parityU2Circuit n).size = 3n - 3`. -/
theorem u2Circuit_beats_zwick91_and_parity :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : U2Circuit n,
      C.Computes (explicitSavickyZakFn n) →
      9 * n < 2 * C.size ∧ 4 * n < C.size ∧ (parityU2Circuit n).size < C.size := by
  obtain ⟨N₀, hN₀⟩ := iwamaMorizumi02_explicit_beats_fourPointFive_n
  refine ⟨N₀, fun n hn C hcomp => ?_⟩
  have h9 := hN₀ n hn C.circuit C.wellFormed C.varCount_eq C.isU2 hcomp
  have hp : (parityU2Circuit n).size = 3 * n - 3 := (zwick91_basis_comparison_package n 0 (by omega)).2.2.2.2.1.1
  have hsz : C.size = C.circuit.size := rfl
  omega

/-- **Complete Unate-Basis (`U_2`) Explicit Lower-Bound Ladder & Symmetric Separation:**
Places all four explicit `U_2` milestones on one unified scale (`3n - 3` for `PARITY`, `4n - 9` for
Zwick's `MOD_3^r` with `≤ 6n` upper bound, `4.5n - o(n)` for Lachish–Raz, and `5n - o(n)` for
Iwama–Morizumi on `explicitSavickyZakFn`), alongside the structural theorem that no symmetric
function on `n ≥ 2` variables is `2`-dependent (proving the `k`-mixed / strongly `2`-dependent
family is strictly outside Zwick's symmetric-function framework). -/
theorem unate_basis_explicit_lb_ladder :
    -- (1) Exact `PARITY` `3n - 3` and Zwick `MOD_3^r` `4n - 9` (`≤ 6n`) baseline on `U2Circuit`:
    (∀ n r : Nat, r < 3 →
      ((parityU2Circuit n).size = 3 * n - 3 ∧ (parityU2Circuit n).Computes parity) ∧
      ((mod3U2Circuit n r).size ≤ 6 * n ∧ (mod3U2Circuit n r).Computes (mod3Fn r)) ∧
      (∀ C : U2Circuit n, C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size)) ∧
    -- (2) Lachish–Raz (`4.5n - o(n)`) & Iwama–Morizumi (`5n - o(n)`) on `U2Circuit`:
    (∀ n : Nat, ∀ C : U2Circuit n, C.Computes (explicitSavickyZakFn n) →
      9 * (n - (2 * szDepParam n + 4)) ≤ 2 * C.size + 2 * szDepParam n ∧
      5 * (n - (2 * szDepParam n + 4)) ≤ C.size + szDepParam n) ∧
    -- (3) Strict asymptotic separation `3n - 3 < 4n < 4.5n < (5 - ε)n`:
    (∀ ε_num ε_den : Nat, 1 ≤ ε_num → 1 ≤ ε_den →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : U2Circuit n,
        C.Computes (explicitSavickyZakFn n) →
        (5 * ε_den - ε_num) * n ≤ ε_den * C.size) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : U2Circuit n,
      C.Computes (explicitSavickyZakFn n) →
      9 * n < 2 * C.size ∧ 4 * n < C.size ∧ (parityU2Circuit n).size < C.size) ∧
    -- (4) Structural separation: no symmetric function on `n ≥ 2` variables is `2`-dependent:
    (∀ n : Nat, 2 ≤ n → ∀ s : Nat → Bool, ¬ IsTwoDependent n (symFn s)) := by
  refine ⟨fun n r hr => ?_, fun n C hcomp => ?_, fun ε_num ε_den hnum hden => ?_,
    u2Circuit_beats_zwick91_and_parity, fun n hn s => symFn_not_twoDependent hn s⟩
  · have hp := zwick91_basis_comparison_package n r hr
    exact ⟨hp.2.2.2.2.1, hp.2.2.1, hp.1⟩
  · exact ⟨u2Circuit_lachishRaz01_fourPointFive_n_lb n C hcomp,
      u2Circuit_iwamaMorizumi02_five_n_lb n C hcomp⟩
  · obtain ⟨N₀, hN₀⟩ := iwamaMorizumi02_explicit_five_n_asymptotic hnum hden
    exact ⟨N₀, fun n hn C hcomp => hN₀ n hn C.circuit C.wellFormed C.varCount_eq C.isU2 hcomp⟩

/-! ## Section 2: Exact 1-to-1 Compilers to `U_2` (`OracleCircuit.Circuit` & `BoolCircuitDAG`) -/

/-- Predicate asserting that an `OracleCircuit.Circuit` contains no `.oracle` gates (pure Boolean
circuit over `{⊥, ⊤, input, ¬, ∧}`). -/
def IsOracleFree (c : OracleCircuit.Circuit) : Prop :=
  ∀ g ∈ c.gates, match g with
    | .oracle _ => False
    | _ => True

/-- Compile a single oracle-free `OracleCircuit.Gate` (at input arity `n`) into a single `U_2`
`B2Gate` (`⊥`, `⊤`, `x_i ∧ x_i`, `NOR(v, v) = ¬v`, `v₁ ∧ v₂`). -/
def oracleGateToU2 (n : Nat) : OracleCircuit.Gate → B2Gate
  | .falsum => ⟨B2Op.constOp false, 0, 0⟩
  | .verum => ⟨B2Op.constOp true, 0, 0⟩
  | .input i => ⟨B2Op.andOp, i, i⟩
  | .neg i => ⟨norOp, n + i, n + i⟩
  | .conj i j => ⟨B2Op.andOp, n + i, n + j⟩
  | .oracle _ => ⟨B2Op.constOp false, 0, 0⟩

/-- Every gate produced by `oracleGateToU2` belongs to the unate basis `U_2`. -/
theorem oracleGateToU2_isU2 (n : Nat) (g : OracleCircuit.Gate) :
    (oracleGateToU2 n g).op.isU2 = true := by
  cases g <;> dsimp only [oracleGateToU2] <;> decide

/-- Exact 1-to-1 compiler from an oracle-free `OracleCircuit.Circuit` to a `U_2` `B2Circuit` with
identical `varCount` and identical gate count (`size = c.gates.length`). -/
def oracleCircuitToU2 (c : OracleCircuit.Circuit) : B2Circuit where
  varCount := c.varCount
  gates := c.gates.map (oracleGateToU2 c.varCount)
  out := .wire (c.varCount + c.output) false

/-- `oracleCircuitToU2 c` preserves `varCount` and exact gate count. -/
theorem oracleCircuitToU2_size (c : OracleCircuit.Circuit) :
    (oracleCircuitToU2 c).varCount = c.varCount ∧
    (oracleCircuitToU2 c).size = c.gates.length := by
  simp [oracleCircuitToU2, B2Circuit.size]

/-- `oracleCircuitToU2 c` is always in `U_2`. -/
theorem oracleCircuitToU2_isU2 (c : OracleCircuit.Circuit) :
    (oracleCircuitToU2 c).IsU2 := by
  intro g hg
  simp only [oracleCircuitToU2, List.mem_map] at hg
  obtain ⟨g₀, _, rfl⟩ := hg
  exact oracleGateToU2_isU2 c.varCount g₀

/-- `oracleCircuitToU2 c` is `WellFormed` whenever `c.WellFormed`, `IsOracleFree c`, and
`1 ≤ c.varCount`. -/
theorem oracleCircuitToU2_wellFormed (c : OracleCircuit.Circuit) (hwf : c.WellFormed)
    (hfree : IsOracleFree c) (hpos : 1 ≤ c.varCount) :
    (oracleCircuitToU2 c).WellFormed := by
  constructor
  · simp only [oracleCircuitToU2, B2Out.valid, List.length_map, decide_eq_true_eq]
    have := hwf.1; omega
  · intro ⟨i, hi⟩
    have hi' : i < c.gates.length := by simpa [oracleCircuitToU2] using hi
    have hv := hwf.2 ⟨i, hi'⟩
    have hnf := hfree c.gates[i] (List.getElem_mem hi')
    simp only [oracleCircuitToU2, List.getElem_map]
    cases hg : c.gates[i] with
    | falsum | verum => dsimp only [oracleGateToU2]; omega
    | input idx =>
        rw [hg] at hv; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
        dsimp only [oracleGateToU2]; omega
    | neg src =>
        rw [hg] at hv; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
        dsimp only [oracleGateToU2]; omega
    | conj l r =>
        rw [hg] at hv; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
        dsimp only [oracleGateToU2]; omega
    | oracle _ => rw [hg] at hnf; exact False.elim hnf

private theorem lookup_append_lt {xs ys : List Bool} {i : Nat} (hi : i < xs.length) :
    OracleCircuit.lookup (xs ++ ys) i = OracleCircuit.lookup xs i := by
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_left hi]

private theorem lookup_append_add (xs ys : List Bool) (j : Nat) :
    OracleCircuit.lookup (xs ++ ys) (xs.length + j) = OracleCircuit.lookup ys j := by
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem padInput_eq_self {n : Nat} {z : Word} (hz : z.length = n) :
    padInput n z = z := by
  apply List.ext_getElem
  · rw [padInput_length, hz]
  · intro i h1 h2
    simp only [padInput, List.getElem_map, List.getElem_range, OracleCircuit.lookup,
      List.getElem?_eq_getElem h2, Option.getD_some]

/-- Exact semantic preservation of `oracleCircuitToU2`: for any oracle `A` and any `n`-bit input
`z`, `(oracleCircuitToU2 c).eval z = OracleCircuit.evaluate A c z`. -/
theorem oracleCircuitToU2_eval (A : Word → Bool) (c : OracleCircuit.Circuit)
    (hwf : c.WellFormed) (hfree : IsOracleFree c) (z : Word) (hz : z.length = c.varCount) :
    (oracleCircuitToU2 c).eval z = OracleCircuit.evaluate A c z := by
  have haux : ∀ (gs : List OracleCircuit.Gate) (vs : List Bool),
      (∀ g ∈ gs, (match g with | .oracle _ => False | _ => True) ∧
        match g with | .input idx => idx < c.varCount | _ => True) →
      evalB2Gates (gs.map (oracleGateToU2 c.varCount)) (z ++ vs) =
        z ++ OracleCircuit.evalGates A z gs vs := by
    intro gs
    induction gs with
    | nil => intro vs _; rfl
    | cons g gs ih =>
        intro vs hgs
        have hg := hgs g List.mem_cons_self
        have hstep : (oracleGateToU2 c.varCount g).op.eval
            (OracleCircuit.lookup (z ++ vs) (oracleGateToU2 c.varCount g).lhs)
            (OracleCircuit.lookup (z ++ vs) (oracleGateToU2 c.varCount g).rhs) =
            g.eval A z vs := by
          cases g with
          | falsum =>
              dsimp only [oracleGateToU2, OracleCircuit.Gate.eval]
              cases OracleCircuit.lookup (z ++ vs) 0 <;> decide
          | verum =>
              dsimp only [oracleGateToU2, OracleCircuit.Gate.eval]
              cases OracleCircuit.lookup (z ++ vs) 0 <;> decide
          | input idx =>
              have hidx : idx < z.length := by simpa [hz] using hg.2
              dsimp only [oracleGateToU2, OracleCircuit.Gate.eval]
              rw [lookup_append_lt hidx, eval_andOp, Bool.and_self]
          | neg src =>
              dsimp only [oracleGateToU2, OracleCircuit.Gate.eval]
              rw [← hz, lookup_append_add z vs src]
              cases OracleCircuit.lookup vs src <;> decide
          | conj l r =>
              dsimp only [oracleGateToU2, OracleCircuit.Gate.eval]
              rw [← hz, lookup_append_add z vs l, lookup_append_add z vs r, eval_andOp]
          | oracle _ => exact False.elim hg.1
        simp only [List.map_cons, evalB2Gates, OracleCircuit.evalGates, hstep]
        rw [List.append_assoc]
        exact ih (vs ++ [g.eval A z vs]) (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
  have hgs_ok : ∀ g ∈ c.gates, (match g with | .oracle _ => False | _ => True) ∧
      match g with | .input idx => idx < c.varCount | _ => True := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    refine ⟨hfree _ hg, ?_⟩
    have hv := hwf.2 ⟨i, hi⟩
    cases hgi : c.gates[i] with
    | input idx => rw [hgi] at hv; simpa [OracleCircuit.Gate.valid] using hv
    | falsum | verum | neg _ | conj _ _ | oracle _ => trivial
  have htrace := haux c.gates [] hgs_ok
  simp only [List.append_nil] at htrace
  dsimp only [B2Circuit.eval, oracleCircuitToU2, OracleCircuit.evaluate]
  rw [padInput_eq_self hz, htrace]
  dsimp only [B2Out.eval]
  rw [← hz, lookup_append_add z (OracleCircuit.evalGates A z c.gates []) c.output]
  simp

/-- **Iwama–Morizumi `5n - o(n)` Gate Lower Bound on Oracle-Free `OracleCircuit.Circuit`:**
Every well-formed oracle-free `OracleCircuit.Circuit` on `n` variables computing
`explicitSavickyZakFn n` has at least `5 * (n - (2 * szDepParam n + 4)) - szDepParam n` gates. -/
theorem oracleCircuit_iwamaMorizumi02_five_n_lb (A : Word → Bool) (n : Nat)
    (c : OracleCircuit.Circuit) (hwf : c.WellFormed) (hvc : c.varCount = n)
    (hfree : IsOracleFree c)
    (hcomp : ∀ z, z.length = n → OracleCircuit.evaluate A c z = explicitSavickyZakFn n z) :
    5 * (n - (2 * szDepParam n + 4)) ≤ c.gates.length + szDepParam n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hwf' := oracleCircuitToU2_wellFormed c hwf hfree (by omega)
    have hu' := oracleCircuitToU2_isU2 c
    have hsz := oracleCircuitToU2_size c
    have hlb := iwamaMorizumi02_explicit_five_n_lb n hwf' (by rw [hsz.1, hvc]) hu'
      (fun z hz => by
        rw [oracleCircuitToU2_eval A c hwf hfree z (by omega)]
        exact hcomp z hz)
    rwa [hsz.2] at hlb

/-- Every `OracleCircuit.Gate` binary encoding uses at least `3` bits (its 3-bit opcode tag). -/
theorem encodeGate_length_ge_three (g : OracleCircuit.Gate) :
    3 ≤ (OracleCircuit.encodeGate g).length := by
  cases g <;> simp [OracleCircuit.encodeGate]

/-- The binary encoding of an `OracleCircuit.Circuit` has bit-length at least `3 * c.gates.length`. -/
theorem oracleCircuit_encode_length_ge_three_gates (c : OracleCircuit.Circuit) :
    3 * c.gates.length ≤ (OracleCircuit.encode c).length := by
  have haux : ∀ gs : List OracleCircuit.Gate,
      3 * gs.length ≤ (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => simp [OracleCircuit.encodeGates]
    | cons g gs ih =>
        have h3 := encodeGate_length_ge_three g
        simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append,
          List.length_cons] at ih ⊢
        omega
  have h := haux c.gates
  simp only [OracleCircuit.encode, List.length_append]
  omega

/-- **Explicit `15n - o(n)` Encoded Bit-Size Lower Bound on Oracle-Free `OracleCircuit.Circuit`:**
For every rational `ε = ε_num / ε_den > 0`, there is an explicit `N₀` such that for all `n ≥ N₀`,
every well-formed oracle-free `OracleCircuit.Circuit` computing `explicitSavickyZakFn n` satisfies
`(5 * ε_den - ε_num) * n ≤ ε_den * c.gates.length` and
`3 * (5 * ε_den - ε_num) * n ≤ ε_den * (OracleCircuit.encode c).length`. -/
theorem oracleCircuit_explicit_fifteen_n_bitSize_lb (A : Word → Bool) {ε_num ε_den : Nat}
    (hnum : 1 ≤ ε_num) (hden : 1 ≤ ε_den) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ c : OracleCircuit.Circuit,
      c.WellFormed → c.varCount = n → IsOracleFree c →
      (∀ z, z.length = n → OracleCircuit.evaluate A c z = explicitSavickyZakFn n z) →
      (5 * ε_den - ε_num) * n ≤ ε_den * c.gates.length ∧
      3 * (5 * ε_den - ε_num) * n ≤ ε_den * (OracleCircuit.encode c).length := by
  obtain ⟨N₀, hN₀⟩ := iwamaMorizumi02_explicit_five_n_asymptotic hnum hden
  refine ⟨max N₀ 1, fun n hn c hwf hvc hfree hcomp => ?_⟩
  have hpos : 1 ≤ c.varCount := by have := le_trans (le_max_right N₀ 1) hn; omega
  have hwf' := oracleCircuitToU2_wellFormed c hwf hfree hpos
  have hsz := oracleCircuitToU2_size c
  have hg := hN₀ n (le_trans (le_max_left _ _) hn) (oracleCircuitToU2 c) hwf'
    (by rw [hsz.1, hvc]) (oracleCircuitToU2_isU2 c)
    (fun z hz => by rw [oracleCircuitToU2_eval A c hwf hfree z (by omega)]; exact hcomp z hz)
  rw [hsz.2] at hg
  have h3 := oracleCircuit_encode_length_ge_three_gates c
  refine ⟨hg, ?_⟩
  calc 3 * (5 * ε_den - ε_num) * n = 3 * ((5 * ε_den - ε_num) * n) := Nat.mul_assoc 3 _ n
    _ ≤ 3 * (ε_den * c.gates.length) := Nat.mul_le_mul_left 3 hg
    _ = ε_den * (3 * c.gates.length) := Nat.mul_left_comm 3 ε_den c.gates.length
    _ ≤ ε_den * (OracleCircuit.encode c).length := Nat.mul_le_mul_left ε_den h3

/-- Compile a single `BoolGateOp` (from `PNP.PichCircuitLBFormulasCore`) at arity `n` into a
single `U_2` `B2Gate`. -/
def boolGateOpToU2 (n : Nat) : BoolGateOp → B2Gate
  | .const0 => ⟨B2Op.constOp false, 0, 0⟩
  | .const1 => ⟨B2Op.constOp true, 0, 0⟩
  | .input idx => ⟨B2Op.andOp, idx, idx⟩
  | .not d => ⟨norOp, n + d, n + d⟩
  | .and d₁ d₂ => ⟨B2Op.andOp, n + d₁, n + d₂⟩
  | .or d₁ d₂ => ⟨B2Op.orOp, n + d₁, n + d₂⟩

/-- Every gate produced by `boolGateOpToU2` belongs to `U_2`. -/
theorem boolGateOpToU2_isU2 (n : Nat) (g : BoolGateOp) : (boolGateOpToU2 n g).op.isU2 = true := by
  cases g <;> dsimp only [boolGateOpToU2] <;> decide

/-- Exact 1-to-1 compiler from `BoolCircuitDAG` (the fan-in-2 `{0, 1, ¬, ∧, ∨}` circuit model of
`PichVTC0AndVNC1Unprovability`) to a `U_2` `B2Circuit` with identical `varCount` and exact gate
count (`size = B.gates.length`). -/
def boolCircuitDAGToU2 (B : BoolCircuitDAG) : B2Circuit where
  varCount := B.varCount
  gates := B.gates.map (boolGateOpToU2 B.varCount)
  out := .wire (B.varCount + (B.gates.length - 1)) false

/-- `boolCircuitDAGToU2 B` preserves `varCount` and exact gate count, and lies in `U_2`. -/
theorem boolCircuitDAGToU2_size_and_isU2 (B : BoolCircuitDAG) :
    (boolCircuitDAGToU2 B).varCount = B.varCount ∧
    (boolCircuitDAGToU2 B).size = B.gates.length ∧
    (boolCircuitDAGToU2 B).IsU2 := by
  refine ⟨rfl, by simp [boolCircuitDAGToU2, B2Circuit.size], ?_⟩
  intro g hg
  simp only [boolCircuitDAGToU2, List.mem_map] at hg
  obtain ⟨g₀, _, rfl⟩ := hg
  exact boolGateOpToU2_isU2 B.varCount g₀

/-- `boolCircuitDAGToU2 B` is `WellFormed` whenever `B.WellFormed` and `1 ≤ B.varCount`. -/
theorem boolCircuitDAGToU2_wellFormed (B : BoolCircuitDAG) (hwf : B.WellFormed)
    (hpos : 1 ≤ B.varCount) : (boolCircuitDAGToU2 B).WellFormed := by
  constructor
  · simp only [boolCircuitDAGToU2, B2Out.valid, List.length_map, decide_eq_true_eq]
    have := hwf.1; omega
  · intro ⟨i, hi⟩
    have hi' : i < B.gates.length := by simpa [boolCircuitDAGToU2] using hi
    have hv := hwf.2 ⟨i, hi'⟩
    simp only [boolCircuitDAGToU2, List.getElem_map]
    cases hg : B.gates[i] with
    | const0 | const1 => dsimp only [boolGateOpToU2]; omega
    | input idx =>
        rw [hg] at hv; simp only [BoolGateOp.valid, decide_eq_true_eq] at hv
        dsimp only [boolGateOpToU2]; omega
    | not d =>
        rw [hg] at hv; simp only [BoolGateOp.valid, decide_eq_true_eq] at hv
        dsimp only [boolGateOpToU2]; omega
    | and d₁ d₂ =>
        rw [hg] at hv
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
        dsimp only [boolGateOpToU2]; omega
    | or d₁ d₂ =>
        rw [hg] at hv
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
        dsimp only [boolGateOpToU2]; omega

/-- Exact semantic preservation of `boolCircuitDAGToU2`: on every `B.varCount`-bit input `z`,
`(boolCircuitDAGToU2 B).eval z = B.eval z`. -/
theorem boolCircuitDAGToU2_eval (B : BoolCircuitDAG) (hwf : B.WellFormed)
    (z : Word) (hz : z.length = B.varCount) :
    (boolCircuitDAGToU2 B).eval z = B.eval z := by
  have haux : ∀ (gs : List BoolGateOp) (acc : List Bool),
      (∀ g ∈ gs, match g with | .input idx => idx < B.varCount | _ => True) →
      evalB2Gates (gs.map (boolGateOpToU2 B.varCount)) (z ++ acc) =
        z ++ evalBoolGates z gs acc := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hgs
        have hg := hgs g List.mem_cons_self
        have hstep : (boolGateOpToU2 B.varCount g).op.eval
            (OracleCircuit.lookup (z ++ acc) (boolGateOpToU2 B.varCount g).lhs)
            (OracleCircuit.lookup (z ++ acc) (boolGateOpToU2 B.varCount g).rhs) =
            g.eval z acc := by
          cases g with
          | const0 =>
              dsimp only [boolGateOpToU2, BoolGateOp.eval]
              cases OracleCircuit.lookup (z ++ acc) 0 <;> decide
          | const1 =>
              dsimp only [boolGateOpToU2, BoolGateOp.eval]
              cases OracleCircuit.lookup (z ++ acc) 0 <;> decide
          | input idx =>
              have hidx : idx < z.length := by simpa [hz] using hg
              dsimp only [boolGateOpToU2, BoolGateOp.eval]
              rw [lookup_append_lt hidx, eval_andOp, Bool.and_self]
          | not d =>
              dsimp only [boolGateOpToU2, BoolGateOp.eval]
              rw [← hz, lookup_append_add z acc d]
              cases OracleCircuit.lookup acc d <;> decide
          | and d₁ d₂ =>
              dsimp only [boolGateOpToU2, BoolGateOp.eval]
              rw [← hz, lookup_append_add z acc d₁, lookup_append_add z acc d₂, eval_andOp]
          | or d₁ d₂ =>
              dsimp only [boolGateOpToU2, BoolGateOp.eval]
              rw [← hz, lookup_append_add z acc d₁, lookup_append_add z acc d₂, eval_orOp]
        simp only [List.map_cons, evalB2Gates, evalBoolGates, hstep]
        rw [List.append_assoc]
        exact ih (acc ++ [g.eval z acc]) (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
  have hgs_ok : ∀ g ∈ B.gates, match g with | .input idx => idx < B.varCount | _ => True := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have hv := hwf.2 ⟨i, hi⟩
    cases hgi : B.gates[i] with
    | input idx => rw [hgi] at hv; simpa [BoolGateOp.valid] using hv
    | const0 | const1 | not _ | and _ _ | or _ _ => trivial
  have htrace := haux B.gates [] hgs_ok
  simp only [List.append_nil] at htrace
  dsimp only [B2Circuit.eval, boolCircuitDAGToU2, BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace]
  rw [padInput_eq_self hz, htrace]
  dsimp only [B2Out.eval]
  rw [← hz, lookup_append_add z (evalBoolGates z B.gates []) (B.gates.length - 1)]
  simp

/-- **Iwama–Morizumi `5n - o(n)` Lower Bound on `BoolCircuitDAG`:**
Every well-formed `BoolCircuitDAG` on `n` variables computing `explicitSavickyZakFn n` has at least
`5 * (n - (2 * szDepParam n + 4)) - szDepParam n` gates. -/
theorem boolCircuitDAG_iwamaMorizumi02_five_n_lb (n : Nat) (B : BoolCircuitDAG)
    (hwf : B.WellFormed) (hvc : B.varCount = n)
    (hcomp : ∀ z, z.length = n → B.eval z = explicitSavickyZakFn n z) :
    5 * (n - (2 * szDepParam n + 4)) ≤ B.gates.length + szDepParam n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hwf' := boolCircuitDAGToU2_wellFormed B hwf (by omega)
    have hsi := boolCircuitDAGToU2_size_and_isU2 B
    have hlb := iwamaMorizumi02_explicit_five_n_lb n hwf' (by rw [hsi.1, hvc]) hsi.2.2
      (fun z hz => by rw [boolCircuitDAGToU2_eval B hwf z (by omega)]; exact hcomp z hz)
    rwa [hsi.2.1] at hlb

/-- **Asymptotic `5n - o(n)` Lower Bound on `BoolCircuitDAG`:**
For every rational `ε = ε_num / ε_den > 0`, there exists `N₀` such that for all `n ≥ N₀`, every
well-formed `BoolCircuitDAG` computing `explicitSavickyZakFn n` has
`(5 * ε_den - ε_num) * n ≤ ε_den * B.gates.length`. -/
theorem boolCircuitDAG_explicit_five_n_asymptotic {ε_num ε_den : Nat}
    (hnum : 1 ≤ ε_num) (hden : 1 ≤ ε_den) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ B : BoolCircuitDAG,
      B.WellFormed → B.varCount = n →
      (∀ z, z.length = n → B.eval z = explicitSavickyZakFn n z) →
      (5 * ε_den - ε_num) * n ≤ ε_den * B.gates.length := by
  obtain ⟨N₀, hN₀⟩ := iwamaMorizumi02_explicit_five_n_asymptotic hnum hden
  refine ⟨max N₀ 1, fun n hn B hwf hvc hcomp => ?_⟩
  have hpos : 1 ≤ B.varCount := by have := le_trans (le_max_right N₀ 1) hn; omega
  have hwf' := boolCircuitDAGToU2_wellFormed B hwf hpos
  have hsi := boolCircuitDAGToU2_size_and_isU2 B
  have hg := hN₀ n (le_trans (le_max_left _ _) hn) (boolCircuitDAGToU2 B) hwf'
    (by rw [hsi.1, hvc]) hsi.2.2
    (fun z hz => by rw [boolCircuitDAGToU2_eval B hwf z (by omega)]; exact hcomp z hz)
  rwa [hsi.2.1] at hg

/-! ## Section 3: Complexity-Barrier Bridges (`NaturalProofs`, `Algebrization`, `Pich VTC⁰/VNC¹`) -/

/-- **Bridge to Razborov–Rudich Natural Proofs & Aaronson–Wigderson Algebrization:**
Contrasts our unconditional linear-size explicit lower bounds on `OracleCircuit.Circuit`
(`5n - o(n)` gates and `15n - o(n)` encoded bit-size for `explicitSavickyZakFn`) against:
1. Razborov–Rudich's constructive natural-proofs barrier against PRF-scale circuit bit-sizes
   (`razborov_rudich_natural_proofs_barrier`) and `firstHardTable` anti-largeness;
2. The full three-barrier synthesis (`three_barriers_p_vs_np_synthesis`: relativization, natural
   proofs, and algebrization). -/
theorem unate5n_natural_proofs_and_algebrization_bridge :
    -- (1) Explicit `5n - o(n)` gate & `15n - o(n)` bit-size LB on oracle-free `OracleCircuit.Circuit`:
    (∀ (A : Word → Bool) (ε_num ε_den : Nat), 1 ≤ ε_num → 1 ≤ ε_den →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ c : OracleCircuit.Circuit,
        c.WellFormed → c.varCount = n → IsOracleFree c →
        (∀ z, z.length = n → OracleCircuit.evaluate A c z = explicitSavickyZakFn n z) →
        (5 * ε_den - ε_num) * n ≤ ε_den * c.gates.length ∧
        3 * (5 * ε_den - ε_num) * n ≤ ε_den * (OracleCircuit.encode c).length) ∧
    -- (2) Razborov–Rudich Natural Proofs Barrier & `firstHardTable` anti-largeness:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ LargeDensity (isFirstHardProp S) invDenom))) ∧
    -- (3) Aaronson–Wigderson Algebrization collapse & separation:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
        PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      (PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle))) := by
  have h3 := three_barriers_p_vs_np_synthesis
  exact ⟨fun A _ _ hnum hden => oracleCircuit_explicit_fifteen_n_bitSize_lb A hnum hden,
    ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
     fun S hS => firstHardTable_useful_yet_anti_large S hS⟩,
    ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩

/-- **Bridge to Pich's Bounded-Arithmetic Unprovability Hierarchy (`V⁰` vs. `VTC⁰` vs. `VNC¹`):**
Connects the exact `5n - o(n)` `BoolCircuitDAG` lower bound on `explicitSavickyZakFn` and tight
`Case 4.4.3.3` witness (`ΔSD = 10 = 5 · 2`) to `PichVTC0AndVNC1Unprovability`:
- `V⁰` unconditionally cannot prove witnessed circuit lower bounds for `BoolCircuitDAG`s right at
  the linear threshold `5 * n + 1` gates (`v0_vtc0_vnc1_unconditional_witnessing_contrast`);
- `VTC⁰` and `VNC¹` witnessed lower bounds collapse polynomial-size `BoolCircuitDAG`s to `TC⁰`
  and `NC¹` respectively, while truth-table lower bounds in `VTC⁰`/`VNC¹` are blocked by
  `TC0PRF`/`NC1PRF`s. -/
theorem unate5n_pich_bounded_arithmetic_bridge :
    -- (1) Explicit `5n - o(n)` lower bound on `BoolCircuitDAG` (with exact tight `Case 4.4.3.3` witness):
    ((∀ ε_num ε_den : Nat, 1 ≤ ε_num → 1 ≤ ε_den →
        ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ B : BoolCircuitDAG,
          B.WellFormed → B.varCount = n →
          (∀ z, z.length = n → B.eval z = explicitSavickyZakFn n z) →
          (5 * ε_den - ε_num) * n ≤ ε_den * B.gates.length) ∧
      (sdMeasure case4433_tight_witness_reduced + 10 =
        sdMeasure case4433_tight_witness_circuit)) ∧
    -- (2) Unconditional `V⁰` impossibility at `5 * n + 1` `BoolCircuitDAG` gates & `VTC⁰`/`VNC¹` collapse:
    ((∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
      (∀ lenTerm fBit,
        VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
        ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
          InTC0 L) ∧
      (∀ lenTerm fBit,
        VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
        ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
          InNC1 L)) := by
  have hp := v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨⟨fun _ _ hnum hden => boolCircuitDAG_explicit_five_n_asymptotic hnum hden,
      case4433_tight_witness_delta_sd.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩⟩

/-! ## Section 4: Unconditional Master Atlas & Isolated `Consistent Peano` Capstone -/

/-- **Unconditional Master Atlas (`unate_5n_lower_bound_and_explicit_k_mixed_atlas`):**
Packages the entire formalization of Lachish–Raz (*STOC* 2001) and Iwama–Morizumi (*MFCS* 2002)
without any unproved assumptions or consistency hypotheses:
1. Explicit `k`-mixed and strongly `2`-dependent Boolean family (`savickyZakWS_isKMixed`,
   `explicitSavickyZakFn_stronglyTwoDependent`, `szDepParam_is_little_o`) with concrete witnesses
   (`twoDep4Fn_isTwoDependent`, `savickyZakWS_concrete_witness`);
2. Complete `U_2` lower-bound ladder (`3n - 3 < 4n - 9 < 4.5n - o(n) < 5n - o(n)`) with symmetric
   vs. `2`-dependent separation (`unate_basis_explicit_lb_ladder`) and executable tight `Case 4.4.3.3`
   witness (`case4433_tight_witness_delta_sd`);
3. Exact 1-to-1 cross-model transfer to `OracleCircuit.Circuit` (`5n - o(n)` gates / `15n - o(n)`
   bits) and `BoolCircuitDAG` (`5n - o(n)` gates);
4. Full unconditional bridges to `NaturalProofsBarrier`, `AlgebrizationBarrier`, and
   `PichVTC0AndVNC1Unprovability`. -/
theorem unate_5n_lower_bound_and_explicit_k_mixed_atlas :
    -- (1) Explicit `k`-mixed / strongly `2`-dependent core & concrete witnesses:
    ((∀ n : Nat, IsStronglyTwoDependent n (szDepParam n) (explicitSavickyZakFn n)) ∧
      (∀ ε_num ε_den : Nat, 1 ≤ ε_num → 1 ≤ ε_den →
        ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ε_den * szDepParam n ≤ ε_num * n) ∧
      IsTwoDependent 4 twoDep4Fn) ∧
    -- (2) General `U_2` `4.5n` & `5n` theorems for any `(n, k)`-strongly `2`-dependent function:
    ((∀ (n k : Nat) (f : Word → Bool), 2 ≤ k → IsStronglyTwoDependent n k f →
        ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.IsU2 →
          (∀ z, z.length = n → C.eval z = f z) →
          9 * (n - (2 * k + 4)) ≤ 2 * C.size + 2 * k ∧
          5 * (n - (2 * k + 4)) ≤ C.size + k) ∧
      (case4433_tight_witness_circuit.WellFormed ∧
        case4433_tight_witness_circuit.IsU2 ∧
        case4433_tight_witness_reduced.WellFormed ∧
        case4433_tight_witness_reduced.IsU2 ∧
        sdMeasure case4433_tight_witness_reduced + 10 =
          sdMeasure case4433_tight_witness_circuit)) ∧
    -- (3) `U_2` ladder (`3n - 3 < 4n - 9 < 4.5n < 5n`) & symmetric separation:
    ((∀ n r : Nat, r < 3 → ∀ C : U2Circuit n, C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : U2Circuit n,
        C.Computes (explicitSavickyZakFn n) →
        9 * n < 2 * C.size ∧ 4 * n < C.size ∧ (parityU2Circuit n).size < C.size) ∧
      (∀ n : Nat, 2 ≤ n → ∀ s : Nat → Bool, ¬ IsTwoDependent n (symFn s))) ∧
    -- (4) Cross-model `OracleCircuit.Circuit` & `BoolCircuitDAG` `5n - o(n)` transfer + barrier bridges:
    ((∀ (A : Word → Bool) (n : Nat) (c : OracleCircuit.Circuit),
        c.WellFormed → c.varCount = n → IsOracleFree c →
        (∀ z, z.length = n → OracleCircuit.evaluate A c z = explicitSavickyZakFn n z) →
        5 * (n - (2 * szDepParam n + 4)) ≤ c.gates.length + szDepParam n) ∧
      (∀ (n : Nat) (B : BoolCircuitDAG),
        B.WellFormed → B.varCount = n →
        (∀ z, z.length = n → B.eval z = explicitSavickyZakFn n z) →
        5 * (n - (2 * szDepParam n + 4)) ≤ B.gates.length + szDepParam n) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) := by
  have hw := case4433_tight_witness_delta_sd
  have hnb := unate5n_natural_proofs_and_algebrization_bridge
  have hpb := unate5n_pich_bounded_arithmetic_bridge
  exact ⟨⟨explicitSavickyZakFn_stronglyTwoDependent,
      fun _ _ hnum hden => szDepParam_is_little_o hnum hden,
      twoDep4Fn_isTwoDependent⟩,
    ⟨fun n k f hk hstd C hwf hvc hu hcomp =>
        ⟨lachishRaz01_stronglyTwoDep_fourPointFive_n_lb hk hstd hwf hvc hu hcomp,
         iwamaMorizumi02_stronglyTwoDep_five_n_lb hk hstd hwf hvc hu hcomp⟩,
     ⟨hw.1, hw.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun n r hr C hcomp => zwick91_four_n_lower_bound n r hr C hcomp,
     u2Circuit_beats_zwick91_and_parity,
     fun n hn s => symFn_not_twoDependent hn s⟩,
    ⟨fun A n c hwf hvc hfree hcomp => oracleCircuit_iwamaMorizumi02_five_n_lb A n c hwf hvc hfree hcomp,
     fun n B hwf hvc hcomp => boolCircuitDAG_iwamaMorizumi02_five_n_lb n B hwf hvc hcomp,
     hnb.2.1.1,
     hpb.2.1⟩⟩

/-- **Isolated `Consistent Peano` Grand Barrier Synthesis Capstone
(`unate5n_grand_barrier_synthesis_capstone`):**
The sole theorem in this four-module formalization taking the `[FFL.Entailment.Consistent Peano]`
typeclass assumption, uniting the unconditional `5n - o(n)` unate-basis gate-elimination atlas
(`unate_5n_lower_bound_and_explicit_k_mixed_atlas`) with `GrandBarrierSynthesis`'s seven-way
`¬ InP satWord` equivalence and four-barrier escape-route panorama. -/
theorem unate5n_grand_barrier_synthesis_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Explicit `5n - o(n)` `U_2` / `OracleCircuit.Circuit` / `BoolCircuitDAG` lower bounds:
    ((∀ n : Nat, ∀ C : U2Circuit n, C.Computes (explicitSavickyZakFn n) →
        5 * (n - (2 * szDepParam n + 4)) ≤ C.size + szDepParam n) ∧
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ C : U2Circuit n,
        C.Computes (explicitSavickyZakFn n) →
        9 * n < 2 * C.size ∧ 4 * n < C.size ∧ (parityU2Circuit n).size < C.size) ∧
      (∀ (n : Nat) (B : BoolCircuitDAG),
        B.WellFormed → B.varCount = n →
        (∀ z, z.length = n → B.eval z = explicitSavickyZakFn n z) →
        5 * (n - (2 * szDepParam n + 4)) ≤ B.gates.length + szDepParam n) ∧
      sdMeasure case4433_tight_witness_reduced + 10 =
        sdMeasure case4433_tight_witness_circuit) ∧
    -- (2) Seven-way `¬ InP satWord` equivalence (neutral on `P vs. NP`):
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    -- (3) Four-barrier synthesis under `Consistent Peano` (relativization + `PA`-unprovability,
    -- natural proofs, indirect-diagonalization ceiling, and Williams `n + G` frontier):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have h7 := seven_way_not_inP_satWord_equivalence
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨⟨u2Circuit_iwamaMorizumi02_five_n_lb,
      u2Circuit_beats_zwick91_and_parity,
      boolCircuitDAG_iwamaMorizumi02_five_n_lb,
      case4433_tight_witness_delta_sd.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h7.1, h7.2.2.2.2.2⟩,
    ⟨⟨h4.1.1.1, h4.1.1.2.2.2.2.2.2⟩, h4.2.1.1, h4.2.2.2.1⟩⟩

end PNP.Unate5nLowerBoundAndExplicitKMixedAtlas
