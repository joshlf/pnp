/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Zwick91FourNCircuitLowerBoundTheorem
import PNP.AC0ParityLowerBound
import PNP.NearMaxCircuitAndLinearBounds
import PNP.SpiraFormulaBalancing
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Symmetric Circuit Lower Bounds Atlas — Zwick (1991) `4n - 9` Over `U_2`

This atlas module unifies the formalization of Uri Zwick's unconditional `4n - O(1)` circuit
lower bound over the unate dyadic basis `U_2 = B_2 \ {⊕, ≡}` (*SIAM J. Comput.* 20(3):545–564,
1991, `doi:10.1137/0220032`) with four published circuit-complexity modules in `PNP`:

1. **`PNP.AC0ParityLowerBound`:** Connects `parityWord` and `parity`, contrasting the
   super-polynomial `AC⁰` lower bound (`parity_not_in_AC0`) against exact linear fan-in-2
   complexity (`n - 1` over `B_2`, `3n - 3` over `U_2`) and Zwick's strictly higher `4n - 9`
   `U_2` lower bound for `MOD_3^r`.
2. **`PNP.NearMaxCircuitAndLinearBounds`:** Bridges Zwick's `4n - 9` `U_2` bound to Schnorr's
   `2n - 3` `B_2` lower bound (`b2_gate_elim_mod3Target`), the `3n - 3` `U_2` parity lower
   bound (`u2_parity_three_n_bound`), Shannon's near-maximal `2^n / (8n)` non-constructive
   slice (`b2_shannon_near_max_slice`), and the linear local-potential barrier
   (`gate_elimination_potential_barrier`).
3. **`PNP.SpiraFormulaBalancing`:** Pairs arbitrary-depth linear-size `U_2` DAG circuit lower
   bounds (`≥ 4n - 9`) with Spira's universal logarithmic-depth formula-balancing upper bound
   (`bEval_spiraBalance`, `bDepth_spiraBalance_le`, `bSize_spiraBalance_le`) for fan-out-1
   Boolean formulas (`BForm`).
4. **`PNP.ThresholdAndNaturalProofsFrontier`:** Contrasts depth-2 `TC⁰` threshold circuits
   computing `PARITY` in `≤ 2n + 3` gates (`parity_separates_TC0_from_AC0_3`) against the exact
   `3n - 3` `U_2` gate count for `PARITY` and the `4n - 9` `U_2` lower bound for `MOD_3^r`.

## Scope and Honest Caveats

- **Exact constant:** The unconditional lower bound proved here is `4 * n - 9` for all `n : Nat`
  (nontrivial for `n ≥ 3`, strictly exceeding `3n` for `n ≥ 10`, and strictly exceeding
  `PARITY_n`'s exact `U_2` complexity `3n - 3` for all `n ≥ 7`). The `n = 3` base bound
  (`zwickPotential ≥ 3`, `size ≥ 4`) is sharp, witnessed by `maj3U2Circuit`.
- **Exact basis:** The lower bound applies strictly to the unate dyadic basis
  `U_2 = B_2 \ {⊕, ≡}` (all 14 non-parity binary Boolean operations, equivalent to `{∧, ∨}` with
  arbitrary wire negations). Over the full binary basis `B_2`, `mod3B2Circuit` computes
  `MOD_3^r` in `≤ 4 * n` gates (`≤ 4 * n - 2` for `n ≥ 1`), and the strongest lower bound in
  this chain over `B_2` is Schnorr's `2 * n - 3` (`b2_gate_elim_mod3Target`).
- **Exact symmetric family:** The `4n - 9` lower bound applies to every symmetric Boolean
  function `symFn s` whose spectrum `s : Nat → Bool` satisfies `ZwickSpectrum n s` (avoiding
  subwords `000`, `111`, `0101`, `1010` on `{0, …, n}`), which includes `MOD_3^0`, `MOD_3^1`,
  `MOD_3^2`, and `bit1SumFn` (`(bitSum z / 2) % 2 = 0`). Standard threshold functions `Th_k^n`
  with constant runs of length `≥ 3` are outside `ZwickSpectrum n` for `n ≥ 4`.
- **Out of scope:** Subsequent improvements beyond `4n` over `U_2` — such as Lachish–Raz (2001)
  `4.5n - o(n)` and Iwama–Morizumi (2002) `5n - o(n)` — as well as post-Blum `B_2` improvements
  such as Find–Golovnev–Hirsch–Kulikov (2016) `(3 + 1/86)n` and Li–Yang (2022) `3.1n` are
  explicitly out of scope of this Zwick (1991) package.
-/

namespace PNP.Zwick91.Atlas

open PNP.FregeTreeAndDepth
open PNP.NearMaxCircuitAndLinearBounds
open PNP.AC0ParityLowerBound
open PNP.SpiraFormulaBalancing
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Zwick91

/-! ## Section 1: Bridge to `AC0ParityLowerBound` -/

/-- `AC0ParityLowerBound.parityWord` agrees pointwise with `NearMaxCircuitAndLinearBounds.parity`. -/
theorem parityWord_eq_parity (xs : OracleCircuit.Word) : parityWord xs = parity xs := by
  have haux : ∀ (acc : Bool) (ys : OracleCircuit.Word), ys.foldl xor acc = xor acc (parity ys) := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp [parity]
    | cons b rest ih =>
        simp only [List.foldl_cons, parity, ih, Bool.xor_assoc]
  simpa [parityWord] using haux false xs

/-- **Bridge 1 (`AC⁰` vs. `U_2` and `B_2` on `PARITY` and `MOD_3^r`):**
`PARITY` has no polynomial-size constant-depth `AC⁰` circuit family (`parity_not_in_AC0`),
yet is computed exactly in `n - 1` `B_2` gates and `3 * n - 3` `U_2` gates; meanwhile
`MOD_3^r` requires at least `4 * n - 9` `U_2` gates (strictly more than `PARITY` for `n ≥ 7`). -/
theorem bridge_ac0_vs_u2_b2_parity_and_mod3 :
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = parity x)) ∧
    (∀ n, (parityB2Circuit n).WellFormed ∧ (parityB2Circuit n).size = n - 1 ∧
      ∀ z, z.length = n → (parityB2Circuit n).eval z = parity z) ∧
    (∀ n, (parityU2Circuit n).size = 3 * n - 3 ∧ (parityU2Circuit n).Computes parity) ∧
    (∀ n r, 7 ≤ n → r < 3 → ∀ C : U2Circuit n, C.Computes (mod3Fn r) →
      (parityU2Circuit n).size < C.size) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d A k C hwf hvc hd hsz hcomp
    apply parity_not_in_AC0 d A k C hwf hvc hd hsz
    intro n x hx
    rw [hcomp n x hx, parityWord_eq_parity]
  · intro n
    have h := parityB2Circuit_spec n
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro n
    exact ⟨parityU2Circuit_size n, parityU2Circuit_computes n⟩
  · intro n r hn hr C hC
    exact zwick91_mod3_strictly_harder_than_parity_over_u2 n r hn hr C hC

/-! ## Section 2: Bridge to `NearMaxCircuitAndLinearBounds` -/

/-- **Bridge 2 (`NearMaxCircuitAndLinearBounds` Linear/Shannon Hierarchy & Potential Barrier):**
Unifies the published `B_2` (`2n - 3`), `U_2` parity (`3n - 3`), and Zwick `U_2` `MOD_3^r`
(`4n - 9`) gate-elimination bounds with Shannon's near-maximal `2^n / (8n)` non-constructive
lower bound and the `kStep * n + b₀` barrier for local gate-elimination potentials. -/
theorem bridge_near_max_and_gate_elim_hierarchy :
    (∀ n r, r < 3 → ∀ C : U2Circuit n, C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
    (∀ n, ∀ C : B2Circuit, C.WellFormed → C.IsU2 → ComputesB2Slice C parity n →
      3 * n - 3 ≤ C.size) ∧
    (∀ n r, r < 3 → ∀ C : B2Circuit, C.WellFormed → C.varCount = n →
      (∀ z, z.length = n → C.eval z = mod3Target r z) → 2 * n - 3 ≤ C.size) ∧
    (∀ n G, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (firstHardB2Table n G)) n G) ∧
    (∀ {S : Type} (P : LocalElimPotential S) (s₀ : S) {L : Nat},
      L ≤ P.circuitSize s₀ → L ≤ P.kStep * P.vars s₀ + P.b₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r hr C hC
    exact zwick91_four_n_lower_bound n r hr C hC
  · intro n C hwf hu hcomp
    exact u2_parity_three_n_bound n C hwf hu hcomp
  · intro n r hr C hwf hvc hcomp
    exact b2_gate_elim_mod3Target n r hr C hwf hvc hcomp
  · intro n G hn hG
    exact b2_shannon_near_max_slice hn hG
  · intro S P s₀ L hL
    exact (gate_elimination_potential_barrier P s₀ hL).2.2

/-! ## Section 3: Bridge to `SpiraFormulaBalancing` -/

/-- **Bridge 3 (`SpiraFormulaBalancing` vs. `U_2` DAG Circuits):**
Every fan-out-1 Boolean formula `φ : BForm` can be rebalanced semantically into logarithmic
depth `≤ 6 * Nat.log2 (φ.bSize + 2) + 4` with quartic size blowup `≤ 6 * (φ.bSize + 1) ^ 4`,
while arbitrary-depth fan-in-2 `U_2` DAG circuits for `ZwickSpectrum` symmetric functions
(`MOD_3^r`, `bit1SumFn`) still require at least `4 * n - 9` gates. -/
theorem bridge_spira_formula_balancing_vs_u2_dags :
    (∀ (φ : BForm),
      (∀ ρ, (spiraBalance φ).bEval ρ = φ.bEval ρ) ∧
      (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 ∧
      (spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4) ∧
    (∀ (n : Nat) (s : Nat → Bool), ZwickSpectrum n s →
      ∀ C : U2Circuit n, C.Computes (symFn s) → 4 * n - 9 ≤ C.size) := by
  refine ⟨fun φ => ⟨fun ρ => bEval_spiraBalance ρ φ,
      bDepth_spiraBalance_le φ, bSize_spiraBalance_le φ⟩,
    fun n s hz C hC => zwick91_general_symmetric_four_n_lower_bound n s hz C hC⟩

/-! ## Section 4: Bridge to `ThresholdAndNaturalProofsFrontier` -/

/-- **Bridge 4 (`TC⁰` Threshold Circuits vs. `U_2` Unate Fan-in-2 Circuits):**
`PARITY` lies in depth-2 `TC⁰` with `≤ 2n + 3` threshold gates of weight `≤ 1` and separates
`TC⁰` from `AC⁰[3]`, while in the unate fan-in-2 basis `U_2` `PARITY` costs exactly `3n - 3`
gates and `MOD_3^r` requires `≥ 4n - 9` gates (`≤ 6n` upper bound). -/
theorem bridge_tc0_threshold_vs_u2_unate :
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (∀ n, (parityTC0Circuit n).WellFormed ∧ (parityTC0Circuit n).depth = 2 ∧
      (parityTC0Circuit n).gates.length ≤ 2 * n + 3 ∧
      ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (parityTC0Circuit n).eval x = parity x) ∧
    (∀ n, (parityU2Circuit n).size = 3 * n - 3 ∧ (parityU2Circuit n).Computes parity ∧
      ∀ C : U2Circuit n, C.Computes parity → 3 * n - 3 ≤ C.size) ∧
    (∀ n r, r < 3 → (mod3U2Circuit n r).size ≤ 6 * n ∧
      (mod3U2Circuit n r).Computes (mod3Fn r) ∧
      ∀ C : U2Circuit n, C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size) := by
  have hsep := parity_separates_TC0_from_AC0_3
  refine ⟨⟨hsep.1, hsep.2.1⟩, ?_, u2_parity_exact_complexity, mod3_u2_linear_tightness⟩
  intro n
  have htc := hsep.2.2 n
  refine ⟨htc.1, htc.2.1, htc.2.2.1, fun x hx => ?_⟩
  rw [htc.2.2.2.2 x hx, parityWord_eq_parity]

/-! ## Section 5: Unified Zwick (1991) Symmetric Circuit Lower-Bound Capstone Atlas -/

/-- **Unified Zwick (1991) Symmetric Circuit Lower-Bound Atlas (`symmetric_circuit_lb_zwick91_atlas`):**
Packages the complete 4-module Zwick (1991) formalization and its bridges to all four published
`PNP` circuit-complexity modules:
1. Unconditional `4 * n - 9` `U_2` lower bound for every `ZwickSpectrum n s` symmetric function
   (including `MOD_3^r` for `r < 3` and `bit1SumFn`), breaking `3 * n` for `n ≥ 10`.
2. Sharpness of the `n = 3` base bound (`maj3U2Circuit`: `size = 4`, `zwickPotential = 3`).
3. Constructive linear-size `MOD_3^r` upper bounds (`≤ 6 * n` in `U_2`, `≤ 4 * n` in `B_2`) and
   exact `PARITY_n` complexity (`3 * n - 3` in `U_2`, `n - 1` in `B_2`), separating `MOD_3^r`
   from `PARITY_n` over `U_2` for all `n ≥ 7`.
4. Live cross-module bridges to `AC0ParityLowerBound`, `NearMaxCircuitAndLinearBounds`,
   `SpiraFormulaBalancing`, and `ThresholdAndNaturalProofsFrontier`. -/
theorem symmetric_circuit_lb_zwick91_atlas :
    (∀ n r, r < 3 → ∀ C : U2Circuit n, C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
    (∀ n r, 10 ≤ n → r < 3 → ∀ C : U2Circuit n, C.Computes (mod3Fn r) → 3 * n < C.size) ∧
    (∀ n s, ZwickSpectrum n s → ∀ C : U2Circuit n, C.Computes (symFn s) → 4 * n - 9 ≤ C.size) ∧
    (∀ n, ∀ C : U2Circuit n, C.Computes bit1SumFn → 4 * n - 9 ≤ C.size) ∧
    (maj3U2Circuit.size = 4 ∧ zwickPotential maj3U2Circuit.circuit = 3 ∧
      maj3U2Circuit.Computes maj3Fn) ∧
    (∀ n r, r < 3 →
      (mod3U2Circuit n r).size ≤ 6 * n ∧ (mod3U2Circuit n r).Computes (mod3Fn r) ∧
      (mod3B2Circuit n r).WellFormed ∧ (mod3B2Circuit n r).size ≤ 4 * n ∧
      ∀ z, z.length = n → (mod3B2Circuit n r).eval z = mod3Fn r z) ∧
    (∀ n, (parityU2Circuit n).size = 3 * n - 3 ∧ (parityU2Circuit n).Computes parity ∧
      (parityB2Circuit n).WellFormed ∧ (parityB2Circuit n).size = n - 1 ∧
      ∀ z, z.length = n → (parityB2Circuit n).eval z = parity z) ∧
    (∀ n r, 7 ≤ n → r < 3 → ∀ C : U2Circuit n, C.Computes (mod3Fn r) →
      (parityU2Circuit n).size < C.size) ∧
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (∀ φ : BForm, (∀ ρ, (spiraBalance φ).bEval ρ = φ.bEval ρ) ∧
      (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4) ∧
    (∀ n G, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (firstHardB2Table n G)) n G) := by
  refine ⟨zwick91_four_n_lower_bound, zwick91_beats_blum_3n,
    zwick91_general_symmetric_four_n_lower_bound, zwick91_bit1Sum_four_n_lower_bound,
    maj3U2Circuit_spec, ?_, ?_, zwick91_mod3_strictly_harder_than_parity_over_u2,
    ⟨parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1⟩,
    fun φ => ⟨fun ρ => bEval_spiraBalance ρ φ, bDepth_spiraBalance_le φ⟩,
    fun n G hn hG => b2_shannon_near_max_slice hn hG⟩
  · intro n r hr
    have hb := mod3B2Circuit_spec n r hr
    exact ⟨mod3U2Circuit_size_le n r, mod3U2Circuit_computes n r hr,
      hb.1, hb.2.2.1, hb.2.2.2⟩
  · intro n
    have hp := parityB2Circuit_spec n
    exact ⟨parityU2Circuit_size n, parityU2Circuit_computes n,
      hp.1, hp.2.2.1, hp.2.2.2⟩

end PNP.Zwick91.Atlas
