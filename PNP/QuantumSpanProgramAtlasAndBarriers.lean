/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumSpanProgramDualityCore
import PNP.ReichardtTwoReflectionsUpperBound
import PNP.BelovsLearningGraphsAndFormulaUB
import PNP.BBCMWQuantumQueryPolyCore
import PNP.BBCMWQuantumVsDetQueryTheorem
import PNP.PudlakSgallSpanProgramCore
import PNP.Gal01SpanSizeCharCore
import PNP.StronglyExpMonotoneSpanAtlas
import PNP.DinurMeirTopDownFormulaDepth
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Quantum Span Programs, the Adversary Bound, Learning Graphs, and Their Barriers

This atlas connects the three modules on quantum span programs to the quantum query, classical
span program, formula-size, and barrier developments elsewhere in this library.

1. **`PNP.QuantumSpanProgramDualityCore`.** Span programs over `ℝ` and `ℂ` with witness sizes;
   Reichardt's equivalence between span programs and dual adversary solutions; weak duality
   `ADV^± ≤ wsize`; the ceiling `ADV^± ≤ n`; the `2d × 2m` realification guard; and the tight
   pair `ADV^±(OR_n) ≥ √n`, `wsize(OR_n) ≤ √n`.
2. **`PNP.ReichardtTwoReflectionsUpperBound`.** The two-reflections walk `U_x = R_x R_Δ`, its
   spectral-free telescoping analysis, and the bounded-error algorithm with walk length
   `≤ 4 W + 8` for every span program of witness size `W`.
3. **`PNP.BelovsLearningGraphsAndFormulaUB`.** The Reichardt–Špalek formula compiler
   (`wsize ≤ √L`), hence `Q(φ) = O(√L)` and `L(f) ≥ ADV^±(f)²`; Belovs's learning graphs, the
   cut identity, `ADV^± ≤ LG` over any alphabet, `Q = O(LG)` for Boolean inputs, and Belovs's
   element-distinctness learning graph giving `ADV^±(ED_n) ≤ 7 ⌈n^{2/3}⌉`.

The bridges are `bridge_reflection_is_query_oracle` (to `BBCMWQuantumQueryPolyCore` and
`BBCMWQuantumVsDetQueryTheorem`: the input reflection is a sign oracle whose entries have degree
`≤ 1`, so the polynomial method applies to it), `bridge_or_tight` (the four quantum measures of
`OR_n` coincide at `√n`), `bridge_quantum_vs_classical_span` (to `PudlakSgallSpanProgramCore`,
`Gal01SpanSizeCharCore`, and `StronglyExpMonotoneSpanAtlas`: classical span-program size is linear
in formula size while quantum witness size is its square root), and
`bridge_formula_size_ceiling` (to `DinurMeirTopDownFormulaDepth` and `NaturalProofsBarrier`: the
adversary formula-size bound is capped at `n²`). The unconditional package is
`quantum_span_program_atlas`. Only `bridge_peano_barrier` and the capstone
`quantum_span_program_capstone` assume the consistency of Peano arithmetic, which they use solely
through `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Scope

All query statements are relativizing: they hold for every oracle input and say nothing about
uniform complexity classes, so they give no separation of `P` from `NP`. The formula-size lower
bound `L(f) ≥ ADV^±(f)²` never exceeds `n²` (`bridge_formula_size_ceiling`), well below the
`n^{3 - o(1)}` bounds known for explicit functions. Strong duality for the adversary bound and
the composition theorem for `ADV^±` are not formalized, and the element-distinctness bound
`ADV^±(ED_n) ≤ 7 ⌈n^{2/3}⌉` is not compiled into a symbol-query algorithm; see the scope
sections of the three modules.
-/

namespace PNP.QuantumSpanProgramAtlasAndBarriers

open PNP.QuantumSpanProgramDualityCore
open PNP.ReichardtTwoReflectionsUpperBound
open PNP.BelovsLearningGraphsAndFormulaUB

/-! ## Bridge 1: The Input Reflection Is a Query Oracle -/

/-- The sign `±1` by which the input reflection acts on coordinate `c`. -/
def reflSign {n : ℕ} {ι J : Type} (P : SpanProgram ℝ (Fin n) Bool ι J) (x : Fin n → Bool)
    (c : Option J) : ℝ :=
  if colAvail P x c then 1 else -1

/-- The sign of every coordinate of the input reflection is a polynomial of degree `≤ 1` in the
input bits. -/
theorem reflSign_degLe {n : ℕ} {ι J : Type} [Fintype ι] [Fintype J] (P : SpanProgram ℝ (Fin n) Bool ι J)
    (c : Option J) :
    PNP.BBCMWQuantumQueryPolyCore.DegLe ℝ (fun x => reflSign P x c) 1 := by
  open PNP.BBCMWQuantumQueryPolyCore in
  have hconst : DegLe ℝ (fun _ : Fin n → Bool => (1 : ℝ)) 1 := (degLe_const 1).mono_deg (by omega)
  cases c with
  | none =>
    refine hconst.congr fun x => ?_
    simp [reflSign, colAvail_none P x]
  | some j =>
    cases hl : P.label j with
    | none =>
      refine hconst.congr fun x => ?_
      have : colAvail P x (some j) :=
        (colAvail_some P x j).2 (P.avail_of_label_none hl x)
      simp [reflSign, this]
    | some p =>
      obtain ⟨i, a⟩ := p
      have hav : ∀ x, colAvail P x (some j) ↔ x i = a := fun x =>
        (colAvail_some P x j).trans (P.avail_of_label_some hl x)
      cases a with
      | true =>
        refine (((degLe_bit i).const_mul 2).sub hconst).congr fun x => ?_
        simp only [reflSign, hav]
        cases x i <;> norm_num [bitVal]
      | false =>
        refine (((degLe_not_bit i).const_mul 2).sub hconst).congr fun x => ?_
        simp only [reflSign, hav]
        cases x i <;> norm_num [bitVal]

/-- **The input reflection is a query oracle.**
1. The reflection `R_x` of the two-reflections walk multiplies coordinate `c` by the sign
   `reflSign P x c`, the only input-dependent operation of the algorithm.
2. Each sign is a degree-`≤ 1` polynomial in the input bits, as required of oracle entries by
   the polynomial method of `BBCMWQuantumQueryPolyCore`.
3. That method gives `deg_{1/3}(f) ≤ 2 Q_2(f)` for every Boolean function.
4. For partial functions there is no polynomial relation: the Deutsch–Jozsa problem has a
   one-query exact quantum algorithm while deterministic decision trees need `m + 1` queries
   (`BBCMWQuantumVsDetQueryTheorem`). -/
theorem bridge_reflection_is_query_oracle :
    (∀ {n : ℕ} {ι J : Type} [Fintype ι] [Fintype J] (P : SpanProgram ℝ (Fin n) Bool ι J)
      (x : Fin n → Bool) (z : Space J) (c : Option J),
        reflInput P x z c = reflSign P x c * z c) ∧
    (∀ {n : ℕ} {ι J : Type} [Fintype ι] [Fintype J] (P : SpanProgram ℝ (Fin n) Bool ι J)
      (c : Option J),
      PNP.BBCMWQuantumQueryPolyCore.DegLe ℝ (fun x => reflSign P x c) 1) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool) (T : ℕ),
      PNP.BBCMWQuantumQueryPolyCore.Q2Le f T →
        PNP.BBCMWQuantumQueryPolyCore.approxDeg f ≤ 2 * T) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m), (PNP.BBCMWQuantumVsDetQueryTheorem.djAlgorithm m hm).T = 1) := by
  refine ⟨fun P x z c => ?_, fun P c => reflSign_degLe P c,
    fun f T h => PNP.BBCMWQuantumQueryPolyCore.approxDeg_le_two_mul_of_boundedError h,
    fun m hm => (PNP.BBCMWQuantumVsDetQueryTheorem.dj_separation hm).1⟩
  rw [reflInput_apply]
  unfold reflSign
  split_ifs <;> simp

/-! ## Bridge 2: `OR_n` Is Tight at `√n` -/

/-- **The quantum measures of `OR_n` coincide at `√n`.**
1. `ADV^±(OR_n) ≥ √n` (star adversary certificate).
2. Every adversary certificate for `OR_n` has ratio `≤ √n` (learning graph `orLG`).
3. A span program of witness size `√n` gives a bounded-error algorithm with walk length
   `≤ 4 √n + 8` (Grover search in span-program form).
4. Every formula for `OR_n` has at least `n` leaves. -/
theorem bridge_or_tight {n : ℕ} (hn : 0 < n) :
    AdvLowerBound (orFn n) (Real.sqrt n) ∧
    (∀ r, AdvLowerBound (orFn n) r → r ≤ Real.sqrt n) ∧
    (∃ (c : ℝ) (T : ℕ), (T : ℝ) ≤ 4 * Real.sqrt n + 8 ∧ ∀ x,
      (orFn n x = true → 3 / 4 ≤ accProb ((orProg n).scale c) (scaleOf (Real.sqrt n)) x T) ∧
      (orFn n x = false → accProb ((orProg n).scale c) (scaleOf (Real.sqrt n)) x T ≤ 1 / 4)) ∧
    (∀ φ : Formula (Fin n), (∀ x, φ.eval x = orFn n x) → (n : ℝ) ≤ φ.leaves) := by
  refine ⟨orFn_advLowerBound hn, fun r hr => orLG_adv_le hn hr, ?_,
    fun φ hφ => orFn_formula_leaves hn φ hφ⟩
  obtain ⟨c, _, hP⟩ := orProg_balanced hn
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨T, hT, hc⟩ := reflection_algorithm_query_bound hpos hP
  exact ⟨c, T, hT, hc⟩

/-! ## Bridge 3: Quantum Witness Size versus Classical Span-Program Size -/

/-- **Quantum versus classical span programs on formulas.**
1. Every formula `φ` over a field compiles to a classical (Karchmer–Wigderson) span program of
   size `≤ L(φ)` (`PudlakSgallSpanProgramCore`).
2. Every formula has a quantum span program (dual adversary solution) of witness size
   `√L(φ)`, quadratically smaller.
3. Monotone span-program size equals linear secret-sharing size (`Gal01SpanSizeCharCore`), and
   the Pitassi–Robere rank-measure package of `StronglyExpMonotoneSpanAtlas` holds; neither
   classical measure is bounded by the quantum witness size. -/
theorem bridge_quantum_vs_classical_span :
    (∀ (F : Type) [Field F] {n : ℕ} (φ : PNP.PudlakSgallSpanProgramCore.BoolFormula n),
      (PNP.PudlakSgallSpanProgramCore.compileBoolFormulaToSP F φ).size ≤ φ.leafCount) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (φ : Formula V),
      ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → ℝ),
        DualWithin φ.eval u (Real.sqrt φ.leaves) (Real.sqrt φ.leaves)) ∧
    (∀ (F : Type) [Field F] {n : ℕ} {f : (Fin n → Bool) → Bool},
      PNP.Gal01SpanSizeCharCore.IsValidAccessStructure f →
        PNP.Gal01SpanSizeCharCore.minLSSSSize F f = PNP.Gal01SpanSizeCharCore.minMSPSize F f) ∧
    PNP.StronglyExpMonotoneSpanAtlas.PitassiRobereAtlas :=
  ⟨fun F _ _ φ => (PNP.PudlakSgallSpanProgramCore.compileBoolFormulaToSP_spec F φ).1,
    fun φ => φ.exists_dual_sqrt,
    fun _ _ _ _ hf => PNP.Gal01SpanSizeCharCore.minLSSSSize_eq_minMSPSize hf,
    PNP.StronglyExpMonotoneSpanAtlas.pitassi_robere_atlas⟩

/-! ## Bridge 4: The `n²` Ceiling of Adversary Formula-Size Bounds -/

/-- **Adversary formula-size bounds stop at `n²`.**
1. `L(f) ≥ ADV^±(f)²` for every formula computing `f`.
2. `ADV^±(f)² ≤ n²` for every `n`-variable function, so this method never certifies more than
   `n²` leaves.
3. Khrapchenko's bound for block compositions (`DinurMeirTopDownFormulaDepth`) is the
   classical counterpart, also quadratic.
4. Lower-bound properties of truth tables face the natural-proofs barrier: the first-hard-table
   property is not large against any quasipolynomial density (`NaturalProofsBarrier`). -/
theorem bridge_formula_size_ceiling :
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {f : (V → Bool) → Bool} {r : ℝ},
      AdvLowerBound f r → 0 ≤ r → ∀ φ : Formula V, (∀ x, φ.eval x = f x) →
        r ^ 2 ≤ φ.leaves) ∧
    (∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {r : ℝ}, AdvLowerBound f r → 0 ≤ r →
      r ^ 2 ≤ (n : ℝ) ^ 2) ∧
    (∀ {m k : ℕ}, 0 < m → 0 < k → ∀ (f : (Fin m → Bool) → Bool) (g : (Fin k → Bool) → Bool)
      (A_f B_f : Finset (Fin m → Bool)) (G₁ G₀ : Finset (Fin k → Bool)),
      (∀ a ∈ A_f, f a = true) → (∀ b ∈ B_f, f b = false) →
      (∀ u ∈ G₁, g u = true) → (∀ v ∈ G₀, g v = false) →
        PNP.DinurMeirTopDownFormulaDepth.khrapchenkoPotential A_f B_f *
            PNP.DinurMeirTopDownFormulaDepth.khrapchenkoPotential G₁ G₀ ≤
          (PNP.KRWBlockCompositionCore.minDeMorganLeafSize
            (PNP.KRWBlockCompositionCore.blockComp f g) : ℚ)) ∧
    (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) → ∀ d : ℕ,
      ¬ PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S)
        (fun n => 2 ^ (n ^ d))) :=
  ⟨fun hr hr0 φ hφ => formula_leaves_ge_adv_sq hr hr0 φ hφ,
    fun hr hr0 => adv_sq_le_card_sq hr hr0,
    fun hm hk f g A_f B_f G₁ G₀ hAf hBf hG₁ hG₀ =>
      PNP.DinurMeirTopDownFormulaDepth.khrapchenko_blockComp_leafSize_lb hm hk f g A_f B_f G₁ G₀
        hAf hBf hG₁ hG₀,
    fun S hS d => PNP.NaturalProofsBarrier.firstHardTable_anti_large_against_quasipoly S hS d⟩

/-! ## Unconditional Synthesis -/

/-- The packaged statement of this atlas (no consistency hypothesis). -/
structure QuantumSpanProgramAtlasPackage : Prop where
  -- Span programs and dual adversary solutions are equivalent (Boolean inputs, over `ℝ`).
  spanIffDual : ∀ {V : Type} [Fintype V] [DecidableEq V] (f : (V → Bool) → Bool) (A B : ℝ),
    (∃ (ι J : Type) (_ : Fintype ι) (_ : Fintype J) (P : SpanProgram ℝ V Bool ι J),
      P.ComputesWithin f A B) ↔
    ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → ℝ), DualWithin f u A B
  -- Weak duality for complex span programs.
  weakDuality : ∀ {V α ι J : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype α]
    [DecidableEq α] [Fintype ι] [Fintype J] {f : (V → α) → Bool} {r : ℝ},
    AdvLowerBound f r → ∀ {P : SpanProgram ℂ V α ι J} {W : ℝ}, P.ComputesWithin f W W → r ≤ W
  -- The ceiling `ADV^± ≤ n`.
  ceiling : ∀ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {f : (Fin n → α) → Bool} {r : ℝ},
    AdvLowerBound f r → r ≤ n
  -- The `2d × 2m` realification guard and its sharpness.
  realification : (∀ x w, ¬ iTarget.naiveRealify.IsPosWitness x w) ∧
    iTarget.realify.ComputesWithin (fun _ => true) 1 1
  -- The two-reflections algorithm.
  algorithm : ∀ {V α ι J : Type} [Fintype ι] [Fintype J] [DecidableEq α]
    {P : SpanProgram ℝ V α ι J} {f : (V → α) → Bool} {W : ℝ}, 0 < W → P.ComputesWithin f W W →
    ∃ T : ℕ, (T : ℝ) ≤ 4 * W + 8 ∧ ∀ x,
      (f x = true → 3 / 4 ≤ accProb P (scaleOf W) x T) ∧
        (f x = false → accProb P (scaleOf W) x T ≤ 1 / 4)
  -- The formula compiler and the quadratic formula-size bound.
  formulas : (∀ {V : Type} [Fintype V] [DecidableEq V] (φ : Formula V),
      ∃ (K : Type) (_ : Fintype K) (u : (V → Bool) → V → K → ℝ),
        DualWithin φ.eval u (Real.sqrt φ.leaves) (Real.sqrt φ.leaves))
  -- Belovs's element-distinctness bound `ADV^±(ED_n) ≤ 7 ⌈n^{2/3}⌉` for `n = m + 2 ≥ 64`.
  elementDistinctness : ∀ {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}, 62 ≤ m →
    ∃ r : ℕ, (m + 2) ^ 2 ≤ r ^ 3 ∧ (r - 1) ^ 3 < (m + 2) ^ 2 ∧
      ∀ q : ℝ, AdvLowerBound (edFn (m + 2) α) q → q ≤ 7 * r
  -- The Høyer–Lee–Špalek numerical gap.
  hlsGap : (3 : ℝ) < 2 + 3 * Real.sqrt 5 / 5

/-- **Unconditional atlas.** All fields of `QuantumSpanProgramAtlasPackage` hold. -/
theorem quantum_span_program_atlas : QuantumSpanProgramAtlasPackage where
  spanIffDual := fun f A B => exists_span_iff_exists_dual f A B
  weakDuality := fun hr _ _ hP => hr.le_wsize_complex hP
  ceiling := fun hr => hr.le_card
  realification := naiveRealify_fails
  algorithm := fun hW hP => reflection_algorithm_query_bound hW hP
  formulas := fun φ => φ.exists_dual_sqrt
  elementDistinctness := fun hm => ed_adv_le_ceil_two_thirds hm
  hlsGap := hls_gap_real

/-! ## Peano Bridge and Capstone -/

/-- **Peano bridge.** Under the consistency of Peano arithmetic, the four-barrier synthesis of
`GrandBarrierSynthesis` yields a concrete `Π₁` sentence about the counterexample oracle that
Peano arithmetic does not prove. -/
theorem bridge_peano_barrier [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar :=
  PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2

/-- **Capstone.** The unconditional atlas together with the Peano bridge. The consistency
hypothesis is used only by the Peano bridge. -/
theorem quantum_span_program_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    QuantumSpanProgramAtlasPackage ∧
      FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar :=
  ⟨quantum_span_program_atlas, bridge_peano_barrier⟩

end PNP.QuantumSpanProgramAtlasAndBarriers
