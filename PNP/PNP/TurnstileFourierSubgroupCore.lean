/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Dynamic Turnstile Streams, Non-Uniform ROBPs, & Fourier-Subgroup Collapse

This module formalizes the core dynamic turnstile streaming model, non-uniform read-once branching
programs (`TurnstileROBP`), linear sketches over abelian groups and integer lattices, and the
Fourier-analytic / additive-combinatorial reduction machinery of Cheng Jiang, Yinchen Liu, and
Huacheng Yu (*Turnstile Streaming Algorithms Might (Still) as Well Be Linear Sketches, for
Polynomial-Length Streams*, *FOCS 2026*, `arXiv:2604.22052v2`).

## Prior-Art Credit

This formalization complements and avoids duplicating:
- `cslib-frontier` (`Computability/Streaming/{AMS,Basic,Communication,CountSketch,
  DistinctElements,Distinctness,FkEstimator,Frequency}.lean` for concrete streaming estimators and
  `Computability/BranchingProgram/ReadOnce.lean` for Boolean function ROBPs);
- `facebookresearch/atlas-lean` (`CSLibExt/Logics/Propositional/BDD/*.lean` and
  `ReadOnceBranchingProgram.lean`);
- `eshelyaron/lean4-bdd` (verified ROBDD reduction, canonicity, and `#SAT` counting);
- existing modules in this repository (`PNP.RegularResAndROBP`,
  `PNP.INW94ROBPAndNetworkFoolingTheorem`, and `PNP.Ajtai05BooleanBPCore`).

## Main Components

1. **Dynamic Turnstile Streams, Box Constraints, & Non-Uniform ROBPs (`Section 1`):**
   - Unit-update turnstile streams `TurnstileStream n` over `ℤ^n` (`freqVec`, `prefixFreq`,
     `StrictTurnstile`, `InBox M`, `InZeroOneBox`), canonical blocks `canStream`, and the exact
     parity invariant `(σ.length : ZMod 2) = vecParity (freqVec σ)`.
   - Uniform space-`S` streaming algorithms (`TurnstileAlgo`) and non-uniform length-`L` read-once
     branching programs (`TurnstileROBP`), together with unrolling (`uniform_to_turnstileROBP`) and
     abelian group / torus / integer-matrix linear sketches (`LinearSketch`, `TorusSketch`,
     `IntLinearSketch`).
2. **Torus Distance, Finite-Support Distributions, & Fourier Analysis (`Section 2`):**
   - Constructive torus distance `torusDistOne` and `L₂` torus norm `torusNorm`, satisfying triangle
     inequality, integer periodicity, and inner-product approximation `torusDistOne_dot_le`.
   - Finite-support probability distributions `FinDist α`, convolution `FinDist.conv`, reflection
     `FinDist.reflect`, symmetrization `FinDist.symmetrize`, and discrete-lattice Fourier transform
     `fourierHat`, proving multiplicativity (`fourierHat_conv`) and the power-multiplier inequality
     `largeSpectrum_mul_int`.
3. **Coarse Rudin Inequality & Dissociated Spectrum Bound (`Section 3`):**
   - `jly26_coarse_rudin_ineq`: exponential moment bound on `κ`-dissociated trigonometric sums.
   - `jly26_dissociated_large_spectrum_card_le`: every `κ`-dissociated subset of `Λ₂(μ)` for an
     `α`-dense piece `μ` of a `γ`-law with `κ`-tail `≤ exp (-5 S)` has size `< 14 S`.
4. **Gram Volume, Finite Torus Subgroups, & Greedy Chains (`Section 4`):**
   - Gram–Schmidt orthogonalization and Gram determinant identities (`gramDet_eq_prod_gsVec`,
     `gsVec_bessel_dim_le`), finite torus subgroups `FiniteTorusSubgroup`, and greedy
     geometric-chain covering `jly26_greedy_chains_cover` (`Prop 4.2.2`).
   - Grid rounding, short-lift promotion (`Lemma 4.2.3`), and Fourier subgroup extraction
     (`Thm 4.2.1`, `Cor 4.2.4`) build on this foundation in `LNW14LinearSketchCollapseCore`.
-/

set_option autoImplicit false

namespace PNP.TurnstileFourierSubgroupCore

open scoped BigOperators

/-! ## Section 1: Dynamic Turnstile Streams, Box Constraints, & Non-Uniform ROBPs -/

/-- A single unit turnstile update on coordinate `coord : Fin n` with sign `isAdd`
(`true` represents `+1`, `false` represents `-1`). -/
structure TurnstileUpdate (n : Nat) where
  -- Coordinate index updated in `ℤ^n`.
  coord : Fin n
  -- Sign of the unit update (`true` for `+1`, `false` for `-1`).
  isAdd : Bool
  deriving DecidableEq, Repr

/-- Signed integer delta (`+1` or `-1`) of a unit turnstile update. -/
def TurnstileUpdate.delta {n : Nat} (u : TurnstileUpdate n) : Int :=
  if u.isAdd then 1 else -1

/-- Negate a single unit turnstile update (`+1` ↔ `-1`). -/
def TurnstileUpdate.neg {n : Nat} (u : TurnstileUpdate n) : TurnstileUpdate n :=
  { coord := u.coord, isAdd := !u.isAdd }

/-- A dynamic turnstile stream over `ℤ^n` is a finite list of unit updates. -/
abbrev TurnstileStream (n : Nat) : Type := List (TurnstileUpdate n)

/-- Negate every update in a turnstile stream (preserving order). -/
def negStream {n : Nat} (σ : TurnstileStream n) : TurnstileStream n :=
  σ.map TurnstileUpdate.neg

/-- Exact frequency vector `freqVec σ : Fin n → Int` induced by a turnstile stream `σ`. -/
def freqVec {n : Nat} (σ : TurnstileStream n) : Fin n → Int :=
  σ.foldl (fun x u => fun i => if i = u.coord then x i + u.delta else x i) (fun _ => 0)

/-- Fold-step frequency accumulation starting from an arbitrary initial vector `x₀`. -/
def freqAccum {n : Nat} (x₀ : Fin n → Int) (σ : TurnstileStream n) : Fin n → Int :=
  σ.foldl (fun x u => fun i => if i = u.coord then x i + u.delta else x i) x₀

/-- Helper lemma expressing `freqAccum x₀ σ` coordinatewise as `x₀ + freqVec σ`. -/
theorem freqAccum_eq_add {n : Nat} (x₀ : Fin n → Int) (σ : TurnstileStream n) :
    ∀ i : Fin n, freqAccum x₀ σ i = x₀ i + freqVec σ i := by
  induction σ generalizing x₀ with
  | nil =>
      intro i
      simp [freqAccum, freqVec]
  | cons u us ih =>
      intro i
      have h1 := ih (fun j => if j = u.coord then x₀ j + u.delta else x₀ j) i
      have h2 := ih (fun j => if j = u.coord then (0 : Int) + u.delta else 0) i
      change freqAccum (fun j => if j = u.coord then x₀ j + u.delta else x₀ j) us i =
        x₀ i + freqAccum (fun j => if j = u.coord then (0 : Int) + u.delta else 0) us i
      rw [h1, h2]
      by_cases hi : i = u.coord
      · simp [hi]; omega
      · simp [hi]

/-- Empty stream yields the zero frequency vector. -/
@[simp] theorem freqVec_nil {n : Nat} : freqVec ([] : TurnstileStream n) = fun _ => 0 := rfl

/-- Frequency vector of a single update `(coord, isAdd)`. -/
@[simp] theorem freqVec_singleton {n : Nat} (u : TurnstileUpdate n) (i : Fin n) :
    freqVec [u] i = if i = u.coord then u.delta else 0 := by
  simp [freqVec]

/-- Concatenation of turnstile streams adds their frequency vectors coordinatewise. -/
theorem freqVec_append {n : Nat} (σ₁ σ₂ : TurnstileStream n) :
    ∀ i : Fin n, freqVec (σ₁ ++ σ₂) i = freqVec σ₁ i + freqVec σ₂ i := by
  intro i
  unfold freqVec
  rw [List.foldl_append]
  exact freqAccum_eq_add (freqVec σ₁) σ₂ i

/-- Negating a stream negates its frequency vector coordinatewise. -/
theorem freqVec_negStream {n : Nat} (σ : TurnstileStream n) :
    ∀ i : Fin n, freqVec (negStream σ) i = -freqVec σ i := by
  induction σ with
  | nil => intro i; simp [negStream]
  | cons u us ih =>
      intro i
      change freqVec ([u.neg] ++ negStream us) i = -freqVec ([u] ++ us) i
      rw [freqVec_append, freqVec_append, freqVec_singleton, freqVec_singleton, ih i]
      dsimp only [TurnstileUpdate.neg, TurnstileUpdate.delta]
      by_cases hi : i = u.coord
      · cases u.isAdd <;> simp [hi] <;> omega
      · simp [hi]

/-- Intermediate prefix frequency vector after processing the first `t` updates of `σ`. -/
def prefixFreq {n : Nat} (σ : TurnstileStream n) (t : Nat) : Fin n → Int :=
  freqVec (σ.take t)

/-- `StrictTurnstile σ`: every intermediate prefix vector stays componentwise nonnegative. -/
def StrictTurnstile {n : Nat} (σ : TurnstileStream n) : Prop :=
  ∀ (t : Nat) (i : Fin n), 0 ≤ prefixFreq σ t i

/-- `InBox M σ`: every intermediate prefix coordinate satisfies `|x_i^{(t)}| ≤ M`. -/
def InBox {n : Nat} (M : Int) (σ : TurnstileStream n) : Prop :=
  ∀ (t : Nat) (i : Fin n), |prefixFreq σ t i| ≤ M

/-- `InZeroOneBox σ` (`Γ_{0,1}`): every intermediate prefix vector lies in `{0, 1}^n`. -/
def InZeroOneBox {n : Nat} (σ : TurnstileStream n) : Prop :=
  ∀ (t : Nat) (i : Fin n), prefixFreq σ t i = 0 ∨ prefixFreq σ t i = 1

/-- Every `Γ_{0,1}` stream is strict turnstile and lies in `InBox 1`. -/
theorem inZeroOneBox_strict_and_box_one {n : Nat} {σ : TurnstileStream n}
    (h : InZeroOneBox σ) : StrictTurnstile σ ∧ InBox 1 σ := by
  constructor
  · intro t i
    rcases h t i with h0 | h1 <;> omega
  · intro t i
    rcases h t i with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Concatenate `k` copies of update `u` onto a turnstile stream. -/
def repeatUpdate {n : Nat} (k : Nat) (u : TurnstileUpdate n) : TurnstileStream n :=
  List.replicate k u

/-- Frequency vector of `repeatUpdate k u`. -/
theorem freqVec_repeatUpdate {n : Nat} (k : Nat) (u : TurnstileUpdate n) (i : Fin n) :
    freqVec (repeatUpdate k u) i = if i = u.coord then (k : Int) * u.delta else 0 := by
  induction k with
  | zero => simp [repeatUpdate]
  | succ k ih =>
      have hsplit : repeatUpdate (k + 1) u = [u] ++ repeatUpdate k u := rfl
      rw [hsplit, freqVec_append, freqVec_singleton, ih]
      by_cases hi : i = u.coord
      · simp [hi]; ring
      · simp [hi]

/-- Canonical unit-update realization of an integer `z` on coordinate `i`. -/
def canCoord {n : Nat} (i : Fin n) (z : Int) : TurnstileStream n :=
  if 0 ≤ z then repeatUpdate z.toNat ⟨i, true⟩
  else repeatUpdate (-z).toNat ⟨i, false⟩

/-- Exact frequency vector of `canCoord j z`. -/
theorem freqVec_canCoord {n : Nat} (j : Fin n) (z : Int) (i : Fin n) :
    freqVec (canCoord j z) i = if i = j then z else 0 := by
  unfold canCoord
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, freqVec_repeatUpdate, TurnstileUpdate.delta]
    by_cases hij : i = j
    · simp [hij]
      omega
    · simp [hij]
  · simp only [hz, ↓reduceIte, freqVec_repeatUpdate, TurnstileUpdate.delta]
    by_cases hij : i = j
    · simp [hij]
      omega
    · simp [hij]

/-- Length of `canCoord j z` equals `Int.natAbs z`. -/
theorem canCoord_length {n : Nat} (j : Fin n) (z : Int) :
    (canCoord j z).length = z.natAbs := by
  unfold canCoord repeatUpdate
  by_cases hz : 0 ≤ z
  · simp [hz, List.length_replicate]; omega
  · simp [hz, List.length_replicate]; omega

/-- Canonical stream `canStream v` realizing `v : Fin n → Int` in `‖v‖₁` unit updates. -/
def canStream {n : Nat} (v : Fin n → Int) : TurnstileStream n :=
  ((List.finRange n).map fun j => canCoord j (v j)).flatten

private theorem freqVec_flatten_map_canCoord {n : Nat} :
    ∀ (js : List (Fin n)), js.Nodup → ∀ (v : Fin n → Int) (i : Fin n),
      freqVec (js.map (fun j => canCoord j (v j))).flatten i = if i ∈ js then v i else 0
  | [], _, _, _ => by simp
  | j :: js, hj, v, i => by
      have hnd := List.nodup_cons.mp hj
      have ih := freqVec_flatten_map_canCoord js hnd.2 v i
      rw [List.map_cons, List.flatten_cons, freqVec_append, freqVec_canCoord, ih]
      by_cases hij : i = j
      · subst hij
        simp [hnd.1]
      · simp [hij]

/-- `canStream v` realizes `v` exactly. -/
theorem freqVec_canStream {n : Nat} (v : Fin n → Int) :
    freqVec (canStream v) = v := by
  funext i
  unfold canStream
  rw [freqVec_flatten_map_canCoord (List.finRange n) (List.nodup_finRange n) v i]
  simp

/-- Length of `canStream v` equals the exact `ℓ₁` norm `∑ i, (v i).natAbs`. -/
theorem canStream_length {n : Nat} (v : Fin n → Int) :
    (canStream v).length = ∑ i : Fin n, (v i).natAbs := by
  unfold canStream
  rw [List.length_flatten, List.map_map]
  have h1 : (List.map (List.length ∘ fun j => canCoord j (v j)) (List.finRange n)).sum =
      ∑ j : Fin n, (canCoord j (v j)).length := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_get (by simp) fun k hk1 hk2 => ?_
    simp
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => canCoord_length j (v j)

/-- Mod-2 parity of an integer vector `∑ i, (v i : ZMod 2)`. -/
def vecParity {n : Nat} (v : Fin n → Int) : ZMod 2 :=
  ∑ i : Fin n, (v i : ZMod 2)

/-- Every turnstile stream satisfies `(σ.length : ZMod 2) = vecParity (freqVec σ)`
(the parity invariant underlying fixed-length ROBP padding in Jiang–Liu–Yu). -/
theorem length_mod_two_eq_parity {n : Nat} (σ : TurnstileStream n) :
    (σ.length : ZMod 2) = vecParity (freqVec σ) := by
  induction σ with
  | nil => simp [vecParity]
  | cons u us ih =>
      have hlen : ((u :: us).length : ZMod 2) = (1 : ZMod 2) + (us.length : ZMod 2) := by
        simp [List.length_cons, Nat.cast_add, add_comm]
      have hfv : ∀ i : Fin n, freqVec (u :: us) i = freqVec [u] i + freqVec us i :=
        fun i => freqVec_append [u] us i
      have hpar : vecParity (freqVec (u :: us)) =
          vecParity (freqVec [u]) + vecParity (freqVec us) := by
        unfold vecParity
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hfv i, Int.cast_add]
      have hunit : vecParity (freqVec [u]) = (1 : ZMod 2) := by
        unfold vecParity
        have hs : (∑ i : Fin n, (freqVec [u] i : ZMod 2)) =
            ∑ i : Fin n, if i = u.coord then (u.delta : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [freqVec_singleton]
          split_ifs <;> simp
        rw [hs, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        cases u.isAdd <;> simp [TurnstileUpdate.delta]
      rw [hlen, ih, hpar, hunit]

/-- Uniform deterministic turnstile streaming algorithm with `numStates` memory states. -/
structure TurnstileAlgo (n : Nat) (Out : Type) where
  -- Number of internal memory states (`≤ 2^S` for space `S`).
  numStates : Nat
  -- Positivity of the state count.
  numStates_pos : 0 < numStates
  -- Initial memory state before reading any updates.
  init : Fin numStates
  -- Uniform state-transition function applied on each update.
  step : Fin numStates → TurnstileUpdate n → Fin numStates
  -- Output recovery map from the final memory state.
  decode : Fin numStates → Out

/-- Final state reached by `A` after processing turnstile stream `σ` from state `q`. -/
def TurnstileAlgo.runFrom {n : Nat} {Out : Type} (A : TurnstileAlgo n Out)
    (q : Fin A.numStates) (σ : TurnstileStream n) : Fin A.numStates :=
  σ.foldl A.step q

/-- Output computed by uniform streaming algorithm `A` on stream `σ`. -/
def TurnstileAlgo.eval {n : Nat} {Out : Type} (A : TurnstileAlgo n Out)
    (σ : TurnstileStream n) : Out :=
  A.decode (A.runFrom A.init σ)

/-- Running a uniform algorithm on a concatenated stream composes state transitions. -/
theorem TurnstileAlgo.runFrom_append {n : Nat} {Out : Type} (A : TurnstileAlgo n Out)
    (q : Fin A.numStates) (σ₁ σ₂ : TurnstileStream n) :
    A.runFrom q (σ₁ ++ σ₂) = A.runFrom (A.runFrom q σ₁) σ₂ := by
  simp [TurnstileAlgo.runFrom, List.foldl_append]

/-- Non-uniform Read-Once Branching Program (`TurnstileROBP`) of fixed stream length `L` and
width `width`, where each layer `t : Fin L` may apply a distinct transition rule. -/
structure TurnstileROBP (n L : Nat) (Out : Type) where
  -- Width (number of states per layer).
  width : Nat
  -- Positivity of width.
  width_pos : 0 < width
  -- Initial state at layer `0`.
  start : Fin width
  -- Layer-specific state transitions `layer t : Fin width → TurnstileUpdate n → Fin width`.
  layer : Fin L → Fin width → TurnstileUpdate n → Fin width
  -- Output decoder applied at layer `L`.
  decode : Fin width → Out

/-- Execute a list of ROBP layers on an update list from state `q`. -/
def runROBPLayers {n W : Nat} :
    List (Fin W → TurnstileUpdate n → Fin W) → Fin W → TurnstileStream n → Fin W
  | [], q, _ => q
  | _, q, [] => q
  | f :: fs, q, u :: us => runROBPLayers fs (f q u) us

/-- Evaluate a length-`L` `TurnstileROBP` on a length-`L` turnstile stream `σ`. -/
def TurnstileROBP.eval {n L : Nat} {Out : Type} (P : TurnstileROBP n L Out)
    (σ : TurnstileStream n) : Out :=
  P.decode (runROBPLayers (List.ofFn P.layer) P.start σ)

/-- Splitting ROBP layers across a prefix and suffix composes state evaluation. -/
theorem runROBPLayers_append {n W : Nat} :
    ∀ (fs₁ fs₂ : List (Fin W → TurnstileUpdate n → Fin W)) (q : Fin W)
      (σ₁ σ₂ : TurnstileStream n), fs₁.length = σ₁.length →
      runROBPLayers (fs₁ ++ fs₂) q (σ₁ ++ σ₂) =
        runROBPLayers fs₂ (runROBPLayers fs₁ q σ₁) σ₂
  | [], _, q, [], _, _ => rfl
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | f :: fs₁, fs₂, q, u :: σ₁, σ₂, h => by
      simp only [List.cons_append, runROBPLayers]
      exact runROBPLayers_append fs₁ fs₂ (f q u) σ₁ σ₂ (by simpa using h)

/-- Every uniform `S`-bit turnstile algorithm unrolls at length `L` into a `TurnstileROBP`
with identical width and exact evaluation on all length-`L` streams. -/
def TurnstileAlgo.toROBP {n : Nat} {Out : Type} (A : TurnstileAlgo n Out) (L : Nat) :
    TurnstileROBP n L Out where
  width := A.numStates
  width_pos := A.numStates_pos
  start := A.init
  layer := fun _ => A.step
  decode := A.decode

private theorem runROBPLayers_const {n W : Nat} (step : Fin W → TurnstileUpdate n → Fin W) :
    ∀ (k : Nat) (q : Fin W) (σ : TurnstileStream n), σ.length = k →
      runROBPLayers (List.replicate k step) q σ = σ.foldl step q
  | 0, q, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | k + 1, q, u :: us, h => by
      simp only [List.replicate_succ, runROBPLayers, List.foldl_cons]
      exact runROBPLayers_const step k (step q u) us (by simpa using h)

/-- Correctness of unrolling a uniform turnstile algorithm into a `TurnstileROBP`. -/
theorem uniform_to_turnstileROBP {n L : Nat} {Out : Type} (A : TurnstileAlgo n Out)
    (σ : TurnstileStream n) (hL : σ.length = L) :
    (A.toROBP L).eval σ = A.eval σ := by
  unfold TurnstileROBP.eval TurnstileAlgo.toROBP TurnstileAlgo.eval TurnstileAlgo.runFrom
  have hofFn : List.ofFn (fun _ : Fin L => A.step) = List.replicate L A.step := by
    refine List.ext_get (by simp) fun i hi1 hi2 => ?_
    simp
  rw [hofFn, runROBPLayers_const A.step L A.init σ hL]

/-- General linear sketch: an additive group homomorphism `sketch : (Fin n → Int) →+ Γ`
into an abelian group `Γ` together with a decoder `decode : Γ → Out`. -/
structure LinearSketch (n : Nat) (Γ : Type) [AddCommGroup Γ] (Out : Type) where
  -- Linear measurement homomorphism from `ℤ^n` to `Γ`.
  sketch : (Fin n → Int) →+ Γ
  -- Post-processing decoder from sketch value to output.
  decode : Γ → Out

/-- Evaluate a linear sketch on a final frequency vector `x : Fin n → Int`. -/
def LinearSketch.eval {n : Nat} {Γ : Type} [AddCommGroup Γ] {Out : Type}
    (L : LinearSketch n Γ Out) (x : Fin n → Int) : Out :=
  L.decode (L.sketch x)

/-- Bounded-entry integer matrix linear sketch `x ↦ A x` with `m` rows and entries `|A_{i,j}| ≤ Q`. -/
structure IntLinearSketch (n m : Nat) (Out : Type) where
  -- Integer sketching matrix `A ∈ ℤ^{m × n}`.
  mat : Fin m → Fin n → Int
  -- Entry-magnitude bound `Q`.
  entryBound : Int
  -- Entry-bound proof `|mat r c| ≤ entryBound`.
  entry_bounded : ∀ r c, |mat r c| ≤ entryBound
  -- Decoder from integer measurements `ℤ^m` to `Out`.
  decode : (Fin m → Int) → Out

/-- Convert an `IntLinearSketch` into a `LinearSketch` into `Fin m → Int`. -/
def IntLinearSketch.toLinearSketch {n m : Nat} {Out : Type} (S : IntLinearSketch n m Out) :
    LinearSketch n (Fin m → Int) Out where
  sketch :=
    { toFun := fun x r => ∑ c : Fin n, S.mat r c * x c
      map_zero' := by funext r; simp
      map_add' := fun x y => by
        funext r
        simp [mul_add, Finset.sum_add_distrib] }
  decode := S.decode

/-- Finite modular torus sketch storing `⟨t_r, x⟩ mod 1` (`r : Fin m`) generated by
frequencies `t_r ∈ Fin n → ℝ` into an explicit finite subgroup image of order `imageCard ≤ 2^S`. -/
structure TorusSketch (n m : Nat) (Out : Type) where
  -- Measuring frequency rows `t_r ∈ ℝ^n`.
  rows : Fin m → Fin n → ℝ
  -- Upper bound on image cardinality (logarithmically `O(S)`).
  imageCard : Nat
  -- Decoder taking rationalized/torus-residue measurements `(Fin m → ℝ)` modulo `ℤ`.
  decode : (Fin m → ℝ) → Out

/-- Compile any finite-state linear sketch `L : LinearSketch n (Fin K) ...` or group sketch over
a finite group `Fin numStates` into a uniform turnstile streaming algorithm. -/
def linearSketch_to_turnstileAlgo {n : Nat} {Γ : Type} [AddCommGroup Γ] [Fintype Γ]
    {Out : Type} (L : LinearSketch n Γ Out) (e : Γ ≃ Fin (Fintype.card Γ)) :
    TurnstileAlgo n Out where
  numStates := Fintype.card Γ
  numStates_pos := Fintype.card_pos_iff.mpr ⟨0⟩
  init := e 0
  step := fun q u =>
    let unitVec : Fin n → Int := fun i => if i = u.coord then u.delta else 0
    e (e.symm q + L.sketch unitVec)
  decode := fun q => L.decode (e.symm q)

/-- Exact correctness of `linearSketch_to_turnstileAlgo`: its state tracks `L.sketch (freqVec σ)`
for every dynamic turnstile stream `σ` regardless of length or ordering. -/
theorem linearSketch_to_turnstileAlgo_eval {n : Nat} {Γ : Type} [AddCommGroup Γ] [Fintype Γ]
    {Out : Type} (L : LinearSketch n Γ Out) (e : Γ ≃ Fin (Fintype.card Γ))
    (σ : TurnstileStream n) :
    (linearSketch_to_turnstileAlgo L e).eval σ = L.eval (freqVec σ) := by
  have hrun : ∀ (τ : TurnstileStream n) (x₀ : Fin n → Int),
      (linearSketch_to_turnstileAlgo L e).runFrom (e (L.sketch x₀)) τ =
        e (L.sketch (fun i => freqAccum x₀ τ i)) := by
    intro τ
    induction τ with
    | nil =>
        intro x₀
        rfl
    | cons u us ih =>
        intro x₀
        let unitVec : Fin n → Int := fun i => if i = u.coord then u.delta else 0
        have hstep :
            (linearSketch_to_turnstileAlgo L e).step (e (L.sketch x₀)) u =
              e (L.sketch (fun i => if i = u.coord then x₀ i + u.delta else x₀ i)) := by
          dsimp only [linearSketch_to_turnstileAlgo]
          rw [Equiv.symm_apply_apply]
          congr 1
          rw [← map_add]
          congr 1
          funext i
          by_cases hi : i = u.coord <;> simp [hi]
        change (linearSketch_to_turnstileAlgo L e).runFrom
            ((linearSketch_to_turnstileAlgo L e).step (e (L.sketch x₀)) u) us =
          e (L.sketch (fun i => freqAccum
            (fun j => if j = u.coord then x₀ j + u.delta else x₀ j) us i))
        rw [hstep]
        exact ih _
  unfold TurnstileAlgo.eval LinearSketch.eval
  have h0 : (linearSketch_to_turnstileAlgo L e).init = e (L.sketch 0) := by
    dsimp only [linearSketch_to_turnstileAlgo]
    rw [L.sketch.map_zero]
  rw [h0, hrun σ 0]
  dsimp only [linearSketch_to_turnstileAlgo]
  rw [Equiv.symm_apply_apply]
  rfl

/-! ## Section 2: Torus Metric, Finite-Support Lattice Distributions, & Fourier Transform -/

/-- Distance `‖t‖_{ℝ/ℤ} = dist(t, ℤ)` implemented explicitly via nearest integer `⌊t + 1/2⌋`. -/
noncomputable def torusDistOne (t : ℝ) : ℝ :=
  |t - (⌊t + 1 / 2⌋ : ℝ)|

/-- `torusDistOne t` is nonnegative. -/
theorem torusDistOne_nonneg (t : ℝ) : 0 ≤ torusDistOne t :=
  abs_nonneg _

/-- `torusDistOne t ≤ 1 / 2` for every real `t`. -/
theorem torusDistOne_le_half (t : ℝ) : torusDistOne t ≤ 1 / 2 := by
  unfold torusDistOne
  have h1 : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have h2 : t + 1 / 2 < (⌊t + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- `torusDistOne t ≤ |t - m|` for every integer `m : ℤ`. -/
theorem torusDistOne_le_abs_sub_int (t : ℝ) (m : ℤ) :
    torusDistOne t ≤ |t - (m : ℝ)| := by
  let k := ⌊t + 1 / 2⌋
  have hhalf := torusDistOne_le_half t
  by_cases hmk : m = k
  · subst hmk; exact le_rfl
  · have h1 : (k : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have h2 : t + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist : 1 / 2 ≤ |t - (m : ℝ)| := by
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have hm : m ≤ k - 1 := Int.le_sub_one_of_lt hlt
        have hmr : (m : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hm
        have hpos : 1 / 2 ≤ t - (m : ℝ) := by linarith
        exact le_trans hpos (le_abs_self _)
      · have hm : k + 1 ≤ m := Int.add_one_le_of_lt hgt
        have hmr : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        have hneg : 1 / 2 ≤ -(t - (m : ℝ)) := by linarith
        exact le_trans hneg (neg_le_abs _)
    exact le_trans hhalf hdist

/-- `torusDistOne` is invariant under integer shifts `t ↦ t + m`. -/
theorem torusDistOne_add_int (t : ℝ) (m : ℤ) :
    torusDistOne (t + (m : ℝ)) = torusDistOne t := by
  apply le_antisymm
  · refine le_trans (torusDistOne_le_abs_sub_int (t + m) (⌊t + 1 / 2⌋ + m)) ?_
    push_cast
    simp [torusDistOne]
  · refine le_trans (torusDistOne_le_abs_sub_int t (⌊t + (m : ℝ) + 1 / 2⌋ - m)) ?_
    push_cast
    unfold torusDistOne
    ring_nf
    exact le_rfl

/-- `torusDistOne` is even: `torusDistOne (-t) = torusDistOne t`. -/
theorem torusDistOne_neg (t : ℝ) : torusDistOne (-t) = torusDistOne t := by
  apply le_antisymm
  · refine le_trans (torusDistOne_le_abs_sub_int (-t) (-⌊t + 1 / 2⌋)) ?_
    push_cast
    unfold torusDistOne
    rw [show -t - -(⌊t + 1 / 2⌋ : ℝ) = -(t - (⌊t + 1 / 2⌋ : ℝ)) by ring, abs_neg]
  · refine le_trans (torusDistOne_le_abs_sub_int t (-⌊-t + 1 / 2⌋)) ?_
    push_cast
    unfold torusDistOne
    rw [show t - -(⌊-t + 1 / 2⌋ : ℝ) = -(-t - (⌊-t + 1 / 2⌋ : ℝ)) by ring, abs_neg]

/-- Triangle inequality on `ℝ / ℤ` for `torusDistOne`. -/
theorem torusDistOne_add_le (a b : ℝ) :
    torusDistOne (a + b) ≤ torusDistOne a + torusDistOne b := by
  refine le_trans (torusDistOne_le_abs_sub_int (a + b) (⌊a + 1 / 2⌋ + ⌊b + 1 / 2⌋)) ?_
  push_cast
  have hrew : a + b - ((⌊a + 1 / 2⌋ : ℝ) + (⌊b + 1 / 2⌋ : ℝ)) =
      (a - (⌊a + 1 / 2⌋ : ℝ)) + (b - (⌊b + 1 / 2⌋ : ℝ)) := by ring
  rw [hrew]
  exact abs_add_le _ _

/-- Scaling `torusDistOne` by an integer `m : ℤ`. -/
theorem torusDistOne_int_mul_le (m : ℤ) (t : ℝ) :
    torusDistOne ((m : ℝ) * t) ≤ |(m : ℝ)| * torusDistOne t := by
  refine le_trans (torusDistOne_le_abs_sub_int ((m : ℝ) * t) (m * ⌊t + 1 / 2⌋)) ?_
  push_cast
  rw [show (m : ℝ) * t - (m : ℝ) * (⌊t + 1 / 2⌋ : ℝ) =
      (m : ℝ) * (t - (⌊t + 1 / 2⌋ : ℝ)) by ring, abs_mul]
  rfl

/-- Squared `L₂` torus distance `‖ζ‖_{𝕋^n}² = ∑ i, dist(ζ_i, ℤ)²`. -/
noncomputable def torusNormSq {n : Nat} (ζ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (torusDistOne (ζ i)) ^ 2

/-- Euclidean torus norm `‖ζ‖_{𝕋^n} = √(∑ i, dist(ζ_i, ℤ)²)`. -/
noncomputable def torusNorm {n : Nat} (ζ : Fin n → ℝ) : ℝ :=
  Real.sqrt (torusNormSq ζ)

/-- `torusNorm` is nonnegative. -/
theorem torusNorm_nonneg {n : Nat} (ζ : Fin n → ℝ) : 0 ≤ torusNorm ζ :=
  Real.sqrt_nonneg _

/-- `torusNorm` is invariant under integer vector shifts. -/
theorem torusNorm_add_int {n : Nat} (ζ : Fin n → ℝ) (k : Fin n → ℤ) :
    torusNorm (fun i => ζ i + (k i : ℝ)) = torusNorm ζ := by
  unfold torusNorm torusNormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusDistOne_add_int]

/-- `torusNorm (-ζ) = torusNorm ζ`. -/
theorem torusNorm_neg {n : Nat} (ζ : Fin n → ℝ) : torusNorm (-ζ) = torusNorm ζ := by
  unfold torusNorm torusNormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [torusDistOne_neg]

/-- Euclidean `ℓ₂` norm of an integer vector `v : Fin n → ℤ`. -/
noncomputable def intVecL2Norm {n : Nat} (v : Fin n → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i : ℝ) ^ 2)

/-- `‖⟨ζ, v⟩‖_{ℝ/ℤ} ≤ ‖v‖₂ · ‖ζ‖_{𝕋^n}` via Cauchy–Schwarz. -/
theorem torusDistOne_dot_le {n : Nat} (ζ : Fin n → ℝ) (v : Fin n → ℤ) :
    torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) ≤ intVecL2Norm v * torusNorm ζ := by
  let k : Fin n → ℤ := fun i => ⌊ζ i + 1 / 2⌋
  have h1 : torusDistOne (∑ i : Fin n, ζ i * (v i : ℝ)) ≤
      |∑ i : Fin n, ζ i * (v i : ℝ) - ((∑ i : Fin n, k i * v i : ℤ) : ℝ)| :=
    torusDistOne_le_abs_sub_int _ _
  have h2 : |∑ i : Fin n, ζ i * (v i : ℝ) - ((∑ i : Fin n, k i * v i : ℤ) : ℝ)| ≤
      ∑ i : Fin n, |(v i : ℝ)| * torusDistOne (ζ i) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [show ζ i * (v i : ℝ) - (k i : ℝ) * (v i : ℝ) =
        (v i : ℝ) * (ζ i - (k i : ℝ)) by ring, abs_mul]
    rfl
  have hcs : (∑ i : Fin n, |(v i : ℝ)| * torusDistOne (ζ i)) ^ 2 ≤
      (∑ i : Fin n, (v i : ℝ) ^ 2) * torusNormSq ζ := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => |(v i : ℝ)|) (fun i => torusDistOne (ζ i))
    have hsq : ∑ i : Fin n, |(v i : ℝ)| ^ 2 = ∑ i : Fin n, (v i : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => sq_abs _
    rw [hsq] at hraw
    exact hraw
  have hsqrt : ∑ i : Fin n, |(v i : ℝ)| * torusDistOne (ζ i) ≤
      intVecL2Norm v * torusNorm ζ := by
    have hnn : 0 ≤ ∑ i : Fin n, |(v i : ℝ)| * torusDistOne (ζ i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (torusDistOne_nonneg _)
    rw [← Real.sqrt_sq hnn, intVecL2Norm, torusNorm, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  exact le_trans h1 (le_trans h2 hsqrt)

/-- Additive character `e(t) = exp(2 π i t)` on `ℝ`. -/
noncomputable def fourierChar (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- `‖fourierChar t‖ = 1` for every `t : ℝ`. -/
theorem norm_fourierChar (t : ℝ) : ‖fourierChar t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- `fourierChar (a + b) = fourierChar a * fourierChar b`. -/
theorem fourierChar_add (a b : ℝ) :
    fourierChar (a + b) = fourierChar a * fourierChar b := by
  unfold fourierChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `fourierChar 0 = 1`. -/
@[simp] theorem fourierChar_zero : fourierChar 0 = 1 := by
  simp [fourierChar]

/-- `fourierChar (-t) = starRingEnd ℂ (fourierChar t)`. -/
theorem fourierChar_neg (t : ℝ) : fourierChar (-t) = starRingEnd ℂ (fourierChar t) := by
  unfold fourierChar
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- `fourierChar` vanishes on integer shifts: `fourierChar (m : ℝ) = 1`. -/
theorem fourierChar_int (m : ℤ) : fourierChar (m : ℝ) = 1 := by
  unfold fourierChar
  have hrew : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.exp_int_mul_two_pi_mul_I]

/-- Real part of `fourierChar t` is `cos(2 π t)`. -/
theorem fourierChar_re (t : ℝ) : (fourierChar t).re = Real.cos (2 * Real.pi * t) := by
  unfold fourierChar
  rw [Complex.exp_ofReal_mul_I_re]

/-- `‖1 - fourierChar t‖ ≤ 2 π · torusDistOne t`. -/
theorem norm_one_sub_fourierChar_le (t : ℝ) :
    ‖(1 : ℂ) - fourierChar t‖ ≤ 2 * Real.pi * torusDistOne t := by
  let k : ℤ := ⌊t + 1 / 2⌋
  let d : ℝ := t - (k : ℝ)
  have hshift : fourierChar t = fourierChar d := by
    have ht : t = d + (k : ℝ) := by dsimp [d]; ring
    rw [ht, fourierChar_add, fourierChar_int, mul_one]
  rw [hshift]
  have hnormSq : ‖(1 : ℂ) - fourierChar d‖ ^ 2 =
      4 * (Real.sin (Real.pi * d)) ^ 2 := by
    rw [Complex.sq_norm]
    have hre : ((1 : ℂ) - fourierChar d).re = 1 - Real.cos (2 * Real.pi * d) := by
      simp [fourierChar_re]
    have him : ((1 : ℂ) - fourierChar d).im = -Real.sin (2 * Real.pi * d) := by
      have him0 : (fourierChar d).im = Real.sin (2 * Real.pi * d) := by
        unfold fourierChar
        exact Complex.exp_ofReal_mul_I_im _
      simp [him0]
    rw [Complex.normSq_apply, hre, him]
    have h2a : Real.cos (2 * Real.pi * d) = 1 - 2 * Real.sin (Real.pi * d) ^ 2 := by
      have hc := Real.cos_two_mul (Real.pi * d)
      have hs := Real.sin_sq_add_cos_sq (Real.pi * d)
      rw [show 2 * (Real.pi * d) = 2 * Real.pi * d by ring] at hc
      linarith
    have h2b : Real.sin (2 * Real.pi * d) = 2 * Real.sin (Real.pi * d) * Real.cos (Real.pi * d) := by
      have hs := Real.sin_two_mul (Real.pi * d)
      rw [show 2 * (Real.pi * d) = 2 * Real.pi * d by ring] at hs
      exact hs
    rw [h2a, h2b]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * d)
    calc (1 - (1 - 2 * Real.sin (Real.pi * d) ^ 2)) * (1 - (1 - 2 * Real.sin (Real.pi * d) ^ 2)) +
          -(2 * Real.sin (Real.pi * d) * Real.cos (Real.pi * d)) *
            -(2 * Real.sin (Real.pi * d) * Real.cos (Real.pi * d))
        = 4 * Real.sin (Real.pi * d) ^ 2 * (Real.sin (Real.pi * d) ^ 2 + Real.cos (Real.pi * d) ^ 2) := by ring
      _ = 4 * Real.sin (Real.pi * d) ^ 2 * 1 := by rw [hsc]
      _ = 4 * Real.sin (Real.pi * d) ^ 2 := by ring
  have hsin : |Real.sin (Real.pi * d)| ≤ |Real.pi * d| := Real.abs_sin_le_abs
  have hsq : ‖(1 : ℂ) - fourierChar d‖ ^ 2 ≤ (2 * Real.pi * |d|) ^ 2 := by
    rw [hnormSq]
    have h1 : Real.sin (Real.pi * d) ^ 2 ≤ (Real.pi * d) ^ 2 := by
      rw [← sq_abs (Real.sin (Real.pi * d)), ← sq_abs (Real.pi * d)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi * d))]) hsin
    have h2 : (Real.pi * d) ^ 2 = (Real.pi * |d|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    linarith
  have hrhs : 0 ≤ 2 * Real.pi * torusDistOne t :=
    mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (torusDistOne_nonneg t)
  have hsq' : ‖(1 : ℂ) - fourierChar d‖ ^ 2 ≤ (2 * Real.pi * torusDistOne t) ^ 2 := by
    simpa [torusDistOne, k, d] using hsq
  have hsqrt := Real.sqrt_le_sqrt hsq'
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs] at hsqrt

/-- Finite-support probability distribution on `α`. -/
structure FinDist (α : Type*) where
  -- Finite support containing all nonzero probabilities.
  supp : Finset α
  -- Probability mass function.
  prob : α → ℝ
  -- Nonnegativity everywhere.
  nonneg : ∀ x, 0 ≤ prob x
  -- Zero probability outside `supp`.
  zero_of_not_mem : ∀ x, x ∉ supp → prob x = 0
  -- Total mass is `1`.
  sum_one : ∑ x ∈ supp, prob x = 1

/-- Real-valued expectation under a finite-support distribution `μ`. -/
def FinDist.expect {α : Type*} (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ μ.supp, μ.prob x * f x

/-- Complex-valued expectation under a finite-support distribution `μ`. -/
def FinDist.expectC {α : Type*} (μ : FinDist α) (f : α → ℂ) : ℂ :=
  ∑ x ∈ μ.supp, (μ.prob x : ℂ) * f x

/-- `μ` is an `α_dens`-dense piece of `γ` if `μ(x) ≤ α_dens⁻¹ · γ(x)` everywhere. -/
def FinDist.IsDensePiece {α : Type*} (μ γ : FinDist α) (α_dens : ℝ) : Prop :=
  0 < α_dens ∧ α_dens ≤ 1 ∧ ∀ x, μ.prob x ≤ α_dens⁻¹ * γ.prob x

/-- Expectation of a nonnegative function under an `α_dens`-dense piece is bounded by `α_dens⁻¹`. -/
theorem FinDist.expect_le_inv_mul {α : Type*} [DecidableEq α] {μ γ : FinDist α} {α_dens : ℝ}
    (hd : μ.IsDensePiece γ α_dens) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    μ.expect f ≤ α_dens⁻¹ * γ.expect f := by
  unfold FinDist.expect
  let U : Finset α := μ.supp ∪ γ.supp
  have hμ : ∑ x ∈ μ.supp, μ.prob x * f x = ∑ x ∈ U, μ.prob x * f x := by
    refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
    simp [μ.zero_of_not_mem x hx]
  have hγ : ∑ x ∈ γ.supp, γ.prob x * f x = ∑ x ∈ U, γ.prob x * f x := by
    refine Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_
    simp [γ.zero_of_not_mem x hx]
  rw [hμ, hγ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc μ.prob x * f x ≤ (α_dens⁻¹ * γ.prob x) * f x :=
        mul_le_mul_of_nonneg_right (hd.2.2 x) (hf x)
    _ = α_dens⁻¹ * (γ.prob x * f x) := by ring

/-- Pointwise expectation monotonicity and Jensen's inequality for `Real.exp` on `FinDist`. -/
theorem FinDist.exp_expect_le {α : Type*} (μ : FinDist α) (f : α → ℝ) :
    Real.exp (μ.expect f) ≤ μ.expect (fun x => Real.exp (f x)) := by
  unfold FinDist.expect
  exact convexOn_exp.map_sum_le (fun x _ => μ.nonneg x) μ.sum_one fun _ _ => Set.mem_univ _

/-- Total variation distance `d_TV(μ, ν) = (1 / 2) ∑ |μ(x) - ν(x)|` between two `FinDist`s. -/
noncomputable def tvDist {α : Type*} [DecidableEq α] (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ μ.supp ∪ ν.supp, |μ.prob x - ν.prob x|

/-- `tvDist` is symmetric and nonnegative. -/
theorem tvDist_nonneg {α : Type*} [DecidableEq α] (μ ν : FinDist α) : 0 ≤ tvDist μ ν := by
  unfold tvDist
  positivity

/-- Translation `τ_v μ` on `Fin n → ℤ`: `(τ_v μ)(x) = μ(x - v)`. -/
def FinDist.translate {n : Nat} (μ : FinDist (Fin n → ℤ)) (v : Fin n → ℤ) :
    FinDist (Fin n → ℤ) where
  supp := μ.supp.image (fun x => x + v)
  prob := fun x => μ.prob (x - v)
  nonneg := fun x => μ.nonneg (x - v)
  zero_of_not_mem := fun x hx => by
    apply μ.zero_of_not_mem
    intro hmem
    apply hx
    refine Finset.mem_image.mpr ⟨x - v, hmem, ?_⟩
    funext i; simp
  sum_one := by
    rw [Finset.sum_image]
    · convert μ.sum_one using 2 with x
      have h : x + v - v = x := by funext i; simp
      rw [h]
    · intro x _ y _ hxy
      funext i
      have hi := congrFun hxy i
      simp only [Pi.add_apply] at hi
      omega

/-- Reflection `\tilde{μ}(x) = μ(-x)` on `Fin n → ℤ`. -/
def FinDist.reflect {n : Nat} (μ : FinDist (Fin n → ℤ)) : FinDist (Fin n → ℤ) where
  supp := μ.supp.image (fun x => -x)
  prob := fun x => μ.prob (-x)
  nonneg := fun x => μ.nonneg (-x)
  zero_of_not_mem := fun x hx => by
    apply μ.zero_of_not_mem
    intro hmem
    apply hx
    refine Finset.mem_image.mpr ⟨-x, hmem, by simp⟩
  sum_one := by
    rw [Finset.sum_image]
    · simp [μ.sum_one]
    · intro x _ y _ hxy
      simpa using hxy

/-- Convolution `μ₁ * μ₂` of two finite-support distributions on `Fin n → ℤ`. -/
def FinDist.conv {n : Nat} (μ₁ μ₂ : FinDist (Fin n → ℤ)) : FinDist (Fin n → ℤ) where
  supp := (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2)
  prob := fun x => ∑ y ∈ μ₁.supp, μ₁.prob y * μ₂.prob (x - y)
  nonneg := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (μ₁.nonneg y) (μ₂.nonneg _)
  zero_of_not_mem := fun x hx => by
    refine Finset.sum_eq_zero fun y hy => ?_
    by_cases h2 : x - y ∈ μ₂.supp
    · exfalso
      apply hx
      refine Finset.mem_image.mpr ⟨(y, x - y), Finset.mem_product.mpr ⟨hy, h2⟩, ?_⟩
      funext i; simp
    · simp [μ₂.zero_of_not_mem _ h2]
  sum_one := by
    let S := (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2)
    have hswap : ∑ x ∈ S, ∑ y ∈ μ₁.supp, μ₁.prob y * μ₂.prob (x - y) =
        ∑ y ∈ μ₁.supp, μ₁.prob y * ∑ x ∈ S, μ₂.prob (x - y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ y ∈ μ₁.supp, ∑ x ∈ S, μ₂.prob (x - y) = 1 := by
      intro y hy
      have hinj : (μ₂.supp.image (fun z => y + z)) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        exact Finset.mem_image.mpr ⟨(y, z), Finset.mem_product.mpr ⟨hy, hz⟩, rfl⟩
      rw [← Finset.sum_subset hinj]
      · rw [Finset.sum_image]
        · convert μ₂.sum_one using 2 with z
          have h : y + z - y = z := by funext i; simp
          rw [h]
        · intro z₁ _ z₂ _ hz
          funext i
          have hi := congrFun hz i
          simp only [Pi.add_apply] at hi
          omega
      · intro x _ hx
        apply μ₂.zero_of_not_mem
        intro hmem
        apply hx
        refine Finset.mem_image.mpr ⟨x - y, hmem, ?_⟩
        funext i; simp
    have hprod : ∑ y ∈ μ₁.supp, μ₁.prob y * ∑ x ∈ S, μ₂.prob (x - y) =
        ∑ y ∈ μ₁.supp, μ₁.prob y * 1 :=
      Finset.sum_congr rfl fun y hy => by rw [hinner y hy]
    rw [hprod]
    simpa using μ₁.sum_one

/-- Fourier transform `ν̂(ζ) = ∑_{x ∈ ℤ^n} ν(x) e(-⟨ζ, x⟩)` for `ν : FinDist (Fin n → ℤ)`. -/
noncomputable def fourierHat {n : Nat} (ν : FinDist (Fin n → ℤ)) (ζ : Fin n → ℝ) : ℂ :=
  ν.expectC (fun x => fourierChar (-∑ i : Fin n, ζ i * (x i : ℝ)))

/-- `‖fourierHat ν ζ‖ ≤ 1` for every probability measure `ν` and frequency `ζ`. -/
theorem norm_fourierHat_le_one {n : Nat} (ν : FinDist (Fin n → ℤ)) (ζ : Fin n → ℝ) :
    ‖fourierHat ν ζ‖ ≤ 1 := by
  unfold fourierHat FinDist.expectC
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  calc ∑ x ∈ ν.supp, ‖(ν.prob x : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (x i : ℝ))‖
      = ∑ x ∈ ν.supp, ν.prob x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, Complex.norm_of_nonneg (ν.nonneg x), norm_fourierChar, mul_one]
    _ = 1 := ν.sum_one

/-- Fourier transform is invariant under integer shifts of `ζ`. -/
theorem fourierHat_add_int {n : Nat} (ν : FinDist (Fin n → ℤ))
    (ζ : Fin n → ℝ) (k : Fin n → ℤ) :
    fourierHat ν (fun i => ζ i + (k i : ℝ)) = fourierHat ν ζ := by
  unfold fourierHat FinDist.expectC
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  congr 1
  have hsum : (-∑ i : Fin n, (ζ i + (k i : ℝ)) * (x i : ℝ)) =
      (-∑ i : Fin n, ζ i * (x i : ℝ)) + ((-∑ i : Fin n, k i * x i : ℤ) : ℝ) := by
    push_cast
    simp [add_mul, Finset.sum_add_distrib]
    ring
  rw [hsum, fourierChar_add, fourierChar_int, mul_one]

/-- Fourier transform of a translation: `(τ_v ν)̂(ζ) = e(-⟨ζ, v⟩) · ν̂(ζ)`. -/
theorem fourierHat_translate {n : Nat} (ν : FinDist (Fin n → ℤ))
    (v : Fin n → ℤ) (ζ : Fin n → ℝ) :
    fourierHat (ν.translate v) ζ =
      fourierChar (-∑ i : Fin n, ζ i * (v i : ℝ)) * fourierHat ν ζ := by
  unfold fourierHat FinDist.expectC FinDist.translate
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    have hsub : x + v - v = x := by funext i; simp
    rw [hsub]
    have hdot : (-∑ i : Fin n, ζ i * ((x + v) i : ℝ)) =
        (-∑ i : Fin n, ζ i * (v i : ℝ)) + (-∑ i : Fin n, ζ i * (x i : ℝ)) := by
      simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [hdot, fourierChar_add]
    ring
  · intro x _ y _ hxy
    funext i
    have hi := congrFun hxy i
    simp only [Pi.add_apply] at hi
    omega

/-- Fourier transform of reflection: `\tilde{ν}̂(ζ) = conj(ν̂(ζ))`. -/
theorem fourierHat_reflect {n : Nat} (ν : FinDist (Fin n → ℤ)) (ζ : Fin n → ℝ) :
    fourierHat ν.reflect ζ = starRingEnd ℂ (fourierHat ν ζ) := by
  unfold fourierHat FinDist.expectC FinDist.reflect
  rw [Finset.sum_image, map_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [map_mul, Complex.conj_ofReal]
    have hx : (- -x) = x := by funext i; simp
    rw [hx]
    congr 1
    have hneg : (-∑ i : Fin n, ζ i * ((-x) i : ℝ)) = -(-∑ i : Fin n, ζ i * (x i : ℝ)) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg, fourierChar_neg]
  · intro x _ y _ hxy
    simpa using hxy

/-- Convolution theorem: `fourierHat (μ₁.conv μ₂) ζ = fourierHat μ₁ ζ * fourierHat μ₂ ζ`. -/
theorem fourierHat_conv {n : Nat} (μ₁ μ₂ : FinDist (Fin n → ℤ)) (ζ : Fin n → ℝ) :
    fourierHat (μ₁.conv μ₂) ζ = fourierHat μ₁ ζ * fourierHat μ₂ ζ := by
  unfold fourierHat FinDist.expectC FinDist.conv
  dsimp only
  have h1 : ∑ x ∈ (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2),
      ((∑ y ∈ μ₁.supp, μ₁.prob y * μ₂.prob (x - y) : ℝ) : ℂ) *
        fourierChar (-∑ i : Fin n, ζ i * (x i : ℝ)) =
      ∑ y ∈ μ₁.supp, (μ₁.prob y : ℂ) *
        ∑ x ∈ (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2),
          (μ₂.prob (x - y) : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (x i : ℝ)) := by
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1]
  have hinner : ∀ y ∈ μ₁.supp,
      ∑ x ∈ (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2),
        (μ₂.prob (x - y) : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (x i : ℝ)) =
      fourierChar (-∑ i : Fin n, ζ i * (y i : ℝ)) *
        ∑ z ∈ μ₂.supp, (μ₂.prob z : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (z i : ℝ)) := by
    intro y hy
    let S := (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2)
    have hinj : μ₂.supp.image (fun z => y + z) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      exact Finset.mem_image.mpr ⟨(y, z), Finset.mem_product.mpr ⟨hy, hz⟩, rfl⟩
    rw [← Finset.sum_subset hinj]
    · rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hsub : y + z - y = z := by funext i; simp
        have hdot : (-∑ i : Fin n, ζ i * ((y + z) i : ℝ)) =
            (-∑ i : Fin n, ζ i * (y i : ℝ)) + (-∑ i : Fin n, ζ i * (z i : ℝ)) := by
          simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        rw [hsub, hdot, fourierChar_add]
        ring
      · intro z₁ _ z₂ _ hz
        funext i
        have hi := congrFun hz i
        simp only [Pi.add_apply] at hi
        omega
    · intro x _ hx
      have hnot : x - y ∉ μ₂.supp := by
        intro hmem
        apply hx
        refine Finset.mem_image.mpr ⟨x - y, hmem, ?_⟩
        funext i; simp
      simp [μ₂.zero_of_not_mem _ hnot]
  calc ∑ y ∈ μ₁.supp, (μ₁.prob y : ℂ) *
          ∑ x ∈ (μ₁.supp ×ˢ μ₂.supp).image (fun p => p.1 + p.2),
            (μ₂.prob (x - y) : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (x i : ℝ))
      = ∑ y ∈ μ₁.supp, (μ₁.prob y : ℂ) *
          (fourierChar (-∑ i : Fin n, ζ i * (y i : ℝ)) *
            ∑ z ∈ μ₂.supp, (μ₂.prob z : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (z i : ℝ))) := by
          refine Finset.sum_congr rfl fun y hy => by rw [hinner y hy]
    _ = (∑ y ∈ μ₁.supp, (μ₁.prob y : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (y i : ℝ))) *
          ∑ z ∈ μ₂.supp, (μ₂.prob z : ℂ) * fourierChar (-∑ i : Fin n, ζ i * (z i : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by ring

/-- Symmetrized measure `μ * \tilde{μ}` of `μ : FinDist (Fin n → ℤ)`. -/
def FinDist.symmetrize {n : Nat} (μ : FinDist (Fin n → ℤ)) : FinDist (Fin n → ℤ) :=
  μ.conv μ.reflect

/-- Fourier transform of symmetrization equals `‖μ̂(ζ)‖²` (real nonnegative). -/
theorem fourierHat_symmetrize {n : Nat} (μ : FinDist (Fin n → ℤ)) (ζ : Fin n → ℝ) :
    fourierHat μ.symmetrize ζ = ((‖fourierHat μ ζ‖ ^ 2 : ℝ) : ℂ) := by
  unfold FinDist.symmetrize
  rw [fourierHat_conv, fourierHat_reflect, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Large Fourier spectrum `Λ_K(μ) = {ζ : ‖μ̂(ζ)‖ ≥ 1 - 1 / K}` (JLY '26 Definition 4.1.2). -/
def largeSpectrum {n : Nat} (μ : FinDist (Fin n → ℤ)) (K : ℝ) : Set (Fin n → ℝ) :=
  {ζ | 1 - 1 / K ≤ ‖fourierHat μ ζ‖}

private theorem norm_pow_sub_one_le (U : ℂ) (hU : ‖U‖ = 1) :
    ∀ m : Nat, ‖U ^ m - 1‖ ≤ (m : ℝ) * ‖U - 1‖
  | 0 => by simp
  | m + 1 => by
      have ih := norm_pow_sub_one_le U hU m
      have hsplit : U ^ (m + 1) - 1 = U * (U ^ m - 1) + (U - 1) := by ring
      rw [hsplit]
      calc ‖U * (U ^ m - 1) + (U - 1)‖
          ≤ ‖U * (U ^ m - 1)‖ + ‖U - 1‖ := norm_add_le _ _
        _ = ‖U‖ * ‖U ^ m - 1‖ + ‖U - 1‖ := by rw [norm_mul]
        _ ≤ 1 * ((m : ℝ) * ‖U - 1‖) + ‖U - 1‖ := by rw [hU]; linarith
        _ = ((m + 1 : Nat) : ℝ) * ‖U - 1‖ := by push_cast; ring

/-- **JLY '26 Fact 4.1.3 (`largeSpectrum_mul_int`):**
For every distribution `μ`, frequency `ξ`, and integer `m : ℤ`,
`1 - ‖μ̂(m • ξ)‖ ≤ m² · (1 - ‖μ̂(ξ)‖)`. -/
theorem largeSpectrum_mul_int {n : Nat} (μ : FinDist (Fin n → ℤ))
    (ξ : Fin n → ℝ) (m : ℤ) :
    1 - ‖fourierHat μ (fun i => (m : ℝ) * ξ i)‖ ≤
      ((m : ℝ) ^ 2) * (1 - ‖fourierHat μ ξ‖) := by
  have hre : ∃ c : ℂ, ‖c‖ = 1 ∧ c * fourierHat μ ξ = ((‖fourierHat μ ξ‖ : ℝ) : ℂ) := by
    by_cases h0 : fourierHat μ ξ = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨(‖fourierHat μ ξ‖ : ℂ) / fourierHat μ ξ, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      · rw [div_mul_cancel₀ _ h0]
  obtain ⟨c, hc_norm, hc_phase⟩ := hre
  let phase : (Fin n → ℤ) → ℂ := fun x => c * fourierChar (-∑ i : Fin n, ξ i * (x i : ℝ))
  have hphase_norm : ∀ x, ‖phase x‖ = 1 := fun x => by
    simp [phase, hc_norm, norm_fourierChar]
  have hexp_1 : ((1 - ‖fourierHat μ ξ‖ : ℝ)) =
      (1 / 2 : ℝ) * μ.expect (fun x => ‖phase x - 1‖ ^ 2) := by
    unfold FinDist.expect
    have hterm : ∀ x, ‖phase x - 1‖ ^ 2 = 2 - 2 * (phase x).re := fun x => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (phase x - 1).re = (phase x).re - 1 := by simp
      have h2 : (phase x - 1).im = (phase x).im := by simp
      have hns : (phase x).re ^ 2 + (phase x).im ^ 2 = 1 := by
        have hp := congrArg (· ^ 2) (hphase_norm x)
        rw [Complex.sq_norm, Complex.normSq_apply] at hp
        simpa [sq] using hp
      rw [h1, h2]
      linarith
    have hsum_re : ∑ x ∈ μ.supp, μ.prob x * (phase x).re = ‖fourierHat μ ξ‖ := by
      have hc : (∑ x ∈ μ.supp, (μ.prob x : ℂ) * phase x).re = ‖fourierHat μ ξ‖ := by
        have hmul : ∑ x ∈ μ.supp, (μ.prob x : ℂ) * phase x = c * fourierHat μ ξ := by
          unfold fourierHat FinDist.expectC
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [phase]
          ring
        rw [hmul, hc_phase, Complex.ofReal_re]
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => by simp
    calc 1 - ‖fourierHat μ ξ‖
        = ∑ x ∈ μ.supp, μ.prob x * 1 - ∑ x ∈ μ.supp, μ.prob x * (phase x).re := by
            rw [← Finset.sum_mul, μ.sum_one, one_mul, hsum_re]
      _ = (1 / 2 : ℝ) * ∑ x ∈ μ.supp, μ.prob x * (2 - 2 * (phase x).re) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = (1 / 2 : ℝ) * ∑ x ∈ μ.supp, μ.prob x * ‖phase x - 1‖ ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun x _ => by rw [hterm x]
  have hpow : ∀ (k : Nat),
      1 - ‖fourierHat μ (fun i => (k : ℝ) * ξ i)‖ ≤
        ((k : ℝ) ^ 2) * (1 - ‖fourierHat μ ξ‖) := by
    intro k
    let rot : ℂ := c ^ k
    have hrot_norm : ‖rot‖ = 1 := by simp [rot, norm_pow, hc_norm]
    have hchar_pow : ∀ x : Fin n → ℤ,
        rot * fourierChar (-∑ i : Fin n, ((k : ℝ) * ξ i) * (x i : ℝ)) = (phase x) ^ k := by
      intro x
      have hcp : ∀ (j : Nat) (t : ℝ), fourierChar ((j : ℝ) * t) = (fourierChar t) ^ j := by
        intro j t
        induction j with
        | zero => simp
        | succ j ihj =>
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, fourierChar_add, ihj, pow_succ]
      have hsum : (∑ i : Fin n, ((k : ℝ) * ξ i) * (x i : ℝ)) =
          (k : ℝ) * ∑ i : Fin n, ξ i * (x i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdot : (-∑ i : Fin n, ((k : ℝ) * ξ i) * (x i : ℝ)) =
          (k : ℝ) * (-∑ i : Fin n, ξ i * (x i : ℝ)) := by
        rw [hsum]; ring
      rw [hdot, hcp k _, show rot = c ^ k from rfl, ← mul_pow]
    have hhat_eq : rot * fourierHat μ (fun i => (k : ℝ) * ξ i) =
        ∑ x ∈ μ.supp, (μ.prob x : ℂ) * (phase x) ^ k := by
      unfold fourierHat FinDist.expectC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← hchar_pow x]
      ring
    have hre_le : (rot * fourierHat μ (fun i => (k : ℝ) * ξ i)).re ≤
        ‖fourierHat μ (fun i => (k : ℝ) * ξ i)‖ := by
      calc (rot * fourierHat μ (fun i => (k : ℝ) * ξ i)).re
          ≤ ‖rot * fourierHat μ (fun i => (k : ℝ) * ξ i)‖ := Complex.re_le_norm _
        _ = ‖fourierHat μ (fun i => (k : ℝ) * ξ i)‖ := by rw [norm_mul, hrot_norm, one_mul]
    have h1 : 1 - (rot * fourierHat μ (fun i => (k : ℝ) * ξ i)).re =
        (1 / 2 : ℝ) * ∑ x ∈ μ.supp, μ.prob x * ‖(phase x) ^ k - 1‖ ^ 2 := by
      rw [hhat_eq, Complex.re_sum]
      have hterm : ∀ x, ‖(phase x) ^ k - 1‖ ^ 2 = 2 - 2 * ((phase x) ^ k).re := fun x => by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : ((phase x) ^ k - 1).re = ((phase x) ^ k).re - 1 := by simp
        have h2 : ((phase x) ^ k - 1).im = ((phase x) ^ k).im := by simp
        have hns : ((phase x) ^ k).re ^ 2 + ((phase x) ^ k).im ^ 2 = 1 := by
          have hp := congrArg (· ^ 2)
            (by rw [norm_pow, hphase_norm x, one_pow] : ‖(phase x) ^ k‖ = 1)
          rw [Complex.sq_norm, Complex.normSq_apply] at hp
          simpa [sq] using hp
        rw [h1, h2]; linarith
      calc 1 - ∑ x ∈ μ.supp, ((μ.prob x : ℂ) * (phase x) ^ k).re
          = ∑ x ∈ μ.supp, μ.prob x * 1 - ∑ x ∈ μ.supp, μ.prob x * ((phase x) ^ k).re := by
              rw [← Finset.sum_mul, μ.sum_one, one_mul]
              congr 1; refine Finset.sum_congr rfl fun x _ => by simp
        _ = (1 / 2 : ℝ) * ∑ x ∈ μ.supp, μ.prob x * (2 - 2 * ((phase x) ^ k).re) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (1 / 2 : ℝ) * ∑ x ∈ μ.supp, μ.prob x * ‖(phase x) ^ k - 1‖ ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun x _ => by rw [hterm x]
    have hsum_le : ∑ x ∈ μ.supp, μ.prob x * ‖(phase x) ^ k - 1‖ ^ 2 ≤
        ((k : ℝ) ^ 2) * ∑ x ∈ μ.supp, μ.prob x * ‖phase x - 1‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hn := norm_pow_sub_one_le (phase x) (hphase_norm x) k
      have hsq : ‖(phase x) ^ k - 1‖ ^ 2 ≤ (k : ℝ) ^ 2 * ‖phase x - 1‖ ^ 2 := by
        rw [← mul_pow]
        have hb : -((k : ℝ) * ‖phase x - 1‖) ≤ ‖(phase x) ^ k - 1‖ := by
          linarith [norm_nonneg ((phase x) ^ k - 1),
            mul_nonneg (Nat.cast_nonneg k) (norm_nonneg (phase x - 1))]
        exact sq_le_sq' hb hn
      calc μ.prob x * ‖(phase x) ^ k - 1‖ ^ 2
          ≤ μ.prob x * ((k : ℝ) ^ 2 * ‖phase x - 1‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (μ.nonneg x)
        _ = (k : ℝ) ^ 2 * (μ.prob x * ‖phase x - 1‖ ^ 2) := by ring
    calc 1 - ‖fourierHat μ (fun i => (k : ℝ) * ξ i)‖
        ≤ 1 - (rot * fourierHat μ (fun i => (k : ℝ) * ξ i)).re := by linarith
      _ = (1 / 2 : ℝ) * ∑ x ∈ μ.supp, μ.prob x * ‖(phase x) ^ k - 1‖ ^ 2 := h1
      _ ≤ (1 / 2 : ℝ) * (((k : ℝ) ^ 2) * ∑ x ∈ μ.supp, μ.prob x * ‖phase x - 1‖ ^ 2) := by
          linarith
      _ = ((k : ℝ) ^ 2) * (1 - ‖fourierHat μ ξ‖) := by
          rw [hexp_1]; dsimp only [FinDist.expect]; ring
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using hpow k
  · have hneg : fourierHat μ (fun i => ((-(k : ℤ) : ℤ) : ℝ) * ξ i) =
        starRingEnd ℂ (fourierHat μ (fun i => (k : ℝ) * ξ i)) := by
      unfold fourierHat FinDist.expectC
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      have hdot : (-∑ i : Fin n, (((-(k : ℤ) : ℤ) : ℝ) * ξ i) * (x i : ℝ)) =
          -(-∑ i : Fin n, ((k : ℝ) * ξ i) * (x i : ℝ)) := by
        push_cast; simp [Finset.sum_neg_distrib]
      rw [hdot, fourierChar_neg]
    rw [hneg, Complex.norm_conj]
    have hsq : ((((-(k : ℤ) : ℤ) : ℝ) ^ 2)) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [hsq]
    exact hpow k

/-! ## Section 3: Coarse Rudin Inequality, Dissociated Spectrum, & Symmetrization -/

/-- Dirac point-mass distribution centered at `x₀ : α`. -/
def FinDist.dirac {α : Type*} [DecidableEq α] (x₀ : α) : FinDist α where
  supp := {x₀}
  prob := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  zero_of_not_mem := fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  sum_one := by simp

/-- Fourier transform of a Dirac mass at `x₀ : Fin n → ℤ`. -/
theorem fourierHat_dirac {n : Nat} (x₀ : Fin n → ℤ) (ζ : Fin n → ℝ) :
    fourierHat (FinDist.dirac x₀) ζ = fourierChar (-∑ i : Fin n, ζ i * (x₀ i : ℝ)) := by
  simp [fourierHat, FinDist.expectC, FinDist.dirac]

/-- Iterated convolution `μ₀ * μ₁ * ... * μ_{M-1}` of `M` lattice distributions. -/
def FinDist.convFin {n : Nat} :
    (M : Nat) → (Fin M → FinDist (Fin n → ℤ)) → FinDist (Fin n → ℤ)
  | 0, _ => FinDist.dirac 0
  | M + 1, μs => (μs 0).conv (FinDist.convFin M (fun i => μs i.succ))

/-- Multiplicativity of `fourierHat` under `M`-fold convolution `FinDist.convFin`. -/
theorem fourierHat_convFin {n : Nat} :
    ∀ (M : Nat) (μs : Fin M → FinDist (Fin n → ℤ)) (ζ : Fin n → ℝ),
      fourierHat (FinDist.convFin M μs) ζ = ∏ i : Fin M, fourierHat (μs i) ζ
  | 0, μs, ζ => by
      simp [FinDist.convFin, fourierHat_dirac]
  | M + 1, μs, ζ => by
      simp only [FinDist.convFin, fourierHat_conv, Fin.prod_univ_succ]
      rw [fourierHat_convFin M (fun i => μs i.succ) ζ]

/-- Elementary Gaussian–hyperbolic inequality `cosh x ≤ exp (x² / 2)`. -/
theorem real_cosh_le_exp_sq_half (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
    intro t ht
    let g₁ : ℝ → ℝ := fun u =>
      (Real.exp u - Real.exp (-u)) / 2 - u * ((Real.exp u + Real.exp (-u)) / 2)
    have hg₁_deriv : ∀ u : ℝ,
        HasDerivAt g₁ (-u * ((Real.exp u - Real.exp (-u)) / 2)) u := by
      intro u
      have he1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
      have he2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-u)) u :=
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
      have hsinh : HasDerivAt (fun s => (Real.exp s - Real.exp (-s)) / 2)
          ((Real.exp u + Real.exp (-u)) / 2) u :=
        ((he1.sub he2).div_const (2 : ℝ)).congr_deriv (by ring)
      have hcosh : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
          ((Real.exp u - Real.exp (-u)) / 2) u :=
        ((he1.add he2).div_const (2 : ℝ)).congr_deriv (by ring)
      have hmul := (hasDerivAt_id u).mul hcosh
      exact (hsinh.sub hmul).congr_deriv (by simp only [id_eq]; ring)
    have hg₁_le : ∀ u : ℝ, 0 ≤ u → g₁ u ≤ 0 := by
      have hanti : AntitoneOn g₁ (Set.Ici (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) ?_ ?_ ?_
        · exact Continuous.continuousOn
            (continuous_iff_continuousAt.mpr fun u => (hg₁_deriv u).continuousAt)
        · exact fun u _ => (hg₁_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          rw [(hg₁_deriv u).deriv]
          have hexp_le : Real.exp (-u) ≤ Real.exp u :=
            Real.exp_le_exp.mpr (by linarith)
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (div_nonneg (by linarith) (by norm_num))
      intro u hu
      have h0 : g₁ 0 = 0 := by simp [g₁]
      have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
      linarith [hanti h0mem hu hu]
    let g₂ : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / 2) * Real.cosh u
    have hg₂_deriv : ∀ u : ℝ,
        HasDerivAt g₂ (Real.exp (-u ^ 2 / 2) * g₁ u) u := by
      intro u
      have hpow : HasDerivAt (fun s => -s ^ 2 / 2) (-u) u :=
        ((hasDerivAt_pow 2 u).neg.div_const (2 : ℝ)).congr_deriv (by ring)
      have hesq : HasDerivAt (fun s => Real.exp (-s ^ 2 / 2))
          (Real.exp (-u ^ 2 / 2) * (-u)) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u ^ 2 / 2)).comp u hpow
      have he1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
      have he2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-u)) u :=
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
      have hcosh : HasDerivAt Real.cosh ((Real.exp u - Real.exp (-u)) / 2) u := by
        have hfn : Real.cosh = fun s => (Real.exp s + Real.exp (-s)) / 2 :=
          funext Real.cosh_eq
        rw [hfn]
        exact ((he1.add he2).div_const (2 : ℝ)).congr_deriv (by ring)
      refine (hesq.mul hcosh).congr_deriv ?_
      rw [Real.cosh_eq]
      simp only [g₁]
      ring
    have hg₂_anti : AntitoneOn g₂ (Set.Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) ?_ ?_ ?_
      · exact Continuous.continuousOn
          (continuous_iff_continuousAt.mpr fun u => (hg₂_deriv u).continuousAt)
      · exact fun u _ => (hg₂_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hg₂_deriv u).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hg₁_le u hu0)
    have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hle1 : g₂ t ≤ g₂ 0 := hg₂_anti h0mem ht ht
    have hg20 : g₂ 0 = 1 := by simp [g₂]
    rw [hg20] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (t ^ 2 / 2)).le
    have hcan : Real.exp (t ^ 2 / 2) * g₂ t = Real.cosh t := by
      simp only [g₂]
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : t ^ 2 / 2 + -t ^ 2 / 2 = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by linarith)
    simpa [Real.cosh_neg, neg_sq] using h

/-- Hyperbolic convexity bound `exp (a * t) ≤ cosh a + t * sinh a` for `|t| ≤ 1`. -/
theorem exp_mul_le_cosh_add_sinh {a t : ℝ} (ht : |t| ≤ 1) :
    Real.exp (a * t) ≤ Real.cosh a + t * Real.sinh a := by
  have hab : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht
  let w₁ : ℝ := (1 + t) / 2
  let w₂ : ℝ := (1 - t) / 2
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
  have hwsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (-a)) hw₁ hw₂ hwsum
  have hcomb : w₁ • a + w₂ • (-a) = a * t := by
    simp only [smul_eq_mul, w₁, w₂]; ring
  rw [hcomb] at hconv
  have hrhs : w₁ • Real.exp a + w₂ • Real.exp (-a) = Real.cosh a + t * Real.sinh a := by
    simp only [smul_eq_mul, w₁, w₂, Real.cosh_eq, Real.sinh_eq]
    ring
  linarith

/-- A finite set `T ⊆ 𝕋^n` is `κ`-dissociated if every nonempty `{-1, 0, 1}` signed combination
stays at distance at least `κ` from `ℤ^n` (JLY '26 Definition 4.1.4). -/
def IsKappaDissociated {n : Nat} (κ : ℝ) (T : Finset (Fin n → ℝ)) : Prop :=
  ∀ ε : (Fin n → ℝ) → ℤ,
    (∀ ξ ∈ T, ε ξ = -1 ∨ ε ξ = 0 ∨ ε ξ = 1) →
    (∃ ξ ∈ T, ε ξ ≠ 0) →
    κ ≤ torusNorm (fun i => ∑ ξ ∈ T, (ε ξ : ℝ) * ξ i)

private def signOfFin3 : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

private noncomputable def rudinCoeff (σ : ℝ) (c : ℂ) : Fin 3 → ℂ
  | 0 => (Real.cosh (σ * ‖c‖) : ℂ)
  | 1 => if c = 0 then 0 else ((Real.sinh (σ * ‖c‖) / (2 * ‖c‖) : ℝ) : ℂ) * c
  | 2 => if c = 0 then 0 else ((Real.sinh (σ * ‖c‖) / (2 * ‖c‖) : ℝ) : ℂ) * starRingEnd ℂ c

private theorem rudinCoeff_norm_sum {σ : ℝ} (hσ : 0 ≤ σ) (c : ℂ) :
    ∑ s : Fin 3, ‖rudinCoeff σ c s‖ = Real.exp (σ * ‖c‖) := by
  rw [Fin.sum_univ_three]
  have ha : 0 ≤ σ * ‖c‖ := mul_nonneg hσ (norm_nonneg c)
  have hcosh : 0 < Real.cosh (σ * ‖c‖) := Real.cosh_pos _
  have hsinh : 0 ≤ Real.sinh (σ * ‖c‖) := by
    rw [Real.sinh_eq]
    have he : Real.exp (-(σ * ‖c‖)) ≤ Real.exp (σ * ‖c‖) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  by_cases hc : c = 0
  · subst hc
    simp only [rudinCoeff, norm_zero, mul_zero, Real.cosh_zero, Complex.ofReal_one,
      norm_one, ↓reduceIte, add_zero]
    simp
  · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hc0 : ‖(Real.cosh (σ * ‖c‖) : ℂ)‖ = Real.cosh (σ * ‖c‖) := by
      rw [Complex.norm_of_nonneg hcosh.le]
    have hdiv_nn : 0 ≤ Real.sinh (σ * ‖c‖) / (2 * ‖c‖) := by positivity
    have hc1 : ‖((Real.sinh (σ * ‖c‖) / (2 * ‖c‖) : ℝ) : ℂ) * c‖ = Real.sinh (σ * ‖c‖) / 2 := by
      rw [norm_mul, Complex.norm_of_nonneg hdiv_nn]
      field_simp [hcn.ne']
    have hc2 : ‖((Real.sinh (σ * ‖c‖) / (2 * ‖c‖) : ℝ) : ℂ) * starRingEnd ℂ c‖ =
        Real.sinh (σ * ‖c‖) / 2 := by
      rw [norm_mul, Complex.norm_of_nonneg hdiv_nn, Complex.norm_conj]
      field_simp [hcn.ne']
    simp only [rudinCoeff, hc, ↓reduceIte, hc0, hc1, hc2]
    linarith [Real.cosh_add_sinh (σ * ‖c‖)]

private theorem rudin_factor_eq_real (σ : ℝ) (c : ℂ) (phi : ℝ) :
    (∑ s : Fin 3, rudinCoeff σ c s * fourierChar ((signOfFin3 s : ℝ) * phi)) =
      if c = 0 then (1 : ℂ)
      else ((Real.cosh (σ * ‖c‖) +
        ((c * fourierChar phi).re / ‖c‖) * Real.sinh (σ * ‖c‖) : ℝ) : ℂ) := by
  rw [Fin.sum_univ_three]
  by_cases hc : c = 0
  · subst hc
    simp [rudinCoeff, signOfFin3]
  · simp only [rudinCoeff, hc, ↓reduceIte, signOfFin3, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_mul, one_mul, neg_one_mul, fourierChar_zero, mul_one]
    have hcn : (‖c‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hc
    have hre : ((c * fourierChar phi).re : ℂ) =
        (c * fourierChar phi + starRingEnd ℂ c * fourierChar (-phi)) / 2 := by
      rw [fourierChar_neg phi, ← map_mul]
      have hconj := Complex.add_conj (c * fourierChar phi)
      have hsub : (c * fourierChar phi + starRingEnd ℂ (c * fourierChar phi)) =
          ((2 * (c * fourierChar phi).re : ℝ) : ℂ) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hconj
      rw [hsub]
      push_cast
      ring
    push_cast
    rw [hre]
    have hcn_c : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcn
    field_simp [hcn_c]
    ring

private theorem rudin_pointwise_exp_bound (σ : ℝ) (c : ℂ) (phi : ℝ) :
    Real.exp (σ * (c * fourierChar phi).re) ≤
      (∑ s : Fin 3, rudinCoeff σ c s * fourierChar ((signOfFin3 s : ℝ) * phi)).re := by
  rw [rudin_factor_eq_real]
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [hc, ↓reduceIte, Complex.ofReal_re]
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hre_le : |(c * fourierChar phi).re| ≤ ‖c‖ := by
      calc |(c * fourierChar phi).re|
          ≤ ‖c * fourierChar phi‖ := Complex.abs_re_le_norm _
        _ = ‖c‖ := by rw [norm_mul, norm_fourierChar, mul_one]
    have ht : |(c * fourierChar phi).re / ‖c‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hcn]
      exact (div_le_one hcn).mpr hre_le
    have hmul : σ * (c * fourierChar phi).re = (σ * ‖c‖) * ((c * fourierChar phi).re / ‖c‖) := by
      field_simp [hcn.ne']
    rw [hmul]
    exact exp_mul_le_cosh_add_sinh ht

/-- **JLY '26 Lemma 4.1.5 (`jly26_coarse_rudin_ineq`):**
Exponential moment bound for trigonometric polynomials over `κ`-dissociated sets
whenever `|ν̂(ζ)| ≤ η` for all `‖ζ‖_{𝕋^n} ≥ κ`. -/
theorem jly26_coarse_rudin_ineq {n : Nat} (ν : FinDist (Fin n → ℤ))
    {κ η σ : ℝ} (hη : 0 ≤ η) (hσ : 0 ≤ σ)
    (hdecay : ∀ ζ : Fin n → ℝ, κ ≤ torusNorm ζ → ‖fourierHat ν ζ‖ ≤ η)
    (T : Finset (Fin n → ℝ)) (hT : IsKappaDissociated κ T)
    (c : (Fin n → ℝ) → ℂ) :
    let F : (Fin n → ℤ) → ℝ := fun x =>
      (∑ ξ ∈ T, c ξ * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ))).re
    ν.expect (fun x => Real.exp (σ * F x)) ≤
      Real.exp ((σ ^ 2 / 2) * ∑ ξ ∈ T, ‖c ξ‖ ^ 2) +
        η * Real.exp (σ * ∑ ξ ∈ T, ‖c ξ‖) := by
  intro F
  let k := T.card
  let e : Fin k ≃ T := (Finset.equivFin T).symm
  let factor : Fin k → (Fin n → ℤ) → ℂ := fun j x =>
    ∑ s : Fin 3, rudinCoeff σ (c (e j).1) s *
      fourierChar ((signOfFin3 s : ℝ) * ∑ i : Fin n, (e j).1 i * (x i : ℝ))
  have hfactor_re : ∀ j (x : Fin n → ℤ),
      factor j x = ((factor j x).re : ℂ) := fun j x => by
    have hr : ∃ r : ℝ, factor j x = (r : ℂ) := by
      dsimp only [factor]
      rw [rudin_factor_eq_real]
      by_cases hc : c (e j).1 = 0
      · exact ⟨1, by simp [hc]⟩
      · split_ifs
        exact ⟨_, rfl⟩
    rcases hr with ⟨r, hr⟩
    rw [hr, Complex.ofReal_re]
  have hfactor_nn : ∀ j (x : Fin n → ℤ), 0 ≤ (factor j x).re := fun j x =>
    le_trans (Real.exp_pos _).le (rudin_pointwise_exp_bound σ (c (e j).1) _)
  have hpoint : ∀ x : Fin n → ℤ,
      Real.exp (σ * F x) ≤ (∏ j : Fin k, factor j x).re := by
    intro x
    have hF : F x = ∑ j : Fin k, (c (e j).1 * fourierChar (∑ i : Fin n, (e j).1 i * (x i : ℝ))).re := by
      dsimp only [F]
      rw [Complex.re_sum, ← Finset.sum_coe_sort T]
      exact Fintype.sum_equiv e.symm
        (fun ξ : T => (c ξ.1 * fourierChar (∑ i : Fin n, ξ.1 i * (x i : ℝ))).re)
        (fun j : Fin k => (c (e j).1 * fourierChar (∑ i : Fin n, (e j).1 i * (x i : ℝ))).re)
        (fun ξ => by simp)
    have hexp_prod : Real.exp (σ * F x) =
        ∏ j : Fin k, Real.exp (σ * (c (e j).1 * fourierChar (∑ i : Fin n, (e j).1 i * (x i : ℝ))).re) := by
      rw [hF, Finset.mul_sum, Real.exp_sum]
    have hprod_le : (∏ j : Fin k,
          Real.exp (σ * (c (e j).1 * fourierChar (∑ i : Fin n, (e j).1 i * (x i : ℝ))).re)) ≤
        ∏ j : Fin k, (factor j x).re :=
      Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ =>
        rudin_pointwise_exp_bound σ (c (e j).1) _
    have hprod_eq : ((∏ j : Fin k, (factor j x).re : ℝ) : ℂ) = ∏ j : Fin k, factor j x := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => (hfactor_re j x).symm
    have hre_prod : (∏ j : Fin k, factor j x).re = ∏ j : Fin k, (factor j x).re := by
      have h := congrArg Complex.re hprod_eq
      rw [Complex.ofReal_re] at h
      exact h.symm
    rw [hexp_prod, hre_prod]
    exact hprod_le
  have hexpect_le : ν.expect (fun x => Real.exp (σ * F x)) ≤
      (ν.expectC (fun x => ∏ j : Fin k, factor j x)).re := by
    unfold FinDist.expect FinDist.expectC
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcx : ((ν.prob x : ℂ) * ∏ j : Fin k, factor j x).re =
        ν.prob x * (∏ j : Fin k, factor j x).re := by simp
    rw [hcx]
    exact mul_le_mul_of_nonneg_left (hpoint x) (ν.nonneg x)
  let gCoeff : (Fin k → Fin 3) → ℂ := fun g =>
    ∏ j : Fin k, rudinCoeff σ (c (e j).1) (g j)
  let gFreq : (Fin k → Fin 3) → (Fin n → ℝ) := fun g i =>
    ∑ j : Fin k, (signOfFin3 (g j) : ℝ) * (e j).1 i
  have hprod_expand : ∀ x : Fin n → ℤ,
      (∏ j : Fin k, factor j x) =
        ∑ g : Fin k → Fin 3,
          gCoeff g * fourierChar (∑ i : Fin n, gFreq g i * (x i : ℝ)) := by
    intro x
    dsimp only [factor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hchars : (∏ j : Fin k,
          fourierChar ((signOfFin3 (g j) : ℝ) * ∑ i : Fin n, (e j).1 i * (x i : ℝ))) =
        fourierChar (∑ j : Fin k,
          (signOfFin3 (g j) : ℝ) * ∑ i : Fin n, (e j).1 i * (x i : ℝ)) := by
      clear hpoint hexpect_le
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, fourierChar_add, ih]
    rw [hchars]
    congr 1
    dsimp only [gFreq]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hexpectC_eq : ν.expectC (fun x => ∏ j : Fin k, factor j x) =
      ∑ g : Fin k → Fin 3, gCoeff g * fourierHat ν (fun i => -gFreq g i) := by
    unfold FinDist.expectC fourierHat
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold FinDist.expectC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    have hneg : (-∑ i : Fin n, (-gFreq g i) * (x i : ℝ)) =
        ∑ i : Fin n, gFreq g i * (x i : ℝ) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hneg]
    ring
  let g0 : Fin k → Fin 3 := fun _ => 0
  have hsplit : (∑ g : Fin k → Fin 3, gCoeff g * fourierHat ν (fun i => -gFreq g i)) =
      gCoeff g0 * fourierHat ν (fun i => -gFreq g0 i) +
        ∑ g ∈ Finset.univ.erase g0, gCoeff g * fourierHat ν (fun i => -gFreq g i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g0)]
  have hg0_freq : (fun i : Fin n => -gFreq g0 i) = 0 := by
    funext i
    simp [gFreq, g0, signOfFin3]
  have hhat0 : fourierHat ν 0 = 1 := by
    unfold fourierHat FinDist.expectC
    have hs : ∑ x ∈ ν.supp, (ν.prob x : ℂ) * fourierChar (-∑ i : Fin n, (0 : Fin n → ℝ) i * (x i : ℝ)) =
        ∑ x ∈ ν.supp, (ν.prob x : ℂ) :=
      Finset.sum_congr rfl fun x _ => by simp
    rw [hs, ← Complex.ofReal_sum, ν.sum_one, Complex.ofReal_one]
  have hg0_bound : (gCoeff g0 * fourierHat ν (fun i => -gFreq g0 i)).re ≤
      Real.exp ((σ ^ 2 / 2) * ∑ ξ ∈ T, ‖c ξ‖ ^ 2) := by
    rw [hg0_freq, hhat0, mul_one]
    have hcg0 : gCoeff g0 = ((∏ j : Fin k, Real.cosh (σ * ‖c (e j).1‖) : ℝ) : ℂ) := by
      simp only [gCoeff, g0, rudinCoeff, Complex.ofReal_prod]
    rw [hcg0, Complex.ofReal_re]
    calc ∏ j : Fin k, Real.cosh (σ * ‖c (e j).1‖)
        ≤ ∏ j : Fin k, Real.exp ((σ * ‖c (e j).1‖) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le) fun j _ =>
            real_cosh_le_exp_sq_half _
      _ = Real.exp (∑ j : Fin k, (σ * ‖c (e j).1‖) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp ((σ ^ 2 / 2) * ∑ ξ ∈ T, ‖c ξ‖ ^ 2) := by
          congr 1
          have hs : (∑ j : Fin k, (σ * ‖c (e j).1‖) ^ 2 / 2) =
              (σ ^ 2 / 2) * ∑ j : Fin k, ‖c (e j).1‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hs]
          congr 1
          rw [← Finset.sum_coe_sort T]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hnon0_bound : ∀ g : Fin k → Fin 3, g ≠ g0 →
      ‖fourierHat ν (fun i => -gFreq g i)‖ ≤ η := by
    intro g hg
    have hex : ∃ j : Fin k, g j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hg
      funext j
      exact hall j
    rcases hex with ⟨j0, hj0⟩
    let ε : (Fin n → ℝ) → ℤ := fun ξ =>
      if hξ : ξ ∈ T then signOfFin3 (g (e.symm ⟨ξ, hξ⟩)) else 0
    have hε_at : ∀ (ξ) (hξ : ξ ∈ T), ε ξ = signOfFin3 (g (e.symm ⟨ξ, hξ⟩)) := fun ξ hξ => by
      simp [ε, hξ]
    have hε_vals : ∀ ξ ∈ T, ε ξ = -1 ∨ ε ξ = 0 ∨ ε ξ = 1 := by
      intro ξ hξ
      rw [hε_at ξ hξ]
      have h012 : g (e.symm ⟨ξ, hξ⟩) = 0 ∨ g (e.symm ⟨ξ, hξ⟩) = 1 ∨ g (e.symm ⟨ξ, hξ⟩) = 2 := by
        omega
      rcases h012 with h | h | h <;> simp [h, signOfFin3]
    have hε_ne : ∃ ξ ∈ T, ε ξ ≠ 0 := by
      refine ⟨(e j0).1, (e j0).2, ?_⟩
      rw [hε_at _ (e j0).2]
      have hsymm : e.symm (e j0) = j0 := e.symm_apply_apply j0
      have heq : (⟨(e j0).1, (e j0).2⟩ : T) = e j0 := Subtype.ext rfl
      rw [heq, hsymm]
      have h012 : g j0 = 0 ∨ g j0 = 1 ∨ g j0 = 2 := by omega
      rcases h012 with h | h | h
      · exact False.elim (hj0 h)
      · simp [h, signOfFin3]
      · simp [h, signOfFin3]
    have hdiss := hT ε hε_vals hε_ne
    have hfreq_eq : (fun i => ∑ ξ ∈ T, (ε ξ : ℝ) * ξ i) = gFreq g := by
      funext i
      rw [← Finset.sum_coe_sort T]
      refine (Fintype.sum_equiv e (fun j => (signOfFin3 (g j) : ℝ) * (e j).1 i)
        (fun x => (ε x.1 : ℝ) * x.1 i) fun j => ?_).symm
      rw [hε_at _ (e j).2]
      have heq : (⟨(e j).1, (e j).2⟩ : T) = e j := Subtype.ext rfl
      rw [heq, e.symm_apply_apply]
    have hnorm_neg : torusNorm (fun i => -gFreq g i) = torusNorm (gFreq g) := by
      exact torusNorm_neg (gFreq g)
    rw [hfreq_eq] at hdiss
    exact hdecay _ (by rw [hnorm_neg]; exact hdiss)
  have htail_bound :
      (∑ g ∈ Finset.univ.erase g0, gCoeff g * fourierHat ν (fun i => -gFreq g i)).re ≤
        η * Real.exp (σ * ∑ ξ ∈ T, ‖c ξ‖) := by
    calc (∑ g ∈ Finset.univ.erase g0, gCoeff g * fourierHat ν (fun i => -gFreq g i)).re
        ≤ ‖∑ g ∈ Finset.univ.erase g0, gCoeff g * fourierHat ν (fun i => -gFreq g i)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ g ∈ Finset.univ.erase g0, ‖gCoeff g * fourierHat ν (fun i => -gFreq g i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ g ∈ Finset.univ.erase g0, ‖gCoeff g‖ * η := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hnon0_bound g (Finset.ne_of_mem_erase hg)) (norm_nonneg _)
      _ ≤ ∑ g : Fin k → Fin 3, ‖gCoeff g‖ * η := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
          intro g _ _
          exact mul_nonneg (norm_nonneg _) hη
      _ = η * ∑ g : Fin k → Fin 3, ∏ j : Fin k, ‖rudinCoeff σ (c (e j).1) (g j)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp only [gCoeff]
          rw [norm_prod]
          ring
      _ = η * ∏ j : Fin k, ∑ s : Fin 3, ‖rudinCoeff σ (c (e j).1) s‖ := by
          congr 1
          exact (Fintype.prod_sum (fun j s => ‖rudinCoeff σ (c (e j).1) s‖)).symm
      _ = η * ∏ j : Fin k, Real.exp (σ * ‖c (e j).1‖) := by
          congr 1
          refine Finset.prod_congr rfl fun j _ => rudinCoeff_norm_sum hσ (c (e j).1)
      _ = η * Real.exp (σ * ∑ ξ ∈ T, ‖c ξ‖) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
          congr 3
          rw [← Finset.sum_coe_sort T]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  calc ν.expect (fun x => Real.exp (σ * F x))
      ≤ (ν.expectC (fun x => ∏ j : Fin k, factor j x)).re := hexpect_le
    _ = (gCoeff g0 * fourierHat ν (fun i => -gFreq g0 i)).re +
          (∑ g ∈ Finset.univ.erase g0, gCoeff g * fourierHat ν (fun i => -gFreq g i)).re := by
        rw [hexpectC_eq, hsplit, Complex.add_re]
    _ ≤ Real.exp ((σ ^ 2 / 2) * ∑ ξ ∈ T, ‖c ξ‖ ^ 2) + η * Real.exp (σ * ∑ ξ ∈ T, ‖c ξ‖) :=
        add_le_add hg0_bound htail_bound

/-- **JLY '26 Corollary 4.1.6 (`jly26_dissociated_large_spectrum_card_le`):**
For an `α`-dense piece `μ` of a measure `γ` satisfying Gaussian Fourier decay
`|γ̂(ζ)| ≤ exp(-R² ‖ζ‖² / 5)` at `κ = 5 √S / R` (`S = log₂(2 / α)`), any `κ`-dissociated
subset `A ⊆ Λ₂(μ)` has cardinality strictly less than `14 S`. -/
theorem jly26_dissociated_large_spectrum_card_le {n : Nat}
    {μ γ : FinDist (Fin n → ℤ)} {R α : ℝ}
    (hd : μ.IsDensePiece γ α)
    (S : ℝ) (hS_def : S = Real.log (2 / α) / Real.log 2)
    (κ : ℝ) (hκ_def : κ = 5 * Real.sqrt S / R)
    (hR : 0 < R)
    (hgauss : ∀ ζ : Fin n → ℝ,
      κ ≤ torusNorm ζ → ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5))
    (A : Finset (Fin n → ℝ)) (hA_spec : ∀ ξ ∈ A, ξ ∈ largeSpectrum μ 2)
    (hA_dissoc : IsKappaDissociated κ A) :
    (A.card : ℝ) < 14 * S := by
  have hα_pos : 0 < α := hd.1
  have hα_le : α ≤ 1 := hd.2.1
  have htwo_le : (2 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα_pos]
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_ge : 1 ≤ S := by
    rw [hS_def, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) htwo_le
  have hS_pos : 0 < S := lt_of_lt_of_le (by norm_num) hS_ge
  by_contra hge
  push Not at hge
  let m : ℝ := (A.card : ℝ)
  have hm_ge : 14 * S ≤ m := hge
  have hm_pos : 0 < m := by linarith
  have hphase : ∀ ξ ∈ A, ∃ c : ℂ, ‖c‖ = 1 ∧
      (μ.expectC (fun x => c * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ)))).re =
        ‖fourierHat μ ξ‖ := by
    intro ξ _
    by_cases h0 : fourierHat μ ξ = 0
    · refine ⟨1, by simp, ?_⟩
      have hconj : μ.expectC (fun x => 1 * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ))) =
          starRingEnd ℂ (fourierHat μ ξ) := by
        unfold fourierHat FinDist.expectC
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        rw [one_mul, map_mul, Complex.conj_ofReal, ← fourierChar_neg]
        simp
      rw [hconj, h0, map_zero, Complex.zero_re, norm_zero]
    · let u : ℂ := ((‖fourierHat μ ξ‖ : ℝ) : ℂ) / fourierHat μ ξ
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      refine ⟨starRingEnd ℂ u, by simp [hu_norm], ?_⟩
      have heq : μ.expectC (fun x => starRingEnd ℂ u * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ))) =
          starRingEnd ℂ (u * fourierHat μ ξ) := by
        unfold fourierHat FinDist.expectC
        rw [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        rw [map_mul, Complex.conj_ofReal, fourierChar_neg, Complex.conj_conj]
        ring
      have hmul : u * fourierHat μ ξ = ((‖fourierHat μ ξ‖ : ℝ) : ℂ) := by
        dsimp only [u]
        exact div_mul_cancel₀ _ h0
      rw [heq, hmul, Complex.conj_ofReal, Complex.ofReal_re]
  choose c hc_norm hc_re using hphase
  let c0 : (Fin n → ℝ) → ℂ := fun ξ => if h : ξ ∈ A then c ξ h else 0
  let F : (Fin n → ℤ) → ℝ := fun x =>
    (∑ ξ ∈ A, c0 ξ * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ))).re
  have hEF_ge : m / 2 ≤ μ.expect F := by
    have hsum : μ.expect F =
        ∑ ξ ∈ A, (μ.expectC (fun x => c0 ξ * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ)))).re := by
      unfold FinDist.expect FinDist.expectC
      dsimp only [F]
      simp_rw [Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum]
    have hterm : ∀ ξ ∈ A, (1 / 2 : ℝ) ≤
        (μ.expectC (fun x => c0 ξ * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ)))).re := by
      intro ξ hξ
      have hc0 : c0 ξ = c ξ hξ := by simp [c0, hξ]
      rw [hc0, hc_re ξ hξ]
      have hs := hA_spec ξ hξ
      dsimp only [largeSpectrum] at hs
      norm_num at hs
      exact hs
    calc m / 2 = ∑ _ξ ∈ A, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp [m]; ring
      _ ≤ ∑ ξ ∈ A, (μ.expectC (fun x => c0 ξ * fourierChar (∑ i : Fin n, ξ i * (x i : ℝ)))).re :=
          Finset.sum_le_sum hterm
  let lam : ℝ := 4 * S / m
  have hlam_pos : 0 < lam := div_pos (by linarith) hm_pos
  have hlower : Real.exp (2 * S) ≤ μ.expect (fun x => Real.exp (lam * F x)) := by
    have h2S : 2 * S ≤ lam * μ.expect F := by
      calc 2 * S = lam * (m / 2) := by dsimp [lam]; field_simp [hm_pos.ne']; ring
        _ ≤ lam * μ.expect F := mul_le_mul_of_nonneg_left hEF_ge hlam_pos.le
    calc Real.exp (2 * S) ≤ Real.exp (lam * μ.expect F) := Real.exp_le_exp.mpr h2S
      _ = Real.exp (μ.expect (fun x => lam * F x)) := by
          congr 1
          unfold FinDist.expect
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ μ.expect (fun x => Real.exp (lam * F x)) := μ.exp_expect_le _
  have hdecay : ∀ ζ : Fin n → ℝ, κ ≤ torusNorm ζ → ‖fourierHat γ ζ‖ ≤ Real.exp (-5 * S) := by
    intro ζ hζ
    refine le_trans (hgauss ζ hζ) (Real.exp_le_exp.mpr ?_)
    have hκ_nn : 0 ≤ κ := by rw [hκ_def]; positivity
    have hsq : κ ^ 2 ≤ torusNorm ζ ^ 2 := by
      exact sq_le_sq' (by linarith) hζ
    have hκsq : κ ^ 2 = 25 * S / R ^ 2 := by
      rw [hκ_def, div_pow, mul_pow, Real.sq_sqrt hS_pos.le]
      ring
    have hr2 : R ^ 2 * κ ^ 2 / 5 = 5 * S := by
      rw [hκsq]
      field_simp [hR.ne']
      ring
    nlinarith [sq_nonneg R]
  have hrudin := jly26_coarse_rudin_ineq γ (Real.exp_pos _).le hlam_pos.le hdecay A hA_dissoc c0
  have hnorm_sum_sq : ∑ ξ ∈ A, ‖c0 ξ‖ ^ 2 = m := by
    have h1 : ∀ ξ ∈ A, ‖c0 ξ‖ ^ 2 = 1 := fun ξ hξ => by
      have hc0 : c0 ξ = c ξ hξ := by simp [c0, hξ]
      rw [hc0, hc_norm ξ hξ, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnorm_sum : ∑ ξ ∈ A, ‖c0 ξ‖ = m := by
    have h1 : ∀ ξ ∈ A, ‖c0 ξ‖ = 1 := fun ξ hξ => by
      have hc0 : c0 ξ = c ξ hξ := by simp [c0, hξ]
      rw [hc0, hc_norm ξ hξ]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hgamma_ub : γ.expect (fun x => Real.exp (lam * F x)) ≤
      Real.exp (4 / 7 * S) + Real.exp (-S) := by
    have hr := hrudin
    dsimp only at hr
    rw [hnorm_sum_sq, hnorm_sum] at hr
    have h1 : lam ^ 2 / 2 * m ≤ 4 / 7 * S := by
      have hlam_eq : lam ^ 2 / 2 * m = 8 * S ^ 2 / m := by
        dsimp [lam]; field_simp [hm_pos.ne']; ring
      rw [hlam_eq, div_le_iff₀ hm_pos]
      nlinarith
    have h2 : Real.exp (-5 * S) * Real.exp (lam * m) = Real.exp (-S) := by
      have hlm : lam * m = 4 * S := by dsimp [lam]; field_simp [hm_pos.ne']
      rw [hlm, ← Real.exp_add]
      congr 1; ring
    linarith [Real.exp_le_exp.mpr h1]
  have hμ_ub : μ.expect (fun x => Real.exp (lam * F x)) ≤
      α⁻¹ * (Real.exp (4 / 7 * S) + Real.exp (-S)) := by
    have hdens := μ.expect_le_inv_mul hd (f := fun x => Real.exp (lam * F x))
      (fun x => (Real.exp_pos _).le)
    exact le_trans hdens (mul_le_mul_of_nonneg_left hgamma_ub (inv_nonneg.mpr hα_pos.le))
  have hα_lt : α⁻¹ < Real.exp (S * Real.log 2) := by
    have h2a : 2 / α = Real.exp (S * Real.log 2) := by
      have hsl : S * Real.log 2 = Real.log (2 / α) := by
        rw [hS_def]; field_simp [hlog2_pos.ne']
      rw [hsl, Real.exp_log (div_pos (by norm_num) hα_pos)]
    have hpos : 0 < 2 / α := div_pos (by norm_num) hα_pos
    have ha1 : α⁻¹ = (2 / α) / 2 := by ring
    linarith [h2a, ha1]
  have hsum_pos : 0 < Real.exp (4 / 7 * S) + Real.exp (-S) := by positivity
  have hstrict : Real.exp (2 * S) <
      Real.exp (S * Real.log 2) * (Real.exp (4 / 7 * S) + Real.exp (-S)) := by
    have hmul := mul_lt_mul_of_pos_right hα_lt hsum_pos
    linarith
  have hprod_lt : Real.exp (S * Real.log 2) * (Real.exp (4 / 7 * S) + Real.exp (-S)) ≤
      Real.exp (1.27 * S) + 1 := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have he1 : S * Real.log 2 + 4 / 7 * S ≤ 1.27 * S := by nlinarith
    have he2 : S * Real.log 2 + -S ≤ 0 := by nlinarith
    linarith [Real.exp_le_exp.mpr he1, Real.exp_le_exp.mpr he2, Real.exp_zero]
  have hexp_gap : Real.exp (1.27 * S) + 1 ≤ Real.exp (2 * S) := by
    have hexp073 : (2 : ℝ) < Real.exp (0.73 : ℝ) := by
      have h1 : (2.71 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have h3 : (2.71 : ℝ) ^ 3 ≤ Real.exp 3 := by
        have hp := pow_le_pow_left₀ (by norm_num) h1 3
        rw [← Real.exp_nat_mul] at hp
        simpa using hp
      have hm : (0.92 : ℝ) ≤ Real.exp (-0.08 : ℝ) := by
        linarith [Real.add_one_le_exp (-0.08 : ℝ)]
      have hp4 : (2 : ℝ) ^ 4 < (Real.exp (0.73 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have heq : (4 : Nat) * (0.73 : ℝ) = 3 + (-0.08 : ℝ) := by norm_num
        simp only [Nat.cast_ofNat] at heq ⊢
        rw [show (4 : ℝ) * (0.73 : ℝ) = 3 + (-0.08 : ℝ) by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (3 : ℝ), Real.exp_pos (-0.08 : ℝ)]
      exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hp4
    have hexp_s : 2 ≤ Real.exp (0.73 * S) := by
      exact le_trans hexp073.le (Real.exp_le_exp.mpr (by nlinarith))
    have hexp_one : 1 ≤ Real.exp (1.27 * S) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul : Real.exp (1.27 * S) + 1 ≤ Real.exp (1.27 * S) * Real.exp (0.73 * S) := by
      nlinarith [Real.exp_pos (1.27 * S)]
    rw [← Real.exp_add] at hmul
    simpa [show (1.27 : ℝ) * S + 0.73 * S = 2 * S by ring] using hmul
  linarith

/-! ## Section 4: Greedy Chains, Gram Volume, & Subgroup Extraction (`JLY '26` §4.2) -/

/-- Canonical representative in `[0, 1)^n` of a point on `𝕋^n = ℝ^n / ℤ^n`. -/
noncomputable def torusFract {n : Nat} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Int.fract (x i)

/-- Every coordinate of `torusFract x` lies in `[0, 1)`. -/
theorem torusFract_mem_Ico {n : Nat} (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ torusFract x i ∧ torusFract x i < 1 :=
  ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩

/-- `torusFract x` differs from `x` by an integer vector `i ↦ ⌊x i⌋`. -/
theorem torusFract_sub_eq_floor {n : Nat} (x : Fin n → ℝ) (i : Fin n) :
    torusFract x i = x i - (⌊x i⌋ : ℝ) :=
  rfl

/-- `torusFract` is invariant under integer vector shifts. -/
theorem torusFract_add_int {n : Nat} (x : Fin n → ℝ) (k : Fin n → ℤ) :
    torusFract (fun i => x i + (k i : ℝ)) = torusFract x := by
  funext i
  exact Int.fract_add_intCast (x i) (k i)

/-- `torusFract x = x` when all coordinates of `x` already lie in `[0, 1)`. -/
theorem torusFract_eq_self {n : Nat} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) : torusFract x = x := by
  funext i
  exact Int.fract_eq_self.mpr (hx i)

/-- Equality of canonical representatives characterizes equality modulo `ℤ^n`. -/
theorem torusFract_eq_iff {n : Nat} (x y : Fin n → ℝ) :
    torusFract x = torusFract y ↔ ∀ i, ∃ k : ℤ, x i - y i = (k : ℝ) := by
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [torusFract, Int.fract] at hi
    exact ⟨⌊x i⌋ - ⌊y i⌋, by push_cast; linarith⟩
  · intro h
    let k : Fin n → ℤ := fun i => Classical.choose (h i)
    have hk : ∀ i, y i + (k i : ℝ) = x i := fun i => by
      have hspec := Classical.choose_spec (h i)
      dsimp [k]
      linarith
    have hx : x = fun i => y i + (k i : ℝ) := funext fun i => (hk i).symm
    rw [hx, torusFract_add_int]

/-- `torusFract` preserves addition modulo `ℤ^n`. -/
theorem torusFract_add_left {n : Nat} (x y : Fin n → ℝ) :
    torusFract (fun i => torusFract x i + y i) = torusFract (fun i => x i + y i) := by
  have hk : ∀ i, (torusFract x i + y i) = (x i + y i) + ((-⌊x i⌋ : ℤ) : ℝ) := fun i => by
    simp only [torusFract, Int.fract, Int.cast_neg]
    ring
  simp_rw [hk]
  exact torusFract_add_int _ _

/-- `torusFract` preserves integer scalar multiplication modulo `ℤ^n`. -/
theorem torusFract_int_mul {n : Nat} (m : ℤ) (x : Fin n → ℝ) :
    torusFract (fun i => (m : ℝ) * torusFract x i) = torusFract (fun i => (m : ℝ) * x i) := by
  have hk : ∀ i, (m : ℝ) * torusFract x i = (m : ℝ) * x i + ((-(m * ⌊x i⌋) : ℤ) : ℝ) := fun i => by
    simp only [torusFract, Int.fract, Int.cast_neg, Int.cast_mul]
    ring
  simp_rw [hk]
  exact torusFract_add_int _ _

/-- `torusNorm` is invariant under `torusFract`. -/
theorem torusNorm_torusFract {n : Nat} (x : Fin n → ℝ) :
    torusNorm (torusFract x) = torusNorm x := by
  have hx : torusFract x = fun i => x i + ((-⌊x i⌋ : ℤ) : ℝ) := funext fun i => by
    simp [torusFract, Int.fract, sub_eq_add_neg]
  rw [hx]
  exact torusNorm_add_int x _

/-- Shortest symmetric lift of `x : Fin n → ℝ` into `[-1/2, 1/2)^n`. -/
noncomputable def torusLift {n : Nat} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - (⌊x i + 1 / 2⌋ : ℝ)

/-- Every coordinate of `torusLift x` lies in `[-1/2, 1/2)`. -/
theorem torusLift_mem_Ico {n : Nat} (x : Fin n → ℝ) (i : Fin n) :
    -1 / 2 ≤ torusLift x i ∧ torusLift x i < 1 / 2 := by
  unfold torusLift
  have h1 : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
  have h2 : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

/-- `|torusLift x i| = torusDistOne (x i)`. -/
theorem abs_torusLift {n : Nat} (x : Fin n → ℝ) (i : Fin n) :
    |torusLift x i| = torusDistOne (x i) := rfl

/-- `torusFract (torusLift x) = torusFract x`. -/
theorem torusFract_torusLift {n : Nat} (x : Fin n → ℝ) :
    torusFract (torusLift x) = torusFract x := by
  have hx : torusLift x = fun i => x i + ((-⌊x i + 1 / 2⌋ : ℤ) : ℝ) := funext fun i => by
    simp [torusLift, sub_eq_add_neg]
  rw [hx]
  exact torusFract_add_int x _

/-- Euclidean inner product on `Fin n → ℝ`. -/
noncomputable def dotR {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
noncomputable def l2NormSq {n : Nat} (x : Fin n → ℝ) : ℝ :=
  dotR x x

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def l2Norm {n : Nat} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg {n : Nat} (x : Fin n → ℝ) : 0 ≤ l2NormSq x := by
  unfold l2NormSq dotR
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {n : Nat} (x : Fin n → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

/-- `l2Norm x ^ 2 = l2NormSq x`. -/
theorem l2Norm_sq {n : Nat} (x : Fin n → ℝ) : l2Norm x ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

/-- Symmetry of `dotR`. -/
theorem dotR_comm {n : Nat} (x y : Fin n → ℝ) : dotR x y = dotR y x := by
  unfold dotR
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Bilinear scaling on the left for `dotR`. -/
theorem dotR_smul_left {n : Nat} (c : ℝ) (x y : Fin n → ℝ) :
    dotR (fun i => c * x i) y = c * dotR x y := by
  unfold dotR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Bilinear sum on the left for `dotR`. -/
theorem dotR_sum_left {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (y : Fin n → ℝ) :
    dotR (fun k => ∑ j ∈ s, f j k) y = ∑ j ∈ s, dotR (f j) y := by
  unfold dotR
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- Bilinear sum on the right for `dotR`. -/
theorem dotR_sum_right {n : Nat} {ι : Type*} (s : Finset ι) (x : Fin n → ℝ) (f : ι → Fin n → ℝ) :
    dotR x (fun k => ∑ j ∈ s, f j k) = ∑ j ∈ s, dotR x (f j) := by
  rw [dotR_comm, dotR_sum_left]
  refine Finset.sum_congr rfl fun j _ => dotR_comm _ _

/-- Pythagoras identity for orthogonal vectors `dotR x y = 0`. -/
theorem l2NormSq_add_of_orth {n : Nat} {x y : Fin n → ℝ} (h : dotR x y = 0) :
    l2NormSq (fun i => x i + y i) = l2NormSq x + l2NormSq y := by
  unfold l2NormSq dotR at *
  have hex : ∑ i : Fin n, (x i + y i) * (x i + y i) =
      (∑ i : Fin n, x i * x i) + 2 * (∑ i : Fin n, x i * y i) + ∑ i : Fin n, y i * y i := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hex, h]
  ring

/-- Squared norm of a sum of pairwise orthogonal vectors. -/
theorem l2NormSq_sum_of_orth {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dotR (f i) (f j) = 0) :
    l2NormSq (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, l2NormSq (f i) := by
  unfold l2NormSq
  rw [dotR_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dotR_sum_right, Finset.sum_eq_single i]
  · intro j hj hji
    exact horth i hi j hj hji.symm
  · intro hni; exact False.elim (hni hi)

/-- Cauchy–Schwarz inequality for `dotR`. -/
theorem dotR_abs_le {n : Nat} (x y : Fin n → ℝ) :
    |dotR x y| ≤ l2Norm x * l2Norm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x y
  have hsq : |dotR x y| ^ 2 ≤ (l2Norm x * l2Norm y) ^ 2 := by
    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq]
    simpa [dotR, l2NormSq, sq] using hcs
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y))).2

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {n : Nat} (x y : Fin n → ℝ) :
    l2Norm (fun i => x i + y i) ≤ l2Norm x + l2Norm y := by
  have hsq : l2NormSq (fun i => x i + y i) ≤ (l2Norm x + l2Norm y) ^ 2 := by
    have hexp : l2NormSq (fun i => x i + y i) = l2NormSq x + 2 * dotR x y + l2NormSq y := by
      simp only [l2NormSq, dotR, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hd := (abs_le.mp (dotR_abs_le x y)).2
    nlinarith [l2Norm_sq x, l2Norm_sq y]
  rw [← Real.sqrt_sq (add_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y))]
  exact Real.sqrt_le_sqrt hsq

/-- Homogeneous scaling of `l2Norm`. -/
theorem l2Norm_smul {n : Nat} (c : ℝ) (x : Fin n → ℝ) :
    l2Norm (fun i => c * x i) = |c| * l2Norm x := by
  unfold l2Norm l2NormSq dotR
  have hsum : (∑ i : Fin n, (c * x i) * (c * x i)) = c ^ 2 * ∑ i : Fin n, x i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Coordinatewise bound `|x i| ≤ l2Norm x`. -/
theorem abs_le_l2Norm {n : Nat} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ l2Norm x := by
  have hle : (x i) ^ 2 ≤ l2NormSq x := by
    unfold l2NormSq dotR
    have hterm := Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    linarith [show x i * x i = (x i) ^ 2 by ring]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Shortest-lift norm identity `l2Norm (torusLift x) = torusNorm x`. -/
theorem l2Norm_torusLift {n : Nat} (x : Fin n → ℝ) :
    l2Norm (torusLift x) = torusNorm x := by
  unfold l2Norm l2NormSq dotR torusNorm torusNormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← abs_torusLift x i, sq_abs, sq]

/-- `torusNorm x ≤ l2Norm x`. -/
theorem torusNorm_le_l2Norm {n : Nat} (x : Fin n → ℝ) : torusNorm x ≤ l2Norm x := by
  unfold torusNorm torusNormSq l2Norm l2NormSq dotR
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h1 := torusDistOne_le_abs_sub_int (x i) 0
  simp only [Int.cast_zero, sub_zero] at h1
  have hsq : torusDistOne (x i) ^ 2 ≤ |x i| ^ 2 :=
    sq_le_sq' (by linarith [torusDistOne_nonneg (x i), abs_nonneg (x i)]) h1
  simpa [sq_abs, sq] using hsq

/-- If a real lift `w` of `h` has `l2Norm w < 1 / 2`, then `w = torusLift h`. -/
theorem eq_torusLift_of_l2Norm_lt_half {n : Nat} {w h : Fin n → ℝ}
    (hlift : torusFract w = torusFract h) (hw : l2Norm w < 1 / 2) :
    w = torusLift h := by
  funext i
  rcases (torusFract_eq_iff w h).mp hlift i with ⟨k, hk⟩
  have hwi : |w i| < 1 / 2 := lt_of_le_of_lt (abs_le_l2Norm w i) hw
  have hw_bounds := abs_lt.mp hwi
  have hlift_b := torusLift_mem_Ico h i
  have hm : w i - torusLift h i = ((k + ⌊h i + 1 / 2⌋ : ℤ) : ℝ) := by
    unfold torusLift; push_cast; linarith
  have hm_lt : |((k + ⌊h i + 1 / 2⌋ : ℤ) : ℝ)| < 1 := by
    rw [← hm, abs_lt]; constructor <;> linarith
  have hm_int : (-1 : ℤ) < k + ⌊h i + 1 / 2⌋ ∧ k + ⌊h i + 1 / 2⌋ < 1 := by
    exact_mod_cast (abs_lt.mp hm_lt)
  have hm0 : k + ⌊h i + 1 / 2⌋ = 0 := by omega
  rw [hm0, Int.cast_zero] at hm
  linarith

/-- Triangle inequality for `torusNorm`. -/
theorem torusNorm_add_le {n : Nat} (a b : Fin n → ℝ) :
    torusNorm (fun i => a i + b i) ≤ torusNorm a + torusNorm b := by
  have hsq : torusNormSq (fun i => a i + b i) ≤ (torusNorm a + torusNorm b) ^ 2 := by
    have hpt : torusNormSq (fun i => a i + b i) ≤
        ∑ i : Fin n, (torusDistOne (a i) + torusDistOne (b i)) ^ 2 := by
      unfold torusNormSq
      refine Finset.sum_le_sum fun i _ => ?_
      exact sq_le_sq' (by linarith [torusDistOne_nonneg (a i + b i),
        torusDistOne_nonneg (a i), torusDistOne_nonneg (b i)]) (torusDistOne_add_le (a i) (b i))
    have hexp : ∑ i : Fin n, (torusDistOne (a i) + torusDistOne (b i)) ^ 2 =
        torusNormSq a + 2 * ∑ i : Fin n, torusDistOne (a i) * torusDistOne (b i) + torusNormSq b := by
      unfold torusNormSq; simp_rw [add_sq]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => torusDistOne (a i)) (fun i => torusDistOne (b i))
    have hnn : 0 ≤ ∑ i : Fin n, torusDistOne (a i) * torusDistOne (b i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (torusDistOne_nonneg _) (torusDistOne_nonneg _)
    have hprod : ∑ i : Fin n, torusDistOne (a i) * torusDistOne (b i) ≤
        torusNorm a * torusNorm b := by
      rw [← Real.sqrt_sq hnn]
      unfold torusNorm torusNormSq
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    have hna : torusNorm a ^ 2 = torusNormSq a :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnb : torusNorm b ^ 2 = torusNormSq b :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith
  rw [← Real.sqrt_sq (add_nonneg (torusNorm_nonneg a) (torusNorm_nonneg b))]
  exact Real.sqrt_le_sqrt hsq

/-- Integer scaling inequality for `torusNorm`: `‖m • ζ‖_{𝕋^n} ≤ |m| · ‖ζ‖_{𝕋^n}`. -/
theorem torusNorm_int_mul_le {n : Nat} (m : ℤ) (ζ : Fin n → ℝ) :
    torusNorm (fun i => (m : ℝ) * ζ i) ≤ |(m : ℝ)| * torusNorm ζ := by
  unfold torusNorm torusNormSq
  have hsum : ∑ i : Fin n, torusDistOne ((m : ℝ) * ζ i) ^ 2 ≤
      |(m : ℝ)| ^ 2 * ∑ i : Fin n, torusDistOne (ζ i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := torusDistOne_int_mul_le m (ζ i)
    have hnn : 0 ≤ torusDistOne ((m : ℝ) * ζ i) := torusDistOne_nonneg _
    have hsq := mul_self_le_mul_self hnn h1
    linarith [show (|(m : ℝ)| * torusDistOne (ζ i)) * (|(m : ℝ)| * torusDistOne (ζ i)) =
        |(m : ℝ)| ^ 2 * torusDistOne (ζ i) ^ 2 by ring,
      show torusDistOne ((m : ℝ) * ζ i) * torusDistOne ((m : ℝ) * ζ i) =
        torusDistOne ((m : ℝ) * ζ i) ^ 2 by ring]
  have hsqrt := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg (m : ℝ))] at hsqrt
  exact hsqrt

/-- Torus Euclidean distance `torusDist x y = ‖x - y‖_{𝕋^n}`. -/
noncomputable def torusDist {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  torusNorm (fun i => x i - y i)

/-- Symmetry of `torusDist`. -/
theorem torusDist_comm {n : Nat} (x y : Fin n → ℝ) :
    torusDist x y = torusDist y x := by
  unfold torusDist
  rw [← torusNorm_neg]
  congr 1; funext i
  simp only [Pi.neg_apply]; ring

/-- Nonnegativity of `torusDist`. -/
theorem torusDist_nonneg {n : Nat} (x y : Fin n → ℝ) : 0 ≤ torusDist x y :=
  torusNorm_nonneg _

/-- Triangle inequality for `torusDist`. -/
theorem torusDist_triangle {n : Nat} (x y z : Fin n → ℝ) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold torusDist
  have heq : (fun i => x i - z i) = (fun i => (x i - y i) + (y i - z i)) := by
    funext i; ring
  rw [heq]
  exact torusNorm_add_le _ _

/-- Determinant of a lower-triangular matrix equals the product of its diagonal entries. -/
theorem det_lowerTriangular {d : Nat} (M : Matrix (Fin d) (Fin d) ℝ)
    (hlow : ∀ i j : Fin d, i.1 < j.1 → M i j = 0) :
    M.det = ∏ i : Fin d, M i i := by
  induction d with
  | zero => simp [Matrix.det_fin_zero]
  | succ d ih =>
      rw [← Matrix.det_transpose, Matrix.det_succ_column_zero]
      have hzero : ∀ j : Fin d, M.transpose j.succ 0 = 0 := fun j => by
        rw [Matrix.transpose_apply]
        exact hlow 0 j.succ (Nat.zero_lt_succ j.1)
      have hsum : (∑ i : Fin (d + 1), (-1 : ℝ) ^ (i : ℕ) * M.transpose i 0 *
          (M.transpose.submatrix i.succAbove Fin.succ).det) =
          M 0 0 * (M.submatrix Fin.succ Fin.succ).transpose.det := by
        rw [Fin.sum_univ_succ]
        have htail : (∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) * M.transpose i.succ 0 *
            (M.transpose.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hzero i]; ring
        rw [htail, add_zero]
        simp only [Fin.val_zero, pow_zero, one_mul, Matrix.transpose_apply, Fin.succAbove_zero]
        rfl
      rw [hsum, Matrix.det_transpose, ih (M.submatrix Fin.succ Fin.succ)
        (fun i j hij => hlow i.succ j.succ (Nat.succ_lt_succ hij)), Fin.prod_univ_succ]
      simp [Matrix.submatrix]

/-- Gram matrix `G_{i,j} = ⟨v_i, v_j⟩` of a vector family `v : Fin d → Fin n → ℝ`. -/
noncomputable def gramMat {n d : Nat} (v : Fin d → Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => dotR (v i) (v j)

/-- Gram–Schmidt orthogonalization of `v : Fin d → Fin n → ℝ`. -/
noncomputable def gsVec {n d : Nat} (v : Fin d → Fin n → ℝ) (i : Nat) (hi : i < d) : Fin n → ℝ :=
  fun k => v ⟨i, hi⟩ k - ∑ j : Fin i,
    (dotR (v ⟨i, hi⟩) (gsVec v j.1 (Nat.lt_trans j.2 hi)) /
      l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hi))) *
    gsVec v j.1 (Nat.lt_trans j.2 hi) k
termination_by i

private theorem gsVec_apply {n d : Nat} (v : Fin d → Fin n → ℝ) (i : Nat) (hi : i < d)
    (k : Fin n) :
    gsVec v i hi k = v ⟨i, hi⟩ k - ∑ j : Fin i,
      (dotR (v ⟨i, hi⟩) (gsVec v j.1 (Nat.lt_trans j.2 hi)) /
        l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hi))) *
      gsVec v j.1 (Nat.lt_trans j.2 hi) k := by
  conv_lhs => unfold gsVec

/-- Gram–Schmidt vectors are mutually orthogonal. -/
theorem gsVec_orth {n d : Nat} (v : Fin d → Fin n → ℝ) :
    ∀ (i j : Nat) (hi : i < d) (hj : j < d), i ≠ j →
      dotR (gsVec v i hi) (gsVec v j hj) = 0 := by
  have hlt : ∀ (i : Nat) (hi : i < d) (j : Nat) (hji : j < i),
      dotR (gsVec v i hi) (gsVec v j (Nat.lt_trans hji hi)) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi j hji
        have hrec : gsVec v i hi = fun k => v ⟨i, hi⟩ k - ∑ m : Fin i,
            (dotR (v ⟨i, hi⟩) (gsVec v m.1 (Nat.lt_trans m.2 hi)) /
              l2NormSq (gsVec v m.1 (Nat.lt_trans m.2 hi))) *
            gsVec v m.1 (Nat.lt_trans m.2 hi) k := funext (gsVec_apply v i hi)
        rw [hrec]
        have hexp : dotR (fun k => v ⟨i, hi⟩ k - ∑ m : Fin i,
            (dotR (v ⟨i, hi⟩) (gsVec v m.1 (Nat.lt_trans m.2 hi)) /
              l2NormSq (gsVec v m.1 (Nat.lt_trans m.2 hi))) *
            gsVec v m.1 (Nat.lt_trans m.2 hi) k) (gsVec v j (Nat.lt_trans hji hi)) =
            dotR (v ⟨i, hi⟩) (gsVec v j (Nat.lt_trans hji hi)) -
              ∑ m : Fin i, (dotR (v ⟨i, hi⟩) (gsVec v m.1 (Nat.lt_trans m.2 hi)) /
                l2NormSq (gsVec v m.1 (Nat.lt_trans m.2 hi))) *
                dotR (gsVec v m.1 (Nat.lt_trans m.2 hi)) (gsVec v j (Nat.lt_trans hji hi)) := by
          unfold dotR
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hexp]
        have hsum_single : ∑ m : Fin i,
            (dotR (v ⟨i, hi⟩) (gsVec v m.1 (Nat.lt_trans m.2 hi)) /
              l2NormSq (gsVec v m.1 (Nat.lt_trans m.2 hi))) *
              dotR (gsVec v m.1 (Nat.lt_trans m.2 hi)) (gsVec v j (Nat.lt_trans hji hi)) =
            (dotR (v ⟨i, hi⟩) (gsVec v j (Nat.lt_trans hji hi)) /
              l2NormSq (gsVec v j (Nat.lt_trans hji hi))) *
              l2NormSq (gsVec v j (Nat.lt_trans hji hi)) := by
          rw [Finset.sum_eq_single ⟨j, hji⟩]
          · rfl
          · intro m _ hm
            rcases lt_or_gt_of_ne (fun h => hm (Fin.ext h)) with hmj | hjm
            · have hzd := ih j hji (Nat.lt_trans hji hi) m.1 hmj
              rw [dotR_comm (gsVec v m.1 (Nat.lt_trans m.2 hi)), hzd, mul_zero]
            · have hzd := ih m.1 m.2 (Nat.lt_trans m.2 hi) j hjm
              rw [hzd, mul_zero]
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        rw [hsum_single]
        by_cases h0 : l2NormSq (gsVec v j (Nat.lt_trans hji hi)) = 0
        · have hvec0 : ∀ k, gsVec v j (Nat.lt_trans hji hi) k = 0 := fun k => by
            have hle : |gsVec v j (Nat.lt_trans hji hi) k| ≤
                l2Norm (gsVec v j (Nat.lt_trans hji hi)) := abs_le_l2Norm _ k
            have hln0 : l2Norm (gsVec v j (Nat.lt_trans hji hi)) = 0 := by simp [l2Norm, h0]
            rw [hln0] at hle
            exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          have hd0 : dotR (v ⟨i, hi⟩) (gsVec v j (Nat.lt_trans hji hi)) = 0 := by
            simp [dotR, hvec0]
          rw [hd0, h0]; ring
        · rw [div_mul_cancel₀ _ h0, sub_self]
  intro i j hi hj hij
  rcases lt_or_gt_of_ne hij with hltij | hgtij
  · rw [dotR_comm]; exact hlt j hj i hltij
  · exact hlt i hi j hgtij

/-- Gram determinant equals the product of squared Gram–Schmidt orthogonal norms. -/
theorem gramDet_eq_prod_gsVec {n d : Nat} (v : Fin d → Fin n → ℝ) :
    (gramMat v).det = ∏ i : Fin d, l2NormSq (gsVec v i.1 i.2) := by
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
    if _h : j.1 < i.1 then
      dotR (v i) (gsVec v j.1 j.2) / l2NormSq (gsVec v j.1 j.2)
    else if j = i then 1 else 0
  let Q : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i k => gsVec v i.1 i.2 k
  let V : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i k => v i k
  have hUQ : V = U * Q := by
    ext i k
    simp only [V, Matrix.of_apply, Matrix.mul_apply, U, Q]
    have hsplit : ∑ j : Fin d, (if _h : j.1 < i.1 then
        dotR (v i) (gsVec v j.1 j.2) / l2NormSq (gsVec v j.1 j.2)
        else if j = i then 1 else 0) * gsVec v j.1 j.2 k =
        gsVec v i.1 i.2 k + ∑ j : Fin i.1,
          (dotR (v i) (gsVec v j.1 (Nat.lt_trans j.2 i.2)) /
            l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 i.2))) *
            gsVec v j.1 (Nat.lt_trans j.2 i.2) k := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i)]
      simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul]
      congr 1
      let Slt : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j => j.1 < i.1)
      have hSlt_sub : Slt ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => Nat.lt_irrefl i.1
          (by simpa [h] using (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
      rw [← Finset.sum_sdiff hSlt_sub]
      have hhi0 : ∑ j ∈ Finset.univ.erase i \ Slt,
          (if _h : j.1 < i.1 then
            dotR (v i) (gsVec v j.1 j.2) / l2NormSq (gsVec v j.1 j.2)
            else if j = i then 1 else 0) * gsVec v j.1 j.2 k = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj1 := Finset.mem_sdiff.mp hj
          have hnlt : ¬ j.1 < i.1 := fun h => hj1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hne : j ≠ i := (Finset.mem_erase.mp hj1.1).1
          simp only [hnlt, hne, ↓reduceDIte, ↓reduceIte, zero_mul]
      rw [hhi0, zero_add]
      let emb : Fin i.1 ↪ Fin d :=
        ⟨Fin.castLE i.2.le, Fin.castLE_injective i.2.le⟩
      symm
      refine Finset.sum_bij (fun j _ => emb j) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro _ _ _ _ h; exact emb.injective h
      · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        split_ifs with h <;> first | rfl | exact False.elim (h j.2)
    rw [hsplit, gsVec_apply]; ring
  have hgram_eq : gramMat v = U * (Q * Q.transpose) * U.transpose := by
    have hVVt : gramMat v = V * V.transpose := by
      ext i j; simp only [gramMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, dotR, V]
    calc gramMat v = V * V.transpose := hVVt
      _ = (U * Q) * (U * Q).transpose := by rw [hUQ]
      _ = (U * Q) * (Q.transpose * U.transpose) := by rw [Matrix.transpose_mul]
      _ = U * (Q * Q.transpose) * U.transpose := by simp only [Matrix.mul_assoc]
  have hQQt : Q * Q.transpose = Matrix.diagonal (fun i : Fin d => l2NormSq (gsVec v i.1 i.2)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Q, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [l2NormSq, dotR]
    · simp only [hij, ↓reduceIte]
      exact gsVec_orth v i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h))
  have hU_det : U.det = 1 := by
    rw [det_lowerTriangular U (fun i j hij => by
      simp only [U, Matrix.of_apply]
      have hn : ¬ j.1 < i.1 := Nat.not_lt.mpr hij.le
      have hne : j ≠ i := fun h => Nat.lt_irrefl i.1 (by simp [h] at hij)
      simp only [hn, hne, ↓reduceDIte, ↓reduceIte])]
    exact Finset.prod_eq_one fun i _ => by simp [U]
  rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one,
    hQQt, Matrix.det_diagonal]

/-- Every Gram–Schmidt vector has norm at most the original vector: `‖u_i‖² ≤ ‖v_i‖²`. -/
theorem l2NormSq_gsVec_le {n d : Nat} (v : Fin d → Fin n → ℝ) (i : Nat) (hi : i < d) :
    l2NormSq (gsVec v i hi) ≤ l2NormSq (v ⟨i, hi⟩) := by
  let proj : Fin n → ℝ := fun k => ∑ j : Fin i,
    (dotR (v ⟨i, hi⟩) (gsVec v j.1 (Nat.lt_trans j.2 hi)) /
      l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hi))) *
    gsVec v j.1 (Nat.lt_trans j.2 hi) k
  have horth : dotR (gsVec v i hi) proj = 0 := by
    rw [dotR_sum_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [dotR_comm (gsVec v i hi), dotR_smul_left, dotR_comm _ (gsVec v i hi),
      gsVec_orth v i j.1 hi (Nat.lt_trans j.2 hi) (Nat.ne_of_gt j.2), mul_zero]
  have hdecomp : v ⟨i, hi⟩ = fun k => gsVec v i hi k + proj k := funext fun k => by
    have hrec := gsVec_apply v i hi k
    dsimp [proj]; linarith
  rw [hdecomp, l2NormSq_add_of_orth horth]
  linarith [l2NormSq_nonneg proj]

/-- Bessel dimension bound: `d` mutually orthogonal nonzero vectors in `ℝ^n` satisfy `d ≤ n`. -/
theorem gsVec_bessel_dim_le {n d : Nat} (v : Fin d → Fin n → ℝ)
    (hpos : ∀ i : Fin d, 0 < l2NormSq (gsVec v i.1 i.2)) : d ≤ n := by
  let u : Fin d → Fin n → ℝ := fun i k =>
    gsVec v i.1 i.2 k / Real.sqrt (l2NormSq (gsVec v i.1 i.2))
  have hu_norm : ∀ i : Fin d, l2NormSq (u i) = 1 := fun i => by
    unfold l2NormSq dotR
    have hsq : (∑ k : Fin n, u i k * u i k) =
        l2NormSq (gsVec v i.1 i.2) / (Real.sqrt (l2NormSq (gsVec v i.1 i.2))) ^ 2 := by
      simp only [u, div_mul_div_comm, ← Finset.sum_div, sq]; rfl
    rw [hsq, Real.sq_sqrt (hpos i).le, div_self (hpos i).ne']
  have hu_orth : ∀ i j : Fin d, i ≠ j → dotR (u i) (u j) = 0 := fun i j hij => by
    unfold dotR
    have hsum : ∑ k : Fin n, u i k * u j k =
        (Real.sqrt (l2NormSq (gsVec v i.1 i.2)) * Real.sqrt (l2NormSq (gsVec v j.1 j.2)))⁻¹ *
          dotR (gsVec v i.1 i.2) (gsVec v j.1 j.2) := by
      rw [dotR, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp only [u]; ring
    rw [hsum, gsVec_orth v i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)), mul_zero]
  have hbessel : ∀ k : Fin n, ∑ i : Fin d, (u i k) ^ 2 ≤ 1 := fun k => by
    let e : Fin n → ℝ := fun m => if m = k then 1 else 0
    let p : Fin n → ℝ := fun m => ∑ i : Fin d, u i k * u i m
    let res : Fin n → ℝ := fun m => e m - p m
    have he_eq : e = fun m => res m + p m := funext fun m => by simp [res]
    have hp_orth : dotR res p = 0 := by
      rw [dotR_sum_right]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotR_comm, dotR_smul_left]
      have hdr : dotR (u i) res = 0 := by
        have h1 : dotR (u i) e = u i k := by simp [dotR, e]
        have h2 : dotR (u i) p = u i k := by
          rw [dotR_sum_right, Finset.sum_eq_single i]
          · rw [dotR_comm (u i), dotR_smul_left]
            change u i k * l2NormSq (u i) = u i k
            rw [hu_norm i, mul_one]
          · intro j _ hji
            rw [dotR_comm (u i), dotR_smul_left, dotR_comm _ (u i), hu_orth i j hji.symm, mul_zero]
          · intro hn; exact False.elim (hn (Finset.mem_univ i))
        have hdiff : dotR (u i) res = dotR (u i) e - dotR (u i) p := by
          unfold dotR res; simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hdiff, h1, h2, sub_self]
      rw [hdr, mul_zero]
    have hp_sq : l2NormSq p = ∑ i : Fin d, (u i k) ^ 2 := by
      rw [l2NormSq_sum_of_orth Finset.univ (fun i m => u i k * u i m)
        (fun i _ j _ hij => by rw [dotR_smul_left, dotR_comm, dotR_smul_left, hu_orth j i hij.symm]; ring)]
      refine Finset.sum_congr rfl fun i _ => by
        rw [l2NormSq, dotR_smul_left, dotR_comm (u i), dotR_smul_left]
        change u i k * (u i k * l2NormSq (u i)) = u i k ^ 2
        rw [hu_norm i]; ring
    have he1 : l2NormSq e = 1 := by unfold l2NormSq dotR; simp [e]
    rw [he_eq, l2NormSq_add_of_orth hp_orth, hp_sq] at he1
    linarith [l2NormSq_nonneg res]
  have hsum_d : (d : ℝ) ≤ (n : ℝ) := by
    calc (d : ℝ) = ∑ i : Fin d, l2NormSq (u i) := by
          simp only [hu_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = ∑ k : Fin n, ∑ i : Fin d, (u i k) ^ 2 := by
          simp only [l2NormSq, dotR]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hbessel k
      _ = (n : ℝ) := by simp
  exact_mod_cast hsum_d

/-- Orthogonal projection of `x` onto `span(v₀, ..., v_{d-1})` via Gram–Schmidt vectors. -/
noncomputable def projGS {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i : Fin d, (dotR x (gsVec v i.1 i.2) / l2NormSq (gsVec v i.1 i.2)) * gsVec v i.1 i.2 k

/-- Orthogonal residual `x - projGS v x`. -/
noncomputable def perpGS {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => x k - projGS v x k

/-- `perpGS v x` is orthogonal to every Gram–Schmidt vector `gsVec v i`. -/
theorem dotR_perpGS_gsVec {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin d) :
    dotR (perpGS v x) (gsVec v i.1 i.2) = 0 := by
  have h1 : dotR (perpGS v x) (gsVec v i.1 i.2) =
      dotR x (gsVec v i.1 i.2) - dotR (projGS v x) (gsVec v i.1 i.2) := by
    unfold dotR perpGS; simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h2 : dotR (projGS v x) (gsVec v i.1 i.2) =
      (dotR x (gsVec v i.1 i.2) / l2NormSq (gsVec v i.1 i.2)) * l2NormSq (gsVec v i.1 i.2) := by
    unfold projGS; rw [dotR_sum_left, Finset.sum_eq_single i]
    · rw [dotR_smul_left]; rfl
    · intro j _ hji
      rw [dotR_smul_left, gsVec_orth v j.1 i.1 j.2 i.2 (fun h => hji (Fin.ext h)), mul_zero]
    · intro hn; exact False.elim (hn (Finset.mem_univ i))
  rw [h1, h2]
  by_cases h0 : l2NormSq (gsVec v i.1 i.2) = 0
  · have hvec0 : ∀ k, gsVec v i.1 i.2 k = 0 := fun k => by
      have hle := abs_le_l2Norm (gsVec v i.1 i.2) k
      have hln : l2Norm (gsVec v i.1 i.2) = 0 := by simp [l2Norm, h0]
      rw [hln] at hle; exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    simp [dotR, hvec0, h0]
  · rw [div_mul_cancel₀ _ h0, sub_self]

/-- Helper expressing `v i` as a linear combination of `gsVec v j` (`j ≤ i`). -/
theorem dotR_perpGS_vec {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin d) :
    dotR (perpGS v x) (v i) = 0 := by
  have hstrong : ∀ m : Nat, ∀ hm : m < d, dotR (perpGS v x) (v ⟨m, hm⟩) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm
        have hdecomp : v ⟨m, hm⟩ = fun k => gsVec v m hm k + ∑ j : Fin m,
            (dotR (v ⟨m, hm⟩) (gsVec v j.1 (Nat.lt_trans j.2 hm)) /
              l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hm))) *
              gsVec v j.1 (Nat.lt_trans j.2 hm) k := funext fun k => by
          have hrec := gsVec_apply v m hm k
          linarith
        have _ := ih
        rw [hdecomp]
        have hadd : dotR (perpGS v x) (fun k => gsVec v m hm k + ∑ j : Fin m,
            (dotR (v ⟨m, hm⟩) (gsVec v j.1 (Nat.lt_trans j.2 hm)) /
              l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hm))) *
              gsVec v j.1 (Nat.lt_trans j.2 hm) k) =
            dotR (perpGS v x) (gsVec v m hm) + dotR (perpGS v x) (fun k => ∑ j : Fin m,
              (dotR (v ⟨m, hm⟩) (gsVec v j.1 (Nat.lt_trans j.2 hm)) /
                l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hm))) *
                gsVec v j.1 (Nat.lt_trans j.2 hm) k) := by
          unfold dotR; simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hadd, dotR_perpGS_gsVec v x ⟨m, hm⟩, zero_add, dotR_sum_right]
        exact Finset.sum_eq_zero fun j _ => by
          rw [dotR_comm (perpGS v x), dotR_smul_left,
            dotR_comm _ (perpGS v x), dotR_perpGS_gsVec v x ⟨j.1, Nat.lt_trans j.2 hm⟩, mul_zero]
  exact hstrong i.1 i.2

/-- Distance optimality of `projGS`: `‖perpGS v x‖₂ ≤ ‖x - ∑ i, t_i v_i‖₂` for any `t`. -/
theorem l2Norm_perpGS_le {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) (t : Fin d → ℝ) :
    l2Norm (perpGS v x) ≤ l2Norm (fun k => x k - ∑ i : Fin d, t i * v i k) := by
  refine Real.sqrt_le_sqrt ?_
  let diff : Fin n → ℝ := fun k => projGS v x k - ∑ i : Fin d, t i * v i k
  have horth : dotR (perpGS v x) diff = 0 := by
    have hdiff : dotR (perpGS v x) diff = dotR (perpGS v x) (projGS v x) -
        dotR (perpGS v x) (fun k => ∑ i : Fin d, t i * v i k) := by
      unfold dotR diff; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : dotR (perpGS v x) (projGS v x) = 0 := by
      unfold projGS; rw [dotR_sum_right]
      exact Finset.sum_eq_zero fun i _ => by
        rw [dotR_comm (perpGS v x), dotR_smul_left, dotR_comm _ (perpGS v x),
          dotR_perpGS_gsVec, mul_zero]
    have h2 : dotR (perpGS v x) (fun k => ∑ i : Fin d, t i * v i k) = 0 := by
      rw [dotR_sum_right]
      exact Finset.sum_eq_zero fun i _ => by
        rw [dotR_comm (perpGS v x), dotR_smul_left, dotR_comm _ (perpGS v x),
          dotR_perpGS_vec, mul_zero]
    rw [hdiff, h1, h2, sub_self]
  have hsum : (fun k => x k - ∑ i : Fin d, t i * v i k) =
      fun k => perpGS v x k + diff k := funext fun k => by simp [perpGS, diff]
  rw [hsum, l2NormSq_add_of_orth horth]
  linarith [l2NormSq_nonneg diff]

/-- Linearity of `perpGS v` in its integer scalar multiple argument. -/
theorem perpGS_int_smul {n d : Nat} (v : Fin d → Fin n → ℝ) (m : ℤ) (x : Fin n → ℝ) :
    perpGS v (fun k => (m : ℝ) * x k) = fun k => (m : ℝ) * perpGS v x k := by
  funext k
  unfold perpGS projGS
  have hsum : ∑ i : Fin d, (dotR (fun j => (m : ℝ) * x j) (gsVec v i.1 i.2) /
      l2NormSq (gsVec v i.1 i.2)) * gsVec v i.1 i.2 k =
      (m : ℝ) * ∑ i : Fin d, (dotR x (gsVec v i.1 i.2) / l2NormSq (gsVec v i.1 i.2)) *
        gsVec v i.1 i.2 k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotR_smul_left]; ring
  rw [hsum]; ring

/-- Every Gram–Schmidt vector lies in the linear span of `v₀, ..., v_{d-1}`. -/
theorem exists_gsVec_coeffs {n d : Nat} (v : Fin d → Fin n → ℝ) :
    ∀ (m : Nat) (hm : m < d), ∃ α : Fin d → ℝ,
      ∀ k : Fin n, gsVec v m hm k = ∑ j : Fin d, α j * v j k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      choose α hα using fun j : Fin m => ih j.1 j.2 (Nat.lt_trans j.2 hm)
      let c : Fin m → ℝ := fun j =>
        dotR (v ⟨m, hm⟩) (gsVec v j.1 (Nat.lt_trans j.2 hm)) /
          l2NormSq (gsVec v j.1 (Nat.lt_trans j.2 hm))
      refine ⟨fun r => (if r.1 = m then 1 else 0) - ∑ j : Fin m, c j * α j r, fun k => ?_⟩
      rw [gsVec_apply]
      simp_rw [hα, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : (∑ r : Fin d, (if r.1 = m then (1 : ℝ) else 0) * v r k) = v ⟨m, hm⟩ k := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro r _ hr
          simp [show r.1 ≠ m from fun h => hr (Fin.ext h)]
        · intro hn; exact False.elim (hn (Finset.mem_univ _))
      have h2 : (∑ r : Fin d, (∑ j : Fin m, c j * α j r) * v r k) =
          ∑ r : Fin d, ∑ j : Fin m, c j * (α j r * v r k) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]
      rfl

/-- Express `projGS v x` as an explicit linear combination `∑ i, t_i v_i`. -/
theorem exists_projGS_coeffs {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) :
    ∃ t : Fin d → ℝ, ∀ k : Fin n, projGS v x k = ∑ i : Fin d, t i * v i k := by
  choose α hα using fun i : Fin d => exists_gsVec_coeffs v i.1 i.2
  let a : Fin d → ℝ := fun i => dotR x (gsVec v i.1 i.2) / l2NormSq (gsVec v i.1 i.2)
  refine ⟨fun r => ∑ i : Fin d, a i * α i r, fun k => ?_⟩
  unfold projGS
  simp_rw [show ∀ i : Fin d, (dotR x (gsVec v i.1 i.2) / l2NormSq (gsVec v i.1 i.2)) *
      gsVec v i.1 i.2 k = ∑ r : Fin d, a i * (α i r * v r k) from fun i => by
    rw [hα i k, Finset.mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Finite additive subgroup `H ≤ 𝕋^n`, stored via canonical representatives in `[0, 1)^n`. -/
structure FiniteTorusSubgroup (n : Nat) where
  -- Canonical representatives in `[0, 1)^n`.
  elems : Finset (Fin n → ℝ)
  -- All canonical elements lie coordinatewise in `[0, 1)`.
  in_unit : ∀ h ∈ elems, ∀ i, 0 ≤ h i ∧ h i < 1
  -- Zero vector belongs to the subgroup.
  zero_mem : (fun _ => (0 : ℝ)) ∈ elems
  -- Closure under addition modulo `ℤ^n`.
  add_mem : ∀ a ∈ elems, ∀ b ∈ elems, torusFract (fun i => a i + b i) ∈ elems
  -- Closure under negation modulo `ℤ^n`.
  neg_mem : ∀ a ∈ elems, torusFract (fun i => -a i) ∈ elems

/-- Trivial subgroup `{0} ≤ 𝕋^n`. -/
def trivialSubgroup (n : Nat) : FiniteTorusSubgroup n where
  elems := {(fun _ => (0 : ℝ))}
  in_unit := fun h hh i => by
    simp only [Finset.mem_singleton] at hh; subst hh; norm_num
  zero_mem := Finset.mem_singleton_self _
  add_mem := fun a ha b hb => by
    simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb
    have h0 : torusFract (fun _ : Fin n => (0 : ℝ) + 0) = fun _ => 0 := by funext i; simp [torusFract]
    rw [h0]; exact Finset.mem_singleton_self _
  neg_mem := fun a ha => by
    simp only [Finset.mem_singleton] at ha; subst ha
    have h0 : torusFract (fun _ : Fin n => -(0 : ℝ)) = fun _ => 0 := by funext i; simp [torusFract]
    rw [h0]; exact Finset.mem_singleton_self _

/-- Every `FiniteTorusSubgroup` is closed under subtraction modulo `ℤ^n`. -/
theorem FiniteTorusSubgroup.sub_mem {n : Nat} (H : FiniteTorusSubgroup n)
    {a b : Fin n → ℝ} (ha : a ∈ H.elems) (hb : b ∈ H.elems) :
    torusFract (fun i => a i - b i) ∈ H.elems := by
  let nb := torusFract (fun i => -b i)
  have hadd := H.add_mem a ha nb (H.neg_mem b hb)
  have heq : torusFract (fun i => a i + nb i) = torusFract (fun i => a i - b i) := by
    have hk : ∀ i, a i + nb i = (a i - b i) + ((-⌊-b i⌋ : ℤ) : ℝ) := fun i => by
      simp only [nb, torusFract, Int.fract, Int.cast_neg]; ring
    simp_rw [hk]; exact torusFract_add_int _ _
  rwa [← heq]

/-- Every `FiniteTorusSubgroup` is closed under integer scalar multiplication modulo `ℤ^n`. -/
theorem FiniteTorusSubgroup.zsmul_mem {n : Nat} (H : FiniteTorusSubgroup n)
    (m : ℤ) {a : Fin n → ℝ} (ha : a ∈ H.elems) :
    torusFract (fun i => (m : ℝ) * a i) ∈ H.elems := by
  have hnat : ∀ k : ℕ, torusFract (fun i => (k : ℝ) * a i) ∈ H.elems := by
    intro k; induction k with
    | zero =>
        have h0 : torusFract (fun i : Fin n => ((0 : ℕ) : ℝ) * a i) = fun _ => 0 := by
          funext i; simp [torusFract]
        rw [h0]; exact H.zero_mem
    | succ k ih =>
        let ka := torusFract (fun i => (k : ℝ) * a i)
        have heq : torusFract (fun i => ((k + 1 : ℕ) : ℝ) * a i) =
            torusFract (fun i => ka i + a i) := by
          have hk : ∀ i, ((k + 1 : ℕ) : ℝ) * a i = (ka i + a i) + ((⌊(k : ℝ) * a i⌋ : ℤ) : ℝ) := fun i => by
            simp only [ka, torusFract, Int.fract, Nat.cast_add, Nat.cast_one]; ring
          simp_rw [hk]; exact torusFract_add_int _ _
        rw [heq]; exact H.add_mem ka ih a ha
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using hnat k
  · have heq : torusFract (fun i => ((-(k : ℤ) : ℤ) : ℝ) * a i) =
        torusFract (fun i => -(torusFract (fun j => (k : ℝ) * a j) i)) := by
      have hk : ∀ i, ((-(k : ℤ) : ℤ) : ℝ) * a i =
          -(torusFract (fun j => (k : ℝ) * a j) i) + ((-(⌊(k : ℝ) * a i⌋) : ℤ) : ℝ) := fun i => by
        simp only [torusFract, Int.fract, Int.cast_neg, Int.cast_natCast]; ring
      simp_rw [hk]; exact torusFract_add_int _ _
    rw [heq]; exact H.neg_mem _ (hnat k)

/-- Nearest point existence for a finite torus subgroup `H`. -/
theorem exists_nearest_in_subgroup {n : Nat} (ξ : Fin n → ℝ) (H : FiniteTorusSubgroup n) :
    ∃ h ∈ H.elems, ∀ h' ∈ H.elems, torusDist ξ h ≤ torusDist ξ h' :=
  Finset.exists_min_image H.elems (fun h => torusDist ξ h) ⟨fun _ => 0, H.zero_mem⟩

/-- Distance `dist_{𝕋^n}(ξ, H)` stays unchanged under shifting `ξ` by an element of `H`. -/
theorem torusDist_subgroup_add {n : Nat} (ξ : Fin n → ℝ) (H : FiniteTorusSubgroup n)
    {h₀ h : Fin n → ℝ} (hh₀ : h₀ ∈ H.elems) (hh : h ∈ H.elems) :
    ∃ h' ∈ H.elems, torusDist (fun i => ξ i - h₀ i) h' = torusDist ξ h := by
  refine ⟨torusFract (fun i => h i - h₀ i), H.sub_mem hh hh₀, ?_⟩
  unfold torusDist
  have hfun : (fun i => (ξ i - h₀ i) - torusFract (fun j => h j - h₀ j) i) =
      fun i => (ξ i - h i) + ((⌊h i - h₀ i⌋ : ℤ) : ℝ) := funext fun i => by
    simp only [torusFract, Int.fract]; ring
  rw [hfun, torusNorm_add_int]

open Classical in
/-- Minimal positive order `s ≥ 1` of `p` modulo a finite subgroup `H ≤ 𝕋^n`. -/
noncomputable def modOrder {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) : Nat :=
  Nat.find hfin

/-- `modOrder` is at least `1`. -/
theorem modOrder_pos {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    1 ≤ modOrder H p hfin :=
  (Nat.find_spec hfin).1

/-- `modOrder H p hfin • p` lies in `H` modulo `ℤ^n`. -/
theorem modOrder_mem {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    torusFract (fun i => (modOrder H p hfin : ℝ) * p i) ∈ H.elems :=
  (Nat.find_spec hfin).2

/-- Minimality of `modOrder`: no smaller positive multiple lies in `H`. -/
theorem modOrder_min {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems)
    {m : Nat} (hm1 : 1 ≤ m) (hmlt : m < modOrder H p hfin) :
    torusFract (fun i => (m : ℝ) * p i) ∉ H.elems := fun hmem =>
  Nat.find_min hfin hmlt ⟨hm1, hmem⟩

/-- `modOrder` divides/is bounded by any witness `m ≥ 1` with `m • p ∈ H`. -/
theorem modOrder_le {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems)
    {m : Nat} (hm1 : 1 ≤ m) (hmem : torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    modOrder H p hfin ≤ m :=
  Nat.find_min' hfin ⟨hm1, hmem⟩

/-- Adjoin a point `p` of finite order modulo `H` to form the generated subgroup `H + ⟨p⟩`. -/
noncomputable def insertFiniteOrder {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    FiniteTorusSubgroup n := by
  classical
  let s := modOrder H p hfin
  let hs_pos : 1 ≤ s := modOrder_pos H p hfin
  let hs_mem := torusFract (fun i => (s : ℝ) * p i)
  have hhs : hs_mem ∈ H.elems := modOrder_mem H p hfin
  refine {
    elems := (Finset.range s).biUnion fun j =>
      H.elems.image fun h => torusFract (fun i => h i + (j : ℝ) * p i)
    in_unit := fun x hx i => by
      rcases Finset.mem_biUnion.mp hx with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨h, _, rfl⟩
      exact torusFract_mem_Ico _ i
    zero_mem := by
      refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hs_pos, ?_⟩
      refine Finset.mem_image.mpr ⟨fun _ => 0, H.zero_mem, ?_⟩
      funext i; simp [torusFract]
    add_mem := fun x hx y hy => by
      rcases Finset.mem_biUnion.mp hx with ⟨j₁, hj₁, hx₁⟩
      rcases Finset.mem_image.mp hx₁ with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_biUnion.mp hy with ⟨j₂, hj₂, hy₂⟩
      rcases Finset.mem_image.mp hy₂ with ⟨h₂, hh₂, rfl⟩
      have h1lt : j₁ < s := Finset.mem_range.mp hj₁
      have h2lt : j₂ < s := Finset.mem_range.mp hj₂
      have hred : torusFract (fun i =>
          torusFract (fun m => h₁ m + (j₁ : ℝ) * p m) i +
            torusFract (fun m => h₂ m + (j₂ : ℝ) * p m) i) =
          torusFract (fun i => (h₁ i + h₂ i) + ((j₁ + j₂ : Nat) : ℝ) * p i) := by
        have hk : (fun i => torusFract (fun m => h₁ m + (j₁ : ℝ) * p m) i +
            torusFract (fun m => h₂ m + (j₂ : ℝ) * p m) i) =
            fun i => ((h₁ i + h₂ i) + ((j₁ + j₂ : Nat) : ℝ) * p i) +
              (((-⌊h₁ i + (j₁ : ℝ) * p i⌋ - ⌊h₂ i + (j₂ : ℝ) * p i⌋ : ℤ) : ℝ)) := funext fun i => by
          simp only [torusFract, Int.fract, Nat.cast_add]; push_cast; ring
        rw [hk, torusFract_add_int]
      rw [hred]
      by_cases hsum : j₁ + j₂ < s
      · refine Finset.mem_biUnion.mpr ⟨j₁ + j₂, Finset.mem_range.mpr hsum,
          Finset.mem_image.mpr ⟨torusFract (fun i => h₁ i + h₂ i), H.add_mem h₁ hh₁ h₂ hh₂, ?_⟩⟩
        rw [torusFract_add_left]
      · have hge : s ≤ j₁ + j₂ := Nat.not_lt.mp hsum
        have hr_lt : j₁ + j₂ - s < s := by omega
        let h12 := torusFract (fun i => h₁ i + h₂ i)
        let htot := torusFract (fun i => h12 i + hs_mem i)
        have hhtot : htot ∈ H.elems := H.add_mem h12 (H.add_mem h₁ hh₁ h₂ hh₂) hs_mem hhs
        refine Finset.mem_biUnion.mpr ⟨j₁ + j₂ - s, Finset.mem_range.mpr hr_lt,
          Finset.mem_image.mpr ⟨htot, hhtot, ?_⟩⟩
        have heq_f : (fun i => (h₁ i + h₂ i) + ((j₁ + j₂ : Nat) : ℝ) * p i) =
            fun i => ((h12 i + hs_mem i) + ((j₁ + j₂ - s : Nat) : ℝ) * p i) +
              (((⌊h₁ i + h₂ i⌋ + ⌊(s : ℝ) * p i⌋ : ℤ) : ℝ)) := funext fun i => by
          simp only [h12, hs_mem, torusFract, Int.fract]
          have hcast : ((j₁ + j₂ : Nat) : ℝ) = ((j₁ + j₂ - s : Nat) : ℝ) + (s : ℝ) := by
            exact_mod_cast (by omega : j₁ + j₂ = (j₁ + j₂ - s) + s)
          rw [hcast]; push_cast; ring
        rw [torusFract_add_left, heq_f, torusFract_add_int]
    neg_mem := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hx1⟩
      rcases Finset.mem_image.mp hx1 with ⟨h, hh, rfl⟩
      have hjlt : j < s := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0
        refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hs_pos,
          Finset.mem_image.mpr ⟨torusFract (fun i => -h i), H.neg_mem h hh, ?_⟩⟩
        have heq_f : (fun i => -torusFract (fun m => h m + ((0 : Nat) : ℝ) * p m) i) =
            fun i => (torusFract (fun m => -h m) i + ((0 : Nat) : ℝ) * p i) +
              (((⌊h i⌋ + ⌊-h i⌋ : ℤ) : ℝ)) := funext fun i => by
          simp only [torusFract, Int.fract, Nat.cast_zero, zero_mul, add_zero]; push_cast; ring
        rw [heq_f, torusFract_add_int]
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        have hr_lt : s - j < s := by omega
        let nh := torusFract (fun i => -h i)
        let hrem := torusFract (fun i => nh i - hs_mem i)
        have hhrem : hrem ∈ H.elems := H.sub_mem (H.neg_mem h hh) hhs
        refine Finset.mem_biUnion.mpr ⟨s - j, Finset.mem_range.mpr hr_lt,
          Finset.mem_image.mpr ⟨hrem, hhrem, ?_⟩⟩
        have heq_f : (fun i => -torusFract (fun m => h m + (j : ℝ) * p m) i) =
            fun i => (hrem i + ((s - j : Nat) : ℝ) * p i) +
              (((⌊h i + (j : ℝ) * p i⌋ + ⌊-h i⌋ - ⌊(s : ℝ) * p i⌋ + ⌊nh i - hs_mem i⌋ : ℤ) : ℝ)) :=
          funext fun i => by
            simp only [hrem, nh, hs_mem, torusFract, Int.fract]
            have hcast : ((s - j : Nat) : ℝ) = (s : ℝ) - (j : ℝ) := by
              have hnat : s - j + j = s := Nat.sub_add_cancel hjlt.le
              have hr : ((s - j : Nat) : ℝ) + (j : ℝ) = (s : ℝ) := by exact_mod_cast hnat
              linarith
            rw [hcast]; push_cast; ring
        rw [heq_f, torusFract_add_int]
  }

/-- `H` embeds as a subset of `insertFiniteOrder H p hfin`. -/
theorem insertFiniteOrder_subset {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    H.elems ⊆ (insertFiniteOrder H p hfin).elems := by
  classical
  intro h hh
  refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (modOrder_pos H p hfin),
    Finset.mem_image.mpr ⟨h, hh, ?_⟩⟩
  have heq : (fun i => h i + ((0 : Nat) : ℝ) * p i) = h := funext fun i => by simp
  rw [heq]
  exact torusFract_eq_self (H.in_unit h hh)

/-- Canonical representative `torusFract p` belongs to `insertFiniteOrder H p hfin`. -/
theorem mem_insertFiniteOrder {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    torusFract p ∈ (insertFiniteOrder H p hfin).elems := by
  classical
  by_cases hs1 : modOrder H p hfin = 1
  · have hm : torusFract (fun i => ((1 : Nat) : ℝ) * p i) ∈ H.elems := by
      rw [← hs1]; exact modOrder_mem H p hfin
    simp only [Nat.cast_one, one_mul] at hm
    exact insertFiniteOrder_subset H p hfin hm
  · have hs_gt : 1 < modOrder H p hfin := lt_of_le_of_ne (modOrder_pos H p hfin) (Ne.symm hs1)
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr hs_gt,
      Finset.mem_image.mpr ⟨fun _ => 0, H.zero_mem, ?_⟩⟩
    funext i; simp [torusFract]

/-- Exact coset size formula `|(H + ⟨p⟩)| = modOrder H p * |H|`. -/
theorem insertFiniteOrder_card {n : Nat} (H : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems) :
    (insertFiniteOrder H p hfin).elems.card = modOrder H p hfin * H.elems.card := by
  classical
  let s := modOrder H p hfin
  let fiber : Nat → Finset (Fin n → ℝ) := fun j =>
    H.elems.image fun h => torusFract (fun i => h i + (j : ℝ) * p i)
  have hdisj : Set.PairwiseDisjoint (Finset.range s : Set Nat) fiber := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨h₁, hh₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨h₂, hh₂, heq⟩
    have h1lt : j₁ < s := Finset.mem_range.mp hj₁
    have h2lt : j₂ < s := Finset.mem_range.mp hj₂
    have hcases : ∀ a b : Nat, ∀ ha hb : Fin n → ℝ, a < b → b < s →
        ha ∈ H.elems → hb ∈ H.elems →
        torusFract (fun i => ha i + (a : ℝ) * p i) = torusFract (fun i => hb i + (b : ℝ) * p i) →
        False := by
      intro a b ha hb hab hbs hha hhb heqf
      have hdiff : torusFract (fun i => ((b - a : Nat) : ℝ) * p i) =
          torusFract (fun i => ha i - hb i) := by
        apply (torusFract_eq_iff _ _).mpr
        intro i
        have hif := (torusFract_eq_iff _ _).mp heqf.symm i
        rcases hif with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hcast : ((b - a : Nat) : ℝ) = (b : ℝ) - (a : ℝ) := by
          have : b - a + a = b := Nat.sub_add_cancel hab.le
          have hr : ((b - a : Nat) : ℝ) + (a : ℝ) = (b : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast]; linarith
      have hmem : torusFract (fun i => ((b - a : Nat) : ℝ) * p i) ∈ H.elems := by
        rw [hdiff]; exact H.sub_mem hha hhb
      exact modOrder_min H p hfin (by omega : 1 ≤ b - a) (by omega : b - a < s) hmem
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hcases j₁ j₂ h₁ h₂ h12 h2lt hh₁ hh₂ heq.symm
    · exact hcases j₂ j₁ h₂ h₁ h21 h1lt hh₂ hh₁ heq
  have hfib_card : ∀ j ∈ Finset.range s, (fiber j).card = H.elems.card := fun j _ => by
    refine Finset.card_image_of_injOn fun h₁ hh₁ h₂ hh₂ heq => ?_
    funext i
    rcases (torusFract_eq_iff _ _).mp heq i with ⟨k, hk⟩
    have hm : h₁ i - h₂ i = (k : ℝ) := by linarith
    have hb1 := H.in_unit h₁ hh₁ i
    have hb2 := H.in_unit h₂ hh₂ i
    have hk_lt : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have hk_int : (-1 : ℤ) < k ∧ k < 1 := by exact_mod_cast hk_lt
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hm
    linarith
  change ((Finset.range s).biUnion fiber).card = s * H.elems.card
  rw [Finset.card_biUnion hdisj]
  calc ∑ j ∈ Finset.range s, (fiber j).card
      = ∑ _j ∈ Finset.range s, H.elems.card := Finset.sum_congr rfl hfib_card
    _ = s * H.elems.card := by simp

/-- If `H ≤ G` and `p ∈ G`, then `H + ⟨p⟩ ≤ G`. -/
theorem insertFiniteOrder_subset_of_mem {n : Nat} (H G : FiniteTorusSubgroup n) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems)
    (hsub : H.elems ⊆ G.elems) (hp : torusFract p ∈ G.elems) :
    (insertFiniteOrder H p hfin).elems ⊆ G.elems := by
  classical
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨j, _, hx1⟩
  rcases Finset.mem_image.mp hx1 with ⟨h, hh, rfl⟩
  have hjp : torusFract (fun i => (j : ℝ) * p i) ∈ G.elems := by
    have hz := G.zsmul_mem (j : ℤ) hp
    rw [torusFract_int_mul] at hz
    simpa using hz
  have hadd := G.add_mem h (hsub hh) (torusFract (fun i => (j : ℝ) * p i)) hjp
  have heq : torusFract (fun i => h i + torusFract (fun m => (j : ℝ) * p m) i) =
      torusFract (fun i => h i + (j : ℝ) * p i) := by
    have hk : ∀ i, h i + torusFract (fun m => (j : ℝ) * p m) i =
        (h i + (j : ℝ) * p i) + ((-⌊(j : ℝ) * p i⌋ : ℤ) : ℝ) := fun i => by
      simp only [torusFract, Int.fract, Int.cast_neg]; ring
    simp_rw [hk]; exact torusFract_add_int _ _
  rwa [← heq]

/-- Signed `{-1, 0, 1}` combination `∑_{a ∈ A} ε(a) · a`. -/
noncomputable def signedSum {n : Nat} (A : Finset (Fin n → ℝ)) (ε : (Fin n → ℝ) → ℤ) :
    Fin n → ℝ :=
  fun m => ∑ a ∈ A, (ε a : ℝ) * a m

/-- Predicate asserting `ε a ∈ {-1, 0, 1}` for all `a ∈ A`. -/
def IsSignMapOn {n : Nat} (A : Finset (Fin n → ℝ)) (ε : (Fin n → ℝ) → ℤ) : Prop :=
  ∀ a ∈ A, ε a = -1 ∨ ε a = 0 ∨ ε a = 1

/-- Lower bound `κ ≤ ‖ξ - ∑_{a ∈ A} ε(a) a‖_{𝕋^n}` across all `{-1, 0, 1}` combinations. -/
def HasSignedDistGe {n : Nat} (A : Finset (Fin n → ℝ)) (κ : ℝ) (ξ : Fin n → ℝ) : Prop :=
  ∀ ε : (Fin n → ℝ) → ℤ, IsSignMapOn A ε →
    κ ≤ torusNorm (fun m => ξ m - signedSum A ε m)

private theorem not_mem_of_hasSignedDistGe {n : Nat} {A : Finset (Fin n → ℝ)} {κ : ℝ}
    {b : Fin n → ℝ} (hκ : 0 < κ) (hb : HasSignedDistGe A κ b) : b ∉ A := by
  classical
  intro hmem
  let ε₀ : (Fin n → ℝ) → ℤ := fun a => if a = b then 1 else 0
  have hε₀ : IsSignMapOn A ε₀ := fun a _ => by
    dsimp [ε₀]; split_ifs <;> simp
  have hdist := hb ε₀ hε₀
  have hsum : signedSum A ε₀ = b := by
    funext m; unfold signedSum
    rw [Finset.sum_eq_single b]
    · simp [ε₀]
    · intro a _ hab; simp [ε₀, hab]
    · intro hn; exact False.elim (hn hmem)
  rw [hsum] at hdist
  have hzero : torusNorm (fun m => b m - b m) = 0 := by
    have hf : (⌊(2 : ℝ)⁻¹⌋ : ℤ) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    unfold torusNorm torusNormSq torusDistOne
    simp [hf]
  linarith

private theorem isKappaDissociated_insert {n : Nat} {A : Finset (Fin n → ℝ)} {κ : ℝ}
    {b : Fin n → ℝ} (hκ : 0 < κ) (hA : IsKappaDissociated κ A)
    (hb : HasSignedDistGe A κ b) : IsKappaDissociated κ (insert b A) := by
  classical
  have hb_nmem : b ∉ A := not_mem_of_hasSignedDistGe hκ hb
  intro ε hε hne
  have hsum_ins : (fun i => ∑ ξ ∈ insert b A, (ε ξ : ℝ) * ξ i) =
      fun i => (ε b : ℝ) * b i + signedSum A ε i := funext fun i => by
    rw [Finset.sum_insert hb_nmem]; rfl
  rw [hsum_ins]
  have hεb := hε b (Finset.mem_insert_self b A)
  have hεA : IsSignMapOn A ε := fun x hx => hε x (Finset.mem_insert_of_mem hx)
  rcases hεb with hneg | hzero | hpos
  · have heq : (fun i => (ε b : ℝ) * b i + signedSum A ε i) =
        fun i => -(b i - signedSum A ε i) := funext fun i => by
      rw [hneg]; push_cast; ring
    rw [heq]
    change κ ≤ torusNorm (-(fun i => b i - signedSum A ε i))
    rw [torusNorm_neg]
    exact hb ε hεA
  · have hneA : ∃ ξ ∈ A, ε ξ ≠ 0 := by
      rcases hne with ⟨ξ, hξ, hnz⟩
      rcases Finset.mem_insert.mp hξ with rfl | hξA
      · exact False.elim (hnz hzero)
      · exact ⟨ξ, hξA, hnz⟩
    have heq : (fun i => (ε b : ℝ) * b i + signedSum A ε i) =
        fun i => ∑ ξ ∈ A, (ε ξ : ℝ) * ξ i := funext fun i => by
      rw [hzero]; simp [signedSum]
    rw [heq]
    exact hA ε hεA hneA
  · let ε' : (Fin n → ℝ) → ℤ := fun x => -ε x
    have hε' : IsSignMapOn A ε' := fun x hx => by
      rcases hεA x hx with h | h | h <;> simp [ε', h]
    have heq : (fun i => (ε b : ℝ) * b i + signedSum A ε i) =
        fun i => b i - signedSum A ε' i := funext fun i => by
      rw [hpos]
      have hs : signedSum A ε' i = -signedSum A ε i := by
        simp [signedSum, ε', Finset.sum_neg_distrib]
      rw [hs]; norm_num
    rw [heq]
    exact hb ε' hε'

open Classical in
private noncomputable def chainPts {n : Nat} (a : Fin n → ℝ) (r : Nat) :
    Finset (Fin n → ℝ) :=
  Finset.image (fun ℓ : Nat => fun m => (3 : ℝ) ^ ℓ * a m) (Finset.range r)

private theorem mem_chainPts_iff {n : Nat} {a : Fin n → ℝ} {r : Nat} {x : Fin n → ℝ} :
    x ∈ chainPts a r ↔ ∃ ℓ < r, (fun m => (3 : ℝ) ^ ℓ * a m) = x := by
  classical
  simp [chainPts]

private theorem chainPts_one {n : Nat} (a : Fin n → ℝ) :
    chainPts a 1 = {a} := by
  ext x
  simp only [mem_chainPts_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    obtain rfl : ℓ = 0 := by omega
    funext m; simp
  · rintro rfl
    exact ⟨0, by omega, funext fun m => by simp⟩

private theorem chainPts_succ {n : Nat} (a : Fin n → ℝ) (r : Nat) :
    chainPts a (r + 1) = insert (fun m => (3 : ℝ) ^ r * a m) (chainPts a r) := by
  ext x
  simp only [mem_chainPts_iff, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨ℓ, hℓ | rfl, rfl⟩
    · exact Or.inr ⟨ℓ, hℓ, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨ℓ, hℓ, rfl⟩)
    · exact ⟨r, Or.inr rfl, rfl⟩
    · exact ⟨ℓ, Or.inl hℓ, rfl⟩

private theorem chainPts_card {n : Nat} (a : Fin n → ℝ) (r : Nat)
    (hinj : Set.InjOn (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range r)) :
    (chainPts a r).card = r := by
  classical
  have h1 := Finset.card_image_of_injOn (s := Finset.range r) hinj
  have h2 : (Finset.image (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range r)).card =
      (chainPts a r).card := by
    congr 1
  linarith [Finset.card_range r]

private theorem sum_chainPts {n : Nat} (a : Fin n → ℝ) (r : Nat)
    (hinj : Set.InjOn (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range r))
    (f : (Fin n → ℝ) → ℝ) :
    ∑ x ∈ chainPts a r, f x = ∑ ℓ ∈ Finset.range r, f (fun m => (3 : ℝ) ^ ℓ * a m) := by
  classical
  have heq : chainPts a r =
      Finset.image (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range r) := by
    rfl
  rw [heq]
  exact Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)

private structure ChainExtendRes {n : Nat} (μ : FinDist (Fin n → ℤ))
    (κ : ℝ) (r_star : Nat) (a : Fin n → ℝ) (prevPts : Finset (Fin n → ℝ)) where
  r : Nat
  hr_pos : 1 ≤ r
  hr_le : r ≤ r_star
  disj : Disjoint prevPts (chainPts a r)
  inj : Set.InjOn (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range r)
  dissoc : IsKappaDissociated κ (prevPts ∪ chainPts a r)
  in_spec : ∀ x ∈ prevPts ∪ chainPts a r, x ∈ largeSpectrum μ 2
  rel_lt : r < r_star → ∃ ε : (Fin n → ℝ) → ℤ,
    IsSignMapOn (prevPts ∪ chainPts a r) ε ∧
    torusNorm (fun m => (3 : ℝ) ^ r * a m - signedSum (prevPts ∪ chainPts a r) ε m) < κ

private noncomputable def extendChain {n : Nat} {μ : FinDist (Fin n → ℤ)}
    {K κ : ℝ} (hκ : 0 < κ) (r_star : Nat)
    (hK_chain : ∀ ℓ : Nat, ℓ < r_star → (2 : ℝ) * ((3 ^ ℓ : ℤ) : ℝ) ^ 2 ≤ K)
    (a : Fin n → ℝ) (ha_spec : a ∈ largeSpectrum μ K)
    (prevPts : Finset (Fin n → ℝ)) (hprev_dissoc : IsKappaDissociated κ prevPts)
    (hprev_spec : ∀ x ∈ prevPts, x ∈ largeSpectrum μ 2)
    (ha_far : HasSignedDistGe prevPts κ a)
    (r : Nat) (hr_pos : 1 ≤ r) (hr_le : r ≤ r_star)
    (hdisj : Disjoint prevPts (chainPts a r))
    (hinj : Set.InjOn (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range r))
    (hdissoc : IsKappaDissociated κ (prevPts ∪ chainPts a r))
    (hspec : ∀ x ∈ prevPts ∪ chainPts a r, x ∈ largeSpectrum μ 2) :
    ChainExtendRes μ κ r_star a prevPts := by
  classical
  let curPts := prevPts ∪ chainPts a r
  by_cases hr_lt : r < r_star
  · by_cases hdist : HasSignedDistGe curPts κ (fun m => (3 : ℝ) ^ r * a m)
    · let b : Fin n → ℝ := fun m => (3 : ℝ) ^ r * a m
      have hb_nmem : b ∉ curPts := not_mem_of_hasSignedDistGe hκ hdist
      have hb_np : b ∉ prevPts := fun h => hb_nmem (Finset.mem_union_left _ h)
      have hb_nc : b ∉ chainPts a r := fun h => hb_nmem (Finset.mem_union_right _ h)
      have hchain_succ : chainPts a (r + 1) = insert b (chainPts a r) := chainPts_succ a r
      have hcur_succ : prevPts ∪ chainPts a (r + 1) = insert b curPts := by
        rw [hchain_succ, Finset.union_insert]
      have hdisj' : Disjoint prevPts (chainPts a (r + 1)) := by
        rw [hchain_succ, Finset.disjoint_insert_right]
        exact ⟨hb_np, hdisj⟩
      have hinj' : Set.InjOn (fun ℓ m => (3 : ℝ) ^ ℓ * a m) (Finset.range (r + 1)) := by
        intro x hx y hy heq
        rw [Finset.mem_coe, Finset.mem_range] at hx hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx' | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy' | rfl
        · exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hx'))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hy')) heq
        · exfalso; exact hb_nc (mem_chainPts_iff.mpr ⟨x, hx', heq⟩)
        · exfalso; exact hb_nc (mem_chainPts_iff.mpr ⟨y, hy', heq.symm⟩)
        · rfl
      have hdissoc' : IsKappaDissociated κ (prevPts ∪ chainPts a (r + 1)) := by
        rw [hcur_succ]
        exact isKappaDissociated_insert hκ hdissoc hdist
      have hb_spec : b ∈ largeSpectrum μ 2 := by
        have hm := largeSpectrum_mul_int μ a ((3 ^ r : Nat) : ℤ)
        have hcast : (fun i => (((3 ^ r : Nat) : ℤ) : ℝ) * a i) = b := funext fun i => by
          simp [b]
        rw [hcast] at hm
        have hk := hK_chain r hr_lt
        push_cast at hk hm
        change 1 - 1 / K ≤ ‖fourierHat μ a‖ at ha_spec
        have ha_le : 1 - ‖fourierHat μ a‖ ≤ 1 / K := by linarith
        have h1 : (0 : ℝ) < ((3 : ℝ) ^ r) ^ 2 := by positivity
        have hK_pos : (0 : ℝ) < K := by linarith
        have h1' : ((3 : ℝ) ^ r) ^ 2 * (1 - ‖fourierHat μ a‖) ≤
            ((3 : ℝ) ^ r) ^ 2 * (1 / K) :=
          mul_le_mul_of_nonneg_left ha_le (sq_nonneg _)
        have h2 : ((3 : ℝ) ^ r) ^ 2 * (1 / K) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hK_pos]
          linarith
        change 1 - 1 / 2 ≤ ‖fourierHat μ b‖
        have hb_le : 1 - ‖fourierHat μ b‖ ≤ 1 / 2 := le_trans hm (le_trans h1' h2)
        linarith
      have hspec' : ∀ x ∈ prevPts ∪ chainPts a (r + 1), x ∈ largeSpectrum μ 2 := by
        rw [hcur_succ]; intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hb_spec
        · exact hspec x hx'
      exact extendChain hκ r_star hK_chain a ha_spec prevPts hprev_dissoc hprev_spec ha_far
        (r + 1) (by omega) hr_lt hdisj' hinj' hdissoc' hspec'
    · unfold HasSignedDistGe at hdist
      push Not at hdist
      exact {
        r := r
        hr_pos := hr_pos
        hr_le := hr_le
        disj := hdisj
        inj := hinj
        dissoc := hdissoc
        in_spec := hspec
        rel_lt := fun _ => hdist
      }
  · exact {
      r := r
      hr_pos := hr_pos
      hr_le := hr_le
      disj := hdisj
      inj := hinj
      dissoc := hdissoc
      in_spec := hspec
      rel_lt := fun hlt => False.elim (hr_lt hlt)
    }
termination_by r_star - r

/-- **JLY '26 Proposition 4.2.2 (`jly26_greedy_chains_cover`):**
For `R > 0`, `S = log₂(2 / α)`, `κ = 5 √S / R`, and `r_* ≥ 1` with `2 · 9^{r_* - 1} ≤ K`,
there exists a finite sequence of greedy base-`3` geometric chains `(a_j, r_j)` (`0 ≤ j < J`) with
`a_j ∈ Λ_K(μ)`, `1 ≤ r_j ≤ r_*`, `∑_j r_j < 14 S`, covering every `ξ ∈ Λ_K(μ)` within `κ` by
ternary signed sums of the chains, and satisfying the early-stop integer relation
`‖k_j a_j - v_j‖_{𝕋^n} < κ` with `k_j ∈ [(3^{r_j} + 1)/2, (3^{r_j + 1} - 1)/2]` whenever `r_j < r_*`. -/
theorem jly26_greedy_chains_cover {n : Nat} {μ γ : FinDist (Fin n → ℤ)} {R K α : ℝ}
    (hd : μ.IsDensePiece γ α) (S κ : ℝ) (hS_def : S = Real.log (2 / α) / Real.log 2)
    (hκ_def : κ = 5 * Real.sqrt S / R) (hR : 0 < R)
    (hgauss : ∀ ζ : Fin n → ℝ,
      κ ≤ torusNorm ζ → ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5))
    (r_star : Nat) (hr_star : 1 ≤ r_star)
    (hK_chain : (2 : ℝ) * (9 : ℝ) ^ (r_star - 1) ≤ K) :
    ∃ (J : Nat) (a : Fin J → (Fin n → ℝ)) (r : Fin J → Nat),
      (∀ j : Fin J, a j ∈ largeSpectrum μ K ∧ 1 ≤ r j ∧ r j ≤ r_star) ∧
      ((∑ j : Fin J, r j : Nat) : ℝ) < 14 * S ∧
      (∀ ξ ∈ largeSpectrum μ K, ∃ ε : Fin J → Nat → ℤ,
        (∀ j ℓ, ε j ℓ = -1 ∨ ε j ℓ = 0 ∨ ε j ℓ = 1) ∧
        torusNorm (fun m => ξ m - ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j),
          (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) ≤ κ) ∧
      (∀ j : Fin J, r j < r_star →
        ∃ (k : ℤ), ((3 : ℤ) ^ r j + 1 ≤ 2 * k ∧ 2 * k ≤ (3 : ℤ) ^ (r j + 1) - 1) ∧
          ∃ ε : Fin j.1 → Nat → ℤ, (∀ i ℓ, ε i ℓ = -1 ∨ ε i ℓ = 0 ∨ ε i ℓ = 1) ∧
            torusNorm (fun m => (k : ℝ) * a j m -
              ∑ i : Fin j.1, ∑ ℓ ∈ Finset.range (r ⟨i.1, lt_trans i.2 j.2⟩),
                (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, lt_trans i.2 j.2⟩ m)) < κ) := by
  classical
  have hα_pos : 0 < α := hd.1
  have hα_le : α ≤ 1 := hd.2.1
  have hS_ge : 1 ≤ S := by
    rw [hS_def, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα_pos]; nlinarith)
  have hκ_pos : 0 < κ := by
    rw [hκ_def]; exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))) hR
  have hK_step : ∀ ℓ : Nat, ℓ < r_star → (2 : ℝ) * ((3 ^ ℓ : ℤ) : ℝ) ^ 2 ≤ K := by
    intro ℓ hℓ
    have hpow : (9 : ℝ) ^ ℓ ≤ (9 : ℝ) ^ (r_star - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h9 : (((3 ^ ℓ : ℤ) : ℝ) ^ 2) = (9 : ℝ) ^ ℓ := by
      push_cast; rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
    rw [h9]; linarith
  have hK_ge2 : (2 : ℝ) ≤ K := by
    have h := hK_step 0 hr_star
    simpa using h
  let cap : Nat := Nat.floor (14 * S) + 1
  have hcard_lt : ∀ (A : Finset (Fin n → ℝ)),
      IsKappaDissociated κ A → (∀ x ∈ A, x ∈ largeSpectrum μ 2) → (A.card : ℝ) < 14 * S :=
    fun A hAd hAs => jly26_dissociated_large_spectrum_card_le hd S hS_def κ hκ_def hR hgauss A hAs hAd
  have hrec : ∀ (rem : Nat) (pts : Finset (Fin n → ℝ))
      (hpts_dissoc : IsKappaDissociated κ pts) (hpts_spec : ∀ x ∈ pts, x ∈ largeSpectrum μ 2)
      (hrem : rem = cap - pts.card),
      ∃ (J : Nat) (a : Fin J → (Fin n → ℝ)) (r : Fin J → Nat)
        (extPts : Finset (Fin n → ℝ)),
        Disjoint pts extPts ∧ extPts.card = ∑ j : Fin J, r j ∧
        IsKappaDissociated κ (pts ∪ extPts) ∧
        (∀ x ∈ pts ∪ extPts, x ∈ largeSpectrum μ 2) ∧
        (∀ j : Fin J, a j ∈ largeSpectrum μ K ∧ 1 ≤ r j ∧ r j ≤ r_star) ∧
        (∀ ξ ∈ largeSpectrum μ K, ∃ (ε_p : (Fin n → ℝ) → ℤ) (ε_c : Fin J → Nat → ℤ),
          IsSignMapOn pts ε_p ∧ (∀ j ℓ, ε_c j ℓ = -1 ∨ ε_c j ℓ = 0 ∨ ε_c j ℓ = 1) ∧
          torusNorm (fun m => ξ m - signedSum pts ε_p m -
            ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε_c j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) ≤ κ) ∧
        (∀ j : Fin J, r j < r_star →
          ∃ (k : ℤ), ((3 : ℤ) ^ r j + 1 ≤ 2 * k ∧ 2 * k ≤ (3 : ℤ) ^ (r j + 1) - 1) ∧
            ∃ (ε_p : (Fin n → ℝ) → ℤ) (ε_c : Fin j.1 → Nat → ℤ),
              IsSignMapOn pts ε_p ∧ (∀ i ℓ, ε_c i ℓ = -1 ∨ ε_c i ℓ = 0 ∨ ε_c i ℓ = 1) ∧
              torusNorm (fun m => (k : ℝ) * a j m - signedSum pts ε_p m -
                ∑ i : Fin j.1, ∑ ℓ ∈ Finset.range (r ⟨i.1, lt_trans i.2 j.2⟩),
                  (ε_c i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, lt_trans i.2 j.2⟩ m)) < κ) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
        intro pts hpts_dissoc hpts_spec hrem
        by_cases hstop : ∀ ξ ∈ largeSpectrum μ K, ¬ HasSignedDistGe pts κ ξ
        · refine ⟨0, Fin.elim0, Fin.elim0, ∅, Finset.disjoint_empty_right _, rfl, ?_, ?_,
            fun j => j.elim0, ?_, fun j => j.elim0⟩
          · simpa using hpts_dissoc
          · simpa using hpts_spec
          · intro ξ hξ
            have hns := hstop ξ hξ
            unfold HasSignedDistGe at hns
            push Not at hns
            rcases hns with ⟨ε_p, hε_p, hlt⟩
            exact ⟨ε_p, Fin.elim0, hε_p, fun j => j.elim0, by simpa using hlt.le⟩
        · push Not at hstop
          rcases hstop with ⟨a₀, ha₀_spec, ha₀_far⟩
          have ha₀_nmem : a₀ ∉ pts := not_mem_of_hasSignedDistGe hκ_pos ha₀_far
          have ha₀_spec2 : a₀ ∈ largeSpectrum μ 2 := by
            have hinv : 1 / K ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) hK_ge2
            change 1 - 1 / K ≤ ‖fourierHat μ a₀‖ at ha₀_spec
            change 1 - 1 / 2 ≤ ‖fourierHat μ a₀‖
            linarith
          have hchain1 : chainPts a₀ 1 = {a₀} := chainPts_one a₀
          have hdisj1 : Disjoint pts (chainPts a₀ 1) := by
            rw [hchain1]; exact Finset.disjoint_singleton_right.mpr ha₀_nmem
          have hinj1 : Set.InjOn (fun ℓ m => (3 : ℝ) ^ ℓ * a₀ m) (Finset.range 1) := by
            intro x hx y hy _; simp_all
          have hdissoc1 : IsKappaDissociated κ (pts ∪ chainPts a₀ 1) := by
            rw [hchain1, Finset.union_singleton]; exact isKappaDissociated_insert hκ_pos hpts_dissoc ha₀_far
          have hspec1 : ∀ x ∈ pts ∪ chainPts a₀ 1, x ∈ largeSpectrum μ 2 := by
            rw [hchain1, Finset.union_singleton]; intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [ha₀_spec2, hpts_spec x hx']
          let res := extendChain hκ_pos r_star hK_step a₀ ha₀_spec pts hpts_dissoc hpts_spec ha₀_far
            1 le_rfl hr_star hdisj1 hinj1 hdissoc1 hspec1
          let pts' := pts ∪ chainPts a₀ res.r
          have hcard_c : (chainPts a₀ res.r).card = res.r := chainPts_card a₀ res.r res.inj
          have hcard' : pts'.card = pts.card + res.r := by
            dsimp [pts']; rw [Finset.card_union_of_disjoint res.disj, hcard_c]
          have hcard_cap : pts'.card < cap := by
            have hlt_r := hcard_lt pts' res.dissoc res.in_spec
            have hn : (pts'.card : ℝ) < (cap : ℝ) := by
              have hfl : 14 * S < ((Nat.floor (14 * S) : ℝ) + 1) := Nat.lt_floor_add_one _
              have hceq : (cap : ℝ) = (Nat.floor (14 * S) : ℝ) + 1 := by
                dsimp [cap]; push_cast; rfl
              linarith
            exact_mod_cast hn
          have hrem' : cap - pts'.card < rem := by
            have hr1 := res.hr_pos
            omega
          rcases ih (cap - pts'.card) hrem' pts' res.dissoc res.in_spec rfl with
            ⟨J', a', r', ext', hdisj', hcard_ext', hdissoc', hspec', hin_spec', hcov', hrel'⟩
          let J := J' + 1
          let a : Fin J → (Fin n → ℝ) := Fin.cases a₀ a'
          let r : Fin J → Nat := Fin.cases res.r r'
          refine ⟨J, a, r, chainPts a₀ res.r ∪ ext', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_union_right]
            exact ⟨res.disj, Disjoint.mono_left Finset.subset_union_left hdisj'⟩
          · have hdisj_ce : Disjoint (chainPts a₀ res.r) ext' :=
              Disjoint.mono_left Finset.subset_union_right hdisj'
            rw [Finset.card_union_of_disjoint hdisj_ce, hcard_c, hcard_ext', Fin.sum_univ_succ]
            rfl
          · have heq : pts ∪ (chainPts a₀ res.r ∪ ext') = pts' ∪ ext' := by
              dsimp [pts']; rw [Finset.union_assoc]
            rw [heq]; exact hdissoc'
          · have heq : pts ∪ (chainPts a₀ res.r ∪ ext') = pts' ∪ ext' := by
              dsimp [pts']; rw [Finset.union_assoc]
            rw [heq]; exact hspec'
          · intro j
            refine Fin.cases ?_ ?_ j
            · exact ⟨ha₀_spec, res.hr_pos, res.hr_le⟩
            · exact hin_spec'
          · intro ξ hξ
            rcases hcov' ξ hξ with ⟨ε_p', ε_c', hε_p', hε_c', hle'⟩
            let ε_0 : Nat → ℤ := fun ℓ =>
              if ℓ < res.r then ε_p' (fun m => (3 : ℝ) ^ ℓ * a₀ m) else 0
            refine ⟨ε_p', Fin.cases ε_0 ε_c', ?_, ?_, ?_⟩
            · exact fun x hx => hε_p' x (Finset.mem_union_left _ hx)
            · intro j ℓ
              refine Fin.cases ?_ ?_ j
              · dsimp [ε_0]; split_ifs with hl
                · exact hε_p' _ (Finset.mem_union_right _
                    (mem_chainPts_iff.mpr ⟨ℓ, hl, rfl⟩))
                · simp
              · exact fun j' => hε_c' j' ℓ
            · refine le_trans ?_ hle'
              apply le_of_eq; congr 1; funext m
              have hsplit_p : signedSum pts' ε_p' m =
                  signedSum pts ε_p' m + ∑ ℓ ∈ Finset.range res.r,
                    (ε_0 ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a₀ m) := by
                unfold signedSum
                rw [Finset.sum_union res.disj, sum_chainPts a₀ res.r res.inj]
                congr 1
                refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                simp [ε_0, Finset.mem_range.mp hℓ]
              rw [Fin.sum_univ_succ, hsplit_p]
              simp only [a, r, Fin.cases_zero, Fin.cases_succ]
              ring
          · intro j hjlt
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · change res.r < r_star at hjlt
              rcases res.rel_lt hjlt with ⟨ε_all, hε_all, hnorm_lt⟩
              let ε_0 : Nat → ℤ := fun ℓ =>
                if ℓ < res.r then ε_all (fun m => (3 : ℝ) ^ ℓ * a₀ m) else 0
              let k : ℤ := (3 : ℤ) ^ res.r - ∑ ℓ ∈ Finset.range res.r, ε_0 ℓ * (3 : ℤ) ^ ℓ
              have htwo_abs : 2 * |∑ ℓ ∈ Finset.range res.r, ε_0 ℓ * (3 : ℤ) ^ ℓ| ≤
                  (3 : ℤ) ^ res.r - 1 := by
                have hgeom : (2 : ℤ) * ∑ ℓ ∈ Finset.range res.r, (3 : ℤ) ^ ℓ = (3 : ℤ) ^ res.r - 1 := by
                  clear * -; induction res.r with
                  | zero => simp
                  | succ r ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
                have htri : |∑ ℓ ∈ Finset.range res.r, ε_0 ℓ * (3 : ℤ) ^ ℓ| ≤
                    ∑ ℓ ∈ Finset.range res.r, (3 : ℤ) ^ ℓ := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ hℓ => ?_)
                  rw [abs_mul]
                  have hεℓ : |ε_0 ℓ| ≤ 1 := by
                    have hm : ε_0 ℓ = -1 ∨ ε_0 ℓ = 0 ∨ ε_0 ℓ = 1 := by
                      dsimp [ε_0]; simp only [Finset.mem_range.mp hℓ, ↓reduceIte]
                      exact hε_all _ (Finset.mem_union_right _
                        (mem_chainPts_iff.mpr ⟨ℓ, Finset.mem_range.mp hℓ, rfl⟩))
                    rcases hm with h | h | h <;> simp [h]
                  have hp3 : (0 : ℤ) ≤ (3 : ℤ) ^ ℓ := pow_nonneg (by norm_num) ℓ
                  rw [abs_of_nonneg hp3]
                  nlinarith
                linarith
              have hk_bounds : (3 : ℤ) ^ res.r + 1 ≤ 2 * k ∧ 2 * k ≤ (3 : ℤ) ^ (res.r + 1) - 1 := by
                have habs_le := abs_le.mp (show |2 * ∑ ℓ ∈ Finset.range res.r, ε_0 ℓ * (3 : ℤ) ^ ℓ| ≤
                    (3 : ℤ) ^ res.r - 1 by simpa [abs_mul] using htwo_abs)
                have hmod : (3 : ℤ) ^ (res.r + 1) = 3 * (3 : ℤ) ^ res.r := by rw [pow_succ]; ring
                have hk2 : 2 * k = 2 * (3 : ℤ) ^ res.r - 2 * ∑ ℓ ∈ Finset.range res.r, ε_0 ℓ * (3 : ℤ) ^ ℓ := by
                  dsimp [k]; ring
                omega
              let ε_empty : Fin (0 : Fin J).1 → Nat → ℤ := fun i =>
                Fin.elim0 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_eq (Fin.val_zero J))⟩
              refine ⟨k, hk_bounds, ε_all, ε_empty,
                fun x hx => hε_all x (Finset.mem_union_left _ hx),
                fun i => Fin.elim0 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_eq (Fin.val_zero J))⟩, ?_⟩
              refine lt_of_eq_of_lt ?_ hnorm_lt
              congr 1; funext m
              have hsplit_all : signedSum (pts ∪ chainPts a₀ res.r) ε_all m =
                  signedSum pts ε_all m + ∑ ℓ ∈ Finset.range res.r,
                    (ε_0 ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a₀ m) := by
                unfold signedSum
                rw [Finset.sum_union res.disj, sum_chainPts a₀ res.r res.inj]
                congr 1
                refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                simp [ε_0, Finset.mem_range.mp hℓ]
              have hk_real : (k : ℝ) * a₀ m = (3 : ℝ) ^ res.r * a₀ m -
                  ∑ ℓ ∈ Finset.range res.r, (ε_0 ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a₀ m) := by
                have hk_cast : (k : ℝ) = (3 : ℝ) ^ res.r -
                    ∑ ℓ ∈ Finset.range res.r, (ε_0 ℓ : ℝ) * (3 : ℝ) ^ ℓ := by
                  dsimp [k]; push_cast; rfl
                rw [hk_cast, sub_mul, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl fun ℓ _ => by ring
              have hzero_sum : (∑ i : Fin (0 : Fin J).1,
                  ∑ ℓ ∈ Finset.range (r ⟨i.1, lt_trans i.2 (0 : Fin J).2⟩),
                    (ε_empty i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, lt_trans i.2 (0 : Fin J).2⟩ m)) = 0 :=
                Finset.sum_eq_zero fun i _ =>
                  False.elim (Nat.not_lt_zero i.1 (by simpa [Fin.val_zero] using i.2))
              simp only [a, Fin.cases_zero]
              rw [hzero_sum, sub_zero, hsplit_all, hk_real]
              ring
            · change r' j' < r_star at hjlt
              rcases hrel' j' hjlt with ⟨k, hk_bounds, ε_p', ε_c', hε_p', hε_c', hlt'⟩
              let ε_0 : Nat → ℤ := fun ℓ =>
                if ℓ < res.r then ε_p' (fun m => (3 : ℝ) ^ ℓ * a₀ m) else 0
              have hj'_val : j'.succ.1 = j'.1 + 1 := Fin.val_succ j'
              let ε_c_full : Fin j'.succ.1 → Nat → ℤ := fun i =>
                if hi0 : i.1 = 0 then ε_0 else ε_c' ⟨i.1 - 1, by have := i.2; omega⟩
              refine ⟨k, hk_bounds, ε_p', ε_c_full,
                fun x hx => hε_p' x (Finset.mem_union_left _ hx), ?_, ?_⟩
              · intro i ℓ
                dsimp [ε_c_full]
                split_ifs with hi0
                · dsimp [ε_0]; split_ifs with hl
                  · exact hε_p' _ (Finset.mem_union_right _
                      (mem_chainPts_iff.mpr ⟨ℓ, hl, rfl⟩))
                  · simp
                · exact hε_c' ⟨i.1 - 1, by have := i.2; omega⟩ ℓ
              · refine lt_of_eq_of_lt ?_ hlt'
                congr 1; funext m
                have hsplit_p : signedSum pts' ε_p' m =
                    signedSum pts ε_p' m + ∑ ℓ ∈ Finset.range res.r,
                      (ε_0 ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a₀ m) := by
                  unfold signedSum
                  rw [Finset.sum_union res.disj, sum_chainPts a₀ res.r res.inj]
                  congr 1
                  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                  simp [ε_0, Finset.mem_range.mp hℓ]
                have hsum_full : (∑ i : Fin j'.succ.1,
                    ∑ ℓ ∈ Finset.range (r ⟨i.1, lt_trans i.2 j'.succ.2⟩),
                      (ε_c_full i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, lt_trans i.2 j'.succ.2⟩ m)) =
                    (∑ ℓ ∈ Finset.range res.r, (ε_0 ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a₀ m)) +
                    (∑ i : Fin j'.1,
                      ∑ ℓ ∈ Finset.range (r' ⟨i.1, lt_trans i.2 j'.2⟩),
                        (ε_c' i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a' ⟨i.1, lt_trans i.2 j'.2⟩ m)) := by
                  change (∑ i : Fin (j'.1 + 1),
                    ∑ ℓ ∈ Finset.range (r ⟨i.1, lt_trans i.2 j'.succ.2⟩),
                      (ε_c_full ⟨i.1, i.2⟩ ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, lt_trans i.2 j'.succ.2⟩ m)) = _
                  rw [Fin.sum_univ_succ]
                  refine congrArg₂ (· + ·) ?_ ?_
                  · have h0r : r ⟨(0 : Fin (j'.1 + 1)).1, lt_trans (0 : Fin (j'.1 + 1)).2 j'.succ.2⟩ = res.r := rfl
                    have h0a : a ⟨(0 : Fin (j'.1 + 1)).1, lt_trans (0 : Fin (j'.1 + 1)).2 j'.succ.2⟩ = a₀ := rfl
                    have h0e : ε_c_full ⟨(0 : Fin (j'.1 + 1)).1, (0 : Fin (j'.1 + 1)).2⟩ = ε_0 := rfl
                    rw [h0r, h0a, h0e]
                  · refine Finset.sum_congr rfl fun i _ => ?_
                    have hsr : r ⟨(Fin.succ i).1, lt_trans (Fin.succ i).2 j'.succ.2⟩ =
                        r' ⟨i.1, lt_trans i.2 j'.2⟩ := rfl
                    have hsa : a ⟨(Fin.succ i).1, lt_trans (Fin.succ i).2 j'.succ.2⟩ =
                        a' ⟨i.1, lt_trans i.2 j'.2⟩ := rfl
                    have hse : ε_c_full ⟨(Fin.succ i).1, (Fin.succ i).2⟩ = ε_c' i := by
                      simp [ε_c_full]
                    rw [hsr, hsa, hse]
                rw [hsum_full, hsplit_p]
                simp only [a, Fin.cases_succ]
                ring
  have hpts0_dissoc : IsKappaDissociated κ (∅ : Finset (Fin n → ℝ)) := fun _ _ hne => by
    rcases hne with ⟨_, h, _⟩
    simp at h
  rcases hrec (cap - (∅ : Finset (Fin n → ℝ)).card) ∅ hpts0_dissoc (fun _ h => by simp at h) rfl with
    ⟨J, a, r, extPts, _, hcard_ext, hdissoc_ext, hspec_ext, hin_spec, hcov, hrel⟩
  refine ⟨J, a, r, hin_spec, ?_, ?_, ?_⟩
  · rw [← hcard_ext]
    have hlt := hcard_lt extPts (by simpa using hdissoc_ext) (by simpa using hspec_ext)
    exact hlt
  · intro ξ hξ
    rcases hcov ξ hξ with ⟨_, ε_c, _, hε_c, hle⟩
    refine ⟨ε_c, hε_c, ?_⟩
    simpa [signedSum] using hle
  · intro j hj
    rcases hrel j hj with ⟨k, hk, _, ε_c, _, hε_c, hlt⟩
    refine ⟨k, hk, ε_c, hε_c, ?_⟩
    simpa [signedSum] using hlt

end PNP.TurnstileFourierSubgroupCore
