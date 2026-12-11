/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HLY19AbelianChangAndFourierCore
import PNP.TurnstileFourierSubgroupCore
import PNP.LNW14LinearSketchCollapseCore
import PNP.XORCommFourierSparsityCore
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Quadratic-Length Exact Abelian & `𝔽₂` Modular Turnstile Collapse

This module formalizes the exact linear-sketch simulation theorems of Hosseini, Lovett, and
Yaroslavtsev (*Optimality of Linear Sketching Under Modular Updates*, *CCC 2019*, LIPIcs Vol. 137,
Art. 13, `doi:10.4230/LIPIcs.CCC.2019.13`, `doi:10.48550/arXiv.1809.09063`), reducing the
arbitrary-length turnstile collapse of `LNW14LinearSketchCollapseCore`
(`doi:10.1145/2591796.2591812`) to explicit quadratic stream lengths `N = Ω(n^2 log p)`:

1. **Modular Streaming, One-Way Broadcast Protocols, & Linear Complexity (`[HLY19-E5]`):**
   - Formalizes modular group streams `ModularStream G`, uniform `ModularAlgo G Out`, coordinate
     streams over `(Fin n → ZMod p)`, causal `N`-prefix + final-player `OneWayDetBroadcast` and
     `RandOneWayBroadcast` protocols using the repaired non-characteristic-2 sign `sumX - ∑ y_i`
     (with concrete `ZMod 3` sign-bug witness `zmod3_sign_fix_counterexample`), subgroup-invariant
     functions, `AbelianLinearSketch G Γ Out`, and `O(c)` linear-junta characterizations over
     `𝔽₂^n` via `LinearSubspace`.
2. **Prefix Transcript Extraction & AM–GM Heavy Coordinate Filtering:**
   - Proves exact fiber decomposition of causal one-way transcripts over `Fintype.piFinset` boxes,
     transcript averaging `transcript_averaging_good_heavy` (`a(π) ≥ 2^{-(c+1)N}`, `b(π) ≥ q - 2^{-N}`),
     and heavy coordinate filtering `heavy_set_card_ge_half` (`N ≤ 2 |B|`).
3. **Chang Subgroup Extraction & Coset Majority Derandomization (`[HLY19-E1]`, `[HLY19-E3]`):**
   - Combines `abelian_chang_lemma`, `card_quotient_annihilator_le_exponent_pow`, and
     `claim20_abelian_multiconv_fourier_decay_real` with coset-level majority rounding
     `coset_majority_derandomize` to extract an `H`-invariant hypothesis `g` with
     `|G / H| ≤ m^{12(c+1)}` and error `≤ 2 · 2^{-N/8}` under any input distribution `D`.
4. **Main Exact Collapse Theorems (`Theorem 17`, `Theorem 8`, `Theorem 2`, `Theorem 5`):**
   - Applies `yao_minimax_exact_bool` to obtain randomized linear sketches for arbitrary finite
     abelian groups `G` of exponent `m ≥ 1` (`hly19_theorem17_abelian_exact_sketch`,
     `N ≥ 10 ⌈log₂ |G|⌉`), `𝔽₂^n` (`hly19_theorem8_f2_exact_sketch`, `N ≥ 10 n`), `𝔽_p^n`
     (`hly19_mod_p_exact_sketch`), and `Ω(n^2)` / `Ω(n^2 log p)` coordinate streaming algorithms
     (`hly19_theorem2_xor_streaming`, `hly19_theorem5_mod_p_streaming`), contrasted directly with
     `LNW14LinearSketchCollapseCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HLY19ModularTurnstileSketchCore

open scoped BigOperators
open PNP.HLY19AbelianChangAndFourierCore
open PNP.XORCommFourierSparsityCore
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim subspaceCodim
  subspaceDim_add_subspaceCodim orthComp subspaceDim_orthComp card_orthComp
  subspaceLinearEquiv)
open PNP.TurnstileFourierSubgroupCore (TurnstileAlgo TurnstileStream LinearSketch freqVec)
open PNP.LNW14LinearSketchCollapseCore (LNWQuot seenPosAlgo lnw14_turnstile_to_modular_sketch
  lnw14_zmodule_to_modular_matrix insertionOnly_vs_turnstile_gap)

/-! ## Section 1: Modular Streams, Broadcast Protocols, & Linear Complexity (`[HLY19-E5]`) -/

section ProtocolsAndComplexity

/-- A modular stream over an abelian group `G` is a finite list of group updates. -/
abbrev ModularStream (G : Type*) := List G

/-- Aggregate group sum of a modular stream `σ : List G`. -/
def freqSum {G : Type*} [AddCommMonoid G] (σ : ModularStream G) : G :=
  σ.sum

/-- Empty stream has sum `0`. -/
@[simp] theorem freqSum_nil {G : Type*} [AddCommMonoid G] :
    freqSum ([] : ModularStream G) = 0 := rfl

/-- Singleton-cons sum rule for `freqSum`. -/
@[simp] theorem freqSum_cons {G : Type*} [AddCommMonoid G] (x : G) (xs : ModularStream G) :
    freqSum (x :: xs) = x + freqSum xs := rfl

/-- Additivity of `freqSum` under stream concatenation. -/
@[simp] theorem freqSum_append {G : Type*} [AddCommMonoid G] (σ₁ σ₂ : ModularStream G) :
    freqSum (σ₁ ++ σ₂) = freqSum σ₁ + freqSum σ₂ :=
  List.sum_append

/-- A uniform deterministic modular streaming algorithm over group `G` with `numStates` states. -/
structure ModularAlgo (G Out : Type*) where
  -- Number of internal states.
  numStates : ℕ
  -- Positivity of state count.
  numStates_pos : 0 < numStates
  -- Initial state.
  init : Fin numStates
  -- State transition processing one modular group update `x : G`.
  step : Fin numStates → G → Fin numStates
  -- Output decoder on final state.
  decode : Fin numStates → Out

/-- Execute a `ModularAlgo` starting from state `q` along stream `σ`. -/
def ModularAlgo.runFrom {G Out : Type*} (A : ModularAlgo G Out) (q : Fin A.numStates) :
    ModularStream G → Fin A.numStates
  | [] => q
  | x :: xs => A.runFrom (A.step q x) xs

/-- Evaluate `A` on stream `σ` from `A.init`. -/
def ModularAlgo.eval {G Out : Type*} (A : ModularAlgo G Out) (σ : ModularStream G) : Out :=
  A.decode (A.runFrom A.init σ)

/-- State-transition composition law for `ModularAlgo.runFrom`. -/
theorem ModularAlgo.runFrom_append {G Out : Type*} (A : ModularAlgo G Out) (q : Fin A.numStates)
    (σ₁ σ₂ : ModularStream G) :
    A.runFrom q (σ₁ ++ σ₂) = A.runFrom (A.runFrom q σ₁) σ₂ := by
  induction σ₁ generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (A.step q x)

/-- Randomized modular streaming algorithm with finite shared-randomness space `R`. -/
structure RandModularAlgo (G R Out : Type*) [Fintype R] [Nonempty R] where
  -- Probability distribution over shared random seeds `r : R`.
  dist : R → ℝ
  -- Proof that `dist` is a probability distribution.
  dist_prob : IsProbDist dist
  -- Deterministic algorithm instantiated at seed `r`.
  algo : R → ModularAlgo G Out
  -- Uniform per-seed space bound `numStates ≤ 2 ^ c`.
  spaceBits : ℕ
  -- State count upper bound for every random seed.
  numStates_le : ∀ r : R, (algo r).numStates ≤ 2 ^ spaceBits

/-- Single coordinate update `(i, δ)` over `Fin n → ZMod p`. -/
abbrev CoordUpdate (n p : ℕ) := Fin n × ZMod p

/-- Convert a vector `v : Fin n → ZMod p` into a canonical `n`-update coordinate stream. -/
def coordStreamOfVec {n p : ℕ} (v : Fin n → ZMod p) : List (CoordUpdate n p) :=
  List.ofFn fun i : Fin n => (i, v i)

/-- Length of `coordStreamOfVec v` equals `n`. -/
@[simp] theorem coordStreamOfVec_length {n p : ℕ} (v : Fin n → ZMod p) :
    (coordStreamOfVec v).length = n := by
  simp [coordStreamOfVec]

/-- Frequency vector accumulated by a coordinate stream over `ZMod p`. -/
def coordFreqSum {n p : ℕ} (σ : List (CoordUpdate n p)) : Fin n → ZMod p :=
  σ.foldr (fun u acc i => if i = u.1 then u.2 + acc i else acc i) 0

/-- `coordFreqSum` on concatenation equals coordinatewise sum. -/
theorem coordFreqSum_append {n p : ℕ} (σ₁ σ₂ : List (CoordUpdate n p)) :
    coordFreqSum (σ₁ ++ σ₂) = coordFreqSum σ₁ + coordFreqSum σ₂ := by
  induction σ₁ with
  | nil =>
      funext i
      simp [coordFreqSum]
  | cons u us ih =>
      funext i
      change (if i = u.1 then u.2 + coordFreqSum (us ++ σ₂) i else coordFreqSum (us ++ σ₂) i) =
        (if i = u.1 then u.2 + coordFreqSum us i else coordFreqSum us i) + coordFreqSum σ₂ i
      rw [ih]
      by_cases hi : i = u.1 <;> simp [hi, add_assoc]

/-- Canonical `n`-step coordinate stream `coordStreamOfVec v` sums exactly to `v`. -/
theorem coordFreqSum_coordStreamOfVec {n p : ℕ} (v : Fin n → ZMod p) :
    coordFreqSum (coordStreamOfVec v) = v := by
  have hgen : ∀ (k : ℕ) (w : Fin k → ZMod p) (i : Fin k),
      (List.ofFn fun j : Fin k => (j, w j)).foldr
        (fun (u : CoordUpdate k p) acc j => if j = u.1 then u.2 + acc j else acc j)
        (0 : Fin k → ZMod p) i = w i := by
    intro k w
    induction k with
    | zero => intro i; exact i.elim0
    | succ k ih =>
        intro i
        rw [List.ofFn_succ]
        cases i using Fin.cases with
        | zero =>
            have h0 : ∀ (xs : List (Fin k × ZMod p)),
                (xs.map fun q => (q.1.succ, q.2)).foldr
                  (fun (u : CoordUpdate (k + 1) p) acc j =>
                    if j = u.1 then u.2 + acc j else acc j)
                  (0 : Fin (k + 1) → ZMod p) 0 = 0 := by
              intro xs
              induction xs with
              | nil => rfl
              | cons x xs ihx =>
                  rw [List.map_cons, List.foldr_cons]
                  dsimp only
                  rw [ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero x.1).symm, ihx]
            have hmap : (List.ofFn fun j : Fin k => (j.succ, w j.succ)) =
                (List.ofFn fun j : Fin k => (j, w j.succ)).map fun q => (q.1.succ, q.2) := by
              simp [List.map_ofFn, Function.comp_def]
            rw [List.foldr_cons]
            dsimp only
            rw [ite_eq_left_iff.mpr fun h => absurd rfl h, hmap, h0, add_zero]
        | succ j =>
            rw [List.foldr_cons]
            dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero j)]
            have hmap : ∀ (xs : List (Fin k × ZMod p)) (m : Fin k),
                ((xs.map fun q => (q.1.succ, q.2)).foldr
                  (fun (u : CoordUpdate (k + 1) p) acc r =>
                    if r = u.1 then u.2 + acc r else acc r)
                  (0 : Fin (k + 1) → ZMod p) m.succ) =
                (xs.foldr (fun (u : CoordUpdate k p) acc r =>
                    if r = u.1 then u.2 + acc r else acc r)
                  (0 : Fin k → ZMod p) m) := by
              intro xs m
              induction xs with
              | nil => rfl
              | cons x xs ihx =>
                  simp only [List.map_cons, List.foldr_cons]
                  by_cases hm : m = x.1
                  · have hms : m.succ = x.1.succ := congrArg Fin.succ hm
                    rw [ite_eq_left_iff.mpr fun h => absurd hm h,
                      ite_eq_left_iff.mpr fun h => absurd hms h, ihx]
                  · have hms : m.succ ≠ x.1.succ := fun h => hm (Fin.succ_inj.mp h)
                    rw [ite_eq_right_iff.mpr fun h => absurd h hm,
                      ite_eq_right_iff.mpr fun h => absurd h hms, ihx]
            rw [show (List.ofFn fun j : Fin k => (j.succ, w j.succ)) =
              (List.ofFn fun j : Fin k => (j, w j.succ)).map fun q => (q.1.succ, q.2) from by
                simp [List.map_ofFn, Function.comp_def]]
            rw [hmap _ j]
            exact ih (fun r => w r.succ) j
  funext i
  exact hgen n v i

/-- Concrete uniform deterministic coordinate-update streaming algorithm over `Fin n → ZMod p`. -/
structure CoordStreamAlgo (n p : ℕ) (Out : Type*) where
  -- Number of internal states.
  numStates : ℕ
  -- Positivity of state count.
  numStates_pos : 0 < numStates
  -- Initial state.
  init : Fin numStates
  -- State transition processing one coordinate update `(i, δ) : Fin n × ZMod p`.
  step : Fin numStates → CoordUpdate n p → Fin numStates
  -- Output decoder on final state.
  decode : Fin numStates → Out

/-- Run `CoordStreamAlgo` from state `q` along a coordinate update stream `σ`. -/
def CoordStreamAlgo.runFrom {n p : ℕ} {Out : Type*} (A : CoordStreamAlgo n p Out)
    (q : Fin A.numStates) : List (CoordUpdate n p) → Fin A.numStates
  | [] => q
  | u :: us => A.runFrom (A.step q u) us

/-- Evaluate `CoordStreamAlgo` from `A.init`. -/
def CoordStreamAlgo.eval {n p : ℕ} {Out : Type*} (A : CoordStreamAlgo n p Out)
    (σ : List (CoordUpdate n p)) : Out :=
  A.decode (A.runFrom A.init σ)

/-- State composition for `CoordStreamAlgo.runFrom`. -/
theorem CoordStreamAlgo.runFrom_append {n p : ℕ} {Out : Type*} (A : CoordStreamAlgo n p Out)
    (q : Fin A.numStates) (σ₁ σ₂ : List (CoordUpdate n p)) :
    A.runFrom q (σ₁ ++ σ₂) = A.runFrom (A.runFrom q σ₁) σ₂ := by
  induction σ₁ generalizing q with
  | nil => rfl
  | cons u us ih => exact ih (A.step q u)

/-- Compile a `CoordStreamAlgo n p Out` into a vector-step `ModularAlgo (Fin n → ZMod p) Out`
consuming one vector `v` per `n` coordinate updates. -/
def CoordStreamAlgo.toModularAlgo {n p : ℕ} {Out : Type*} (A : CoordStreamAlgo n p Out) :
    ModularAlgo (Fin n → ZMod p) Out where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  init := A.init
  step := fun q v => A.runFrom q (coordStreamOfVec v)
  decode := A.decode

/-- Exact execution equivalence between `A.toModularAlgo` on vector list `vs` and `A` on the
concatenated coordinate update stream `vs.flatMap coordStreamOfVec`. -/
theorem CoordStreamAlgo.toModularAlgo_eval {n p : ℕ} {Out : Type*}
    (A : CoordStreamAlgo n p Out) (vs : List (Fin n → ZMod p)) :
    A.toModularAlgo.eval vs = A.eval (vs.flatMap coordStreamOfVec) := by
  have hrun : ∀ (q : Fin A.numStates) (ws : List (Fin n → ZMod p)),
      A.toModularAlgo.runFrom q ws = A.runFrom q (ws.flatMap coordStreamOfVec) := by
    intro q ws
    induction ws generalizing q with
    | nil => rfl
    | cons w ws ih =>
        simp only [ModularAlgo.runFrom, CoordStreamAlgo.toModularAlgo, List.flatMap_cons,
          CoordStreamAlgo.runFrom_append]
        exact ih (A.runFrom q (coordStreamOfVec w))
  exact congrArg A.decode (hrun A.init vs)

/-- Total frequency sum of `vs.flatMap coordStreamOfVec` equals `freqSum vs`. -/
theorem coordFreqSum_flatMap_coordStreamOfVec {n p : ℕ} (vs : List (Fin n → ZMod p)) :
    coordFreqSum (vs.flatMap coordStreamOfVec) = freqSum vs := by
  induction vs with
  | nil =>
      funext i
      simp [coordFreqSum, freqSum]
  | cons v vs ih =>
      rw [List.flatMap_cons, coordFreqSum_append, coordFreqSum_coordStreamOfVec, ih,
        freqSum_cons]

/-- Deterministic `(N + 1)`-player one-way number-in-hand broadcast protocol over `G`:
prefix player `i : Fin N` broadcasts a `c`-bit message depending on her private `y_i : G` and all
earlier messages `(m_0, ..., m_{i-1})`, and the final player `(N + 1)` computes `Out` from her
private `y_{N+1} : G` and all `N` prefix messages. -/
structure OneWayDetBroadcast (G : Type*) (N c : ℕ) (Out : Type*) where
  -- Causal message function of prefix player `i : Fin N`.
  msg : (i : Fin N) → G → (Fin i.1 → Fin (2 ^ c)) → Fin (2 ^ c)
  -- Final referee function of player `(N + 1)`.
  referee : (Fin N → Fin (2 ^ c)) → G → Out

/-- Extract the prefix slice `(π 0, ..., π (i - 1))` from a full transcript `π`. -/
def transcriptPrefixSlice {N c : ℕ} (π : Fin N → Fin (2 ^ c)) (i : Fin N) :
    Fin i.1 → Fin (2 ^ c) :=
  fun k => π ⟨k.1, Nat.lt_trans k.isLt i.isLt⟩

/-- Evaluate the `j`-th player's message causally along prefix inputs `y : Fin N → G`. -/
def evalTranscriptAt {G Out : Type*} {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (y : Fin N → G) :
    (j : ℕ) → j < N → Fin (2 ^ c)
  | j, hj => P.msg ⟨j, hj⟩ (y ⟨j, hj⟩)
      (fun k => evalTranscriptAt P y k.1 (Nat.lt_trans k.isLt hj))
termination_by j => j

/-- Full prefix transcript generated by `P` on `y : Fin N → G`. -/
def OneWayDetBroadcast.transcript {G Out : Type*} {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (y : Fin N → G) : Fin N → Fin (2 ^ c) :=
  fun i => evalTranscriptAt P y i.1 i.isLt

/-- Evaluate `P` directly on `(y, yLast)`. -/
def OneWayDetBroadcast.eval {G Out : Type*} {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (y : Fin N → G) (yLast : G) : Out :=
  P.referee (P.transcript y) yLast

/-- Evaluate `P` at target sum `sumX : G` by setting `y_{N+1} := sumX - ∑ y_i`
(`[HLY19-E5]` non-characteristic-2 sign repair). -/
def OneWayDetBroadcast.evalSum {G Out : Type*} [AddCommGroup G] {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (y : Fin N → G) (sumX : G) : Out :=
  P.eval y (sumX - ∑ i : Fin N, y i)

/-- Fundamental invariant of `evalSum`: the `(N + 1)` players' inputs sum identically to `sumX`. -/
@[simp] theorem sum_add_sub_eq_target {G : Type*} [AddCommGroup G] {N : ℕ}
    (y : Fin N → G) (sumX : G) :
    (∑ i : Fin N, y i) + (sumX - ∑ i : Fin N, y i) = sumX := by
  abel

/-- **Explicit `ZMod 3` Counterexample to the Published Non-Char-2 Sign Typo (`[HLY19-E5]`):**
For `G = ZMod 3`, `N = 1`, `y_0 = 1`, target `sumX = 0`:
- Repaired assignment `yLast := sumX - y_0 = 2` satisfies `y_0 + yLast = 0 = sumX`;
- Published typo `yLastTypo := sumX + y_0 = 1` satisfies `y_0 + yLastTypo = 2 ≠ 0`. -/
theorem zmod3_sign_fix_counterexample :
    let y0 : ZMod 3 := 1
    let sumX : ZMod 3 := 0
    y0 + (sumX - y0) = sumX ∧ y0 + (sumX + y0) ≠ sumX := by
  decide

/-- Causal transcript characterization: `P.transcript y = π` if and only if every player `i`
emits `π i` on `y i` given the prefix slice `transcriptPrefixSlice π i`. -/
theorem transcript_eq_iff_forall_msg {G Out : Type*} {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (y : Fin N → G) (π : Fin N → Fin (2 ^ c)) :
    P.transcript y = π ↔
      ∀ i : Fin N, P.msg i (y i) (transcriptPrefixSlice π i) = π i := by
  constructor
  · intro h i
    have hi : evalTranscriptAt P y i.1 i.isLt = π i := congrFun h i
    have hpre : (fun k : Fin i.1 => evalTranscriptAt P y k.1 (Nat.lt_trans k.isLt i.isLt)) =
        transcriptPrefixSlice π i := by
      funext k
      exact congrFun h ⟨k.1, Nat.lt_trans k.isLt i.isLt⟩
    have hunfold : evalTranscriptAt P y i.1 i.isLt =
        P.msg ⟨i.1, i.isLt⟩ (y ⟨i.1, i.isLt⟩)
          (fun k => evalTranscriptAt P y k.1 (Nat.lt_trans k.isLt i.isLt)) := by
      rw [evalTranscriptAt]
    rw [hunfold, hpre] at hi
    exact hi
  · intro h
    have hstrong : ∀ j : ℕ, ∀ hj : j < N, evalTranscriptAt P y j hj = π ⟨j, hj⟩ := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
          intro hj
          rw [evalTranscriptAt]
          have hpre : (fun k : Fin j => evalTranscriptAt P y k.1 (Nat.lt_trans k.isLt hj)) =
              transcriptPrefixSlice π ⟨j, hj⟩ := by
            funext k
            exact ih k.1 k.isLt (Nat.lt_trans k.isLt hj)
          rw [hpre]
          exact h ⟨j, hj⟩
    funext i
    exact hstrong i.1 i.isLt

/-- Randomized `(N + 1)`-player one-way broadcast protocol with shared randomness `r : R`. -/
structure RandOneWayBroadcast (G : Type*) (N c : ℕ) (R Out : Type*) [Fintype R] [Nonempty R] where
  -- Shared randomness distribution over `R`.
  dist : R → ℝ
  -- Proof that `dist` is a probability distribution.
  dist_prob : IsProbDist dist
  -- Deterministic one-way protocol instantiated at seed `r : R`.
  proto : R → OneWayDetBroadcast G N c Out

/-- Compile any deterministic `ModularAlgo G Out` with `A.numStates ≤ 2 ^ c` into an
`(N + 1)`-player `OneWayDetBroadcast G N c Out` (actually a streaming protocol) simulating
`A.eval (List.ofFn y ++ [yLast])`. -/
def modularAlgo_to_detBroadcast {G Out : Type*} (A : ModularAlgo G Out) (N c : ℕ)
    (hc : A.numStates ≤ 2 ^ c) : OneWayDetBroadcast G N c Out where
  msg := fun i x prev =>
    let dec : Fin (2 ^ c) → Fin A.numStates := fun m =>
      if h : m.1 < A.numStates then ⟨m.1, h⟩ else A.init
    let enc : Fin A.numStates → Fin (2 ^ c) := Fin.castLE hc
    let qPrev : Fin A.numStates := match h0 : i.1 with
      | 0 => A.init
      | j + 1 => dec (prev ⟨j, by omega⟩)
    enc (A.step qPrev x)
  referee := fun π yLast =>
    let dec : Fin (2 ^ c) → Fin A.numStates := fun m =>
      if h : m.1 < A.numStates then ⟨m.1, h⟩ else A.init
    let qLast : Fin A.numStates := match hN : N with
      | 0 => A.init
      | j + 1 => dec (π ⟨j, by omega⟩)
    A.decode (A.step qLast yLast)

/-- Exact simulation correctness: for every `N`, `y : Fin N → G`, and `yLast : G`,
`modularAlgo_to_detBroadcast` computes `A.eval (List.ofFn y ++ [yLast])`. -/
theorem modularAlgo_to_detBroadcast_eval {G Out : Type*} (A : ModularAlgo G Out) (N c : ℕ)
    (hc : A.numStates ≤ 2 ^ c) (y : Fin N → G) (yLast : G) :
    (modularAlgo_to_detBroadcast A N c hc).eval y yLast =
      A.eval (List.ofFn y ++ [yLast]) := by
  let P := modularAlgo_to_detBroadcast A N c hc
  let dec : Fin (2 ^ c) → Fin A.numStates := fun m =>
    if h : m.1 < A.numStates then ⟨m.1, h⟩ else A.init
  let enc : Fin A.numStates → Fin (2 ^ c) := Fin.castLE hc
  have hdec_enc : ∀ q : Fin A.numStates, dec (enc q) = q := by
    intro q
    dsimp only [dec, enc]
    simp only [Fin.val_castLE]
    split_ifs with hlt
    · rfl
    · exact absurd q.isLt hlt
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N),
      match hk0 : k with
      | 0 => True
      | j + 1 =>
          P.transcript y ⟨j, by omega⟩ =
            enc (A.runFrom A.init ((List.ofFn y).take (j + 1))) := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ k ih =>
        intro hk
        dsimp only
        have ihk := ih (Nat.le_of_succ_le hk)
        change evalTranscriptAt P y k hk =
          enc (A.runFrom A.init ((List.ofFn y).take (k + 1)))
        rw [evalTranscriptAt]
        have hmsg : P.msg ⟨k, hk⟩ (y ⟨k, hk⟩)
            (fun r => evalTranscriptAt P y r.1 (Nat.lt_trans r.isLt hk)) =
            enc (A.step (A.runFrom A.init ((List.ofFn y).take k)) (y ⟨k, hk⟩)) := by
          dsimp only [P, modularAlgo_to_detBroadcast]
          cases k with
          | zero =>
              simp [enc, ModularAlgo.runFrom]
          | succ j =>
              have hj : evalTranscriptAt P y j (by omega) =
                  enc (A.runFrom A.init ((List.ofFn y).take (j + 1))) := ihk
              dsimp only
              change enc (A.step (dec (evalTranscriptAt P y j (by omega))) (y ⟨j + 1, hk⟩)) = _
              rw [hj, hdec_enc]
        have htake : (List.ofFn y).take (k + 1) =
            (List.ofFn y).take k ++ [y ⟨k, hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hk)]
          simp
        rw [hmsg, htake, A.runFrom_append]
        rfl
  dsimp only [OneWayDetBroadcast.eval, ModularAlgo.eval]
  rw [A.runFrom_append]
  cases N with
  | zero =>
      simp [P, modularAlgo_to_detBroadcast, ModularAlgo.runFrom]
  | succ j =>
      have hj := hprefix (j + 1) le_rfl
      dsimp only at hj
      have htake : (List.ofFn y).take (j + 1) = List.ofFn y := by
        rw [List.take_of_length_le (by simp)]
      rw [htake] at hj
      dsimp only [P, modularAlgo_to_detBroadcast]
      change A.decode (A.step (dec (P.transcript y ⟨j, by omega⟩)) yLast) = _
      rw [hj, hdec_enc]
      rfl

/-- Compile a `RandModularAlgo G R Out` into a `RandOneWayBroadcast G N A.spaceBits R Out`. -/
def randModularAlgo_to_oneWayBroadcast {G R Out : Type*} [Fintype R] [Nonempty R]
    (A : RandModularAlgo G R Out) (N : ℕ) : RandOneWayBroadcast G N A.spaceBits R Out where
  dist := A.dist
  dist_prob := A.dist_prob
  proto := fun r => modularAlgo_to_detBroadcast (A.algo r) N A.spaceBits (A.numStates_le r)

/-- Exact correctness preservation under `randModularAlgo_to_oneWayBroadcast`. -/
theorem randModularAlgo_to_oneWayBroadcast_eval {G R Out : Type*} [Fintype R] [Nonempty R]
    (A : RandModularAlgo G R Out) (N : ℕ) (r : R) (y : Fin N → G) (yLast : G) :
    ((randModularAlgo_to_oneWayBroadcast A N).proto r).eval y yLast =
      (A.algo r).eval (List.ofFn y ++ [yLast]) :=
  modularAlgo_to_detBroadcast_eval (A.algo r) N A.spaceBits (A.numStates_le r) y yLast

/-- A function `g : G → Out` is invariant under coset shifts by subgroup `H : AddSubgroup G`. -/
def IsSubgroupInvariant {G Out : Type*} [AddCommGroup G] (H : AddSubgroup G) (g : G → Out) :
    Prop :=
  ∀ (x h : G), h ∈ H → g (x + h) = g x

/-- Equivalence of subgroup invariance with equality on the quotient `G ⧸ H`. -/
theorem isSubgroupInvariant_iff_quotient {G Out : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (g : G → Out) :
    IsSubgroupInvariant H g ↔
      ∀ x y : G, QuotientAddGroup.mk (s := H) x = QuotientAddGroup.mk (s := H) y →
        g x = g y := by
  constructor
  · intro hg x y hxy
    rw [QuotientAddGroup.eq] at hxy
    have hdiff : x + (-x + y) = y := by abel
    rw [← hdiff, hg x (-x + y) hxy]
  · intro hq x h hh
    apply (hq (x + h) x ?_)
    rw [QuotientAddGroup.eq]
    have heq : -(x + h) + x = -h := by abel
    rw [heq]
    exact H.neg_mem hh

/-- Finite-group linear sketch over an abelian group `G`: homomorphism `sketch : G →+ Γ` composed
with an arbitrary decoder `decode : Γ → Out`. -/
structure AbelianLinearSketch (G Γ Out : Type*) [AddCommGroup G] [AddCommGroup Γ] where
  -- Linear sketch map `G →+ Γ`.
  sketch : G →+ Γ
  -- Arbitrary decoder `Γ → Out`.
  decode : Γ → Out

/-- Evaluate an `AbelianLinearSketch` at `x : G`. -/
def AbelianLinearSketch.eval {G Γ Out : Type*} [AddCommGroup G] [AddCommGroup Γ]
    (L : AbelianLinearSketch G Γ Out) (x : G) : Out :=
  L.decode (L.sketch x)

/-- Every `AbelianLinearSketch G Γ Out` is invariant under its kernel `L.sketch.ker`. -/
theorem abelianLinearSketch_ker_invariant {G Γ Out : Type*} [AddCommGroup G] [AddCommGroup Γ]
    (L : AbelianLinearSketch G Γ Out) :
    IsSubgroupInvariant L.sketch.ker L.eval := by
  intro x h hh
  dsimp only [AbelianLinearSketch.eval]
  rw [map_add, (AddMonoidHom.mem_ker.mp hh), add_zero]

/-- Quotient size of kernel `G ⧸ L.sketch.ker` is at most `Nat.card Γ`. -/
theorem abelianLinearSketch_card_quotient_le {G Γ Out : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Γ] [Fintype Γ] (L : AbelianLinearSketch G Γ Out) :
    Nat.card (G ⧸ L.sketch.ker) ≤ Fintype.card Γ := by
  let φ := QuotientAddGroup.kerLift L.sketch
  have hinj : Function.Injective φ := QuotientAddGroup.kerLift_injective L.sketch
  have : Fintype (G ⧸ L.sketch.ker) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective φ hinj

/-- Every `H`-invariant function `g : G → Out` factors as an exact quotient linear sketch
`AbelianLinearSketch G (G ⧸ H) Out` (`[HLY19-E5]` explicit factoring). -/
def abelianLinearSketchOfSubgroup {G Out : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (g : G → Out) (hg : IsSubgroupInvariant H g) :
    AbelianLinearSketch G (G ⧸ H) Out where
  sketch := QuotientAddGroup.mk' H
  decode := Quotient.lift g fun x y hrel => by
    change QuotientAddGroup.leftRel H x y at hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    have heq : x + (-x + y) = y := by abel
    rw [← heq, hg x (-x + y) hrel]

/-- Exact evaluation agreement of `abelianLinearSketchOfSubgroup` with `g`. -/
theorem abelianLinearSketchOfSubgroup_eval {G Out : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (g : G → Out) (hg : IsSubgroupInvariant H g) (x : G) :
    (abelianLinearSketchOfSubgroup H g hg).eval x = g x := rfl

/-- Bridge a modular group linear sketch `AbelianLinearSketch (Fin n → ZMod p) Γ Out` into a
turnstile `TurnstileFourierSubgroupCore.LinearSketch n Γ Out` on `Fin n → ℤ`. -/
def toTurnstileLinearSketch {n p : ℕ} {Γ Out : Type} [AddCommGroup Γ]
    (L : AbelianLinearSketch (Fin n → ZMod p) Γ Out) :
    LinearSketch n Γ Out where
  sketch :=
    { toFun := fun x => L.sketch (fun i => (x i : ZMod p))
      map_zero' := by
        have h0 : (fun i : Fin n => ((0 : Fin n → ℤ) i : ZMod p)) = 0 := by
          funext i; simp
        rw [h0, L.sketch.map_zero]
      map_add' := fun x y => by
        have hcast : (fun i : Fin n => ((x + y) i : ZMod p)) =
            (fun i => (x i : ZMod p)) + (fun i => (y i : ZMod p)) := by
          funext i; simp
        rw [hcast, map_add] }
  decode := L.decode

/-- Exact evaluation preservation under `toTurnstileLinearSketch`. -/
@[simp] theorem toTurnstileLinearSketch_eval {n p : ℕ} {Γ Out : Type} [AddCommGroup Γ]
    (L : AbelianLinearSketch (Fin n → ZMod p) Γ Out) (x : Fin n → ℤ) :
    (toTurnstileLinearSketch L).eval x = L.eval (fun i => (x i : ZMod p)) := rfl

/-- A function `g : G → Out` has abelian linear complexity at most `r` if there is a subgroup
`H ≤ G` with quotient index `|G / H| ≤ r` under which `g` is invariant. -/
def HasLinearComplexity {G Out : Type*} [AddCommGroup G] (r : ℕ) (g : G → Out) : Prop :=
  ∃ H : AddSubgroup G, Nat.card (G ⧸ H) ≤ r ∧ IsSubgroupInvariant H g

/-- Finite hypothesis type of all `r`-linear-complexity functions `G → Out`. -/
def LinearHyp (G : Type*) [AddCommGroup G] (r : ℕ) (Out : Type*) : Type _ :=
  { g : G → Out // HasLinearComplexity r g }

-- `LinearHyp` inherits finiteness whenever `G` and `Out` are finite.
noncomputable instance instFiniteLinearHyp {G Out : Type*} [AddCommGroup G] [Finite G]
    [Finite Out] (r : ℕ) : Finite (LinearHyp G r Out) :=
  Subtype.finite

-- Canonical `Fintype` instance on `LinearHyp` for finite `G` and `Out`.
noncomputable instance instFintypeLinearHyp {G Out : Type*} [AddCommGroup G] [Fintype G]
    [Fintype Out] (r : ℕ) : Fintype (LinearHyp G r Out) :=
  Fintype.ofFinite _

/-- Constructive `Nonempty (LinearHyp G r Out)` whenever `1 ≤ r` and `Out` is nonempty, via
a constant function invariant under `⊤`. -/
theorem linearHyp_nonempty {G Out : Type*} [AddCommGroup G] [Fintype G] [Nonempty Out]
    {r : ℕ} (hr : 1 ≤ r) : Nonempty (LinearHyp G r Out) := by
  classical
  let c₀ : Out := Classical.arbitrary Out
  refine ⟨⟨fun _ => c₀, ⊤, ?_, fun _ _ _ => rfl⟩⟩
  have hsub : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
      QuotientAddGroup.eq.mpr trivial⟩
  have h1 : Nat.card (G ⧸ (⊤ : AddSubgroup G)) = 1 := by
    have : Unique (G ⧸ (⊤ : AddSubgroup G)) := ⟨⟨0⟩, fun a => Subsingleton.elim a 0⟩
    rw [Nat.card_unique]
  omega

/-- Over `𝔽₂^n`, every `AddSubgroup` is automatically a `ZMod 2`-submodule (`LinearSubspace n`). -/
def addSubgroupToLinearSubspace {n : ℕ} (H : AddSubgroup (Fin n → ZMod 2)) :
    LinearSubspace n where
  carrier := H
  zero_mem' := H.zero_mem
  add_mem' := H.add_mem
  smul_mem' c _ hv := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · rw [zero_smul]; exact H.zero_mem
    · rw [one_smul]; exact hv

/-- Quotient cardinality `|(Fin n → ZMod 2) ⧸ H|` equals `2 ^ subspaceCodim V` for
`V = addSubgroupToLinearSubspace H`. -/
theorem card_quotient_f2_eq_two_pow_codim {n : ℕ} (H : AddSubgroup (Fin n → ZMod 2)) :
    Nat.card ((Fin n → ZMod 2) ⧸ H) = 2 ^ subspaceCodim (addSubgroupToLinearSubspace H) := by
  let V := addSubgroupToLinearSubspace H
  have hcard_eq : Nat.card ((Fin n → ZMod 2) ⧸ H) = Nat.card ((Fin n → ZMod 2) ⧸ V) := rfl
  have hmod : Nat.card ((Fin n → ZMod 2) ⧸ V) =
      2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) := by
    have : Fintype ((Fin n → ZMod 2) ⧸ V) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  have hdim := Submodule.finrank_quotient_add_finrank V
  simp only [Module.finrank_fin_fun] at hdim
  have hcod : subspaceCodim V = Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) := by
    have hbase := subspaceDim_add_subspaceCodim V
    dsimp only [subspaceDim] at hbase
    omega
  rw [hcard_eq, hmod, hcod]

/-- Over `𝔽₂^n`, `HasLinearComplexity (2 ^ k) g` holds if and only if `g` is invariant under
some linear subspace `V` of codimension `subspaceCodim V ≤ k` (`k`-linear-junta equivalence). -/
theorem f2_subgroup_complexity_iff_linearSubspace_codim {n k : ℕ} {Out : Type*}
    (g : (Fin n → ZMod 2) → Out) :
    HasLinearComplexity (2 ^ k) g ↔
      ∃ V : LinearSubspace n, subspaceCodim V ≤ k ∧
        ∀ x h : Fin n → ZMod 2, h ∈ V → g (x + h) = g x := by
  constructor
  · rintro ⟨H, hcard, hinv⟩
    let V := addSubgroupToLinearSubspace H
    have hpow : 2 ^ subspaceCodim V ≤ 2 ^ k := by
      rwa [← card_quotient_f2_eq_two_pow_codim H]
    have hcod : subspaceCodim V ≤ k :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    exact ⟨V, hcod, fun x h hh => hinv x h hh⟩
  · rintro ⟨V, hcod, hinv⟩
    refine ⟨V.toAddSubgroup, ?_, fun x h hh => hinv x h hh⟩
    change Nat.card ((Fin n → ZMod 2) ⧸ V) ≤ 2 ^ k
    have hmod : Nat.card ((Fin n → ZMod 2) ⧸ V) =
        2 ^ Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) := by
      have : Fintype ((Fin n → ZMod 2) ⧸ V) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
    have hdim := Submodule.finrank_quotient_add_finrank V
    simp only [Module.finrank_fin_fun] at hdim
    have hbase := subspaceDim_add_subspaceCodim V
    dsimp only [subspaceDim] at hbase
    have hcod_eq : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) = subspaceCodim V := by omega
    rw [hmod, hcod_eq]
    exact Nat.pow_le_pow_right (by norm_num) hcod

/-- Explicit `k`-linear-junta factoring over `𝔽₂^n`: any `V`-invariant function `g` with
`subspaceCodim V = k` factors through `k` explicit `ZMod 2` linear functionals and an arbitrary
decoder `(Fin k → ZMod 2) → Out`. -/
theorem f2_linearSubspace_factors_through_linear_forms {n : ℕ} {Out : Type*}
    (V : LinearSubspace n) (g : (Fin n → ZMod 2) → Out)
    (hg : ∀ x h : Fin n → ZMod 2, h ∈ V → g (x + h) = g x) :
    ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
      (dec : (Fin (subspaceCodim V) → ZMod 2) → Out),
      ∀ x : Fin n → ZMod 2, g x = dec (fun j => ℓ j x) := by
  classical
  let k := subspaceCodim V
  have hdim_orth : subspaceDim (orthComp V) = k := subspaceDim_orthComp V
  let e : (Fin k → ZMod 2) ≃ₗ[ZMod 2] orthComp V :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim_orth)).trans
      (subspaceLinearEquiv (orthComp V))
  let w : Fin k → (Fin n → ZMod 2) := fun j => (e (Pi.single j 1)).1
  let ℓ : Fin k → ((Fin n → ZMod 2) →+ ZMod 2) := fun j =>
    { toFun := fun x => dotProduct x (w j)
      map_zero' := by simp
      map_add' := fun x y => by simp [add_dotProduct] }
  let Lmap : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun x j => ℓ j x
      map_add' := fun x y => by funext j; exact (ℓ j).map_add x y
      map_smul' := fun c x => by
        funext j
        simp [ℓ, smul_dotProduct, smul_eq_mul] }
  have hker : ∀ x : Fin n → ZMod 2, Lmap x = 0 → x ∈ V := by
    intro x hx
    have hmem_orth : x ∈ orthComp (orthComp V) := by
      intro u hu
      let y : Fin k → ZMod 2 := e.symm ⟨u, hu⟩
      have hu_eq : u = ∑ j : Fin k, y j • w j := by
        have hy : e y = ⟨u, hu⟩ := e.apply_symm_apply ⟨u, hu⟩
        have hy_decomp : y = ∑ j : Fin k, y j • Pi.single j (1 : ZMod 2) := by
          funext r
          simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
        have he_sum : e y = ∑ j : Fin k, y j • e (Pi.single j 1) := by
          conv_lhs => rw [hy_decomp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
        have hval := congrArg Subtype.val (hy.symm.trans he_sum)
        simpa [w] using hval
      rw [hu_eq, dotProduct_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hj : dotProduct x (w j) = 0 := congrFun hx j
      rw [hj, mul_zero]
    simpa [HHLAffineSubspaceFourierCore.orthComp_orthComp V] using hmem_orth
  have hrange : LinearMap.range Lmap = ⊤ := by
    have hker_le : LinearMap.ker Lmap ≤ V := fun x hx => hker x hx
    have hrank_add := LinearMap.finrank_range_add_finrank_ker Lmap
    have hfin_dom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := Module.finrank_fin_fun _
    have hfin_cod : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := Module.finrank_fin_fun _
    have hker_le_dim : Module.finrank (ZMod 2) (LinearMap.ker Lmap) ≤ subspaceDim V :=
      Submodule.finrank_mono hker_le
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range Lmap) ≤ k := by
      simpa [hfin_cod] using Submodule.finrank_le (LinearMap.range Lmap)
    have hbase := subspaceDim_add_subspaceCodim V
    rw [hfin_dom] at hrank_add
    dsimp only [k, subspaceDim] at hrank_add hker_le_dim hrange_le hbase hfin_cod ⊢
    have hle : subspaceCodim V ≤ Module.finrank (ZMod 2) (LinearMap.range Lmap) := by
      have h1 : n - Module.finrank (ZMod 2) V ≤
          n - Module.finrank (ZMod 2) (LinearMap.ker Lmap) :=
        Nat.sub_le_sub_left hker_le_dim n
      have h2 : Module.finrank (ZMod 2) (LinearMap.range Lmap) =
          n - Module.finrank (ZMod 2) (LinearMap.ker Lmap) := Nat.eq_sub_of_add_eq hrank_add
      have h3 : subspaceCodim V = n - Module.finrank (ZMod 2) V := Nat.eq_sub_of_add_eq' hbase
      rw [h2, h3]
      exact h1
    have hfull : Module.finrank (ZMod 2) (LinearMap.range Lmap) =
        Module.finrank (ZMod 2) (Fin (subspaceCodim V) → ZMod 2) := by
      rw [hfin_cod]
      exact le_antisymm hrange_le hle
    exact Submodule.eq_top_of_finrank_eq hfull
  have hsurj : Function.Surjective Lmap := LinearMap.range_eq_top.mp hrange
  let s : (Fin k → ZMod 2) → (Fin n → ZMod 2) := fun z => Classical.choose (hsurj z)
  have hs : ∀ z, Lmap (s z) = z := fun z => Classical.choose_spec (hsurj z)
  refine ⟨ℓ, fun z => g (s z), fun x => ?_⟩
  have hdiff : x - s (Lmap x) ∈ V := by
    apply hker
    rw [map_sub, hs, sub_self]
  have hsum : s (Lmap x) + (x - s (Lmap x)) = x := by abel
  calc
    g x = g (s (Lmap x) + (x - s (Lmap x))) := by rw [hsum]
    _ = g (s (Lmap x)) := hg _ _ hdiff

end ProtocolsAndComplexity

/-! ## Section 2: Causal Fiber Decomposition & Transcript Averaging (`§3.1`) -/

section TranscriptAveraging

/-- Prefix fiber set of player `i` at transcript `π`: inputs `y_i ∈ G` producing message `π i`
under prefix slice `transcriptPrefixSlice π i`. -/
def fiberSlice {G Out : Type*} [Fintype G] {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (π : Fin N → Fin (2 ^ c)) (i : Fin N) : Finset G :=
  Finset.univ.filter fun g => P.msg i g (transcriptPrefixSlice π i) = π i

/-- Product fiber box `∏ i, fiberSlice P π i` of inputs `y : Fin N → G` inducing `π`. -/
def fiberBox {G Out : Type*} [Fintype G] [DecidableEq G] {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (π : Fin N → Fin (2 ^ c)) : Finset (Fin N → G) :=
  Fintype.piFinset (fiberSlice P π)

/-- `y ∈ fiberBox P π` iff `P.transcript y = π`. -/
theorem mem_fiberBox_iff {G Out : Type*} [Fintype G] [DecidableEq G] {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (π : Fin N → Fin (2 ^ c)) (y : Fin N → G) :
    y ∈ fiberBox P π ↔ P.transcript y = π := by
  simp [fiberBox, fiberSlice, Fintype.mem_piFinset, transcript_eq_iff_forall_msg]

/-- Exact cardinality of `fiberBox P π` equals `∏ i, (fiberSlice P π i).card`. -/
theorem card_fiberBox {G Out : Type*} [Fintype G] [DecidableEq G] {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (π : Fin N → Fin (2 ^ c)) :
    (fiberBox P π).card = ∏ i : Fin N, (fiberSlice P π i).card :=
  Fintype.card_piFinset (fiberSlice P π)

/-- Total sum of `score` over `Fin N → G` splits disjointly across transcript fibers `fiberBox P π`. -/
theorem sum_eq_sum_fiberBox {G Out : Type*} [Fintype G] [DecidableEq G] {N c : ℕ}
    (P : OneWayDetBroadcast G N c Out) (score : (Fin N → G) → ℝ) :
    ∑ π : Fin N → Fin (2 ^ c), ∑ y ∈ fiberBox P π, score y = ∑ y : Fin N → G, score y := by
  have hrew : ∀ π : Fin N → Fin (2 ^ c),
      ∑ y ∈ fiberBox P π, score y =
        ∑ y : Fin N → G, (if P.transcript y = π then score y else 0) := by
    intro π
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [mem_fiberBox_iff]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.sum_ite_eq']

/-- **Transcript Averaging Lemma (`Lemma 9 / Eq. (i)-(ii)`):**
Given a probability distribution `a` over `ι` (`|ι| = 2^(c*N)`) and bounded conditional scores
`b : ι → ℝ` (`0 ≤ b π ≤ 1`) with average `∑ π, a π * b π ≥ q`, setting `δ = (1/2)^N` gives
some `π₀ : ι` satisfying both `(1/2)^((c+1)*N) ≤ a π₀` and `q - (1/2)^N ≤ b π₀`. -/
theorem transcript_averaging_good_heavy {ι : Type*} [Fintype ι] [Nonempty ι]
    {c N : ℕ} (hcard : Fintype.card ι = 2 ^ (c * N)) (a b : ι → ℝ)
    (ha_nn : ∀ π, 0 ≤ a π) (ha_sum : ∑ π : ι, a π = 1)
    (hb_bd : ∀ π, 0 ≤ b π ∧ b π ≤ 1)
    (q : ℝ) (havg : q ≤ ∑ π : ι, a π * b π) :
    ∃ π₀ : ι, (1 / 2 : ℝ) ^ ((c + 1) * N) ≤ a π₀ ∧ q - (1 / 2 : ℝ) ^ N ≤ b π₀ := by
  classical
  let δ : ℝ := (1 / 2 : ℝ) ^ N
  let thresh : ℝ := (1 / 2 : ℝ) ^ ((c + 1) * N)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_one : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hthresh_eq : thresh = δ / ((2 ^ (c * N) : ℕ) : ℝ) := by
    dsimp only [thresh, δ]
    have hmul : (c + 1) * N = N + c * N := by ring
    calc
      (1 / 2 : ℝ) ^ ((c + 1) * N)
          = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (c * N) := by rw [hmul, pow_add]
      _ = (1 / 2 : ℝ) ^ N / (2 : ℝ) ^ (c * N) := by
          simp only [one_div, one_mul, inv_pow, div_eq_mul_inv]
      _ = (1 / 2 : ℝ) ^ N / ((2 ^ (c * N) : ℕ) : ℝ) := by
          push_cast; rfl
  by_cases hq_le : q ≤ δ
  · obtain ⟨π₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) a Finset.univ_nonempty
    have ha_ge : thresh ≤ a π₀ := by
      have hsum_le : ∑ _π : ι, a π₀ ≥ ∑ π : ι, a π :=
        Finset.sum_le_sum fun π _ => hmax π (Finset.mem_univ π)
      rw [ha_sum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum_le
      have hcard_pos : (0 : ℝ) < (2 ^ (c * N) : ℕ) := by positivity
      have ha1 : ((2 ^ (c * N) : ℕ) : ℝ)⁻¹ ≤ a π₀ := by
        rw [inv_le_iff_one_le_mul₀' hcard_pos]
        linarith
      have hth : thresh ≤ ((2 ^ (c * N) : ℕ) : ℝ)⁻¹ := by
        rw [hthresh_eq, div_le_iff₀ hcard_pos, inv_mul_cancel₀ hcard_pos.ne']
        exact hδ_le_one
      exact hth.trans ha1
    exact ⟨π₀, ha_ge, by linarith [(hb_bd π₀).1]⟩
  · have hq_gt : δ < q := lt_of_not_ge hq_le
    by_contra hnone
    push Not at hnone
    let heavy : Finset ι := Finset.univ.filter fun π => thresh ≤ a π
    let light : Finset ι := Finset.univ.filter fun π => a π < thresh
    have hsplit : ∑ π : ι, a π * b π =
        (∑ π ∈ light, a π * b π) + ∑ π ∈ heavy, a π * b π := by
      have hdisj : Disjoint light heavy := by
        rw [Finset.disjoint_left]
        intro π h1 h2
        simp only [light, heavy, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        linarith
      have hunion : light ∪ heavy = Finset.univ := by
        ext π
        simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => lt_or_ge (a π) thresh⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hlight_le : ∑ π ∈ light, a π * b π ≤ δ := by
      have h1 : ∑ π ∈ light, a π * b π ≤ ∑ _π ∈ light, thresh := by
        refine Finset.sum_le_sum fun π hπ => ?_
        have hlt : a π < thresh := (Finset.mem_filter.mp hπ).2
        calc
          a π * b π ≤ a π * 1 := mul_le_mul_of_nonneg_left (hb_bd π).2 (ha_nn π)
          _ = a π := mul_one _
          _ ≤ thresh := hlt.le
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (light.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast Finset.card_le_univ light
      have hcard_prod : (Fintype.card ι : ℝ) * thresh = δ := by
        rw [hcard, hthresh_eq]
        have hpos : ((2 ^ (c * N) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      have hth_nn : 0 ≤ thresh := by dsimp only [thresh]; positivity
      have h2 := mul_le_mul_of_nonneg_right hcard_le hth_nn
      linarith
    have hheavy_sum_le : ∑ π ∈ heavy, a π ≤ 1 := by
      calc
        ∑ π ∈ heavy, a π ≤ ∑ π : ι, a π :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun π _ _ => ha_nn π
        _ = 1 := ha_sum
    by_cases hhe : heavy.Nonempty
    · have hlt_heavy : ∑ π ∈ heavy, a π * b π < ∑ π ∈ heavy, a π * (q - δ) := by
        refine Finset.sum_lt_sum ?_ ?_
        · intro π hπ
          have hth : thresh ≤ a π := (Finset.mem_filter.mp hπ).2
          have hb_lt : b π < q - δ := hnone π hth
          exact mul_le_mul_of_nonneg_left hb_lt.le (ha_nn π)
        · obtain ⟨p1, hp1⟩ := hhe
          refine ⟨p1, hp1, ?_⟩
          have hth : thresh ≤ a p1 := (Finset.mem_filter.mp hp1).2
          have hpos_a : 0 < a p1 := lt_of_lt_of_le (by dsimp only [thresh]; positivity) hth
          exact mul_lt_mul_of_pos_left (hnone p1 hth) hpos_a
      have hmul_eq : ∑ π ∈ heavy, a π * (q - δ) = (∑ π ∈ heavy, a π) * (q - δ) := by
        rw [← Finset.sum_mul]
      have hbound : (∑ π ∈ heavy, a π) * (q - δ) ≤ q - δ := by
        nlinarith [hheavy_sum_le, hq_gt]
      rw [hmul_eq] at hlt_heavy
      linarith [hsplit, hlight_le, hlt_heavy, hbound, havg]
    · have hlight_univ : light = Finset.univ := by
        ext π
        simp only [light, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra hnot
        have hge : thresh ≤ a π := not_lt.mp hnot
        exact hhe ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
      have hsum_light : ∑ π ∈ light, a π = 1 := by rw [hlight_univ, ha_sum]
      have h1_lt : 1 < δ := by
        calc
          1 = ∑ π ∈ light, a π := hsum_light.symm
          _ < ∑ _π ∈ light, thresh := by
              refine Finset.sum_lt_sum ?_ ?_
              · intro π hπ; exact (Finset.mem_filter.mp hπ).2.le
              · obtain ⟨π₀⟩ := ‹Nonempty ι›
                have hπ₀ : π₀ ∈ light := by rw [hlight_univ]; exact Finset.mem_univ _
                exact ⟨π₀, hπ₀, (Finset.mem_filter.mp hπ₀).2⟩
          _ = δ := by
              rw [Finset.sum_const, hlight_univ, Finset.card_univ, hcard, hthresh_eq, nsmul_eq_mul]
              have hpos : ((2 ^ (c * N) : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hpos]
      linarith [h1_lt, hδ_le_one]

/-- **AM–GM Heavy Coordinate Filtering (`Eq. (a)` -> `|B| ≥ N / 2`):**
If `0 ≤ α i ≤ 1` for `i : Fin N` and `∏ i, α i ≥ 2^{-(c+1) N}`, then the heavy subset
`B := { i : Fin N | 2^{-2(c+1)} ≤ α i }` satisfies `N ≤ 2 * B.card`. -/
theorem heavy_set_card_ge_half {N c : ℕ} (α : Fin N → ℝ)
    (hbd : ∀ i, 0 ≤ α i ∧ α i ≤ 1)
    (hprod : (1 / 2 : ℝ) ^ ((c + 1) * N) ≤ ∏ i : Fin N, α i) :
    let B := Finset.univ.filter fun i : Fin N => (1 / 2 : ℝ) ^ (2 * (c + 1)) ≤ α i
    N ≤ 2 * B.card := by
  intro B
  by_contra hlt
  have hnot_B_ge : N + 1 ≤ 2 * (Finset.univ \ B).card := by
    have hcompl : B.card + (Finset.univ \ B).card = N := by
      have h := Finset.card_sdiff_add_card_inter Finset.univ B
      rw [Finset.univ_inter] at h
      simpa [Finset.card_univ, Fintype.card_fin, add_comm] using h
    omega
  have hcomp_ne : (Finset.univ \ B).Nonempty := Finset.card_pos.mp (by omega)
  have hlt_light : ∀ i ∈ Finset.univ \ B, α i < (1 / 2 : ℝ) ^ (2 * (c + 1)) := by
    intro i hi
    have hnot : i ∉ B := (Finset.mem_sdiff.mp hi).2
    by_contra hge
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
  have hprod_split : ∏ i : Fin N, α i =
      (∏ i ∈ Finset.univ \ B, α i) * ∏ i ∈ B, α i :=
    (Finset.prod_sdiff (Finset.subset_univ B)).symm
  have hB_le1 : ∏ i ∈ B, α i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hbd i).1) (fun i _ => (hbd i).2)
  have hlight_lt : ∏ i ∈ Finset.univ \ B, α i <
      ∏ _i ∈ Finset.univ \ B, (1 / 2 : ℝ) ^ (2 * (c + 1)) := by
    obtain ⟨i₀, hi₀⟩ := hcomp_ne
    rw [← Finset.mul_prod_erase (Finset.univ \ B) α hi₀,
      ← Finset.mul_prod_erase (Finset.univ \ B) (fun _ => (1 / 2 : ℝ) ^ (2 * (c + 1))) hi₀]
    have hrest_le : ∏ i ∈ (Finset.univ \ B).erase i₀, α i ≤
        ∏ _i ∈ (Finset.univ \ B).erase i₀, (1 / 2 : ℝ) ^ (2 * (c + 1)) :=
      Finset.prod_le_prod₀ (fun i hi => (hbd i).1)
        (fun i hi => (hlt_light i (Finset.mem_of_mem_erase hi)).le)
    have hrest_nn : 0 ≤ ∏ i ∈ (Finset.univ \ B).erase i₀, α i :=
      Finset.prod_nonneg fun i _ => (hbd i).1
    have hi₀_lt : α i₀ < (1 / 2 : ℝ) ^ (2 * (c + 1)) := hlt_light i₀ hi₀
    have hpos_const : 0 < ∏ _i ∈ (Finset.univ \ B).erase i₀, (1 / 2 : ℝ) ^ (2 * (c + 1)) := by
      positivity
    calc
      α i₀ * ∏ i ∈ (Finset.univ \ B).erase i₀, α i
          ≤ α i₀ * ∏ _i ∈ (Finset.univ \ B).erase i₀, (1 / 2 : ℝ) ^ (2 * (c + 1)) :=
            mul_le_mul_of_nonneg_left hrest_le (hbd i₀).1
      _ < (1 / 2 : ℝ) ^ (2 * (c + 1)) *
            ∏ _i ∈ (Finset.univ \ B).erase i₀, (1 / 2 : ℝ) ^ (2 * (c + 1)) :=
            mul_lt_mul_of_pos_right hi₀_lt hpos_const
  have hlight_eq : ∏ _i ∈ Finset.univ \ B, (1 / 2 : ℝ) ^ (2 * (c + 1)) =
      (1 / 2 : ℝ) ^ (2 * (c + 1) * (Finset.univ \ B).card) := by
    rw [Finset.prod_const, ← pow_mul]
  have hpow_le : (1 / 2 : ℝ) ^ (2 * (c + 1) * (Finset.univ \ B).card) ≤
      (1 / 2 : ℝ) ^ ((c + 1) * N) := by
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    nlinarith
  have hprod_lt : ∏ i : Fin N, α i < (1 / 2 : ℝ) ^ ((c + 1) * N) := by
    calc
      ∏ i : Fin N, α i
          = (∏ i ∈ Finset.univ \ B, α i) * ∏ i ∈ B, α i := hprod_split
      _ ≤ (∏ i ∈ Finset.univ \ B, α i) * 1 :=
          mul_le_mul_of_nonneg_left hB_le1 (Finset.prod_nonneg fun i _ => (hbd i).1)
      _ = ∏ i ∈ Finset.univ \ B, α i := mul_one _
      _ < (1 / 2 : ℝ) ^ (2 * (c + 1) * (Finset.univ \ B).card) := by rwa [← hlight_eq]
      _ ≤ (1 / 2 : ℝ) ^ ((c + 1) * N) := hpow_le
  linarith

end TranscriptAveraging

/-! ## Section 3: Chang Subgroup Extraction & Coset Majority Derandomization (`[HLY19-E1]`, `[HLY19-E3]`) -/

section ChangSubgroupExtraction

/-- Exact rational bound `Real.log 2 ≤ 3 / 4`. -/
theorem real_log_two_le_three_fourths : Real.log 2 ≤ 3 / 4 := by
  linarith [Real.log_two_lt_d9]

/-- Given `N` nonempty subsets `A_i ⊆ G`, a nonempty heavy index set `B` where each `A_i` has
density `|A_i| / |G| ≥ 2^{-2(c+1)}`, and any dissociated character set `Γ₀` inside
`S := { γ | |B| / 2 ≤ ∑ i ∈ B, ‖φ̂_{A_i}(γ)‖² }`, we have `|Γ₀| ≤ 12 * (c + 1)`. -/
theorem heavy_chang_dissociated_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {N c : ℕ} (A : Fin N → Finset G) (hA : ∀ i, (A i).Nonempty)
    (B : Finset (Fin N)) (hB : B.Nonempty)
    (hheavy : ∀ i ∈ B, (1 / 2 : ℝ) ^ (2 * (c + 1)) ≤ (A i).card / (Fintype.card G : ℝ))
    (Γ₀ : Finset (AddChar G Circle)) (hΓ₀_diss : IsDissociated Γ₀)
    (hΓ₀_sub : ∀ γ ∈ Γ₀,
      (B.card : ℝ) / 2 ≤
        ∑ i ∈ B, ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2) :
    Γ₀.card ≤ 12 * (c + 1) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lb : (Γ₀.card : ℝ) * ((B.card : ℝ) / 2) ≤
      ∑ i ∈ B, ∑ γ ∈ Γ₀,
        ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 := by
    calc
      (Γ₀.card : ℝ) * ((B.card : ℝ) / 2)
          = ∑ _γ ∈ Γ₀, ((B.card : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ Γ₀, ∑ i ∈ B,
            ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 :=
          Finset.sum_le_sum fun γ hγ => hΓ₀_sub γ hγ
      _ = ∑ i ∈ B, ∑ γ ∈ Γ₀,
            ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 :=
          Finset.sum_comm
  have hlog2 : Real.log 2 ≤ 3 / 4 := real_log_two_le_three_fourths
  have hterm_ub : ∀ i ∈ B,
      ∑ γ ∈ Γ₀, ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 ≤
        6 * ((c + 1 : ℕ) : ℝ) := by
    intro i hi
    have hchang := abelian_chang_lemma (A i) (hA i) Γ₀ hΓ₀_diss
    have hAi_pos : (0 : ℝ) < ((A i).card : ℝ) := Nat.cast_pos.mpr (hA i).card_pos
    have hdens := hheavy i hi
    have hratio_le : (Fintype.card G : ℝ) / ((A i).card : ℝ) ≤ (2 : ℝ) ^ (2 * (c + 1)) := by
      have h1 : (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (2 * (c + 1)) ≤ ((A i).card : ℝ) := by
        rwa [le_div_iff₀ hGpos, mul_comm] at hdens
      rw [div_le_iff₀ hAi_pos]
      have hpow_mul : (2 : ℝ) ^ (2 * (c + 1)) * (1 / 2 : ℝ) ^ (2 * (c + 1)) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (Fintype.card G : ℝ)
            = (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (2 * (c + 1)) * (2 : ℝ) ^ (2 * (c + 1)) := by
              rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (2 * (c + 1))), hpow_mul, mul_one]
        _ ≤ ((A i).card : ℝ) * (2 : ℝ) ^ (2 * (c + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (2 * (c + 1)) * ((A i).card : ℝ) := by ring
    have hlog_le : Real.log ((Fintype.card G : ℝ) / ((A i).card : ℝ)) ≤
        (2 * ((c + 1 : ℕ) : ℝ)) * Real.log 2 := by
      have hl := Real.log_le_log (div_pos hGpos hAi_pos) hratio_le
      rw [Real.log_pow] at hl
      push_cast at hl ⊢
      exact hl
    have hl2 : 4 * Real.log ((Fintype.card G : ℝ) / ((A i).card : ℝ)) ≤
        6 * ((c + 1 : ℕ) : ℝ) := by
      nlinarith [hlog_le, hlog2]
    exact hchang.trans hl2
  have hsum_ub : ∑ i ∈ B, ∑ γ ∈ Γ₀,
      ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 ≤
      (B.card : ℝ) * (6 * ((c + 1 : ℕ) : ℝ)) := by
    calc
      ∑ i ∈ B, ∑ γ ∈ Γ₀, ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2
          ≤ ∑ _i ∈ B, (6 * ((c + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm_ub
      _ = (B.card : ℝ) * (6 * ((c + 1 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcombined : (Γ₀.card : ℝ) * ((B.card : ℝ) / 2) ≤
      (B.card : ℝ) * (6 * ((c + 1 : ℕ) : ℝ)) := hsum_lb.trans hsum_ub
  have hreal_le : (Γ₀.card : ℝ) ≤ (12 * (c + 1) : ℕ) := by
    push_cast
    push_cast at hcombined
    have h2 : (Γ₀.card : ℝ) * (B.card : ℝ) ≤ (B.card : ℝ) * (12 * ((c : ℝ) + 1)) := by linarith
    have hdiff : 0 ≤ (B.card : ℝ) * (12 * ((c : ℝ) + 1) - (Γ₀.card : ℝ)) := by
      rw [mul_sub]
      linarith
    exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right hdiff hBpos)
  exact_mod_cast hreal_le

/-- **Coset Majority Derandomization (`[HLY19-E5]`):**
For any subgroup `H : AddSubgroup G`, any distribution `D : G → ℝ`, any `H`-invariant `[0, 1]`-
valued function `w : G → ℝ`, and any Boolean target `f : G → Bool`, rounding by coset majority
weight `g x := decide (D_0(mk x) ≤ D_1(mk x))` yields an `H`-invariant Boolean function whose
agreement with `f` under `D` is at least the relaxed expectation
`∑ x, D x * (if f x = true then w x else 1 - w x)`. -/
theorem coset_majority_derandomize {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (D : G → ℝ) (hD : IsProbDist D)
    (w : G → ℝ) (hw_inv : IsSubgroupInvariant H w) (hw_bd : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (f : G → Bool) :
    ∃ g : G → Bool, IsSubgroupInvariant H g ∧
      ∑ x : G, D x * (if f x = true then w x else 1 - w x) ≤
        ∑ x : G, D x * (if g x = f x then (1 : ℝ) else 0) := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  let q := QuotientAddGroup.mk (s := H)
  let D1 : (G ⧸ H) → ℝ := fun C =>
    ∑ x : G, if q x = C ∧ f x = true then D x else 0
  let D0 : (G ⧸ H) → ℝ := fun C =>
    ∑ x : G, if q x = C ∧ f x = false then D x else 0
  let gBar : (G ⧸ H) → Bool := fun C => decide (D0 C ≤ D1 C)
  let g : G → Bool := fun x => gBar (q x)
  have hg_inv : IsSubgroupInvariant H g := by
    rw [isSubgroupInvariant_iff_quotient]
    intro x y hxy
    dsimp only [g, q]
    rw [hxy]
  let wBar : (G ⧸ H) → ℝ := Quotient.lift w fun x y hrel => by
    change QuotientAddGroup.leftRel H x y at hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    have heq : x + (-x + y) = y := by abel
    rw [← heq, hw_inv x (-x + y) hrel]
  have hwBar_bd : ∀ C : G ⧸ H, 0 ≤ wBar C ∧ wBar C ≤ 1 := by
    intro C
    refine QuotientAddGroup.induction_on C fun x => hw_bd x
  have hLHS : ∑ x : G, D x * (if f x = true then w x else 1 - w x) =
      ∑ C : G ⧸ H, (D1 C * wBar C + D0 C * (1 - wBar C)) := by
    have hsplit : ∀ x : G,
        D x * (if f x = true then w x else 1 - w x) =
          ∑ C : G ⧸ H,
            ((if q x = C ∧ f x = true then D x else 0) * wBar C +
             (if q x = C ∧ f x = false then D x else 0) * (1 - wBar C)) := by
      intro x
      have hite : ∀ C : G ⧸ H,
          ((if q x = C ∧ f x = true then D x else 0) * wBar C +
           (if q x = C ∧ f x = false then D x else 0) * (1 - wBar C)) =
          if q x = C then D x * (if f x = true then w x else 1 - w x) else 0 := by
        intro C
        by_cases hC : q x = C
        · subst hC
          have hw_eq : wBar (q x) = w x := rfl
          cases hf : f x <;> simp [hw_eq, hf]
        · simp [hC]
      simp_rw [hite]
      simp only [eq_comm (a := q x), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hRHS : ∑ x : G, D x * (if g x = f x then (1 : ℝ) else 0) =
      ∑ C : G ⧸ H, (if gBar C = true then D1 C else D0 C) := by
    have hsplit : ∀ x : G,
        D x * (if g x = f x then (1 : ℝ) else 0) =
          ∑ C : G ⧸ H,
            if gBar C = true then (if q x = C ∧ f x = true then D x else 0)
            else (if q x = C ∧ f x = false then D x else 0) := by
      intro x
      have hite : ∀ C : G ⧸ H,
          (if gBar C = true then (if q x = C ∧ f x = true then D x else 0)
           else (if q x = C ∧ f x = false then D x else 0)) =
          if q x = C then D x * (if g x = f x then (1 : ℝ) else 0) else 0 := by
        intro C
        by_cases hC : q x = C
        · subst hC
          cases hgC : gBar (q x) <;> cases hf : f x <;> simp [g, hgC, hf]
        · by_cases hgC : gBar C = true <;> simp [hC, hgC]
      simp_rw [hite]
      simp only [eq_comm (a := q x), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hgC : gBar C = true <;> simp [hgC, D1, D0]
  refine ⟨g, hg_inv, ?_⟩
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun C _ => ?_
  have hD1_nn : 0 ≤ D1 C := Finset.sum_nonneg fun x _ => by
    split_ifs <;> [exact hD.1 x; exact le_rfl]
  have hD0_nn : 0 ≤ D0 C := Finset.sum_nonneg fun x _ => by
    split_ifs <;> [exact hD.1 x; exact le_rfl]
  rcases hwBar_bd C with ⟨hw0, hw1⟩
  by_cases hc : D0 C ≤ D1 C
  · have hgC : gBar C = true := by simp [gBar, hc]
    rw [ite_eq_left_iff.mpr fun h => absurd hgC h]
    nlinarith
  · have hgC : gBar C = false := by simp [gBar, hc]
    rw [ite_eq_right_iff.mpr fun h => absurd h (by simp [hgC])]
    nlinarith

/-- Helper arithmetic bound: whenever `Fintype.card G ≤ 2 ^ (N / 10)`, we have
`(1 / 2 : ℝ) ^ N + (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) ≤ 2 * (1 / 2 : ℝ) ^ (N / 8)`. -/
theorem abelian_error_decay_combine {G : Type*} [Fintype G] {N : ℕ}
    (hN : 10 * Nat.clog 2 (Fintype.card G) ≤ N) :
    (1 / 2 : ℝ) ^ N + (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) ≤
      2 * (1 / 2 : ℝ) ^ (N / 8) := by
  have hG_le : Fintype.card G ≤ 2 ^ (N / 10) := by
    have hclog : Fintype.card G ≤ 2 ^ Nat.clog 2 (Fintype.card G) :=
      Nat.le_pow_clog (by norm_num) (Fintype.card G)
    have hdiv : Nat.clog 2 (Fintype.card G) ≤ N / 10 := by omega
    exact hclog.trans (Nat.pow_le_pow_right (by norm_num) hdiv)
  have h1 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (N / 8) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) ≤ (1 / 2 : ℝ) ^ (N / 8) := by
    have hGr : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (N / 10) := by exact_mod_cast hG_le
    have hmul : (2 : ℝ) ^ (N / 10) * (1 / 2 : ℝ) ^ (N / 4) =
        (1 / 2 : ℝ) ^ (N / 4 - N / 10) := by
      have hle : N / 10 ≤ N / 4 := by omega
      have hsplit : N / 4 = N / 10 + (N / 4 - N / 10) := by omega
      conv_lhs => rw [hsplit, pow_add, ← mul_assoc]
      have hpow1 : (2 : ℝ) ^ (N / 10) * (1 / 2 : ℝ) ^ (N / 10) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [hpow1, one_mul]
    have hsub_ge : N / 8 ≤ N / 4 - N / 10 := by omega
    have hpow_sub : (1 / 2 : ℝ) ^ (N / 4 - N / 10) ≤ (1 / 2 : ℝ) ^ (N / 8) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub_ge
    calc
      (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)
          ≤ (2 : ℝ) ^ (N / 10) * (1 / 2 : ℝ) ^ (N / 4) :=
            mul_le_mul_of_nonneg_right hGr (by positivity)
      _ = (1 / 2 : ℝ) ^ (N / 4 - N / 10) := hmul
      _ ≤ (1 / 2 : ℝ) ^ (N / 8) := hpow_sub
  linarith

/-- **Distributional Abelian Exact Extraction (`Theorem 17`, distributional half):**
Given a finite abelian group `G` of exponent `m ≥ 1`, `N ≥ 10 * Nat.clog 2 |G|`, a deterministic
one-way broadcast protocol `P : OneWayDetBroadcast G N c Bool`, target `f : G → Bool`, and
distribution `D : G → ℝ` on which `P.evalSum y x` agrees with `f x` with probability `≥ q`
under uniform `y : Fin N → G`, there exists an `H`-invariant `g : LinearHyp G (m ^ (12 * (c + 1))) Bool`
achieving agreement `≥ q - 2 * 2^{-(N/8)}` under `D`. -/
theorem distributional_abelian_exact_extraction {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {m N c : ℕ} (hm_pos : 1 ≤ m) (hm_exp : ∀ x : G, m • x = 0)
    (hN_pos : 0 < N) (hN : 10 * Nat.clog 2 (Fintype.card G) ≤ N)
    (P : OneWayDetBroadcast G N c Bool) (f : G → Bool) (q : ℝ)
    (D : G → ℝ) (hD : IsProbDist D)
    (havg : q ≤ ∑ x : G, D x *
      (((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G,
        if P.evalSum y x = f x then (1 : ℝ) else 0)) :
    ∃ g : LinearHyp G (m ^ (12 * (c + 1))) Bool,
      q - 2 * (1 / 2 : ℝ) ^ (N / 8) ≤
        ∑ x : G, D x * (if g.1 x = f x then (1 : ℝ) else 0) := by
  classical
  have hGN_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ N :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) N
  let scoreY : (Fin N → G) → ℝ := fun y =>
    ∑ x : G, D x * (if P.evalSum y x = f x then (1 : ℝ) else 0)
  have hscore_sum : q ≤ ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, scoreY y := by
    have hswap : (∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G,
          if P.evalSum y x = f x then (1 : ℝ) else 0)) =
        ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, scoreY y := by
      simp_rw [mul_left_comm (D _), ← Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [scoreY]
      rw [← Finset.mul_sum]
    exact havg.trans_eq hswap
  let a : (Fin N → Fin (2 ^ c)) → ℝ := fun π =>
    ((Fintype.card G : ℝ) ^ N)⁻¹ * ((fiberBox P π).card : ℝ)
  let b : (Fin N → Fin (2 ^ c)) → ℝ := fun π =>
    if hne : (fiberBox P π).Nonempty then
      ((fiberBox P π).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y
    else 0
  have ha_nn : ∀ π, 0 ≤ a π := fun π => by dsimp only [a]; positivity
  have ha_sum : ∑ π : Fin N → Fin (2 ^ c), a π = 1 := by
    have hcnt := sum_eq_sum_fiberBox P (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcnt
    dsimp only [a]
    rw [← Finset.mul_sum, hcnt, inv_mul_cancel₀ hGN_pos.ne']
  have hscoreY_bd : ∀ y : Fin N → G, 0 ≤ scoreY y ∧ scoreY y ≤ 1 := by
    intro y
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg (hD.1 x) (by split_ifs <;> norm_num)
    · calc
        ∑ x : G, D x * (if P.evalSum y x = f x then (1 : ℝ) else 0)
            ≤ ∑ x : G, D x := Finset.sum_le_sum fun x _ => by
                by_cases he : P.evalSum y x = f x <;> simp [he, hD.1 x]
        _ = 1 := hD.2
  have hb_bd : ∀ π, 0 ≤ b π ∧ b π ≤ 1 := by
    intro π
    dsimp only [b]
    by_cases hne : (fiberBox P π).Nonempty
    · rw [dite_eq_left_iff.mpr fun h => absurd hne h]
      have hcard_pos : (0 : ℝ) < ((fiberBox P π).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le)
          (Finset.sum_nonneg fun y _ => (hscoreY_bd y).1)
      · have hle : ∑ y ∈ fiberBox P π, scoreY y ≤ ∑ _y ∈ fiberBox P π, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (hscoreY_bd y).2
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
        calc
          ((fiberBox P π).card : ℝ)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y
              ≤ ((fiberBox P π).card : ℝ)⁻¹ * ((fiberBox P π).card : ℝ) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
          _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    · rw [dite_eq_right_iff.mpr fun h => absurd h hne]
      norm_num
  have havg_ab : q ≤ ∑ π : Fin N → Fin (2 ^ c), a π * b π := by
    have hsum_ab : ∑ π : Fin N → Fin (2 ^ c), a π * b π =
        ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y : Fin N → G, scoreY y := by
      have hterm : ∀ π : Fin N → Fin (2 ^ c),
          a π * b π = ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ y ∈ fiberBox P π, scoreY y := by
        intro π
        dsimp only [a, b]
        by_cases hne : (fiberBox P π).Nonempty
        · have hne0 : ((fiberBox P π).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr hne.card_pos.ne'
          rw [dite_eq_left_iff.mpr fun h => absurd hne h]
          field_simp [hne0]
        · have hemp : fiberBox P π = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [dite_eq_right_iff.mpr fun h => absurd h hne, hemp]
          simp
      simp_rw [hterm, ← Finset.mul_sum, sum_eq_sum_fiberBox P scoreY]
    exact hscore_sum.trans_eq hsum_ab.symm
  have hcard_trans : Fintype.card (Fin N → Fin (2 ^ c)) = 2 ^ (c * N) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  obtain ⟨π₀, haπ₀, hbπ₀⟩ :=
    transcript_averaging_good_heavy hcard_trans a b ha_nn ha_sum hb_bd q havg_ab
  let A : Fin N → Finset G := fiberSlice P π₀
  have haπ₀_pos : 0 < a π₀ := lt_of_lt_of_le (by positivity) haπ₀
  have hbox_ne : (fiberBox P π₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : a π₀ = 0 := by simp [a, hemp]
    linarith
  have hA : ∀ i : Fin N, (A i).Nonempty := by
    have h := Fintype.piFinset_nonempty.mp hbox_ne
    exact h
  let α : Fin N → ℝ := fun i => ((A i).card : ℝ) / (Fintype.card G : ℝ)
  have hα_bd : ∀ i, 0 ≤ α i ∧ α i ≤ 1 := fun i => by
    dsimp only [α]
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨div_nonneg (Nat.cast_nonneg _) hGpos.le,
      div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ (A i)) hGpos.le⟩
  have ha_eq_prod : a π₀ = ∏ i : Fin N, α i := by
    dsimp only [a, α]
    rw [card_fiberBox, Nat.cast_prod]
    have hprod_div : ∏ i : Fin N, ((A i).card : ℝ) / (Fintype.card G : ℝ) =
        (∏ i : Fin N, ((A i).card : ℝ)) / (Fintype.card G : ℝ) ^ N := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, div_eq_inv_mul]
  have hprod_ge : (1 / 2 : ℝ) ^ ((c + 1) * N) ≤ ∏ i : Fin N, α i := ha_eq_prod ▸ haπ₀
  let B := Finset.univ.filter fun i : Fin N => (1 / 2 : ℝ) ^ (2 * (c + 1)) ≤ α i
  have hB_size : N ≤ 2 * B.card := heavy_set_card_ge_half α hα_bd hprod_ge
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let S : Finset (AddChar G Circle) := Finset.univ.filter fun γ =>
    (B.card : ℝ) / 2 ≤ ∑ i ∈ B, ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2
  have hS : ∀ γ : AddChar G Circle,
      (B.card : ℝ) / 2 ≤ ∑ i ∈ B,
        ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 → γ ∈ S :=
    fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩
  obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_diss, hΓ₀_cov⟩ := exists_max_dissociated_subset S
  have hΓ₀_card : Γ₀.card ≤ 12 * (c + 1) :=
    heavy_chang_dissociated_bound A hA B hB_ne
      (fun i hi => (Finset.mem_filter.mp hi).2) Γ₀ hΓ₀_diss
      (fun γ hγ => (Finset.mem_filter.mp (hΓ₀_sub hγ)).2)
  let H := annihilatorSubgroup (S : Set (AddChar G Circle))
  have hH_quot : Nat.card (G ⧸ H) ≤ m ^ (12 * (c + 1)) := by
    have h1 := card_quotient_annihilator_le_exponent_pow hm_pos hm_exp S Γ₀ hΓ₀_cov
    exact h1.trans (Nat.pow_le_pow_right hm_pos hΓ₀_card)
  let hBool : G → Bool := fun z => P.referee π₀ z
  let h01 : G → ℝ := fun z => if hBool z = true then 1 else 0
  have hh01_bd : ∀ z, |h01 z| ≤ 1 := fun z => by
    dsimp only [h01]
    split_ifs <;> norm_num
  have hh01_inv : ∀ x : G,
      |(iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re -
        (abelianConv (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A))
          (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x).re| ≤
        (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) :=
    claim20_abelian_multiconv_fourier_decay_real hN_pos A hA B hB_size S hS h01 hh01_bd
  let w : G → ℝ := fun x =>
    (abelianConv (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A))
      (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x).re
  have hconv_real : ∀ x : G,
      (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re =
        ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
          ∑ y : ((i : Fin N) → A i), h01 (x - ∑ i : Fin N, (y i).1) := by
    intro x
    rw [iterAbelianConv_listOfFn_eq_expect (fun z => (h01 z : ℂ)) A hA x]
    have hprod_ne : ((∏ i : Fin N, (A i).card : ℕ) : ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hA i).card_pos.ne')
    have hcast : (((∏ i : Fin N, (A i).card : ℕ) : ℂ)⁻¹) =
        (((((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hw_eq : ∀ x : G,
      w x = ((subgroupFinset H).card : ℝ)⁻¹ *
        ∑ v ∈ subgroupFinset H,
          (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) (x - v)).re := by
    intro x
    dsimp only [w, abelianConv]
    have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hHc : ((subgroupFinset H).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (subgroupFinset_nonempty H).card_pos.ne'
    have hGinv : ((Fintype.card G : ℂ)⁻¹) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hGinv, Complex.re_ofReal_mul, Complex.re_sum]
    have hterm : ∀ y : G,
        (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) y *
          (normIndG G (subgroupFinset H) (x - y) : ℂ)).re =
        if x - y ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) y).re
        else 0 := by
      intro y
      dsimp only [normIndG]
      by_cases hy : x - y ∈ subgroupFinset H
      · rw [ite_eq_left_iff.mpr fun h => absurd hy h,
          ite_eq_left_iff.mpr fun h => absurd hy h]
        have hc : (((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ) : ℝ) : ℂ) =
            ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ) : ℂ) := by
          push_cast; rfl
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hy,
          ite_eq_right_iff.mpr fun h => absurd h hy]
        simp
    simp_rw [hterm]
    have hshift : ∑ y : G, (if x - y ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) y).re
        else 0) =
        ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
          ∑ v ∈ subgroupFinset H,
            (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) (x - v)).re := by
      have hbij := Fintype.sum_equiv (Equiv.subLeft x)
        (fun y => if x - y ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) y).re else 0)
        (fun v => if v ∈ subgroupFinset H then
          ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) *
            (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) (x - v)).re else 0)
        (fun y => by simp [Equiv.subLeft_apply, sub_sub_cancel])
      rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
    rw [hshift, ← mul_assoc]
    have hcoeff : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) / ((subgroupFinset H).card : ℝ)) =
        ((subgroupFinset H).card : ℝ)⁻¹ := by
      field_simp [hG_ne, hHc]
    rw [hcoeff]
  have hw_inv : IsSubgroupInvariant H w := by
    intro x h₀ hh₀
    rw [hw_eq (x + h₀), hw_eq x]
    congr 1
    refine Finset.sum_bij (fun v _ => v - h₀)
      (fun v hv => by
        rw [subgroupFinset, Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, H.sub_mem hv.2 hh₀⟩)
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun v hv => ⟨v + h₀, by
        rw [subgroupFinset, Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, H.add_mem hv.2 hh₀⟩, by abel⟩)
      (fun v _ => by
        have hx : (x + h₀) - v = x - (v - h₀) := by abel
        rw [hx])
  have hw_bd : ∀ x : G, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    have hbase_bd : ∀ z : G,
        0 ≤ (iterAbelianConv (fun u => (h01 u : ℂ)) (List.ofFn A) z).re ∧
        (iterAbelianConv (fun u => (h01 u : ℂ)) (List.ofFn A) z).re ≤ 1 := by
      intro z
      rw [hconv_real z]
      have hcnt : ((∏ i : Fin N, (A i).card : ℕ) : ℝ) =
          (Fintype.card ((i : Fin N) → A i) : ℝ) := by
        simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
      have hpos_p : (0 : ℝ) < ((∏ i : Fin N, (A i).card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hA i).card_pos)
      have h01_bd : ∀ u, 0 ≤ h01 u ∧ h01 u ≤ 1 := fun u => by
        dsimp only [h01]; split_ifs <;> norm_num
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hpos_p.le)
          (Finset.sum_nonneg fun y _ => (h01_bd _).1)
      · have hle : ∑ y : ((i : Fin N) → A i), h01 (z - ∑ i : Fin N, (y i).1) ≤
            ∑ _y : ((i : Fin N) → A i), (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (h01_bd _).2
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hcnt] at hle
        calc
          ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
              ∑ y : ((i : Fin N) → A i), h01 (z - ∑ i : Fin N, (y i).1)
              ≤ ((∏ i : Fin N, (A i).card : ℕ) : ℝ)⁻¹ *
                  ((∏ i : Fin N, (A i).card : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos_p.le)
          _ = 1 := inv_mul_cancel₀ hpos_p.ne'
    rw [hw_eq x]
    have hHpos : (0 : ℝ) < ((subgroupFinset H).card : ℝ) :=
      Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hHpos.le)
        (Finset.sum_nonneg fun v _ => (hbase_bd (x - v)).1)
    · have hle : ∑ v ∈ subgroupFinset H,
          (iterAbelianConv (fun u => (h01 u : ℂ)) (List.ofFn A) (x - v)).re ≤
          ∑ _v ∈ subgroupFinset H, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => (hbase_bd (x - v)).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      calc
        ((subgroupFinset H).card : ℝ)⁻¹ *
            ∑ v ∈ subgroupFinset H,
              (iterAbelianConv (fun u => (h01 u : ℂ)) (List.ofFn A) (x - v)).re
            ≤ ((subgroupFinset H).card : ℝ)⁻¹ * ((subgroupFinset H).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hHpos.le)
        _ = 1 := inv_mul_cancel₀ hHpos.ne'
  have hfiber_score : ∀ x : G,
      ((fiberBox P π₀).card : ℝ)⁻¹ *
        ∑ y ∈ fiberBox P π₀, (if P.evalSum y x = f x then (1 : ℝ) else 0) =
      if f x = true then (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re
      else 1 - (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re := by
    intro x
    let eBox : ((i : Fin N) → A i) ≃ fiberBox P π₀ :=
      { toFun := fun y => ⟨fun i => (y i).1, by
          rw [mem_fiberBox_iff, transcript_eq_iff_forall_msg]
          intro i
          have hyi : (y i).1 ∈ fiberSlice P π₀ i := (y i).2
          exact (Finset.mem_filter.mp hyi).2⟩
        invFun := fun y i => ⟨y.1 i, by
          have hy := y.2
          rw [mem_fiberBox_iff, transcript_eq_iff_forall_msg] at hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy i⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
    have hsum_box : ∑ y ∈ fiberBox P π₀, (if P.evalSum y x = f x then (1 : ℝ) else 0) =
        ∑ y : ((i : Fin N) → A i),
          (if hBool (x - ∑ i : Fin N, (y i).1) = f x then (1 : ℝ) else 0) := by
      have h1 : (∑ y ∈ fiberBox P π₀, (if P.evalSum y x = f x then (1 : ℝ) else 0)) =
          ∑ y : fiberBox P π₀, (if P.evalSum y.1 x = f x then (1 : ℝ) else 0) := by
        symm
        exact Finset.sum_coe_sort (fiberBox P π₀)
          (fun y => if P.evalSum y x = f x then (1 : ℝ) else 0)
      rw [h1]
      refine (Fintype.sum_equiv eBox _ _ fun y => ?_).symm
      have hy_trans : P.transcript (eBox y).1 = π₀ := (mem_fiberBox_iff P π₀ _).mp (eBox y).2
      simp only [OneWayDetBroadcast.evalSum, OneWayDetBroadcast.eval, hBool, hy_trans]
      rfl
    have hcard_box : ((fiberBox P π₀).card : ℝ) = ((∏ i : Fin N, (A i).card : ℕ) : ℝ) := by
      rw [card_fiberBox]
    have hcard_box_pos : (0 : ℝ) < ((fiberBox P π₀).card : ℝ) := Nat.cast_pos.mpr hbox_ne.card_pos
    have hbool_id : ∀ z : G,
        (if hBool z = f x then (1 : ℝ) else 0) =
          if f x = true then h01 z else 1 - h01 z := fun z => by
      dsimp only [h01]
      cases hBool z <;> cases f x <;> norm_num
    rw [hsum_box, hcard_box, hconv_real x]
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcnt : ((∏ i : Fin N, (A i).card : ℕ) : ℝ) =
          (Fintype.card ((i : Fin N) → A i) : ℝ) := by
        simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
      have hsum_sub : ∑ y : ((i : Fin N) → A i),
          (if hBool (x - ∑ i : Fin N, (y i).1) = false then (1 : ℝ) else 0) =
          ((∏ i : Fin N, (A i).card : ℕ) : ℝ) -
            ∑ y : ((i : Fin N) → A i), h01 (x - ∑ i : Fin N, (y i).1) := by
        have hp : ∀ y : ((i : Fin N) → A i),
            (if hBool (x - ∑ i : Fin N, (y i).1) = false then (1 : ℝ) else 0) =
              1 - h01 (x - ∑ i : Fin N, (y i).1) := fun y => by
          simpa [hfx] using hbool_id (x - ∑ i : Fin N, (y i).1)
        simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, ← hcnt]
      rw [hsum_sub, mul_sub]
      rw [hcard_box] at hcard_box_pos
      rw [inv_mul_cancel₀ hcard_box_pos.ne']
    · simp only [↓reduceIte]
      refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
      simpa [hfx] using hbool_id (x - ∑ i : Fin N, (y i).1)
  have hw_score : q - (1 / 2 : ℝ) ^ N - (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) ≤
      ∑ x : G, D x * (if f x = true then w x else 1 - w x) := by
    have hbπ_eq : b π₀ = ∑ x : G, D x *
        (if f x = true then (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re
        else 1 - (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re) := by
      dsimp only [b]
      rw [dite_eq_left_iff.mpr fun h => absurd hbox_ne h]
      dsimp only [scoreY]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_left_comm, hfiber_score x]
    have hdiff_le : ∑ x : G, D x *
        (if f x = true then (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re
        else 1 - (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re) -
        ∑ x : G, D x * (if f x = true then w x else 1 - w x) ≤
        (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ x : G, (D x * _ - D x * _)
            ≤ ∑ x : G, D x * ((Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← mul_sub]
              refine mul_le_mul_of_nonneg_left ?_ (hD.1 x)
              have hpt := hh01_inv x
              have hsub_pt : |(if f x = true then
                  (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re
                  else 1 - (iterAbelianConv (fun z => (h01 z : ℂ)) (List.ofFn A) x).re) -
                  (if f x = true then w x else 1 - w x)| ≤
                  (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := by
                cases f x <;> [simpa [w, abs_sub_comm] using hpt; simpa [w] using hpt]
              exact (le_abs_self _).trans hsub_pt
        _ = (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := by
              rw [← Finset.sum_mul, hD.2, one_mul]
    linarith [hbπ₀, hbπ_eq, hdiff_le]
  obtain ⟨g, hg_inv, hg_ge⟩ := coset_majority_derandomize H D hD w hw_inv hw_bd f
  have herr := abelian_error_decay_combine hN
  refine ⟨⟨g, H, hH_quot, hg_inv⟩, ?_⟩
  linarith

end ChangSubgroupExtraction

/-! ## Section 4: Main Exact Simulation Theorems (`Theorem 17`, `Theorem 8`, `[HLY19-E5]`) -/

section MainExactTheorems

/-- **HLY '19 `Theorem 17` (`hly19_theorem17_abelian_exact_sketch`):**
Let `G` be a finite abelian group of exponent `m ≥ 1` (`∀ x : G, m • x = 0`), and suppose
`N ≥ 10 * Nat.clog 2 |G|` (`N ≥ 1`). If a randomized `(N + 1)`-player one-way broadcast
protocol `P` with `c`-bit prefix messages computes `f(x_0 + ... + x_N)` correctly with
probability `≥ q` for all prefix inputs and target sums `sumX : G`, then there exists a randomized
abelian linear sketch `μ` over hypotheses `LinearHyp G (m ^ (12 * (c + 1))) Bool` (every support
element factors through `AbelianLinearSketch G (G ⧸ H) Bool` with `|G / H| ≤ m ^ (12 * (c + 1))`)
computing `f x` with probability `≥ q - 2 * 2^{-(N/8)}` for every `x : G`. -/
theorem hly19_theorem17_abelian_exact_sketch {G R : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Fintype R] [Nonempty R] {m N c : ℕ} (hm_pos : 1 ≤ m)
    (hm_exp : ∀ x : G, m • x = 0) (hN_pos : 0 < N)
    (hN : 10 * Nat.clog 2 (Fintype.card G) ≤ N)
    (P : RandOneWayBroadcast G N c R Bool) (f : G → Bool) (q : ℝ)
    (hcorr : ∀ (y : Fin N → G) (sumX : G),
      q ≤ ∑ r : R, P.dist r * (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0)) :
    ∃ μ : LinearHyp G (m ^ (12 * (c + 1))) Bool → ℝ, IsProbDist μ ∧
      (∀ x : G, q - 2 * (1 / 2 : ℝ) ^ (N / 8) ≤
        ∑ h : LinearHyp G (m ^ (12 * (c + 1))) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp G (m ^ (12 * (c + 1))) Bool,
        ∃ (H : AddSubgroup G) (L : AbelianLinearSketch G (G ⧸ H) Bool),
          Nat.card (G ⧸ H) ≤ m ^ (12 * (c + 1)) ∧ ∀ x : G, L.eval x = h.1 x) := by
  have hm_pow_pos : 1 ≤ m ^ (12 * (c + 1)) := Nat.one_le_pow _ _ hm_pos
  have : Nonempty (LinearHyp G (m ^ (12 * (c + 1))) Bool) :=
    linearHyp_nonempty (Out := Bool) hm_pow_pos
  have hdist : ∀ D : G → ℝ, IsProbDist D →
      ∃ h : LinearHyp G (m ^ (12 * (c + 1))) Bool,
        q - 2 * (1 / 2 : ℝ) ^ (N / 8) ≤ ∑ x : G, D x * (if h.1 x = f x then (1 : ℝ) else 0) := by
    intro D hD
    have hGN_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ N :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) N
    let scoreR : R → ℝ := fun r =>
      ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
        ∑ y : Fin N → G, if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)
    have hR_ge : q ≤ ∑ r : R, P.dist r * scoreR r := by
      have hswap : ∑ r : R, P.dist r * scoreR r =
          ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
            ∑ y : Fin N → G, ∑ r : R,
              P.dist r * (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) := by
        dsimp only [scoreR]
        rw [Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ r : R, P.dist r * (D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
            ∑ y : Fin N → G, if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) =
            (D x * ((Fintype.card G : ℝ) ^ N)⁻¹) * (P.dist r *
              ∑ y : Fin N → G, if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0) :=
          fun r => by ring
        rw [Finset.sum_congr rfl fun r _ => h1 r, ← Finset.mul_sum, mul_assoc]
        congr 2
        have h2 : ∀ r : R, P.dist r * ∑ y : Fin N → G,
            (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0) =
            ∑ y : Fin N → G, P.dist r *
              (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0) :=
          fun r => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm]
      have hlb : q ≤ ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
          ∑ y : Fin N → G, ∑ r : R,
            P.dist r * (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) := by
        calc
          q = ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ _y : Fin N → G, q) := by
              have hc : ((Fintype.card G : ℝ) ^ N)⁻¹ * ∑ _y : Fin N → G, q = q := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ hGN_pos.ne', one_mul]
              simp_rw [hc, ← Finset.sum_mul, hD.2, one_mul]
          _ ≤ ∑ x : G, D x * (((Fintype.card G : ℝ) ^ N)⁻¹ *
              ∑ y : Fin N → G, ∑ r : R,
                P.dist r * (if (P.proto r).evalSum y x = f x then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hD.1 x)
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hGN_pos.le)
              exact Finset.sum_le_sum fun y _ => hcorr y x
      exact hlb.trans_eq hswap.symm
    have hex_r : ∃ r₀ : R, q ≤ scoreR r₀ := by
      by_contra hnot
      push Not at hnot
      have hlt : ∑ r : R, P.dist r * scoreR r < ∑ r : R, P.dist r * q := by
        obtain ⟨r₁⟩ := ‹Nonempty R›
        have hsum_lt : ∑ r : R, P.dist r * scoreR r ≤ ∑ r : R, P.dist r * q :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hnot r).le (P.dist_prob.1 r)
        by_contra hge
        have heq : ∑ r : R, P.dist r * scoreR r = ∑ r : R, P.dist r * q :=
          le_antisymm hsum_lt (not_lt.mp hge)
        have hdiff0 : ∑ r : R, P.dist r * (q - scoreR r) = 0 := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, heq, sub_self]
        have hpt0 : ∀ r : R, P.dist r * (q - scoreR r) = 0 := fun r =>
          le_antisymm ((Finset.single_le_sum
            (fun r' _ => mul_nonneg (P.dist_prob.1 r') (sub_pos.mpr (hnot r')).le)
            (Finset.mem_univ r)).trans hdiff0.le)
            (mul_nonneg (P.dist_prob.1 r) (sub_pos.mpr (hnot r)).le)
        have hdist0 : ∀ r : R, P.dist r = 0 := fun r => by
          rcases mul_eq_zero.mp (hpt0 r) with h0 | hq0
          · exact h0
          · exfalso; linarith [hnot r]
        have hsum0 : ∑ r : R, P.dist r = 0 := Finset.sum_eq_zero fun r _ => hdist0 r
        linarith [P.dist_prob.2, hsum0]
      have hq_eq : ∑ r : R, P.dist r * q = q := by
        rw [← Finset.sum_mul, P.dist_prob.2, one_mul]
      linarith
    obtain ⟨r₀, hr₀⟩ := hex_r
    exact distributional_abelian_exact_extraction hm_pos hm_exp hN_pos hN (P.proto r₀) f q D hD hr₀
  obtain ⟨μ, hμ, hpt⟩ :=
    yao_minimax_exact_bool (fun (h : LinearHyp G (m ^ (12 * (c + 1))) Bool) x => h.1 x)
      f (q - 2 * (1 / 2 : ℝ) ^ (N / 8)) hdist
  refine ⟨μ, hμ, hpt, fun h => ?_⟩
  rcases h.2 with ⟨H, hcard, hinv⟩
  exact ⟨H, abelianLinearSketchOfSubgroup H h.1 hinv, hcard, fun x => rfl⟩

/-- **HLY '19 `Theorem 8` (`hly19_theorem8_f2_exact_sketch`):**
Specializing `Theorem 17` to `G = (Fin n → ZMod 2)` (`m = 2`, `N ≥ 10 * n`), any `c`-bit
randomized `(N + 1)`-player one-way broadcast protocol solving `f(x_0 + ... + x_N)` with
probability `≥ q` compresses to an exact randomized `k`-linear-junta sketch (`k ≤ 12 * (c + 1)`)
over `LinearSubspace n` achieving pointwise success probability `≥ q - 2 * 2^{-(N/8)}`. -/
theorem hly19_theorem8_f2_exact_sketch {n N c : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (hN_pos : 0 < N) (hN : 10 * n ≤ N)
    (P : RandOneWayBroadcast (Fin n → ZMod 2) N c R Bool)
    (f : (Fin n → ZMod 2) → Bool) (q : ℝ)
    (hcorr : ∀ (y : Fin N → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      q ≤ ∑ r : R, P.dist r * (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0)) :
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (c + 1))) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2, q - 2 * (1 / 2 : ℝ) ^ (N / 8) ≤
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (c + 1))) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (c + 1))) Bool,
        ∃ V : LinearSubspace n, subspaceCodim V ≤ 12 * (c + 1) ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → Bool),
            ∀ x : Fin n → ZMod 2, h.1 x = dec (fun j => ℓ j x)) := by
  have hm_exp : ∀ x : Fin n → ZMod 2, 2 • x = 0 := by
    intro x
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rfl
  have hclog : Nat.clog 2 (Fintype.card (Fin n → ZMod 2)) ≤ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 2, Nat.clog_pow _ _ (by norm_num)]
  have hN_log : 10 * Nat.clog 2 (Fintype.card (Fin n → ZMod 2)) ≤ N := by omega
  obtain ⟨μ, hμ, hpt, _⟩ :=
    hly19_theorem17_abelian_exact_sketch (by norm_num : 1 ≤ 2) hm_exp hN_pos hN_log P f q hcorr
  refine ⟨μ, hμ, hpt, fun h => ?_⟩
  obtain ⟨V, hcod, hinv⟩ := (f2_subgroup_complexity_iff_linearSubspace_codim h.1).mp h.2
  obtain ⟨ℓ, dec, hfac⟩ := f2_linearSubspace_factors_through_linear_forms V h.1 hinv
  exact ⟨V, hcod, ℓ, dec, hfac⟩

/-- **HLY '19 Prime-Modulus Specialization (`hly19_mod_p_exact_sketch`):**
For any prime modulus `p ≥ 2` and `N ≥ 10 * n * Nat.clog 2 p`, `G = (Fin n → ZMod p)` satisfies
exponent `p` and compresses `c`-bit one-way broadcast protocols to linear complexity
`≤ p ^ (12 * (c + 1))` with error `≤ 2 * 2^{-(N/8)}`. -/
theorem hly19_mod_p_exact_sketch {n p N c : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    [NeZero p] (hp : 2 ≤ p) (hN_pos : 0 < N) (hN : 10 * (n * Nat.clog 2 p) ≤ N)
    (P : RandOneWayBroadcast (Fin n → ZMod p) N c R Bool)
    (f : (Fin n → ZMod p) → Bool) (q : ℝ)
    (hcorr : ∀ (y : Fin N → (Fin n → ZMod p)) (sumX : Fin n → ZMod p),
      q ≤ ∑ r : R, P.dist r * (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0)) :
    ∃ μ : LinearHyp (Fin n → ZMod p) (p ^ (12 * (c + 1))) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod p, q - 2 * (1 / 2 : ℝ) ^ (N / 8) ≤
        ∑ h : LinearHyp (Fin n → ZMod p) (p ^ (12 * (c + 1))) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) := by
  have hm_exp : ∀ x : Fin n → ZMod p, p • x = 0 := by
    intro x; funext i; simp [nsmul_eq_mul]
  have hclog : Nat.clog 2 (Fintype.card (Fin n → ZMod p)) ≤ n * Nat.clog 2 p := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hp_le : p ^ n ≤ (2 ^ Nat.clog 2 p) ^ n :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) p) n
    rw [← pow_mul, mul_comm (Nat.clog 2 p) n] at hp_le
    exact Nat.clog_le_of_le_pow hp_le
  have hN_log : 10 * Nat.clog 2 (Fintype.card (Fin n → ZMod p)) ≤ N := by
    have : 10 * Nat.clog 2 (Fintype.card (Fin n → ZMod p)) ≤ 10 * (n * Nat.clog 2 p) :=
      Nat.mul_le_mul_left 10 hclog
    omega
  obtain ⟨μ, hμ, hpt, _⟩ :=
    hly19_theorem17_abelian_exact_sketch (by omega : 1 ≤ p) hm_exp hN_pos hN_log P f q hcorr
  exact ⟨μ, hμ, hpt⟩

end MainExactTheorems

/-! ## Section 5: `Ω(n^2)` Modular Streaming Collapse (`Theorem 2`, `Theorem 5`) & `LNW14` Contrast -/

section QuadraticStreamingCollapse

/-- Randomized coordinate-by-coordinate modular streaming algorithm over `Fin n → ZMod p`. -/
structure RandCoordStreamAlgo (n p : ℕ) (R Out : Type*) [Fintype R] [Nonempty R] where
  -- Probability distribution over random seeds `r : R`.
  dist : R → ℝ
  -- Proof that `dist` is a probability distribution.
  dist_prob : IsProbDist dist
  -- Deterministic coordinate streaming algorithm at seed `r`.
  algo : R → CoordStreamAlgo n p Out
  -- Uniform space bound in bits (`numStates ≤ 2 ^ spaceBits`).
  spaceBits : ℕ
  -- State count upper bound across all seeds.
  numStates_le : ∀ r : R, (algo r).numStates ≤ 2 ^ spaceBits

/-- Compile `RandCoordStreamAlgo n p R Out` into a `RandModularAlgo (Fin n → ZMod p) R Out`. -/
def RandCoordStreamAlgo.toRandModularAlgo {n p : ℕ} {R Out : Type*} [Fintype R] [Nonempty R]
    (A : RandCoordStreamAlgo n p R Out) : RandModularAlgo (Fin n → ZMod p) R Out where
  dist := A.dist
  dist_prob := A.dist_prob
  algo := fun r => (A.algo r).toModularAlgo
  spaceBits := A.spaceBits
  numStates_le := A.numStates_le

/-- **HLY '19 `Theorem 2` (`hly19_theorem2_xor_streaming`):**
Any randomized `c`-bit XOR turnstile streaming algorithm `A` over `𝔽₂^n` (`n ≥ 1`) that computes
`f(coordFreqSum σ)` with probability `≥ q` on all coordinate streams `σ` of quadratic length
`(10 * n + 1) * n` collapses to an exact randomized `k`-linear-junta (`k ≤ 12 * (c + 1)`) with
pointwise success probability `≥ q - 2 * 2^{-(10 * n / 8)}`. -/
theorem hly19_theorem2_xor_streaming {n : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (hn : 1 ≤ n) (A : RandCoordStreamAlgo n 2 R Bool)
    (f : (Fin n → ZMod 2) → Bool) (q : ℝ)
    (hcorr : ∀ σ : List (CoordUpdate n 2), σ.length = (10 * n + 1) * n →
      q ≤ ∑ r : R, A.dist r * (if (A.algo r).eval σ = f (coordFreqSum σ) then (1 : ℝ) else 0)) :
    ∃ μ : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (A.spaceBits + 1))) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod 2, q - 2 * (1 / 2 : ℝ) ^ (10 * n / 8) ≤
        ∑ h : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (A.spaceBits + 1))) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) ∧
      (∀ h : LinearHyp (Fin n → ZMod 2) (2 ^ (12 * (A.spaceBits + 1))) Bool,
        ∃ V : LinearSubspace n, subspaceCodim V ≤ 12 * (A.spaceBits + 1) ∧
          ∃ (ℓ : Fin (subspaceCodim V) → ((Fin n → ZMod 2) →+ ZMod 2))
            (dec : (Fin (subspaceCodim V) → ZMod 2) → Bool),
            ∀ x : Fin n → ZMod 2, h.1 x = dec (fun j => ℓ j x)) := by
  let N := 10 * n
  let P := randModularAlgo_to_oneWayBroadcast A.toRandModularAlgo N
  have hP_corr : ∀ (y : Fin N → (Fin n → ZMod 2)) (sumX : Fin n → ZMod 2),
      q ≤ ∑ r : R, P.dist r * (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0) := by
    intro y sumX
    let vs : List (Fin n → ZMod 2) := List.ofFn y ++ [sumX - ∑ i : Fin N, y i]
    let σ : List (CoordUpdate n 2) := vs.flatMap coordStreamOfVec
    have hlen : σ.length = (10 * n + 1) * n := by
      dsimp only [σ, vs]
      rw [List.length_flatMap, List.map_append, List.map_ofFn, List.sum_append]
      simp [coordStreamOfVec_length, List.sum_ofFn, N, add_mul]
    have hfreq : coordFreqSum σ = sumX := by
      dsimp only [σ, vs]
      rw [coordFreqSum_flatMap_coordStreamOfVec]
      dsimp only [freqSum]
      rw [List.sum_append, List.sum_ofFn]
      simp [sum_add_sub_eq_target]
    have hsim : ∀ r : R, (P.proto r).evalSum y sumX = (A.algo r).eval σ := by
      intro r
      dsimp only [P]
      rw [OneWayDetBroadcast.evalSum, randModularAlgo_to_oneWayBroadcast_eval]
      exact (A.algo r).toModularAlgo_eval vs
    have hrand := hcorr σ hlen
    refine hrand.trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    rw [hsim r, hfreq]
    rfl
  exact hly19_theorem8_f2_exact_sketch (by omega : 0 < N) le_rfl P f q hP_corr

/-- **HLY '19 `Theorem 5` (`hly19_theorem5_mod_p_streaming`):**
For any prime `p ≥ 2` and `n ≥ 1`, any `c`-bit randomized streaming algorithm over `𝔽_p^n`
correct with probability `≥ q` on streams of quadratic-log length `(10 * n * ⌈log₂ p⌉ + 1) * n`
collapses to a randomized `AbelianLinearSketch (Fin n → ZMod p)` of complexity `≤ p^{12(c+1)}`
and success probability `≥ q - 2 * 2^{-(10 * n * ⌈log₂ p⌉ / 8)}`. -/
theorem hly19_theorem5_mod_p_streaming {n p : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (hn : 1 ≤ n) [NeZero p] (hp : 2 ≤ p) (A : RandCoordStreamAlgo n p R Bool)
    (f : (Fin n → ZMod p) → Bool) (q : ℝ)
    (hcorr : ∀ σ : List (CoordUpdate n p), σ.length = (10 * (n * Nat.clog 2 p) + 1) * n →
      q ≤ ∑ r : R, A.dist r * (if (A.algo r).eval σ = f (coordFreqSum σ) then (1 : ℝ) else 0)) :
    let N := 10 * (n * Nat.clog 2 p)
    ∃ μ : LinearHyp (Fin n → ZMod p) (p ^ (12 * (A.spaceBits + 1))) Bool → ℝ, IsProbDist μ ∧
      (∀ x : Fin n → ZMod p, q - 2 * (1 / 2 : ℝ) ^ (N / 8) ≤
        ∑ h : LinearHyp (Fin n → ZMod p) (p ^ (12 * (A.spaceBits + 1))) Bool,
          μ h * (if h.1 x = f x then (1 : ℝ) else 0)) := by
  intro N
  have hclog_pos : 1 ≤ Nat.clog 2 p := by
    have : 0 < Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hN_pos : 0 < N := by
    dsimp only [N]
    have hnp : 1 ≤ n * Nat.clog 2 p := Nat.mul_pos hn hclog_pos
    omega
  let P := randModularAlgo_to_oneWayBroadcast A.toRandModularAlgo N
  have hP_corr : ∀ (y : Fin N → (Fin n → ZMod p)) (sumX : Fin n → ZMod p),
      q ≤ ∑ r : R, P.dist r * (if (P.proto r).evalSum y sumX = f sumX then (1 : ℝ) else 0) := by
    intro y sumX
    let vs : List (Fin n → ZMod p) := List.ofFn y ++ [sumX - ∑ i : Fin N, y i]
    let σ : List (CoordUpdate n p) := vs.flatMap coordStreamOfVec
    have hlen : σ.length = (10 * (n * Nat.clog 2 p) + 1) * n := by
      dsimp only [σ, vs]
      rw [List.length_flatMap, List.map_append, List.map_ofFn, List.sum_append]
      simp [coordStreamOfVec_length, List.sum_ofFn, N, add_mul]
    have hfreq : coordFreqSum σ = sumX := by
      dsimp only [σ, vs]
      rw [coordFreqSum_flatMap_coordStreamOfVec]
      dsimp only [freqSum]
      rw [List.sum_append, List.sum_ofFn]
      simp [sum_add_sub_eq_target]
    have hsim : ∀ r : R, (P.proto r).evalSum y sumX = (A.algo r).eval σ := by
      intro r
      dsimp only [P]
      rw [OneWayDetBroadcast.evalSum, randModularAlgo_to_oneWayBroadcast_eval]
      exact (A.algo r).toModularAlgo_eval vs
    have hrand := hcorr σ hlen
    refine hrand.trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    rw [hsim r, hfreq]
    rfl
  exact hly19_mod_p_exact_sketch hp hN_pos le_rfl P f q hP_corr

/-- **HLY '19 vs. `LNW '14` Turnstile Collapse Synthesis:**
Unites `LNW14LinearSketchCollapseCore` (requiring arbitrary-length uniform `ℤ`-turnstile streams
and excluding 1-pass history predicates via `insertionOnly_vs_turnstile_gap`) with HLY '19's
bounded-length quadratic `O(n^2 log p)` modular collapse (`hly19_theorem2_xor_streaming` and
`hly19_theorem5_mod_p_streaming`), bridging any extracted modular sketch cleanly into
`TurnstileFourierSubgroupCore.LinearSketch`. -/
theorem hly19_vs_lnw14_stream_length_contrast :
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (inst : Fintype (LNWQuot f)) (L : LinearSketch n (LNWQuot f) Out),
        @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, L.eval x = f x) ∧
    (seenPosAlgo.numStates = 2 ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ seenPosAlgo.eval σ) ∧
    (∀ {n p : ℕ} {Γ Out : Type} [AddCommGroup Γ]
      (L : AbelianLinearSketch (Fin n → ZMod p) Γ Out) (x : Fin n → ℤ),
      (toTurnstileLinearSketch L).eval x = L.eval (fun i => (x i : ZMod p))) :=
  ⟨fun f A hcorr => lnw14_turnstile_to_modular_sketch f A hcorr,
   insertionOnly_vs_turnstile_gap,
   fun L x => toTurnstileLinearSketch_eval L x⟩

end QuadraticStreamingCollapse

end PNP.HLY19ModularTurnstileSketchCore
