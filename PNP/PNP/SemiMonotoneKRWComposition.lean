/-
Copyright (c) 2026 PNP Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import PNP.PredictabilityAndDeficiencyCore
import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneNCHierarchyCore
import PNP.RazMcKenzieLiftingTheorem

/-!
# Semi-Monotone KRW Composition, Parity-Block Khrapchenko Composition & GMWW Lower Bounds

This module formalizes semi-monotone Karchmer–Wigderson composition (`mKW(f) ⋄ U_k` and
`mKW(f) ⋄ R`), monotone Spira formula balancing, exact multiplicative-additive Khrapchenko
composition for `f ⋄ PARITY_k` over arbitrary outer Boolean functions `f`, and deficiency-based
block predictability lower bounds for composed universal-relation problems `KW(f) ⋄ U_k` and
`mKW(f) ⋄ U_k` following Gavinsky–Meir–Weinstein–Wigderson (*SICOMP* 2018), Dinur–Meir
(*ToC* 2018), and Meir (*STOC* 2020).

## Main Results

1. **Monotone Formula Leaf Size & Monotone Spira Balancing:**
   Defines leaf size `monoLeafSize`, constructive canonical formulas `canonicalMonoFormula`,
   minimum monotone depth and leaf-size invariants (`minMonoDepth`, `minMonoLeafSize`),
   leaf-count equivalence `kw_monotone_leafCount_iff`, and constructive monotone Spira
   balancing `mono_spira_balance` giving `minMonoDepth f ≤ 4 * Nat.log2 (minMonoLeafSize f) + 5`.
2. **Maximal-Coordinate Conditioning & Block Unpredictability from `PredictabilityAndDeficiencyCore`:**
   Proves `exists_unpredictable_block_fixing` and `exists_disjoint_outside_support`, turning
   min-entropy deficiency bounds over block product domains `Fin m → Assignment k` into small
   conditioned support sets `J` with `2^(-r)` unpredictability outside `J`.
3. **Semi-Monotone Composed Relations (`mKW(f) ⋄ U_k` & `mKW(f) ⋄ R`):**
   Formalizes `semiMonoRelComp` and `semiMonoUnivRel`, sequential protocol composition,
   monotone-at-top reduction bridges to `KW(f ⋄ g)` and `KW(f) ⋄ U_k`, unconditional `0`-bit
   outer/inner projections, unified deficiency-based GMWW composition lower bounds
   (`semiMono_gmww_leafCount_lower_bound`, `semiMono_gmww_depth_lower_bound`,
   `gmww_deficiency_leafCount_lb`), and concrete unconditional depth lower bounds for
   `mKW(CLIQUE) ⋄ U_k` (`semiMono_clique_univRel_depth_lb`) and `mKW(PyrGen) ⋄ U_k`
   (`semiMono_pyrGen_univRel_depth_lb`).
4. **Exact Khrapchenko Composition for `f ⋄ PARITY_k`:**
   For every outer `f : Assignment m → Bool` (arbitrary `f`) and every `k ≥ 1`, proves
   `(khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2 ≤ minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card`
   (`khrapchenko_blockComp_parity_leafSize_lb`) and additive logarithmic depth bound
   `khrapchenko_blockComp_parity_depth_lb`, instantiated to `or2Fn ⋄ xor2Fn`
   (`8 ≤ minDeMorganLeafSize`, `3 ≤ minDeMorganDepth`), bypassing the `strongKWComp` barrier.

## Attribution & Scope

Builds directly on the monotone Karchmer–Wigderson and formula-complexity foundations in
`PNP.KRWBlockCompositionCore`, `PNP.UniversalRelationKRWLowerBound`, `PNP.MonotoneKWAndRazborovBarrier`,
and `PNP.RazMcKenzieLiftingTheorem`, whose `KW`/`Khrapchenko`/`Spira` interfaces align with
`cslib-frontier` (`KarchmerWigderson.lean`, `Khrapchenko.lean`, `KhrapchenkoDepth.lean`, `Spira.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SemiMonotoneKRWComposition

open Classical
open PNP.FiniteSearch
open PNP.PredictabilityAndDeficiencyCore
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound
open PNP.KRWMonotoneVsNonMonotoneBarrier
open PNP.MonotoneKWAndRazborovBarrier
open PNP.MonotoneNCHierarchyCore
open PNP.TreeCPDensityCore
open PNP.RazMcKenzieLiftingTheorem

/-! ## Section 1: Monotone Formula Leaf Size, Equivalence & Monotone Spira Balancing -/

/-- Leaf count (number of constant and variable leaves) of a monotone Boolean formula. -/
def monoLeafSize {n : Nat} : MonoFormula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .and l r => monoLeafSize l + monoLeafSize r
  | .or l r => monoLeafSize l + monoLeafSize r

/-- Number of binary `and`/`or` gates in a monotone Boolean formula (`monoLeafSize φ - 1`). -/
def monoGateCount {n : Nat} : MonoFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .and l r => monoGateCount l + monoGateCount r + 1
  | .or l r => monoGateCount l + monoGateCount r + 1

/-- Every monotone formula has positive leaf size. -/
theorem monoLeafSize_pos {n : Nat} (φ : MonoFormula n) : 0 < monoLeafSize φ := by
  induction φ with
  | const _ => exact Nat.zero_lt_one
  | var _ => exact Nat.zero_lt_one
  | and _ _ ihl _ => exact Nat.add_pos_left ihl _
  | or _ _ ihl _ => exact Nat.add_pos_left ihl _

/-- Relates leaf size and binary gate count: `monoLeafSize φ = monoGateCount φ + 1`. -/
theorem monoLeafSize_eq_gateCount_succ {n : Nat} (φ : MonoFormula n) :
    monoLeafSize φ = monoGateCount φ + 1 := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and _ _ ihl ihr => dsimp only [monoLeafSize, monoGateCount]; omega
  | or _ _ ihl ihr => dsimp only [monoLeafSize, monoGateCount]; omega

/-- A monotone formula with zero binary gates has depth `0`. -/
theorem monoDepth_eq_zero_of_gateCount_eq_zero {n : Nat} {φ : MonoFormula n}
    (h : monoGateCount φ = 0) : φ.depth = 0 := by
  cases φ with
  | const _ => rfl
  | var _ => rfl
  | and _ _ => simp [monoGateCount] at h
  | or _ _ => simp [monoGateCount] at h

/-- A monotone formula with at most one binary gate has depth at most `1`. -/
theorem monoDepth_le_one_of_gateCount_le_one {n : Nat} {φ : MonoFormula n}
    (h : monoGateCount φ ≤ 1) : φ.depth ≤ 1 := by
  cases φ with
  | const _ => simp [MonoFormula.depth]
  | var _ => simp [MonoFormula.depth]
  | and l r =>
      have hl : monoGateCount l = 0 := by simp [monoGateCount] at h; omega
      have hr : monoGateCount r = 0 := by simp [monoGateCount] at h; omega
      simp [MonoFormula.depth, monoDepth_eq_zero_of_gateCount_eq_zero hl,
        monoDepth_eq_zero_of_gateCount_eq_zero hr]
  | or l r =>
      have hl : monoGateCount l = 0 := by simp [monoGateCount] at h; omega
      have hr : monoGateCount r = 0 := by simp [monoGateCount] at h; omega
      simp [MonoFormula.depth, monoDepth_eq_zero_of_gateCount_eq_zero hl,
        monoDepth_eq_zero_of_gateCount_eq_zero hr]

/-- Every monotone formula satisfies `monoLeafSize φ ≤ 2 ^ φ.depth`. -/
theorem monoLeafSize_le_two_pow_depth {n : Nat} (φ : MonoFormula n) :
    monoLeafSize φ ≤ 2 ^ φ.depth := by
  induction φ with
  | const _ => simp [monoLeafSize, MonoFormula.depth]
  | var _ => simp [monoLeafSize, MonoFormula.depth]
  | and l r ihl ihr =>
      dsimp only [monoLeafSize, MonoFormula.depth]
      have h1 : monoLeafSize l ≤ 2 ^ max l.depth r.depth :=
        Nat.le_trans ihl (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have h2 : monoLeafSize r ≤ 2 ^ max l.depth r.depth :=
        Nat.le_trans ihr (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add h1 h2
  | or l r ihl ihr =>
      dsimp only [monoLeafSize, MonoFormula.depth]
      have h1 : monoLeafSize l ≤ 2 ^ max l.depth r.depth :=
        Nat.le_trans ihl (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have h2 : monoLeafSize r ≤ 2 ^ max l.depth r.depth :=
        Nat.le_trans ihr (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add h1 h2

/-- Embeds a monotone formula on `n` variables into `n + 1` variables via `Fin.succ`. -/
def liftMonoSucc {n : Nat} : MonoFormula n → MonoFormula (n + 1)
  | .const b => .const b
  | .var i => .var i.succ
  | .and l r => .and (liftMonoSucc l) (liftMonoSucc r)
  | .or l r => .or (liftMonoSucc l) (liftMonoSucc r)

/-- Semantic evaluation of `liftMonoSucc` pulls back along `Fin.tail`. -/
theorem liftMonoSucc_eval {n : Nat} (φ : MonoFormula n) (x : Assignment (n + 1)) :
    (liftMonoSucc φ).eval x = φ.eval (fun i => x i.succ) := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and _ _ ihl ihr => simp [liftMonoSucc, MonoFormula.eval, ihl, ihr]
  | or _ _ ihl ihr => simp [liftMonoSucc, MonoFormula.eval, ihl, ihr]

/-- Constructive monotone formula built by monotone Shannon expansion. -/
def canonicalMonoFormula : {n : Nat} → (Assignment n → Bool) → MonoFormula n
  | 0, f => .const (f (fun i => Fin.elim0 i))
  | _ + 1, f =>
      let f0 := fun r => f (Fin.cons false r)
      let f1 := fun r => f (Fin.cons true r)
      .or (.and (.var 0) (liftMonoSucc (canonicalMonoFormula f1)))
          (liftMonoSucc (canonicalMonoFormula f0))

/-- Fixing coordinate `0` preserves monotonicity of an `Assignment (n + 1) → Bool` function. -/
private theorem isMonotone_cons {n : Nat} {f : Assignment (n + 1) → Bool}
    (hf : IsMonotone f) (b : Bool) : IsMonotone (fun r : Assignment n => f (Fin.cons b r)) := by
  intro r₁ r₂ hr hr1
  apply hf (Fin.cons b r₁) (Fin.cons b r₂)
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.cons]
    · intro j; simpa [Fin.cons] using hr j
  · exact hr1

/-- For every monotone Boolean function `f`, `canonicalMonoFormula f` computes `f` everywhere. -/
theorem canonicalMonoFormula_eval :
    ∀ {n : Nat} (f : Assignment n → Bool), IsMonotone f →
      ∀ x : Assignment n, (canonicalMonoFormula f).eval x = f x
  | 0, f, _, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst hx
      rfl
  | _ + 1, f, hf, x => by
      let r : Assignment _ := fun i => x i.succ
      have hf0 := canonicalMonoFormula_eval (fun s => f (Fin.cons false s)) (isMonotone_cons hf false) r
      have hf1 := canonicalMonoFormula_eval (fun s => f (Fin.cons true s)) (isMonotone_cons hf true) r
      have hsplit : x = Fin.cons (x 0) r := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      dsimp only [canonicalMonoFormula, MonoFormula.eval]
      rw [liftMonoSucc_eval, liftMonoSucc_eval, hf0, hf1]
      cases hx0 : x 0 with
      | false =>
          have hx' : x = Fin.cons false r := by rw [← hx0]; exact hsplit
          rw [hx']; simp
      | true =>
          have hx' : x = Fin.cons true r := by rw [← hx0]; exact hsplit
          rw [hx']
          simp only [Bool.true_and]
          by_cases h0 : f (Fin.cons false r) = true
          · have h1 : f (Fin.cons true r) = true := by
              apply hf (Fin.cons false r) (Fin.cons true r) _ h0
              intro i
              refine Fin.cases (by simp [Fin.cons]) (fun _ => by simp [Fin.cons]) i
            rw [h0, h1]; rfl
          · have h0f : f (Fin.cons false r) = false := Bool.eq_false_iff.mpr h0
            rw [h0f, Bool.or_false]

/-- Any monotone function admits a monotone formula realizing it. -/
theorem exists_monoFormula_of_isMonotone {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotone f) : ∃ φ : MonoFormula n, ∀ x, φ.eval x = f x :=
  ⟨canonicalMonoFormula f, canonicalMonoFormula_eval f hf⟩

/-- Any function realized by a monotone formula is monotone. -/
theorem isMonotone_of_exists_monoFormula {n : Nat} {f : Assignment n → Bool}
    (h : ∃ φ : MonoFormula n, ∀ x, φ.eval x = f x) : IsMonotone f := by
  obtain ⟨φ, hφ⟩ := h
  intro x y hxy hx
  have hm := isMonotone_of_monoFormula φ x y hxy
  rw [← hφ y]
  exact hm (by simp only [hφ x, hx])

/-- Minimum monotone formula depth computing `f` (or `0` if `f` is non-monotone). -/
noncomputable def minMonoDepth {n : Nat} (f : Assignment n → Bool) : Nat :=
  if h : ∃ d : Nat, ∃ φ : MonoFormula n, φ.depth = d ∧ ∀ x, φ.eval x = f x then
    Nat.find h
  else 0

/-- Minimum monotone formula leaf size computing `f` (or `0` if `f` is non-monotone). -/
noncomputable def minMonoLeafSize {n : Nat} (f : Assignment n → Bool) : Nat :=
  if h : ∃ s : Nat, ∃ φ : MonoFormula n, monoLeafSize φ = s ∧ ∀ x, φ.eval x = f x then
    Nat.find h
  else 0

/-- Every monotone function has a monotone formula achieving `minMonoDepth f`. -/
theorem minMonoDepth_achievable {n : Nat} {f : Assignment n → Bool} (hf : IsMonotone f) :
    ∃ φ : MonoFormula n, φ.depth = minMonoDepth f ∧ ∀ x, φ.eval x = f x := by
  have hex : ∃ d : Nat, ∃ φ : MonoFormula n, φ.depth = d ∧ ∀ x, φ.eval x = f x :=
    ⟨(canonicalMonoFormula f).depth, canonicalMonoFormula f, rfl, canonicalMonoFormula_eval f hf⟩
  simp only [minMonoDepth, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Any monotone formula computing `f` has depth at least `minMonoDepth f`. -/
theorem minMonoDepth_le_depth {n : Nat} {f : Assignment n → Bool} (φ : MonoFormula n)
    (hφ : ∀ x, φ.eval x = f x) : minMonoDepth f ≤ φ.depth := by
  have hex : ∃ d : Nat, ∃ ψ : MonoFormula n, ψ.depth = d ∧ ∀ x, ψ.eval x = f x :=
    ⟨φ.depth, φ, rfl, hφ⟩
  simp only [minMonoDepth, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨φ, rfl, hφ⟩

/-- Every monotone function has a monotone formula achieving `minMonoLeafSize f`. -/
theorem minMonoLeafSize_achievable {n : Nat} {f : Assignment n → Bool} (hf : IsMonotone f) :
    ∃ φ : MonoFormula n, monoLeafSize φ = minMonoLeafSize f ∧ ∀ x, φ.eval x = f x := by
  have hex : ∃ s : Nat, ∃ φ : MonoFormula n, monoLeafSize φ = s ∧ ∀ x, φ.eval x = f x :=
    ⟨monoLeafSize (canonicalMonoFormula f), canonicalMonoFormula f, rfl, canonicalMonoFormula_eval f hf⟩
  simp only [minMonoLeafSize, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Any monotone formula computing `f` has leaf size at least `minMonoLeafSize f`. -/
theorem minMonoLeafSize_le_leafSize {n : Nat} {f : Assignment n → Bool} (φ : MonoFormula n)
    (hφ : ∀ x, φ.eval x = f x) : minMonoLeafSize f ≤ monoLeafSize φ := by
  have hex : ∃ s : Nat, ∃ ψ : MonoFormula n, monoLeafSize ψ = s ∧ ∀ x, ψ.eval x = f x :=
    ⟨monoLeafSize φ, φ, rfl, hφ⟩
  simp only [minMonoLeafSize, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨φ, rfl, hφ⟩

/-- `minMonoLeafSize f` is strictly positive whenever `f` is monotone. -/
theorem minMonoLeafSize_pos {n : Nat} {f : Assignment n → Bool} (hf : IsMonotone f) :
    0 < minMonoLeafSize f := by
  obtain ⟨φ, hleaf, _⟩ := minMonoLeafSize_achievable hf
  rw [← hleaf]
  exact monoLeafSize_pos φ

/-- Always `minMonoLeafSize f ≤ 2 ^ minMonoDepth f` for monotone `f`. -/
theorem minMonoLeafSize_le_two_pow_depth {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotone f) : minMonoLeafSize f ≤ 2 ^ minMonoDepth f := by
  obtain ⟨φ, hd, hcomp⟩ := minMonoDepth_achievable hf
  calc
    minMonoLeafSize f ≤ monoLeafSize φ := minMonoLeafSize_le_leafSize φ hcomp
    _ ≤ 2 ^ φ.depth := monoLeafSize_le_two_pow_depth φ
    _ = 2 ^ minMonoDepth f := by rw [hd]

/-- Every `KWProtocol` has positive leaf count. -/
theorem kwProtocolLeafCount_pos {n : Nat} (π : KWProtocol n) : 0 < kwProtocolLeafCount π := by
  induction π with
  | leaf _ => exact Nat.zero_lt_one
  | alice _ _ _ ih1 _ => exact Nat.add_pos_left ih1 _
  | bob _ _ _ ih1 _ => exact Nat.add_pos_left ih1 _

/-- Translates a monotone formula to a monotone KW communication protocol with at most as many
leaves and at most the same depth. -/
def monoToCommKW {n : Nat} (hn : 0 < n) :
    MonoFormula n → CommProtocol (Assignment n) (Assignment n) (Fin n)
  | .const _ => .leaf ⟨0, hn⟩
  | .var i => .leaf i
  | .and l r => .bob (fun y => l.eval y) (monoToCommKW hn l) (monoToCommKW hn r)
  | .or l r => .alice (fun x => l.eval x) (monoToCommKW hn r) (monoToCommKW hn l)

/-- Leaf-count bound for `monoToCommKW`. -/
theorem monoToCommKW_leafCount_le {n : Nat} (hn : 0 < n) (φ : MonoFormula n) :
    (monoToCommKW hn φ).leafCount ≤ monoLeafSize φ := by
  induction φ with
  | const _ => simp [monoToCommKW, CommProtocol.leafCount, monoLeafSize]
  | var _ => simp [monoToCommKW, CommProtocol.leafCount, monoLeafSize]
  | and l r ihl ihr =>
      dsimp only [monoToCommKW, CommProtocol.leafCount, monoLeafSize]
      omega
  | or l r ihl ihr =>
      dsimp only [monoToCommKW, CommProtocol.leafCount, monoLeafSize]
      omega

/-- Depth bound for `monoToCommKW`. -/
theorem monoToCommKW_depth_le {n : Nat} (hn : 0 < n) (φ : MonoFormula n) :
    (monoToCommKW hn φ).depth ≤ φ.depth := by
  induction φ with
  | const _ => simp [monoToCommKW, CommProtocol.depth, MonoFormula.depth]
  | var _ => simp [monoToCommKW, CommProtocol.depth, MonoFormula.depth]
  | and l r ihl ihr =>
      dsimp only [monoToCommKW, CommProtocol.depth, MonoFormula.depth]
      omega
  | or l r ihl ihr =>
      dsimp only [monoToCommKW, CommProtocol.depth, MonoFormula.depth]
      omega

/-- Correctness of `monoToCommKW` on any `(x, y)` where `φ.eval x = true` and `φ.eval y = false`. -/
theorem monoToCommKW_correct {n : Nat} (hn : 0 < n) (φ : MonoFormula n) :
    ∀ x y : Assignment n, φ.eval x = true → φ.eval y = false →
      let i := (monoToCommKW hn φ).run x y
      x i = true ∧ y i = false := by
  induction φ with
  | const b =>
      intro x y hx hy
      dsimp only [MonoFormula.eval] at hx hy
      rw [hx] at hy
      cases hy
  | var j =>
      intro x y hx hy
      exact ⟨hx, hy⟩
  | and l r ihl ihr =>
      intro x y hx hy
      dsimp only [MonoFormula.eval] at hx hy
      simp only [Bool.and_eq_true] at hx
      simp only [Bool.and_eq_false_iff] at hy
      rcases hx with ⟨hlx, hrx⟩
      rcases hy with hly | hry
      · simp only [monoToCommKW, CommProtocol.run, hly, Bool.false_eq_true, ↓reduceIte]
        exact ihl x y hlx hly
      · by_cases hly : l.eval y = true
        · simp only [monoToCommKW, CommProtocol.run, hly, ↓reduceIte]
          exact ihr x y hrx hry
        · simp only [monoToCommKW, CommProtocol.run, hly, ↓reduceIte]
          exact ihl x y hlx (Bool.eq_false_iff.mpr hly)
  | or l r ihl ihr =>
      intro x y hx hy
      dsimp only [MonoFormula.eval] at hx hy
      have hly : l.eval y = false := by cases hl : l.eval y <;> simp_all
      have hry : r.eval y = false := by cases hr : r.eval y <;> simp_all
      simp only [Bool.or_eq_true] at hx
      rcases hx with hlx | hrx
      · simp only [monoToCommKW, CommProtocol.run, hlx, ↓reduceIte]
        exact ihl x y hlx hly
      · by_cases hlx : l.eval x = true
        · simp only [monoToCommKW, CommProtocol.run, hlx, ↓reduceIte]
          exact ihl x y hlx hly
        · simp only [monoToCommKW, CommProtocol.run, hlx, ↓reduceIte]
          exact ihr x y hrx hry

/-- Rectangle-aware conversion from a monotone KW `CommProtocol` to a `MonoFormula`, collapsing
empty branches to `.const false` / `.const true` so leaf count never exceeds `π.leafCount`. -/
def commKWToMonoOn {n : Nat} (A B : Finset (Assignment n))
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) : MonoFormula n :=
  if _ : A = ∅ then .const false
  else if _ : B = ∅ then .const true
  else
    match π with
    | .leaf i => .var i
    | .alice p onF onT =>
        .or (commKWToMonoOn (A.filter fun x => !p x) B onF)
            (commKWToMonoOn (A.filter fun x => p x) B onT)
    | .bob q onF onT =>
        .and (commKWToMonoOn A (B.filter fun y => !q y) onF)
             (commKWToMonoOn A (B.filter fun y => q y) onT)

/-- `commKWToMonoOn` has leaf size at most `π.leafCount`. -/
theorem commKWToMonoOn_leafSize_le {n : Nat}
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (A B : Finset (Assignment n)) :
    monoLeafSize (commKWToMonoOn A B π) ≤ π.leafCount := by
  induction π generalizing A B with
  | leaf i =>
      unfold commKWToMonoOn
      split_ifs <;> simp [monoLeafSize, CommProtocol.leafCount]
  | alice p onF onT ihF ihT =>
      unfold commKWToMonoOn
      split_ifs
      · simpa [monoLeafSize] using CommProtocol.leafCount_pos (.alice p onF onT)
      · simpa [monoLeafSize] using CommProtocol.leafCount_pos (.alice p onF onT)
      · dsimp only [monoLeafSize, CommProtocol.leafCount]
        exact Nat.add_le_add (ihF _ _) (ihT _ _)
  | bob q onF onT ihF ihT =>
      unfold commKWToMonoOn
      split_ifs
      · simpa [monoLeafSize] using CommProtocol.leafCount_pos (.bob q onF onT)
      · simpa [monoLeafSize] using CommProtocol.leafCount_pos (.bob q onF onT)
      · dsimp only [monoLeafSize, CommProtocol.leafCount]
        exact Nat.add_le_add (ihF _ _) (ihT _ _)

/-- `commKWToMonoOn` has depth at most `π.depth`. -/
theorem commKWToMonoOn_depth_le {n : Nat}
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (A B : Finset (Assignment n)) :
    (commKWToMonoOn A B π).depth ≤ π.depth := by
  induction π generalizing A B with
  | leaf i =>
      unfold commKWToMonoOn
      split_ifs <;> simp [MonoFormula.depth, CommProtocol.depth]
  | alice p onF onT ihF ihT =>
      unfold commKWToMonoOn
      split_ifs <;> simp only [MonoFormula.depth, CommProtocol.depth]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (Nat.max_le.mpr
          ⟨Nat.le_trans (ihF _ _) (Nat.le_max_left _ _),
           Nat.le_trans (ihT _ _) (Nat.le_max_right _ _)⟩)
  | bob q onF onT ihF ihT =>
      unfold commKWToMonoOn
      split_ifs <;> simp only [MonoFormula.depth, CommProtocol.depth]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (Nat.max_le.mpr
          ⟨Nat.le_trans (ihF _ _) (Nat.le_max_left _ _),
           Nat.le_trans (ihT _ _) (Nat.le_max_right _ _)⟩)

/-- `commKWToMonoOn A B π` separates `A` (`true`) from `B` (`false`) whenever `π` solves the
monotone KW condition on `A × B`. -/
theorem commKWToMonoOn_correct {n : Nat}
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) :
    ∀ A B : Finset (Assignment n),
      (∀ x ∈ A, ∀ y ∈ B, x (π.run x y) = true ∧ y (π.run x y) = false) →
      (∀ x ∈ A, (commKWToMonoOn A B π).eval x = true) ∧
      (∀ y ∈ B, (commKWToMonoOn A B π).eval y = false) := by
  induction π with
  | leaf i =>
      intro A B hsol
      unfold commKWToMonoOn
      by_cases hA : A = ∅
      · simp only [hA, ↓reduceDIte]
        exact ⟨fun _ hx => by simp at hx, fun _ _ => rfl⟩
      · by_cases hB : B = ∅
        · simp only [hA, hB, ↓reduceDIte]
          exact ⟨fun _ _ => rfl, fun _ hy => by simp at hy⟩
        · simp only [hA, hB, ↓reduceDIte]
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB
            exact (hsol x hx y₀ hy₀).1
          · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
            exact (hsol x₀ hx₀ y hy).2
  | alice p onF onT ihF ihT =>
      intro A B hsol
      unfold commKWToMonoOn
      by_cases hA : A = ∅
      · simp only [hA, ↓reduceDIte]
        exact ⟨fun _ hx => by simp at hx, fun _ _ => rfl⟩
      · by_cases hB : B = ∅
        · simp only [hA, hB, ↓reduceDIte]
          exact ⟨fun _ _ => rfl, fun _ hy => by simp at hy⟩
        · simp only [hA, hB, ↓reduceDIte]
          let AF := A.filter fun x => !p x
          let AT := A.filter fun x => p x
          have hF := ihF AF B fun x hx y hy => by
            have hxA := Finset.mem_filter.mp hx
            have hxy := hsol x hxA.1 y hy
            have hpf : p x = false := by simpa using hxA.2
            simpa [CommProtocol.run, hpf] using hxy
          have hT := ihT AT B fun x hx y hy => by
            have hxA := Finset.mem_filter.mp hx
            have hxy := hsol x hxA.1 y hy
            simpa [CommProtocol.run, hxA.2] using hxy
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · dsimp only [MonoFormula.eval]
            cases hpx : p x with
            | false =>
                have hxF : x ∈ AF := Finset.mem_filter.mpr ⟨hx, by simp [hpx]⟩
                rw [hF.1 x hxF]; rfl
            | true =>
                have hxT : x ∈ AT := Finset.mem_filter.mpr ⟨hx, hpx⟩
                rw [hT.1 x hxT, Bool.or_true]
          · dsimp only [MonoFormula.eval]
            rw [hF.2 y hy, hT.2 y hy]; rfl
  | bob q onF onT ihF ihT =>
      intro A B hsol
      unfold commKWToMonoOn
      by_cases hA : A = ∅
      · simp only [hA, ↓reduceDIte]
        exact ⟨fun _ hx => by simp at hx, fun _ _ => rfl⟩
      · by_cases hB : B = ∅
        · simp only [hA, hB, ↓reduceDIte]
          exact ⟨fun _ _ => rfl, fun _ hy => by simp at hy⟩
        · simp only [hA, hB, ↓reduceDIte]
          let BF := B.filter fun y => !q y
          let BT := B.filter fun y => q y
          have hF := ihF A BF fun x hx y hy => by
            have hyB := Finset.mem_filter.mp hy
            have hxy := hsol x hx y hyB.1
            have hqf : q y = false := by simpa using hyB.2
            simpa [CommProtocol.run, hqf] using hxy
          have hT := ihT A BT fun x hx y hy => by
            have hyB := Finset.mem_filter.mp hy
            have hxy := hsol x hx y hyB.1
            simpa [CommProtocol.run, hyB.2] using hxy
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · dsimp only [MonoFormula.eval]
            rw [hF.1 x hx, hT.1 x hx]; rfl
          · dsimp only [MonoFormula.eval]
            cases hqy : q y with
            | false =>
                have hyF : y ∈ BF := Finset.mem_filter.mpr ⟨hy, by simp [hqy]⟩
                rw [hF.2 y hyF]; rfl
            | true =>
                have hyT : y ∈ BT := Finset.mem_filter.mpr ⟨hy, hqy⟩
                rw [hT.2 y hyT, Bool.and_false]

/-- Monotone Karchmer–Wigderson leaf-count equivalence: a monotone `CommProtocol` solving
`kwMonoRel` for `f` with `≤ s` leaves exists if and only if a `MonoFormula` of leaf size `≤ s`
computes `f`. -/
theorem kw_monotone_leafCount_iff {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) (s : Nat) :
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
        π.leafCount ≤ s ∧ π.SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel) ↔
      ∃ φ : MonoFormula n, monoLeafSize φ ≤ s ∧ ∀ x : Assignment n, φ.eval x = f x := by
  constructor
  · rintro ⟨π, hleaf, hsol⟩
    let A := (Finset.univ : Finset (Assignment n)).filter fun x => f x = true
    let B := (Finset.univ : Finset (Assignment n)).filter fun y => f y = false
    let φ := commKWToMonoOn A B π
    have hcorr := commKWToMonoOn_correct π A B fun x hx y hy => by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact hsol x y ⟨hx', hy'⟩
    refine ⟨φ, Nat.le_trans (commKWToMonoOn_leafSize_le π A B) hleaf, fun x => ?_⟩
    cases hfx : f x with
    | true => exact hcorr.1 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
    | false => exact hcorr.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
  · rintro ⟨φ, hleaf, hev⟩
    refine ⟨monoToCommKW hn φ, Nat.le_trans (monoToCommKW_leafCount_le hn φ) hleaf, ?_⟩
    intro x y ⟨hx, hy⟩
    rw [← hev x] at hx
    rw [← hev y] at hy
    exact monoToCommKW_correct hn φ x y hx hy

/-- Minimum monotone leaf size equals minimum leaf count over monotone KW protocols. -/
theorem kw_min_leafCount_eq_monoLeafSize {n : Nat} (hn : 0 < n) (f : Assignment n → Bool)
    (hf : IsMonotone f) :
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
        π.leafCount ≤ minMonoLeafSize f ∧
        π.SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel) ∧
      ∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
        π.SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel →
          minMonoLeafSize f ≤ π.leafCount := by
  constructor
  · obtain ⟨φ, hleaf, hev⟩ := minMonoLeafSize_achievable hf
    exact (kw_monotone_leafCount_iff hn f (minMonoLeafSize f)).mpr ⟨φ, by rw [hleaf], hev⟩
  · intro π hsol
    obtain ⟨φ, hleaf, hev⟩ :=
      (kw_monotone_leafCount_iff hn f π.leafCount).mp ⟨π, Nat.le_refl _, hsol⟩
    exact Nat.le_trans (minMonoLeafSize_le_leafSize φ hev) hleaf

/-- Single-hole monotone formula context for centroid extraction in Spira balancing. -/
inductive MonoCtx (n : Nat) : Type
  | hole
  | andL (c : MonoCtx n) (r : MonoFormula n)
  | andR (l : MonoFormula n) (c : MonoCtx n)
  | orL (c : MonoCtx n) (r : MonoFormula n)
  | orR (l : MonoFormula n) (c : MonoCtx n)

/-- Plugs a monotone subformula `ψ` into context `c`. -/
def MonoCtx.fill {n : Nat} : MonoCtx n → MonoFormula n → MonoFormula n
  | .hole, ψ => ψ
  | .andL c r, ψ => .and (c.fill ψ) r
  | .andR l c, ψ => .and l (c.fill ψ)
  | .orL c r, ψ => .or (c.fill ψ) r
  | .orR l c, ψ => .or l (c.fill ψ)

/-- Number of binary gates outside the hole of `c`. -/
def MonoCtx.gateCountOffset {n : Nat} : MonoCtx n → Nat
  | .hole => 0
  | .andL c r => c.gateCountOffset + monoGateCount r + 1
  | .andR l c => monoGateCount l + c.gateCountOffset + 1
  | .orL c r => c.gateCountOffset + monoGateCount r + 1
  | .orR l c => monoGateCount l + c.gateCountOffset + 1

/-- Binary gate count adds cleanly under context plugging. -/
theorem MonoCtx.gateCount_fill {n : Nat} (c : MonoCtx n) (ψ : MonoFormula n) :
    monoGateCount (c.fill ψ) = c.gateCountOffset + monoGateCount ψ := by
  induction c with
  | hole => simp [MonoCtx.fill, MonoCtx.gateCountOffset]
  | andL c r ih => simp [MonoCtx.fill, MonoCtx.gateCountOffset, monoGateCount, ih]; omega
  | andR l c ih => simp [MonoCtx.fill, MonoCtx.gateCountOffset, monoGateCount, ih]; omega
  | orL c r ih => simp [MonoCtx.fill, MonoCtx.gateCountOffset, monoGateCount, ih]; omega
  | orR l c ih => simp [MonoCtx.fill, MonoCtx.gateCountOffset, monoGateCount, ih]; omega

/-- Context evaluation is monotone in the plugged subformula's value. -/
theorem MonoCtx.fill_eval_mono {n : Nat} (c : MonoCtx n) (ψ₁ ψ₂ : MonoFormula n)
    (x : Assignment n) (h : ψ₁.eval x = true → ψ₂.eval x = true) :
    (c.fill ψ₁).eval x = true → (c.fill ψ₂).eval x = true := by
  induction c with
  | hole => exact h
  | andL c r ih =>
      simp only [MonoCtx.fill, MonoFormula.eval, Bool.and_eq_true]
      intro h1; exact ⟨ih h1.1, h1.2⟩
  | andR l c ih =>
      simp only [MonoCtx.fill, MonoFormula.eval, Bool.and_eq_true]
      intro h1; exact ⟨h1.1, ih h1.2⟩
  | orL c r ih =>
      simp only [MonoCtx.fill, MonoFormula.eval, Bool.or_eq_true]
      rintro (h1 | h2)
      · exact Or.inl (ih h1)
      · exact Or.inr h2
  | orR l c ih =>
      simp only [MonoCtx.fill, MonoFormula.eval, Bool.or_eq_true]
      rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (ih h2)

/-- Replacing a subformula evaluating to `b` by `.const b` preserves `c.fill`'s value. -/
theorem MonoCtx.fill_eval_eq_const {n : Nat} (c : MonoCtx n) (ψ : MonoFormula n)
    (x : Assignment n) (b : Bool) (hb : ψ.eval x = b) :
    (c.fill ψ).eval x = (c.fill (.const b)).eval x := by
  induction c with
  | hole => simpa [MonoCtx.fill, MonoFormula.eval] using hb
  | andL c r ih => simp [MonoCtx.fill, MonoFormula.eval, ih]
  | andR l c ih => simp [MonoCtx.fill, MonoFormula.eval, ih]
  | orL c r ih => simp [MonoCtx.fill, MonoFormula.eval, ih]
  | orR l c ih => simp [MonoCtx.fill, MonoFormula.eval, ih]

/-- Monotone Shannon identity across a 1-hole monotone context:
`c.fill ψ` is equivalent to `(ψ ∧ c.fill (.const true)) ∨ c.fill (.const false)`. -/
theorem monoCtx_fill_eval_decomp {n : Nat} (c : MonoCtx n) (ψ : MonoFormula n)
    (x : Assignment n) :
    (MonoFormula.or (.and ψ (c.fill (.const true))) (c.fill (.const false))).eval x =
      (c.fill ψ).eval x := by
  dsimp only [MonoFormula.eval]
  cases hψ : ψ.eval x with
  | false =>
      rw [Bool.false_and, Bool.false_or]
      exact (MonoCtx.fill_eval_eq_const c ψ x false hψ).symm
  | true =>
      rw [Bool.true_and, MonoCtx.fill_eval_eq_const c ψ x true hψ]
      by_cases hF : (c.fill (.const false)).eval x = true
      · have hT : (c.fill (.const true)).eval x = true :=
          MonoCtx.fill_eval_mono c (.const false) (.const true) x (fun h => by cases h) hF
        rw [hT, hF]; rfl
      · have hFf : (c.fill (.const false)).eval x = false := Bool.eq_false_iff.mpr hF
        rw [hFf, Bool.or_false]

/-- Walks down heavier binary-gate subtrees to extract a monotone centroid context-subformula pair. -/
def findMonoCentroidAux {n : Nat} (t : Nat) : MonoFormula n → MonoCtx n × MonoFormula n
  | .const b => (.hole, .const b)
  | .var i => (.hole, .var i)
  | .and l r =>
      if _ : t < monoGateCount l then
        let res := findMonoCentroidAux t l
        (.andL res.1 r, res.2)
      else if _ : t < monoGateCount r then
        let res := findMonoCentroidAux t r
        (.andR l res.1, res.2)
      else if monoGateCount r ≤ monoGateCount l then
        (.andL .hole r, l)
      else
        (.andR l .hole, r)
  | .or l r =>
      if _ : t < monoGateCount l then
        let res := findMonoCentroidAux t l
        (.orL res.1 r, res.2)
      else if _ : t < monoGateCount r then
        let res := findMonoCentroidAux t r
        (.orR l res.1, res.2)
      else if monoGateCount r ≤ monoGateCount l then
        (.orL .hole r, l)
      else
        (.orR l .hole, r)

/-- Soundness of `findMonoCentroidAux`: whenever `t < monoGateCount φ`, the returned `(c, ψ)`
satisfies `c.fill ψ = φ`, `monoGateCount ψ ≤ t`, and `t ≤ 2 * monoGateCount ψ`. -/
theorem findMonoCentroidAux_spec {n : Nat} (t : Nat) (φ : MonoFormula n)
    (ht : t < monoGateCount φ) :
    let res := findMonoCentroidAux t φ
    res.1.fill res.2 = φ ∧
    monoGateCount res.2 ≤ t ∧
    t ≤ 2 * monoGateCount res.2 := by
  induction φ with
  | const _ => simp [monoGateCount] at ht
  | var _ => simp [monoGateCount] at ht
  | and l r ihl ihr =>
      dsimp only [monoGateCount] at ht
      unfold findMonoCentroidAux
      split_ifs with htl htr hrl
      · have ih := ihl htl
        refine ⟨by simp [MonoCtx.fill, ih.1], ih.2.1, ih.2.2⟩
      · have ih := ihr htr
        refine ⟨by simp [MonoCtx.fill, ih.1], ih.2.1, ih.2.2⟩
      · dsimp only; refine ⟨rfl, Nat.le_of_not_lt htl, by omega⟩
      · dsimp only; refine ⟨rfl, Nat.le_of_not_lt htr, by omega⟩
  | or l r ihl ihr =>
      dsimp only [monoGateCount] at ht
      unfold findMonoCentroidAux
      split_ifs with htl htr hrl
      · have ih := ihl htl
        refine ⟨by simp [MonoCtx.fill, ih.1], ih.2.1, ih.2.2⟩
      · have ih := ihr htr
        refine ⟨by simp [MonoCtx.fill, ih.1], ih.2.1, ih.2.2⟩
      · dsimp only; refine ⟨rfl, Nat.le_of_not_lt htl, by omega⟩
      · dsimp only; refine ⟨rfl, Nat.le_of_not_lt htr, by omega⟩

/-- Balances any monotone formula `φ` once `2 ^ k * (monoGateCount φ - 1) < 3 ^ k`, producing an
equivalent monotone formula of depth at most `2 * k + 1`. -/
theorem mono_spira_balance_step {n : Nat} :
    ∀ (k : Nat) (φ : MonoFormula n),
      2 ^ k * (monoGateCount φ - 1) < 3 ^ k →
      ∃ ψ : MonoFormula n, (∀ x, ψ.eval x = φ.eval x) ∧ ψ.depth ≤ 2 * k + 1
  | 0, φ, hk => by
      have hg : monoGateCount φ ≤ 1 := by simp at hk; omega
      exact ⟨φ, fun _ => rfl, monoDepth_le_one_of_gateCount_le_one hg⟩
  | k + 1, φ, hk => by
      by_cases hg : monoGateCount φ ≤ 1
      · exact ⟨φ, fun _ => rfl, Nat.le_trans (monoDepth_le_one_of_gateCount_le_one hg) (by omega)⟩
      · have hg2 : 2 ≤ monoGateCount φ := by omega
        let t := (2 * monoGateCount φ) / 3
        have ht : t < monoGateCount φ := by omega
        let res := findMonoCentroidAux t φ
        have hspec := findMonoCentroidAux_spec t φ ht
        let c := res.1
        let ψ := res.2
        have hfill : c.fill ψ = φ := hspec.1
        have hψ_le : monoGateCount ψ ≤ t := hspec.2.1
        have hψ_ge : t ≤ 2 * monoGateCount ψ := hspec.2.2
        have hoffset_eq : c.gateCountOffset + monoGateCount ψ = monoGateCount φ := by
          rw [← c.gateCount_fill ψ, hfill]
        have h3ψ : 3 * (monoGateCount ψ - 1) ≤ 2 * (monoGateCount φ - 1) := by omega
        have h3off : 3 * (c.gateCountOffset - 1) ≤ 2 * (monoGateCount φ - 1) := by omega
        have hbound : ∀ g : Nat, 3 * (g - 1) ≤ 2 * (monoGateCount φ - 1) →
            2 ^ k * (g - 1) < 3 ^ k := by
          intro g hg_rel
          have hmul : 3 * (2 ^ k * (g - 1)) < 3 * 3 ^ k := by
            calc
              3 * (2 ^ k * (g - 1)) = 2 ^ k * (3 * (g - 1)) := by ring
              _ ≤ 2 ^ k * (2 * (monoGateCount φ - 1)) := Nat.mul_le_mul_left _ hg_rel
              _ = 2 ^ (k + 1) * (monoGateCount φ - 1) := by rw [Nat.pow_succ]; ring
              _ < 3 ^ (k + 1) := hk
              _ = 3 * 3 ^ k := by rw [Nat.pow_succ]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hψ_rec := mono_spira_balance_step k ψ (hbound _ h3ψ)
        have hT_rec := mono_spira_balance_step k (c.fill (.const true))
          (hbound _ (by simpa [MonoCtx.gateCount_fill, monoGateCount] using h3off))
        have hF_rec := mono_spira_balance_step k (c.fill (.const false))
          (hbound _ (by simpa [MonoCtx.gateCount_fill, monoGateCount] using h3off))
        obtain ⟨ψ', hψ'_ev, hψ'_dp⟩ := hψ_rec
        obtain ⟨T', hT'_ev, hT'_dp⟩ := hT_rec
        obtain ⟨F', hF'_ev, hF'_dp⟩ := hF_rec
        refine ⟨.or (.and ψ' T') F', fun x => ?_, ?_⟩
        · dsimp only [MonoFormula.eval]
          rw [hψ'_ev x, hT'_ev x, hF'_ev x]
          have hdec := monoCtx_fill_eval_decomp c ψ x
          dsimp only [MonoFormula.eval] at hdec
          rw [hdec, hfill]
        · dsimp only [MonoFormula.depth]
          omega

/-- **Constructive Monotone Spira Formula Balancing:** every monotone formula `φ` admits an
equivalent monotone formula `ψ` with `ψ.depth ≤ 4 * Nat.log2 (monoLeafSize φ) + 5`. -/
theorem mono_spira_balance {n : Nat} (φ : MonoFormula n) :
    ∃ ψ : MonoFormula n, (∀ x, ψ.eval x = φ.eval x) ∧
      ψ.depth ≤ 4 * Nat.log2 (monoLeafSize φ) + 5 := by
  let r := Nat.log2 (monoLeafSize φ) + 1
  have hlt : monoLeafSize φ < 2 ^ r := by
    dsimp only [r]
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) (monoLeafSize φ)
  have hg_lt : monoGateCount φ - 1 < 2 ^ r := by
    have := monoLeafSize_eq_gateCount_succ φ
    omega
  have hk_cond : 2 ^ (2 * r) * (monoGateCount φ - 1) < 3 ^ (2 * r) := by
    have h49 : 8 ^ r < 9 ^ r := Nat.pow_lt_pow_left (by omega) (by omega)
    calc
      2 ^ (2 * r) * (monoGateCount φ - 1) = (2 ^ 2) ^ r * (monoGateCount φ - 1) := by
        rw [Nat.pow_mul]
      _ < 4 ^ r * 2 ^ r := Nat.mul_lt_mul_of_pos_left hg_lt (Nat.pow_pos (by omega))
      _ = 8 ^ r := by rw [← Nat.mul_pow]
      _ < 9 ^ r := h49
      _ = (3 ^ 2) ^ r := by norm_num
      _ = 3 ^ (2 * r) := by rw [← Nat.pow_mul]
  obtain ⟨ψ, hev, hdp⟩ := mono_spira_balance_step (2 * r) φ hk_cond
  refine ⟨ψ, hev, ?_⟩
  have hr_def : r = Nat.log2 (monoLeafSize φ) + 1 := rfl
  omega

/-- Minimum monotone depth bounded logarithmically by minimum monotone leaf size. -/
theorem monoDepth_le_spira_log_leafSize {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotone f) :
    minMonoDepth f ≤ 4 * Nat.log2 (minMonoLeafSize f) + 5 := by
  obtain ⟨φ, hleaf, hcomp⟩ := minMonoLeafSize_achievable hf
  obtain ⟨ψ, hev, hdp⟩ := mono_spira_balance φ
  have hmin := minMonoDepth_le_depth ψ fun x => by rw [hev x, hcomp x]
  rw [← hleaf]
  exact Nat.le_trans hmin hdp

/-! ## Section 2: Block Matrix Equivalence & Maximal-Coordinate Unpredictability Conditioning -/

/-- Equivalence identifying `Assignment (m * k)` with `m`-tuples of `k`-bit block assignments. -/
def blockMatEquiv (m k : Nat) (hk : 0 < k) :
    Assignment (m * k) ≃ (Fin m → Assignment k) where
  toFun := blockSlice
  invFun := blockJoin hk
  left_inv x := blockJoin_blockSlice hk x
  right_inv X := funext (blockSlice_blockJoin hk X)

/-- Helper converting a `Bool`-valued block tuple match condition. -/
private def partialMatch {m k : Nat} (p : Fin m → Option (Assignment k))
    (X : Fin m → Assignment k) : Prop :=
  ∀ j : Fin m, match p j with
    | some v => X j = v
    | none => True

/-- Support coordinates fixed to `some v` by partial assignment `p`. -/
def supportMask {m k : Nat} (p : Fin m → Option (Assignment k)) : Finset (Fin m) :=
  Finset.univ.filter fun j => (p j).isSome

/-- Sub-collection of `S : Finset (Fin m → Assignment k)` consistent with partial block fixing `p`. -/
noncomputable def restrictPartial {m k : Nat} (S : Finset (Fin m → Assignment k))
    (p : Fin m → Option (Assignment k)) : Finset (Fin m → Assignment k) :=
  S.filter fun X => ∀ j : Fin m, match p j with
    | some v => X j = v
    | none => True

/-- Un-fixed (`none`) partial assignment leaves `S` unchanged. -/
@[simp]
theorem restrictPartial_none {m k : Nat} (S : Finset (Fin m → Assignment k)) :
    restrictPartial S (fun _ => none) = S := by
  ext X
  simp [restrictPartial]

/-- Support of the everywhere-`none` partial assignment is empty. -/
@[simp]
theorem supportMask_none {m k : Nat} :
    supportMask (fun _ : Fin m => (none : Option (Assignment k))) = ∅ := by
  ext j
  simp [supportMask]

/-- Updating an un-fixed coordinate `j ∉ supportMask p` inserts `j` into `supportMask`. -/
theorem supportMask_update {m k : Nat} (p : Fin m → Option (Assignment k))
    {j : Fin m} (hj : j ∉ supportMask p) (v : Assignment k) :
    supportMask (Function.update p j (some v)) = insert j (supportMask p) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [supportMask, Function.update]
  · simp [supportMask, Function.update, hij]

/-- Updating an un-fixed coordinate `j ∉ supportMask p` filters `restrictPartial` by `X j = v`. -/
theorem restrictPartial_update {m k : Nat} (S : Finset (Fin m → Assignment k))
    (p : Fin m → Option (Assignment k)) {j : Fin m} (hj : j ∉ supportMask p)
    (v : Assignment k) :
    restrictPartial S (Function.update p j (some v)) =
      (restrictPartial S p).filter (fun X => X j = v) := by
  have hpj : p j = none := by
    have hnot : ¬ (p j).isSome := by simpa [supportMask] using hj
    cases h : p j with
    | none => rfl
    | some _ => simp [h] at hnot
  ext X
  simp only [restrictPartial, Finset.mem_filter]
  constructor
  · rintro ⟨hXS, hmatch⟩
    refine ⟨⟨hXS, fun i => ?_⟩, ?_⟩
    · by_cases hij : i = j
      · subst hij; rw [hpj]; trivial
      · simpa [Function.update, hij] using hmatch i
    · simpa [Function.update] using hmatch j
  · rintro ⟨⟨hXS, hmatch⟩, hXjv⟩
    refine ⟨hXS, fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; simpa [Function.update] using hXjv
    · simpa [Function.update, hij] using hmatch i

/-- Upper bound on the number of block tuples agreeing with a partial fixing `p`: at most
`2 ^ ((m - (supportMask p).card) * k)`. -/
theorem card_restrictPartial_le {m k : Nat} (S : Finset (Fin m → Assignment k))
    (p : Fin m → Option (Assignment k)) :
    (restrictPartial S p).card * 2 ^ ((supportMask p).card * k) ≤ 2 ^ (m * k) := by
  let S' := (Finset.univ : Finset (Fin m → Assignment k)).filter fun X =>
    ∀ j : Fin m, match p j with | some v => X j = v | none => True
  have hsub : restrictPartial S p ⊆ S' := by
    intro X hX
    simp only [restrictPartial, Finset.mem_filter] at hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX.2⟩
  let allowed : ∀ j : Fin m, Finset (Assignment k) := fun j =>
    match p j with
    | some v => {v}
    | none => Finset.univ
  have hS'_eq : S' = Fintype.piFinset allowed := by
    ext X
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    cases h : p j <;> simp [allowed, h]
  have hcard_S' : S'.card = ∏ j : Fin m, (allowed j).card := by
    rw [hS'_eq, Fintype.card_piFinset]
  have hterm : ∀ j : Fin m, (allowed j).card * 2 ^ (if (p j).isSome then k else 0) = 2 ^ k := by
    intro j
    cases h : p j with
    | none =>
        have hcard : (Finset.univ : Finset (Assignment k)).card = 2 ^ k := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        simp [allowed, h, hcard]
    | some _ =>
        simp [allowed, h]
  have hprod : S'.card * ∏ j : Fin m, 2 ^ (if (p j).isSome then k else 0) = 2 ^ (m * k) := by
    rw [hcard_S', ← Finset.prod_mul_distrib]
    calc
      ∏ j : Fin m, (allowed j).card * 2 ^ (if (p j).isSome then k else 0)
        = ∏ _j : Fin m, 2 ^ k := Finset.prod_congr rfl fun j _ => hterm j
      _ = (2 ^ k) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ (m * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow_prod : ∏ j : Fin m, 2 ^ (if (p j).isSome then k else 0) =
      2 ^ ((supportMask p).card * k) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← Finset.sum_filter]
    simp only [supportMask, Finset.sum_const, smul_eq_mul]
  rw [hpow_prod] at hprod
  calc
    (restrictPartial S p).card * 2 ^ ((supportMask p).card * k)
      ≤ S'.card * 2 ^ ((supportMask p).card * k) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = 2 ^ (m * k) := hprod

/-- Peeling recursion for `exists_unpredictable_block_fixing`, inducting on remaining free blocks
`m - (supportMask p).card`. -/
private theorem peel_unpredictable_aux {m k : Nat} (S : Finset (Fin m → Assignment k))
    (d r : Nat) (hr : r ≤ k) :
    ∀ (fuel : Nat) (p : Fin m → Option (Assignment k)),
      m - (supportMask p).card ≤ fuel →
      2 ^ (m * k) ≤ 2 ^ (d + (supportMask p).card * r) * (restrictPartial S p).card →
      ∃ p' : Fin m → Option (Assignment k),
        (restrictPartial S p').Nonempty ∧
        (∀ X ∈ restrictPartial S p', X ∈ restrictPartial S p) ∧
        (supportMask p').card * (k - r) ≤ d ∧
        ∀ j ∉ supportMask p', ∀ v : Assignment k,
          2 ^ r * ((restrictPartial S p').filter (fun X => X j = v)).card <
            (restrictPartial S p').card
  | 0, p, hfuel, hinv => by
      have hfull : (supportMask p).card = m := by
        have hle : (supportMask p).card ≤ m := by
          simpa using Finset.card_le_univ (supportMask p)
        omega
      have hne : (restrictPartial S p).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, Finset.card_empty, Nat.mul_zero] at hinv
        exact absurd hinv (Nat.not_le_of_gt (Nat.pow_pos (by omega)))
      have hsub_le : (restrictPartial S p).card * 2 ^ ((supportMask p).card * k) ≤ 2 ^ (m * k) :=
        card_restrictPartial_le S p
      have hinv' : 2 ^ (m * k) ≤ (restrictPartial S p).card * 2 ^ (d + (supportMask p).card * r) := by
        simpa [Nat.mul_comm] using hinv
      have hpow_le : 2 ^ ((supportMask p).card * k) ≤ 2 ^ (d + (supportMask p).card * r) :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans hsub_le hinv') (Finset.card_pos.mpr hne)
      have hexp_le : (supportMask p).card * k ≤ d + (supportMask p).card * r :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
      have hjkr : (supportMask p).card * (k - r) ≤ d := by
        rw [Nat.mul_sub_left_distrib]
        have hle : (supportMask p).card * r ≤ (supportMask p).card * k :=
          Nat.mul_le_mul_left _ hr
        omega
      refine ⟨p, hne, fun _ hX => hX, hjkr, fun j hj => ?_⟩
      exfalso
      have hc : (supportMask p).card = m := hfull
      have hlt : (supportMask p).card < m := by
        have : supportMask p ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun h => hj (h.symm ▸ Finset.mem_univ j)
        simpa using Finset.card_lt_card this
      omega
  | fuel + 1, p, hfuel, hinv => by
      by_cases hex : ∃ j ∉ supportMask p, ∃ v : Assignment k,
          (restrictPartial S p).card ≤
            2 ^ r * ((restrictPartial S p).filter (fun X => X j = v)).card
      · obtain ⟨j, hj, v, hdense⟩ := hex
        let p1 := Function.update p j (some v)
        have hmask1 : supportMask p1 = insert j (supportMask p) := supportMask_update p hj v
        have hcard1 : (supportMask p1).card = (supportMask p).card + 1 := by
          rw [hmask1, Finset.card_insert_of_notMem hj]
        have hrest1 : restrictPartial S p1 = (restrictPartial S p).filter (fun X => X j = v) :=
          restrictPartial_update S p hj v
        have hfuel1 : m - (supportMask p1).card ≤ fuel := by omega
        have hinv1 : 2 ^ (m * k) ≤ 2 ^ (d + (supportMask p1).card * r) * (restrictPartial S p1).card := by
          rw [hcard1, hrest1]
          calc
            2 ^ (m * k) ≤ 2 ^ (d + (supportMask p).card * r) * (restrictPartial S p).card := hinv
            _ ≤ 2 ^ (d + (supportMask p).card * r) *
                (2 ^ r * ((restrictPartial S p).filter (fun X => X j = v)).card) :=
              Nat.mul_le_mul_left _ hdense
            _ = 2 ^ (d + ((supportMask p).card + 1) * r) *
                ((restrictPartial S p).filter (fun X => X j = v)).card := by
              rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.pow_add]; ring
        obtain ⟨p', hne', hsub', hjkr', hunpred'⟩ := peel_unpredictable_aux S d r hr fuel p1 hfuel1 hinv1
        refine ⟨p', hne', fun X hX => ?_, hjkr', hunpred'⟩
        have hX1 := hsub' X hX
        rw [hrest1] at hX1
        exact (Finset.mem_filter.mp hX1).1
      · push Not at hex
        have hne : (restrictPartial S p).Nonempty := by
          by_contra he
          rw [Finset.not_nonempty_iff_eq_empty] at he
          rw [he, Finset.card_empty, Nat.mul_zero] at hinv
          exact absurd hinv (Nat.not_le_of_gt (Nat.pow_pos (by omega)))
        have hsub_le : (restrictPartial S p).card * 2 ^ ((supportMask p).card * k) ≤ 2 ^ (m * k) :=
          card_restrictPartial_le S p
        have hinv' : 2 ^ (m * k) ≤ (restrictPartial S p).card * 2 ^ (d + (supportMask p).card * r) := by
          simpa [Nat.mul_comm] using hinv
        have hpow_le : 2 ^ ((supportMask p).card * k) ≤ 2 ^ (d + (supportMask p).card * r) :=
          Nat.le_of_mul_le_mul_left (Nat.le_trans hsub_le hinv') (Finset.card_pos.mpr hne)
        have hexp_le : (supportMask p).card * k ≤ d + (supportMask p).card * r :=
          (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
        have hjkr : (supportMask p).card * (k - r) ≤ d := by
          rw [Nat.mul_sub_left_distrib]
          have hle : (supportMask p).card * r ≤ (supportMask p).card * k :=
            Nat.mul_le_mul_left _ hr
          omega
        exact ⟨p, hne, fun _ hX => hX, hjkr, hex⟩

/-- **Maximal-Coordinate Conditioning Lemma (`exists_unpredictable_block_fixing`):**
Given any block-tuple set `S` of min-entropy deficiency at most `d` (`2 ^ (m * k) ≤ 2 ^ d * S.card`)
and unpredictability threshold `r ≤ k`, repeatedly conditioning on predictable coordinates yields
a partial assignment `p'` fixing `(supportMask p').card ≤ d / (k - r)` coordinates such that inside
`restrictPartial S p' ⊆ S`, every unfixed coordinate `j ∉ supportMask p'` has max block frequency
strictly less than `2 ^ (-r)`. -/
theorem exists_unpredictable_block_fixing {m k : Nat} (S : Finset (Fin m → Assignment k))
    (d r : Nat) (hr : r ≤ k) (hdef : 2 ^ (m * k) ≤ 2 ^ d * S.card) :
    ∃ p' : Fin m → Option (Assignment k),
      (restrictPartial S p').Nonempty ∧
      restrictPartial S p' ⊆ S ∧
      (supportMask p').card * (k - r) ≤ d ∧
      ∀ j ∉ supportMask p', ∀ v : Assignment k,
        2 ^ r * ((restrictPartial S p').filter (fun X => X j = v)).card <
          (restrictPartial S p').card := by
  have hinv : 2 ^ (m * k) ≤ 2 ^ (d + (supportMask (fun _ : Fin m =>
      (none : Option (Assignment k)))).card * r) *
      (restrictPartial S (fun _ => none)).card := by
    simpa using hdef
  obtain ⟨p', hne, hsub, hjkr, hunpred⟩ :=
    peel_unpredictable_aux S d r hr m (fun _ => none) (by simp) hinv
  exact ⟨p', hne, fun X hX => by simpa using hsub X hX, hjkr, hunpred⟩

/-- **Collision Evasion Outside Fixed Support (`exists_disjoint_outside_support`):**
If `S'` is nonempty, every coordinate `j ∉ supportMask p'` has frequency strictly below `2 ^ (-r)`
for `m ≤ 2 ^ r`, then for every target block tuple `Y` there exists `X ∈ S'` agreeing with `Y` on
no coordinate outside `supportMask p'`. -/
theorem exists_disjoint_outside_support {m k r : Nat}
    (S' : Finset (Fin m → Assignment k)) (J : Finset (Fin m))
    (hne : S'.Nonempty) (hmr : m ≤ 2 ^ r)
    (hunpred : ∀ j ∉ J, ∀ v : Assignment k, 2 ^ r * (S'.filter (fun X => X j = v)).card < S'.card)
    (Y : Fin m → Assignment k) :
    ∃ X ∈ S', ∀ j ∉ J, X j ≠ Y j := by
  let outside := Finset.univ \ J
  by_cases hout : outside = ∅
  · obtain ⟨X, hX⟩ := hne
    refine ⟨X, hX, fun j hj => ?_⟩
    have hjout : j ∈ outside := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hout] at hjout
    simp at hjout
  · have hout_ne : outside.Nonempty := Finset.nonempty_iff_ne_empty.mpr hout
    let bad := outside.biUnion fun j => S'.filter (fun X => X j = Y j)
    have hbad_mul : 2 ^ r * bad.card < 2 ^ r * S'.card := by
      have hcard_sum : bad.card ≤ ∑ j ∈ outside, (S'.filter (fun X => X j = Y j)).card :=
        Finset.card_biUnion_le
      calc
        2 ^ r * bad.card
          ≤ 2 ^ r * ∑ j ∈ outside, (S'.filter (fun X => X j = Y j)).card :=
            Nat.mul_le_mul_left _ hcard_sum
        _ = ∑ j ∈ outside, 2 ^ r * (S'.filter (fun X => X j = Y j)).card := by
            rw [Finset.mul_sum]
        _ < ∑ _j ∈ outside, S'.card := by
            apply Finset.sum_lt_sum_of_nonempty hout_ne
            intro j hj
            exact hunpred j (Finset.mem_sdiff.mp hj).2 (Y j)
        _ = outside.card * S'.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * S'.card := by
            apply Nat.mul_le_mul_right
            have hle : outside.card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_le_card (Finset.sdiff_subset)
            simpa using hle
        _ ≤ 2 ^ r * S'.card := Nat.mul_le_mul_right _ hmr
    have hbad_lt : bad.card < S'.card :=
      Nat.lt_of_mul_lt_mul_left hbad_mul
    have hbad_sub : bad ⊆ S' := by
      intro X hX
      obtain ⟨j, _, hjX⟩ := Finset.mem_biUnion.mp hX
      exact (Finset.mem_filter.mp hjX).1
    have hdiff_pos : 0 < (S' \ bad).card := by
      rw [Finset.card_sdiff_of_subset hbad_sub]
      omega
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hdiff_pos
    have hX' := Finset.mem_sdiff.mp hX
    refine ⟨X, hX'.1, fun j hj => ?_⟩
    intro heq
    apply hX'.2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩,
      Finset.mem_filter.mpr ⟨hX'.1, heq⟩⟩

/-! ## Section 3: Semi-Monotone Composed Relations (`mKW(f) ⋄ U_k` & `mKW(f) ⋄ R`) & GMWW Bounds -/

/-- Semi-monotone composed search relation `mKW(f) ⋄ R`: Alice holds `(a, X)` and Bob holds
`(b, Y)` under the monotone KW promise `f a = true ∧ f b = false`, and valid outputs `(j, w)`
must pick a coordinate `j` with `a j = true ∧ b j = false` solving `R (X j) (Y j) w`. -/
def semiMonoRelComp {m : Nat} {XDom YDom Out : Type}
    (R : XDom → YDom → Out → Prop)
    (ax : Assignment m × (Fin m → XDom)) (by_ : Assignment m × (Fin m → YDom))
    (o : Fin m × Out) : Prop :=
  ax.1 o.1 = true ∧ by_.1 o.1 = false ∧ R (ax.2 o.1) (by_.2 o.1) o.2

/-- Protocol correctness predicate for the semi-monotone composition `mKW(f) ⋄ R`. -/
def SolvesSemiMonoRelComp {m : Nat} {XDom YDom Out : Type}
    (f : Assignment m → Bool) (DomR : XDom → YDom → Prop) (R : XDom → YDom → Out → Prop)
    (p : CommProtocol (Assignment m × (Fin m → XDom)) (Assignment m × (Fin m → YDom))
      (Fin m × Out)) : Prop :=
  p.SolvesRel
    (fun ax by_ => (f ax.1 = true ∧ f by_.1 = false) ∧
      ∀ j : Fin m, ax.1 j = true → by_.1 j = false → DomR (ax.2 j) (by_.2 j))
    (semiMonoRelComp R)

/-- Sequential upper bound for `mKW(f) ⋄ R`: running `π_f` for `mKW(f)` then `p_R` on the output
coordinate solves `semiMonoRelComp f DomR R`. -/
theorem semiMonoRelComp_protocol_compose {m : Nat} {XDom YDom Out : Type}
    (f : Assignment m → Bool) (DomR : XDom → YDom → Prop) (R : XDom → YDom → Out → Prop)
    (π_f : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p_R : CommProtocol XDom YDom Out)
    (hf : π_f.SolvesRel (fun a b => f a = true ∧ f b = false) kwMonoRel)
    (hR : p_R.SolvesRel DomR R) :
    SolvesSemiMonoRelComp f DomR R (relCompProtocol π_f p_R) := by
  intro ax by_ ⟨hfab, hDom⟩
  have hrel := relComp_protocol_compose π_f p_R hf hR ax by_
    ⟨hfab, fun i hi => hDom i hi.1 hi.2⟩
  rcases hrel with ⟨hkw, hRi⟩
  exact ⟨hkw.1, hkw.2, hRi⟩

/-- Whenever `f` is monotone, any protocol solving `mKW(f) ⋄ KW(g)` automatically solves
`KW(blockComp f g)` (even though the converse fails by `strong_kw_comp_reduction_blocked`). -/
theorem kw_blockComp_reduces_to_semiMonoRelComp {m k : Nat}
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (p : CommProtocol (Assignment m × (Fin m → Assignment k))
      (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k))
    (hsol : SolvesSemiMonoRelComp f (fun _ _ => True) (kwRel g) p) :
    ∃ p' : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin (m * k)),
      p'.depth = p.depth ∧ p'.leafCount = p.leafCount ∧
      SolvesKW p' (blockComp f g) := by
  let pull : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k) :=
    p.pullback (fun x => (fun j => g (blockSlice x j), blockSlice x))
               (fun y => (fun j => g (blockSlice y j), blockSlice y))
  let p' : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin (m * k)) :=
    pull.mapOut (fun o => blockCoord o.1 o.2)
  refine ⟨p', ?_, ?_, fun x y hx hy => ?_⟩
  · simp [p', pull]
  · simp [p', pull]
  · have hyf : blockComp f g y = false := by
      simpa using hy
    let ax := (fun j => g (blockSlice x j), blockSlice x)
    let by_ := (fun j => g (blockSlice y j), blockSlice y)
    have hres := hsol ax by_ ⟨⟨hx, hyf⟩, fun _ _ _ => trivial⟩
    have hrun : pull.run x y = p.run ax by_ := by simp [pull, ax, by_]
    have hp'_run : p'.run x y = blockCoord (pull.run x y).1 (pull.run x y).2 := by
      simp [p']
    rw [hp'_run, hrun]
    have hx_bit : x (blockCoord (p.run ax by_).1 (p.run ax by_).2) =
        blockSlice x (p.run ax by_).1 (p.run ax by_).2 := by
      simp [blockSlice]
    have hy_bit : y (blockCoord (p.run ax by_).1 (p.run ax by_).2) =
        blockSlice y (p.run ax by_).1 (p.run ax by_).2 := by
      simp [blockSlice]
    rw [hx_bit, hy_bit]
    exact hres.2.2.2.2

/-- Semi-monotone composed universal relation `mKW(f) ⋄ U_k`: given `(X, a)` and `(Y, b)` under
`f a = true ∧ f b = false`, output either `some (j, i)` with `a j = true ∧ b j = false ∧ X j i ≠ Y j i`
or `none` witnessing `∃ j, a j = true ∧ b j = false ∧ X j = Y j`. -/
def semiMonoUnivRel {m : Nat} (f : Assignment m → Bool) (k : Nat)
    (ax by_ : (Fin m → Assignment k) × Assignment m) (o : Option (Fin m × Fin k)) : Prop :=
  match o with
  | some (j, i) => f ax.2 = true ∧ f by_.2 = false ∧ ax.2 j = true ∧ by_.2 j = false ∧
      ax.1 j i ≠ by_.1 j i
  | none => f ax.2 = true ∧ f by_.2 = false ∧
      ∃ j : Fin m, ax.2 j = true ∧ by_.2 j = false ∧ ax.1 j = by_.1 j

/-- Protocol correctness for the semi-monotone composed universal relation `mKW(f) ⋄ U_k`. -/
def SolvesSemiMonoUniv {m : Nat} (f : Assignment m → Bool) (k : Nat)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))) : Prop :=
  ∀ ax by_, f ax.2 = true → f by_.2 = false → semiMonoUnivRel f k ax by_ (p.run ax by_)

/-- Every protocol solving `mKW(f) ⋄ U_k` solves `KW(f) ⋄ U_k` (`compUnivRel`). -/
theorem semiMonoUnivRel_to_compUnivRel {m k : Nat} (f : Assignment m → Bool)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    ∀ ax by_, f ax.2 = true → f by_.2 = false →
      compUnivRel k ax by_ (p.run ax by_) := by
  intro ax by_ ha hb
  have h := hsol ax by_ ha hb
  cases ho : p.run ax by_ with
  | none =>
      rw [ho] at h
      rcases h with ⟨_, _, j, haj, hbj, hxy⟩
      refine ⟨j, ?_, hxy⟩
      rw [haj, hbj]; decide
  | some ji =>
      rw [ho] at h
      rcases h with ⟨_, _, haj, hbj, hdiff⟩
      exact hdiff

/-- Outer `0`-bit projection: solving `mKW(f) ⋄ U_k` (for `0 < m, 0 < k`) directly yields a
monotone KW protocol for `f` with the same depth and leaf count. -/
theorem semiMonoUnivRel_outer_proj {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (hf : IsMonotone f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    minMonoDepth f ≤ p.depth ∧ minMonoLeafSize f ≤ p.leafCount := by
  let XF : Fin m → Assignment k := fun _ => allFalseAssign k
  let YT : Fin m → Assignment k := fun _ => allTrueAssign k
  let p' : CommProtocol (Assignment m) (Assignment m) (Fin m) :=
    (p.pullback (fun a => (XF, a)) (fun b => (YT, b))).mapOut
      (fun o => match o with | some ji => ji.1 | none => ⟨0, hm⟩)
  have hp'_sol : p'.SolvesRel (fun a b => f a = true ∧ f b = false) kwMonoRel := by
    intro a b ⟨ha, hb⟩
    have h := hsol (XF, a) (YT, b) ha hb
    have hrun : p'.run a b =
        match p.run (XF, a) (YT, b) with | some ji => ji.1 | none => ⟨0, hm⟩ := by
      simp [p']
    rw [hrun]
    cases ho : p.run (XF, a) (YT, b) with
    | none =>
        rw [ho] at h
        rcases h with ⟨_, _, j, _, _, heq⟩
        have hfalse := congrFun heq ⟨0, hk⟩
        simp [XF, YT, allFalseAssign, allTrueAssign] at hfalse
    | some ji =>
        rw [ho] at h
        rcases h with ⟨_, _, haj, hbj, _⟩
        exact ⟨haj, hbj⟩
  have hdp : minMonoDepth f ≤ p'.depth := by
    obtain ⟨φ, hd, hcomp⟩ :=
      (kw_monotone_depth_iff hm f p'.depth).mp
        ⟨commToKWProtocol p', by rw [commToKWProtocol_depth], fun x y hx hy => by
          rw [commToKWProtocol_run]
          exact hp'_sol x y ⟨hx, by simpa using hy⟩⟩
    exact Nat.le_trans (minMonoDepth_le_depth φ hcomp) hd
  have hlf : minMonoLeafSize f ≤ p'.leafCount :=
    (kw_min_leafCount_eq_monoLeafSize hm f hf).2 p' hp'_sol
  have hp'_dp : p'.depth = p.depth := by simp [p']
  have hp'_lf : p'.leafCount = p.leafCount := by simp [p']
  exact ⟨hp'_dp ▸ hdp, hp'_lf ▸ hlf⟩

/-- Inner `0`-bit projection: whenever `f` is monotone and non-constant, solving `mKW(f) ⋄ U_k`
directly solves `U_k` with the same depth and leaf count, forcing `k ≤ p.depth` and
`2 ^ k ≤ p.leafCount`. -/
theorem semiMonoUnivRel_inner_proj {m k : Nat} (f : Assignment m → Bool)
    (hf : IsMonotone f) (hnc : NonConstant f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    k ≤ p.depth ∧ 2 ^ k ≤ p.leafCount := by
  let a₀ := allTrueAssign m
  let b₀ := allFalseAssign m
  have ha₀ : f a₀ = true := (isMonotone_nonConstant_extremes hf hnc).2
  have hb₀ : f b₀ = false := (isMonotone_nonConstant_extremes hf hnc).1
  let p' : CommProtocol (Assignment k) (Assignment k) (Option (Fin k)) :=
    (p.pullback (fun x => (fun _ => x, a₀)) (fun y => (fun _ => y, b₀))).mapOut
      (Option.map Prod.snd)
  have hp'_sol : ∀ x y : Assignment k, UnivRel k x y (p'.run x y) := by
    intro x y
    have h := hsol (fun _ => x, a₀) (fun _ => y, b₀) ha₀ hb₀
    have hrun : p'.run x y = Option.map Prod.snd (p.run (fun _ => x, a₀) (fun _ => y, b₀)) := by
      simp [p']
    rw [hrun]
    cases ho : p.run (fun _ => x, a₀) (fun _ => y, b₀) with
    | none =>
        rw [ho] at h
        rcases h with ⟨_, _, _, _, _, heq⟩
        exact heq
    | some ji =>
        rw [ho] at h
        rcases h with ⟨_, _, _, _, hdiff⟩
        exact hdiff
  have hdp : k ≤ p'.depth := univRel_depth_lb p' hp'_sol
  have hlf : 2 ^ k ≤ p'.leafCount := univRel_leafCount_lb p' hp'_sol
  have hp'_dp : p'.depth = p.depth := by simp [p']
  have hp'_lf : p'.leafCount = p.leafCount := by simp [p']
  exact ⟨hp'_dp ▸ hdp, hp'_lf ▸ hlf⟩

/-- Constructive deterministic protocol for the universal relation `U_k` checking coordinates
sequentially from `idx` up to `k`, with depth `2 * (k - idx)` and `≤ 2 ^ (k - idx + 2)` leaves. -/
def univRelUpperProtoAux (k idx : Nat) :
    CommProtocol (Assignment k) (Assignment k) (Option (Fin k)) :=
  if h : idx < k then
    let j : Fin k := ⟨idx, h⟩
    .alice (fun x => x j)
      (.bob (fun y => y j != false) (univRelUpperProtoAux k (idx + 1)) (.leaf (some j)))
      (.bob (fun y => y j != true) (univRelUpperProtoAux k (idx + 1)) (.leaf (some j)))
  else .leaf none
termination_by k - idx

/-- Depth of `univRelUpperProtoAux k idx` is at most `2 * (k - idx)`. -/
theorem univRelUpperProtoAux_depth_le (k idx : Nat) :
    (univRelUpperProtoAux k idx).depth ≤ 2 * (k - idx) := by
  unfold univRelUpperProtoAux
  split_ifs with h
  · have ih := univRelUpperProtoAux_depth_le k (idx + 1)
    simp only [CommProtocol.depth]
    omega
  · simp [CommProtocol.depth]
termination_by k - idx

/-- Leaf count of `univRelUpperProtoAux k idx` satisfies `leafCount + 2 ≤ 3 * 2 ^ (k - idx)`. -/
theorem univRelUpperProtoAux_leafCount_le (k idx : Nat) :
    (univRelUpperProtoAux k idx).leafCount + 2 ≤ 3 * 2 ^ (k - idx) := by
  unfold univRelUpperProtoAux
  split_ifs with h
  · have ih := univRelUpperProtoAux_leafCount_le k (idx + 1)
    simp only [CommProtocol.leafCount]
    have hpow : 2 ^ (k - idx) = 2 * 2 ^ (k - (idx + 1)) := by
      have : k - idx = (k - (idx + 1)) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega
  · simp [CommProtocol.leafCount]
    have hge : 1 ≤ 2 ^ (k - idx) := Nat.one_le_pow _ _ (by omega)
    omega
termination_by k - idx

/-- Depth of sequentially composed `relCompProtocol p1 p2` is at most `p1.depth + p2.depth`. -/
theorem relCompProtocol_depth_le_add {m : Nat} {XDom YDom Out : Type}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out) :
    (relCompProtocol p1 p2).depth ≤ p1.depth + p2.depth := by
  induction p1 with
  | leaf j =>
      simp only [relCompProtocol, CommProtocol.depth]
      have hpull : ∀ {A B A' B' C : Type} (fa : A' → A) (fb : B' → B) (q : CommProtocol A B C),
          (q.pullback fa fb).depth = q.depth := by
        intro A B A' B' C fa fb q
        induction q with
        | leaf _ => rfl
        | alice _ _ _ ih1 ih2 => simp [CommProtocol.pullback, CommProtocol.depth, ih1, ih2]
        | bob _ _ _ ih1 ih2 => simp [CommProtocol.pullback, CommProtocol.depth, ih1, ih2]
      have hmap : ∀ {A B C D : Type} (g : C → D) (q : CommProtocol A B C),
          (q.mapOut g).depth = q.depth := by
        intro A B C D g q
        induction q with
        | leaf _ => rfl
        | alice _ _ _ ih1 ih2 => simp [CommProtocol.mapOut, CommProtocol.depth, ih1, ih2]
        | bob _ _ _ ih1 ih2 => simp [CommProtocol.mapOut, CommProtocol.depth, ih1, ih2]
      rw [hmap, hpull]; omega
  | alice pred onF onT ihF ihT =>
      simp only [relCompProtocol, CommProtocol.depth]
      omega
  | bob pred onF onT ihF ihT =>
      simp only [relCompProtocol, CommProtocol.depth]
      omega

/-- Leaf count of `relCompProtocol p1 p2` is at most `p1.leafCount * p2.leafCount`. -/
theorem relCompProtocol_leafCount_le_mul {m : Nat} {XDom YDom Out : Type}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out) :
    (relCompProtocol p1 p2).leafCount ≤ p1.leafCount * p2.leafCount := by
  induction p1 with
  | leaf j =>
      simp only [relCompProtocol, CommProtocol.leafCount, Nat.one_mul]
      have hpull : ∀ {A B A' B' C : Type} (fa : A' → A) (fb : B' → B) (q : CommProtocol A B C),
          (q.pullback fa fb).leafCount = q.leafCount := by
        intro A B A' B' C fa fb q
        induction q with
        | leaf _ => rfl
        | alice _ _ _ ih1 ih2 => simp [CommProtocol.pullback, CommProtocol.leafCount, ih1, ih2]
        | bob _ _ _ ih1 ih2 => simp [CommProtocol.pullback, CommProtocol.leafCount, ih1, ih2]
      have hmap : ∀ {A B C D : Type} (g : C → D) (q : CommProtocol A B C),
          (q.mapOut g).leafCount = q.leafCount := by
        intro A B C D g q
        induction q with
        | leaf _ => rfl
        | alice _ _ _ ih1 ih2 => simp [CommProtocol.mapOut, CommProtocol.leafCount, ih1, ih2]
        | bob _ _ _ ih1 ih2 => simp [CommProtocol.mapOut, CommProtocol.leafCount, ih1, ih2]
      rw [hmap, hpull]
  | alice pred onF onT ihF ihT =>
      simp only [relCompProtocol, CommProtocol.leafCount, Nat.add_mul]
      exact Nat.add_le_add ihF ihT
  | bob pred onF onT ihF ihT =>
      simp only [relCompProtocol, CommProtocol.leafCount, Nat.add_mul]
      exact Nat.add_le_add ihF ihT

/-- Correctness of `univRelUpperProtoAux`: if `x` and `y` agree on `< idx`, it solves `UnivRel k`. -/
theorem univRelUpperProtoAux_correct (k idx : Nat) (x y : Assignment k)
    (hpre : ∀ j : Fin k, j.val < idx → x j = y j) :
    UnivRel k x y ((univRelUpperProtoAux k idx).run x y) := by
  unfold univRelUpperProtoAux
  split_ifs with h
  · simp only [CommProtocol.run]
    by_cases hx : x ⟨idx, h⟩ = true
    · simp only [hx, ↓reduceIte]
      by_cases hy : (y ⟨idx, h⟩ != true) = true
      · simp only [hy, ↓reduceIte]
        have hne : x ⟨idx, h⟩ ≠ y ⟨idx, h⟩ := by
          cases hy0 : y ⟨idx, h⟩ <;> simp_all
        exact hne
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]
        have heq : x ⟨idx, h⟩ = y ⟨idx, h⟩ := by
          cases hy0 : y ⟨idx, h⟩ <;> simp_all
        refine univRelUpperProtoAux_correct k (idx + 1) x y fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
        · exact hpre j hjlt
        · have hjidx : j = ⟨idx, h⟩ := Fin.ext hjeq
          exact hjidx ▸ heq
    · have hxf : x ⟨idx, h⟩ = false := Bool.eq_false_iff.mpr hx
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      by_cases hy : (y ⟨idx, h⟩ != false) = true
      · simp only [hy, ↓reduceIte]
        have hne : x ⟨idx, h⟩ ≠ y ⟨idx, h⟩ := by
          cases hy0 : y ⟨idx, h⟩ <;> simp_all
        exact hne
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]
        have heq : x ⟨idx, h⟩ = y ⟨idx, h⟩ := by
          cases hy0 : y ⟨idx, h⟩ <;> simp_all
        refine univRelUpperProtoAux_correct k (idx + 1) x y fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
        · exact hpre j hjlt
        · have hjidx : j = ⟨idx, h⟩ := Fin.ext hjeq
          exact hjidx ▸ heq
  · funext j
    exact hpre j (by omega)
termination_by k - idx

/-- Sequential composition upper bound for `mKW(f) ⋄ U_k` when `f` is solved by `π_f`. -/
theorem semiMonoUniv_upper_bound {m k : Nat} (f : Assignment m → Bool)
    (π_f : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (hf : π_f.SolvesRel (fun a b => f a = true ∧ f b = false) kwMonoRel) :
    ∃ p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)),
      SolvesSemiMonoUniv f k p ∧ p.depth ≤ π_f.depth + 2 * k ∧
      p.leafCount ≤ π_f.leafCount * 2 ^ (k + 2) := by
  let p_u := univRelUpperProtoAux k 0
  let raw := relCompProtocol π_f p_u
  let p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)) :=
    (raw.pullback (fun ax => (ax.2, ax.1)) (fun by_ => (by_.2, by_.1))).mapOut
      (fun ji => Option.map (fun i => (ji.1, i)) ji.2)
  have hcomp := relComp_protocol_compose π_f p_u hf
    (fun x y (_ : True) => univRelUpperProtoAux_correct k 0 x y (fun j hj => by omega))
  refine ⟨p, ?_, ?_, ?_⟩
  · intro ax by_ ha hb
    have hrel := hcomp (ax.2, ax.1) (by_.2, by_.1) ⟨⟨ha, hb⟩, fun _ _ => trivial⟩
    have hp_run : p.run ax by_ =
        Option.map (fun i => ((raw.run (ax.2, ax.1) (by_.2, by_.1)).1, i))
          (raw.run (ax.2, ax.1) (by_.2, by_.1)).2 := by
      simp [p]
    rw [hp_run]
    dsimp only [raw, relComp] at hrel ⊢
    cases ho : ((relCompProtocol π_f p_u).run (ax.2, ax.1) (by_.2, by_.1)).2 with
    | none =>
        have hrel2 := hrel.2
        rw [ho] at hrel2
        exact ⟨ha, hb, ((relCompProtocol π_f p_u).run (ax.2, ax.1) (by_.2, by_.1)).1,
          hrel.1.1, hrel.1.2, hrel2⟩
    | some i =>
        have hrel2 := hrel.2
        rw [ho] at hrel2
        exact ⟨ha, hb, hrel.1.1, hrel.1.2, hrel2⟩
  · have hdp_u : p_u.depth ≤ 2 * k := by
      simpa using univRelUpperProtoAux_depth_le k 0
    have hdp_raw : raw.depth ≤ π_f.depth + p_u.depth :=
      relCompProtocol_depth_le_add π_f p_u
    have hdp_p : p.depth = raw.depth := by simp [p]
    omega
  · have hlf_u : p_u.leafCount ≤ 2 ^ (k + 2) := by
      have h : p_u.leafCount + 2 ≤ 3 * 2 ^ k := by
        simpa only [Nat.sub_zero] using univRelUpperProtoAux_leafCount_le k 0
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; norm_num; ring
      omega
    have hlf_raw : raw.leafCount ≤ π_f.leafCount * p_u.leafCount :=
      relCompProtocol_leafCount_le_mul π_f p_u
    have hlf_p : p.leafCount = raw.leafCount := by simp [p]
    rw [hlf_p]
    exact Nat.le_trans hlf_raw (Nat.mul_le_mul_left _ hlf_u)

/-! ## Section 3b: Deficiency-Based GMWW Composition Lower Bounds for `mKW(f) ⋄ U_k` & `KW(f) ⋄ U_k` -/

/-- Relaxed universal-relation core predicate requiring `X j i ≠ Y j i` on `some (j, i)`
and `bitRel (a j) (b j) = true ∧ X j = Y j` on `none`, satisfied by both `SolvesGenUniv`
and `SolvesCompUnivRel`. -/
private def SolvesGenUnivCore {m : Nat} (A₀ B₀ : Finset (Assignment m))
    (bitRel : Bool → Bool → Bool) (k : Nat)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))) : Prop :=
  ∀ X Y : Fin m → Assignment k, ∀ a ∈ A₀, ∀ b ∈ B₀,
    match p.run (X, a) (Y, b) with
    | some (j, i) => X j i ≠ Y j i
    | none => ∃ j : Fin m, bitRel (a j) (b j) = true ∧ X j = Y j

/-- Generic predicate asserting that `p` solves `(A₀ × B₀) ⋄ U_k` with coordinate relation `bitRel`
comparing `a j` and `b j`. Unifies `mKW(f) ⋄ U_k` (`a && !b`) and `KW(f) ⋄ U_k` (`a != b`). -/
def SolvesGenUniv {m : Nat} (A₀ B₀ : Finset (Assignment m))
    (bitRel : Bool → Bool → Bool) (k : Nat)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))) : Prop :=
  ∀ X Y : Fin m → Assignment k, ∀ a ∈ A₀, ∀ b ∈ B₀,
    match p.run (X, a) (Y, b) with
    | some (j, i) => bitRel (a j) (b j) = true ∧ X j i ≠ Y j i
    | none => ∃ j : Fin m, bitRel (a j) (b j) = true ∧ X j = Y j

/-- Sequential Bob search testing `bitRel (v s).2 (b (v s).1)` across `s : Fin t₀`. -/
def bobTestVecProto {m t₀ : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool)
    (v : Fin t₀ → Fin m × Bool) : Nat → CommProtocol (Assignment m) (Assignment m) (Fin m)
  | 0 => .leaf ⟨0, hm⟩
  | n + 1 =>
      if h : n < t₀ then
        let s : Fin t₀ := ⟨n, h⟩
        .bob (fun b => bitRel (v s).2 (b (v s).1))
          (bobTestVecProto hm bitRel v n)
          (.leaf (v s).1)
      else bobTestVecProto hm bitRel v n

/-- Leaf count of `bobTestVecProto` is at most `max n 1`. -/
theorem bobTestVecProto_leafCount_le {m t₀ : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool)
    (v : Fin t₀ → Fin m × Bool) :
    ∀ n : Nat, (bobTestVecProto hm bitRel v n).leafCount ≤ n + 1
  | 0 => by simp [bobTestVecProto, CommProtocol.leafCount]
  | n + 1 => by
      have ih := bobTestVecProto_leafCount_le hm bitRel v n
      unfold bobTestVecProto
      split_ifs
      · simp only [CommProtocol.leafCount]; omega
      · omega

/-- Correctness of `bobTestVecProto`: if some `s < n` (`s : Fin t₀`) satisfies
`bitRel (v s).2 (b (v s).1) = true`, then `bobTestVecProto` outputs `j` with `∃ s', j = (v s').1`
and `bitRel (v s').2 (b j) = true`. -/
theorem bobTestVecProto_correct {m t₀ : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool)
    (v : Fin t₀ → Fin m × Bool) (a b : Assignment m) :
    ∀ n : Nat,
      (∃ s : Fin t₀, s.val < n ∧ bitRel (v s).2 (b (v s).1) = true) →
      ∃ s' : Fin t₀, (bobTestVecProto hm bitRel v n).run a b = (v s').1 ∧
        bitRel (v s').2 (b (v s').1) = true
  | 0, ⟨_, hlt, _⟩ => by omega
  | n + 1, ⟨s, hlt, hs⟩ => by
      by_cases hn : n < t₀
      · simp only [bobTestVecProto, hn, ↓reduceDIte, CommProtocol.run]
        by_cases htest : bitRel (v ⟨n, hn⟩).2 (b (v ⟨n, hn⟩).1) = true
        · simp only [htest, ↓reduceIte]
          exact ⟨⟨n, hn⟩, rfl, htest⟩
        · simp only [htest, Bool.false_eq_true, ↓reduceIte]
          have hsn : s.val ≠ n := fun heq => by
            have hseq : s = ⟨n, hn⟩ := Fin.ext heq
            rw [hseq] at hs; exact htest hs
          exact bobTestVecProto_correct hm bitRel v a b n ⟨s, by omega, hs⟩
      · simp only [bobTestVecProto, hn, ↓reduceDIte]
        exact bobTestVecProto_correct hm bitRel v a b n ⟨s, by omega, hs⟩

/-- Brute-force Alice-sends-`a` then Bob-finds-`j` protocol over `A₀ × B₀` (`≤ (m + 1) * 2 ^ m`
leaves). -/
def bruteForceAssignProtoAux {m : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool) :
    Nat → Assignment m → CommProtocol (Assignment m) (Assignment m) (Fin m)
  | 0, acc =>
      let v : Fin m → Fin m × Bool := fun j => (j, acc j)
      bobTestVecProto hm bitRel v m
  | idx + 1, acc =>
      if h : idx < m then
        let j : Fin m := ⟨idx, h⟩
        .alice (fun a => a j)
          (bruteForceAssignProtoAux hm bitRel idx (Function.update acc j false))
          (bruteForceAssignProtoAux hm bitRel idx (Function.update acc j true))
      else bruteForceAssignProtoAux hm bitRel idx acc

/-- Leaf count bound for `bruteForceAssignProtoAux`. -/
theorem bruteForceAssignProtoAux_leafCount_le {m : Nat} (hm : 0 < m)
    (bitRel : Bool → Bool → Bool) :
    ∀ (idx : Nat) (acc : Assignment m),
      (bruteForceAssignProtoAux hm bitRel idx acc).leafCount ≤ (m + 1) * 2 ^ idx
  | 0, acc => by
      simpa [bruteForceAssignProtoAux] using bobTestVecProto_leafCount_le hm bitRel (fun j => (j, acc j)) m
  | idx + 1, acc => by
      unfold bruteForceAssignProtoAux
      split_ifs with h
      · simp only [CommProtocol.leafCount]
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
        have h1 : (bruteForceAssignProtoAux hm bitRel idx
            (Function.update acc ⟨idx, h⟩ false)).leafCount ≤ (m + 1) * 2 ^ idx :=
          bruteForceAssignProtoAux_leafCount_le hm bitRel idx _
        have h2 : (bruteForceAssignProtoAux hm bitRel idx
            (Function.update acc ⟨idx, h⟩ true)).leafCount ≤ (m + 1) * 2 ^ idx :=
          bruteForceAssignProtoAux_leafCount_le hm bitRel idx _
        omega
      · have hle : (m + 1) * 2 ^ idx ≤ (m + 1) * 2 ^ (idx + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx))
        exact Nat.le_trans (bruteForceAssignProtoAux_leafCount_le hm bitRel idx acc) hle

/-- Correctness of `bruteForceAssignProtoAux`: when `acc` agrees with `a` on coordinates `≥ idx`,
it finds `j` with `bitRel (a j) (b j) = true` whenever one exists. -/
theorem bruteForceAssignProtoAux_correct {m : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool) :
    ∀ (idx : Nat) (acc a b : Assignment m),
      (∀ j : Fin m, idx ≤ j.val → acc j = a j) →
      (∃ j : Fin m, bitRel (a j) (b j) = true) →
      bitRel (a ((bruteForceAssignProtoAux hm bitRel idx acc).run a b))
        (b ((bruteForceAssignProtoAux hm bitRel idx acc).run a b)) = true
  | 0, acc, a, b, hacc, ⟨j, hj⟩ => by
      have hacca : acc = a := funext fun i => hacc i (Nat.zero_le _)
      let v : Fin m → Fin m × Bool := fun i => (i, acc i)
      obtain ⟨s', hrun, hs'⟩ :=
        bobTestVecProto_correct hm bitRel v a b m ⟨j, j.isLt, by simpa [v, hacca] using hj⟩
      dsimp only [bruteForceAssignProtoAux]
      rw [hrun]
      simpa [v, hacca] using hs'
  | idx + 1, acc, a, b, hacc, hfeas => by
      unfold bruteForceAssignProtoAux
      split_ifs with h
      · simp only [CommProtocol.run]
        by_cases ha : a ⟨idx, h⟩ = true
        · simp only [ha, ↓reduceIte]
          refine bruteForceAssignProtoAux_correct hm bitRel idx
            (Function.update acc ⟨idx, h⟩ true) a b (fun j hj => ?_) hfeas
          by_cases hji : j.val = idx
          · have hjeq : j = ⟨idx, h⟩ := Fin.ext hji
            subst hjeq; simp [Function.update, ha]
          · have hji_gt : idx + 1 ≤ j.val := by omega
            have hne : j ≠ ⟨idx, h⟩ := fun heq => hji (congrArg Fin.val heq)
            simp [Function.update, hne, hacc j hji_gt]
        · have haf : a ⟨idx, h⟩ = false := Bool.eq_false_iff.mpr ha
          simp only [ha, Bool.false_eq_true, ↓reduceIte]
          refine bruteForceAssignProtoAux_correct hm bitRel idx
            (Function.update acc ⟨idx, h⟩ false) a b (fun j hj => ?_) hfeas
          by_cases hji : j.val = idx
          · have hjeq : j = ⟨idx, h⟩ := Fin.ext hji
            subst hjeq; simp [Function.update, haf]
          · have hji_gt : idx + 1 ≤ j.val := by omega
            have hne : j ≠ ⟨idx, h⟩ := fun heq => hji (congrArg Fin.val heq)
            simp [Function.update, hne, hacc j hji_gt]
      · refine bruteForceAssignProtoAux_correct hm bitRel idx acc a b (fun j hj => ?_) hfeas
        exfalso
        have := j.isLt
        omega

/-- Alice branches on membership of a finite list of candidate values `xs : List α` (`proj a ∈ xs`),
creating at most `max xs.length 1` leaves. -/
def aliceSplitList {m : Nat} {α : Type} [DecidableEq α] (hm : 0 < m)
    (proj : Assignment m → α) (cont : α → CommProtocol (Assignment m) (Assignment m) (Fin m))
    (curA : Finset (Assignment m)) : List α → CommProtocol (Assignment m) (Assignment m) (Fin m)
  | [] => .leaf ⟨0, hm⟩
  | [x] => cont x
  | x :: xs =>
      let A1 := curA.filter fun a => decide (proj a = x)
      let A2 := curA.filter fun a => decide (proj a ≠ x)
      if A1 = ∅ then aliceSplitList hm proj cont A2 xs
      else if A2 = ∅ then cont x
      else .alice (fun a => decide (proj a = x)) (aliceSplitList hm proj cont A2 xs) (cont x)

/-- Leaf count of `aliceSplitList` when `cont` branches all have leaf count at most `B` (`1 ≤ B`). -/
theorem aliceSplitList_leafCount_le {m : Nat} {α : Type} [DecidableEq α] (hm : 0 < m)
    (proj : Assignment m → α) (cont : α → CommProtocol (Assignment m) (Assignment m) (Fin m))
    (B : Nat) (hB1 : 1 ≤ B) (hcont : ∀ x, (cont x).leafCount ≤ B) :
    ∀ (xs : List α) (curA : Finset (Assignment m)),
      (aliceSplitList hm proj cont curA xs).leafCount ≤ max xs.length 1 * B
  | [], curA => by
      simp only [aliceSplitList, CommProtocol.leafCount, List.length_nil]
      simpa using hB1
  | [x], curA => by
      simp only [aliceSplitList, List.length_singleton]
      simpa using hcont x
  | x :: y :: rest, curA => by
      have ih := aliceSplitList_leafCount_le hm proj cont B hB1 hcont (y :: rest)
        (curA.filter fun a => decide (proj a ≠ x))
      simp only [aliceSplitList]
      split_ifs
      · refine Nat.le_trans ih (Nat.mul_le_mul_right B ?_)
        simp
      · refine Nat.le_trans (hcont x) ?_
        exact Nat.le_mul_of_pos_left B (by simp)
      · simp only [CommProtocol.leafCount]
        simp only [List.length_cons] at ih ⊢
        have hlen1 : max (rest.length + 1) 1 = rest.length + 1 := by omega
        have hlen2 : max (rest.length + 1 + 1) 1 = rest.length + 2 := by omega
        rw [hlen1] at ih
        rw [hlen2, Nat.succ_mul]
        exact Nat.add_le_add ih (hcont x)

/-- Correctness of `aliceSplitList`: whenever `a ∈ curA` and `proj a ∈ xs`, `aliceSplitList`
executes `cont (proj a)`. -/
theorem aliceSplitList_run {m : Nat} {α : Type} [DecidableEq α] (hm : 0 < m)
    (proj : Assignment m → α) (cont : α → CommProtocol (Assignment m) (Assignment m) (Fin m)) :
    ∀ (xs : List α) (curA : Finset (Assignment m)) (a b : Assignment m),
      a ∈ curA → proj a ∈ xs →
      (aliceSplitList hm proj cont curA xs).run a b = (cont (proj a)).run a b
  | [], curA, a, b, _, hmem => by cases hmem
  | [x], curA, a, b, _, hmem => by
      rcases List.mem_singleton.mp hmem with rfl
      rfl
  | x :: y :: rest, curA, a, b, ha, hmem => by
      simp only [aliceSplitList]
      by_cases h1 : (curA.filter fun a' => decide (proj a' = x)) = ∅
      · simp only [h1, ↓reduceIte]
        have hne : proj a ≠ x := by
          intro heq
          have ha1 : a ∈ curA.filter fun a' => decide (proj a' = x) :=
            Finset.mem_filter.mpr ⟨ha, decide_eq_true heq⟩
          rw [h1] at ha1; simp at ha1
        have hmem' : proj a ∈ y :: rest := by
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact absurd heq hne
          · exact hrest
        exact aliceSplitList_run hm proj cont (y :: rest)
          (curA.filter fun a' => decide (proj a' ≠ x)) a b
          (Finset.mem_filter.mpr ⟨ha, decide_eq_true hne⟩) hmem'
      · by_cases h2 : (curA.filter fun a' => decide (proj a' ≠ x)) = ∅
        · simp only [h1, h2, ↓reduceIte]
          have heq : proj a = x := by
            by_contra hne
            have ha2 : a ∈ curA.filter fun a' => decide (proj a' ≠ x) :=
              Finset.mem_filter.mpr ⟨ha, decide_eq_true hne⟩
            rw [h2] at ha2; simp at ha2
          rw [heq]
        · simp only [h1, h2, ↓reduceIte, CommProtocol.run]
          by_cases hax : proj a = x
          · simp only [decide_eq_true hax, ↓reduceIte]
            rw [hax]
          · simp only [decide_eq_false hax, Bool.false_eq_true, ↓reduceIte]
            have hmem' : proj a ∈ y :: rest := by
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact absurd heq hax
              · exact hrest
            exact aliceSplitList_run hm proj cont (y :: rest)
              (curA.filter fun a' => decide (proj a' ≠ x)) a b
              (Finset.mem_filter.mpr ⟨ha, decide_eq_true hax⟩) hmem'

/-- Alice transmits `t₀` coordinate-bit pairs `vecA a : Fin t₀ → (Fin m × Bool)` sequentially,
then hands off to `bobTestVecProto` at the fixed leaf tuple `v`. -/
def sendVecAndSolve {m : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool) (t₀ : Nat)
    (vecA : Assignment m → Fin t₀ → Fin m × Bool) :
    (idx : Nat) → Finset (Assignment m) → (Fin t₀ → Fin m × Bool) →
    CommProtocol (Assignment m) (Assignment m) (Fin m)
  | 0, _, acc => bobTestVecProto hm bitRel acc t₀
  | idx + 1, curA, acc =>
      if h : idx < t₀ then
        let s : Fin t₀ := ⟨idx, h⟩
        let pairs : List (Fin m × Bool) :=
          (List.finRange m).flatMap fun j => [(j, false), (j, true)]
        aliceSplitList hm (fun a => vecA a s)
          (fun jb => sendVecAndSolve hm bitRel t₀ vecA idx
            (curA.filter fun a => decide (vecA a s = jb)) (Function.update acc s jb))
          curA pairs
      else sendVecAndSolve hm bitRel t₀ vecA idx curA acc

/-- Leaf count bound for `sendVecAndSolve`: at most `(2 * m) ^ idx * (t₀ + 1)`. -/
theorem sendVecAndSolve_leafCount_le {m : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool)
    (t₀ : Nat) (vecA : Assignment m → Fin t₀ → Fin m × Bool) :
    ∀ (idx : Nat) (curA : Finset (Assignment m)) (acc : Fin t₀ → Fin m × Bool),
      (sendVecAndSolve hm bitRel t₀ vecA idx curA acc).leafCount ≤ (2 * m) ^ idx * (t₀ + 1)
  | 0, curA, acc => by
      simpa [sendVecAndSolve] using bobTestVecProto_leafCount_le hm bitRel acc t₀
  | idx + 1, curA, acc => by
      unfold sendVecAndSolve
      split_ifs with h
      · let pairs : List (Fin m × Bool) :=
          (List.finRange m).flatMap fun j => [(j, false), (j, true)]
        have hpairs_len : pairs.length = 2 * m := by
          simp [pairs, List.length_flatMap, List.length_finRange, Nat.mul_comm]
        have hB1 : 1 ≤ (2 * m) ^ idx * (t₀ + 1) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
        have ih_cont : ∀ jb : Fin m × Bool,
            (sendVecAndSolve hm bitRel t₀ vecA idx
              (curA.filter fun a => decide (vecA a ⟨idx, h⟩ = jb))
              (Function.update acc ⟨idx, h⟩ jb)).leafCount ≤ (2 * m) ^ idx * (t₀ + 1) :=
          fun jb => sendVecAndSolve_leafCount_le hm bitRel t₀ vecA idx _ _
        have hsplit := aliceSplitList_leafCount_le hm (fun a => vecA a ⟨idx, h⟩)
          (fun jb => sendVecAndSolve hm bitRel t₀ vecA idx
            (curA.filter fun a => decide (vecA a ⟨idx, h⟩ = jb))
            (Function.update acc ⟨idx, h⟩ jb))
          ((2 * m) ^ idx * (t₀ + 1)) hB1 ih_cont pairs curA
        have hmax : max pairs.length 1 = 2 * m := by rw [hpairs_len]; omega
        rw [hmax] at hsplit
        calc
          _ ≤ 2 * m * ((2 * m) ^ idx * (t₀ + 1)) := hsplit
          _ = (2 * m) ^ (idx + 1) * (t₀ + 1) := by rw [Nat.pow_succ']; ring
      · have ih := sendVecAndSolve_leafCount_le hm bitRel t₀ vecA idx curA acc
        have hm1 : 1 ≤ 2 * m := by omega
        calc
          _ ≤ (2 * m) ^ idx * (t₀ + 1) := ih
          _ ≤ (2 * m) ^ (idx + 1) * (t₀ + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm1 (Nat.le_succ _))

/-- Correctness of `sendVecAndSolve`: if `acc` agrees with `vecA a` on indices `≥ idx` and every
`a ∈ curA` works with `b` via one of the entries of `vecA a`, then `sendVecAndSolve` outputs a
valid coordinate `j` with `bitRel (a j) (b j) = true`. -/
theorem sendVecAndSolve_correct {m : Nat} (hm : 0 < m) (bitRel : Bool → Bool → Bool) (t₀ : Nat)
    (vecA : Assignment m → Fin t₀ → Fin m × Bool) :
    ∀ (idx : Nat) (curA : Finset (Assignment m)) (acc : Fin t₀ → Fin m × Bool)
      (a b : Assignment m),
      a ∈ curA →
      (∀ s : Fin t₀, idx ≤ s.val → acc s = vecA a s) →
      (∀ s : Fin t₀, (vecA a s).2 = a (vecA a s).1) →
      (∃ s : Fin t₀, bitRel (a (vecA a s).1) (b (vecA a s).1) = true) →
      bitRel (a ((sendVecAndSolve hm bitRel t₀ vecA idx curA acc).run a b))
        (b ((sendVecAndSolve hm bitRel t₀ vecA idx curA acc).run a b)) = true
  | 0, curA, acc, a, b, _, hacc, hbit, ⟨s, hs⟩ => by
      have hvec : acc = vecA a := funext fun i => hacc i (Nat.zero_le _)
      have hs' : bitRel (acc s).2 (b (acc s).1) = true := by
        rw [hvec, hbit s]; exact hs
      obtain ⟨s', hrun, hs''⟩ := bobTestVecProto_correct hm bitRel acc a b t₀ ⟨s, s.isLt, hs'⟩
      dsimp only [sendVecAndSolve]
      rw [hrun, hvec, ← hbit s', ← hvec]
      exact hs''
  | idx + 1, curA, acc, a, b, ha, hacc, hbit, hfeas => by
      unfold sendVecAndSolve
      split_ifs with h
      · let s : Fin t₀ := ⟨idx, h⟩
        let pairs : List (Fin m × Bool) :=
          (List.finRange m).flatMap fun j => [(j, false), (j, true)]
        have hmem : vecA a s ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_cons,
            List.mem_singleton, true_and]
          refine ⟨(vecA a s).1, ?_⟩
          rcases hpair : vecA a s with ⟨j₀, b₀⟩
          cases b₀ <;> simp
        have hrun := aliceSplitList_run hm (fun a' => vecA a' s)
          (fun jb => sendVecAndSolve hm bitRel t₀ vecA idx
            (curA.filter fun a' => decide (vecA a' s = jb)) (Function.update acc s jb))
          pairs curA a b ha hmem
        rw [hrun]
        refine sendVecAndSolve_correct hm bitRel t₀ vecA idx
          (curA.filter fun a' => decide (vecA a' s = vecA a s))
          (Function.update acc s (vecA a s)) a b
          (Finset.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩)
          (fun r hr => ?_) hbit hfeas
        by_cases hrs : r.val = idx
        · have hreq : r = s := Fin.ext hrs
          subst hreq; simp [Function.update]
        · have hrs_gt : idx + 1 ≤ r.val := by omega
          have hne : r ≠ s := fun heq => hrs (congrArg Fin.val heq)
          simp [Function.update, hne, hacc r hrs_gt]
      · refine sendVecAndSolve_correct hm bitRel t₀ vecA idx curA acc a b ha
          (fun s hs => ?_) hbit hfeas
        exfalso
        have := s.isLt
        omega

/-- Given nonempty `J : Finset (Fin m)` with `J.card ≤ t₀` (`0 < m`), constructs a fixed-length
vector `Fin t₀ → Fin m × Bool` enumerating every coordinate `j ∈ J` paired with `a j`. -/
noncomputable def packSupportVec {m t₀ : Nat} (hm : 0 < m)
    (J : Finset (Fin m)) (a : Assignment m) : Fin t₀ → Fin m × Bool :=
  let L := J.sort (· ≤ ·)
  let j0 : Fin m := L.head?.getD ⟨0, hm⟩
  fun s =>
    let j := L[s.val]?.getD j0
    (j, a j)

/-- Every `j ∈ J` appears as `(packSupportVec hm J a s).1` whenever `J.card ≤ t₀`. -/
theorem mem_packSupportVec_of_mem {m t₀ : Nat} (hm : 0 < m)
    {J : Finset (Fin m)} (hle : J.card ≤ t₀) (a : Assignment m) {j : Fin m} (hj : j ∈ J) :
    ∃ s : Fin t₀, (packSupportVec hm J a s).1 = j := by
  let L := J.sort (· ≤ ·)
  have hjL : j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hj
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hjL
  have hlen : L.length = J.card := Finset.length_sort (· ≤ ·)
  have hit : idx < t₀ := Nat.lt_of_lt_of_le (hlen ▸ hidx_lt) hle
  refine ⟨⟨idx, hit⟩, ?_⟩
  simp [packSupportVec, L, List.getElem?_eq_getElem hidx_lt, hidx_eq]

/-- Extracts a candidate support vector `Fin t₀ → (Fin m × Bool)` for `a` at a `none`-leaf
whenever `reachA · a` admits an `r`-unpredictable block partial fixing of support size `≤ t₀`. -/
noncomputable def leafVecA {m k : Nat} (t₀ r : Nat) (hm : 0 < m)
    (reachA : (Fin m → Assignment k) → Assignment m → Bool) :
    Assignment m → Fin t₀ → Fin m × Bool := fun a =>
  if h : ∃ p' : Fin m → Option (Assignment k),
      (restrictPartial (Finset.univ.filter fun X' => reachA X' a) p').Nonempty ∧
      (supportMask p').card ≤ t₀ ∧
      ∀ j ∉ supportMask p', ∀ v : Assignment k,
        2 ^ r * ((restrictPartial (Finset.univ.filter fun X' => reachA X' a) p').filter
          (fun X => X j = v)).card <
          (restrictPartial (Finset.univ.filter fun X' => reachA X' a) p').card
  then packSupportVec hm (supportMask h.choose) a
  else fun _ => (⟨0, hm⟩, a ⟨0, hm⟩)

/-- Every entry of `leafVecA` accurately carries `a (v s).1` in its second component. -/
theorem leafVecA_snd {m k : Nat} (t₀ r : Nat) (hm : 0 < m)
    (reachA : (Fin m → Assignment k) → Assignment m → Bool) (a : Assignment m) (s : Fin t₀) :
    (leafVecA t₀ r hm reachA a s).2 = a (leafVecA t₀ r hm reachA a s).1 := by
  unfold leafVecA
  split_ifs <;> simp [packSupportVec]

/-- Auxiliary reachability predicate indicating whether `a` has density at least `2 ^ (-d₀)`. -/
private def leafIsLarge {m k : Nat} (d₀ : Nat)
    (reachA : (Fin m → Assignment k) → Assignment m → Bool) : Assignment m → Bool :=
  fun a => decide (2 ^ (m * k) ≤ 2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card)

/-- Leaf-gadget constructor at a `none`-leaf of a protocol solving `(A₀ × B₀) ⋄ U_k`. -/
noncomputable def leafGadgetProto {m k : Nat} (t₀ d₀ r : Nat) (hm : 0 < m)
    (bitRel : Bool → Bool → Bool)
    (reachA : (Fin m → Assignment k) → Assignment m → Bool)
    (curA : Finset (Assignment m)) : CommProtocol (Assignment m) (Assignment m) (Fin m) :=
  let isLarge := leafIsLarge d₀ reachA
  let A_large := curA.filter fun a => isLarge a = true
  let A_small := curA.filter fun a => !isLarge a = true
  let smallProto := bruteForceAssignProtoAux hm bitRel m (fun _ => false)
  let largeProto := sendVecAndSolve hm bitRel t₀ (leafVecA t₀ r hm reachA) t₀
    A_large (fun _ => (⟨0, hm⟩, false))
  if A_small = ∅ then largeProto
  else if A_large = ∅ then smallProto
  else .alice isLarge smallProto largeProto

/-- Deficiency-based simulation protocol for fixed matrix `X : Fin m → Assignment k` along `q`. -/
noncomputable def simProtoRec {m k : Nat} (t₀ d₀ r : Nat) (hm : 0 < m)
    (bitRel : Bool → Bool → Bool)
    (X : Fin m → Assignment k)
    (reachA reachB : (Fin m → Assignment k) → Assignment m → Bool)
    (curA curB : Finset (Assignment m)) :
    CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)) →
    CommProtocol (Assignment m) (Assignment m) (Fin m)
  | .leaf _ => leafGadgetProto t₀ d₀ r hm bitRel reachA curA
  | .alice pred onF onT =>
      let curAF := curA.filter fun a => !pred (X, a)
      let curAT := curA.filter fun a => pred (X, a)
      let reachAF := fun X' a => reachA X' a && !pred (X', a)
      let reachAT := fun X' a => reachA X' a && pred (X', a)
      if curAF = ∅ then simProtoRec t₀ d₀ r hm bitRel X reachAT reachB curAT curB onT
      else if curAT = ∅ then simProtoRec t₀ d₀ r hm bitRel X reachAF reachB curAF curB onF
      else .alice (fun a => pred (X, a))
        (simProtoRec t₀ d₀ r hm bitRel X reachAF reachB curAF curB onF)
        (simProtoRec t₀ d₀ r hm bitRel X reachAT reachB curAT curB onT)
  | .bob pred onF onT =>
      let curBF := curB.filter fun b => !pred (X, b)
      let curBT := curB.filter fun b => pred (X, b)
      let reachBF := fun Y' b => reachB Y' b && !pred (Y', b)
      let reachBT := fun Y' b => reachB Y' b && pred (Y', b)
      if curBF = ∅ then simProtoRec t₀ d₀ r hm bitRel X reachA reachBT curA curBT onT
      else if curBT = ∅ then simProtoRec t₀ d₀ r hm bitRel X reachA reachBF curA curBF onF
      else .bob (fun b => pred (X, b))
        (simProtoRec t₀ d₀ r hm bitRel X reachA reachBF curA curBF onF)
        (simProtoRec t₀ d₀ r hm bitRel X reachA reachBT curA curBT onT)

/-- Exact leaf budget of `simProtoRec` at subtree `q` for matrix `X`, splitting into large-`S_A`
and small-`S_A` indicator budgets at each reachable `none`-leaf. -/
noncomputable def leafBudget {m k : Nat} (t₀ d₀ : Nat)
    (A₀ B₀ : Finset (Assignment m))
    (X : Fin m → Assignment k)
    (reachA reachB : (Fin m → Assignment k) → Assignment m → Bool) :
    CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)) → Nat
  | .leaf none =>
      (if (∃ a ∈ A₀, reachA X a = true) ∧ (∃ b ∈ B₀, reachB X b = true)
       then (2 * m) ^ t₀ * (t₀ + 1) else 0) +
      (if ∃ a ∈ A₀, reachA X a = true ∧
          2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card < 2 ^ (m * k)
       then (m + 1) * 2 ^ m else 0)
  | .leaf (some _) => 0
  | .alice pred onF onT =>
      leafBudget t₀ d₀ A₀ B₀ X (fun X' a => reachA X' a && !pred (X', a)) reachB onF +
      leafBudget t₀ d₀ A₀ B₀ X (fun X' a => reachA X' a && pred (X', a)) reachB onT
  | .bob pred onF onT =>
      leafBudget t₀ d₀ A₀ B₀ X reachA (fun Y' b => reachB Y' b && !pred (Y', b)) onF +
      leafBudget t₀ d₀ A₀ B₀ X reachA (fun Y' b => reachB Y' b && pred (Y', b)) onT

/-- Leaf-count upper bound: `(simProtoRec ... q).leafCount ≤ leafBudget t₀ d₀ A₀ B₀ X reachA reachB q`. -/
private theorem simProtoRec_leafCount_le_leafBudget {m k : Nat} (t₀ d₀ r : Nat) (hm : 0 < m)
    (A₀ B₀ : Finset (Assignment m)) (bitRel : Bool → Bool → Bool)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesGenUnivCore A₀ B₀ bitRel k p) :
    ∀ (q : CommProtocol ((Fin m → Assignment k) × Assignment m)
        ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
      (X : Fin m → Assignment k)
      (reachA reachB : (Fin m → Assignment k) → Assignment m → Bool)
      (curA curB : Finset (Assignment m)),
      curA.Nonempty → curB.Nonempty →
      (∀ a ∈ curA, a ∈ A₀ ∧ reachA X a = true) →
      (∀ b ∈ curB, b ∈ B₀ ∧ reachB X b = true) →
      (∀ X' Y' a b, reachA X' a = true → reachB Y' b = true → a ∈ A₀ → b ∈ B₀ →
        p.run (X', a) (Y', b) = q.run (X', a) (Y', b)) →
      (simProtoRec t₀ d₀ r hm bitRel X reachA reachB curA curB q).leafCount ≤
        leafBudget t₀ d₀ A₀ B₀ X reachA reachB q
  | .leaf (some (j, i)), X, reachA, reachB, curA, curB, hAne, hBne, hAsub, hBsub, hrun => by
      exfalso
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hBne
      have ha' := hAsub a ha
      have hb' := hBsub b hb
      have hpr := hrun X X a b ha'.2 hb'.2 ha'.1 hb'.1
      have hs := hsol X X a ha'.1 b hb'.1
      rw [hpr] at hs
      exact hs rfl
  | .leaf none, X, reachA, reachB, curA, curB, hAne, hBne, hAsub, hBsub, _ => by
      obtain ⟨a₀, ha₀⟩ := hAne
      obtain ⟨b₀, hb₀⟩ := hBne
      have ha₀' := hAsub a₀ ha₀
      have hb₀' := hBsub b₀ hb₀
      have hboth : (∃ a ∈ A₀, reachA X a = true) ∧ (∃ b ∈ B₀, reachB X b = true) :=
        ⟨⟨a₀, ha₀'.1, ha₀'.2⟩, ⟨b₀, hb₀'.1, hb₀'.2⟩⟩
      let isLarge := leafIsLarge d₀ reachA
      let A_large := curA.filter fun a => isLarge a = true
      let A_small := curA.filter fun a => !isLarge a = true
      have hlarge_le : (sendVecAndSolve hm bitRel t₀ (leafVecA t₀ r hm reachA) t₀
          A_large (fun _ => (⟨0, hm⟩, false))).leafCount ≤ (2 * m) ^ t₀ * (t₀ + 1) :=
        sendVecAndSolve_leafCount_le hm bitRel t₀ (leafVecA t₀ r hm reachA) t₀ A_large _
      have hsmall_le : (bruteForceAssignProtoAux hm bitRel m (fun _ => false)).leafCount ≤
          (m + 1) * 2 ^ m :=
        bruteForceAssignProtoAux_leafCount_le hm bitRel m _
      have hsm_if : ∀ as ∈ A_small,
          (m + 1) * 2 ^ m ≤
            (if ∃ a ∈ A₀, reachA X a = true ∧
                2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card < 2 ^ (m * k)
             then (m + 1) * 2 ^ m else 0) := by
        intro as has
        have has_mem := Finset.mem_filter.mp has
        have has' := hAsub as has_mem.1
        have hlt : 2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' as).card < 2 ^ (m * k) := by
          have hdec : isLarge as = false := by simpa using has_mem.2
          have hnot : ¬ (2 ^ (m * k) ≤ 2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' as).card) := by
            simpa [isLarge, leafIsLarge] using hdec
          omega
        by_cases hex_sm : ∃ a ∈ A₀, reachA X a = true ∧
            2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card < 2 ^ (m * k)
        · simp only [hex_sm, ↓reduceIte]; exact Nat.le_refl _
        · exact False.elim (hex_sm ⟨as, has'.1, has'.2, hlt⟩)
      simp only [simProtoRec, leafGadgetProto, leafBudget, hboth, ↓reduceIte]
      change CommProtocol.leafCount (if A_small = ∅ then _ else if A_large = ∅ then _ else _) ≤ _
      by_cases hs1 : A_small = ∅
      · simp only [hs1, ↓reduceIte]
        exact Nat.le_trans hlarge_le (Nat.le_add_right _ _)
      · obtain ⟨as, has⟩ := Finset.nonempty_iff_ne_empty.mpr hs1
        have hsm_bound := hsm_if as has
        by_cases hl1 : A_large = ∅
        · simp only [hs1, hl1, ↓reduceIte]
          exact Nat.le_trans (Nat.le_trans hsmall_le hsm_bound) (Nat.le_add_left _ _)
        · simp only [hs1, hl1, ↓reduceIte, CommProtocol.leafCount]
          rw [Nat.add_comm]
          exact Nat.add_le_add hlarge_le (Nat.le_trans hsmall_le hsm_bound)
  | .alice pred onF onT, X, reachA, reachB, curA, curB, hAne, hBne, hAsub, hBsub, hrun => by
      let curAF := curA.filter fun a => !pred (X, a)
      let curAT := curA.filter fun a => pred (X, a)
      let reachAF := fun X' a => reachA X' a && !pred (X', a)
      let reachAT := fun X' a => reachA X' a && pred (X', a)
      have hrunF : ∀ X' Y' a b, reachAF X' a = true → reachB Y' b = true → a ∈ A₀ → b ∈ B₀ →
          p.run (X', a) (Y', b) = onF.run (X', a) (Y', b) := by
        intro X' Y' a b hAF hB ha hb
        simp only [reachAF, Bool.and_eq_true, Bool.not_eq_true'] at hAF
        have hp := hrun X' Y' a b hAF.1 hB ha hb
        simpa [CommProtocol.run, hAF.2] using hp
      have hrunT : ∀ X' Y' a b, reachAT X' a = true → reachB Y' b = true → a ∈ A₀ → b ∈ B₀ →
          p.run (X', a) (Y', b) = onT.run (X', a) (Y', b) := by
        intro X' Y' a b hAT hB ha hb
        simp only [reachAT, Bool.and_eq_true] at hAT
        have hp := hrun X' Y' a b hAT.1 hB ha hb
        simpa [CommProtocol.run, hAT.2] using hp
      have hsubAF : ∀ a ∈ curAF, a ∈ A₀ ∧ reachAF X a = true := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨hac, hpr⟩
        exact ⟨(hAsub a hac).1, by simp [reachAF, (hAsub a hac).2, hpr]⟩
      have hsubAT : ∀ a ∈ curAT, a ∈ A₀ ∧ reachAT X a = true := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨hac, hpr⟩
        exact ⟨(hAsub a hac).1, by simp [reachAT, (hAsub a hac).2, hpr]⟩
      unfold simProtoRec
      dsimp only [leafBudget]
      split_ifs with hF hT
      · have hATne : curAT.Nonempty := by
          obtain ⟨a, ha⟩ := hAne
          refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
          by_contra hnot
          have haF : a ∈ curAF := Finset.mem_filter.mpr ⟨ha, by simp [hnot]⟩
          dsimp only [curAF] at haF
          rw [hF] at haF; simp at haF
        exact Nat.le_trans
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onT X reachAT reachB
            curAT curB hATne hBne hsubAT hBsub hrunT)
          (Nat.le_add_left _ _)
      · have hAFne : curAF.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
        exact Nat.le_trans
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onF X reachAF reachB
            curAF curB hAFne hBne hsubAF hBsub hrunF)
          (Nat.le_add_right _ _)
      · have hAFne : curAF.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
        have hATne : curAT.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        simp only [CommProtocol.leafCount]
        exact Nat.add_le_add
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onF X reachAF reachB
            curAF curB hAFne hBne hsubAF hBsub hrunF)
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onT X reachAT reachB
            curAT curB hATne hBne hsubAT hBsub hrunT)
  | .bob pred onF onT, X, reachA, reachB, curA, curB, hAne, hBne, hAsub, hBsub, hrun => by
      let curBF := curB.filter fun b => !pred (X, b)
      let curBT := curB.filter fun b => pred (X, b)
      let reachBF := fun Y' b => reachB Y' b && !pred (Y', b)
      let reachBT := fun Y' b => reachB Y' b && pred (Y', b)
      have hrunF : ∀ X' Y' a b, reachA X' a = true → reachBF Y' b = true → a ∈ A₀ → b ∈ B₀ →
          p.run (X', a) (Y', b) = onF.run (X', a) (Y', b) := by
        intro X' Y' a b hA hBF ha hb
        simp only [reachBF, Bool.and_eq_true, Bool.not_eq_true'] at hBF
        have hp := hrun X' Y' a b hA hBF.1 ha hb
        simpa [CommProtocol.run, hBF.2] using hp
      have hrunT : ∀ X' Y' a b, reachA X' a = true → reachBT Y' b = true → a ∈ A₀ → b ∈ B₀ →
          p.run (X', a) (Y', b) = onT.run (X', a) (Y', b) := by
        intro X' Y' a b hA hBT ha hb
        simp only [reachBT, Bool.and_eq_true] at hBT
        have hp := hrun X' Y' a b hA hBT.1 ha hb
        simpa [CommProtocol.run, hBT.2] using hp
      have hsubBF : ∀ b ∈ curBF, b ∈ B₀ ∧ reachBF X b = true := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbc, hpr⟩
        exact ⟨(hBsub b hbc).1, by simp [reachBF, (hBsub b hbc).2, hpr]⟩
      have hsubBT : ∀ b ∈ curBT, b ∈ B₀ ∧ reachBT X b = true := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbc, hpr⟩
        exact ⟨(hBsub b hbc).1, by simp [reachBT, (hBsub b hbc).2, hpr]⟩
      unfold simProtoRec
      dsimp only [leafBudget]
      split_ifs with hF hT
      · have hBTne : curBT.Nonempty := by
          obtain ⟨b, hb⟩ := hBne
          refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
          by_contra hnot
          have hbF : b ∈ curBF := Finset.mem_filter.mpr ⟨hb, by simp [hnot]⟩
          dsimp only [curBF] at hbF
          rw [hF] at hbF; simp at hbF
        exact Nat.le_trans
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onT X reachA reachBT
            curA curBT hAne hBTne hAsub hsubBT hrunT)
          (Nat.le_add_left _ _)
      · have hBFne : curBF.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
        exact Nat.le_trans
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onF X reachA reachBF
            curA curBF hAne hBFne hAsub hsubBF hrunF)
          (Nat.le_add_right _ _)
      · have hBFne : curBF.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
        have hBTne : curBT.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        simp only [CommProtocol.leafCount]
        exact Nat.add_le_add
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onF X reachA reachBF
            curA curBF hAne hBFne hAsub hsubBF hrunF)
          (simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol onT X reachA reachBT
            curA curBT hAne hBTne hAsub hsubBT hrunT)

/-- Sum of `leafBudget` over all matrices `X : Fin m → Assignment k`. -/
private theorem sum_leafBudget_le {m k : Nat} (t₀ d₀ : Nat) (hm : 0 < m)
    (A₀ B₀ : Finset (Assignment m)) (bitRel : Bool → Bool → Bool)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesGenUnivCore A₀ B₀ bitRel k p) (hd₀ : 3 * m + k ≤ d₀) :
    ∀ (q : CommProtocol ((Fin m → Assignment k) × Assignment m)
        ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
      (reachA reachB : (Fin m → Assignment k) → Assignment m → Bool),
      (∀ X' Y' a b, reachA X' a = true → reachB Y' b = true → a ∈ A₀ → b ∈ B₀ →
        p.run (X', a) (Y', b) = q.run (X', a) (Y', b)) →
      ∑ X : Fin m → Assignment k, leafBudget t₀ d₀ A₀ B₀ X reachA reachB q ≤
        q.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1)
  | .leaf (some _), reachA, reachB, _ => by
      simp only [leafBudget, Finset.sum_const_zero]
      exact Nat.zero_le _
  | .leaf none, reachA, reachB, hrun => by
      let I := (Finset.univ : Finset (Fin m → Assignment k)).filter fun X =>
        (∃ a ∈ A₀, reachA X a = true) ∧ (∃ b ∈ B₀, reachB X b = true)
      have hagree : AgreeingAt 1 I := by
        intro X₁ hX₁ X₂ hX₂ _
        rcases (Finset.mem_filter.mp hX₁).2 with ⟨⟨a, ha, haR⟩, _⟩
        rcases (Finset.mem_filter.mp hX₂).2 with ⟨_, ⟨b, hb, hbR⟩⟩
        have hpr := hrun X₁ X₂ a b haR hbR ha hb
        have hs := hsol X₁ X₂ a ha b hb
        rw [hpr] at hs
        rcases hs with ⟨j, _, hj⟩
        apply Nat.succ_le_of_lt
        apply Finset.card_pos.mpr
        refine ⟨j, ?_⟩
        simp [hj]
      have hI_le : I.card ≤ 2 ^ ((m - 1) * k) := one_agreement_card_le hm I hagree
      let B2 := (Finset.univ : Finset (Fin m → Assignment k)).filter fun X =>
        ∃ a ∈ A₀, reachA X a = true ∧
          2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card < 2 ^ (m * k)
      have hB2_mul : 2 ^ d₀ * B2.card ≤ 2 ^ (m + m * k) := by
        let smallA := A₀.filter fun a =>
          2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card < 2 ^ (m * k)
        have hB2_sub : B2 ⊆ smallA.biUnion (fun a => Finset.univ.filter fun X => reachA X a) := by
          intro X hX
          rcases (Finset.mem_filter.mp hX).2 with ⟨a, ha, haR, hlt⟩
          exact Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ X, haR⟩⟩
        have hcard_sum : B2.card ≤ ∑ a ∈ smallA, (Finset.univ.filter fun X => reachA X a).card :=
          Nat.le_trans (Finset.card_le_card hB2_sub) Finset.card_biUnion_le
        have hsm_le : smallA.card ≤ 2 ^ m := by
          have h1 : smallA.card ≤ (Finset.univ : Finset (Assignment m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h1
        calc
          2 ^ d₀ * B2.card
            ≤ 2 ^ d₀ * ∑ a ∈ smallA, (Finset.univ.filter fun X => reachA X a).card :=
              Nat.mul_le_mul_left _ hcard_sum
          _ = ∑ a ∈ smallA, 2 ^ d₀ * (Finset.univ.filter fun X => reachA X a).card := by
              rw [Finset.mul_sum]
          _ ≤ ∑ _a ∈ smallA, 2 ^ (m * k) := by
              apply Finset.sum_le_sum
              intro a ha
              exact Nat.le_of_lt (Finset.mem_filter.mp ha).2
          _ = smallA.card * 2 ^ (m * k) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ m * 2 ^ (m * k) := Nat.mul_le_mul_right _ hsm_le
          _ = 2 ^ (m + m * k) := by rw [← Nat.pow_add]
      have hB2_le : B2.card * ((m + 1) * 2 ^ m) ≤ 2 ^ ((m - 1) * k) := by
        have hm2m : (m + 1) * 2 ^ m ≤ 2 ^ (2 * m) := by
          have hm1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
          calc
            (m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hm1
            _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
        have hpow_eq : m + m * k + 2 * m = (3 * m + k) + (m - 1) * k := by
          have : m * k = k + (m - 1) * k := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.succ_mul, Nat.add_comm]
          omega
        have hmul : 2 ^ d₀ * (B2.card * ((m + 1) * 2 ^ m)) ≤ 2 ^ d₀ * 2 ^ ((m - 1) * k) := by
          calc
            2 ^ d₀ * (B2.card * ((m + 1) * 2 ^ m))
              = (2 ^ d₀ * B2.card) * ((m + 1) * 2 ^ m) := by ring
            _ ≤ 2 ^ (m + m * k) * 2 ^ (2 * m) := Nat.mul_le_mul hB2_mul hm2m
            _ = 2 ^ (m + m * k + 2 * m) := by rw [← Nat.pow_add]
            _ = 2 ^ ((3 * m + k) + (m - 1) * k) := by rw [hpow_eq]
            _ ≤ 2 ^ (d₀ + (m - 1) * k) :=
                Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hd₀ _)
            _ = 2 ^ d₀ * 2 ^ ((m - 1) * k) := by rw [Nat.pow_add]
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
      simp only [leafBudget, Finset.sum_add_distrib, CommProtocol.leafCount, Nat.one_mul]
      have hs1 : ∑ X : Fin m → Assignment k,
          (if (∃ a ∈ A₀, reachA X a = true) ∧ (∃ b ∈ B₀, reachB X b = true)
           then (2 * m) ^ t₀ * (t₀ + 1) else 0) =
          I.card * ((2 * m) ^ t₀ * (t₀ + 1)) := by
        rw [← Finset.sum_filter]
        simp only [I, Finset.sum_const, smul_eq_mul]
      have hs2 : ∑ X : Fin m → Assignment k,
          (if ∃ a ∈ A₀, reachA X a = true ∧
              2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card < 2 ^ (m * k)
           then (m + 1) * 2 ^ m else 0) =
          B2.card * ((m + 1) * 2 ^ m) := by
        rw [← Finset.sum_filter]
        simp only [B2, Finset.sum_const, smul_eq_mul]
      rw [hs1, hs2, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hI_le) hB2_le
  | .alice pred onF onT, reachA, reachB, hrun => by
      have ihF := sum_leafBudget_le t₀ d₀ hm A₀ B₀ bitRel p hsol hd₀ onF
        (fun X' a => reachA X' a && !pred (X', a)) reachB (fun X' Y' a b hAF hB ha hb => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAF
          simpa [CommProtocol.run, hAF.2] using hrun X' Y' a b hAF.1 hB ha hb)
      have ihT := sum_leafBudget_le t₀ d₀ hm A₀ B₀ bitRel p hsol hd₀ onT
        (fun X' a => reachA X' a && pred (X', a)) reachB (fun X' Y' a b hAT hB ha hb => by
          simp only [Bool.and_eq_true] at hAT
          simpa [CommProtocol.run, hAT.2] using hrun X' Y' a b hAT.1 hB ha hb)
      simp only [leafBudget, Finset.sum_add_distrib, CommProtocol.leafCount]
      simp only [Nat.add_mul]
      exact Nat.add_le_add ihF ihT
  | .bob pred onF onT, reachA, reachB, hrun => by
      have ihF := sum_leafBudget_le t₀ d₀ hm A₀ B₀ bitRel p hsol hd₀ onF
        reachA (fun Y' b => reachB Y' b && !pred (Y', b)) (fun X' Y' a b hA hBF ha hb => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBF
          simpa [CommProtocol.run, hBF.2] using hrun X' Y' a b hA hBF.1 ha hb)
      have ihT := sum_leafBudget_le t₀ d₀ hm A₀ B₀ bitRel p hsol hd₀ onT
        reachA (fun Y' b => reachB Y' b && pred (Y', b)) (fun X' Y' a b hA hBT ha hb => by
          simp only [Bool.and_eq_true] at hBT
          simpa [CommProtocol.run, hBT.2] using hrun X' Y' a b hA hBT.1 ha hb)
      simp only [leafBudget, Finset.sum_add_distrib, CommProtocol.leafCount]
      simp only [Nat.add_mul]
      exact Nat.add_le_add ihF ihT

/-- Correctness of `simProtoRec`: for every matrix `X` and inputs `a ∈ curA`, `b ∈ curB`,
`simProtoRec` outputs a valid coordinate `j` with `bitRel (a j) (b j) = true`. -/
private theorem simProtoRec_correct {m k : Nat} (t₀ d₀ r : Nat) (hm : 0 < m)
    (A₀ B₀ : Finset (Assignment m)) (bitRel : Bool → Bool → Bool)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesGenUnivCore A₀ B₀ bitRel k p)
    (hfeas : ∀ a ∈ A₀, ∀ b ∈ B₀, ∃ j : Fin m, bitRel (a j) (b j) = true)
    (hmr : m ≤ 2 ^ r) (hrk : r < k) (hd₀ : d₀ ≤ t₀ * (k - r)) :
    ∀ (q : CommProtocol ((Fin m → Assignment k) × Assignment m)
        ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
      (X : Fin m → Assignment k)
      (reachA reachB : (Fin m → Assignment k) → Assignment m → Bool)
      (curA curB : Finset (Assignment m)) (a b : Assignment m),
      a ∈ curA → b ∈ curB →
      (∀ a' ∈ curA, a' ∈ A₀ ∧ reachA X a' = true) →
      (∀ b' ∈ curB, b' ∈ B₀ ∧ reachB X b' = true) →
      (∀ X' Y' a' b', reachA X' a' = true → reachB Y' b' = true → a' ∈ A₀ → b' ∈ B₀ →
        p.run (X', a') (Y', b') = q.run (X', a') (Y', b')) →
      bitRel (a ((simProtoRec t₀ d₀ r hm bitRel X reachA reachB curA curB q).run a b))
        (b ((simProtoRec t₀ d₀ r hm bitRel X reachA reachB curA curB q).run a b)) = true
  | .leaf (some (j, i)), X, reachA, reachB, curA, curB, a, b, ha, hb, hAsub, hBsub, hrun => by
      exfalso
      have ha' := hAsub a ha
      have hb' := hBsub b hb
      have hpr := hrun X X a b ha'.2 hb'.2 ha'.1 hb'.1
      have hs := hsol X X a ha'.1 b hb'.1
      rw [hpr] at hs
      exact hs rfl
  | .leaf none, X, reachA, reachB, curA, curB, a, b, ha, hb, hAsub, hBsub, hrun => by
      have ha' := hAsub a ha
      have hb' := hBsub b hb
      let isLarge := leafIsLarge d₀ reachA
      let A_large := curA.filter fun a' => isLarge a' = true
      let A_small := curA.filter fun a' => !isLarge a' = true
      have hsmall_run :
          bitRel (a ((bruteForceAssignProtoAux hm bitRel m (fun _ => false)).run a b))
            (b ((bruteForceAssignProtoAux hm bitRel m (fun _ => false)).run a b)) = true :=
        bruteForceAssignProtoAux_correct hm bitRel m (fun _ => false) a b
          (fun j hj => by exfalso; have := j.isLt; omega) (hfeas a ha'.1 b hb'.1)
      have hlarge_run : isLarge a = true →
          bitRel (a ((sendVecAndSolve hm bitRel t₀ (leafVecA t₀ r hm reachA) t₀
            A_large (fun _ => (⟨0, hm⟩, false))).run a b))
            (b ((sendVecAndSolve hm bitRel t₀ (leafVecA t₀ r hm reachA) t₀
            A_large (fun _ => (⟨0, hm⟩, false))).run a b)) = true := by
        intro ha_lg
        have hdef : 2 ^ (m * k) ≤ 2 ^ d₀ * (Finset.univ.filter fun X' => reachA X' a).card := by
          simpa [isLarge, leafIsLarge] using ha_lg
        obtain ⟨p0, hp0_ne, hp0_sub, hp0_card, hp0_unpred⟩ :=
          exists_unpredictable_block_fixing (Finset.univ.filter fun X' => reachA X' a)
            d₀ r (Nat.le_of_lt hrk) hdef
        have hp0_t0 : (supportMask p0).card ≤ t₀ := by
          have hkr : 0 < k - r := by omega
          have hmul : (supportMask p0).card * (k - r) ≤ t₀ * (k - r) := Nat.le_trans hp0_card hd₀
          exact Nat.le_of_mul_le_mul_right hmul hkr
        have hex_p : ∃ p' : Fin m → Option (Assignment k),
            (restrictPartial (Finset.univ.filter fun X' => reachA X' a) p').Nonempty ∧
            (supportMask p').card ≤ t₀ ∧
            ∀ j ∉ supportMask p', ∀ v : Assignment k,
              2 ^ r * ((restrictPartial (Finset.univ.filter fun X' => reachA X' a) p').filter
                (fun X => X j = v)).card <
                (restrictPartial (Finset.univ.filter fun X' => reachA X' a) p').card :=
          ⟨p0, hp0_ne, hp0_t0, hp0_unpred⟩
        let p_ch := hex_p.choose
        have hp_ch := hex_p.choose_spec
        let S' := restrictPartial (Finset.univ.filter fun X' => reachA X' a) p_ch
        have hS'_sub : S' ⊆ Finset.univ.filter fun X' => reachA X' a := by
          intro X' hX'
          exact (Finset.mem_filter.mp hX').1
        obtain ⟨X', hX'S, hX'disj⟩ :=
          exists_disjoint_outside_support S' (supportMask p_ch) hp_ch.1 hmr hp_ch.2.2 X
        have hX'reach : reachA X' a = true := (Finset.mem_filter.mp (hS'_sub hX'S)).2
        have hpr := hrun X' X a b hX'reach hb'.2 ha'.1 hb'.1
        have hs := hsol X' X a ha'.1 b hb'.1
        rw [hpr] at hs
        rcases hs with ⟨j_wit, hj_rel, hj_eq⟩
        have hj_in : j_wit ∈ supportMask p_ch := by
          by_contra hnot
          exact hX'disj j_wit hnot hj_eq
        have hvec_eq : leafVecA t₀ r hm reachA a = packSupportVec hm (supportMask p_ch) a := by
          simp only [leafVecA, hex_p, ↓reduceDIte]
          dsimp only [p_ch]
        obtain ⟨s_wit, hs_wit⟩ := mem_packSupportVec_of_mem hm hp_ch.2.1 a hj_in
        have hs_wit' : (leafVecA t₀ r hm reachA a s_wit).1 = j_wit := by
          rw [hvec_eq]; exact hs_wit
        refine sendVecAndSolve_correct hm bitRel t₀ (leafVecA t₀ r hm reachA) t₀ A_large
          (fun _ => (⟨0, hm⟩, false)) a b (Finset.mem_filter.mpr ⟨ha, ha_lg⟩)
          (fun s hs => by exfalso; have := s.isLt; omega)
          (fun s => leafVecA_snd t₀ r hm reachA a s)
          ⟨s_wit, by rw [hs_wit']; exact hj_rel⟩
      simp only [simProtoRec, leafGadgetProto]
      change bitRel (a (CommProtocol.run (if A_small = ∅ then _ else if A_large = ∅ then _ else _) a b))
        (b (CommProtocol.run (if A_small = ∅ then _ else if A_large = ∅ then _ else _) a b)) = true
      by_cases hs1 : A_small = ∅
      · simp only [eq_true hs1, ↓reduceIte]
        have ha_lg : isLarge a = true := by
          by_contra hnot
          have ha_sm : a ∈ A_small := Finset.mem_filter.mpr ⟨ha, by simp [hnot]⟩
          rw [hs1] at ha_sm; simp at ha_sm
        exact hlarge_run ha_lg
      · by_cases hl1 : A_large = ∅
        · simp only [eq_false hs1, eq_true hl1, ↓reduceIte]
          exact hsmall_run
        · simp only [eq_false hs1, eq_false hl1, ↓reduceIte, CommProtocol.run]
          by_cases ha_lg : leafIsLarge d₀ reachA a = true
          · simp only [eq_true ha_lg, ↓reduceIte]
            exact hlarge_run ha_lg
          · simp only [eq_false ha_lg, ↓reduceIte]
            exact hsmall_run
  | .alice pred onF onT, X, reachA, reachB, curA, curB, a, b, ha, hb, hAsub, hBsub, hrun => by
      let curAF := curA.filter fun a' => !pred (X, a')
      let curAT := curA.filter fun a' => pred (X, a')
      let reachAF := fun X' a' => reachA X' a' && !pred (X', a')
      let reachAT := fun X' a' => reachA X' a' && pred (X', a')
      have hrunF : ∀ X' Y' a' b', reachAF X' a' = true → reachB Y' b' = true → a' ∈ A₀ → b' ∈ B₀ →
          p.run (X', a') (Y', b') = onF.run (X', a') (Y', b') := by
        intro X' Y' a' b' hAF hB ha' hb'
        simp only [reachAF, Bool.and_eq_true, Bool.not_eq_true'] at hAF
        simpa [CommProtocol.run, hAF.2] using hrun X' Y' a' b' hAF.1 hB ha' hb'
      have hrunT : ∀ X' Y' a' b', reachAT X' a' = true → reachB Y' b' = true → a' ∈ A₀ → b' ∈ B₀ →
          p.run (X', a') (Y', b') = onT.run (X', a') (Y', b') := by
        intro X' Y' a' b' hAT hB ha' hb'
        simp only [reachAT, Bool.and_eq_true] at hAT
        simpa [CommProtocol.run, hAT.2] using hrun X' Y' a' b' hAT.1 hB ha' hb'
      have hsubAF : ∀ a' ∈ curAF, a' ∈ A₀ ∧ reachAF X a' = true := by
        intro a' ha'
        rcases Finset.mem_filter.mp ha' with ⟨hac, hpr⟩
        exact ⟨(hAsub a' hac).1, by simp [reachAF, (hAsub a' hac).2, hpr]⟩
      have hsubAT : ∀ a' ∈ curAT, a' ∈ A₀ ∧ reachAT X a' = true := by
        intro a' ha'
        rcases Finset.mem_filter.mp ha' with ⟨hac, hpr⟩
        exact ⟨(hAsub a' hac).1, by simp [reachAT, (hAsub a' hac).2, hpr]⟩
      unfold simProtoRec
      by_cases hF : curAF = ∅
      · have hF' : (curA.filter fun a' => !pred (X, a')) = ∅ := hF
        simp only [eq_true hF', ↓reduceIte]
        have haT : a ∈ curAT := by
          refine Finset.mem_filter.mpr ⟨ha, ?_⟩
          by_contra hnot
          have haF : a ∈ curAF := Finset.mem_filter.mpr ⟨ha, by simp [hnot]⟩
          rw [hF] at haF; simp at haF
        exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
          onT X reachAT reachB curAT curB a b haT hb hsubAT hBsub hrunT
      · by_cases hT : curAT = ∅
        · have hF' : ¬ (curA.filter fun a' => !pred (X, a')) = ∅ := hF
          have hT' : (curA.filter fun a' => pred (X, a')) = ∅ := hT
          simp only [eq_false hF', eq_true hT', ↓reduceIte]
          have haF : a ∈ curAF := by
            refine Finset.mem_filter.mpr ⟨ha, ?_⟩
            by_contra hnot
            have haT : a ∈ curAT := Finset.mem_filter.mpr ⟨ha, by simpa using hnot⟩
            rw [hT] at haT; simp at haT
          exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
            onF X reachAF reachB curAF curB a b haF hb hsubAF hBsub hrunF
        · have hF' : ¬ (curA.filter fun a' => !pred (X, a')) = ∅ := hF
          have hT' : ¬ (curA.filter fun a' => pred (X, a')) = ∅ := hT
          simp only [eq_false hF', eq_false hT', ↓reduceIte, CommProtocol.run]
          by_cases hpx : pred (X, a) = true
          · simp only [eq_true hpx, ↓reduceIte]
            exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
              onT X reachAT reachB curAT curB a b
              (Finset.mem_filter.mpr ⟨ha, hpx⟩) hb hsubAT hBsub hrunT
          · simp only [eq_false hpx, ↓reduceIte]
            exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
              onF X reachAF reachB curAF curB a b
              (Finset.mem_filter.mpr ⟨ha, by simp [hpx]⟩) hb hsubAF hBsub hrunF
  | .bob pred onF onT, X, reachA, reachB, curA, curB, a, b, ha, hb, hAsub, hBsub, hrun => by
      let curBF := curB.filter fun b' => !pred (X, b')
      let curBT := curB.filter fun b' => pred (X, b')
      let reachBF := fun Y' b' => reachB Y' b' && !pred (Y', b')
      let reachBT := fun Y' b' => reachB Y' b' && pred (Y', b')
      have hrunF : ∀ X' Y' a' b', reachA X' a' = true → reachBF Y' b' = true → a' ∈ A₀ → b' ∈ B₀ →
          p.run (X', a') (Y', b') = onF.run (X', a') (Y', b') := by
        intro X' Y' a' b' hA hBF ha' hb'
        simp only [reachBF, Bool.and_eq_true, Bool.not_eq_true'] at hBF
        simpa [CommProtocol.run, hBF.2] using hrun X' Y' a' b' hA hBF.1 ha' hb'
      have hrunT : ∀ X' Y' a' b', reachA X' a' = true → reachBT Y' b' = true → a' ∈ A₀ → b' ∈ B₀ →
          p.run (X', a') (Y', b') = onT.run (X', a') (Y', b') := by
        intro X' Y' a' b' hA hBT ha' hb'
        simp only [reachBT, Bool.and_eq_true] at hBT
        simpa [CommProtocol.run, hBT.2] using hrun X' Y' a' b' hA hBT.1 ha' hb'
      have hsubBF : ∀ b' ∈ curBF, b' ∈ B₀ ∧ reachBF X b' = true := by
        intro b' hb'
        rcases Finset.mem_filter.mp hb' with ⟨hbc, hpr⟩
        exact ⟨(hBsub b' hbc).1, by simp [reachBF, (hBsub b' hbc).2, hpr]⟩
      have hsubBT : ∀ b' ∈ curBT, b' ∈ B₀ ∧ reachBT X b' = true := by
        intro b' hb'
        rcases Finset.mem_filter.mp hb' with ⟨hbc, hpr⟩
        exact ⟨(hBsub b' hbc).1, by simp [reachBT, (hBsub b' hbc).2, hpr]⟩
      unfold simProtoRec
      by_cases hF : curBF = ∅
      · have hF' : (curB.filter fun b' => !pred (X, b')) = ∅ := hF
        simp only [eq_true hF', ↓reduceIte]
        have hbT : b ∈ curBT := by
          refine Finset.mem_filter.mpr ⟨hb, ?_⟩
          by_contra hnot
          have hbF : b ∈ curBF := Finset.mem_filter.mpr ⟨hb, by simp [hnot]⟩
          rw [hF] at hbF; simp at hbF
        exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
          onT X reachA reachBT curA curBT a b ha hbT hAsub hsubBT hrunT
      · by_cases hT : curBT = ∅
        · have hF' : ¬ (curB.filter fun b' => !pred (X, b')) = ∅ := hF
          have hT' : (curB.filter fun b' => pred (X, b')) = ∅ := hT
          simp only [eq_false hF', eq_true hT', ↓reduceIte]
          have hbF : b ∈ curBF := by
            refine Finset.mem_filter.mpr ⟨hb, ?_⟩
            by_contra hnot
            have hbT : b ∈ curBT := Finset.mem_filter.mpr ⟨hb, by simpa using hnot⟩
            rw [hT] at hbT; simp at hbT
          exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
            onF X reachA reachBF curA curBF a b ha hbF hAsub hsubBF hrunF
        · have hF' : ¬ (curB.filter fun b' => !pred (X, b')) = ∅ := hF
          have hT' : ¬ (curB.filter fun b' => pred (X, b')) = ∅ := hT
          simp only [eq_false hF', eq_false hT', ↓reduceIte, CommProtocol.run]
          by_cases hpy : pred (X, b) = true
          · simp only [eq_true hpy, ↓reduceIte]
            exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
              onT X reachA reachBT curA curBT a b
              ha (Finset.mem_filter.mpr ⟨hb, hpy⟩) hAsub hsubBT hrunT
          · simp only [eq_false hpy, ↓reduceIte]
            exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas hmr hrk hd₀
              onF X reachA reachBF curA curBF a b
              ha (Finset.mem_filter.mpr ⟨hb, by simp [hpy]⟩) hAsub hsubBF hrunF

private theorem gen_univRel_leafCount_lb_large_k {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (A₀ B₀ : Finset (Assignment m)) (hAne : A₀.Nonempty) (hBne : B₀.Nonempty)
    (bitRel : Bool → Bool → Bool)
    (hfeas : ∀ a ∈ A₀, ∀ b ∈ B₀, ∃ j : Fin m, bitRel (a j) (b j) = true)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hrk : 2 * Nat.clog 2 m < k)
    (hsol : SolvesGenUnivCore A₀ B₀ bitRel k p) :
    ∃ π : CommProtocol (Assignment m) (Assignment m) (Fin m),
      (∀ a ∈ A₀, ∀ b ∈ B₀, bitRel (a (π.run a b)) (b (π.run a b)) = true) ∧
      π.leafCount * 2 ^ k ≤
        p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := by
  let r := Nat.clog 2 m
  let t₀ := 8 * (m / k) + 8
  have hrk_lt : r < k := by omega
  let d₀ := t₀ * (k - r)
  have hd₀ : 3 * m + k ≤ d₀ := by
    have h2kr : k + 1 ≤ 2 * (k - r) := by omega
    have hdiv : m < k * (m / k) + k := by
      have hdm := Nat.div_add_mod m k
      have hmod : m % k < k := Nat.mod_lt m hk
      omega
    have hmul2 : 2 * (3 * m + k) ≤ 2 * d₀ := by
      calc
        2 * (3 * m + k) = 6 * m + 2 * k := by ring
        _ ≤ 6 * (k * (m / k) + k) + 2 * k := by omega
        _ = (6 * (m / k) + 8) * k := by ring
        _ ≤ t₀ * k := Nat.mul_le_mul_right k (by simp [t₀]; omega)
        _ ≤ t₀ * (2 * (k - r)) := Nat.mul_le_mul_left t₀ (by omega)
        _ = 2 * d₀ := by simp [d₀]; ring
    omega
  let reachA₀ : (Fin m → Assignment k) → Assignment m → Bool := fun _ a => decide (a ∈ A₀)
  let reachB₀ : (Fin m → Assignment k) → Assignment m → Bool := fun _ b => decide (b ∈ B₀)
  let protoOf : (Fin m → Assignment k) → CommProtocol (Assignment m) (Assignment m) (Fin m) :=
    fun X => simProtoRec t₀ d₀ r hm bitRel X reachA₀ reachB₀ A₀ B₀ p
  let domX : Finset (Fin m → Assignment k) := Finset.univ
  have hdom_card : domX.card = 2 ^ (m * k) := by
    have h1 : domX.card = (2 ^ k) ^ m := by
      simp [domX, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [h1, ← Nat.pow_mul, Nat.mul_comm]
  have hsum_le : ∑ X ∈ domX, (protoOf X).leafCount ≤
      p.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1) := by
    have hpt : ∀ X ∈ domX, (protoOf X).leafCount ≤ leafBudget t₀ d₀ A₀ B₀ X reachA₀ reachB₀ p :=
      fun X _ => simProtoRec_leafCount_le_leafBudget t₀ d₀ r hm A₀ B₀ bitRel p hsol p X
        reachA₀ reachB₀ A₀ B₀ hAne hBne
        (fun a ha => ⟨ha, decide_eq_true ha⟩)
        (fun b hb => ⟨hb, decide_eq_true hb⟩)
        (fun _ _ _ _ _ _ _ _ => rfl)
    exact Nat.le_trans (Finset.sum_le_sum hpt)
      (sum_leafBudget_le t₀ d₀ hm A₀ B₀ bitRel p hsol hd₀ p reachA₀ reachB₀
        (fun _ _ _ _ _ _ _ _ => rfl))
  have hmin_exists : ∃ X ∈ domX,
      (protoOf X).leafCount * 2 ^ (m * k) ≤
        p.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1) := by
    by_contra hnone
    push Not at hnone
    have hgt_sum : p.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1) * domX.card <
        (∑ X ∈ domX, (protoOf X).leafCount) * domX.card := by
      calc
        p.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1) * domX.card
          = ∑ _X ∈ domX, p.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ < ∑ X ∈ domX, (protoOf X).leafCount * 2 ^ (m * k) := by
            apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
            intro X hX
            exact hnone X hX
        _ = ∑ X ∈ domX, (protoOf X).leafCount * domX.card := by simp only [hdom_card]
        _ = (∑ X ∈ domX, (protoOf X).leafCount) * domX.card := by rw [Finset.sum_mul]
    have hsum_lt := Nat.lt_of_mul_lt_mul_right hgt_sum
    omega
  obtain ⟨X₀, _, hX₀_le⟩ := hmin_exists
  have hterm_pow : (2 * m) ^ t₀ * (t₀ + 1) + 1 ≤ 2 ^ (t₀ * (Nat.clog 2 m + 3)) := by
    have hm_clog : 2 * m ≤ 2 ^ (Nat.clog 2 m + 1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega : 1 < 2) m)
    have ht_pow : t₀ + 1 ≤ 2 ^ t₀ := Nat.lt_two_pow_self
    have hprod : (2 * m) ^ t₀ * (t₀ + 1) ≤ 2 ^ (t₀ * (Nat.clog 2 m + 2)) := by
      calc
        (2 * m) ^ t₀ * (t₀ + 1)
          ≤ (2 ^ (Nat.clog 2 m + 1)) ^ t₀ * 2 ^ t₀ :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hm_clog t₀) ht_pow
        _ = 2 ^ ((Nat.clog 2 m + 1) * t₀ + t₀) := by rw [← Nat.pow_mul, ← Nat.pow_add]
        _ = 2 ^ (t₀ * (Nat.clog 2 m + 2)) := by congr 1; ring
    have hge1 : 1 ≤ 2 ^ (t₀ * (Nat.clog 2 m + 2)) := Nat.one_le_pow _ _ (by omega)
    have ht1 : 1 ≤ t₀ := by omega
    calc
      (2 * m) ^ t₀ * (t₀ + 1) + 1
        ≤ 2 ^ (t₀ * (Nat.clog 2 m + 2)) + 2 ^ (t₀ * (Nat.clog 2 m + 2)) :=
          Nat.add_le_add hprod hge1
      _ = 2 ^ (t₀ * (Nat.clog 2 m + 2) + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (t₀ * (Nat.clog 2 m + 3)) := by
          apply Nat.pow_le_pow_right (by omega)
          calc
            t₀ * (Nat.clog 2 m + 2) + 1 ≤ t₀ * (Nat.clog 2 m + 2) + t₀ := Nat.add_le_add_left ht1 _
            _ = t₀ * (Nat.clog 2 m + 3) := by ring
  have hmk_split : 2 ^ (m * k) = 2 ^ ((m - 1) * k) * 2 ^ k := by
    have hm_eq : m * k = (m - 1) * k + k := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]
    rw [hm_eq, Nat.pow_add]
  have hX₀_mul : 2 ^ ((m - 1) * k) * ((protoOf X₀).leafCount * 2 ^ k) ≤
      2 ^ ((m - 1) * k) * (p.leafCount * 2 ^ (t₀ * (Nat.clog 2 m + 3))) := by
    calc
      2 ^ ((m - 1) * k) * ((protoOf X₀).leafCount * 2 ^ k)
        = (protoOf X₀).leafCount * (2 ^ ((m - 1) * k) * 2 ^ k) := by ring
      _ = (protoOf X₀).leafCount * 2 ^ (m * k) := by rw [← hmk_split]
      _ ≤ p.leafCount * 2 ^ ((m - 1) * k) * ((2 * m) ^ t₀ * (t₀ + 1) + 1) := hX₀_le
      _ ≤ p.leafCount * 2 ^ ((m - 1) * k) * 2 ^ (t₀ * (Nat.clog 2 m + 3)) :=
          Nat.mul_le_mul_left _ hterm_pow
      _ = 2 ^ ((m - 1) * k) * (p.leafCount * 2 ^ (t₀ * (Nat.clog 2 m + 3))) := by ring
  refine ⟨protoOf X₀, fun a ha b hb => ?_,
    Nat.le_of_mul_le_mul_left hX₀_mul (Nat.pow_pos (by omega))⟩
  exact simProtoRec_correct t₀ d₀ r hm A₀ B₀ bitRel p hsol hfeas
    (Nat.le_pow_clog (by omega : 1 < 2) m) hrk_lt (Nat.le_refl d₀) p X₀ reachA₀ reachB₀ A₀ B₀ a b
    ha hb (fun a' ha' => ⟨ha', decide_eq_true ha'⟩)
    (fun b' hb' => ⟨hb', decide_eq_true hb'⟩) (fun _ _ _ _ _ _ _ _ => rfl)

/-- **Unified Deficiency GMWW Protocol Reduction (`gen_univRel_leafCount_lb`):**
From any protocol `p` solving `(A₀ × B₀) ⋄ U_k` (`SolvesGenUniv`), produces a coordinate-finding
protocol `π` on `A₀ × B₀` whose leaf count satisfies
`π.leafCount * 2 ^ k ≤ p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3))`. -/
theorem gen_univRel_leafCount_lb {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (A₀ B₀ : Finset (Assignment m)) (hAne : A₀.Nonempty) (hBne : B₀.Nonempty)
    (bitRel : Bool → Bool → Bool)
    (hfeas : ∀ a ∈ A₀, ∀ b ∈ B₀, ∃ j : Fin m, bitRel (a j) (b j) = true)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesGenUniv A₀ B₀ bitRel k p) :
    ∃ π : CommProtocol (Assignment m) (Assignment m) (Fin m),
      (∀ a ∈ A₀, ∀ b ∈ B₀, bitRel (a (π.run a b)) (b (π.run a b)) = true) ∧
      π.leafCount * 2 ^ k ≤
        p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := by
  let r := Nat.clog 2 m
  let t₀ := 8 * (m / k) + 8
  by_cases hsmall : k ≤ 2 * r
  · let XF : Fin m → Assignment k := fun _ => allFalseAssign k
    let YT : Fin m → Assignment k := fun _ => allTrueAssign k
    let π : CommProtocol (Assignment m) (Assignment m) (Fin m) :=
      (p.pullback (fun a => (XF, a)) (fun b => (YT, b))).mapOut
        (fun o => match o with | some ji => ji.1 | none => ⟨0, hm⟩)
    refine ⟨π, fun a ha b hb => ?_, ?_⟩
    · have hs := hsol XF YT a ha b hb
      have hrun : π.run a b =
          match p.run (XF, a) (YT, b) with | some ji => ji.1 | none => ⟨0, hm⟩ := by
        simp [π]
      rw [hrun]
      cases ho : p.run (XF, a) (YT, b) with
      | some ji =>
          rw [ho] at hs
          exact hs.1
      | none =>
          rw [ho] at hs
          rcases hs with ⟨j, _, heq⟩
          have hfalse := congrFun heq ⟨0, hk⟩
          simp [XF, YT, allFalseAssign, allTrueAssign] at hfalse
    · have hlf : π.leafCount = p.leafCount := by simp [π]
      have hexp : k ≤ t₀ * (Nat.clog 2 m + 3) := by
        have ht8 : 8 ≤ t₀ := by omega
        calc
          k ≤ 2 * r := hsmall
          _ ≤ 8 * (r + 3) := by omega
          _ ≤ t₀ * (r + 3) := Nat.mul_le_mul_right _ ht8
      rw [hlf]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
  · have hrk : 2 * r < k := Nat.lt_of_not_ge hsmall
    have hcore : SolvesGenUnivCore A₀ B₀ bitRel k p := fun X Y a ha b hb => by
      have hs := hsol X Y a ha b hb
      cases ho : p.run (X, a) (Y, b) with
      | some ji => rw [ho] at hs; exact hs.2
      | none => rw [ho] at hs; exact hs
    exact gen_univRel_leafCount_lb_large_k hm hk A₀ B₀ hAne hBne bitRel hfeas p hrk hcore

/-- **GMWW Semi-Monotone Leaf-Count Lower Bound (`semiMono_gmww_leafCount_lower_bound`):**
Every protocol solving `mKW(f) ⋄ U_k` for monotone non-constant `f` satisfies
`minMonoLeafSize f * 2 ^ k ≤ p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3))`. -/
theorem semiMono_gmww_leafCount_lower_bound {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (hf : IsMonotone f) (hnc : NonConstant f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    minMonoLeafSize f * 2 ^ k ≤
      p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := by
  let A₀ := (Finset.univ : Finset (Assignment m)).filter fun a => f a = true
  let B₀ := (Finset.univ : Finset (Assignment m)).filter fun b => f b = false
  have hAne : A₀.Nonempty :=
    ⟨allTrueAssign m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMonotone_nonConstant_extremes hf hnc).2⟩⟩
  have hBne : B₀.Nonempty :=
    ⟨allFalseAssign m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMonotone_nonConstant_extremes hf hnc).1⟩⟩
  have hsol_gen : SolvesGenUniv A₀ B₀ (fun a b => a && !b) k p := by
    intro X Y a ha b hb
    have h := hsol (X, a) (Y, b) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    cases ho : p.run (X, a) (Y, b) with
    | some ji =>
        rw [ho] at h
        rcases h with ⟨_, _, haj, hbj, hdiff⟩
        have ha' : a ji.1 = true := haj
        have hb' : b ji.1 = false := hbj
        exact ⟨by simp [ha', hb'], hdiff⟩
    | none =>
        rw [ho] at h
        rcases h with ⟨_, _, j, haj, hbj, heq⟩
        have ha' : a j = true := haj
        have hb' : b j = false := hbj
        exact ⟨j, by simp [ha', hb'], heq⟩
  have hfeas : ∀ a ∈ A₀, ∀ b ∈ B₀, ∃ j : Fin m, (a j && !b j) = true := by
    intro a ha b hb
    by_contra hnone
    push Not at hnone
    have hle : ∀ j : Fin m, a j = true → b j = true := fun j haj => by
      have hj := hnone j
      cases hbj : b j <;> simp_all
    have hft : f b = true := hf a b hle (Finset.mem_filter.mp ha).2
    have hff : f b = false := (Finset.mem_filter.mp hb).2
    rw [hft] at hff; cases hff
  obtain ⟨π, hπ_corr, hπ_le⟩ :=
    gen_univRel_leafCount_lb hm hk A₀ B₀ hAne hBne (fun a b => a && !b) hfeas p hsol_gen
  have hmin : minMonoLeafSize f ≤ π.leafCount := by
    apply (kw_min_leafCount_eq_monoLeafSize hm f hf).2 π
    intro a b ⟨ha, hb⟩
    have hc := hπ_corr a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc
  exact Nat.le_trans (Nat.mul_le_mul_right _ hmin) hπ_le

/-- Helper bound converting leaf count `≤ 2 ^ d` into `Nat.log2` depth comparison. -/
private theorem log2_le_of_le_pow {a d : Nat} (ha : 0 < a) (hle : a ≤ 2 ^ d) :
    Nat.log2 a ≤ d := by
  rw [Nat.log2_eq_log_two]
  have hlt : a < 2 ^ (d + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hlog : Nat.log 2 a < d + 1 :=
    (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega : a ≠ 0)).mpr hlt
  omega

/-- **GMWW Semi-Monotone Depth Lower Bound (`semiMono_gmww_depth_lower_bound`):**
Combines `semiMono_gmww_leafCount_lower_bound` with monotone Spira balancing
(`monoDepth_le_spira_log_leafSize`) to bound `minMonoDepth f + 4 * k` from below in terms of
`4 * p.depth` and `(8 * (m / k) + 8) * (Nat.clog 2 m + 3)`. -/
theorem semiMono_gmww_depth_lower_bound {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (hf : IsMonotone f) (hnc : NonConstant f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    minMonoDepth f + 4 * k ≤
      4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5 := by
  have hlf := semiMono_gmww_leafCount_lower_bound hm hk f hf hnc p hsol
  have hspira := monoDepth_le_spira_log_leafSize hf
  have hmin_pos : 0 < minMonoLeafSize f := minMonoLeafSize_pos hf
  have hlog_add : Nat.log2 (minMonoLeafSize f) + k ≤ Nat.log2 (minMonoLeafSize f * 2 ^ k) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    have hpow_le : 2 ^ (Nat.log 2 (minMonoLeafSize f) + k) ≤ minMonoLeafSize f * 2 ^ k := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2)
      (Nat.ne_of_gt (Nat.mul_pos hmin_pos (Nat.pow_pos (by omega))))).mpr hpow_le
  have hlog_ub : Nat.log2 (minMonoLeafSize f * 2 ^ k) ≤
      p.depth + (8 * (m / k) + 8) * (Nat.clog 2 m + 3) := by
    apply log2_le_of_le_pow (Nat.mul_pos hmin_pos (Nat.pow_pos (by omega)))
    calc
      minMonoLeafSize f * 2 ^ k ≤ p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := hlf
      _ ≤ 2 ^ p.depth * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) :=
          Nat.mul_le_mul_right _ (CommProtocol.leafCount_le_two_pow_depth p)
      _ = 2 ^ (p.depth + (8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := (Nat.pow_add _ _ _).symm
  omega

/-- **Unconditional `mKW(CLIQUE) ⋄ U_k` Lower Bound:**
Any protocol solving `mKW(f) ⋄ U_k` for a monotone function separating `(t^2 + 1)`-cliques from
`(t^2)`-colorings requires `t + 4 * k ≤ 4 * p.depth + 4 * ((8 * (n * n / k) + 8) * (Nat.clog 2 (n * n) + 3)) + 5`
(yielding `t / 4 + k - O(log n)` depth whenever `k ≥ n^2`). -/
theorem semiMono_clique_univRel_depth_lb {t n k : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (hk : 0 < k) (f : Assignment (n * n) → Bool) (hf : IsMonotone f)
    (hcl : ∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true)
    (hco : ∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false)
    (p : CommProtocol ((Fin (n * n) → Assignment k) × Assignment (n * n))
      ((Fin (n * n) → Assignment k) × Assignment (n * n)) (Option (Fin (n * n) × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    t + 4 * k ≤
      4 * p.depth + 4 * ((8 * (n * n / k) + 8) * (Nat.clog 2 (n * n) + 3)) + 5 := by
  have hm : 0 < n * n := by
    have : 2 ≤ t ^ 8 := by
      have : 2 ≤ t ^ 1 := by simpa using ht
      exact Nat.le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have hnc : NonConstant f := by
    have hcard_le : t ^ 2 + 1 ≤ n := by
      have ht2 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    obtain ⟨S, _, hScard⟩ := finset_exists_subset_card_eq (Finset.univ : Finset (Fin n))
      (p := t ^ 2 + 1) (by simpa using hcard_le)
    have ht2_pos : 0 < t ^ 2 := Nat.pow_pos (by omega)
    let col : Fin n → Fin (t ^ 2) := fun _ => ⟨0, ht2_pos⟩
    exact ⟨cliqueAssign S, coloringAssign col, by rw [hcl S hScard, hco col]; decide⟩
  have hmin_t : t ≤ minMonoDepth f := by
    obtain ⟨φ, hd, hcomp⟩ := minMonoDepth_achievable hf
    obtain ⟨π, hπdp, hπsol⟩ := (kw_monotone_depth_iff hm f (minMonoDepth f)).mpr ⟨φ, by omega, hcomp⟩
    exact Nat.le_trans (kw_clique_depth_lower_bound ht hn hcl hco hπsol) hπdp
  have hlb := semiMono_gmww_depth_lower_bound hm hk f hf hnc p hsol
  omega

/-- **Unconditional `mKW(PyrGen) ⋄ U_k` Lower Bound:**
Composes Raz–McKenzie's monotone lifting lower bound for `pyrGenEval h (M^5)` with `U_k`,
giving `(h - 1) * Nat.log 2 M + 8 * k ≤ 8 * p.depth + ...`. -/
theorem semiMono_pyrGen_univRel_depth_lb {h M k : Nat} (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (hk : 0 < k)
    (p : CommProtocol ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) ×
        Assignment (pyrGenVars h (M ^ 5)))
      ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) × Assignment (pyrGenVars h (M ^ 5)))
      (Option (Fin (pyrGenVars h (M ^ 5)) × Fin k)))
    (hsol : SolvesSemiMonoUniv (pyrGenEval h (M ^ 5) (by omega)
      (Nat.pow_pos (by
        have htri1 : 1 ≤ tri h := Nat.le_trans (by decide : 1 ≤ tri 1) (tri_mono (by omega))
        omega))) k p) :
    (h - 1) * Nat.log 2 M + 8 * k ≤
      8 * p.depth +
        8 * ((8 * (pyrGenVars h (M ^ 5) / k) + 8) *
          (Nat.clog 2 (pyrGenVars h (M ^ 5)) + 3)) + 10 := by
  let m := M ^ 5
  have htri1 : 1 ≤ tri h := Nat.le_trans (by decide : 1 ≤ tri 1) (tri_mono (by omega))
  have hMpos : 0 < M := by omega
  have hm1 : 1 ≤ m := Nat.pow_pos hMpos
  have hh1 : 1 ≤ h := by omega
  let f := pyrGenEval h m hh1 hm1
  have hf : IsMonotone f := fun z₁ z₂ hz h1 => pyrGenEval_monotone h m hh1 hm1 hz h1
  have hvars_pos : 0 < pyrGenVars h m := pyrGenVars_pos hh1 hm1
  have hnc : NonConstant f := by
    by_contra hconst
    let x0 : Assignment (pyrGenVars h m) := allFalseAssign (pyrGenVars h m)
    have hall : ∀ z : Assignment (pyrGenVars h m), f z = f x0 := fun z => by
      cases hz : f z <;> cases hx0 : f x0
      · rfl
      · exfalso; exact hconst ⟨x0, z, hx0, hz⟩
      · exfalso; exact hconst ⟨z, x0, hz, hx0⟩
      · rfl
    have hrm := razMcKenzie_monoFormula_pyrGen_depth_lb h M hh hM (.const (f x0))
      (fun z => by simpa [MonoFormula.eval, f, m] using (hall z).symm)
    have hlogM : 1 ≤ Nat.log 2 M :=
      (Nat.le_log_iff_pow_le (by omega) (Nat.ne_of_gt hMpos)).mpr (by omega)
    have hpos_lb : 1 ≤ (h - 1) * Nat.log 2 M := Nat.mul_pos (by omega) hlogM
    simp [MonoFormula.depth] at hrm
    omega
  obtain ⟨φ, hφ_dp, hφ_ev⟩ := minMonoDepth_achievable hf
  have hrm : (h - 1) * Nat.log 2 M ≤ 2 * minMonoDepth f := by
    have hlb := razMcKenzie_monoFormula_pyrGen_depth_lb h M hh hM φ
      (fun z => by simpa [f, m] using hφ_ev z)
    omega
  have hgmww := semiMono_gmww_depth_lower_bound hvars_pos hk f hf hnc p hsol
  dsimp only [m] at hgmww
  omega

/-- **Deficiency-Based GMWW Leaf-Count Bound for `KW(f) ⋄ U_k` (`gmww_deficiency_leafCount_lb`):**
Instantiates `gen_univRel_leafCount_lb_large_k` (with `kw_reduces_to_compUnivRel` for small `k`)
using `bitRel := fun a b => a != b`, reproving the non-monotone GMWW composition lower bound
directly from `PredictabilityAndDeficiencyCore`. -/
theorem gmww_deficiency_leafCount_lb {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (hnc : NonConstant f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesCompUnivRel f k p) :
    minDeMorganLeafSize f * 2 ^ k ≤
      p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := by
  by_cases hsmall : k ≤ 2 * Nat.clog 2 m
  · have hkw := (kw_reduces_to_compUnivRel hm hk f p hsol).1
    have hexp : k ≤ (8 * (m / k) + 8) * (Nat.clog 2 m + 3) := by
      have ht8 : 8 ≤ 8 * (m / k) + 8 := by omega
      calc
        k ≤ 2 * Nat.clog 2 m := hsmall
        _ ≤ 8 * (Nat.clog 2 m + 3) := by omega
        _ ≤ (8 * (m / k) + 8) * (Nat.clog 2 m + 3) := Nat.mul_le_mul_right _ ht8
    exact Nat.mul_le_mul hkw (Nat.pow_le_pow_right (by omega) hexp)
  · have hrk : 2 * Nat.clog 2 m < k := Nat.lt_of_not_ge hsmall
    let A₀ := (Finset.univ : Finset (Assignment m)).filter fun a => f a = true
    let B₀ := (Finset.univ : Finset (Assignment m)).filter fun b => f b = false
    rcases hnc with ⟨x0, y0, hxy⟩
    have hAne : A₀.Nonempty := by
      cases hx : f x0 with
      | true => exact ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      | false =>
          have hy : f y0 = true := by cases hy' : f y0 <;> simp_all
          exact ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hBne : B₀.Nonempty := by
      cases hx : f x0 with
      | false => exact ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      | true =>
          have hy : f y0 = false := by cases hy' : f y0 <;> simp_all
          exact ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hcore : SolvesGenUnivCore A₀ B₀ (fun a b => a != b) k p := by
      intro X Y a ha b hb
      have h := hsol (X, a) (Y, b) (by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        simp [compUnivPromise, ha', hb'])
      cases ho : p.run (X, a) (Y, b) with
      | some ji =>
          rw [ho] at h
          exact h
      | none =>
          rw [ho] at h
          rcases h with ⟨j, hne, heq⟩
          exact ⟨j, by simp [hne], heq⟩
    have hfeas : ∀ a ∈ A₀, ∀ b ∈ B₀, ∃ j : Fin m, (a j != b j) = true := by
      intro a ha b hb
      by_contra hnone
      push Not at hnone
      have heq : a = b := funext fun j => by
        have hj := hnone j
        cases ha' : a j <;> cases hb' : b j <;> simp_all
      have hft := (Finset.mem_filter.mp ha).2
      have hff := (Finset.mem_filter.mp hb).2
      rw [heq, hff] at hft; cases hft
    obtain ⟨π, hπ_corr, hπ_le⟩ :=
      gen_univRel_leafCount_lb_large_k hm hk A₀ B₀ hAne hBne (fun a b => a != b) hfeas p hrk hcore
    have hmin : minDeMorganLeafSize f ≤ π.leafCount := by
      apply (kw_min_leafCount_eq_deMorganLeafSize hm f).2 π
      intro a b ha hb
      have hbf : f b = false := by simpa using hb
      have hc := hπ_corr a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbf⟩)
      simpa using hc
    exact Nat.le_trans (Nat.mul_le_mul_right _ hmin) hπ_le

/-- **Deficiency-Based GMWW Depth Lower Bound (`gmww_deficiency_depth_lb`):**
Combines `gmww_deficiency_leafCount_lb` with Spira balancing `deMorganDepth_le_spira_log_leafSize`. -/
theorem gmww_deficiency_depth_lb {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (hnc : NonConstant f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesCompUnivRel f k p) :
    minDeMorganDepth f + 6 * k ≤
      6 * p.depth + 6 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 28 := by
  have hlf := gmww_deficiency_leafCount_lb hm hk f hnc p hsol
  have hspira := deMorganDepth_le_spira_log_leafSize f
  have hmin_pos : 0 < minDeMorganLeafSize f := by
    obtain ⟨φ, hle, _⟩ := minDeMorganLeafSize_achievable f
    exact Nat.lt_of_lt_of_le φ.leafSize_pos hle
  have hlog3 : Nat.log2 (3 * minDeMorganLeafSize f + 2) ≤ Nat.log2 (minDeMorganLeafSize f) + 3 := by
    have hlt2 : 3 * minDeMorganLeafSize f + 2 ≤ 2 ^ (Nat.log 2 (minDeMorganLeafSize f) + 3) := by
      have hlt : minDeMorganLeafSize f < 2 ^ (Nat.log 2 (minDeMorganLeafSize f) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) _
      have hpow_eq : 2 ^ (Nat.log 2 (minDeMorganLeafSize f) + 3) =
          4 * 2 ^ (Nat.log 2 (minDeMorganLeafSize f) + 1) := by
        rw [show Nat.log 2 (minDeMorganLeafSize f) + 3 =
          (Nat.log 2 (minDeMorganLeafSize f) + 1) + 2 from by omega, Nat.pow_add]
        ring
      have : 4 * (minDeMorganLeafSize f + 1) ≤ 4 * 2 ^ (Nat.log 2 (minDeMorganLeafSize f) + 1) :=
        Nat.mul_le_mul_left 4 hlt
      omega
    rw [← Nat.log2_eq_log_two] at hlt2
    exact log2_le_of_le_pow (by omega) hlt2
  have hlog_add : Nat.log2 (minDeMorganLeafSize f) + k ≤ Nat.log2 (minDeMorganLeafSize f * 2 ^ k) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    have hpow_le : 2 ^ (Nat.log 2 (minDeMorganLeafSize f) + k) ≤ minDeMorganLeafSize f * 2 ^ k := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2)
      (Nat.ne_of_gt (Nat.mul_pos hmin_pos (Nat.pow_pos (by omega))))).mpr hpow_le
  have hlog_ub : Nat.log2 (minDeMorganLeafSize f * 2 ^ k) ≤
      p.depth + (8 * (m / k) + 8) * (Nat.clog 2 m + 3) := by
    apply log2_le_of_le_pow (Nat.mul_pos hmin_pos (Nat.pow_pos (by omega)))
    calc
      minDeMorganLeafSize f * 2 ^ k ≤ p.leafCount * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := hlf
      _ ≤ 2 ^ p.depth * 2 ^ ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) :=
          Nat.mul_le_mul_right _ (CommProtocol.leafCount_le_two_pow_depth p)
      _ = 2 ^ (p.depth + (8 * (m / k) + 8) * (Nat.clog 2 m + 3)) := (Nat.pow_add _ _ _).symm
  omega

/-! ## Section 4: Exact Khrapchenko Composition for `f ⋄ PARITY_k` over Arbitrary Outer `f` -/

/-- Blockwise parity projection mapping a `(m * k)`-bit assignment `z` to the `m`-bit vector
`j ↦ parityFn k (blockSlice z j)`. -/
def parityBlocks {m : Nat} (k : Nat) (z : Assignment (m * k)) : Assignment m :=
  fun j => parityFn k (blockSlice z j)

/-- Relates `blockComp f (parityFn k)` to `f ∘ parityBlocks k`. -/
theorem blockComp_parity_eq {m k : Nat} (f : Assignment m → Bool) (z : Assignment (m * k)) :
    blockComp f (parityFn k) z = f (parityBlocks k z) := rfl

/-- Updating bit `blockCoord j i` in `z` flips coordinate `j` of `parityBlocks k z` while
leaving all other coordinates unchanged. -/
theorem parityBlocks_update_blockCoord {m k : Nat} (hk : 0 < k) (z : Assignment (m * k))
    (j : Fin m) (i : Fin k) :
    parityBlocks k (Function.update z (blockCoord j i) (!z (blockCoord j i))) =
      Function.update (parityBlocks k z) j (!(parityBlocks k z j)) := by
  funext j'
  dsimp only [parityBlocks]
  by_cases hj : j' = j
  · subst hj
    have hslice : blockSlice (Function.update z (blockCoord j' i) (!z (blockCoord j' i))) j' =
        Function.update (blockSlice z j') i (!(blockSlice z j' i)) := by
      funext i'
      dsimp only [blockSlice]
      by_cases hi : i' = i
      · subst hi; simp [Function.update]
      · have hne : blockCoord j' i' ≠ blockCoord j' i := fun heq => by
          have := congrArg (blockOff hk) heq
          rw [blockOff_blockCoord hk, blockOff_blockCoord hk] at this
          exact hi this
        simp [Function.update, hne, hi, blockSlice]
    rw [hslice, parityFn_update_not]
    simp [Function.update]
  · have hslice : blockSlice (Function.update z (blockCoord j i) (!z (blockCoord j i))) j' =
        blockSlice z j' := by
      funext i'
      dsimp only [blockSlice]
      have hne : blockCoord j' i' ≠ blockCoord j i := fun heq => by
        have := congrArg (blockIdx hk) heq
        rw [blockIdx_blockCoord hk, blockIdx_blockCoord hk] at this
        exact hj this
      simp [Function.update, hne]
    rw [hslice]
    simp [parityBlocks, Function.update, hj]

/-- Preimage fiber of a single outer assignment `a : Assignment m` under `parityBlocks k`. -/
def parityFiber {m : Nat} (k : Nat) (a : Assignment m) : Finset (Assignment (m * k)) :=
  Finset.univ.filter fun z => parityBlocks k z = a

/-- Lifted set of `(m * k)`-bit assignments whose block parities belong to `A₀`. -/
def liftParitySet {m : Nat} (k : Nat) (A₀ : Finset (Assignment m)) :
    Finset (Assignment (m * k)) :=
  Finset.univ.filter fun z => parityBlocks k z ∈ A₀

/-- Exact half-cube parity fiber cardinality: `|{ v : Assignment k | parityFn k v = b }| = 2 ^ (k - 1)`
for every `k ≥ 1` and `b : Bool`. -/
theorem card_parityFn_fiber {k : Nat} (hk : 0 < k) (b : Bool) :
    ((Finset.univ : Finset (Assignment k)).filter fun v => parityFn k v = b).card =
      2 ^ (k - 1) := by
  let FT := (Finset.univ : Finset (Assignment k)).filter fun v => parityFn k v = true
  let FF := (Finset.univ : Finset (Assignment k)).filter fun v => parityFn k v = false
  let flip0 : Assignment k → Assignment k := fun v => Function.update v ⟨0, hk⟩ (!v ⟨0, hk⟩)
  have hinv : ∀ v : Assignment k, flip0 (flip0 v) = v := fun v => by
    funext i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [flip0, Function.update]
    · simp [flip0, Function.update, hi]
  have hflip : ∀ v : Assignment k, parityFn k (flip0 v) = !parityFn k v :=
    fun v => parityFn_update_not v ⟨0, hk⟩
  have hTF : FT.card = FF.card := by
    refine Finset.card_bij (fun v _ => flip0 v) ?_ ?_ ?_
    · intro v hv
      have hvt := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hflip v, hvt]⟩
    · intro v₁ _ v₂ _ heq
      calc
        v₁ = flip0 (flip0 v₁) := (hinv v₁).symm
        _ = flip0 (flip0 v₂) := congrArg flip0 heq
        _ = v₂ := hinv v₂
    · intro w hw
      have hwf := (Finset.mem_filter.mp hw).2
      refine ⟨flip0 w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv w⟩
      simp [hflip w, hwf]
  have hunion : FT ∪ FF = Finset.univ := by
    ext v
    simp only [FT, FF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases parityFn k v <;> simp
  have hdisj : Disjoint FT FF := by
    rw [Finset.disjoint_left]
    intro v hvT hvF
    have h1 := (Finset.mem_filter.mp hvT).2
    have h2 := (Finset.mem_filter.mp hvF).2
    rw [h1] at h2; cases h2
  have hsum : FT.card + FF.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
  cases b <;> dsimp only [FT, FF] at hTF hsum <;> omega

/-- Exact cardinality of `parityFiber k a`: `(parityFiber k a).card = 2 ^ (m * (k - 1))`. -/
theorem card_parityFiber {m k : Nat} (hk : 0 < k) (a : Assignment m) :
    (parityFiber k a).card = 2 ^ (m * (k - 1)) := by
  let e := blockMatEquiv m k hk
  let S := Fintype.piFinset fun j : Fin m =>
    (Finset.univ : Finset (Assignment k)).filter fun v => parityFn k v = a j
  have hcard_eq : (parityFiber k a).card = S.card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      have hza := (Finset.mem_filter.mp hz).2
      rw [Fintype.mem_piFinset]
      intro j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [parityBlocks, e, blockMatEquiv] using congrFun hza j⟩
    · intro z₁ _ z₂ _ heq
      exact e.injective heq
    · intro X hX
      rw [Fintype.mem_piFinset] at hX
      refine ⟨e.symm X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => ?_⟩,
        e.apply_symm_apply X⟩
      have hj := (Finset.mem_filter.mp (hX j)).2
      simpa [parityBlocks, e, blockMatEquiv, blockSlice_blockJoin] using hj
  rw [hcard_eq, Fintype.card_piFinset]
  calc
    ∏ j : Fin m, ((Finset.univ : Finset (Assignment k)).filter fun v => parityFn k v = a j).card
      = ∏ _j : Fin m, 2 ^ (k - 1) := Finset.prod_congr rfl fun j _ => card_parityFn_fiber hk (a j)
    _ = (2 ^ (k - 1)) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = 2 ^ (m * (k - 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Exact lifted set cardinality: `(liftParitySet k A₀).card = A₀.card * 2 ^ (m * (k - 1))`. -/
theorem card_liftParitySet {m k : Nat} (hk : 0 < k) (A₀ : Finset (Assignment m)) :
    (liftParitySet k A₀).card = A₀.card * 2 ^ (m * (k - 1)) := by
  have hunion : liftParitySet k A₀ = A₀.biUnion (parityFiber k) := by
    ext z
    simp only [liftParitySet, parityFiber, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hz; exact ⟨parityBlocks k z, hz, rfl⟩
    · rintro ⟨a, ha, hza⟩; rwa [hza]
  rw [hunion, Finset.card_biUnion]
  · calc
      ∑ a ∈ A₀, (parityFiber k a).card = ∑ _a ∈ A₀, 2 ^ (m * (k - 1)) :=
        Finset.sum_congr rfl fun a _ => card_parityFiber hk a
      _ = A₀.card * 2 ^ (m * (k - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    exact hne (h1.symm.trans h2)

/-- Exact Khrapchenko edge lifting identity: for arbitrary `A₀ B₀ : Finset (Assignment m)` and
`0 < k`, lifting across `parityFn k` multiplies `|(khrapchenkoEdges A₀ B₀)|` by
`k * 2 ^ (m * (k - 1))`. -/
theorem card_khrapchenkoEdges_liftParitySet {m k : Nat} (hk : 0 < k)
    (A₀ B₀ : Finset (Assignment m)) :
    (khrapchenkoEdges (liftParitySet k A₀) (liftParitySet k B₀)).card =
      (khrapchenkoEdges A₀ B₀).card * k * 2 ^ (m * (k - 1)) := by
  let fiberEdge : Assignment m × Fin m → Finset (Assignment (m * k) × Fin (m * k)) :=
    fun aj => (parityFiber k aj.1) ×ˢ
      ((Finset.univ : Finset (Fin k)).image fun i => blockCoord aj.2 i)
  have hunion : khrapchenkoEdges (liftParitySet k A₀) (liftParitySet k B₀) =
      (khrapchenkoEdges A₀ B₀).biUnion fiberEdge := by
    ext zc
    rcases zc with ⟨z, c⟩
    simp only [khrapchenkoEdges, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, liftParitySet, parityFiber, fiberEdge, Finset.mem_image]
    constructor
    · rintro ⟨hzA, hupdB⟩
      let j := blockIdx hk c
      let i := blockOff hk c
      have hc_eq : blockCoord j i = c := blockCoord_blockIdx_blockOff hk c
      have hupd' : Function.update (parityBlocks k z) j (!(parityBlocks k z j)) ∈ B₀ := by
        rw [← parityBlocks_update_blockCoord hk z j i, hc_eq]
        exact hupdB
      exact ⟨(parityBlocks k z, j), ⟨hzA, hupd'⟩, rfl, ⟨i, hc_eq⟩⟩
    · rintro ⟨⟨a, j⟩, ⟨haA, hupdB⟩, hza, ⟨i, hci⟩⟩
      rw [← hci, parityBlocks_update_blockCoord hk z j i, hza]
      exact ⟨haA, hupdB⟩
  rw [hunion, Finset.card_biUnion]
  · calc
      ∑ aj ∈ khrapchenkoEdges A₀ B₀, (fiberEdge aj).card
        = ∑ aj ∈ khrapchenkoEdges A₀ B₀, (2 ^ (m * (k - 1)) * k) := by
          refine Finset.sum_congr rfl fun aj _ => ?_
          dsimp only [fiberEdge]
          rw [Finset.card_product, card_parityFiber hk aj.1, Finset.card_image_of_injective]
          · simp
          · intro i₁ i₂ heq
            have := congrArg (blockOff hk) heq
            simpa [blockOff_blockCoord hk] using this
      _ = (khrapchenkoEdges A₀ B₀).card * (2 ^ (m * (k - 1)) * k) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (khrapchenkoEdges A₀ B₀).card * k * 2 ^ (m * (k - 1)) := by ring
  · intro aj₁ _ aj₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨z, c⟩ h1 h2
    simp only [fiberEdge, Finset.mem_product, parityFiber, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, Finset.mem_image] at h1 h2
    rcases h1 with ⟨hz1, ⟨i₁, hc1⟩⟩
    rcases h2 with ⟨hz2, ⟨i₂, hc2⟩⟩
    have hj_eq : aj₁.2 = aj₂.2 := by
      have h := congrArg (blockIdx hk) (hc1.trans hc2.symm)
      simpa [blockIdx_blockCoord hk] using h
    exact hne (Prod.ext (hz1.symm.trans hz2) hj_eq)

/-- **Exact Khrapchenko Multiplicative Leaf-Size Composition for `f ⋄ PARITY_k` (Arbitrary Outer `f`):**
For ANY `f : Assignment m → Bool`, ANY `A₀ ⊆ f⁻¹(true)`, `B₀ ⊆ f⁻¹(false)`, and `k ≥ 1`,
the lifted formula leaf size satisfies
`(khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2 ≤ minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card`. -/
theorem khrapchenko_blockComp_parity_leafSize_lb {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m))
    (hA₀ : ∀ a ∈ A₀, f a = true) (hB₀ : ∀ b ∈ B₀, f b = false) :
    (khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2 ≤
      minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card := by
  obtain ⟨φ, hφ_leaf, hφ_eval⟩ := minDeMorganLeafSize_achievable (blockComp f (parityFn k))
  let AL := liftParitySet k A₀
  let BL := liftParitySet k B₀
  have hAL : ∀ z ∈ AL, φ.eval z = true := fun z hz => by
    rw [hφ_eval z, blockComp_parity_eq]
    exact hA₀ _ (Finset.mem_filter.mp hz).2
  have hBL : ∀ z ∈ BL, φ.eval z = false := fun z hz => by
    rw [hφ_eval z, blockComp_parity_eq]
    exact hB₀ _ (Finset.mem_filter.mp hz).2
  have hkhr := khrapchenko_leafSize_lb φ AL BL hAL hBL
  have hE : (khrapchenkoEdges AL BL).card =
      (khrapchenkoEdges A₀ B₀).card * k * 2 ^ (m * (k - 1)) :=
    card_khrapchenkoEdges_liftParitySet hk A₀ B₀
  have hA : AL.card = A₀.card * 2 ^ (m * (k - 1)) := card_liftParitySet hk A₀
  have hB : BL.card = B₀.card * 2 ^ (m * (k - 1)) := card_liftParitySet hk B₀
  rw [hE, hA, hB] at hkhr
  let P := 2 ^ (m * (k - 1))
  have hPpos : 0 < P ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
  have hmul : P ^ 2 * ((khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2) ≤
      P ^ 2 * (minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card) := by
    calc
      P ^ 2 * ((khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2)
        = ((khrapchenkoEdges A₀ B₀).card * k * P) ^ 2 := by ring
      _ ≤ φ.leafSize * (A₀.card * P) * (B₀.card * P) := hkhr
      _ ≤ minDeMorganLeafSize (blockComp f (parityFn k)) * (A₀.card * P) * (B₀.card * P) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hφ_leaf)
      _ = P ^ 2 * (minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hPpos

/-- **Additive Depth Composition for `f ⋄ PARITY_k` via Khrapchenko Potential:**
Whenever `(A₀, B₀)` achieves Khrapchenko ratio `K` (`K * A₀.card * B₀.card ≤ |E|²`),
`Nat.clog 2 (K * k ^ 2) ≤ minDeMorganDepth (blockComp f (parityFn k))`. -/
theorem khrapchenko_blockComp_parity_depth_lb {m k K : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m))
    (hAne : A₀.Nonempty) (hBne : B₀.Nonempty)
    (hA₀ : ∀ a ∈ A₀, f a = true) (hB₀ : ∀ b ∈ B₀, f b = false)
    (hK : K * A₀.card * B₀.card ≤ (khrapchenkoEdges A₀ B₀).card ^ 2) :
    Nat.clog 2 (K * k ^ 2) ≤ minDeMorganDepth (blockComp f (parityFn k)) := by
  have hleaf := khrapchenko_blockComp_parity_leafSize_lb hk f A₀ B₀ hA₀ hB₀
  have hAB : 0 < A₀.card * B₀.card :=
    Nat.mul_pos (Finset.card_pos.mpr hAne) (Finset.card_pos.mpr hBne)
  have hmul : A₀.card * B₀.card * (K * k ^ 2) ≤
      A₀.card * B₀.card * minDeMorganLeafSize (blockComp f (parityFn k)) := by
    calc
      A₀.card * B₀.card * (K * k ^ 2) = (K * A₀.card * B₀.card) * k ^ 2 := by ring
      _ ≤ (khrapchenkoEdges A₀ B₀).card ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ hK
      _ ≤ minDeMorganLeafSize (blockComp f (parityFn k)) * A₀.card * B₀.card := hleaf
      _ = A₀.card * B₀.card * minDeMorganLeafSize (blockComp f (parityFn k)) := by ring
  have hleaf_ge : K * k ^ 2 ≤ minDeMorganLeafSize (blockComp f (parityFn k)) :=
    Nat.le_of_mul_le_mul_left hmul hAB
  have hleaf_le_dp : minDeMorganLeafSize (blockComp f (parityFn k)) ≤
      2 ^ minDeMorganDepth (blockComp f (parityFn k)) :=
    minDeMorganLeafSize_le_two_pow_depth (blockComp f (parityFn k))
  exact Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr (Nat.le_trans hleaf_ge hleaf_le_dp)

/-- **Tightness & Bypassing `strong_kw_comp_reduction_blocked`:**
Although `or2Fn ⋄ xor2Fn` defeats naive strong KW composition (`strong_kw_comp_reduction_blocked`),
lifted Khrapchenko composition immediately proves the exact sharp lower bounds
`8 ≤ minDeMorganLeafSize (blockComp or2Fn xor2Fn)` and
`3 ≤ minDeMorganDepth (blockComp or2Fn xor2Fn)`. -/
theorem or2_xor2_khrapchenko_sharp_lb :
    8 ≤ minDeMorganLeafSize (blockComp or2Fn xor2Fn) ∧
    3 ≤ minDeMorganDepth (blockComp or2Fn xor2Fn) := by
  have hxor : xor2Fn = parityFn 2 := by
    funext u
    have : u 0 = u ⟨0, by omega⟩ := rfl
    have : u 1 = u ⟨1, by omega⟩ := rfl
    cases hu0 : u ⟨0, by omega⟩ <;> cases hu1 : u ⟨1, by omega⟩ <;>
      simp [xor2Fn, parityFn, List.finRange, List.foldl, hu0, hu1]
  let a₁ : Assignment 2 := fun i => decide (i.val = 0)
  let a₂ : Assignment 2 := fun i => decide (i.val = 1)
  let b₀ : Assignment 2 := fun _ => false
  let A₀ : Finset (Assignment 2) := {a₁, a₂}
  let B₀ : Finset (Assignment 2) := {b₀}
  have ha12 : a₁ ≠ a₂ := fun heq => by
    have := congrFun heq ⟨0, by omega⟩
    simp [a₁, a₂] at this
  have hAcard : A₀.card = 2 := Finset.card_pair ha12
  have hBcard : B₀.card = 1 := Finset.card_singleton b₀
  have hA₀ : ∀ a ∈ A₀, or2Fn a = true := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · simp [or2Fn, a₁]
    · rw [Finset.mem_singleton.mp ha']; simp [or2Fn, a₂]
  have hB₀ : ∀ b ∈ B₀, or2Fn b = false := by
    intro b hb
    rw [Finset.mem_singleton.mp hb]; simp [or2Fn, b₀]
  have he1 : (a₁, ⟨0, by omega⟩) ∈ khrapchenkoEdges A₀ B₀ := by
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨Finset.mem_insert_self a₁ _, Finset.mem_singleton.mpr ?_⟩
    funext i
    rcases i with ⟨_ | _ | i', hi'⟩
    · simp [Function.update, a₁, b₀]
    · simp [Function.update, a₁, b₀]
    · omega
  have he2 : (a₂, ⟨1, by omega⟩) ∈ khrapchenkoEdges A₀ B₀ := by
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂), Finset.mem_singleton.mpr ?_⟩
    funext i
    rcases i with ⟨_ | _ | i', hi'⟩
    · simp [Function.update, a₂, b₀]
    · simp [Function.update, a₂, b₀]
    · omega
  have hne_e : ((a₁, (⟨0, by omega⟩ : Fin 2)) : Assignment 2 × Fin 2) ≠ (a₂, ⟨1, by omega⟩) :=
    fun heq => ha12 (congrArg Prod.fst heq)
  have hE_ge : 2 ≤ (khrapchenkoEdges A₀ B₀).card := by
    have hsub : ({(a₁, ⟨0, by omega⟩), (a₂, ⟨1, by omega⟩)} : Finset (Assignment 2 × Fin 2)) ⊆
        khrapchenkoEdges A₀ B₀ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact he1
      · rw [Finset.mem_singleton.mp hx']; exact he2
    calc
      2 = ({(a₁, ⟨0, by omega⟩), (a₂, ⟨1, by omega⟩)} : Finset (Assignment 2 × Fin 2)).card :=
        (Finset.card_pair hne_e).symm
      _ ≤ (khrapchenkoEdges A₀ B₀).card := Finset.card_le_card hsub
  have hK : 2 * A₀.card * B₀.card ≤ (khrapchenkoEdges A₀ B₀).card ^ 2 := by
    rw [hAcard, hBcard]
    nlinarith
  rw [hxor]
  have hleaf := khrapchenko_blockComp_parity_leafSize_lb (k := 2) (by omega) or2Fn A₀ B₀ hA₀ hB₀
  have hleaf8 : 8 ≤ minDeMorganLeafSize (blockComp or2Fn (parityFn 2)) := by
    rw [hAcard, hBcard] at hleaf
    have h16 : 16 ≤ (khrapchenkoEdges A₀ B₀).card ^ 2 * 2 ^ 2 := by nlinarith
    omega
  have hdepth3 : 3 ≤ minDeMorganDepth (blockComp or2Fn (parityFn 2)) := by
    have hd := khrapchenko_blockComp_parity_depth_lb (k := 2) (by omega) or2Fn A₀ B₀
      ⟨a₁, Finset.mem_insert_self _ _⟩ ⟨b₀, Finset.mem_singleton_self _⟩ hA₀ hB₀ hK
    have hclog : Nat.clog 2 (2 * 2 ^ 2) = 3 := by decide
    omega
  exact ⟨hleaf8, hdepth3⟩

end PNP.SemiMonotoneKRWComposition
