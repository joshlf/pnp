/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import PNP.GMZ23BiasedInfluenceAndDebiasingCore
import PNP.GMZ23LinearCliqueThresholdCore

/-!
# Hidden Subset All-or-Nothing and Planted `k`-Clique `AC⁰` Lower Bounds (GMZ23)

This module formalizes Sections 4, 7, 8, and 9 of David Gamarnik, Elchanan Mossel, and Ilias Zadik,
*Sharp Thresholds Imply Circuit Lower Bounds: from random 2-SAT to Planted Clique*
(`arXiv:2311.04204v3`, `doi:10.48550/arXiv.2311.04204`):

1. **Multi-Output `AC⁰` and Fixed-Subset Equality Circuit (`Section 1`):**
   - Defines multi-output unbounded-fan-in De Morgan circuits `MultiDeMorganAC0 N M`.
   - Given `C : MultiDeMorganAC0 N N` and fixed `S : Fin N → Bool`, constructs
     `fixedSubsetEqualityCircuit C S : DeMorganAC0 N` computing `decide (C.eval (obs S X) = S)`
     directly via input restriction `S ∨ X`, a De Morgan dual copy, and one top `AND` gate —
     achieving exact size `2 * s + 1` and depth `≤ d + 1` (tighter than GMZ23's `O(s + N)` and
     `d + 3`).
2. **Hidden Subset Problem, AoN Phenomenon, and Theorem 4.5 (`Section 2`):**
   - Formalizes `HiddenPrior`, `recoveryProb`, `ExhibitsAoN`, and `SolvesHiddenSubset`.
   - Proves `gmz23_hidden_subset_aon_ac0_lb` (GMZ23 Theorem 4.5): averaging over `S ~ P` extracts a
     worst-case hidden subset `S₀` with jump `≥ 4 / 5` across the AoN window and applies
     `gmz23_sharp_threshold_ac0_lb` (GMZ23 Theorem 2.2) to derive the exact `- 6` depth and
     `exp(c₃ * Q^{1/(d+6)})` size lower-bound dichotomy.
3. **Dense Planted `k`-Clique AoN — Lemma 8.1 (`Section 3`):**
   - Encodes the planted `k`-clique prior `plantedCliquePrior n k` on `N = C(n, 2)` edges.
   - Proves the "All" regime via exact overlap counts `C(k, ℓ) C(n - k, k - ℓ)`, unimodal log-derivative
     bounds on `1 ≤ ℓ ≤ ⌊(1 - δ') k⌋`, and the repaired `[GMZ23-E1]` Eq. `(9.18)` lower summation index
     `δ' := δ / 3` (`M + 1 ≤ ℓ ≤ k - 1`, eliminating the missing `(1 - δ') k < ℓ < (1 - δ) k` gap).
   - Proves the "Nothing" regime via the exact likelihood ratio `P_planted(Y) = (Z(Y) / Λ) * weight p Y`
     and a universal Bayes upper bound `recoveryProb ≤ 1 / Λ ≤ 1 / 128 < 1 / 10` for every estimator `A`.
   - Packages both regimes in `gmz23_lemma8_1_planted_clique_aon`.
4. **Dense Planted `k`-Clique `AC⁰` Lower Bound — Theorem 4.7 (`Section 4`):**
   - Proves `gmz23_planted_clique_ac0_lb` (GMZ23 Theorem 4.7): for every `0 < δ < 1 / 3`, `0 < η < 1 / 4`,
     and super-logarithmic `k ≤ n^{1/3 - δ}`, any `DeMorganAC0` circuit solving planted `k`-clique satisfies
     either `d ≥ (1 / 2 - η) * (log₂ k / log₂(log₂ n))` or
     `s ≥ (1 / 12) * exp((log 2 / 19353600) * k ^ (1 / (d + 6)))`.
-/

set_option autoImplicit false

namespace PNP.GMZ23PlantedCliqueAndAoNTheorem

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.RossmanAC0
open PNP.GMZ23BiasedInfluenceAndDebiasingCore
open PNP.GMZ23LinearCliqueThresholdCore

/-! ## Section 1: Multi-Output `AC⁰` Circuits and Fixed-Subset Equality Circuit -/

/-- Multi-output unbounded-fan-in De Morgan `AC⁰` circuit from `{0, 1}^N` to `{0, 1}^M`. -/
structure MultiDeMorganAC0 (N M : ℕ) : Type where
  -- Topologically ordered shared gate list.
  gates : List (DMGate N)
  -- Output gate index for each of the `M` output coordinates.
  outputs : Fin M → ℕ

/-- Evaluate a `MultiDeMorganAC0 N M` circuit on input `x : Fin N → Bool`. -/
def MultiDeMorganAC0.eval {N M : ℕ} (C : MultiDeMorganAC0 N M) (x : Fin N → Bool) :
    Fin M → Bool :=
  fun j => (dmEvalGates x C.gates []).getD (C.outputs j) false

/-- Well-formedness of a `MultiDeMorganAC0 N M` circuit: every output index is in bounds and every
gate only references strictly earlier gates. -/
def MultiDeMorganAC0.WellFormed {N M : ℕ} (C : MultiDeMorganAC0 N M) : Prop :=
  (∀ j : Fin M, C.outputs j < C.gates.length) ∧
    ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- Overall depth of a `MultiDeMorganAC0 N M` circuit. -/
def MultiDeMorganAC0.depth {N M : ℕ} (C : MultiDeMorganAC0 N M) : ℕ :=
  (dmDepths C.gates).foldl max 0

/-- Bitwise observation `Y = S ∨ X` in the Hidden Subset Problem. -/
def obs {N : ℕ} (S X : Fin N → Bool) : Fin N → Bool :=
  fun i => S i || X i

/-- Restrict a single `DMGate N` by fixing every coordinate with `S i = true` to `true`, so
evaluating on `X` equals evaluating the original gate on `obs S X = S ∨ X`. -/
def restrictDMGate {N : ℕ} (S : Fin N → Bool) : DMGate N → DMGate N
  | .lit l => if S l.var then .const l.pos else .lit l
  | .const b => .const b
  | .andGate cs => .andGate cs
  | .orGate cs => .orGate cs

/-- De Morgan dual of a `DMGate N` with all child gate indices shifted by `off`. -/
def dualShiftDMGate {N : ℕ} (off : ℕ) : DMGate N → DMGate N
  | .lit l => .lit ⟨l.var, !l.pos⟩
  | .const b => .const (!b)
  | .andGate cs => .orGate (cs.map (· + off))
  | .orGate cs => .andGate (cs.map (· + off))

/-- Given a multi-output circuit `C : MultiDeMorganAC0 N N` and a fixed hidden subset
`S : Fin N → Bool`, construct a single-output `DeMorganAC0 N` circuit of exact size
`2 * C.gates.length + 1` and depth `≤ C.depth + 1` computing `decide (C.eval (obs S X) = S)`. -/
def fixedSubsetEqualityCircuit {N : ℕ} (C : MultiDeMorganAC0 N N) (S : Fin N → Bool) :
    DeMorganAC0 N :=
  let s := C.gates.length
  let gs₁ := C.gates.map (restrictDMGate S)
  let gs₂ := gs₁.map (dualShiftDMGate s)
  let topChildren := (List.finRange N).map fun j : Fin N =>
    if S j then C.outputs j else s + C.outputs j
  { gates := gs₁ ++ gs₂ ++ [DMGate.andGate topChildren]
    output := 2 * s }

/-- Helper: `dmEvalGates` length equals `prev.length + gs.length`. -/
private theorem dmEvalGates_len {N : ℕ} (x : Fin N → Bool) (gs : List (DMGate N))
    (prev : List Bool) : (dmEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [dmEvalGates]
  | cons g gs ih =>
      unfold dmEvalGates
      simp only [List.foldl_cons]
      have h := ih (prev ++ [g.eval x prev])
      unfold dmEvalGates at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega

/-- Helper: `dmEvalGates` on a concatenation feeds the first result into the second. -/
private theorem dmEvalGates_append {N : ℕ} (x : Fin N → Bool) (gs₁ gs₂ : List (DMGate N))
    (prev : List Bool) :
    dmEvalGates x (gs₁ ++ gs₂) prev = dmEvalGates x gs₂ (dmEvalGates x gs₁ prev) := by
  unfold dmEvalGates
  exact List.foldl_append

/-- Helper: `dmEvalGates` preserves `prev` as an exact prefix. -/
private theorem dmEvalGates_prefix {N : ℕ} (x : Fin N → Bool) (gs : List (DMGate N))
    (prev : List Bool) : ∃ rest : List Bool, dmEvalGates x gs prev = prev ++ rest := by
  induction gs generalizing prev with
  | nil => exact ⟨[], by simp [dmEvalGates]⟩
  | cons g gs ih =>
      unfold dmEvalGates
      simp only [List.foldl_cons]
      obtain ⟨rest, hrest⟩ := ih (prev ++ [g.eval x prev])
      unfold dmEvalGates at hrest
      exact ⟨g.eval x prev :: rest, by simpa [List.append_assoc] using hrest⟩

/-- Helper: `restrictDMGate S` preserves `valid`. -/
private theorem restrictDMGate_valid {N : ℕ} (S : Fin N → Bool) (pos : ℕ) (g : DMGate N) :
    (restrictDMGate S g).valid pos = g.valid pos := by
  cases g with
  | lit l => dsimp only [restrictDMGate]; cases S l.var <;> rfl
  | const b => rfl
  | andGate cs => rfl
  | orGate cs => rfl

/-- Helper: evaluating `restrictDMGate S g` on `X` equals evaluating `g` on `obs S X`. -/
private theorem restrictDMGate_eval {N : ℕ} (S X : Fin N → Bool) (prev : List Bool)
    (g : DMGate N) : (restrictDMGate S g).eval X prev = g.eval (obs S X) prev := by
  cases g with
  | lit l =>
      dsimp only [restrictDMGate]
      cases hS : S l.var
      · simp [DMGate.eval, Lit.eval, obs, hS]
      · simp [DMGate.eval, Lit.eval, obs, hS]
  | const b => rfl
  | andGate cs => rfl
  | orGate cs => rfl

/-- Helper: `dmEvalGates X (gs.map (restrictDMGate S)) prev = dmEvalGates (obs S X) gs prev`. -/
private theorem dmEvalGates_restrict {N : ℕ} (S X : Fin N → Bool) (gs : List (DMGate N))
    (prev : List Bool) :
    dmEvalGates X (gs.map (restrictDMGate S)) prev = dmEvalGates (obs S X) gs prev := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      unfold dmEvalGates
      simp only [List.map_cons, List.foldl_cons, restrictDMGate_eval]
      exact ih (prev ++ [g.eval (obs S X) prev])

/-- Helper: `getD` on `a ++ b` at index `a.length + i` reads `b.getD i`. -/
private theorem getD_append_right_shift {α : Type*} (a b : List α) (i : ℕ) (d : α) :
    (a ++ b).getD (a.length + i) d = b.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right a.length i),
    Nat.add_sub_cancel_left]

/-- Helper: `getD` on `a ++ b` at index `i < a.length` reads `a.getD i`. -/
private theorem getD_append_left_lt {α : Type*} (a b : List α) {i : ℕ} (hi : i < a.length)
    (d : α) : (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: `getD` on `l.map (!·)` at index `i < l.length` equals `!(l.getD i false)`. -/
private theorem getD_map_not {l : List Bool} {i : ℕ} (hi : i < l.length) :
    (l.map (!·)).getD i false = !(l.getD i false) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

/-- Helper: De Morgan dual shifted gate list evaluates to the exact bitwise negation appended to
`prev₁`. -/
private theorem dmEvalGates_dualShift {N : ℕ} (X : Fin N → Bool) (prev₁ : List Bool)
    (hs : List (DMGate N))
    (hvalid : ∀ i : Fin hs.length, (hs[i.val]).valid i.val = true) :
    dmEvalGates X (hs.map (dualShiftDMGate prev₁.length)) prev₁ =
      prev₁ ++ (dmEvalGates X hs []).map (!·) := by
  induction hs using List.reverseRecOn with
  | nil => simp [dmEvalGates]
  | append_singleton hs g ih =>
      have hvalid_hs : ∀ i : Fin hs.length, (hs[i.val]).valid i.val = true := by
        intro ⟨i, hi⟩
        have h := hvalid ⟨i, by simp; omega⟩
        simpa [List.getElem_append_left hi] using h
      have hvalid_g : g.valid hs.length = true := by
        have h := hvalid ⟨hs.length, by simp⟩
        simpa using h
      have hih := ih hvalid_hs
      rw [List.map_append, List.map_singleton, dmEvalGates_append, hih]
      rw [dmEvalGates_append (gs₁ := hs) (gs₂ := [g])]
      unfold dmEvalGates
      simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton,
        List.append_assoc]
      congr 1
      congr 1
      set w : List Bool := dmEvalGates X hs []
      have hw_len : w.length = hs.length := by
        have := dmEvalGates_len X hs []
        simpa [w] using this
      cases g with
      | lit l =>
          cases l with
          | mk v pos =>
              cases pos <;> simp [dualShiftDMGate, DMGate.eval, Lit.eval]
      | const b => simp [dualShiftDMGate, DMGate.eval]
      | andGate cs =>
          have hall_lt : ∀ i ∈ cs, i < w.length := by
            intro i hi
            have h := List.all_eq_true.mp hvalid_g i hi
            simp only [decide_eq_true_eq] at h
            omega
          simp only [dualShiftDMGate, DMGate.eval, List.any_map, Function.comp_def]
          have hstep : ∀ (l : List ℕ), (∀ i ∈ l, i < w.length) →
              l.any (fun i => (prev₁ ++ w.map (!·)).getD (i + prev₁.length) false) =
                !(l.all (fun i => w.getD i false)) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a as ihl =>
                have ha : a < w.length := hl a (List.mem_cons_self)
                have hget : (prev₁ ++ w.map (!·)).getD (a + prev₁.length) false =
                    !(w.getD a false) := by
                  rw [Nat.add_comm, getD_append_right_shift, getD_map_not ha]
                simp only [List.any_cons, List.all_cons, hget, Bool.not_and]
                rw [ihl fun i hi => hl i (List.mem_cons_of_mem a hi)]
          exact congrArg (fun b => [b]) (hstep cs hall_lt)
      | orGate cs =>
          have hall_lt : ∀ i ∈ cs, i < w.length := by
            intro i hi
            have h := List.all_eq_true.mp hvalid_g i hi
            simp only [decide_eq_true_eq] at h
            omega
          simp only [dualShiftDMGate, DMGate.eval, List.all_map, Function.comp_def]
          have hstep : ∀ (l : List ℕ), (∀ i ∈ l, i < w.length) →
              l.all (fun i => (prev₁ ++ w.map (!·)).getD (i + prev₁.length) false) =
                !(l.any (fun i => w.getD i false)) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a as ihl =>
                have ha : a < w.length := hl a (List.mem_cons_self)
                have hget : (prev₁ ++ w.map (!·)).getD (a + prev₁.length) false =
                    !(w.getD a false) := by
                  rw [Nat.add_comm, getD_append_right_shift, getD_map_not ha]
                simp only [List.all_cons, List.any_cons, hget, Bool.not_or]
                rw [ihl fun i hi => hl i (List.mem_cons_of_mem a hi)]
          exact congrArg (fun b => [b]) (hstep cs hall_lt)

/-- Helper: `dmDepths` with accumulator, matching `dmDepths gs = dmDepthsAcc gs []`. -/
private def dmDepthsAcc {N : ℕ} (gs : List (DMGate N)) (acc : List ℕ) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc

/-- Helper: length of `dmDepthsAcc`. -/
private theorem dmDepthsAcc_len {N : ℕ} (gs : List (DMGate N)) (acc : List ℕ) :
    (dmDepthsAcc gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [dmDepthsAcc]
  | cons g gs ih =>
      unfold dmDepthsAcc
      simp only [List.foldl_cons]
      have h := ih (acc ++ [dmGateDepth acc g])
      unfold dmDepthsAcc at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega

/-- Helper: `dmGateDepth` is invariant under `restrictDMGate S`. -/
private theorem dmGateDepth_restrict {N : ℕ} (S : Fin N → Bool) (ds : List ℕ) (g : DMGate N) :
    dmGateDepth ds (restrictDMGate S g) = dmGateDepth ds g := by
  cases g with
  | lit l => dsimp only [restrictDMGate]; cases S l.var <;> rfl
  | const b => rfl
  | andGate cs => rfl
  | orGate cs => rfl

/-- Helper: `dmDepths` is invariant under `restrictDMGate S`. -/
private theorem dmDepths_restrict {N : ℕ} (S : Fin N → Bool) (gs : List (DMGate N)) :
    dmDepths (gs.map (restrictDMGate S)) = dmDepths gs := by
  have hgen : ∀ (acc : List ℕ),
      dmDepthsAcc (gs.map (restrictDMGate S)) acc = dmDepthsAcc gs acc := by
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        unfold dmDepthsAcc
        simp only [List.map_cons, List.foldl_cons, dmGateDepth_restrict]
        exact ih _
  exact hgen []

/-- Helper: `dmDepthsAcc` on shifted dual gates duplicates the depth list. -/
private theorem dmDepthsAcc_dualShift {N : ℕ} (d₁ : List ℕ) (hs : List (DMGate N))
    (hvalid : ∀ i : Fin hs.length, (hs[i.val]).valid i.val = true) :
    dmDepthsAcc (hs.map (dualShiftDMGate d₁.length)) d₁ = d₁ ++ dmDepths hs := by
  induction hs using List.reverseRecOn with
  | nil => simp [dmDepthsAcc, dmDepths]
  | append_singleton hs g ih =>
      have hvalid_hs : ∀ i : Fin hs.length, (hs[i.val]).valid i.val = true := by
        intro ⟨i, hi⟩
        have h := hvalid ⟨i, by simp; omega⟩
        simpa [List.getElem_append_left hi] using h
      have hvalid_g : g.valid hs.length = true := by
        have h := hvalid ⟨hs.length, by simp⟩
        simpa using h
      have hih := ih hvalid_hs
      unfold dmDepthsAcc dmDepths
      rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hih' : (hs.map (dualShiftDMGate d₁.length)).foldl
          (fun ds g => ds ++ [dmGateDepth ds g]) d₁ = d₁ ++ dmDepths hs := hih
      rw [hih']
      change d₁ ++ dmDepths hs ++ [dmGateDepth (d₁ ++ dmDepths hs) (dualShiftDMGate d₁.length g)] =
        d₁ ++ (dmDepths hs ++ [dmGateDepth (dmDepths hs) g])
      rw [List.append_assoc]
      congr 2
      have hlen : (dmDepths hs).length = hs.length := by
        have := dmDepthsAcc_len hs []
        simpa [dmDepths, dmDepthsAcc] using this
      cases g with
      | lit _ => rfl
      | const _ => rfl
      | andGate cs =>
          have hfold : ∀ (l : List ℕ) (init : ℕ),
              (l.map (· + d₁.length)).foldl
                  (fun acc i => max acc ((d₁ ++ dmDepths hs).getD i 0)) init =
                l.foldl (fun acc i => max acc ((dmDepths hs).getD i 0)) init := by
            intro l
            induction l with
            | nil => intro init; rfl
            | cons a as ihl =>
                intro init
                simp only [List.map_cons, List.foldl_cons]
                rw [Nat.add_comm a d₁.length, getD_append_right_shift]
                exact ihl _
          simp only [dualShiftDMGate, dmGateDepth, hfold]
      | orGate cs =>
          have hfold : ∀ (l : List ℕ) (init : ℕ),
              (l.map (· + d₁.length)).foldl
                  (fun acc i => max acc ((d₁ ++ dmDepths hs).getD i 0)) init =
                l.foldl (fun acc i => max acc ((dmDepths hs).getD i 0)) init := by
            intro l
            induction l with
            | nil => intro init; rfl
            | cons a as ihl =>
                intro init
                simp only [List.map_cons, List.foldl_cons]
                rw [Nat.add_comm a d₁.length, getD_append_right_shift]
                exact ihl _
          simp only [dualShiftDMGate, dmGateDepth, hfold]

/-- Helper: `l.foldl max init` is monotone in `init` and bounded by `M` if `init ≤ M` and every
element of `l` is `≤ M`. -/
private theorem foldl_max_le {l : List ℕ} {init M : ℕ} (hinit : init ≤ M)
    (hl : ∀ x ∈ l, x ≤ M) : l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih (max_le hinit (hl a List.mem_cons_self)) fun x hx =>
        hl x (List.mem_cons_of_mem a hx)

/-- Helper: every element of `l` is at most `l.foldl max init`. -/
private theorem le_foldl_max_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  have hge_init : ∀ (l' : List ℕ) (a : ℕ), a ≤ l'.foldl max a := by
    intro l'
    induction l' with
    | nil => intro a; exact le_rfl
    | cons b bs ih =>
        intro a
        simp only [List.foldl_cons]
        exact (le_max_left a b).trans (ih (max a b))
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (le_max_right init x).trans (hge_init as (max init x))
      · exact ih hmem

/-- Helper: `l.getD i 0 ≤ l.foldl max 0` for every index `i : ℕ`. -/
private theorem getD_le_foldl_max {l : List ℕ} (i : ℕ) : l.getD i 0 ≤ l.foldl max 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some v =>
      simp only [Option.getD_some]
      exact le_foldl_max_of_mem (List.mem_of_getElem? h)

/-- Full specification of `fixedSubsetEqualityCircuit C S`:
exact size `2 * C.gates.length + 1`, well-formedness, depth `≤ C.depth + 1`, and exact pointwise
evaluation `decide (C.eval (obs S X) = S)`. -/
theorem fixedSubsetEqualityCircuit_spec {N : ℕ} (C : MultiDeMorganAC0 N N) (hwf : C.WellFormed)
    (S : Fin N → Bool) :
    let C' := fixedSubsetEqualityCircuit C S
    C'.gates.length = 2 * C.gates.length + 1 ∧
    C'.WellFormed ∧
    C'.depth ≤ C.depth + 1 ∧
    ∀ X : Fin N → Bool, C'.eval X = decide (C.eval (obs S X) = S) := by
  intro C'
  set s := C.gates.length
  set gs₁ := C.gates.map (restrictDMGate S)
  set gs₂ := gs₁.map (dualShiftDMGate s)
  set topChildren := (List.finRange N).map fun j : Fin N =>
    if S j then C.outputs j else s + C.outputs j
  have hgs₁_len : gs₁.length = s := List.length_map _
  have hgs₂_len : gs₂.length = s := by simp [gs₂, hgs₁_len]
  have hgs₁_valid : ∀ i : Fin gs₁.length, (gs₁[i.val]).valid i.val = true := by
    intro ⟨i, hi⟩
    have hi' : i < C.gates.length := by omega
    simp only [gs₁, List.getElem_map, restrictDMGate_valid]
    exact hwf.2 ⟨i, hi'⟩
  -- 1. Length
  have hlen : C'.gates.length = 2 * s + 1 := by
    dsimp only [C', fixedSubsetEqualityCircuit]
    simp only [List.length_append, List.length_singleton, List.length_map]
    omega
  -- 2. WellFormed
  have hwf' : C'.WellFormed := by
    refine ⟨by change 2 * s < C'.gates.length; omega, ?_⟩
    intro ⟨i, hi⟩
    have hi_bound : i < 2 * s + 1 := hlen ▸ hi
    have hi_len : i < (gs₁ ++ gs₂ ++ [DMGate.andGate topChildren]).length := hi
    change ((gs₁ ++ gs₂ ++ [DMGate.andGate topChildren])[i]'hi_len).valid i = true
    by_cases h1 : i < s
    · have hlt1 : i < (gs₁ ++ gs₂).length := by simp [hgs₁_len, hgs₂_len]; omega
      have hlt2 : i < gs₁.length := hgs₁_len ▸ h1
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
      exact hgs₁_valid ⟨i, hlt2⟩
    · by_cases h2 : i < 2 * s
      · have hlt1 : i < (gs₁ ++ gs₂).length := by simp [hgs₁_len, hgs₂_len]; omega
        have hge : gs₁.length ≤ i := by omega
        rw [List.getElem_append_left hlt1, List.getElem_append_right hge]
        have hidx : i - gs₁.length < gs₁.length := by omega
        simp only [gs₂, List.getElem_map]
        have hv := hgs₁_valid ⟨i - gs₁.length, hidx⟩
        cases hg : gs₁[i - gs₁.length] with
        | lit _ => rfl
        | const _ => rfl
        | andGate cs =>
            rw [hg] at hv
            simp only [dualShiftDMGate, DMGate.valid, List.all_map, List.all_eq_true,
              Function.comp_def, decide_eq_true_eq] at hv ⊢
            intro a ha
            have ha' := hv a ha
            omega
        | orGate cs =>
            rw [hg] at hv
            simp only [dualShiftDMGate, DMGate.valid, List.all_map, List.all_eq_true,
              Function.comp_def, decide_eq_true_eq] at hv ⊢
            intro a ha
            have ha' := hv a ha
            omega
      · have heq : i = 2 * s := by omega
        have hge : (gs₁ ++ gs₂).length ≤ i := by simp [hgs₁_len, hgs₂_len]; omega
        rw [List.getElem_append_right hge]
        have hsub : i - (gs₁ ++ gs₂).length = 0 := by simp [hgs₁_len, hgs₂_len]; omega
        simp only [hsub, List.getElem_singleton, DMGate.valid, topChildren, List.all_map,
          List.all_eq_true, Function.comp_def, decide_eq_true_eq]
        intro j _
        have hj := hwf.1 j
        cases S j <;> simp <;> omega
  -- 3. Depth
  have hdep' : C'.depth ≤ C.depth + 1 := by
    dsimp only [DeMorganAC0.depth, MultiDeMorganAC0.depth, C', fixedSubsetEqualityCircuit]
    change (dmDepths (gs₁ ++ gs₂ ++ [DMGate.andGate topChildren])).foldl max 0 ≤
      (dmDepths C.gates).foldl max 0 + 1
    have hd1 : dmDepths gs₁ = dmDepths C.gates := dmDepths_restrict S C.gates
    have hd1_len : (dmDepths gs₁).length = s := by
      have := dmDepthsAcc_len gs₁ []
      simpa [dmDepths, dmDepthsAcc, hgs₁_len] using this
    have hd12 : dmDepths (gs₁ ++ gs₂) = dmDepths gs₁ ++ dmDepths gs₁ := by
      unfold dmDepths
      rw [List.foldl_append]
      have h := dmDepthsAcc_dualShift (dmDepths gs₁) gs₁ hgs₁_valid
      rw [hd1_len] at h
      exact h
    have hd_all : dmDepths (gs₁ ++ gs₂ ++ [DMGate.andGate topChildren]) =
        (dmDepths gs₁ ++ dmDepths gs₁) ++
          [dmGateDepth (dmDepths gs₁ ++ dmDepths gs₁) (DMGate.andGate (n := N) topChildren)] := by
      unfold dmDepths
      rw [List.foldl_append]
      have hd12' : (gs₁ ++ gs₂).foldl (fun ds g => ds ++ [dmGateDepth ds g]) [] =
          dmDepths gs₁ ++ dmDepths gs₁ := hd12
      rw [hd12']
      rfl
    rw [hd_all]
    have hmax_top : dmGateDepth (dmDepths gs₁ ++ dmDepths gs₁) (DMGate.andGate (n := N) topChildren) ≤
        (dmDepths C.gates).foldl max 0 + 1 := by
      simp only [dmGateDepth]
      have hle : topChildren.foldl
          (fun acc i => max acc ((dmDepths gs₁ ++ dmDepths gs₁).getD i 0)) 0 ≤
          (dmDepths C.gates).foldl max 0 := by
        have hstep : ∀ (l : List ℕ) (init : ℕ),
            init ≤ (dmDepths C.gates).foldl max 0 →
            l.foldl (fun acc i => max acc ((dmDepths gs₁ ++ dmDepths gs₁).getD i 0)) init ≤
              (dmDepths C.gates).foldl max 0 := by
          intro l
          induction l with
          | nil => intro init hinit; exact hinit
          | cons a as ih =>
              intro init hinit
              simp only [List.foldl_cons]
              refine ih _ (max_le hinit ?_)
              by_cases ha : a < (dmDepths gs₁).length
              · rw [getD_append_left_lt _ _ ha, hd1]
                exact getD_le_foldl_max a
              · have hge : (dmDepths gs₁).length ≤ a := Nat.le_of_not_lt ha
                have heq : a = (dmDepths gs₁).length + (a - (dmDepths gs₁).length) := by omega
                conv_lhs => rw [heq]
                rw [getD_append_right_shift, hd1]
                exact getD_le_foldl_max _
        exact hstep topChildren 0 (Nat.zero_le _)
      omega
    refine foldl_max_le (Nat.zero_le _) fun x hx => ?_
    rcases List.mem_append.mp hx with h12 | htop
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [hd1] at h1; exact (le_foldl_max_of_mem h1).trans (Nat.le_succ _)
      · rw [hd1] at h2; exact (le_foldl_max_of_mem h2).trans (Nat.le_succ _)
    · rw [List.mem_singleton] at htop; subst htop; exact hmax_top
  -- 4. Evaluation
  have heval' : ∀ X : Fin N → Bool, C'.eval X = decide (C.eval (obs S X) = S) := by
    intro X
    dsimp only [DeMorganAC0.eval, C', fixedSubsetEqualityCircuit]
    change (dmEvalGates X (gs₁ ++ gs₂ ++ [DMGate.andGate topChildren]) []).getD (2 * s) false = _
    set w := dmEvalGates (obs S X) C.gates []
    have hw_eq : dmEvalGates X gs₁ [] = w := dmEvalGates_restrict S X C.gates []
    have hw_len : w.length = s := by
      have := dmEvalGates_len (obs S X) C.gates []
      simpa [w] using this
    have h12 : dmEvalGates X (gs₁ ++ gs₂) [] = w ++ w.map (!·) := by
      rw [dmEvalGates_append, hw_eq]
      have h := dmEvalGates_dualShift X w gs₁ hgs₁_valid
      rw [hw_len, hw_eq] at h
      exact h
    rw [dmEvalGates_append, h12]
    unfold dmEvalGates
    simp only [List.foldl_cons, List.foldl_nil]
    have hlen12 : (w ++ w.map (!·)).length = 2 * s := by
      simp only [List.length_append, List.length_map, hw_len]; omega
    rw [← hlen12]
    have hget_top : ((w ++ w.map (!·)) ++ [(DMGate.andGate topChildren).eval X (w ++ w.map (!·))]).getD
        (w ++ w.map (!·)).length false = (DMGate.andGate topChildren).eval X (w ++ w.map (!·)) := by
      have h := getD_append_right_shift (w ++ w.map (!·))
        [(DMGate.andGate topChildren).eval X (w ++ w.map (!·))] 0 false
      rw [Nat.add_zero] at h
      exact h
    rw [hget_top]
    simp only [DMGate.eval, topChildren, List.all_map, Function.comp_def]
    have hcoord : ∀ j : Fin N,
        (w ++ w.map (!·)).getD (if S j then C.outputs j else s + C.outputs j) false =
          (C.eval (obs S X) j == S j) := by
      intro j
      have hj : C.outputs j < w.length := hw_len.symm ▸ hwf.1 j
      cases hSj : S j
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_false]
        rw [← hw_len, getD_append_right_shift, getD_map_not hj]
        rfl
      · simp only [↓reduceIte, beq_true]
        rw [getD_append_left_lt _ _ hj]
        rfl
    have hiff :
        ((List.finRange N).all fun j : Fin N =>
            (w ++ w.map (!·)).getD (if S j then C.outputs j else s + C.outputs j) false) = true ↔
          C.eval (obs S X) = S := by
      rw [List.all_eq_true]
      constructor
      · intro hall
        funext j
        have h := hall j (List.mem_finRange j)
        rw [hcoord j, beq_iff_eq] at h
        exact h
      · intro heq j _
        rw [hcoord j, beq_iff_eq, heq]
    cases hb : (List.finRange N).all fun j : Fin N =>
        (w ++ w.map (!·)).getD (if S j then C.outputs j else s + C.outputs j) false
    · symm
      rw [decide_eq_false_iff_not]
      intro hc
      exact Bool.noConfusion (hb.symm.trans (hiff.mpr hc))
    · symm
      exact decide_eq_true (hiff.mp hb)
  exact ⟨hlen, hwf', hdep', heval'⟩

/-! ## Section 2: Hidden Subset Problem, AoN Phenomenon, and GMZ23 Theorem 4.5 -/

/-- Known prior distribution `P` over hidden subsets `S ∈ {0, 1}^N`. -/
structure HiddenPrior (N : ℕ) : Type where
  -- Probability mass `P(S)` on each bitvector `S : Fin N → Bool`.
  prob : (Fin N → Bool) → ℝ
  -- Every probability mass is nonnegative.
  nonneg : ∀ S, 0 ≤ prob S
  -- Total probability mass sums to `1`.
  sum_eq_one : ∑ S : Fin N → Bool, prob S = 1

/-- Exact-recovery probability `Pr_{S ~ P, X ~ μ_p}[A(S ∨ X) = S]` of an estimator
`A : {0, 1}^N → {0, 1}^N` in the Hidden Subset Problem (GMZ23 Definition 4.1). -/
noncomputable def recoveryProb {N : ℕ} (P : HiddenPrior N) (p : ℝ)
    (A : (Fin N → Bool) → (Fin N → Bool)) : ℝ :=
  ∑ S : Fin N → Bool, P.prob S * expectP p (fun X => decide (A (obs S X) = S))

/-- All-or-Nothing (AoN) phenomenon for exact recovery with information-theoretic threshold `p_IT`
and window `ε` (GMZ23 Definition 4.3):
- **All:** for every `0 < p < p_IT`, some estimator achieves exact recovery probability `≥ 9 / 10`.
- **Nothing:** for every `(1 + ε) * p_IT < p < 1`, every estimator has exact recovery probability
  `≤ 1 / 10`. -/
def ExhibitsAoN {N : ℕ} (P : HiddenPrior N) (p_IT ε : ℝ) : Prop :=
  (∀ p : ℝ, 0 < p → p < p_IT →
      ∃ A : (Fin N → Bool) → (Fin N → Bool), (9 / 10 : ℝ) ≤ recoveryProb P p A) ∧
  (∀ p : ℝ, (1 + ε) * p_IT < p → p < 1 →
      ∀ A : (Fin N → Bool) → (Fin N → Bool), recoveryProb P p A ≤ (1 / 10 : ℝ))

/-- An estimator `A` solves the Hidden Subset Problem `(P, p_IT)` to information-theoretic
optimality if it achieves exact recovery probability `≥ 9 / 10` for every `0 < p < p_IT`
(GMZ23 Definition 4.4). -/
def SolvesHiddenSubset {N : ℕ} (P : HiddenPrior N) (p_IT : ℝ)
    (A : (Fin N → Bool) → (Fin N → Bool)) : Prop :=
  ∀ p : ℝ, 0 < p → p < p_IT → (9 / 10 : ℝ) ≤ recoveryProb P p A

/-- Helper for Theorem 4.5: transfers GMZ23 Theorem 2.2's dichotomy on `(2 * s + 1, d + 1, Q_c)`
to `(s, d, Q₀)` when `Q₀ ≥ 5` and `Q₀ / 5 ≤ Q_c`. -/
private theorem aon_dichotomy_step {N d s : ℕ} (hs : 1 ≤ s) {Q₀ Q_c : ℝ}
    (hlogN : 4 ≤ Real.logb 2 (N : ℝ)) (hQ₀_ge : 5 ≤ Q₀) (hQc_ge : Q₀ / 5 ≤ Q_c)
    (hdich : Real.logb 2 Q_c / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 3 ≤ ((d + 1 : ℕ) : ℝ) ∨
      (1 / 4 : ℝ) * Real.exp ((Real.log 2 / 5760) * Q_c ^ (((d + 1 + 3 : ℕ) : ℝ)⁻¹)) ≤
        ((2 * s + 1 : ℕ) : ℝ)) :
    Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 6 ≤ (d : ℝ) ∨
    (1 / 12 : ℝ) * Real.exp ((Real.log 2 / 28800) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ) := by
  have hQ₀_pos : 0 < Q₀ := by linarith only [hQ₀_ge]
  have hQc_ge1 : 1 ≤ Q_c := by linarith only [hQ₀_ge, hQc_ge]
  rcases hdich with hd_case | hs_case
  · left
    have hllN_ge2 : 2 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hlogN])]
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith only [hlogN, h22]
    have hlogQc_ge : Real.logb 2 Q₀ - 3 ≤ Real.logb 2 Q_c := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (div_pos hQ₀_pos (by norm_num)) hQc_ge
      rw [Real.logb_div hQ₀_pos.ne' (by norm_num)] at h1
      have hlog5 : Real.logb 2 5 ≤ 3 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      linarith only [h1, hlog5]
    have hdiv : Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 1 ≤
        Real.logb 2 Q_c / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) := by
      have hsub : Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) -
          Real.logb 2 Q_c / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) =
          (Real.logb 2 Q₀ - Real.logb 2 Q_c) / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) := by
        rw [sub_div]
      have hle1 : (Real.logb 2 Q₀ - Real.logb 2 Q_c) / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) ≤ 1 := by
        rw [div_le_one (by linarith only [hllN_ge2])]
        linarith only [hlogQc_ge, hllN_ge2]
      linarith only [hsub, hle1]
    push_cast at hd_case
    linarith only [hd_case, hdiv]
  · right
    have hd4_pos : (0 : ℝ) < ((d + 1 + 3 : ℕ) : ℝ) := by positivity
    have hd6_pos : (0 : ℝ) < ((d + 6 : ℕ) : ℝ) := by positivity
    have hexp_le : (((d + 6 : ℕ) : ℝ)⁻¹) ≤ (((d + 1 + 3 : ℕ) : ℝ)⁻¹) := by
      refine inv_anti₀ hd4_pos ?_
      exact_mod_cast (by omega : d + 1 + 3 ≤ d + 6)
    have hQc_pow : (1 / 5 : ℝ) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹) ≤
        Q_c ^ (((d + 1 + 3 : ℕ) : ℝ)⁻¹) := by
      have h1 : (Q₀ / 5) ^ (((d + 6 : ℕ) : ℝ)⁻¹) ≤ Q_c ^ (((d + 6 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (div_nonneg hQ₀_pos.le (by norm_num)) hQc_ge (inv_nonneg.mpr hd6_pos.le)
      have h2 : Q_c ^ (((d + 6 : ℕ) : ℝ)⁻¹) ≤ Q_c ^ (((d + 1 + 3 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le hQc_ge1 hexp_le
      have h3 : (1 / 5 : ℝ) ≤ (1 / 5 : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) := by
        have hle1 : (((d + 6 : ℕ) : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d + 6))
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 5)
          (by norm_num : (1 / 5 : ℝ) ≤ 1) hle1
      have h4 : (Q₀ / 5) ^ (((d + 6 : ℕ) : ℝ)⁻¹) =
          (1 / 5 : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹) := by
        rw [show Q₀ / 5 = (1 / 5 : ℝ) * Q₀ by ring, Real.mul_rpow (by norm_num) hQ₀_pos.le]
      calc
        (1 / 5 : ℝ) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)
            ≤ (1 / 5 : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hQ₀_pos _).le
        _ = (Q₀ / 5) ^ (((d + 6 : ℕ) : ℝ)⁻¹) := h4.symm
        _ ≤ Q_c ^ (((d + 1 + 3 : ℕ) : ℝ)⁻¹) := h1.trans h2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_mon :
        Real.exp ((Real.log 2 / 28800) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤
          Real.exp ((Real.log 2 / 5760) * Q_c ^ (((d + 1 + 3 : ℕ) : ℝ)⁻¹)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hQc_pow (div_nonneg hlog2_pos.le (by norm_num : (0 : ℝ) ≤ 5760))
      linarith only [hmul]
    have h2s1_le : ((2 * s + 1 : ℕ) : ℝ) ≤ 3 * (s : ℝ) := by
      have : 2 * s + 1 ≤ 3 * s := by omega
      exact_mod_cast this
    linarith only [hexp_mon, hs_case, h2s1_le]

/-- **GMZ23 Theorem 4.5 (All-or-Nothing Phenomenon Implies `AC⁰` Lower Bounds):**
Suppose the Hidden Subset Problem `(P, p_IT)` exhibits the AoN phenomenon with window `ε`
satisfying `ε ≤ min (1 / 12) ((1 - p_IT) / (12 * p_IT))` and polynomial bias
`β := min p_IT (1 - p_IT) ≥ N^(-K)` (`K ≥ 1`, `log₂ N ≥ 120000 * (K + 1)`), with
`Q₀ := (1 - p_IT) / (ε * log₂(1 / β)) ≥ 5`.
Then any well-formed multi-output `MultiDeMorganAC0 N N` circuit `C` of depth `≤ d` and size
`≤ s` (`1 ≤ s`) solving `(P, p_IT)` must satisfy either:
1. **Depth lower bound (Eq. (4.5)):**
   `Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 N)) - 6 ≤ d`, OR
2. **Size lower bound (Eq. (4.6)):**
   `(1 / 12 : ℝ) * Real.exp ((Real.log 2 / 28800) * Q₀ ^ ((d + 6 : ℝ)⁻¹)) ≤ s`. -/
theorem gmz23_hidden_subset_aon_ac0_lb {N d s : ℕ} (hs : 1 ≤ s)
    (P : HiddenPrior N) {p_IT ε K : ℝ}
    (hp_pos : 0 < p_IT) (hp_lt : p_IT < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 12) (hε_sym : ε * p_IT ≤ (1 - p_IT) / 12)
    (hK : 1 ≤ K) (hlogN : 120000 * (K + 1) ≤ Real.logb 2 (N : ℝ))
    (hβ_poly : (N : ℝ) ^ (-K) ≤ min p_IT (1 - p_IT))
    (hQ₀_ge : 5 ≤ (1 - p_IT) / (ε * Real.logb 2 (1 / min p_IT (1 - p_IT))))
    (haon : ExhibitsAoN P p_IT ε)
    (C : MultiDeMorganAC0 N N) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hsolve : SolvesHiddenSubset P p_IT C.eval) :
    let β := min p_IT (1 - p_IT)
    let Q₀ := (1 - p_IT) / (ε * Real.logb 2 (1 / β))
    Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 6 ≤ (d : ℝ) ∨
    (1 / 12 : ℝ) * Real.exp ((Real.log 2 / 28800) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ) := by
  intro β Q₀
  -- Evaluate `C` at `p_lo = (1 - ε / 2) * p_IT < p_IT` and `p_hi = (1 + 3ε / 2) * p_IT > (1 + ε) p_IT`.
  let p_lo : ℝ := (1 - ε / 2) * p_IT
  let p_hi : ℝ := (1 + 3 * ε / 2) * p_IT
  let p_c : ℝ := (1 + ε / 2) * p_IT
  let ε_c : ℝ := ε / (1 + ε / 2)
  have hp_lo_pos : 0 < p_lo := mul_pos (by linarith) hp_pos
  have hp_lo_lt : p_lo < p_IT := by dsimp only [p_lo]; nlinarith
  have hp_hi_gt : (1 + ε) * p_IT < p_hi := by dsimp only [p_hi]; nlinarith
  have hp_hi_lt : p_hi < 1 := by dsimp only [p_hi]; linarith
  have hpc_pos : 0 < p_c := mul_pos (by linarith) hp_pos
  have hpc_lt : p_c < 1 := by dsimp only [p_c]; linarith
  have hεc_pos : 0 < ε_c := div_pos hε_pos (by linarith)
  have hεc_le_ε : ε_c ≤ ε := by dsimp only [ε_c]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have h1m : (1 - ε_c) * p_c = p_lo := by
    dsimp only [ε_c, p_c, p_lo]; field_simp [show (1 : ℝ) + ε / 2 ≠ 0 by linarith]; ring
  have h1p : (1 + ε_c) * p_c = p_hi := by
    dsimp only [ε_c, p_c, p_hi]; field_simp [show (1 : ℝ) + ε / 2 ≠ 0 by linarith]; ring
  -- Average jump across `S ~ P` is at least `9 / 10 - 1 / 10 = 4 / 5`.
  have hrec_lo : (9 / 10 : ℝ) ≤ recoveryProb P p_lo C.eval := hsolve p_lo hp_lo_pos hp_lo_lt
  have hrec_hi : recoveryProb P p_hi C.eval ≤ (1 / 10 : ℝ) := haon.2 p_hi hp_hi_gt hp_hi_lt C.eval
  have havg_jump :
      (4 / 5 : ℝ) ≤ ∑ S : Fin N → Bool, P.prob S *
        (expectP p_lo (fun X => decide (C.eval (obs S X) = S)) -
         expectP p_hi (fun X => decide (C.eval (obs S X) = S))) := by
    have hdiff :
        ∑ S : Fin N → Bool, P.prob S *
            (expectP p_lo (fun X => decide (C.eval (obs S X) = S)) -
             expectP p_hi (fun X => decide (C.eval (obs S X) = S))) =
          recoveryProb P p_lo C.eval - recoveryProb P p_hi C.eval := by
      unfold recoveryProb
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
    rw [hdiff]
    linarith
  -- Extract a single hidden subset `S₀` achieving jump `≥ 4 / 5`.
  have hexists_S : ∃ S₀ : Fin N → Bool,
      (4 / 5 : ℝ) ≤
        expectP p_lo (fun X => decide (C.eval (obs S₀ X) = S₀)) -
        expectP p_hi (fun X => decide (C.eval (obs S₀ X) = S₀)) := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ S : Fin N → Bool, P.prob S *
            (expectP p_lo (fun X => decide (C.eval (obs S X) = S)) -
             expectP p_hi (fun X => decide (C.eval (obs S X) = S))) <
          ∑ S : Fin N → Bool, P.prob S * (4 / 5 : ℝ) := by
      have hpos_S : ∃ S₁ : Fin N → Bool, 0 < P.prob S₁ := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ S : Fin N → Bool, P.prob S = 0 :=
          Finset.sum_eq_zero fun S _ => le_antisymm (hnone S) (P.nonneg S)
        linarith [P.sum_eq_one]
      obtain ⟨S₁, hS₁⟩ := hpos_S
      exact Finset.sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left (hall S).le (P.nonneg S))
        ⟨S₁, Finset.mem_univ S₁, mul_lt_mul_of_pos_left (hall S₁) hS₁⟩
    rw [← Finset.sum_mul, P.sum_eq_one, one_mul] at hlt
    linarith
  obtain ⟨S₀, hS₀_jump⟩ := hexists_S
  -- Build `C_S := fixedSubsetEqualityCircuit C S₀` of size `2 * s + 1` and depth `d + 1`.
  let C_S := fixedSubsetEqualityCircuit C S₀
  obtain ⟨hCS_len, hCS_wf, hCS_dep, hCS_eval⟩ := fixedSubsetEqualityCircuit_spec C hwf S₀
  have hCS_jump :
      (4 / 5 : ℝ) ≤ |expectP ((1 + ε_c) * p_c) C_S.eval - expectP ((1 - ε_c) * p_c) C_S.eval| := by
    rw [h1p, h1m, expectP_congr _ hCS_eval, expectP_congr _ hCS_eval, abs_sub_comm]
    exact hS₀_jump.trans (le_abs_self _)
  -- Verify side conditions of `gmz23_sharp_threshold_ac0_lb` with `K' = K + 1`.
  have hN_large := gmz23_N_large_of_logb_ge (N := N) (K := K + 1) (by linarith) hlogN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by have := hN_large.1; omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by have := hN_large.1; omega : 2 ≤ N)
  have h1mpc_ge : (1 / 2 : ℝ) * (1 - p_IT) ≤ 1 - p_c := by dsimp only [p_c]; linarith
  have hεc_sym : ε_c * p_c ≤ (1 - p_c) / 6 := by
    have heq : ε_c * p_c = ε * p_IT := by
      dsimp only [ε_c, p_c]; field_simp [show (1 : ℝ) + ε / 2 ≠ 0 by linarith]
    rw [heq]; linarith
  have hεc_le6 : ε_c ≤ 1 / 6 := hεc_le_ε.trans (by linarith)
  have hβ_pos : 0 < β := lt_min hp_pos (by linarith)
  have hβ_half : β ≤ 1 / 2 := by
    by_cases h : p_IT ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hlogβ_ge1 : 1 ≤ Real.logb 2 (1 / β) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ hβ_pos]
    linarith
  let β_c := min p_c (1 - p_c)
  have hβc_ge_halfβ : (1 / 2 : ℝ) * β ≤ β_c := by
    dsimp only [β_c]
    refine le_min ?_ ?_
    · have : p_IT ≤ p_c := by dsimp only [p_c]; nlinarith
      exact ((mul_le_of_le_one_left hβ_pos.le (by norm_num)).trans (min_le_left _ _)).trans this
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans h1mpc_ge
  have hβc_pos : 0 < β_c := lt_of_lt_of_le (by positivity) hβc_ge_halfβ
  have hβc_poly : (N : ℝ) ^ (-(K + 1)) ≤ β_c := by
    have hinv2 : (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hN_ge2
    have hsplit : (N : ℝ) ^ (-(K + 1)) = (N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-K) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hsplit]
    exact (mul_le_mul hinv2 hβ_poly (Real.rpow_pos_of_pos hN_pos _).le (by norm_num)).trans
      hβc_ge_halfβ
  have hlogβc_le : Real.logb 2 (1 / β_c) ≤ 2 * Real.logb 2 (1 / β) := by
    have h1 : 1 / β_c ≤ 2 * (1 / β) := by
      rw [div_le_iff₀ hβc_pos]
      have hmul : 2 * (1 / β) * ((1 / 2 : ℝ) * β) = 1 := by field_simp [hβ_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hβc_ge_halfβ (show 0 ≤ 2 * (1 / β) by positivity)]
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h2
    linarith
  have hlogβc_pos : 0 < Real.logb 2 (1 / β_c) := by
    have hβc_half : β_c ≤ 1 / 2 := by
      by_cases h : p_c ≤ 1 / 2
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have h1 : (2 : ℝ) ≤ 1 / β_c := by rw [le_div_iff₀ hβc_pos]; linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rw [Real.logb_self_eq_one (by norm_num)] at h2
    linarith
  -- Compare `Q_c` with `Q₀`: `Q₀ / 5 ≤ Q_c`, hence `1 ≤ Q_c`.
  let Q_c := (4 / 5 : ℝ) * (1 - p_c) / (ε_c * Real.logb 2 (1 / β_c))
  have hQc_ge : Q₀ / 5 ≤ Q_c := by
    dsimp only [Q_c, Q₀]
    have hnum : (2 / 5 : ℝ) * (1 - p_IT) ≤ (4 / 5 : ℝ) * (1 - p_c) := by linarith
    have hden : ε_c * Real.logb 2 (1 / β_c) ≤ ε * (2 * Real.logb 2 (1 / β)) :=
      mul_le_mul hεc_le_ε hlogβc_le hlogβc_pos.le hε_pos.le
    have hrew : (1 - p_IT) / (ε * Real.logb 2 (1 / β)) / 5 =
        ((2 / 5 : ℝ) * (1 - p_IT)) / (ε * (2 * Real.logb 2 (1 / β))) := by
      field_simp [hε_pos.ne', (show (0 : ℝ) < Real.logb 2 (1 / β) by linarith).ne']
    rw [hrew]
    exact div_le_div₀ (by linarith) hnum (by positivity) hden
  have hQc_ge1 : 1 ≤ Q_c := by linarith
  -- Invoke GMZ23 Theorem 2.2 (`gmz23_sharp_threshold_ac0_lb`) on `C_S`.
  have hCS_len_le : C_S.gates.length ≤ 2 * s + 1 := by dsimp only [C_S] at *; omega
  have hCS_dep_le : C_S.depth ≤ d + 1 := by dsimp only [C_S] at *; omega
  have hdich := gmz23_sharp_threshold_ac0_lb (by omega : 1 ≤ 2 * s + 1) C_S hCS_wf hCS_dep_le hCS_len_le
      hpc_pos hpc_lt hεc_pos hεc_le6 hεc_sym (by norm_num : (0 : ℝ) < 4 / 5) hCS_jump
      hN_large hβc_poly hQc_ge1
  exact aon_dichotomy_step hs (by linarith) hQ₀_ge hQc_ge hdich

/-! ## Section 3: Dense Planted `k`-Clique All-or-Nothing (GMZ23 Lemma 8.1) -/

/-- Edge-indicator bitvector of the `k`-clique on vertex set `S : Finset (Fin n)`. -/
noncomputable def cliqueEdgeVec {n : ℕ} (S : Finset (Fin n)) : Fin (n.choose 2) → Bool :=
  vecOfGraph (fun e => decide (e ∈ cliqueEdges S))

/-- Round-trip identity `vecOfGraph (graphOfVec x) = x`. -/
private theorem vecOfGraph_graphOfVec {n : ℕ} (x : Fin (n.choose 2) → Bool) :
    vecOfGraph (graphOfVec x) = x :=
  (vecGraphEquiv n).left_inv x

/-- Round-trip identity `graphOfVec (vecOfGraph G) = G`. -/
private theorem graphOfVec_vecOfGraph {n : ℕ} (G : Graph n) :
    graphOfVec (vecOfGraph G) = G :=
  (vecGraphEquiv n).right_inv G

/-- Observing `obs (cliqueEdgeVec S) X` in bitvector space corresponds identically to the planted
graph `plant (graphOfVec X) S`. -/
theorem graphOfVec_obs_cliqueEdgeVec {n : ℕ} (S : Finset (Fin n))
    (X : Fin (n.choose 2) → Bool) :
    graphOfVec (obs (cliqueEdgeVec S) X) = plant (graphOfVec X) S := by
  funext e
  simp only [graphOfVec, obs, cliqueEdgeVec, vecOfGraph, plant, Equiv.symm_apply_apply]
  exact Bool.or_comm _ _

/-- For `2 ≤ k`, `cliqueEdgeVec` is injective on `kSets n k`: every `k`-clique uniquely determines
its vertex set `S`. -/
theorem cliqueEdgeVec_injOn {n k : ℕ} (hk2 : 2 ≤ k) :
    Set.InjOn (cliqueEdgeVec (n := n)) (kSets n k : Set (Finset (Fin n))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, mem_kSets] at hS₁ hS₂
  have hedge : ∀ e : Edge n, e ∈ cliqueEdges S₁ ↔ e ∈ cliqueEdges S₂ := by
    intro e
    have h := congrFun heq (edgeEquivFin n e)
    simp only [cliqueEdgeVec, vecOfGraph, Equiv.symm_apply_apply, decide_eq_decide] at h
    exact h
  have hsub : ∀ A B : Finset (Fin n), A.card = k →
      (∀ e : Edge n, e ∈ cliqueEdges A → e ∈ cliqueEdges B) → A ⊆ B := by
    intro A B hAc himp v hv
    have hne : (A.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
    obtain ⟨w, hw⟩ := hne
    have hne_wv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwA : w ∈ A := Finset.mem_of_mem_erase hw
    rcases lt_or_gt_of_ne hne_wv with hlt | hgt
    · have hmem : ⟨(w, v), hlt⟩ ∈ cliqueEdges A := (mem_cliqueEdges _ _).mpr ⟨hwA, hv⟩
      exact ((mem_cliqueEdges _ _).mp (himp _ hmem)).2
    · have hmem : ⟨(v, w), hgt⟩ ∈ cliqueEdges A := (mem_cliqueEdges _ _).mpr ⟨hv, hwA⟩
      exact ((mem_cliqueEdges _ _).mp (himp _ hmem)).1
  exact Finset.Subset.antisymm (hsub S₁ S₂ hS₁ fun e h => (hedge e).mp h)
    (hsub S₂ S₁ hS₂ fun e h => (hedge e).mpr h)

/-- Planted `k`-clique prior on `{0, 1}^{C(n, 2)}` (GMZ23 Definition 4.6): uniform over the
`C(n, k)` edge-indicator bitvectors `cliqueEdgeVec S` (`S ∈ kSets n k`). -/
noncomputable def plantedCliquePrior (n k : ℕ) (hkn : k ≤ n) (hk2 : 2 ≤ k) :
    HiddenPrior (n.choose 2) where
  prob s := by
    classical
    exact if ∃ S ∈ kSets n k, cliqueEdgeVec S = s then (n.choose k : ℝ)⁻¹ else 0
  nonneg s := by
    classical
    split_ifs <;> positivity
  sum_eq_one := by
    classical
    let I : Finset (Fin (n.choose 2) → Bool) := (kSets n k).image cliqueEdgeVec
    have hI_card : I.card = n.choose k := by
      dsimp only [I]
      rw [Finset.card_image_of_injOn (cliqueEdgeVec_injOn hk2), card_kSets]
    have hrew :
        ∑ s : Fin (n.choose 2) → Bool,
            (if ∃ S ∈ kSets n k, cliqueEdgeVec S = s then (n.choose k : ℝ)⁻¹ else 0) =
          ∑ _s ∈ I, (n.choose k : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp [I]
    rw [hrew, Finset.sum_const, hI_card, nsmul_eq_mul]
    have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
    exact mul_inv_cancel₀ hc

/-- Exact expectation under `plantedCliquePrior n k`: averages uniformly over `S ∈ kSets n k`. -/
theorem plantedCliquePrior_sum {n k : ℕ} (hkn : k ≤ n) (hk2 : 2 ≤ k)
    (f : (Fin (n.choose 2) → Bool) → ℝ) :
    ∑ s : Fin (n.choose 2) → Bool, (plantedCliquePrior n k hkn hk2).prob s * f s =
      (∑ S ∈ kSets n k, f (cliqueEdgeVec S)) / (n.choose k : ℝ) := by
  classical
  let I : Finset (Fin (n.choose 2) → Bool) := (kSets n k).image cliqueEdgeVec
  have hrew :
      ∑ s : Fin (n.choose 2) → Bool, (plantedCliquePrior n k hkn hk2).prob s * f s =
        ∑ s ∈ I, (n.choose k : ℝ)⁻¹ * f s := by
    have h1 :
        ∑ s : Fin (n.choose 2) → Bool, (plantedCliquePrior n k hkn hk2).prob s * f s =
          ∑ s : Fin (n.choose 2) → Bool, if s ∈ I then (n.choose k : ℝ)⁻¹ * f s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [plantedCliquePrior]
      have hiff : (∃ S ∈ kSets n k, cliqueEdgeVec S = s) ↔ s ∈ I := by simp [I]
      by_cases h : s ∈ I
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h, zero_mul]
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext s; simp
  rw [hrew, ← Finset.mul_sum, Finset.sum_image (by
    intro S₁ h₁ S₂ h₂ heq
    exact cliqueEdgeVec_injOn hk2 (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) heq)]
  rw [div_eq_inv_mul]

/-- Exact graph-space formula for `recoveryProb` under `plantedCliquePrior n k`. -/
theorem plantedCliquePrior_recoveryProb {n k : ℕ} (hkn : k ≤ n) (hk2 : 2 ≤ k) (p : ℝ)
    (A : (Fin (n.choose 2) → Bool) → (Fin (n.choose 2) → Bool)) :
    recoveryProb (plantedCliquePrior n k hkn hk2) p A =
      (∑ S ∈ kSets n k,
        erProb p (fun X : Graph n => A (vecOfGraph (plant X S)) = cliqueEdgeVec S)) /
        (n.choose k : ℝ) := by
  unfold recoveryProb
  rw [plantedCliquePrior_sum hkn hk2]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : (fun X : Fin (n.choose 2) → Bool => decide (A (obs (cliqueEdgeVec S) X) = cliqueEdgeVec S)) =
      fun X => (fun G : Graph n => decide (A (vecOfGraph (plant G S)) = cliqueEdgeVec S)) (graphOfVec X) := by
    funext X
    dsimp only
    rw [← graphOfVec_obs_cliqueEdgeVec, vecOfGraph_graphOfVec]
  rw [h1, expectP_graphOfVec p (fun G : Graph n => decide (A (vecOfGraph (plant G S)) = cliqueEdgeVec S))]
  exact erProb_congr p fun X => by simp

/-- Subset of `kSets n k` overlapping a fixed `S ∈ kSets n k` in exactly `ℓ` vertices. -/
def overlapSets (n k : ℕ) (S : Finset (Fin n)) (ℓ : ℕ) : Finset (Finset (Fin n)) :=
  (kSets n k).filter fun T => (S ∩ T).card = ℓ

/-- Exact overlap cardinality: for `S ∈ kSets n k` and `ℓ ≤ k`,
`|(kSets n k).filter (fun T => (S ∩ T).card = ℓ)| = C(k, ℓ) * C(n - k, k - ℓ)`. -/
theorem card_overlapSets {n k ℓ : ℕ} {S : Finset (Fin n)} (hS : S ∈ kSets n k) (hℓ : ℓ ≤ k) :
    (overlapSets n k S ℓ).card = k.choose ℓ * (n - k).choose (k - ℓ) := by
  have hSc : S.card = k := mem_kSets.mp hS
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (S.powersetCard ℓ) ×ˢ ((Finset.univ \ S).powersetCard (k - ℓ))
  have hP_card : P.card = k.choose ℓ * (n - k).choose (k - ℓ) := by
    dsimp only [P]
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hSc,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSc]
  rw [← hP_card]
  symm
  refine Finset.card_bij (fun pair _ => pair.1 ∪ pair.2) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hab
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hab
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.mem_sdiff.mp (hab.2.1 hxB)).2 (hab.1.1 hxA)
    have hcard : (A ∪ B).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hab.1.2, hab.2.2]; omega
    have hinter : S ∩ (A ∪ B) = A := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hxA | hxB⟩
        · exact hxA
        · exact absurd hxS (Finset.mem_sdiff.mp (hab.2.1 hxB)).2
      · intro hxA; exact ⟨hab.1.1 hxA, Or.inl hxA⟩
    rw [overlapSets, Finset.mem_filter, mem_kSets, hinter]
    exact ⟨hcard, hab.1.2⟩
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at h₁ h₂
    have hA : ∀ (A B : Finset (Fin n)), A ⊆ S → B ⊆ Finset.univ \ S → S ∩ (A ∪ B) = A := by
      intro A B hAS hBS
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hxS, h⟩ => h.elim id fun hxB => absurd hxS (Finset.mem_sdiff.mp (hBS hxB)).2,
        fun hxA => ⟨hAS hxA, Or.inl hxA⟩⟩
    have hB : ∀ (A B : Finset (Fin n)), A ⊆ S → B ⊆ Finset.univ \ S → (A ∪ B) \ S = B := by
      intro A B hAS hBS
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hnxS⟩ => h.elim (fun hxA => absurd (hAS hxA) hnxS) id,
        fun hxB => ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBS hxB)).2⟩⟩
    have hAeq : A₁ = A₂ := by
      rw [← hA A₁ B₁ h₁.1.1 h₁.2.1, ← hA A₂ B₂ h₂.1.1 h₂.2.1, heq]
    have hBeq : B₁ = B₂ := by
      rw [← hB A₁ B₁ h₁.1.1 h₁.2.1, ← hB A₂ B₂ h₂.1.1 h₂.2.1, heq]
    exact Prod.ext hAeq hBeq
  · intro T hT
    rw [overlapSets, Finset.mem_filter, mem_kSets] at hT
    refine ⟨(S ∩ T, T \ S), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hT.2⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · dsimp only
        have hu := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm, hT.1, hT.2] at hu
        omega
    · dsimp only
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto

/-- Exact non-planted edge count of a `k`-set `T` overlapping `S` in `ℓ` vertices:
`|cliqueEdges T \ cliqueEdges S| = C(k, 2) - C(ℓ, 2)`. -/
theorem card_cliqueEdges_sdiff {n k ℓ : ℕ} {S T : Finset (Fin n)}
    (hT : T.card = k) (hinter : (S ∩ T).card = ℓ) :
    (cliqueEdges T \ cliqueEdges S).card = k.choose 2 - ℓ.choose 2 := by
  have heq_inter : cliqueEdges T ∩ cliqueEdges S = cliqueEdges (S ∩ T) := by
    ext e
    simp only [Finset.mem_inter, mem_cliqueEdges]
    tauto
  have hu := Finset.card_sdiff_add_card_inter (cliqueEdges T) (cliqueEdges S)
  rw [heq_inter, card_cliqueEdges, card_cliqueEdges, hT, hinter] at hu
  omega

/-- Exact probability that `T ∈ overlapSets n k S ℓ` forms a `k`-clique in `plant X S`:
equals `p ^ (C(k, 2) - C(ℓ, 2))`. -/
theorem erProb_plant_contains_clique {n k ℓ : ℕ} (p : ℝ) {S T : Finset (Fin n)}
    (hT : T.card = k) (hinter : (S ∩ T).card = ℓ) :
    erProb p (fun X : Graph n => ∀ e ∈ cliqueEdges T, plant X S e = true) =
      p ^ (k.choose 2 - ℓ.choose 2) := by
  have hcongr :
      erProb p (fun X : Graph n => ∀ e ∈ cliqueEdges T, plant X S e = true) =
        erProb p (fun X : Graph n => ∀ e ∈ cliqueEdges T, X e = true ∨ e ∈ cliqueEdges S) := by
    refine erProb_congr p fun X => ?_
    refine forall₂_congr fun e _ => ?_
    simp [plant]
  rw [hcongr, erProb_contains_union, card_cliqueEdges_sdiff hT hinter]

/-- Exact combinatorial exponent inequality: for `2 ≤ k` and `ℓ ≤ k`,
`1 - ℓ² / k² ≤ (C(k, 2) - C(ℓ, 2)) / C(k, 2)`. -/
theorem choose_two_ratio_ge {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ ≤ k) :
    1 - (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ ((k.choose 2 - ℓ.choose 2 : ℕ) : ℝ) / (k.choose 2 : ℝ) := by
  have hck_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hle_ch : ℓ.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hℓ
  rw [Nat.cast_sub hle_ch, sub_div, div_self hck_pos.ne']
  have hmul : (ℓ.choose 2 : ℝ) / (k.choose 2 : ℝ) ≤ (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hck_pos (by positivity)]
    have h2k : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h1 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [← hsub]; exact_mod_cast h1
    have h2ℓ : 2 * (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · simp
      · have h1 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
        have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub hℓpos, Nat.cast_one]
        rw [← hsub]; exact_mod_cast h1
    have hℓR : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓ
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    have hdiff : (ℓ : ℝ) ^ 2 * (2 * (k.choose 2 : ℝ)) - (2 * (ℓ.choose 2 : ℝ)) * (k : ℝ) ^ 2 =
        (ℓ : ℝ) * (k : ℝ) * ((k : ℝ) - (ℓ : ℝ)) := by
      rw [h2k, h2ℓ]; ring
    have hnn : 0 ≤ (ℓ : ℝ) * (k : ℝ) * ((k : ℝ) - (ℓ : ℝ)) :=
      mul_nonneg (mul_nonneg hℓ0 hk_pos.le) (by linarith only [hℓR])
    linarith only [hdiff, hnn]
  linarith

/-- Elementary binomial lower bound: `(n / k)^k ≤ C(n, k)` for `1 ≤ k ≤ n`. -/
theorem binom_lower_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h1 : k.factorial * n ^ k ≤ (k.factorial * n.choose k) * k ^ k := by
    have h := descFactorial_mul_pow_le hkn k
    rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at h
    exact h
  have h2 : n ^ k ≤ n.choose k * k ^ k := by
    have hfac : 0 < k.factorial := Nat.factorial_pos k
    have h1' : k.factorial * n ^ k ≤ k.factorial * (n.choose k * k ^ k) := by
      simpa [mul_assoc] using h1
    exact Nat.le_of_mul_le_mul_left h1' hfac
  have h2R : (n : ℝ) ^ k ≤ (n.choose k : ℝ) * (k : ℝ) ^ k := by exact_mod_cast h2
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact h2R

/-- Elementary binomial upper bound: `C(n, k) ≤ (n * e / k)^k` for `1 ≤ k`. -/
theorem binom_upper_pow {n k : ℕ} (hk1 : 1 ≤ k) :
    (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdesc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    have h : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast h
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hpow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := hdesc
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hk_pos.ne', hfac_pos.ne']
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring

/-- Exact binomial ratio upper bound for overlap terms: for `ℓ ≤ k < n`,
`C(n - k, k - ℓ) / C(n, k) ≤ (k / (n - k))^ℓ`. -/
theorem binom_sdiff_ratio_le {n k ℓ : ℕ} (hℓ : ℓ ≤ k) (hkn : k < n) :
    ((n - k).choose (k - ℓ) : ℝ) / (n.choose k : ℝ) ≤
      ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ ℓ := by
  have h1 : (n - k).choose (k - ℓ) ≤ n.choose (k - ℓ) :=
    Nat.choose_le_choose _ (Nat.sub_le n k)
  have hnat : ∀ m : ℕ, m ≤ k → n.choose (k - m) * (n - k) ^ m ≤ n.choose k * k ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hstep : n.choose (k - (m + 1)) * (n - k) ≤ n.choose (k - m) * k := by
          have hr : k - m = (k - (m + 1)) + 1 := by omega
          have hpas := Nat.choose_succ_right_eq n (k - (m + 1))
          rw [← hr] at hpas
          have hle1 : n - k ≤ n - (k - (m + 1)) := by omega
          have hle2 : k - m ≤ k := Nat.sub_le k m
          calc
            n.choose (k - (m + 1)) * (n - k)
                ≤ n.choose (k - (m + 1)) * (n - (k - (m + 1))) :=
                  Nat.mul_le_mul_left _ hle1
            _ = n.choose (k - m) * (k - m) := hpas.symm
            _ ≤ n.choose (k - m) * k := Nat.mul_le_mul_left _ hle2
        calc
          n.choose (k - (m + 1)) * (n - k) ^ (m + 1)
              = (n.choose (k - (m + 1)) * (n - k)) * (n - k) ^ m := by rw [pow_succ']; ring
          _ ≤ (n.choose (k - m) * k) * (n - k) ^ m := Nat.mul_le_mul_right _ hstep
          _ = (n.choose (k - m) * (n - k) ^ m) * k := by ring
          _ ≤ (n.choose k * k ^ m) * k := Nat.mul_le_mul_right _ (ih (by omega))
          _ = n.choose k * k ^ (m + 1) := by rw [pow_succ]; ring
  have hcomb : (n - k).choose (k - ℓ) * (n - k) ^ ℓ ≤ n.choose k * k ^ ℓ :=
    (Nat.mul_le_mul_right _ h1).trans (hnat ℓ hℓ)
  have hcombR : ((n - k).choose (k - ℓ) : ℝ) * ((n : ℝ) - (k : ℝ)) ^ ℓ ≤
      (n.choose k : ℝ) * (k : ℝ) ^ ℓ := by
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hkn.le]
    rw [← hsub]; exact_mod_cast hcomb
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  rw [div_pow, div_le_div_iff₀ hck_pos (by positivity)]
  exact hcombR.trans_eq (mul_comm _ _)

/-- Elementary unimodal endpoint maximum for `g(t) = -log t + a * t` (`a > 0`):
since `g'(t) = -1/t + a` is strictly increasing on `(0, ∞)` with unique root `t₀ = a⁻¹`,
`g(t) ≤ max (g 1) (g M)` for all `1 ≤ t ≤ M`. -/
private theorem neg_log_add_linear_le_endpoints {a M t : ℝ} (ha : 0 < a) (h1t : 1 ≤ t)
    (htM : t ≤ M) :
    -Real.log t + a * t ≤ max (-Real.log 1 + a * 1) (-Real.log M + a * M) := by
  let g : ℝ → ℝ := fun x => -Real.log x + a * x
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (-(x⁻¹) + a) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => -Real.log y) (-(x⁻¹)) x :=
      (Real.hasDerivAt_log hx.ne').fun_neg
    have h2 : HasDerivAt (fun y : ℝ => a * y) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact h1.fun_add h2
  let t₀ : ℝ := a⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr ha
  by_cases hcmp : t ≤ t₀
  · -- Antitone on `(0, t₀]`, and `1 ≤ t ≤ t₀`.
    have hanti : AntitoneOn g (Set.Ioc 0 t₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 t₀)
        (fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Ioc] at hx
          exact (hg_deriv x hx.1).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ioc] at hx
          rw [(hg_deriv x hx.1).deriv]
          have hinv : a ≤ x⁻¹ := by
            rw [le_inv_comm₀ ha hx.1]; exact hx.2.le
          linarith)
    exact (hanti ⟨by norm_num, h1t.trans hcmp⟩ ⟨by linarith, hcmp⟩ h1t).trans (le_max_left _ _)
  · -- Monotone on `[t₀, ∞)`, and `t₀ < t ≤ M`.
    push Not at hcmp
    have hmono : MonotoneOn g (Set.Ici t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ici t₀)
        (fun x hx => (hg_deriv x (ht₀_pos.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          exact (hg_deriv x (ht₀_pos.trans hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          rw [(hg_deriv x (ht₀_pos.trans hx)).deriv]
          have hinv : x⁻¹ ≤ a := by
            rw [inv_le_comm₀ (ht₀_pos.trans hx) ha]; exact hx.le
          linarith)
    exact (hmono hcmp.le (hcmp.le.trans htM) htM).trans (le_max_right _ _)

/-- Number `Z(Y)` of `k`-cliques in a graph `Y : Graph n`. -/
def numKCliques {n : ℕ} (k : ℕ) (Y : Graph n) : ℕ :=
  ((kSets n k).filter fun S => ∀ e ∈ cliqueEdges S, Y e = true).card

/-- Exact fiber weight identity for planting a fixed `k`-clique `S`:
for `p > 0`, `∑_{X : plant X S = Y} weight p X = weight p Y / p^{C(k, 2)}` if `S` is a clique in `Y`,
and `0` otherwise. -/
theorem sum_weight_plant_eq {n k : ℕ} {p : ℝ} (hp0 : 0 < p) {S : Finset (Fin n)}
    (hS : S.card = k) (Y : Graph n) :
    (∑ X : Graph n, if plant X S = Y then weight p X else 0) =
      if (∀ e ∈ cliqueEdges S, Y e = true) then weight p Y / p ^ (k.choose 2) else 0 := by
  by_cases hcl : ∀ e ∈ cliqueEdges S, Y e = true
  · rw [ite_eq_left hcl]
    have hrew :
        (∑ X : Graph n, if plant X S = Y then weight p X else 0) =
          ∑ X : Graph n, ∏ e : Edge n,
            if e ∈ cliqueEdges S then (if X e then p else 1 - p)
            else if X e = Y e then (if X e then p else 1 - p) else 0 := by
      refine Finset.sum_congr rfl fun X _ => ?_
      have hcond : plant X S = Y ↔ ∀ e : Edge n, e ∉ cliqueEdges S → X e = Y e := by
        constructor
        · intro h e he
          have heq := congrFun h e
          rwa [plant_of_not_mem X he] at heq
        · intro hall
          funext e
          by_cases he : e ∈ cliqueEdges S
          · simp [plant, he, hcl e he]
          · rw [plant_of_not_mem X he]; exact hall e he
      by_cases hp : plant X S = Y
      · rw [ite_eq_left hp]
        unfold weight
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases he : e ∈ cliqueEdges S
        · simp [he]
        · simp [he, hcond.mp hp e he]
      · rw [ite_eq_right hp]
        have hnot : ¬∀ e : Edge n, e ∉ cliqueEdges S → X e = Y e := fun hall => hp (hcond.mpr hall)
        push Not at hnot
        obtain ⟨e, he, hne⟩ := hnot
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        simp [he, hne]
    rw [hrew, sum_prod_bool (fun e b =>
      if e ∈ cliqueEdges S then (if b then p else 1 - p)
      else if b = Y e then (if b then p else 1 - p) else 0)]
    have hsimpl :
        (∏ e : Edge n,
            ((if e ∈ cliqueEdges S then (if true = true then p else 1 - p)
              else if true = Y e then (if true = true then p else 1 - p) else 0) +
             (if e ∈ cliqueEdges S then (if false = true then p else 1 - p)
              else if false = Y e then (if false = true then p else 1 - p) else 0))) =
          ∏ e : Edge n, if e ∈ cliqueEdges S then (1 : ℝ) else (if Y e then p else 1 - p) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ cliqueEdges S
      · simp [he]
      · cases Y e <;> simp [he]
    rw [hsimpl]
    have hmul_p :
        (∏ e : Edge n, if e ∈ cliqueEdges S then (1 : ℝ) else (if Y e then p else 1 - p)) *
          p ^ (k.choose 2) = weight p Y := by
      have hp_prod : p ^ (k.choose 2) =
          ∏ e : Edge n, if e ∈ cliqueEdges S then p else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter, card_cliqueEdges, hS]
      rw [hp_prod, ← Finset.prod_mul_distrib]
      unfold weight
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ cliqueEdges S
      · simp [he, hcl e he]
      · simp [he]
    rw [eq_div_iff (pow_pos hp0 _).ne']
    exact hmul_p
  · rw [ite_eq_right hcl]
    refine Finset.sum_eq_zero fun X _ => ?_
    have hne : plant X S ≠ Y := by
      intro heq
      apply hcl
      intro e he
      rw [← heq]
      simp [plant, he]
    exact ite_eq_right hne

/-- Exact planted-clique likelihood ratio identity (GMZ23 Eq. (9.20)):
`Pr_{S, X}[plant X S = Y] = (Z(Y) / (C(n, k) * p^{C(k, 2)})) * weight p Y`. -/
theorem plantedClique_likelihood_ratio {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (Y : Graph n) :
    (∑ S ∈ kSets n k, ∑ X : Graph n, if plant X S = Y then weight p X else 0) /
        (n.choose k : ℝ) =
      ((numKCliques k Y : ℝ) / ((n.choose k : ℝ) * p ^ (k.choose 2))) * weight p Y := by
  have hsum :
      (∑ S ∈ kSets n k, ∑ X : Graph n, if plant X S = Y then weight p X else 0) =
        (numKCliques k Y : ℝ) * (weight p Y / p ^ (k.choose 2)) := by
    calc
      (∑ S ∈ kSets n k, ∑ X : Graph n, if plant X S = Y then weight p X else 0)
          = ∑ S ∈ kSets n k,
              if (∀ e ∈ cliqueEdges S, Y e = true) then weight p Y / p ^ (k.choose 2) else 0 :=
            Finset.sum_congr rfl fun S hS => sum_weight_plant_eq hp0 (mem_kSets.mp hS) Y
      _ = (numKCliques k Y : ℝ) * (weight p Y / p ^ (k.choose 2)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hsum]
  ring

/-- GMZ23 Eq. (9.19): under the planted `k`-clique model,
`Pr_{S, X}[Z(plant X S) = 1] ≤ 1 / (C(n, k) * p^{C(k, 2)})`. -/
theorem plantedClique_unique_prob_le {n k : ℕ} (hkn : k ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    plantedProb k p (fun Y : Graph n => numKCliques k Y = 1) ≤
      1 / ((n.choose k : ℝ) * p ^ (k.choose 2)) := by
  classical
  have hcongr :
      plantedProb k p (fun Y : Graph n => numKCliques k Y = 1) =
        (∑ S ∈ kSets n k, ∑ X : Graph n,
          if numKCliques k (plant X S) = 1 then weight p X else 0) / (n.choose k : ℝ) := by
    unfold plantedProb erProb
    congr 1
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun X _ => ?_
    by_cases h : numKCliques k (plant X S) = 1 <;> simp [h]
  rw [hcongr]
  have hrew :
      (∑ S ∈ kSets n k, ∑ X : Graph n,
          if numKCliques k (plant X S) = 1 then weight p X else 0) / (n.choose k : ℝ) =
        ∑ Y : Graph n,
          (if numKCliques k Y = 1 then (1 : ℝ) else 0) *
            ((∑ S ∈ kSets n k, ∑ X : Graph n, if plant X S = Y then weight p X else 0) /
              (n.choose k : ℝ)) := by
    have hinner : ∀ S ∈ kSets n k,
        (∑ X : Graph n, if numKCliques k (plant X S) = 1 then weight p X else 0) =
          ∑ Y : Graph n, (if numKCliques k Y = 1 then (1 : ℝ) else 0) *
            (∑ X : Graph n, if plant X S = Y then weight p X else 0) := by
      intro S _
      calc
        (∑ X : Graph n, if numKCliques k (plant X S) = 1 then weight p X else 0)
            = ∑ X : Graph n, ∑ Y : Graph n,
                if plant X S = Y then
                  (if numKCliques k Y = 1 then (1 : ℝ) else 0) * weight p X else 0 := by
              refine Finset.sum_congr rfl fun X _ => ?_
              rw [Finset.sum_eq_single (plant X S)]
              · simp only [↓reduceIte]; split_ifs <;> ring
              · intro Y _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ Y : Graph n, ∑ X : Graph n,
              if plant X S = Y then
                (if numKCliques k Y = 1 then (1 : ℝ) else 0) * weight p X else 0 :=
              Finset.sum_comm
        _ = ∑ Y : Graph n, (if numKCliques k Y = 1 then (1 : ℝ) else 0) *
              (∑ X : Graph n, if plant X S = Y then weight p X else 0) := by
              refine Finset.sum_congr rfl fun Y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hrew]
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  calc
    ∑ Y : Graph n, (if numKCliques k Y = 1 then (1 : ℝ) else 0) *
        ((∑ S ∈ kSets n k, ∑ X : Graph n, if plant X S = Y then weight p X else 0) /
          (n.choose k : ℝ))
        = ∑ Y : Graph n, (if numKCliques k Y = 1 then (1 : ℝ) else 0) *
            (((numKCliques k Y : ℝ) / ((n.choose k : ℝ) * p ^ (k.choose 2))) * weight p Y) := by
          refine Finset.sum_congr rfl fun Y _ => by rw [plantedClique_likelihood_ratio hp0 Y]
    _ ≤ ∑ Y : Graph n, (1 / ((n.choose k : ℝ) * p ^ (k.choose 2))) * weight p Y := by
          refine Finset.sum_le_sum fun Y _ => ?_
          have hw := weight_nonneg hp0.le hp1 Y
          by_cases h1 : numKCliques k Y = 1
          · rw [ite_eq_left h1, h1]; simp
          · rw [ite_eq_right h1, zero_mul]
            exact mul_nonneg (by positivity) hw
    _ = 1 / ((n.choose k : ℝ) * p ^ (k.choose 2)) := by
          rw [← Finset.mul_sum, sum_weight, mul_one]

/-- **Universal Bayes Upper Bound for Planted `k`-Clique Recovery ("Nothing" Regime):**
For EVERY estimator `A : {0, 1}^{C(n, 2)} → {0, 1}^{C(n, 2)}`, `2 ≤ k ≤ n`, and `p ∈ (0, 1]`,
`recoveryProb (plantedCliquePrior n k hkn hk2) p A ≤ 1 / (C(n, k) * p^{C(k, 2)})`. -/
theorem plantedClique_recoveryProb_le {n k : ℕ} (hkn : k ≤ n) (hk2 : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A : (Fin (n.choose 2) → Bool) → (Fin (n.choose 2) → Bool)) :
    recoveryProb (plantedCliquePrior n k hkn hk2) p A ≤
      1 / ((n.choose k : ℝ) * p ^ (k.choose 2)) := by
  classical
  rw [plantedCliquePrior_recoveryProb hkn hk2 p A]
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hrew :
      (∑ S ∈ kSets n k,
          erProb p (fun X : Graph n => A (vecOfGraph (plant X S)) = cliqueEdgeVec S)) =
        ∑ Y : Graph n, ∑ S ∈ kSets n k,
          (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
            (∑ X : Graph n, if plant X S = Y then weight p X else 0) := by
    have hinner : ∀ S ∈ kSets n k,
        erProb p (fun X : Graph n => A (vecOfGraph (plant X S)) = cliqueEdgeVec S) =
          ∑ Y : Graph n, (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
            (∑ X : Graph n, if plant X S = Y then weight p X else 0) := by
      intro S _
      have her : erProb p (fun X : Graph n => A (vecOfGraph (plant X S)) = cliqueEdgeVec S) =
          ∑ X : Graph n, if A (vecOfGraph (plant X S)) = cliqueEdgeVec S then weight p X else 0 := by
        unfold erProb
        refine Finset.sum_congr rfl fun X _ => ?_
        by_cases h : A (vecOfGraph (plant X S)) = cliqueEdgeVec S <;> simp [h]
      rw [her]
      calc
        (∑ X : Graph n, if A (vecOfGraph (plant X S)) = cliqueEdgeVec S then weight p X else 0)
            = ∑ X : Graph n, ∑ Y : Graph n,
                if plant X S = Y then
                  (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) * weight p X else 0 := by
              refine Finset.sum_congr rfl fun X _ => ?_
              rw [Finset.sum_eq_single (plant X S)]
              · simp only [↓reduceIte]; split_ifs <;> ring
              · intro Y _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ Y : Graph n, ∑ X : Graph n,
              if plant X S = Y then
                (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) * weight p X else 0 :=
              Finset.sum_comm
        _ = ∑ Y : Graph n, (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
              (∑ X : Graph n, if plant X S = Y then weight p X else 0) := by
              refine Finset.sum_congr rfl fun Y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hrew]
  -- For each `Y`, injectivity of `cliqueEdgeVec` ensures at most one `S ∈ kSets n k` matches
  -- `A (vecOfGraph Y)`, contributing at most `weight p Y / p^{C(k, 2)}`.
  have hY_bound : ∀ Y : Graph n,
      (∑ S ∈ kSets n k,
          (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
            (∑ X : Graph n, if plant X S = Y then weight p X else 0)) ≤
        weight p Y / p ^ (k.choose 2) := by
    intro Y
    have hw := weight_nonneg hp0.le hp1 Y
    have hstep :
        (∑ S ∈ kSets n k,
            (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
              (∑ X : Graph n, if plant X S = Y then weight p X else 0)) ≤
          (∑ S ∈ kSets n k,
            if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
            (weight p Y / p ^ (k.choose 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [sum_weight_plant_eq hp0 (mem_kSets.mp hS) Y]
      have h1 : 0 ≤ (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      refine mul_le_mul_of_nonneg_left ?_ h1
      split_ifs <;> [exact le_rfl; exact div_nonneg hw (by positivity)]
    have hcard_le1 :
        (∑ S ∈ kSets n k, if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) ≤ 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((kSets n k).filter fun S => A (vecOfGraph Y) = cliqueEdgeVec S).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro S₁ h₁ S₂ h₂
        rw [Finset.mem_filter] at h₁ h₂
        exact cliqueEdgeVec_injOn hk2 (Finset.mem_coe.mpr h₁.1) (Finset.mem_coe.mpr h₂.1)
          (h₁.2.symm.trans h₂.2)
      exact_mod_cast hcard
    exact hstep.trans (mul_le_of_le_one_left (div_nonneg hw (by positivity)) hcard_le1)
  calc
    (∑ Y : Graph n, ∑ S ∈ kSets n k,
        (if A (vecOfGraph Y) = cliqueEdgeVec S then (1 : ℝ) else 0) *
          (∑ X : Graph n, if plant X S = Y then weight p X else 0)) / (n.choose k : ℝ)
        ≤ (∑ Y : Graph n, weight p Y / p ^ (k.choose 2)) / (n.choose k : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun Y _ => hY_bound Y) hck_pos.le
    _ = 1 / ((n.choose k : ℝ) * p ^ (k.choose 2)) := by
          rw [← Finset.sum_div, sum_weight, div_div, mul_comm]

/-- Brute-force unique `k`-clique recovery estimator: if `graphOfVec y` contains a unique
`k`-clique `S`, output `cliqueEdgeVec S`; otherwise output all-false. -/
noncomputable def bruteForceUniqueClique (n k : ℕ) (y : Fin (n.choose 2) → Bool) :
    Fin (n.choose 2) → Bool := by
  classical
  let cs := (kSets n k).filter fun T => ∀ e ∈ cliqueEdges T, graphOfVec y e = true
  exact if h : ∃ S, cs = {S} then cliqueEdgeVec (Classical.choose h) else fun _ => false

/-- Range 1 (`1 ≤ ℓ ≤ M = ⌊(1 - δ') k⌋`) overlap sum bound for Lemma 8.1(a). -/
private theorem planted_clique_range1_bound {n k M : ℕ} (hk2 : 2 ≤ k) (hk_lt_n : k < n)
    (hM_lt_k : M < k) {δ δ' ε₀ p_star : ℝ}
    (hδ0 : 0 < δ) (hδ'0 : 0 < δ') (hδ'_lt : δ' < 1 / 9)
    (h4k_le_n : 4 * (k : ℝ) ≤ (n : ℝ))
    (hk_lo : 32 * Real.log (n : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ))
    (hε₀_pos : 0 < ε₀) (hε₀_small : ε₀ ≤ 1 / 64)
    (hM_le : (M : ℝ) ≤ (1 - δ') * (k : ℝ))
    (hCe_bd : 4 * Real.exp 2 * (n : ℝ) ^ (-(2 * δ' / 3)) ≤ 1 / 800)
    (hpstar_pos : 0 < p_star)
    (hpstar_term : ∀ ℓ : ℕ, ℓ ≤ k →
      p_star ^ (k.choose 2 - ℓ.choose 2) ≤
        (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) :
    ∑ ℓ ∈ Finset.Icc 1 M,
      (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
        ((1 - ε₀) * p_star) ^ (k.choose 2 - ℓ.choose 2) ≤ 1 / 400 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hcnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_lt_n.le
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by linarith only [h4k_le_n, hk_pos]
  have hnk_half : (n : ℝ) / 2 ≤ (n : ℝ) - (k : ℝ) := by linarith only [h4k_le_n, hk_pos]
  let term : ℕ → ℝ := fun ℓ =>
    (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
      ((1 - ε₀) * p_star) ^ (k.choose 2 - ℓ.choose 2)
  have hpt1 : ∀ ℓ ∈ Finset.Icc 1 M, term ℓ ≤ (1 / 800 : ℝ) ^ ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hℓ1 : 1 ≤ ℓ := hℓ.1
    have hℓk : ℓ ≤ k := hℓ.2.trans hM_lt_k.le
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    have h1mε_le1 : (1 - ε₀) ^ (k.choose 2 - ℓ.choose 2) ≤ 1 :=
      pow_le_one₀ (by linarith only [hε₀_small]) (by linarith only [hε₀_pos])
    let F : ℝ → ℝ := fun t =>
      Real.exp 2 * ((k : ℝ) ^ 2 / (t * ((n : ℝ) - (k : ℝ)))) *
        ((n : ℝ) / (k : ℝ)) ^ (t / (k : ℝ))
    have hterm_le_F : term ℓ ≤ (F (ℓ : ℝ)) ^ ℓ := by
      have hch1 : (k.choose ℓ : ℝ) ≤ ((k : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ :=
        binom_upper_pow hℓ1
      have hch2 : ((n - k).choose (k - ℓ) : ℝ) / (n.choose k : ℝ) ≤
          ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ ℓ := binom_sdiff_ratio_le hℓk hk_lt_n
      have hch3 : (n.choose k : ℝ) ^ ((ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
          (Real.exp 1 * ((n : ℝ) / (k : ℝ)) ^ ((ℓ : ℝ) / (k : ℝ))) ^ ℓ := by
        have hub := binom_upper_pow (n := n) (k := k) (by omega)
        have h1 := Real.rpow_le_rpow hcnk_pos.le hub (by positivity : 0 ≤ (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)
        rw [← Real.rpow_natCast ((n : ℝ) * Real.exp 1 / (k : ℝ)) k, ← Real.rpow_mul (by positivity)] at h1
        have hexp_eq : (k : ℝ) * ((ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) =
            ((ℓ : ℝ) / (k : ℝ)) * (ℓ : ℝ) := by field_simp [hk_pos.ne']
        rw [hexp_eq, Real.rpow_mul (by positivity), Real.rpow_natCast] at h1
        have hbase : ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ ((ℓ : ℝ) / (k : ℝ)) ≤
            Real.exp 1 * ((n : ℝ) / (k : ℝ)) ^ ((ℓ : ℝ) / (k : ℝ)) := by
          rw [show (n : ℝ) * Real.exp 1 / (k : ℝ) = Real.exp 1 * ((n : ℝ) / (k : ℝ)) by ring,
            Real.mul_rpow (Real.exp_pos 1).le (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by positivity) _).le
          have hle1 : (ℓ : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hℓk)
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1) hle1
        exact h1.trans (pow_le_pow_left₀ (by positivity) hbase ℓ)
      have hsplit_p : (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) =
          (n.choose k : ℝ)⁻¹ * (n.choose k : ℝ) ^ ((ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
        rw [Real.rpow_add hcnk_pos, Real.rpow_neg_one]
      calc
        term ℓ = (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
            ((1 - ε₀) ^ (k.choose 2 - ℓ.choose 2) * p_star ^ (k.choose 2 - ℓ.choose 2)) := by
              dsimp only [term]; rw [mul_pow]
        _ ≤ (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
            (1 * (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul h1mε_le1 (hpstar_term ℓ hℓk) (pow_nonneg hpstar_pos.le _) (by norm_num)
        _ = (k.choose ℓ : ℝ) * (((n - k).choose (k - ℓ) : ℝ) / (n.choose k : ℝ)) *
            (n.choose k : ℝ) ^ ((ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
              rw [one_mul, hsplit_p]; ring
        _ ≤ ((k : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ *
            ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ ℓ *
            (Real.exp 1 * ((n : ℝ) / (k : ℝ)) ^ ((ℓ : ℝ) / (k : ℝ))) ^ ℓ := by
              have h12 := mul_le_mul hch1 hch2 (by positivity) (by positivity)
              exact mul_le_mul h12 hch3 (by positivity) (by positivity)
        _ = (F (ℓ : ℝ)) ^ ℓ := by
              rw [← mul_pow, ← mul_pow]
              congr 1
              dsimp only [F]
              have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              rw [he2]
              field_simp [hℓ_pos.ne', hnk_pos.ne']
    have hF_le : F (ℓ : ℝ) ≤ 1 / 800 := by
      have ha_pos : 0 < Real.log ((n : ℝ) / (k : ℝ)) / (k : ℝ) :=
        div_pos (Real.log_pos (by rw [one_lt_div hk_pos]; linarith only [h4k_le_n, hk_pos])) hk_pos
      have h1_le_ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
      have hℓ_le_M : (ℓ : ℝ) ≤ (1 - δ') * (k : ℝ) :=
        (by exact_mod_cast hℓ.2 : (ℓ : ℝ) ≤ (M : ℝ)).trans hM_le
      have hlogF : ∀ t : ℝ, 0 < t →
          Real.log (F t) =
            Real.log (Real.exp 2 * ((k : ℝ) ^ 2 / ((n : ℝ) - (k : ℝ)))) +
            (-Real.log t + (Real.log ((n : ℝ) / (k : ℝ)) / (k : ℝ)) * t) := by
        intro t ht
        have hrew : F t = (Real.exp 2 * ((k : ℝ) ^ 2 / ((n : ℝ) - (k : ℝ)))) *
            (t⁻¹ * ((n : ℝ) / (k : ℝ)) ^ (t / (k : ℝ))) := by
          dsimp only [F]; field_simp [ht.ne', hnk_pos.ne']
        rw [hrew, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (inv_ne_zero ht.ne') (Real.rpow_pos_of_pos (by positivity) _).ne',
          Real.log_inv, Real.log_rpow (by positivity)]
        ring
      have hmax := neg_log_add_linear_le_endpoints ha_pos h1_le_ℓ hℓ_le_M
      have hF_max : F (ℓ : ℝ) ≤ max (F 1) (F ((1 - δ') * (k : ℝ))) := by
        have h1mδk_pos : 0 < (1 - δ') * (k : ℝ) := mul_pos (by linarith only [hδ'_lt]) hk_pos
        rcases le_max_iff.mp hmax with h1 | h2
        · refine le_trans ?_ (le_max_left _ _)
          refine (Real.log_le_log_iff (by dsimp only [F]; positivity)
            (by dsimp only [F]; positivity)).mp ?_
          rw [hlogF _ hℓ_pos, hlogF 1 (by norm_num)]; linarith only [h1]
        · refine le_trans ?_ (le_max_right _ _)
          refine (Real.log_le_log_iff (by dsimp only [F]; positivity)
            (by dsimp only [F]; positivity)).mp ?_
          rw [hlogF _ hℓ_pos, hlogF _ h1mδk_pos]; linarith only [h2]
      have hF1 : F 1 ≤ 1 / 800 := by
        dsimp only [F]
        have hpow_le2 : ((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤ 2 := by
          have h1 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) :=
            div_le_self hn_pos.le (by exact_mod_cast (by omega : 1 ≤ k))
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
          have h3 : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ Real.exp (1 / 32) := by
            rw [Real.rpow_def_of_pos hn_pos]
            refine Real.exp_le_exp.mpr ?_
            rw [mul_one_div, div_le_iff₀ hk_pos]; linarith only [hk_lo]
          have h4 : Real.exp (1 / 32) ≤ 2 := by
            have := Real.exp_le_exp.mpr (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2)
            have hsq : Real.exp (1 / 2) ≤ 2 := by
              have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
              have hpos : (0 : ℝ) < 1 / 2 := by norm_num
              have hinv := inv_anti₀ hpos (by linarith : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)))
              rw [Real.exp_neg, inv_inv] at hinv
              norm_num at hinv; exact hinv
            exact this.trans hsq
          exact h2.trans (h3.trans h4)
        have hk2_n : (k : ℝ) ^ 2 / (1 * ((n : ℝ) - (k : ℝ))) ≤ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          have hk_le : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
            hk_hi.trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hδ0]))
          have hk2_le : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
            have h := pow_le_pow_left₀ hk_pos.le hk_le 2
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le] at h
            norm_num at h; exact h
          rw [one_mul, div_le_iff₀ hnk_pos]
          calc
            (k : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := hk2_le
            _ = 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n : ℝ) / 2) := by
                  rw [show 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n : ℝ) / 2) =
                      (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
                    ← Real.rpow_add hn_pos]
                  norm_num
            _ ≤ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n : ℝ) - (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hnk_half (by positivity)
        have hpow_cmp : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(2 * δ' / 3)) :=
          Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hδ'_lt])
        calc
          Real.exp 2 * ((k : ℝ) ^ 2 / (1 * ((n : ℝ) - (k : ℝ)))) *
              ((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
              ≤ Real.exp 2 * (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hk2_n (Real.exp_pos 2).le) hpow_le2
                  (Real.rpow_pos_of_pos (by positivity) _).le (by positivity)
          _ = 4 * Real.exp 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
          _ ≤ 4 * Real.exp 2 * (n : ℝ) ^ (-(2 * δ' / 3)) :=
                mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
          _ ≤ 1 / 800 := hCe_bd
      have hFM : F ((1 - δ') * (k : ℝ)) ≤ 1 / 800 := by
        dsimp only [F]
        have h1mδ' : (1 / 2 : ℝ) ≤ 1 - δ' := by linarith only [hδ'_lt]
        have h1mδ'_pos : 0 < 1 - δ' := by linarith only [hδ'_lt]
        have hrew : (1 - δ') * (k : ℝ) / (k : ℝ) = 1 - δ' := by field_simp [hk_pos.ne']
        rw [hrew]
        have hprod :
            ((k : ℝ) ^ 2 / ((1 - δ') * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
              ((n : ℝ) / (k : ℝ)) ^ (1 - δ') =
              ((n : ℝ) / ((1 - δ') * ((n : ℝ) - (k : ℝ)))) *
                ((k : ℝ) / (n : ℝ)) ^ δ' := by
          have hpow1 : ((n : ℝ) / (k : ℝ)) ^ (1 - δ') =
              ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ δ' := by
            rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv,
              ← Real.inv_rpow (by positivity), inv_div]
          rw [hpow1]
          field_simp [hk_pos.ne', h1mδ'_pos.ne', hnk_pos.ne', hn_pos.ne']
        rw [mul_assoc, hprod]
        have hfac1 : (n : ℝ) / ((1 - δ') * ((n : ℝ) - (k : ℝ))) ≤ 4 := by
          rw [div_le_iff₀ (mul_pos h1mδ'_pos hnk_pos)]
          nlinarith only [h1mδ', hnk_half]
        have hfac2 : ((k : ℝ) / (n : ℝ)) ^ δ' ≤ (n : ℝ) ^ (-(2 * δ' / 3)) := by
          have h1 : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
            rw [div_le_iff₀ hn_pos]
            have hk_le : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
              hk_hi.trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith only [hδ0]))
            have hmul : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; norm_num
            linarith only [hk_le, hmul]
          have h2 := Real.rpow_le_rpow (by positivity) h1 hδ'0.le
          rw [← Real.rpow_mul hn_pos.le] at h2
          simpa [show -(2 / 3 : ℝ) * δ' = -(2 * δ' / 3) by ring] using h2
        calc
          Real.exp 2 * (((n : ℝ) / ((1 - δ') * ((n : ℝ) - (k : ℝ)))) *
              ((k : ℝ) / (n : ℝ)) ^ δ')
              ≤ Real.exp 2 * (4 * (n : ℝ) ^ (-(2 * δ' / 3))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)) (Real.exp_pos 2).le
          _ = 4 * Real.exp 2 * (n : ℝ) ^ (-(2 * δ' / 3)) := by ring
          _ ≤ 1 / 800 := hCe_bd
      exact hF_max.trans (max_le hF1 hFM)
    exact hterm_le_F.trans (pow_le_pow_left₀ (by dsimp only [F]; positivity) hF_le ℓ)
  calc
    ∑ ℓ ∈ Finset.Icc 1 M, term ℓ
        ≤ ∑ ℓ ∈ Finset.Icc 1 M, (1 / 800 : ℝ) ^ ℓ := Finset.sum_le_sum hpt1
    _ ≤ ∑ ℓ ∈ Finset.range (M + 1), (1 / 800 : ℝ) ^ (ℓ + 1) := by
          have heq_sum : ∑ ℓ ∈ Finset.Icc 1 M, (1 / 800 : ℝ) ^ ℓ =
              ∑ j ∈ Finset.range M, (1 / 800 : ℝ) ^ (j + 1) := by
            refine Finset.sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
            · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
            · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; congr 1; omega
          rw [heq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ M)) (fun _ _ _ => by positivity)
    _ = (1 / 800 : ℝ) * ∑ ℓ ∈ Finset.range (M + 1), (1 / 800 : ℝ) ^ ℓ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => by rw [pow_succ']
    _ ≤ (1 / 800 : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num : (1 / 800 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 800 : ℝ) ^ (M + 1) := by positivity
          have heq : ((1 / 800 : ℝ) ^ (M + 1) - 1) / (1 / 800 - 1) =
              (1 - (1 / 800 : ℝ) ^ (M + 1)) * (800 / 799) := by ring
          rw [heq]; linarith only [hnn]
    _ = 1 / 400 := by norm_num

/-- Range 2 (`M + 1 ≤ ℓ ≤ k - 1`, `[GMZ23-E1]` fixed Eq. `(9.18)` lower limit `δ'`) overlap sum
bound for Lemma 8.1(a). -/
private theorem planted_clique_range2_bound {n k M : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {δ δ' ε₀ p_star : ℝ}
    (hδ'eq : δ' = δ / 3) (hδ'0 : 0 < δ') (hδ'_lt : δ' < 1 / 9)
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ))
    (hε₀_pos : 0 < ε₀) (hε₀_small : ε₀ ≤ 1 / 64)
    (hM_gt : (1 - δ') * (k : ℝ) < (M + 1 : ℝ))
    (hn_mδ' : (n : ℝ) ^ (-δ') ≤ 1 / 800)
    (hpstar_pos : 0 < p_star)
    (hpstar_term : ∀ ℓ : ℕ, ℓ ≤ k →
      p_star ^ (k.choose 2 - ℓ.choose 2) ≤
        (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) :
    ∑ ℓ ∈ Finset.Ico (M + 1) k,
      (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
        ((1 - ε₀) * p_star) ^ (k.choose 2 - ℓ.choose 2) ≤ 1 / 400 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hcnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  let term : ℕ → ℝ := fun ℓ =>
    (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
      ((1 - ε₀) * p_star) ^ (k.choose 2 - ℓ.choose 2)
  have hpt2 : ∀ ℓ ∈ Finset.Ico (M + 1) k, term ℓ ≤ (1 / 800 : ℝ) ^ (k - ℓ) := by
    intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have hℓ_gt : (1 - δ') * (k : ℝ) < (ℓ : ℝ) := by
      have h2 : (M + 1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.1
      linarith only [hM_gt, h2]
    have hℓk : ℓ ≤ k := hℓ.2.le
    let m : ℕ := k - ℓ
    have h1mε_le1 : (1 - ε₀) ^ (k.choose 2 - ℓ.choose 2) ≤ 1 :=
      pow_le_one₀ (by linarith only [hε₀_small]) (by linarith only [hε₀_pos])
    have hch1 : (k.choose ℓ : ℝ) ≤ (k : ℝ) ^ m := by
      rw [← Nat.choose_symm hℓk]
      exact_mod_cast Nat.choose_le_pow k m
    have hch2 : ((n - k).choose m : ℝ) ≤ (n : ℝ) ^ m := by
      have h := (Nat.choose_le_choose m (Nat.sub_le n k)).trans (Nat.choose_le_pow n m)
      exact_mod_cast h
    have hch3 : (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
        (((k : ℝ) / (n : ℝ)) ^ (2 - δ')) ^ m := by
      have hlo := binom_lower_pow (by omega : 1 ≤ k) hkn
      have hexp_pos : 0 ≤ 1 - (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        have h1 : (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg ℓ) (by exact_mod_cast hℓk) 2
        linarith only [h1]
      have h1 : (n.choose k : ℝ) ^ (-(1 - (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) ≤
          (((n : ℝ) / (k : ℝ)) ^ k) ^ (-(1 - (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) := by
        rw [Real.rpow_neg hcnk_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlo hexp_pos)
      have hrew1 : -(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2 = -(1 - (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
        ring
      rw [hrew1]
      have h2 : (((n : ℝ) / (k : ℝ)) ^ k) ^ (-(1 - (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) =
          ((k : ℝ) / (n : ℝ)) ^ ((m : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ))) := by
        rw [← Real.rpow_natCast ((n : ℝ) / (k : ℝ)) k, ← Real.rpow_mul (by positivity),
          mul_neg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        congr 1
        have hmR : (m : ℝ) = (k : ℝ) - (ℓ : ℝ) := by
          dsimp only [m]; rw [Nat.cast_sub hℓk]
        rw [hmR]; field_simp [hk_pos.ne']; ring
      have h3 : ((k : ℝ) / (n : ℝ)) ^ ((m : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ))) ≤
          ((k : ℝ) / (n : ℝ)) ^ ((m : ℝ) * (2 - δ')) := by
        refine Real.rpow_le_rpow_of_exponent_ge (by positivity)
          ((div_le_one hn_pos).mpr (by exact_mod_cast hkn)) ?_
        have hdiv_ge : 1 - δ' ≤ (ℓ : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hℓ_gt.le
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith only [hdiv_ge, hm_nn]
      have h4 : ((k : ℝ) / (n : ℝ)) ^ ((m : ℝ) * (2 - δ')) =
          (((k : ℝ) / (n : ℝ)) ^ (2 - δ')) ^ m := by
        rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact h1.trans (h2.le.trans (h3.trans h4.le))
    have hbase : (k : ℝ) * (n : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 - δ') ≤ (n : ℝ) ^ (-δ') := by
      have hrew : (k : ℝ) * (n : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 - δ') =
          (k : ℝ) ^ (3 - δ') * (n : ℝ) ^ (-(1 - δ')) := by
        rw [Real.div_rpow hk_pos.le hn_pos.le]
        have hk_r : (k : ℝ) * (k : ℝ) ^ (2 - δ') = (k : ℝ) ^ (3 - δ') := by
          conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        have hn_r : (n : ℝ) / (n : ℝ) ^ (2 - δ') = (n : ℝ) ^ (-(1 - δ')) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos]; congr 1; ring
        calc
          (k : ℝ) * (n : ℝ) * ((k : ℝ) ^ (2 - δ') / (n : ℝ) ^ (2 - δ'))
              = ((k : ℝ) * (k : ℝ) ^ (2 - δ')) * ((n : ℝ) / (n : ℝ) ^ (2 - δ')) := by ring
          _ = (k : ℝ) ^ (3 - δ') * (n : ℝ) ^ (-(1 - δ')) := by rw [hk_r, hn_r]
      rw [hrew]
      have hk_pow : (k : ℝ) ^ (3 - δ') ≤ (n : ℝ) ^ ((1 / 3 - δ) * (3 - δ')) := by
        have h := Real.rpow_le_rpow hk_pos.le hk_hi (by linarith only [hδ'_lt] : (0 : ℝ) ≤ 3 - δ')
        rwa [← Real.rpow_mul hn_pos.le] at h
      calc
        (k : ℝ) ^ (3 - δ') * (n : ℝ) ^ (-(1 - δ'))
            ≤ (n : ℝ) ^ ((1 / 3 - δ) * (3 - δ')) * (n : ℝ) ^ (-(1 - δ')) :=
              mul_le_mul_of_nonneg_right hk_pow (Real.rpow_pos_of_pos hn_pos _).le
        _ = (n : ℝ) ^ ((1 / 3 - δ) * (3 - δ') - (1 - δ')) := by
              rw [← Real.rpow_add hn_pos]; congr 1
        _ ≤ (n : ℝ) ^ (-δ') := by
              refine Real.rpow_le_rpow_of_exponent_le hn1R ?_
              nlinarith only [hδ'eq, hδ'0, hδ'_lt]
    calc
      term ℓ = (k.choose ℓ : ℝ) * ((n - k).choose m : ℝ) *
          ((1 - ε₀) ^ (k.choose 2 - ℓ.choose 2) * p_star ^ (k.choose 2 - ℓ.choose 2)) := by
            dsimp only [term, m]; rw [mul_pow]
      _ ≤ (k.choose ℓ : ℝ) * ((n - k).choose m : ℝ) *
          (1 * (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul h1mε_le1 (hpstar_term ℓ hℓk) (pow_nonneg hpstar_pos.le _) (by norm_num)
      _ ≤ ((k : ℝ) ^ m * (n : ℝ) ^ m) * (((k : ℝ) / (n : ℝ)) ^ (2 - δ')) ^ m := by
            rw [one_mul]
            exact mul_le_mul (mul_le_mul hch1 hch2 (by positivity) (by positivity))
              hch3 (by positivity) (by positivity)
      _ = ((k : ℝ) * (n : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 - δ')) ^ m := by
            rw [← mul_pow, ← mul_pow]
      _ ≤ ((n : ℝ) ^ (-δ')) ^ m := pow_le_pow_left₀ (by positivity) hbase m
      _ ≤ (1 / 800 : ℝ) ^ m := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hn_mδ' m
  calc
    ∑ ℓ ∈ Finset.Ico (M + 1) k, term ℓ
        ≤ ∑ ℓ ∈ Finset.Ico (M + 1) k, (1 / 800 : ℝ) ^ (k - ℓ) := Finset.sum_le_sum hpt2
    _ = ∑ m ∈ Finset.Icc 1 (k - (M + 1)), (1 / 800 : ℝ) ^ m := by
          refine Finset.sum_bij (fun ℓ _ => k - ℓ) ?_ ?_ ?_ ?_
          · intro ℓ hℓ; rw [Finset.mem_Ico] at hℓ; rw [Finset.mem_Icc]; omega
          · intro a ha b hb heq
            rw [Finset.mem_Ico] at ha hb; omega
          · intro m hm; rw [Finset.mem_Icc] at hm
            exact ⟨k - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
    _ ≤ ∑ m ∈ Finset.range (k + 1), (1 / 800 : ℝ) ^ (m + 1) := by
          have heq_sum : ∑ m ∈ Finset.Icc 1 (k - (M + 1)), (1 / 800 : ℝ) ^ m =
              ∑ j ∈ Finset.range (k - (M + 1)), (1 / 800 : ℝ) ^ (j + 1) := by
            refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
            · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm; rw [Finset.mem_Icc] at hm; congr 1; omega
          rw [heq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = (1 / 800 : ℝ) * ∑ m ∈ Finset.range (k + 1), (1 / 800 : ℝ) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
    _ ≤ (1 / 800 : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num : (1 / 800 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 800 : ℝ) ^ (k + 1) := by positivity
          have heq : ((1 / 800 : ℝ) ^ (k + 1) - 1) / (1 / 800 - 1) =
              (1 - (1 / 800 : ℝ) ^ (k + 1)) * (800 / 799) := by ring
          rw [heq]; linarith only [hnn]
    _ = 1 / 400 := by norm_num

/-- Part (b) ("Nothing" regime) for Lemma 8.1: above `(1 + 3 ε₀) * ((1 - ε₀) * p_star)`, every
estimator has exact-recovery probability at most `1 / 10`. -/
private theorem planted_clique_nothing_regime {n k : ℕ} (hkn : k ≤ n) (hk2 : 2 ≤ k)
    {p_star ε₀ p : ℝ} (hpstar_pos : 0 < p_star)
    (hpstar_pow : (n.choose k : ℝ) * p_star ^ (k.choose 2) = 1)
    (hε₀_eq : ε₀ = 14 / ((k.choose 2 : ℕ) : ℝ))
    (hε₀_pos : 0 < ε₀) (hε₀_small : ε₀ ≤ 1 / 64)
    (hp_gt : (1 + 3 * ε₀) * ((1 - ε₀) * p_star) < p) (hp_lt1 : p < 1)
    (A : (Fin (n.choose 2) → Bool) → (Fin (n.choose 2) → Bool)) :
    recoveryProb (plantedCliquePrior n k hkn hk2) p A ≤ 1 / 10 := by
  have hcnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hck2_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  have hp_ge : (1 + ε₀) * p_star ≤ p := by
    have hprod : (1 + ε₀) * p_star ≤ (1 + 3 * ε₀) * ((1 - ε₀) * p_star) := by
      have h1 : 1 + ε₀ ≤ (1 + 3 * ε₀) * (1 - ε₀) := by nlinarith only [hε₀_pos, hε₀_small]
      have hmul := mul_le_mul_of_nonneg_right h1 hpstar_pos.le
      simpa [mul_assoc] using hmul
    exact hprod.trans hp_gt.le
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
  have hΛ_ge : (128 : ℝ) ≤ (n.choose k : ℝ) * p ^ (k.choose 2) := by
    have h1 : (1 + ε₀) ^ (k.choose 2) ≤ (n.choose k : ℝ) * p ^ (k.choose 2) := by
      have hpow := pow_le_pow_left₀ (by positivity) hp_ge (k.choose 2)
      rw [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow hcnk_pos.le
      have hrew : (n.choose k : ℝ) * ((1 + ε₀) ^ (k.choose 2) * p_star ^ (k.choose 2)) =
          (1 + ε₀) ^ (k.choose 2) * ((n.choose k : ℝ) * p_star ^ (k.choose 2)) := by ring
      rw [hrew, hpstar_pow, mul_one] at hmul
      exact hmul
    have hexp_le : Real.exp (ε₀ / 2) ≤ 1 + ε₀ := by
      have h1m : 1 - ε₀ / 2 ≤ Real.exp (-(ε₀ / 2)) := by linarith [Real.add_one_le_exp (-(ε₀ / 2))]
      have hpos : 0 < 1 - ε₀ / 2 := by linarith only [hε₀_small]
      have hinv := inv_anti₀ hpos h1m
      rw [Real.exp_neg, inv_inv] at hinv
      have hlin : (1 - ε₀ / 2)⁻¹ ≤ 1 + ε₀ := by
        rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith only [hε₀_pos, hε₀_small]
      exact hinv.trans hlin
    have h2 : Real.exp 7 ≤ (1 + ε₀) ^ (k.choose 2) := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le (k.choose 2)
      rw [← Real.exp_nat_mul] at hpow
      have heq : (k.choose 2 : ℝ) * (ε₀ / 2) = 7 := by
        rw [hε₀_eq]; field_simp [hck2_pos.ne']; ring
      rwa [heq] at hpow
    have h3 : (128 : ℝ) ≤ Real.exp 7 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow := pow_le_pow_left₀ (by norm_num) he1 7
      rw [← Real.exp_nat_mul, mul_one] at hpow
      norm_num at hpow; exact hpow
    exact h3.trans (h2.trans h1)
  have hbayes := plantedClique_recoveryProb_le hkn hk2 hp0 hp_lt1.le A
  have hinv_le : 1 / ((n.choose k : ℝ) * p ^ (k.choose 2)) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) hΛ_ge
  linarith only [hbayes, hinv_le]

/-- Part (a) ("All" regime) for Lemma 8.1: below `p_IT = (1 - ε₀) * p_star`, brute-force unique
`k`-clique recovery achieves exact recovery probability at least `9 / 10`. -/
private theorem planted_clique_all_regime {n k : ℕ} (hk2 : 2 ≤ k) (hk_lt_n : k < n)
    {δ δ' p_star ε₀ p : ℝ} (hδ0 : 0 < δ) (hδ'eq : δ' = δ / 3) (hδ'0 : 0 < δ') (hδ'_lt : δ' < 1 / 9)
    (h4k_le_n : 4 * (k : ℝ) ≤ (n : ℝ))
    (hk_lo : 32 * Real.log (n : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ))
    (hcnk_gt1 : (1 : ℝ) < (n.choose k : ℝ))
    (hpstar_eq : p_star = ((n.choose k : ℝ)) ^ (-(((k.choose 2 : ℕ) : ℝ)⁻¹)))
    (hpstar_pos : 0 < p_star) (hpstar_lt1 : p_star < 1)
    (hpstar_pow : (n.choose k : ℝ) * p_star ^ (k.choose 2) = 1)
    (hε₀_eq : ε₀ = 14 / ((k.choose 2 : ℕ) : ℝ))
    (hε₀_pos : 0 < ε₀) (hε₀_small : ε₀ ≤ 1 / 64)
    (hCe_bd : 4 * Real.exp 2 * (n : ℝ) ^ (-(2 * δ' / 3)) ≤ 1 / 800)
    (hn_mδ' : (n : ℝ) ^ (-δ') ≤ 1 / 800)
    (hp0 : 0 < p) (hp_lt : p < (1 - ε₀) * p_star) :
    (9 / 10 : ℝ) ≤
      recoveryProb (plantedCliquePrior n k hk_lt_n.le hk2) p (bruteForceUniqueClique n k) := by
  have hkn : k ≤ n := hk_lt_n.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hck2_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  have hcnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hpIT_lt1 : (1 - ε₀) * p_star < 1 := by nlinarith only [hε₀_pos, hpstar_pos, hpstar_lt1]
  have hp_le1 : p ≤ 1 := hp_lt.le.trans hpIT_lt1.le
  rw [plantedCliquePrior_recoveryProb hkn hk2 p (bruteForceUniqueClique n k)]
  have hpstar_term : ∀ ℓ : ℕ, ℓ ≤ k →
      p_star ^ (k.choose 2 - ℓ.choose 2) ≤
        (n.choose k : ℝ) ^ (-(1 : ℝ) + (ℓ : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    intro ℓ hℓ
    rw [hpstar_eq, ← Real.rpow_natCast, ← Real.rpow_mul hcnk_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hcnk_gt1.le ?_
    have hrat := choose_two_ratio_ge hk2 hℓ
    have hrew : -((k.choose 2 : ℝ)⁻¹) * ((k.choose 2 - ℓ.choose 2 : ℕ) : ℝ) =
        -(((k.choose 2 - ℓ.choose 2 : ℕ) : ℝ) / (k.choose 2 : ℝ)) := by ring
    rw [hrew]; linarith only [hrat]
  let M : ℕ := Nat.floor ((1 - δ') * (k : ℝ))
  have hM_le : (M : ℝ) ≤ (1 - δ') * (k : ℝ) := Nat.floor_le (by nlinarith only [hδ'_lt, hk_pos])
  have hM_lt_k : M < k := by
    have h2 : (M : ℝ) < (k : ℝ) := by nlinarith only [hM_le, hδ'0, hk_pos]
    exact_mod_cast h2
  have hM_gt : (1 - δ') * (k : ℝ) < (M + 1 : ℝ) := Nat.lt_floor_add_one ((1 - δ') * (k : ℝ))
  let term : ℕ → ℝ := fun ℓ =>
    (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
      ((1 - ε₀) * p_star) ^ (k.choose 2 - ℓ.choose 2)
  have hrange0 : term 0 ≤ 1 / 200 := by
    dsimp only [term]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, mul_pow]
    have hch_le : ((n - k).choose k : ℝ) ≤ (n.choose k : ℝ) := by
      exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n k)
    have h1 : ((n - k).choose k : ℝ) * ((1 - ε₀) ^ (k.choose 2) * p_star ^ (k.choose 2)) ≤
        (1 - ε₀) ^ (k.choose 2) := by
      have hmul := mul_le_mul_of_nonneg_right hch_le
        (mul_nonneg (pow_nonneg (by linarith only [hε₀_small] : (0 : ℝ) ≤ 1 - ε₀) (k.choose 2))
          (pow_nonneg hpstar_pos.le (k.choose 2)))
      have heq : (n.choose k : ℝ) * ((1 - ε₀) ^ (k.choose 2) * p_star ^ (k.choose 2)) =
          (1 - ε₀) ^ (k.choose 2) * ((n.choose k : ℝ) * p_star ^ (k.choose 2)) := by ring
      rw [heq, hpstar_pow, mul_one] at hmul
      exact hmul
    have h2 : (1 - ε₀) ^ (k.choose 2) ≤ Real.exp (-14) := by
      have hle : 1 - ε₀ ≤ Real.exp (-ε₀) := by linarith [Real.add_one_le_exp (-ε₀)]
      calc
        (1 - ε₀) ^ (k.choose 2) ≤ (Real.exp (-ε₀)) ^ (k.choose 2) :=
          pow_le_pow_left₀ (by linarith only [hε₀_small]) hle _
        _ = Real.exp (-14) := by
              rw [← Real.exp_nat_mul]; congr 1
              rw [hε₀_eq]; field_simp [hck2_pos.ne']
    have h3 : Real.exp (-14) ≤ 1 / 200 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h200 : (200 : ℝ) ≤ Real.exp 14 := by
        have hpow := pow_le_pow_left₀ (by norm_num) he1 14
        rw [← Real.exp_nat_mul, mul_one] at hpow
        norm_num at hpow; linarith only [hpow]
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h200
    exact h1.trans (h2.trans h3)
  have hrange1 : ∑ ℓ ∈ Finset.Icc 1 M, term ℓ ≤ 1 / 400 :=
    planted_clique_range1_bound hk2 hk_lt_n hM_lt_k hδ0 hδ'0 hδ'_lt h4k_le_n hk_lo hk_hi
      hε₀_pos hε₀_small hM_le hCe_bd hpstar_pos hpstar_term
  have hrange2 : ∑ ℓ ∈ Finset.Ico (M + 1) k, term ℓ ≤ 1 / 400 :=
    planted_clique_range2_bound hk2 hkn hδ'eq hδ'0 hδ'_lt hk_hi hε₀_pos hε₀_small hM_gt
      hn_mδ' hpstar_pos hpstar_term
  have hsplit_sum :
      ∑ ℓ ∈ Finset.range k, term ℓ =
        term 0 + (∑ ℓ ∈ Finset.Icc 1 M, term ℓ) + (∑ ℓ ∈ Finset.Ico (M + 1) k, term ℓ) := by
    have h1 : Finset.range k = insert 0 (Finset.Icc 1 M ∪ Finset.Ico (M + 1) k) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Icc, Finset.mem_Ico]; omega
    have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 M ∪ Finset.Ico (M + 1) k := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ico (M + 1) k) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
    rw [h1, Finset.sum_insert hnot0, Finset.sum_union hdisj]; ring
  have hS_good : ∀ S ∈ kSets n k,
      (99 / 100 : ℝ) ≤
        erProb p (fun X : Graph n =>
          bruteForceUniqueClique n k (vecOfGraph (plant X S)) = cliqueEdgeVec S) := by
    intro S hS
    have hrec : ∀ X : Graph n,
        (¬∃ T ∈ (kSets n k).erase S, ∀ e ∈ cliqueEdges T, plant X S e = true) →
          bruteForceUniqueClique n k (vecOfGraph (plant X S)) = cliqueEdgeVec S := by
      intro X hno
      classical
      unfold bruteForceUniqueClique
      dsimp only
      have hcs : ((kSets n k).filter fun T =>
          ∀ e ∈ cliqueEdges T, graphOfVec (vecOfGraph (plant X S)) e = true) = {S} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_singleton, graphOfVec_vecOfGraph]
        constructor
        · rintro ⟨hTk, hTcl⟩
          by_contra hne
          exact hno ⟨T, Finset.mem_erase.mpr ⟨hne, hTk⟩, hTcl⟩
        · rintro rfl
          exact ⟨hS, fun e he => by simp [plant, he]⟩
      have hex : ∃ S', ((kSets n k).filter fun T =>
          ∀ e ∈ cliqueEdges T, graphOfVec (vecOfGraph (plant X S)) e = true) = {S'} :=
        ⟨S, hcs⟩
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have hS_eq : Classical.choose hex = S :=
        Finset.singleton_injective (hspec.symm.trans hcs)
      rw [hS_eq]
    have hpart : ∀ X : Graph n,
        (∃ T ∈ (kSets n k).erase S, ∀ e ∈ cliqueEdges T, plant X S e = true) →
          ∃ ℓ ∈ Finset.range k,
            ∃ T ∈ overlapSets n k S ℓ, ∀ e ∈ cliqueEdges T, plant X S e = true := by
      rintro X ⟨T, hT, hcl⟩
      have hTk : T ∈ kSets n k := Finset.mem_of_mem_erase hT
      have hne : T ≠ S := Finset.ne_of_mem_erase hT
      have hlt_k : (S ∩ T).card < k := by
        have hle : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        rw [mem_kSets.mp hS] at hle
        by_contra hge
        have heq_card : (S ∩ T).card = S.card := by rw [mem_kSets.mp hS]; omega
        have hsubS : S ⊆ T := by
          have hST : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq_card.ge
          rw [← hST]; exact Finset.inter_subset_right
        have heq_ST : S = T := Finset.eq_of_subset_of_card_le hsubS
          (by rw [mem_kSets.mp hS, mem_kSets.mp hTk])
        exact hne heq_ST.symm
      exact ⟨(S ∩ T).card, Finset.mem_range.mpr hlt_k, T,
        Finset.mem_filter.mpr ⟨hTk, rfl⟩, hcl⟩
    have hsum_ov :
        erProb p (fun X : Graph n =>
            ∃ T ∈ (kSets n k).erase S, ∀ e ∈ cliqueEdges T, plant X S e = true) ≤
          ∑ ℓ ∈ Finset.range k, term ℓ := by
      calc
        erProb p (fun X : Graph n =>
            ∃ T ∈ (kSets n k).erase S, ∀ e ∈ cliqueEdges T, plant X S e = true)
            ≤ erProb p (fun X : Graph n =>
                ∃ ℓ ∈ Finset.range k,
                  ∃ T ∈ overlapSets n k S ℓ, ∀ e ∈ cliqueEdges T, plant X S e = true) :=
              erProb_mono hp0.le hp_le1 hpart
        _ ≤ ∑ ℓ ∈ Finset.range k,
              erProb p (fun X : Graph n =>
                ∃ T ∈ overlapSets n k S ℓ, ∀ e ∈ cliqueEdges T, plant X S e = true) :=
              erProb_exists_le hp0.le hp_le1 _ _
        _ ≤ ∑ ℓ ∈ Finset.range k,
              ∑ T ∈ overlapSets n k S ℓ,
                erProb p (fun X : Graph n => ∀ e ∈ cliqueEdges T, plant X S e = true) :=
              Finset.sum_le_sum fun ℓ _ => erProb_exists_le hp0.le hp_le1 _ _
        _ = ∑ ℓ ∈ Finset.range k,
              (k.choose ℓ : ℝ) * ((n - k).choose (k - ℓ) : ℝ) *
                p ^ (k.choose 2 - ℓ.choose 2) := by
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hℓk : ℓ ≤ k := (Finset.mem_range.mp hℓ).le
              have hinner :
                  ∑ T ∈ overlapSets n k S ℓ,
                      erProb p (fun X : Graph n => ∀ e ∈ cliqueEdges T, plant X S e = true) =
                    ∑ _T ∈ overlapSets n k S ℓ, p ^ (k.choose 2 - ℓ.choose 2) :=
                Finset.sum_congr rfl fun T hT => by
                  rw [overlapSets, Finset.mem_filter] at hT
                  exact erProb_plant_contains_clique p (mem_kSets.mp hT.1) hT.2
              rw [hinner, Finset.sum_const, card_overlapSets hS hℓk, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ ∑ ℓ ∈ Finset.range k, term ℓ :=
              Finset.sum_le_sum fun ℓ _ =>
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hp0.le hp_lt.le _) (by positivity)
    have hbad_le :
        erProb p (fun X : Graph n =>
            ∃ T ∈ (kSets n k).erase S, ∀ e ∈ cliqueEdges T, plant X S e = true) ≤ 1 / 100 := by
      linarith only [hsum_ov, hsplit_sum, hrange0, hrange1, hrange2]
    have hgood_ge :
        1 - 1 / 100 ≤
          erProb p (fun X : Graph n =>
            ¬∃ T ∈ (kSets n k).erase S, ∀ e ∈ cliqueEdges T, plant X S e = true) := by
      rw [erProb_not]; linarith only [hbad_le]
    have hmono := erProb_mono hp0.le hp_le1 hrec
    linarith only [hgood_ge, hmono]
  have havg : (99 / 100 : ℝ) ≤
      (∑ S ∈ kSets n k,
        erProb p (fun X : Graph n =>
          bruteForceUniqueClique n k (vecOfGraph (plant X S)) = cliqueEdgeVec S)) /
        (n.choose k : ℝ) := by
    have h1 : (99 / 100 : ℝ) * (n.choose k : ℝ) ≤
        ∑ S ∈ kSets n k,
          erProb p (fun X : Graph n =>
            bruteForceUniqueClique n k (vecOfGraph (plant X S)) = cliqueEdgeVec S) := by
      calc
        (99 / 100 : ℝ) * (n.choose k : ℝ) = ∑ _S ∈ kSets n k, (99 / 100 : ℝ) := by
              rw [Finset.sum_const, card_kSets, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hS_good
    exact (le_div_iff₀ hcnk_pos).mpr h1
  linarith only [havg]

/-- **GMZ23 Lemma 8.1 (All-or-Nothing Phenomenon for Dense Planted `k`-Clique, with `[GMZ23-E1]`
Eq. `(9.18)` `δ → δ'` Fix):**
For any `0 < δ < 1 / 3`, there exists `N₀ : ℕ` such that for all `n ≥ N₀` and all `k` satisfying
`32 * Real.log n ≤ k ≤ n ^ (1 / 3 - δ)`:
setting `p_* := C(n, k)^{-1 / C(k, 2)}`, `ε₀ := 14 / C(k, 2)`, `p_IT := (1 - ε₀) * p_*`, and
`ε_aon := 3 * ε₀ = 42 / C(k, 2)`:
1. `ExhibitsAoN (plantedCliquePrior n k _ _) p_IT ε_aon` holds (with brute-force recovery `≥ 99/100`
   below `p_IT`, and universal Bayes upper bound `≤ 1/128` above `(1 + ε_aon) * p_IT`),
2. `0 < p_IT < 1`, `Real.log n / (2 * k) ≤ 1 - p_IT ≤ 1 / 2`, and `ε_aon ≤ 168 / k²`. -/
theorem gmz23_lemma8_1_planted_clique_aon {δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 3) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (n k : ℕ), N₀ ≤ n →
      32 * Real.log (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ) →
      ∃ (hkn : k ≤ n) (hk2 : 2 ≤ k),
        let p_star : ℝ := ((n.choose k : ℝ)) ^ (-(((k.choose 2 : ℕ) : ℝ)⁻¹))
        let ε₀ : ℝ := 14 / ((k.choose 2 : ℕ) : ℝ)
        let p_IT : ℝ := (1 - ε₀) * p_star
        let ε_aon : ℝ := 3 * ε₀
        0 < p_IT ∧ p_IT < 1 ∧
        Real.log (n : ℝ) / (2 * (k : ℝ)) ≤ 1 - p_IT ∧ 1 - p_IT ≤ 1 / 2 ∧
        ε_aon ≤ 168 / (k : ℝ) ^ 2 ∧
        ExhibitsAoN (plantedCliquePrior n k hkn hk2) p_IT ε_aon := by
  let δ' : ℝ := δ / 3
  have hδ'0 : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'_lt : δ' < 1 / 9 := by dsimp only [δ']; linarith
  -- Choose `N₀` large enough that `4 e² * n^{-2δ'/3} ≤ 1/800`, `n^{-δ'} ≤ 1/800`, and `n^{2/3} ≥ 4`.
  let C_e : ℝ := 3200 * Real.exp 2
  have hCe_pos : 0 < C_e := by dsimp only [C_e]; positivity
  let B₁ : ℕ := Nat.ceil (C_e ^ ((2 * δ' / 3)⁻¹)) + 1
  let B₂ : ℕ := Nat.ceil ((800 : ℝ) ^ (δ'⁻¹)) + 1
  let N₀ : ℕ := max 64 (max B₁ B₂)
  refine ⟨N₀, le_trans (by omega : 16 ≤ 64) (le_max_left _ _), fun n k hn hk_lo hk_hi => ?_⟩
  have hn64 : 64 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB1 : (B₁ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left B₁ B₂).trans (le_max_right 64 _)).trans hn
  have hB2 : (B₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_right B₁ B₂).trans (le_max_right 64 _)).trans hn
  have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 2 ≤ (n : ℝ) := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 < 9 := by
        have hsq : (Real.exp 1) ^ 2 < 3 ^ 2 := by nlinarith [Real.exp_pos (1 : ℝ)]
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq; linarith
      have hn64R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
      linarith
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hk_ge64 : 64 ≤ k := by
    have h1 : (64 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h1
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Show `4 * k ≤ n`, hence `k < n`, `k ≤ n`, and `n / 2 ≤ n - k`.
  have h4k_le_n : 4 * (k : ℝ) ≤ (n : ℝ) := by
    have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      hk_hi.trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith))
    have h2 : 4 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
      have h64 : (4 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        have hn64R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        norm_num
        nlinarith
      have h3 : (4 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        have hr := Real.rpow_le_rpow (by positivity) h64 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hn_pos.le] at hr
        norm_num at hr
        exact hr
      calc
        4 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn_pos _).le
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    linarith
  have hk_lt_n : k < n := by
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hkn : k ≤ n := hk_lt_n.le
  refine ⟨hkn, hk2, ?_⟩
  intro p_star ε₀ p_IT ε_aon
  have hck2_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  have hck2_lo : (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
    have h1 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h2R : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by rw [← hsub]; exact_mod_cast h1
    have hk64R : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge64
    nlinarith
  have hck2_hi : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    have h1 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h2R : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by rw [← hsub]; exact_mod_cast h1
    nlinarith
  have hε₀_pos : 0 < ε₀ := div_pos (by norm_num) hck2_pos
  have hε₀_le_56 : ε₀ ≤ 56 / (k : ℝ) ^ 2 := by
    dsimp only [ε₀]
    rw [div_le_div_iff₀ hck2_pos (by positivity)]
    linarith
  have hε₀_le_small : ε₀ ≤ 1 / 64 := by
    have hk64R : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge64
    have h1 : 56 / (k : ℝ) ^ 2 ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact hε₀_le_56.trans h1
  have hεaon_le : ε_aon ≤ 168 / (k : ℝ) ^ 2 := by
    have h3 : 3 * (56 / (k : ℝ) ^ 2) = 168 / (k : ℝ) ^ 2 := by ring
    dsimp only [ε_aon]; linarith only [hε₀_le_56, h3]
  -- Exact identity `(n.choose k) * p_star ^ (k.choose 2) = 1`, and bounds on `p_star`.
  have hcnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hcnk_gt1 : (1 : ℝ) < (n.choose k : ℝ) := by
    have hlo := binom_lower_pow (by omega : 1 ≤ k) hkn
    have h4 : (4 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
    have h4k : (4 : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ k :=
      (by norm_num : (4 : ℝ) = 4 ^ 1).symm ▸
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ k)).trans
          (pow_le_pow_left₀ (by norm_num) h4 k)
    linarith
  have hpstar_pos : 0 < p_star := Real.rpow_pos_of_pos hcnk_pos _
  have hpstar_pow : (n.choose k : ℝ) * p_star ^ (k.choose 2) = 1 := by
    dsimp only [p_star]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcnk_pos.le, neg_mul,
      inv_mul_cancel₀ hck2_pos.ne', Real.rpow_neg_one, mul_inv_cancel₀ hcnk_pos.ne']
  have hpstar_lt1 : p_star < 1 := by
    by_contra hge
    push Not at hge
    have hpow : 1 ≤ p_star ^ (k.choose 2) := one_le_pow₀ hge
    nlinarith
  -- Bounds on `L_ratio := Real.log (n.choose k) / C(k, 2)`: `log n / k ≤ L_ratio ≤ 8 * log n / k`.
  let L_ratio : ℝ := Real.log (n.choose k : ℝ) / (k.choose 2 : ℝ)
  have hpstar_eq_exp : p_star = Real.exp (-L_ratio) := by
    dsimp only [p_star, L_ratio]
    rw [Real.rpow_def_of_pos hcnk_pos]
    congr 1; ring
  have hL_lo : Real.log (n : ℝ) / (k : ℝ) ≤ L_ratio := by
    dsimp only [L_ratio]
    have hnk_ge : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have h1 : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        hk_hi.trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith))
      calc
        (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos _).le
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hlog_ch : (2 / 3 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤ Real.log (n.choose k : ℝ) := by
      have h1 := binom_lower_pow (by omega : 1 ≤ k) hkn
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hnk_ge
      rw [Real.log_rpow hn_pos] at h3
      nlinarith
    rw [div_le_div_iff₀ hk_pos hck2_pos]
    nlinarith
  have hL_hi : L_ratio ≤ 8 * Real.log (n : ℝ) / (k : ℝ) := by
    dsimp only [L_ratio]
    have hch_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow n k
    have hlog_ch : Real.log (n.choose k : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
      have h := Real.log_le_log hcnk_pos hch_le
      rwa [Real.log_pow] at h
    rw [div_le_div_iff₀ hck2_pos hk_pos]
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge2]
    have h1 : Real.log (n.choose k : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hlog_ch hk_pos.le
      nlinarith only [hm]
    have h2 : (k : ℝ) ^ 2 * Real.log (n : ℝ) ≤ 8 * Real.log (n : ℝ) * (k.choose 2 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hck2_lo hlogn_nn
      have hnn : 0 ≤ Real.log (n : ℝ) * (k.choose 2 : ℝ) := mul_nonneg hlogn_nn hck2_pos.le
      linarith only [hm, hnn]
    exact h1.trans h2
  have hL_le_quarter : L_ratio ≤ 1 / 4 := by
    have h1 : 8 * Real.log (n : ℝ) / (k : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hk_pos]; linarith only [hk_lo]
    exact hL_hi.trans h1
  -- Deduce `0 < p_IT < 1` and `log n / (2 k) ≤ 1 - p_IT ≤ 1 / 2`.
  have hpIT_pos : 0 < p_IT := mul_pos (by linarith only [hε₀_le_small]) hpstar_pos
  have hpIT_lt1 : p_IT < 1 := by
    dsimp only [p_IT]; nlinarith only [hε₀_pos, hpstar_pos, hpstar_lt1]
  have h1mpstar_ge : L_ratio / 2 ≤ 1 - p_star := by
    rw [hpstar_eq_exp]
    have hL_nn : 0 ≤ L_ratio :=
      (div_nonneg (by linarith only [hlogn_ge2]) hk_pos.le).trans hL_lo
    have hpos : 0 < 1 - L_ratio / 2 := by linarith only [hL_le_quarter]
    have hinv : (1 - L_ratio / 2)⁻¹ ≤ Real.exp L_ratio := by
      have h1 : (1 - L_ratio / 2)⁻¹ ≤ 1 + L_ratio := by
        rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith only [hL_nn, hL_le_quarter]
      exact h1.trans (by linarith [Real.add_one_le_exp L_ratio])
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-L_ratio)).le) hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hmul
    linarith only [hmul]
  have h1mpIT_lo : Real.log (n : ℝ) / (2 * (k : ℝ)) ≤ 1 - p_IT := by
    have h1 : 1 - p_star ≤ 1 - p_IT := by dsimp only [p_IT]; nlinarith only [hε₀_pos, hpstar_pos]
    have h2 : Real.log (n : ℝ) / (2 * (k : ℝ)) ≤ L_ratio / 2 := by
      have : Real.log (n : ℝ) / (2 * (k : ℝ)) = (Real.log (n : ℝ) / (k : ℝ)) / 2 := by ring
      rw [this]; linarith only [hL_lo]
    linarith only [h1, h2, h1mpstar_ge]
  have h1mpIT_hi : 1 - p_IT ≤ 1 / 2 := by
    have h1 : 1 - p_star ≤ L_ratio := by
      rw [hpstar_eq_exp]; linarith [Real.add_one_le_exp (-L_ratio)]
    have h2 : 1 - p_IT = (1 - p_star) + ε₀ * p_star := by dsimp only [p_IT]; ring
    nlinarith only [h1, h2, hL_le_quarter, hε₀_le_small, hpstar_pos, hpstar_lt1]
  refine ⟨hpIT_pos, hpIT_lt1, h1mpIT_lo, h1mpIT_hi, hεaon_le, ?_, ?_⟩
  · -- **Part (a): "All" regime (`0 < p < p_IT`).**
    intro p hp0 hp_lt
    have hCe_bd : 4 * Real.exp 2 * (n : ℝ) ^ (-(2 * δ' / 3)) ≤ 1 / 800 := by
      have h1 : C_e ^ ((2 * δ' / 3)⁻¹) ≤ (n : ℝ) := by
        have := Nat.le_ceil (C_e ^ ((2 * δ' / 3)⁻¹))
        dsimp only [B₁] at hB1; push_cast at hB1; linarith only [this, hB1]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 2 * δ' / 3)
      rw [← Real.rpow_mul hCe_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
      have h3 : (n : ℝ) ^ (-(2 * δ' / 3)) ≤ C_e⁻¹ := by
        rw [Real.rpow_neg hn_pos.le]
        exact inv_anti₀ hCe_pos h2
      have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Real.exp 2 by positivity)
      have heq : 4 * Real.exp 2 * C_e⁻¹ = 1 / 800 := by
        dsimp only [C_e]; field_simp [(Real.exp_pos 2).ne']; norm_num
      rwa [heq] at hmul
    have hn_mδ' : (n : ℝ) ^ (-δ') ≤ 1 / 800 := by
      have h1 : (800 : ℝ) ^ (δ'⁻¹) ≤ (n : ℝ) := by
        have := Nat.le_ceil ((800 : ℝ) ^ (δ'⁻¹))
        dsimp only [B₂] at hB2; push_cast at hB2; linarith only [this, hB2]
      have h2 := Real.rpow_le_rpow (by positivity) h1 hδ'0.le
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hδ'0.ne', Real.rpow_one] at h2
      rw [Real.rpow_neg hn_pos.le, one_div]
      exact inv_anti₀ (by norm_num) h2
    exact ⟨bruteForceUniqueClique n k,
      planted_clique_all_regime hk2 hk_lt_n hδ0 rfl hδ'0 hδ'_lt h4k_le_n hk_lo hk_hi hcnk_gt1
        rfl hpstar_pos hpstar_lt1 hpstar_pow rfl hε₀_pos hε₀_le_small hCe_bd hn_mδ' hp0 hp_lt⟩
  · -- **Part (b): "Nothing" regime (`(1 + ε_aon) * p_IT < p < 1`).**
    intro p hp_gt hp_lt1 A
    exact planted_clique_nothing_regime hkn hk2 hpstar_pos hpstar_pow rfl hε₀_pos hε₀_le_small
      hp_gt hp_lt1 A

/-- **Explicit `[GMZ23-E1]` Eq. `(9.18)` Summation-Index Gap Witness (`δ = 1/6, δ' = 1/18, k = 18`):**
Certifies that `δ' = δ / 3` satisfies GMZ23 Eq. `(9.15)` `(1 - δ)(1 - δ'/3) < 1 - 2δ'`, yet
`⌊(1 - δ') * 18⌋ = 17` while `⌊(1 - δ) * 18⌋ = 15`, so `ℓ = 16` lies strictly between
`⌊(1 - δ) k⌋` and `⌊(1 - δ') k⌋` — proving why GMZ23 Eq. `(9.18)` must start at `M + 1`
(`δ'`, not `δ`). -/
theorem gmz23_eq9_18_delta_gap_witness :
    let δ : ℝ := 1 / 6
    let δ' : ℝ := δ / 3
    (1 - δ) * (1 - δ' / 3) < 1 - 2 * δ' ∧
    Nat.floor ((1 - δ) * (18 : ℝ)) = 15 ∧
    Nat.floor ((1 - δ') * (18 : ℝ)) = 17 := by
  intro δ δ'
  refine ⟨by dsimp only [δ, δ']; norm_num, ?_, ?_⟩
  · have heq : (1 - δ) * (18 : ℝ) = (15 : ℕ) := by dsimp only [δ]; norm_num
    rw [heq, Nat.floor_natCast]
  · have heq : (1 - δ') * (18 : ℝ) = (17 : ℕ) := by dsimp only [δ, δ']; norm_num
    rw [heq, Nat.floor_natCast]

/-! ## Section 4: Dense Planted `k`-Clique `AC⁰` Lower Bound (GMZ23 Theorem 4.7) -/

/-- Helper for Theorem 4.7: converts Theorem 4.5's dichotomy on `(Q₀, N = C(n, 2))` into
Theorem 4.7's explicit depth/size dichotomy on `(k, n)`. -/
private theorem planted_clique_dichotomy_step {n k N d s : ℕ} {η Q₀ : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hN_ge_n : (n : ℝ) ≤ (N : ℝ)) (hN_le_n2 : (N : ℝ) ≤ (n : ℝ) ^ 2)
    (hη0 : 0 < η) (hη_lt : η < 1 / 4)
    (hk_ge_4032 : (4032 : ℝ) ≤ (k : ℝ))
    (hlogn_ge : 360000 ≤ Real.logb 2 (n : ℝ))
    (hlln_raw : (2 : ℝ) ^ (2 / η) ≤ Real.logb 2 (n : ℝ))
    (hk_lo_M : (Real.logb 2 (n : ℝ)) ^ (48 / η) ≤ (k : ℝ))
    (hQ₀_ge_k : (k : ℝ) / 672 ≤ Q₀)
    (hdich : Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 6 ≤ (d : ℝ) ∨
      (1 / 12 : ℝ) * Real.exp ((Real.log 2 / 28800) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ)) :
    (1 / 2 - η) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ) ∨
    (1 / 12 : ℝ) *
      Real.exp ((Real.log 2 / 19353600) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ) := by
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith only [hlogn_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge_4032]
  have hlogN_ge : 360000 ≤ Real.logb 2 (N : ℝ) :=
    hlogn_ge.trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hN_ge_n)
  rcases hdich with hd_case | hs_case
  · left
    have hlln_ge : 2 / η ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      (Real.le_logb_iff_rpow_le (by norm_num) hlogn_pos).mpr hlln_raw
    have hlln_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have : 0 < 2 / η := by positivity
      linarith only [this, hlln_ge]
    have hlogN_le : Real.logb 2 (N : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hN_pos hN_le_n2
      rw [Real.logb_pow] at h1; push_cast at h1; exact h1
    have hllN_pos : 0 < Real.logb 2 (Real.logb 2 (N : ℝ)) :=
      Real.logb_pos (by norm_num) (by linarith only [hlogN_ge])
    have hllN_mul : Real.logb 2 (Real.logb 2 (N : ℝ)) ≤
        (1 + η / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by linarith only [hlogN_ge]) hlogN_le
      rw [Real.logb_mul (by norm_num) hlogn_pos.ne', Real.logb_self_eq_one (by norm_num)] at h1
      have h2 : (1 : ℝ) ≤ (η / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hlln_ge (by positivity : 0 ≤ η / 2)
        have heq : (η / 2) * (2 / η) = 1 := by field_simp [hη0.ne']
        linarith only [hmul, heq]
      linarith only [h1, h2]
    have hlogk_ge : (48 / η) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (k : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Real.rpow_pos_of_pos hlogn_pos (48 / η)) hk_lo_M
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hlogn_pos] at h1
    have hlogk_pos : 0 < Real.logb 2 (k : ℝ) := by
      have : 0 < (48 / η) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by positivity
      linarith only [this, hlogk_ge]
    have hlogQ_ge : Real.logb 2 (k : ℝ) - 10 ≤ Real.logb 2 Q₀ := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hQ₀_ge_k
      rw [Real.logb_div hk_pos.ne' (by norm_num)] at h1
      have hlog672 : Real.logb 2 672 ≤ 10 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      linarith only [h1, hlog672]
    have hlogQ_frac : (1 - η / 4) * Real.logb 2 (k : ℝ) ≤ Real.logb 2 Q₀ := by
      have h10 : 10 ≤ (η / 4) * Real.logb 2 (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogk_ge (by positivity : 0 ≤ η / 4)
        have heq : (η / 4) * ((48 / η) * Real.logb 2 (Real.logb 2 (n : ℝ))) =
            12 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by field_simp [hη0.ne']; ring
        rw [heq] at hmul
        have hlln_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
          have : 8 ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith only [hη_lt]
          linarith only [this, hlln_ge]
        linarith only [hmul, hlln_ge1]
      linarith only [hlogQ_ge, h10]
    have h6_le : 6 ≤ (η / 8) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      have hratio : 48 / η ≤ Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        (le_div_iff₀ hlln_pos).mpr hlogk_ge
      have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ η / 8)
      have heq : (η / 8) * (48 / η) = 6 := by field_simp [hη0.ne']; ring
      linarith only [hmul, heq]
    have hmain_frac :
        (1 / 2 - 7 * η / 8) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
          Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) := by
      have hcoef : (1 / 2 - 7 * η / 8) * (2 * (1 + η / 2)) ≤ 1 - η / 4 := by
        nlinarith only [hη0, hη_lt]
      rw [le_div_iff₀ (by positivity)]
      calc
        (1 / 2 - 7 * η / 8) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) *
            (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))
            ≤ (1 / 2 - 7 * η / 8) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) *
                (2 * ((1 + η / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (by linarith only [hllN_mul]) ?_
              have h1 : 0 ≤ 1 / 2 - 7 * η / 8 := by linarith only [hη_lt]
              positivity
        _ = ((1 / 2 - 7 * η / 8) * (2 * (1 + η / 2))) * Real.logb 2 (k : ℝ) := by
              field_simp [hlln_pos.ne']
        _ ≤ (1 - η / 4) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef hlogk_pos.le
        _ ≤ Real.logb 2 Q₀ := hlogQ_frac
    linarith only [hd_case, hmain_frac, h6_le]
  · right
    have hd6_pos : (0 : ℝ) < ((d + 6 : ℕ) : ℝ) := by positivity
    have hpow : (1 / 672 : ℝ) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) ≤
        Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹) := by
      have h1 : ((k : ℝ) / 672) ^ (((d + 6 : ℕ) : ℝ)⁻¹) ≤ Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hQ₀_ge_k (inv_nonneg.mpr hd6_pos.le)
      have h2 : (1 / 672 : ℝ) ≤ (1 / 672 : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) := by
        have hle1 : (((d + 6 : ℕ) : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d + 6))
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 672)
          (by norm_num : (1 / 672 : ℝ) ≤ 1) hle1
      have h3 : ((k : ℝ) / 672) ^ (((d + 6 : ℕ) : ℝ)⁻¹) =
          (1 / 672 : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) := by
        rw [show (k : ℝ) / 672 = (1 / 672 : ℝ) * (k : ℝ) by ring,
          Real.mul_rpow (by norm_num) hk_pos.le]
      calc
        (1 / 672 : ℝ) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹)
            ≤ (1 / 672 : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hk_pos _).le
        _ = ((k : ℝ) / 672) ^ (((d + 6 : ℕ) : ℝ)⁻¹) := h3.symm
        _ ≤ Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹) := h1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_mon :
        Real.exp ((Real.log 2 / 19353600) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤
          Real.exp ((Real.log 2 / 28800) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hpow
        (div_nonneg hlog2_pos.le (by norm_num : (0 : ℝ) ≤ 28800))
      linarith only [hmul]
    linarith only [hexp_mon, hs_case]

/-- **GMZ23 Theorem 4.7 (Super-Logarithmic Planted `k`-Clique `AC⁰` Lower Bound):**
For any `0 < δ < 1 / 3` and arbitrarily small `0 < η < 1 / 4`, there exist an explicit
polylogarithmic threshold exponent `M ≥ 1` and `N₀ : ℕ` such that for all `n ≥ N₀`, all `k`
satisfying `(Real.logb 2 n)^M ≤ k ≤ n^{1/3 - δ}`, and every well-formed multi-output
`MultiDeMorganAC0 (n.choose 2) (n.choose 2)` circuit `C` of depth `≤ d` and size `≤ s` (`1 ≤ s`)
solving the planted `k`-clique problem (`SolvesHiddenSubset (plantedCliquePrior n k _ _) p_IT`):
1. **Depth lower bound (Eq. (4.7)):**
   `(1 / 2 - η) * (Real.logb 2 k / Real.logb 2 (Real.logb 2 n)) ≤ d`, OR
2. **Size lower bound (Eq. (4.8)):**
   `(1 / 12 : ℝ) * Real.exp ((Real.log 2 / 19353600) * (k : ℝ) ^ ((d + 6 : ℝ)⁻¹)) ≤ s`. -/
theorem gmz23_planted_clique_ac0_lb {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 3)
    (hη0 : 0 < η) (hη_lt : η < 1 / 4) :
    ∃ (M : ℝ) (N₀ : ℕ), 1 ≤ M ∧ 16 ≤ N₀ ∧
      ∀ (n k d s : ℕ), N₀ ≤ n →
        (Real.logb 2 (n : ℝ)) ^ M ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ) → 1 ≤ s →
        ∃ (hkn : k ≤ n) (hk2 : 2 ≤ k) (p_IT : ℝ),
          0 < p_IT ∧ p_IT < 1 ∧
          ExhibitsAoN (plantedCliquePrior n k hkn hk2) p_IT (42 / ((k.choose 2 : ℕ) : ℝ)) ∧
          ∀ (C : MultiDeMorganAC0 (n.choose 2) (n.choose 2)),
            C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
            SolvesHiddenSubset (plantedCliquePrior n k hkn hk2) p_IT C.eval →
            (1 / 2 - η) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ) ∨
            (1 / 12 : ℝ) *
              Real.exp ((Real.log 2 / 19353600) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ) := by
  obtain ⟨N₁, hN₁16, hlem81⟩ := gmz23_lemma8_1_planted_clique_aon hδ0 hδ_lt
  let M : ℝ := max 2 (48 / η)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_ge1 : 1 ≤ M := by linarith
  -- Choose `N₀` so `log₂ n ≥ max 360000 (2 ^ (2 / η))` and `log₂ n ≥ 4032`.
  let L_thr : ℝ := max 360000 ((2 : ℝ) ^ (2 / η))
  let B_log : ℕ := Nat.ceil ((2 : ℝ) ^ L_thr) + 1
  let N₀ : ℕ := max N₁ B_log
  refine ⟨M, N₀, hM_ge1, hN₁16.trans (le_max_left _ _), fun n k d s hn hk_lo hk_hi hs => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := hN₁16.trans hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hBlog : (B_log : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ B_log).trans hn
  have hlogn_ge_Lthr : L_thr ≤ Real.logb 2 (n : ℝ) := by
    have h1 : (2 : ℝ) ^ L_thr ≤ (n : ℝ) := by
      have := Nat.le_ceil ((2 : ℝ) ^ L_thr)
      dsimp only [B_log] at hBlog; push_cast at hBlog; linarith
    exact (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr h1
  have hlogn_ge : 360000 ≤ Real.logb 2 (n : ℝ) := (le_max_left _ _).trans hlogn_ge_Lthr
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln_le_log2 : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
    nlinarith
  have hln_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.logb] at hlogn_ge
    have hmul := (le_div_iff₀ (Real.log_pos (by norm_num))).mp hlogn_ge
    nlinarith
  -- Deduce `32 * Real.log n ≤ k` and `k ≥ 4032` from `k ≥ (log₂ n)^M ≥ (log₂ n)^2`.
  have hk_ge_sq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ (k : ℝ) := by
    have h1 : (Real.logb 2 (n : ℝ)) ^ (2 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ M :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hM_ge2
    rw [Real.rpow_two] at h1
    exact h1.trans hk_lo
  have hk_ge_32ln : 32 * Real.log (n : ℝ) ≤ (k : ℝ) := by
    nlinarith only [hk_ge_sq, hlogn_ge, hln_le_log2]
  have hk_ge_4032 : (4032 : ℝ) ≤ (k : ℝ) := by nlinarith only [hk_ge_sq, hlogn_ge]
  -- Invoke Lemma 8.1 (`gmz23_lemma8_1_planted_clique_aon`).
  obtain ⟨hkn, hk2, hpIT_pos, hpIT_lt1, h1mp_lo, h1mp_hi, hεaon_le, haon⟩ :=
    hlem81 n k hn1 hk_ge_32ln hk_hi
  let p_star : ℝ := ((n.choose k : ℝ)) ^ (-(((k.choose 2 : ℕ) : ℝ)⁻¹))
  let ε₀ : ℝ := 14 / ((k.choose 2 : ℕ) : ℝ)
  let p_IT : ℝ := (1 - ε₀) * p_star
  let ε_aon : ℝ := 42 / ((k.choose 2 : ℕ) : ℝ)
  have hε_eq : 3 * ε₀ = ε_aon := by dsimp only [ε₀, ε_aon]; ring
  rw [hε_eq] at hεaon_le haon
  refine ⟨hkn, hk2, p_IT, hpIT_pos, hpIT_lt1, haon, fun C hwf hdep hlen hsolve => ?_⟩
  -- Check all hypotheses of Theorem 4.5 (`gmz23_hidden_subset_aon_ac0_lb`) with `K = 2`.
  let N : ℕ := n.choose 2
  have hN_ge_n : (n : ℝ) ≤ (N : ℝ) := by
    have h1 : 2 * N = n * (n - 1) := by
      dsimp only [N]; rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h2R : 2 * (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by rw [← hsub]; exact_mod_cast h1
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith only [h2R, hn16R]
  have hN_le_n2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : N ≤ n * n := by
      dsimp only [N]; rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have : (N : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
    linarith [sq (n : ℝ)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hn_pos hN_ge_n
  have hlogN_ge : 120000 * ((2 : ℝ) + 1) ≤ Real.logb 2 (N : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hN_ge_n
    linarith only [hlogn_ge, h1]
  have hck2_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  have hε_pos : 0 < ε_aon := div_pos (by norm_num) hck2_pos
  have hε_le12 : ε_aon ≤ 1 / 12 := by
    have h1 : 168 / (k : ℝ) ^ 2 ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hk_ge_4032]
    exact hεaon_le.trans h1
  have hε_sym : ε_aon * p_IT ≤ (1 - p_IT) / 12 := by
    have h1 : ε_aon * p_IT ≤ 168 / (k : ℝ) ^ 2 := by
      have : ε_aon * p_IT ≤ ε_aon * 1 := mul_le_mul_of_nonneg_left hpIT_lt1.le hε_pos.le
      linarith only [this, hεaon_le]
    have h2 : 168 / (k : ℝ) ^ 2 ≤ Real.log (n : ℝ) / (24 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1 : (4032 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge_4032]
      have hm2 : (k : ℝ) ^ 2 * 1 ≤ (k : ℝ) ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hln_ge1 (sq_nonneg _)
      linarith only [hm1, hm2]
    have h3 : Real.log (n : ℝ) / (24 * (k : ℝ)) ≤ (1 - p_IT) / 12 := by
      have heq : Real.log (n : ℝ) / (24 * (k : ℝ)) = (Real.log (n : ℝ) / (2 * (k : ℝ))) / 12 := by ring
      rw [heq]; linarith only [h1mp_lo]
    exact h1.trans (h2.trans h3)
  let β := min p_IT (1 - p_IT)
  have hβ_eq : β = 1 - p_IT := min_eq_right (by linarith only [h1mp_hi])
  have hβ_pos : 0 < β := by rw [hβ_eq]; linarith only [hpIT_lt1]
  have hβ_poly : (N : ℝ) ^ (-(2 : ℝ)) ≤ β := by
    rw [hβ_eq, Real.rpow_neg hN_pos.le, Real.rpow_two]
    have h1 : 2 * (k : ℝ) / Real.log (n : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have h2k_le : 2 * (k : ℝ) / Real.log (n : ℝ) ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hln_ge1])]; nlinarith only [hk_le_n, hln_ge1, hn_pos]
      have h2n_le : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        nlinarith only [hn16R]
      exact h2k_le.trans (h2n_le.trans (pow_le_pow_left₀ hn_pos.le hN_ge_n 2))
    have hinv := inv_anti₀ (by positivity) h1
    rw [inv_div] at hinv
    exact hinv.trans h1mp_lo
  -- Bound `log₂(1 / β) ≤ 2 * Real.log n` and deduce `Q₀ ≥ k / 672 ≥ 5`!
  have hlogβ_le : Real.logb 2 (1 / β) ≤ 2 * Real.log (n : ℝ) := by
    have hinv_le : 1 / β ≤ (n : ℝ) := by
      rw [hβ_eq, div_le_iff₀ (by linarith only [hpIT_lt1])]
      have h1 : 2 * (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
        have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have hln2 : 2 ≤ Real.log (n : ℝ) := by
          rw [Real.logb] at hlogn_ge
          have hmul := (le_div_iff₀ (Real.log_pos (by norm_num))).mp hlogn_ge
          nlinarith only [hmul, hlog2_lo]
        nlinarith only [hknR, hln2, hn_pos]
      have h2 : (1 : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) / (2 * (k : ℝ))) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith only [h1]
      exact h2.trans (mul_le_mul_of_nonneg_left h1mp_lo hn_pos.le)
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hinv_le
    rw [Real.logb] at h1
    have h2 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith only [hlog2_lo, hln_ge1]
    exact h1.trans h2
  have hlogβ_pos : 0 < Real.logb 2 (1 / β) := by
    have hβ_half : β ≤ 1 / 2 := by rw [hβ_eq]; exact h1mp_hi
    have h1 : (2 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ_pos]; linarith only [hβ_half]
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rw [Real.logb_self_eq_one (by norm_num)] at h2
    linarith only [h2]
  let Q₀ := (1 - p_IT) / (ε_aon * Real.logb 2 (1 / β))
  have hQ₀_ge_k : (k : ℝ) / 672 ≤ Q₀ := by
    dsimp only [Q₀]
    have hden : ε_aon * Real.logb 2 (1 / β) ≤ (168 / (k : ℝ) ^ 2) * (2 * Real.log (n : ℝ)) :=
      mul_le_mul hεaon_le hlogβ_le hlogβ_pos.le (by positivity)
    have hstep := div_le_div₀ (by linarith only [hpIT_lt1]) h1mp_lo (mul_pos hε_pos hlogβ_pos) hden
    have hrew : (Real.log (n : ℝ) / (2 * (k : ℝ))) /
        ((168 / (k : ℝ) ^ 2) * (2 * Real.log (n : ℝ))) = (k : ℝ) / 672 := by
      field_simp [(show (0 : ℝ) < Real.log (n : ℝ) by linarith only [hln_ge1]).ne',
        (show (0 : ℝ) < (k : ℝ) by linarith only [hk_ge_4032]).ne']
      ring
    rwa [hrew] at hstep
  have hQ₀_ge5 : 5 ≤ Q₀ := by linarith only [hk_ge_4032, hQ₀_ge_k]
  -- Apply Theorem 4.5 (`gmz23_hidden_subset_aon_ac0_lb`) and transfer dichotomy.
  have hdich := gmz23_hidden_subset_aon_ac0_lb hs (plantedCliquePrior n k hkn hk2) hpIT_pos hpIT_lt1
      hε_pos hε_le12 hε_sym (by norm_num : (1 : ℝ) ≤ 2) hlogN_ge hβ_poly hQ₀_ge5 haon
      C hwf hdep hlen hsolve
  have hlln_raw : (2 : ℝ) ^ (2 / η) ≤ Real.logb 2 (n : ℝ) := (le_max_right _ _).trans hlogn_ge_Lthr
  have hk_lo_M : (Real.logb 2 (n : ℝ)) ^ (48 / η) ≤ (k : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogn_ge]) (le_max_right 2 (48 / η))).trans hk_lo
  exact planted_clique_dichotomy_step hn_pos hN_pos hN_ge_n hN_le_n2 hη0 hη_lt hk_ge_4032
    hlogn_ge hlln_raw hk_lo_M hQ₀_ge_k hdich

end PNP.GMZ23PlantedCliqueAndAoNTheorem
