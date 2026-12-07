/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import PNP.Boppana97DNFInfluenceBoundCore

/-!
# Boppana's Average Sensitivity Theorem for Bounded-Depth `AC⁰` Circuits (1997)

This module proves the main theorem of Ravi B. Boppana, *The average sensitivity of bounded-depth
circuits*, Information Processing Letters 63(5):257–261 (1997),
`doi:10.1016/s0020-0190(97)00131-2`, together with its flagship `PARITY`, `MAJORITY`, and Fourier
`L₂`-tail corollaries and matching upper-bound sharpness witnesses.

## Main Results

1. **Boppana's `n`-Independent Depth-`d` `AC⁰` Average Sensitivity Theorem (`Section 1`):**
   - Defines top-DAGs `TopAC0` over width-`w` depth-2 leaves and general De Morgan `AC⁰` circuits
     `DeMorganAC0` (unbounded fan-in `AND`/`OR` DAGs with literals and constants at leaves).
   - Combines `hastad_switching_lemma_rp`, `dtreeToDNF`/`dtreeToCNF`, the exact random-restriction
     identity `𝔼_{ρ ~ R_p}[avgSens(f|_ρ)] = p * avgSens f`, `R_{1/2}` bottom-fan-in trimming, and
     self-bootstrapping supremum induction to prove `boppana97_ac0_avgSens_bound`: every depth-`d`
     (`2 ≤ d`), size-`s` (`2 ≤ s`) `DeMorganAC0` circuit satisfies
     `avgSens C.eval ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1)` with **zero dependence on `n`**.
2. **Flagship Corollaries (`Section 2`):**
   - `boppana97_parity_ac0_size_lb`: `avgSens parityVec = n` forces `s ≥ 2^{Ω(n^{1/(d-1)})}`.
   - `boppana97_majority_ac0_size_lb`: `avgSens majVec ≥ √n / 2` forces `s ≥ 2^{Ω(n^{1/(2(d-1))})}`.
   - `boppana97_fourier_tail_corollary`: `W^{> k}[C] ≤ (896 * (Real.logb 2 s + 1))^{d-1} / k`.
3. **Matching Upper-Bound Sharpness Witnesses (`Section 3`):**
   - `andAll` (`avgSens = w * 2^{-(w-1)}`) and `tribesDNF`/`tribesFn` (width-`w` disjoint-term DNF
     of size `s = 2^w` with `avgSens ≥ (2/3) * log₂ s`).
   - `parityAC0Circuit`: explicit depth-`d` `DeMorganAC0` circuit for `PARITY` on `n = b^{d-1}`
     variables with `size ≤ 3 * b^{d-2} * 2^b + 1`, matching Boppana's `(log s)^{d-1}` exponent
     tightly for every depth `d ≥ 2`.
-/

set_option autoImplicit false

namespace PNP.Boppana97AC0AvgSensTheorem

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore


/-! ## Section 1: General De Morgan `AC⁰` Circuits and Boppana's Main Theorem -/

/-- Unbounded fan-in De Morgan gate operations (literals and constants at leaves, `AND`/`OR`
internally). -/
inductive DMGate (n : ℕ) : Type
  | lit (l : Lit n) : DMGate n
  | const (b : Bool) : DMGate n
  | andGate (cs : List ℕ) : DMGate n
  | orGate (cs : List ℕ) : DMGate n
  deriving DecidableEq, Repr

/-- General bounded-depth De Morgan `AC⁰` circuit (DAG of unbounded-fan-in `AND`/`OR` gates). -/
structure DeMorganAC0 (n : ℕ) : Type where
  -- Topologically ordered gate list.
  gates : List (DMGate n)
  -- Index of the output gate.
  output : ℕ
  deriving DecidableEq, Repr

/-- Evaluate one `DMGate` given input `x` and previously computed wire values `prev`. -/
def DMGate.eval {n : ℕ} (x : Fin n → Bool) (prev : List Bool) : DMGate n → Bool
  | .lit l => l.eval x
  | .const b => b
  | .andGate cs => cs.all (fun i => prev.getD i false)
  | .orGate cs => cs.any (fun i => prev.getD i false)

/-- Evaluate a list of `DMGate`s sequentially. -/
def dmEvalGates {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n)) (prev : List Bool) :
    List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluate a `DeMorganAC0 n` circuit on assignment `x`. -/
def DeMorganAC0.eval {n : ℕ} (C : DeMorganAC0 n) (x : Fin n → Bool) : Bool :=
  (dmEvalGates x C.gates []).getD C.output false

/-- Acyclicity check for a single `DMGate` at position `pos`. -/
def DMGate.valid {n : ℕ} (pos : ℕ) : DMGate n → Bool
  | .lit _ | .const _ => true
  | .andGate cs | .orGate cs => cs.all (fun i => decide (i < pos))

/-- Well-formedness of a `DeMorganAC0 n`. -/
def DeMorganAC0.WellFormed {n : ℕ} (C : DeMorganAC0 n) : Prop :=
  C.output < C.gates.length ∧
    ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- Depth of one `DMGate` given prior depths `ds` (`lit`/`const` have depth `0`). -/
def dmGateDepth {n : ℕ} (ds : List ℕ) : DMGate n → ℕ
  | .lit _ | .const _ => 0
  | .andGate cs | .orGate cs => 1 + cs.foldl (fun acc i => max acc (ds.getD i 0)) 0

/-- Per-gate depth list of `gs`. -/
def dmDepths {n : ℕ} (gs : List (DMGate n)) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) []

/-- Overall depth of a `DeMorganAC0 n`. -/
def DeMorganAC0.depth {n : ℕ} (C : DeMorganAC0 n) : ℕ :=
  (dmDepths C.gates).foldl max 0

/-- Restrict a `DeMorganAC0 n` by partial restriction `ρ`. -/
def DeMorganAC0.restrict {n : ℕ} (ρ : Restriction n) (C : DeMorganAC0 n) : DeMorganAC0 n where
  gates := C.gates.map (fun g => match g with
    | .lit l => match ρ l.var with
        | none => .lit l
        | some b => .const (if l.pos then b else !b)
    | .const b => .const b
    | .andGate cs => .andGate cs
    | .orGate cs => .orGate cs)
  output := C.output

/-- Length of `dmEvalGates`. -/
private theorem dmEvalGates_length {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    (prev : List Bool) : (dmEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [dmEvalGates]
  | cons g gs ih =>
      simp only [dmEvalGates, List.foldl_cons] at ih ⊢
      rw [ih]; simp; omega

/-- Prefix stability of `dmEvalGates`. -/
private theorem dmEvalGates_getD_prev {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    (prev : List Bool) {i : ℕ} (hi : i < prev.length) :
    (dmEvalGates x gs prev).getD i false = prev.getD i false := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [dmEvalGates, List.foldl_cons] at ih ⊢
      have h1 : i < (prev ++ [g.eval x prev]).length := by simp; omega
      rw [ih (prev ++ [g.eval x prev]) h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Wire-by-wire evaluation of `dmEvalGates`. -/
private theorem dmEvalGates_getD_eq {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    {k : ℕ} (hk : k < gs.length) :
    (dmEvalGates x gs []).getD k false =
      (gs[k]'hk).eval x (dmEvalGates x (gs.take k) []) := by
  have htake : gs = gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1) := by
    rw [List.append_assoc]
    have h1 : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    rw [← List.append_assoc, ← h1, List.take_append_drop]
  have hlen : (dmEvalGates x (gs.take k) []).length = k := by
    rw [dmEvalGates_length, List.length_nil, zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hk)]
  have hlt : k < (dmEvalGates x (gs.take k) [] ++
      [(gs[k]'hk).eval x (dmEvalGates x (gs.take k) [])]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  calc
    (dmEvalGates x gs []).getD k false
        = (dmEvalGates x (gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1)) []).getD k false := by
            rw [← htake]
    _ = (dmEvalGates x (gs.drop (k + 1))
          (dmEvalGates x (gs.take k) [] ++
            [(gs[k]'hk).eval x (dmEvalGates x (gs.take k) [])])).getD k false := by
          unfold dmEvalGates
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    _ = (dmEvalGates x (gs.take k) [] ++
          [(gs[k]'hk).eval x (dmEvalGates x (gs.take k) [])]).getD k false :=
          dmEvalGates_getD_prev x (gs.drop (k + 1)) _ hlt
    _ = (gs[k]'hk).eval x (dmEvalGates x (gs.take k) []) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]

/-- Prefix lookup agreement for `dmEvalGates`. -/
private theorem dmEvalGates_take_getD {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    {k i : ℕ} (hik : i < k) (hk : k ≤ gs.length) :
    (dmEvalGates x (gs.take k) []).getD i false = (dmEvalGates x gs []).getD i false := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (dmEvalGates x (gs.take k) []).length = k := by
    rw [dmEvalGates_length, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hk]
  have hfold : dmEvalGates x gs [] =
      dmEvalGates x (gs.drop k) (dmEvalGates x (gs.take k) []) := by
    conv_lhs => rw [hsplit]
    unfold dmEvalGates; exact List.foldl_append
  rw [hfold]
  exact (dmEvalGates_getD_prev x (gs.drop k) (dmEvalGates x (gs.take k) []) (by omega)).symm

/-- Length of `dmDepths`. -/
private theorem dmDepths_foldl_length {n : ℕ} (gs : List (DMGate n)) (ds : List ℕ) :
    (gs.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

private theorem dmDepths_length {n : ℕ} (gs : List (DMGate n)) : (dmDepths gs).length = gs.length := by
  unfold dmDepths
  simpa using dmDepths_foldl_length gs []

private theorem dmDepths_foldl_getD_prev {n : ℕ} (gs : List (DMGate n)) (ds : List ℕ)
    {i : ℕ} (hi : i < ds.length) :
    (gs.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have h1 : i < (ds ++ [dmGateDepth ds g]).length := by simp; omega
      rw [ih (ds ++ [dmGateDepth ds g]) h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem dmDepths_getD_eq {n : ℕ} (gs : List (DMGate n)) {k : ℕ} (hk : k < gs.length) :
    (dmDepths gs).getD k 0 = dmGateDepth (dmDepths (gs.take k)) (gs[k]'hk) := by
  have htake : gs = gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1) := by
    rw [List.append_assoc]
    have h1 : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    rw [← List.append_assoc, ← h1, List.take_append_drop]
  have hlen : (dmDepths (gs.take k)).length = k := by
    rw [dmDepths_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hlt : k < (dmDepths (gs.take k) ++
      [dmGateDepth (dmDepths (gs.take k)) (gs[k]'hk)]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  calc
    (dmDepths gs).getD k 0
        = (dmDepths (gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1))).getD k 0 := by rw [← htake]
    _ = ((gs.drop (k + 1)).foldl (fun acc g => acc ++ [dmGateDepth acc g])
          (dmDepths (gs.take k) ++ [dmGateDepth (dmDepths (gs.take k)) (gs[k]'hk)])).getD k 0 := by
          unfold dmDepths
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    _ = (dmDepths (gs.take k) ++ [dmGateDepth (dmDepths (gs.take k)) (gs[k]'hk)]).getD k 0 :=
          dmDepths_foldl_getD_prev (gs.drop (k + 1)) _ hlt
    _ = dmGateDepth (dmDepths (gs.take k)) (gs[k]'hk) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]

private theorem dmDepths_take_getD {n : ℕ} (gs : List (DMGate n))
    {k i : ℕ} (hik : i < k) (hk : k ≤ gs.length) :
    (dmDepths (gs.take k)).getD i 0 = (dmDepths gs).getD i 0 := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (dmDepths (gs.take k)).length = k := by
    rw [dmDepths_length, List.length_take, Nat.min_eq_left hk]
  have hfold : dmDepths gs =
      (gs.drop k).foldl (fun acc g => acc ++ [dmGateDepth acc g]) (dmDepths (gs.take k)) := by
    conv_lhs => rw [hsplit]
    unfold dmDepths; exact List.foldl_append
  rw [hfold]
  exact (dmDepths_foldl_getD_prev (gs.drop k) (dmDepths (gs.take k)) (by omega)).symm

/-- `DeMorganAC0.restrict` preserves gate count, well-formedness, depth, and semantics. -/
theorem DeMorganAC0.restrict_spec {n : ℕ} (ρ : Restriction n) (C : DeMorganAC0 n)
    (hwf : C.WellFormed) :
    (C.restrict ρ).gates.length = C.gates.length ∧
    (C.restrict ρ).WellFormed ∧
    (C.restrict ρ).depth = C.depth ∧
    ∀ y : Fin n → Bool, (C.restrict ρ).eval y = C.eval (completeAssign ρ y) := by
  have hlen : (C.restrict ρ).gates.length = C.gates.length := by simp [DeMorganAC0.restrict]
  have hwf' : (C.restrict ρ).WellFormed := by
    refine ⟨by simp [DeMorganAC0.restrict, hwf.1], fun ⟨k, hk⟩ => ?_⟩
    have hk₀ : k < C.gates.length := by omega
    have hv := hwf.2 ⟨k, hk₀⟩
    simp only [DeMorganAC0.restrict, List.getElem_map]
    cases hg : C.gates[k]'hk₀ with
    | lit l => cases hρ : ρ l.var <;> simp [hρ, DMGate.valid]
    | const _ => rfl
    | andGate _ | orGate _ => simp [hg, DMGate.valid] at hv ⊢; exact hv
  have hdep : (C.restrict ρ).depth = C.depth := by
    unfold DeMorganAC0.depth dmDepths DeMorganAC0.restrict
    have hgen : ∀ (gs : List (DMGate n)) (ds : List ℕ),
        (gs.map (fun g => match g with
          | .lit l => match ρ l.var with
              | none => .lit l
              | some b => .const (if l.pos then b else !b)
          | .const b => .const b
          | .andGate cs => .andGate cs
          | .orGate cs => .orGate cs)).foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds =
        gs.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds := by
      intro gs
      induction gs with
      | nil => intro ds; rfl
      | cons g gs ih =>
          intro ds
          simp only [List.map_cons, List.foldl_cons]
          have hd : dmGateDepth ds (match g with
              | .lit l => match ρ l.var with
                  | none => .lit l
                  | some b => .const (if l.pos then b else !b)
              | .const b => .const b
              | .andGate cs => .andGate cs
              | .orGate cs => .orGate cs) = dmGateDepth ds g := by
            cases g with
            | lit l => cases hρ : ρ l.var <;> simp [hρ, dmGateDepth]
            | const _ | andGate _ | orGate _ => rfl
          rw [hd]
          exact ih _
    rw [hgen C.gates []]
  have heval : ∀ y : Fin n → Bool, (C.restrict ρ).eval y = C.eval (completeAssign ρ y) := by
    intro y
    unfold DeMorganAC0.eval DeMorganAC0.restrict
    have hgen : ∀ (gs : List (DMGate n)) (prev : List Bool),
        dmEvalGates y (gs.map (fun g => match g with
          | .lit l => match ρ l.var with
              | none => .lit l
              | some b => .const (if l.pos then b else !b)
          | .const b => .const b
          | .andGate cs => .andGate cs
          | .orGate cs => .orGate cs)) prev =
        dmEvalGates (completeAssign ρ y) gs prev := by
      intro gs
      induction gs with
      | nil => intro prev; rfl
      | cons g gs ih =>
          intro prev
          simp only [List.map_cons, dmEvalGates, List.foldl_cons] at ih ⊢
          have hg : (match g with
              | .lit l => match ρ l.var with
                  | none => DMGate.lit l
                  | some b => .const (if l.pos then b else !b)
              | .const b => .const b
              | .andGate cs => .andGate cs
              | .orGate cs => .orGate cs).eval y prev = g.eval (completeAssign ρ y) prev := by
            cases g with
            | lit l =>
                cases hρ : ρ l.var with
                | none => simp [DMGate.eval, Lit.eval, completeAssign, hρ]
                | some b => simp [DMGate.eval, Lit.eval, completeAssign, hρ]
            | const _ | andGate _ | orGate _ => rfl
          rw [hg]
          exact ih _
    rw [hgen C.gates []]
  exact ⟨hlen, hwf', hdep, heval⟩

/-- Exact survival probability of a non-contradictory term `T` under `R_{1/2}`:
`Pr_{ρ ~ R_{1/2}}[(termIsDead ρ T) = false] = (3 / 4)^|T.vars|`. -/
theorem term_survive_prob_half {n : ℕ} (T : Term n) (hnc : T.isContradictory = false) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => (termIsDead ρ T) = false),
        restrictPMF (1 / 2) ρ = ((3 / 4 : ℝ) ^ T.vars.card) := by
  have hcons : ∀ l ∈ T, (termSatVal T) l.var = l.pos := by
    intro l hl
    have htriv : (termIsDead (fun _ => none) T) = false := by
      unfold termIsDead
      rw [hnc, Bool.false_or]
      apply List.any_eq_false.mpr
      intro l' _; simp [litIsFalsified]
    exact termSatVal_eq_pos htriv hl
  have hiff : ∀ ρ : Restriction n,
      (termIsDead ρ T) = false ↔ ∀ v ∈ T.vars, ρ v ≠ some (!((termSatVal T) v)) := by
    intro ρ
    unfold termIsDead
    rw [hnc, Bool.false_or, List.any_eq_false]
    constructor
    · intro h v hv
      obtain ⟨l, hlT, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have h1 := h l hlT
      rw [hcons l hlT]
      unfold litIsFalsified at h1
      cases hρ : ρ l.var with
      | none => simp
      | some b =>
          simp only [hρ] at h1
          intro heq
          injection heq with hb
          subst hb
          cases l.pos <;> simp at h1
    · intro h l hlT
      have hv : l.var ∈ T.vars := List.mem_toFinset.mpr (List.mem_map_of_mem hlT)
      have h1 := h l.var hv
      rw [hcons l hlT] at h1
      unfold litIsFalsified
      cases hρ : ρ l.var with
      | none => simp
      | some b =>
          cases b <;> cases hp : l.pos <;> simp_all
  rw [Finset.sum_filter]
  have hprod_term : ∀ ρ : Restriction n,
      (if (termIsDead ρ T) = false then restrictPMF (1 / 2) ρ else 0) =
        ∏ i : Fin n,
          (if i ∈ T.vars → ρ i ≠ some (!((termSatVal T) i)) then coordPMF (1 / 2) (ρ i) else 0) := by
    intro ρ
    by_cases hd : (termIsDead ρ T) = false
    · rw [ite_eq_left hd]
      have hall := (hiff ρ).mp hd
      unfold restrictPMF
      apply Finset.prod_congr rfl
      intro i _
      rw [ite_eq_left (fun hi => hall i hi)]
    · rw [ite_eq_right hd]
      have hnot : ¬∀ v ∈ T.vars, ρ v ≠ some (!((termSatVal T) v)) := fun hall => hd ((hiff ρ).mpr hall)
      push Not at hnot
      obtain ⟨i, hi, hρi⟩ := hnot
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ite_eq_right]
      intro h
      exact h hi hρi
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
    if i ∈ T.vars → o ≠ some (!((termSatVal T) i)) then coordPMF (1 / 2) o else 0)]
  have hcoord : ∀ i : Fin n,
      ∑ o : Option Bool,
          (if i ∈ T.vars → o ≠ some (!((termSatVal T) i)) then coordPMF (1 / 2) o else 0) =
        if i ∈ T.vars then (3 / 4 : ℝ) else 1 := by
    intro i
    split_ifs with hi
    · rw [Fintype.sum_option, Fintype.sum_bool]
      cases (termSatVal T) i <;> simp [coordPMF, hi] <;> norm_num
    · have h1 : ∀ o : Option Bool,
          (if i ∈ T.vars → o ≠ some (!((termSatVal T) i)) then coordPMF (1 / 2) o else 0) =
            coordPMF (1 / 2) o := fun o => ite_eq_left (fun h => absurd h hi)
      simp_rw [h1]
      exact sum_coordPMF (1 / 2)
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have : Finset.univ.filter (fun i : Fin n => i ∈ T.vars) = T.vars := by ext i; simp
  rw [this]

/-- Extract the literal list of a depth-`1` gate `g` from `C.gates` (treating `.const` children as
trivial/killing flags). For an `andGate`, returns `none` if already constant `false`, else
`some T` whose evaluation matches `g`; for an `orGate`, returns `none` if already constant `true`,
else `some C_clause` (stored as a `Term` of negated literals so `termIsDead ρ T` captures killing to `true`). -/
def dmExtractHeight1 {n : ℕ} (C : DeMorganAC0 n) (k : ℕ) : Option (Term n) :=
  match C.gates[k]? with
  | some (.andGate cs) =>
      if cs.any (fun i => C.gates[i]? == some (.const false)) then none
      else
        let T : Term n := cs.filterMap (fun i => match C.gates[i]? with
          | some (DMGate.lit l) => some l | _ => none)
        if Term.isContradictory T then none else some T
  | some (.orGate cs) =>
      if cs.any (fun i => C.gates[i]? == some (.const true)) then none
      else
        let T : Term n := cs.filterMap (fun i => match C.gates[i]? with
          | some (DMGate.lit l) => some l.neg | _ => none)
        if Term.isContradictory T then none else some T
  | _ => none

/-- Boolean check for whether restriction `ρ` trims gate `k` of `C` at width `w`. -/
def dmGateIsTrimmed {n : ℕ} (C : DeMorganAC0 n) (w : ℕ) (ρ : Restriction n) (k : ℕ) : Bool :=
  if (dmDepths C.gates).getD k 0 = 1 then
    match dmExtractHeight1 C k with
    | none => true
    | some T => decide (T.vars.card ≤ w) || termIsDead ρ T
  else true

/-- A restriction `ρ` trims all wide bottom gates of `C` to width `≤ w` if every depth-`1` gate
whose extracted non-contradictory literal set has `> w` distinct variables is killed (`termIsDead`)
by `ρ`. -/
def DeMorganAC0.IsTrimmed {n : ℕ} (C : DeMorganAC0 n) (w : ℕ) (ρ : Restriction n) : Prop :=
  (List.finRange C.gates.length).all (fun k => dmGateIsTrimmed C w ρ k.val) = true

/-- Decidability of `DeMorganAC0.IsTrimmed`. -/
instance {n : ℕ} (C : DeMorganAC0 n) (w : ℕ) (ρ : Restriction n) :
    Decidable (C.IsTrimmed w ρ) := by
  unfold DeMorganAC0.IsTrimmed
  infer_instance

/-- Unpack `DeMorganAC0.IsTrimmed` at a specific depth-`1` gate `k`. -/
private theorem DeMorganAC0.IsTrimmed.kill_wide {n w : ℕ} {C : DeMorganAC0 n} {ρ : Restriction n}
    (htrim : C.IsTrimmed w ρ) (k : Fin C.gates.length)
    (hd1 : (dmDepths C.gates).getD k.val 0 = 1) {T : Term n}
    (he : dmExtractHeight1 C k.val = some T) (hgt : w < T.vars.card) :
    termIsDead ρ T = true := by
  have h1 := List.all_eq_true.mp htrim k (List.mem_finRange k)
  simp only [dmGateIsTrimmed, hd1, ↓reduceIte, he, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hle | hdead
  · omega
  · exact hdead

/-- Union bound for `R_{1/2}` trimming: `Pr_{ρ ~ R_{1/2}}[¬C.IsTrimmed w ρ] ≤ s * (3 / 4)^w`. -/
theorem dmAC0_untrimmed_prob_le {n w : ℕ} (C : DeMorganAC0 n) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ¬C.IsTrimmed w ρ),
        restrictPMF (1 / 2) ρ ≤ (C.gates.length : ℝ) * (3 / 4 : ℝ) ^ w := by
  let BadK : Fin C.gates.length → Finset (Restriction n) := fun k =>
    Finset.univ.filter (fun ρ : Restriction n => dmGateIsTrimmed C w ρ k.val = false)
  have hsub :
      Finset.univ.filter (fun ρ : Restriction n => ¬C.IsTrimmed w ρ) ⊆
        Finset.univ.biUnion BadK := by
    intro ρ hρ
    have hnot : ¬(List.finRange C.gates.length).all (fun k => dmGateIsTrimmed C w ρ k.val) = true :=
      (Finset.mem_filter.mp hρ).2
    have hfalse : (List.finRange C.gates.length).all (fun k => dmGateIsTrimmed C w ρ k.val) = false :=
      Bool.eq_false_iff.mpr hnot
    obtain ⟨k, _, hk_not⟩ := List.all_eq_false.mp hfalse
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hk_not⟩⟩
  have hEach : ∀ k : Fin C.gates.length,
      ∑ ρ ∈ BadK k, restrictPMF (1 / 2) ρ ≤ (3 / 4 : ℝ) ^ w := by
    intro k
    by_cases hd1 : (dmDepths C.gates).getD k.val 0 = 1
    · cases he : dmExtractHeight1 C k.val with
      | none =>
          have hempty : BadK k = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro ρ hρ
            have h1 := (Finset.mem_filter.mp hρ).2
            simp only [dmGateIsTrimmed, hd1, ↓reduceIte, he] at h1
            cases h1
          rw [hempty, Finset.sum_empty]; positivity
      | some T =>
          by_cases hgt : w < T.vars.card
          · have hnc : Term.isContradictory T = false := by
              unfold dmExtractHeight1 at he
              cases hgk : C.gates[k.val]? with
              | none => rw [hgk] at he; cases he
              | some g =>
                  cases g with
                  | lit _ | const _ => rw [hgk] at he; cases he
                  | andGate cs =>
                      rw [hgk] at he
                      simp only at he
                      split_ifs at he with h1 h2
                      injection he with hEq
                      rw [← hEq]
                      exact Bool.eq_false_iff.mpr h2
                  | orGate cs =>
                      rw [hgk] at he
                      simp only at he
                      split_ifs at he with h1 h2
                      injection he with hEq
                      rw [← hEq]
                      exact Bool.eq_false_iff.mpr h2
            have hEqSet : BadK k = Finset.univ.filter (fun ρ : Restriction n => termIsDead ρ T = false) := by
              ext ρ
              simp only [BadK, Finset.mem_filter, Finset.mem_univ, true_and, dmGateIsTrimmed,
                hd1, ↓reduceIte, he, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
              exact ⟨fun h => h.2, fun h => ⟨hgt, h⟩⟩
            rw [hEqSet, term_survive_prob_half T hnc]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hgt)
          · have hempty : BadK k = ∅ := by
              apply Finset.eq_empty_of_forall_notMem
              intro ρ hρ
              have h1 := (Finset.mem_filter.mp hρ).2
              have hle : T.vars.card ≤ w := Nat.le_of_not_lt hgt
              simp only [dmGateIsTrimmed, hd1, ↓reduceIte, he, decide_eq_true hle,
                Bool.true_or] at h1
              cases h1
            rw [hempty, Finset.sum_empty]; positivity
    · have hempty : BadK k = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro ρ hρ
        have h1 := (Finset.mem_filter.mp hρ).2
        simp only [dmGateIsTrimmed, hd1, ↓reduceIte] at h1
        cases h1
      rw [hempty, Finset.sum_empty]; positivity
  calc
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ¬C.IsTrimmed w ρ), restrictPMF (1 / 2) ρ
        ≤ ∑ ρ ∈ Finset.univ.biUnion BadK, restrictPMF (1 / 2) ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun ρ _ _ => restrictPMF_nonneg (by norm_num) (by norm_num) ρ)
    _ ≤ ∑ k : Fin C.gates.length, ∑ ρ ∈ BadK k, restrictPMF (1 / 2) ρ :=
          sum_biUnion_le_sum Finset.univ BadK
            (fun ρ => restrictPMF_nonneg (by norm_num) (by norm_num) ρ)
    _ ≤ ∑ _k : Fin C.gates.length, (3 / 4 : ℝ) ^ w := Finset.sum_le_sum (fun k _ => hEach k)
    _ = (C.gates.length : ℝ) * (3 / 4 : ℝ) ^ w := by simp

/-- Deduplicate a list of literals by variable (preserving evaluation on non-contradictory terms)
so that its literal length equals its distinct-variable count `T.vars.card`. -/
def termDedupByVar {n : ℕ} (T : Term n) : Term n :=
  (T.map Lit.var).dedup.map (fun v => ⟨v, (termSatVal T) v⟩)

/-- `termDedupByVar` has length equal to `T.vars.card`. -/
theorem length_termDedupByVar {n : ℕ} (T : Term n) :
    (termDedupByVar T).length = T.vars.card := by
  unfold termDedupByVar Term.vars
  rw [List.length_map, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext v
  simp

/-- For a non-contradictory term `T`, `(termDedupByVar T)` computes the exact same function as `T`. -/
theorem eval_termDedupByVar {n : ℕ} {T : Term n} (hnc : T.isContradictory = false)
    (x : Fin n → Bool) : (termDedupByVar T).eval x = T.eval x := by
  have hsat : ∀ l ∈ T, (termSatVal T) l.var = l.pos := by
    intro l hl
    have htriv : (termIsDead (fun _ => none) T) = false := by
      unfold termIsDead
      rw [hnc, Bool.false_or]
      apply List.any_eq_false.mpr
      intro _ _; simp [litIsFalsified]
    exact termSatVal_eq_pos htriv hl
  apply Bool.eq_iff_iff.mpr
  unfold Term.eval termDedupByVar
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h l hl
    have hmem : Lit.mk l.var ((termSatVal T) l.var) ∈
        (T.map Lit.var).dedup.map (fun v => Lit.mk v ((termSatVal T) v)) :=
      List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem hl))
    have h1 := h _ hmem
    rwa [hsat l hl] at h1
  · intro h l' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨l, hlT, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hv)
    have h1 := h l hlT
    rwa [hsat l hlT]

/-- Convert a depth-`≤ 1` gate of `C` under `ρ` into a canonical DNF (`OR` of width-`≤ w` terms)
and CNF (`AND` of width-`≤ w` clauses). -/
def dmGateToDNF {n : ℕ} (C : DeMorganAC0 n) (ρ : Restriction n) (i : ℕ) : DNF n :=
  match C.gates[i]? with
  | some (.const false) => []
  | some (.const true) => [[]]
  | some (.lit l) =>
      match ρ l.var with
      | none => [[l]]
      | some b => if (if l.pos then b else !b) then [[]] else []
  | some (.andGate _) =>
      match dmExtractHeight1 C i with
      | none => []
      | some T => if (termIsDead ρ T) then [] else [((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)]
  | some (.orGate _) =>
      match dmExtractHeight1 C i with
      | none => [[]]
      | some T =>
          if (termIsDead ρ T) then [[]]
          else (((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)).map (fun l => [l.neg])
  | none => []

/-- Dual conversion of a depth-`≤ 1` gate of `C` under `ρ` into a width-`≤ w` CNF. -/
def dmGateToCNF {n : ℕ} (C : DeMorganAC0 n) (ρ : Restriction n) (i : ℕ) : CNF n :=
  match C.gates[i]? with
  | some (.const false) => [[]]
  | some (.const true) => []
  | some (.lit l) =>
      match ρ l.var with
      | none => [[l]]
      | some b => if (if l.pos then b else !b) then [] else [[]]
  | some (.orGate _) =>
      match dmExtractHeight1 C i with
      | none => []
      | some T =>
          if (termIsDead ρ T) then []
          else [(((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)).map Lit.neg]
  | some (.andGate _) =>
      match dmExtractHeight1 C i with
      | none => [[]]
      | some T =>
          if (termIsDead ρ T) then [[]]
          else (((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)).map (fun l => [l])
  | none => [[]]

/-- Compile a `DeMorganAC0 n` under a trimmed restriction `ρ` into a `TopAC0 n` with `topDepth ≤ C.depth - 2`
and `baseWidthLe w` (valid for `1 ≤ w`). -/
def DeMorganAC0.toTopAC0 {n : ℕ} (C : DeMorganAC0 n) (ρ : Restriction n) : TopAC0 n :=
  let ds := dmDepths C.gates
  let newGates := (C.gates.zipIdx).map fun ⟨g, idx⟩ =>
    if ds.getD idx 0 ≤ 1 then
      .base (.dnf (dmGateToDNF C ρ idx))
    else if ds.getD idx 0 = 2 then
      match g with
      | .orGate cs => .base (.dnf (cs.flatMap (dmGateToDNF C ρ)))
      | .andGate cs => .base (.cnf (cs.flatMap (dmGateToCNF C ρ)))
      | _ => .base (.dnf (dmGateToDNF C ρ idx))
    else
      match g with
      | .andGate cs => .andGate cs
      | .orGate cs => .orGate cs
      | _ => .base (.dnf (dmGateToDNF C ρ idx))
  { gates := newGates, output := C.output }

/-- Helper: semantics of `dmExtractHeight1` for a depth-`1` gate. -/
private theorem dmExtractHeight1_eval {n : ℕ} (C : DeMorganAC0 n) (hwf : C.WellFormed)
    {k : ℕ} (hk : k < C.gates.length) (hd1 : (dmDepths C.gates).getD k 0 = 1) (x : Fin n → Bool) :
    match C.gates[k]'hk with
    | .andGate _ =>
        (dmEvalGates x C.gates []).getD k false =
          match dmExtractHeight1 C k with
          | none => false
          | some T => T.eval x
    | .orGate _ =>
        (dmEvalGates x C.gates []).getD k false =
          match dmExtractHeight1 C k with
          | none => true
          | some T => !(T.eval x)
    | _ => True := by
  have hk_eq := dmDepths_getD_eq C.gates hk
  have hval := hwf.2 ⟨k, hk⟩
  cases hg : C.gates[k]'hk with
  | lit _ | const _ => trivial
  | andGate cs =>
      have hch_lt : ∀ i ∈ cs, i < k := by
        simp only [hg, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hval; exact hval
      have hch_d0 : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 = 0 := by
        rw [hg] at hk_eq; simp only [dmGateDepth] at hk_eq
        have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤ 0 := by
          omega
        intro i hi
        have hi0 := (foldl_max_map_le_iff _ cs 0 0).mp hle |>.2 i hi
        rw [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi0
        omega
      have hch_leaf : ∀ i ∈ cs, ∃ (g0 : DMGate n), C.gates[i]? = some g0 ∧
          ((∃ l, g0 = .lit l) ∨ (∃ b, g0 = .const b)) := by
        intro i hi
        have hi_len : i < C.gates.length := (hch_lt i hi).trans hk
        have hd0 := hch_d0 i hi
        rw [dmDepths_getD_eq C.gates hi_len] at hd0
        cases hgi : C.gates[i]'hi_len with
        | lit l => exact ⟨.lit l, by rw [List.getElem?_eq_getElem hi_len, hgi], Or.inl ⟨l, rfl⟩⟩
        | const b => exact ⟨.const b, by rw [List.getElem?_eq_getElem hi_len, hgi], Or.inr ⟨b, rfl⟩⟩
        | andGate _ => simp [hgi, dmGateDepth] at hd0
        | orGate _ => simp [hgi, dmGateDepth] at hd0
      have hch_eval : ∀ i ∈ cs,
          (dmEvalGates x (C.gates.take k) []).getD i false =
            match C.gates[i]? with
            | some (.lit l) => l.eval x
            | some (.const b) => b
            | _ => false := by
        intro i hi
        have hik : i < k := hch_lt i hi
        have hi_len : i < C.gates.length := hik.trans hk
        rw [dmEvalGates_take_getD x C.gates hik (Nat.le_of_lt hk),
          dmEvalGates_getD_eq x C.gates hi_len, List.getElem?_eq_getElem hi_len]
        obtain ⟨g0, hg0, hcase⟩ := hch_leaf i hi
        rw [List.getElem?_eq_getElem hi_len] at hg0
        injection hg0 with hg0'
        rw [hg0']
        rcases hcase with ⟨l, rfl⟩ | ⟨b, rfl⟩ <;> rfl
      rw [dmEvalGates_getD_eq x C.gates hk, hg]
      simp only [DMGate.eval, dmExtractHeight1, List.getElem?_eq_getElem hk, hg]
      split_ifs with hcf hcontra
      · obtain ⟨i, hics, hci⟩ := List.any_eq_true.mp hcf
        have hci' : C.gates[i]? = some (.const false) := by simpa using hci
        apply List.all_eq_false.mpr
        refine ⟨i, hics, ?_⟩
        rw [hch_eval i hics, hci']; simp
      · have hTfalse := Term.eval_eq_false_of_contradictory hcontra x
        -- If a term built from `cs` is contradictory, `cs.all` must also be `false`.
        have hall_eq : cs.all (fun i => (dmEvalGates x (C.gates.take k) []).getD i false) =
            (cs.filterMap (fun i => match C.gates[i]? with
              | some (DMGate.lit l) => some l | _ => none)).all (Lit.eval x) := by
          apply Bool.eq_iff_iff.mpr
          rw [List.all_eq_true, List.all_eq_true]
          constructor
          · intro h l hl
            obtain ⟨i, hics, hmi⟩ := List.mem_filterMap.mp hl
            have h1 := h i hics
            rw [hch_eval i hics] at h1
            cases hgi : C.gates[i]? with
            | none => simp [hgi] at hmi
            | some g0 =>
                cases g0 with
                | lit l' =>
                    simp only [hgi] at hmi h1
                    injection hmi with hl'; subst hl'; exact h1
                | const _ | andGate _ | orGate _ => simp [hgi] at hmi
          · intro h i hics
            rw [hch_eval i hics]
            obtain ⟨g0, hg0, hcase⟩ := hch_leaf i hics
            rw [hg0]
            rcases hcase with ⟨l, rfl⟩ | ⟨b, rfl⟩
            · exact h l (List.mem_filterMap.mpr ⟨i, hics, by simp [hg0]⟩)
            · cases b
              · have hcf' : cs.any (fun j => C.gates[j]? == some (.const false)) = true :=
                  List.any_eq_true.mpr ⟨i, hics, by simp [hg0]⟩
                exact absurd hcf' hcf
              · rfl
        rw [hall_eq]; exact hTfalse
      · apply Bool.eq_iff_iff.mpr
        unfold Term.eval
        rw [List.all_eq_true, List.all_eq_true]
        constructor
        · intro h l hl
          obtain ⟨i, hics, hmi⟩ := List.mem_filterMap.mp hl
          have h1 := h i hics
          rw [hch_eval i hics] at h1
          cases hgi : C.gates[i]? with
          | none => simp [hgi] at hmi
          | some g0 =>
              cases g0 with
              | lit l' =>
                  simp only [hgi] at hmi h1
                  injection hmi with hl'; subst hl'; exact h1
              | const _ | andGate _ | orGate _ => simp [hgi] at hmi
        · intro h i hics
          rw [hch_eval i hics]
          obtain ⟨g0, hg0, hcase⟩ := hch_leaf i hics
          rw [hg0]
          rcases hcase with ⟨l, rfl⟩ | ⟨b, rfl⟩
          · exact h l (List.mem_filterMap.mpr ⟨i, hics, by simp [hg0]⟩)
          · cases b
            · have hcf' : cs.any (fun j => C.gates[j]? == some (.const false)) = true :=
                List.any_eq_true.mpr ⟨i, hics, by simp [hg0]⟩
              exact absurd hcf' hcf
            · rfl
  | orGate cs =>
      have hch_lt : ∀ i ∈ cs, i < k := by
        simp only [hg, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hval; exact hval
      have hch_d0 : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 = 0 := by
        rw [hg] at hk_eq; simp only [dmGateDepth] at hk_eq
        have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤ 0 := by
          omega
        intro i hi
        have hi0 := (foldl_max_map_le_iff _ cs 0 0).mp hle |>.2 i hi
        rw [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi0
        omega
      have hch_leaf : ∀ i ∈ cs, ∃ (g0 : DMGate n), C.gates[i]? = some g0 ∧
          ((∃ l, g0 = .lit l) ∨ (∃ b, g0 = .const b)) := by
        intro i hi
        have hi_len : i < C.gates.length := (hch_lt i hi).trans hk
        have hd0 := hch_d0 i hi
        rw [dmDepths_getD_eq C.gates hi_len] at hd0
        cases hgi : C.gates[i]'hi_len with
        | lit l => exact ⟨.lit l, by rw [List.getElem?_eq_getElem hi_len, hgi], Or.inl ⟨l, rfl⟩⟩
        | const b => exact ⟨.const b, by rw [List.getElem?_eq_getElem hi_len, hgi], Or.inr ⟨b, rfl⟩⟩
        | andGate _ => simp [hgi, dmGateDepth] at hd0
        | orGate _ => simp [hgi, dmGateDepth] at hd0
      have hch_eval : ∀ i ∈ cs,
          (dmEvalGates x (C.gates.take k) []).getD i false =
            match C.gates[i]? with
            | some (.lit l) => l.eval x
            | some (.const b) => b
            | _ => false := by
        intro i hi
        have hik : i < k := hch_lt i hi
        have hi_len : i < C.gates.length := hik.trans hk
        rw [dmEvalGates_take_getD x C.gates hik (Nat.le_of_lt hk),
          dmEvalGates_getD_eq x C.gates hi_len, List.getElem?_eq_getElem hi_len]
        obtain ⟨g0, hg0, hcase⟩ := hch_leaf i hi
        rw [List.getElem?_eq_getElem hi_len] at hg0
        injection hg0 with hg0'
        rw [hg0']
        rcases hcase with ⟨l, rfl⟩ | ⟨b, rfl⟩ <;> rfl
      rw [dmEvalGates_getD_eq x C.gates hk, hg]
      simp only [DMGate.eval, dmExtractHeight1, List.getElem?_eq_getElem hk, hg]
      split_ifs with hct hcontra
      · obtain ⟨i, hics, hci⟩ := List.any_eq_true.mp hct
        have hci' : C.gates[i]? = some (.const true) := by simpa using hci
        apply List.any_eq_true.mpr
        refine ⟨i, hics, ?_⟩
        rw [hch_eval i hics, hci']
      · have hTfalse := Term.eval_eq_false_of_contradictory hcontra x
        have hany_eq : (!(cs.any (fun i => (dmEvalGates x (C.gates.take k) []).getD i false))) =
            Term.eval x (cs.filterMap (fun i => match C.gates[i]? with
              | some (DMGate.lit l) => some l.neg | _ => none)) := by
          unfold Term.eval
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true]
          constructor
          · intro h l hl
            obtain ⟨i, hics, hmi⟩ := List.mem_filterMap.mp hl
            have h1 := h i hics
            rw [hch_eval i hics] at h1
            cases hgi : C.gates[i]? with
            | none => rw [hgi] at hmi; cases hmi
            | some g0 =>
                cases g0 with
                | lit l' =>
                    rw [hgi] at hmi h1
                    injection hmi with hl'; subst hl'
                    have hfalse : l'.eval x = false := Bool.eq_false_iff.mpr h1
                    simp [Lit.eval_neg, hfalse]
                | const _ | andGate _ | orGate _ => rw [hgi] at hmi; cases hmi
          · intro h i hics
            rw [hch_eval i hics]
            obtain ⟨g0, hg0, hcase⟩ := hch_leaf i hics
            rw [hg0]
            rcases hcase with ⟨l, rfl⟩ | ⟨b, rfl⟩
            · have h1 := h l.neg (List.mem_filterMap.mpr ⟨i, hics, by simp [hg0]⟩)
              simp only [Lit.eval_neg, Bool.not_eq_true'] at h1
              simp [h1]
            · cases b
              · simp
              · have hct' : cs.any (fun j => C.gates[j]? == some (.const true)) = true :=
                  List.any_eq_true.mpr ⟨i, hics, by simp [hg0]⟩
                exact absurd hct' hct
        have hnot : (!(cs.any (fun i => (dmEvalGates x (C.gates.take k) []).getD i false))) = false :=
          hany_eq.trans hTfalse
        cases h : cs.any (fun i => (dmEvalGates x (C.gates.take k) []).getD i false)
        · rw [h] at hnot; cases hnot
        · rfl
      · have hany_eq : (!(cs.any (fun i => (dmEvalGates x (C.gates.take k) []).getD i false))) =
            Term.eval x (cs.filterMap (fun i => match C.gates[i]? with
              | some (DMGate.lit l) => some l.neg | _ => none)) := by
          unfold Term.eval
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true]
          constructor
          · intro h l hl
            obtain ⟨i, hics, hmi⟩ := List.mem_filterMap.mp hl
            have h1 := h i hics
            rw [hch_eval i hics] at h1
            cases hgi : C.gates[i]? with
            | none => rw [hgi] at hmi; cases hmi
            | some g0 =>
                cases g0 with
                | lit l' =>
                    rw [hgi] at hmi h1
                    injection hmi with hl'; subst hl'
                    have hfalse : l'.eval x = false := Bool.eq_false_iff.mpr h1
                    simp [Lit.eval_neg, hfalse]
                | const _ | andGate _ | orGate _ => rw [hgi] at hmi; cases hmi
          · intro h i hics
            rw [hch_eval i hics]
            obtain ⟨g0, hg0, hcase⟩ := hch_leaf i hics
            rw [hg0]
            rcases hcase with ⟨l, rfl⟩ | ⟨b, rfl⟩
            · have h1 := h l.neg (List.mem_filterMap.mpr ⟨i, hics, by simp [hg0]⟩)
              simp only [Lit.eval_neg, Bool.not_eq_true'] at h1
              simp [h1]
            · cases b
              · simp
              · have hct' : cs.any (fun j => C.gates[j]? == some (.const true)) = true :=
                  List.any_eq_true.mpr ⟨i, hics, by simp [hg0]⟩
                exact absurd hct' hct
        dsimp only
        rw [← hany_eq, Bool.not_not]

/-- Evaluation and width properties of `dmGateToDNF` and `dmGateToCNF` on depth-`≤ 1` wires under a
trimmed restriction `ρ`. -/
private theorem dmGateToDNF_CNF_spec {n w : ℕ} (hw : 1 ≤ w) (C : DeMorganAC0 n)
    (hwf : C.WellFormed) (ρ : Restriction n) (htrim : C.IsTrimmed w ρ)
    {k : ℕ} (hk : k < C.gates.length) (hd : (dmDepths C.gates).getD k 0 ≤ 1) :
    (dmGateToDNF C ρ k).hasWidth w ∧
    (dmGateToCNF C ρ k).hasWidth w ∧
    (∀ y : Fin n → Bool, (dmGateToDNF C ρ k).eval y =
      (dmEvalGates (completeAssign ρ y) C.gates []).getD k false) ∧
    (∀ y : Fin n → Bool, (dmGateToCNF C ρ k).eval y =
      (dmEvalGates (completeAssign ρ y) C.gates []).getD k false) := by
  have hnc_of_some : ∀ T, dmExtractHeight1 C k = some T → T.isContradictory = false := by
    intro T he
    unfold dmExtractHeight1 at he
    rw [List.getElem?_eq_getElem hk] at he
    cases hg : C.gates[k]'hk with
    | lit _ | const _ => simp [hg] at he
    | andGate cs =>
        simp only [hg] at he
        split_ifs at he with h1 h2
        injection he with hEq
        rw [← hEq]
        exact Bool.eq_false_iff.mpr h2
    | orGate cs =>
        simp only [hg] at he
        split_ifs at he with h1 h2
        injection he with hEq
        rw [← hEq]
        exact Bool.eq_false_iff.mpr h2
  have hdedup_eval : ∀ T : Term n, T.isContradictory = false → (termIsDead ρ T) = false →
      ∀ y : Fin n → Bool,
        Term.eval y (((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)) =
          Term.eval (completeAssign ρ y) T := by
    intro T hnc hnd y
    have hnf : ((termDedupByVar T)).any (litIsFalsified ρ) = false := by
      have hnd_orig : T.any (litIsFalsified ρ) = false := (Bool.or_eq_false_iff.mp hnd).2
      apply List.any_eq_false.mpr
      intro l hl
      unfold termDedupByVar at hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hv)
      have hsat := termSatVal_eq_pos hnd hl0
      have h1 := List.any_eq_false.mp hnd_orig l0 hl0
      unfold litIsFalsified at h1 ⊢
      rwa [hsat]
    have hres := term_eval_restrict ρ (termDedupByVar T) y
    unfold termRestrict at hres
    rw [hnf] at hres
    simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hres, eval_termDedupByVar hnc]
  have hgetk : C.gates[k]? = some (C.gates[k]'hk) := List.getElem?_eq_getElem hk
  cases hg : C.gates[k]'hk with
  | const b =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T hT
        cases b <;> simp [dmGateToDNF, hgetk, hg] at hT
        subst hT; simp
      · intro cl hcl
        cases b <;> simp [dmGateToCNF, hgetk, hg] at hcl
        subst hcl; simp
      · intro y
        rw [dmEvalGates_getD_eq (completeAssign ρ y) C.gates hk, hg]
        cases b <;> simp [dmGateToDNF, hgetk, hg, DNF.eval, Term.eval, DMGate.eval]
      · intro y
        rw [dmEvalGates_getD_eq (completeAssign ρ y) C.gates hk, hg]
        cases b <;> simp [dmGateToCNF, hgetk, hg, CNF.eval, Clause.eval, DMGate.eval]
  | lit l =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T hT
        simp only [dmGateToDNF, hgetk, hg] at hT
        cases hρ : ρ l.var with
        | none =>
            simp only [hρ, List.mem_singleton] at hT
            subst hT; simpa using hw
        | some b =>
            cases hp : l.pos <;> cases b <;> simp [hρ, hp] at hT
            · subst hT; simp
            · subst hT; simp
      · intro cl hcl
        simp only [dmGateToCNF, hgetk, hg] at hcl
        cases hρ : ρ l.var with
        | none =>
            simp only [hρ, List.mem_singleton] at hcl
            subst hcl; simpa using hw
        | some b =>
            cases hp : l.pos <;> cases b <;> simp [hρ, hp] at hcl
            · subst hcl; simp
            · subst hcl; simp
      · intro y
        rw [dmEvalGates_getD_eq (completeAssign ρ y) C.gates hk, hg]
        simp only [dmGateToDNF, hgetk, hg, DMGate.eval]
        cases hρ : ρ l.var with
        | none => simp [DNF.eval, Term.eval, Lit.eval, completeAssign, hρ]
        | some b =>
            cases hp : l.pos <;> cases b <;>
              simp [DNF.eval, Term.eval, Lit.eval, completeAssign, hρ, hp]
      · intro y
        rw [dmEvalGates_getD_eq (completeAssign ρ y) C.gates hk, hg]
        simp only [dmGateToCNF, hgetk, hg, DMGate.eval]
        cases hρ : ρ l.var with
        | none => simp [CNF.eval, Clause.eval, Lit.eval, completeAssign, hρ]
        | some b =>
            cases hp : l.pos <;> cases b <;>
              simp [CNF.eval, Clause.eval, Lit.eval, completeAssign, hρ, hp]
  | andGate cs =>
      have hd1 : (dmDepths C.gates).getD k 0 = 1 := by
        have hk_eq := dmDepths_getD_eq C.gates hk
        rw [hg] at hk_eq; simp only [dmGateDepth] at hk_eq; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T' hT'
        simp only [dmGateToDNF, hgetk, hg] at hT'
        cases he : dmExtractHeight1 C k with
        | none => simp [he] at hT'
        | some T =>
            simp only [he] at hT'
            split_ifs at hT' with hdead
            · cases hT'
            · simp only [List.mem_singleton] at hT'
              subst hT'
              have hle : T.vars.card ≤ w := by
                by_contra hgt
                have htr := htrim.kill_wide ⟨k, hk⟩ hd1 he (Nat.lt_of_not_ge hgt)
                exact hdead htr
              exact (List.length_filter_le _ _).trans (by rw [length_termDedupByVar]; exact hle)
      · intro cl hcl
        simp only [dmGateToCNF, hgetk, hg] at hcl
        cases he : dmExtractHeight1 C k with
        | none => simp only [he, List.mem_singleton] at hcl; subst hcl; simp
        | some T =>
            simp only [he] at hcl
            split_ifs at hcl with hdead
            · simp only [List.mem_singleton] at hcl; subst hcl; simp
            · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hcl
              simpa using hw
      · intro y
        have hev := dmExtractHeight1_eval C hwf hk hd1 (completeAssign ρ y)
        simp only [hg] at hev
        rw [hev]
        simp only [dmGateToDNF, hgetk, hg]
        cases he : dmExtractHeight1 C k with
        | none => rfl
        | some T =>
            dsimp only
            split_ifs with hdead
            · exact (term_eval_eq_false_of_isDead hdead y).symm
            · simp only [DNF.eval, List.any_cons, List.any_nil, Bool.or_false]
              exact hdedup_eval T (hnc_of_some T he) (by cases h : (termIsDead ρ T) <;> simp_all) y
      · intro y
        have hev := dmExtractHeight1_eval C hwf hk hd1 (completeAssign ρ y)
        simp only [hg] at hev
        rw [hev]
        simp only [dmGateToCNF, hgetk, hg]
        cases he : dmExtractHeight1 C k with
        | none => rfl
        | some T =>
            dsimp only
            split_ifs with hdead
            · exact (term_eval_eq_false_of_isDead hdead y).symm
            · have hmap_eval :
                  CNF.eval ((((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)).map (fun l => [l])) y =
                    Term.eval y (((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)) := by
                unfold CNF.eval Term.eval
                rw [List.all_map]
                apply list_all_congr_pred
                intro l _; simp [Clause.eval]
              rw [hmap_eval]
              exact hdedup_eval T (hnc_of_some T he) (by cases h : (termIsDead ρ T) <;> simp_all) y
  | orGate cs =>
      have hd1 : (dmDepths C.gates).getD k 0 = 1 := by
        have hk_eq := dmDepths_getD_eq C.gates hk
        rw [hg] at hk_eq; simp only [dmGateDepth] at hk_eq; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T' hT'
        simp only [dmGateToDNF, hgetk, hg] at hT'
        cases he : dmExtractHeight1 C k with
        | none => simp only [he, List.mem_singleton] at hT'; subst hT'; simp
        | some T =>
            simp only [he] at hT'
            split_ifs at hT' with hdead
            · simp only [List.mem_singleton] at hT'; subst hT'; simp
            · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hT'
              simpa using hw
      · intro cl hcl
        simp only [dmGateToCNF, hgetk, hg] at hcl
        cases he : dmExtractHeight1 C k with
        | none => simp [he] at hcl
        | some T =>
            simp only [he] at hcl
            split_ifs at hcl with hdead
            · cases hcl
            · simp only [List.mem_singleton] at hcl
              subst hcl
              have hle : T.vars.card ≤ w := by
                by_contra hgt
                have htr := htrim.kill_wide ⟨k, hk⟩ hd1 he (Nat.lt_of_not_ge hgt)
                exact hdead htr
              rw [List.length_map]
              exact (List.length_filter_le _ _).trans (by rw [length_termDedupByVar]; exact hle)
      · intro y
        have hev := dmExtractHeight1_eval C hwf hk hd1 (completeAssign ρ y)
        simp only [hg] at hev
        rw [hev]
        simp only [dmGateToDNF, hgetk, hg]
        cases he : dmExtractHeight1 C k with
        | none => rfl
        | some T =>
            dsimp only
            split_ifs with hdead
            · rw [term_eval_eq_false_of_isDead hdead y]; rfl
            · have hmap_eval :
                  DNF.eval ((((termDedupByVar T)).filter (fun l => (ρ l.var).isNone)).map
                    (fun l => [l.neg])) y =
                    !(Term.eval y (((termDedupByVar T)).filter (fun l => (ρ l.var).isNone))) := by
                rw [← Clause.eval_map_neg]
                unfold DNF.eval Clause.eval
                rw [List.any_map, List.any_map]
                apply list_any_congr_pred
                intro l _; simp [Term.eval]
              rw [hmap_eval,
                hdedup_eval T (hnc_of_some T he) (by cases h : (termIsDead ρ T) <;> simp_all) y]
      · intro y
        have hev := dmExtractHeight1_eval C hwf hk hd1 (completeAssign ρ y)
        simp only [hg] at hev
        rw [hev]
        simp only [dmGateToCNF, hgetk, hg]
        cases he : dmExtractHeight1 C k with
        | none => rfl
        | some T =>
            dsimp only
            split_ifs with hdead
            · rw [term_eval_eq_false_of_isDead hdead y]; rfl
            · simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Clause.eval_map_neg]
              rw [hdedup_eval T (hnc_of_some T he) (by cases h : (termIsDead ρ T) <;> simp_all) y]

/-- Specification of `DeMorganAC0.toTopAC0`: for a trimmed restriction `ρ`, `C.toTopAC0 ρ` has the
same gate count, is well-formed, has `baseWidthLe w`, has `topDepth ≤ C.depth - 2`, and computes
`restrictBool C.eval ρ`. -/
theorem DeMorganAC0.toTopAC0_spec {n w : ℕ} (hw : 1 ≤ w) (C : DeMorganAC0 n)
    (hwf : C.WellFormed) (ρ : Restriction n) (htrim : C.IsTrimmed w ρ) :
    (C.toTopAC0 ρ).gates.length = C.gates.length ∧
    (C.toTopAC0 ρ).WellFormed ∧
    (C.toTopAC0 ρ).baseWidthLe w ∧
    (C.toTopAC0 ρ).topDepth ≤ C.depth - 2 ∧
    ∀ y : Fin n → Bool, (C.toTopAC0 ρ).eval y = C.eval (completeAssign ρ y) := by
  have hlen : (C.toTopAC0 ρ).gates.length = C.gates.length := by simp [DeMorganAC0.toTopAC0]
  have hget : ∀ k (hk : k < C.gates.length),
      (C.toTopAC0 ρ).gates[k]'(by omega) =
        if (dmDepths C.gates).getD k 0 ≤ 1 then
          .base (.dnf (dmGateToDNF C ρ k))
        else if (dmDepths C.gates).getD k 0 = 2 then
          match C.gates[k]'hk with
          | .orGate cs => .base (.dnf (cs.flatMap (dmGateToDNF C ρ)))
          | .andGate cs => .base (.cnf (cs.flatMap (dmGateToCNF C ρ)))
          | _ => .base (.dnf (dmGateToDNF C ρ k))
        else
          match C.gates[k]'hk with
          | .andGate cs => .andGate cs
          | .orGate cs => .orGate cs
          | _ => .base (.dnf (dmGateToDNF C ρ k)) := by
    intro k hk; simp [DeMorganAC0.toTopAC0, List.getElem_zipIdx, List.getD_eq_getElem?_getD]
  -- 1. Well-formedness.
  have hwf' : (C.toTopAC0 ρ).WellFormed := by
    refine ⟨by simp [DeMorganAC0.toTopAC0, hwf.1], fun ⟨k, hk⟩ => ?_⟩
    have hk₀ : k < C.gates.length := by omega
    rw [hget k hk₀]
    have hv := hwf.2 ⟨k, hk₀⟩
    split_ifs
    · rfl
    · cases C.gates[k]'hk₀ <;> rfl
    · cases hg : C.gates[k]'hk₀ <;> simp [hg, TopGate.valid, DMGate.valid] at hv ⊢ <;> exact hv
  -- 2. Base width `≤ w`.
  have hbw' : (C.toTopAC0 ρ).baseWidthLe w := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    have hk₀ : k < C.gates.length := by omega
    rw [hget k hk₀]
    have hv := hwf.2 ⟨k, hk₀⟩
    split_ifs with hd1 hd2
    · exact (dmGateToDNF_CNF_spec hw C hwf ρ htrim hk₀ hd1).1
    · cases hgk : C.gates[k]'hk₀ with
      | orGate cs =>
          have hch_lt : ∀ i ∈ cs, i < k := by
            simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
          have hch_d1 : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 ≤ 1 := by
            have hk_eq := dmDepths_getD_eq C.gates hk₀
            rw [hgk] at hk_eq; simp only [dmGateDepth] at hk_eq
            have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤ 1 := by
              omega
            intro i hi
            have hi1 := (foldl_max_map_le_iff _ cs 0 1).mp hle |>.2 i hi
            rwa [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk₀)] at hi1
          intro T hT
          obtain ⟨i, hics, hTi⟩ := List.mem_flatMap.mp hT
          exact (dmGateToDNF_CNF_spec hw C hwf ρ htrim ((hch_lt i hics).trans hk₀) (hch_d1 i hics)).1 T hTi
      | andGate cs =>
          have hch_lt : ∀ i ∈ cs, i < k := by
            simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
          have hch_d1 : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 ≤ 1 := by
            have hk_eq := dmDepths_getD_eq C.gates hk₀
            rw [hgk] at hk_eq; simp only [dmGateDepth] at hk_eq
            have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤ 1 := by
              omega
            intro i hi
            have hi1 := (foldl_max_map_le_iff _ cs 0 1).mp hle |>.2 i hi
            rwa [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk₀)] at hi1
          intro cl hcl
          obtain ⟨i, hics, hcli⟩ := List.mem_flatMap.mp hcl
          exact (dmGateToDNF_CNF_spec hw C hwf ρ htrim ((hch_lt i hics).trans hk₀) (hch_d1 i hics)).2.1 cl hcli
      | lit _ | const _ =>
          have h0 := dmDepths_getD_eq C.gates hk₀
          rw [hgk] at h0; simp only [dmGateDepth] at h0; omega
    · cases hgk : C.gates[k]'hk₀ with
      | andGate _ | orGate _ => trivial
      | lit _ | const _ =>
          have h0 := dmDepths_getD_eq C.gates hk₀
          rw [hgk] at h0; simp only [dmGateDepth] at h0; omega
  -- 3. Per-gate top-depth `≤ dmDepth - 2`.
  have hdepth_wire : ∀ k (hk : k < C.gates.length),
      (topDepths (C.toTopAC0 ρ).gates).getD k 0 ≤ (dmDepths C.gates).getD k 0 - 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hk' : k < (C.toTopAC0 ρ).gates.length := by omega
        rw [topDepths_getD_eq (C.toTopAC0 ρ).gates hk', hget k hk]
        have hv := hwf.2 ⟨k, hk⟩
        split_ifs with hd1 hd2
        · simp [topGateDepth]
        · cases C.gates[k]'hk <;> simp [topGateDepth]
        · cases hgk : C.gates[k]'hk with
          | lit _ | const _ => simp [topGateDepth]
          | andGate cs =>
              simp only [topGateDepth]
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
              have hch_old : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 ≤
                  (dmDepths C.gates).getD k 0 - 1 := by
                have hk_eq := dmDepths_getD_eq C.gates hk
                rw [hgk] at hk_eq; simp only [dmGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤
                    (dmDepths C.gates).getD k 0 - 1 := by omega
                intro i hi
                have hi1 := (foldl_max_map_le_iff _ cs 0 _).mp hle |>.2 i hi
                rwa [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi1
              have hfold :
                  cs.foldl (fun acc i =>
                    max acc ((topDepths ((C.toTopAC0 ρ).gates.take k)).getD i 0)) 0 ≤
                  (dmDepths C.gates).getD k 0 - 3 := by
                rw [foldl_max_map_le_iff]
                refine ⟨Nat.zero_le _, fun i hi => ?_⟩
                have hik := hch_lt i hi
                rw [topDepths_take_getD (C.toTopAC0 ρ).gates hik (Nat.le_of_lt hk')]
                have hih := ih i hik (hik.trans hk)
                have hold := hch_old i hi
                omega
              omega
          | orGate cs =>
              simp only [topGateDepth]
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
              have hch_old : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 ≤
                  (dmDepths C.gates).getD k 0 - 1 := by
                have hk_eq := dmDepths_getD_eq C.gates hk
                rw [hgk] at hk_eq; simp only [dmGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤
                    (dmDepths C.gates).getD k 0 - 1 := by omega
                intro i hi
                have hi1 := (foldl_max_map_le_iff _ cs 0 _).mp hle |>.2 i hi
                rwa [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi1
              have hfold :
                  cs.foldl (fun acc i =>
                    max acc ((topDepths ((C.toTopAC0 ρ).gates.take k)).getD i 0)) 0 ≤
                  (dmDepths C.gates).getD k 0 - 3 := by
                rw [foldl_max_map_le_iff]
                refine ⟨Nat.zero_le _, fun i hi => ?_⟩
                have hik := hch_lt i hi
                rw [topDepths_take_getD (C.toTopAC0 ρ).gates hik (Nat.le_of_lt hk')]
                have hih := ih i hik (hik.trans hk)
                have hold := hch_old i hi
                omega
              omega
  have htop_dep : (C.toTopAC0 ρ).topDepth ≤ C.depth - 2 := by
    unfold TopAC0.topDepth DeMorganAC0.depth
    rw [list_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    have hk₀ : k < C.gates.length := by rw [topDepths_length] at hk; omega
    have hdk : (topDepths (C.toTopAC0 ρ).gates)[k]'hk =
        (topDepths (C.toTopAC0 ρ).gates).getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hdk]
    have h1 := hdepth_wire k hk₀
    have hk_old : k < (dmDepths C.gates).length := by rw [dmDepths_length]; exact hk₀
    have h2 : (dmDepths C.gates).getD k 0 ≤ (dmDepths C.gates).foldl max 0 := by
      have hmem := List.getElem_mem hk_old
      have := (list_foldl_max_le_iff (dmDepths C.gates) 0 ((dmDepths C.gates).foldl max 0)).mp
        (Nat.le_refl _) |>.2 _ hmem
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_old] using this
    omega
  -- 4. Wire-by-wire evaluation equivalence.
  have heval_wire : ∀ y : Fin n → Bool, ∀ k (hk : k < C.gates.length),
      (topEvalGates y (C.toTopAC0 ρ).gates []).getD k false =
        (dmEvalGates (completeAssign ρ y) C.gates []).getD k false := by
    intro y k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hk' : k < (C.toTopAC0 ρ).gates.length := by omega
        rw [topEvalGates_getD_eq y (C.toTopAC0 ρ).gates hk', hget k hk]
        have hv := hwf.2 ⟨k, hk⟩
        split_ifs with hd1 hd2
        · exact (dmGateToDNF_CNF_spec hw C hwf ρ htrim hk hd1).2.2.1 y
        · rw [dmEvalGates_getD_eq (completeAssign ρ y) C.gates hk]
          cases hgk : C.gates[k]'hk with
          | orGate cs =>
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
              have hch_d1 : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 ≤ 1 := by
                have hk_eq := dmDepths_getD_eq C.gates hk
                rw [hgk] at hk_eq; simp only [dmGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤ 1 := by
                  omega
                intro i hi
                have hi1 := (foldl_max_map_le_iff _ cs 0 1).mp hle |>.2 i hi
                rwa [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi1
              simp only [TopGate.eval, WidthBase.eval, DNF.eval, List.any_flatMap, DMGate.eval]
              apply list_any_congr_pred
              intro i hi
              have hik := hch_lt i hi
              rw [dmEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk)]
              exact (dmGateToDNF_CNF_spec hw C hwf ρ htrim (hik.trans hk) (hch_d1 i hi)).2.2.1 y
          | andGate cs =>
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
              have hch_d1 : ∀ i ∈ cs, (dmDepths C.gates).getD i 0 ≤ 1 := by
                have hk_eq := dmDepths_getD_eq C.gates hk
                rw [hgk] at hk_eq; simp only [dmGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 ≤ 1 := by
                  omega
                intro i hi
                have hi1 := (foldl_max_map_le_iff _ cs 0 1).mp hle |>.2 i hi
                rwa [dmDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi1
              simp only [TopGate.eval, WidthBase.eval, CNF.eval, List.all_flatMap, DMGate.eval]
              apply list_all_congr_pred
              intro i hi
              have hik := hch_lt i hi
              rw [dmEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk)]
              exact (dmGateToDNF_CNF_spec hw C hwf ρ htrim (hik.trans hk) (hch_d1 i hi)).2.2.2 y
          | lit _ | const _ =>
              have h0 := dmDepths_getD_eq C.gates hk
              rw [hgk] at h0; simp only [dmGateDepth] at h0; omega
        · rw [dmEvalGates_getD_eq (completeAssign ρ y) C.gates hk]
          cases hgk : C.gates[k]'hk with
          | andGate cs =>
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
              simp only [TopGate.eval, DMGate.eval]
              apply list_all_congr_pred
              intro i hi
              have hik := hch_lt i hi
              rw [topEvalGates_take_getD y (C.toTopAC0 ρ).gates hik (Nat.le_of_lt hk'),
                dmEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk)]
              exact ih i hik (hik.trans hk)
          | orGate cs =>
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hgk, DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv
              simp only [TopGate.eval, DMGate.eval]
              apply list_any_congr_pred
              intro i hi
              have hik := hch_lt i hi
              rw [topEvalGates_take_getD y (C.toTopAC0 ρ).gates hik (Nat.le_of_lt hk'),
                dmEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk)]
              exact ih i hik (hik.trans hk)
          | lit _ | const _ =>
              have h0 := dmDepths_getD_eq C.gates hk
              rw [hgk] at h0; simp only [dmGateDepth] at h0; omega
  refine ⟨hlen, hwf', hbw', htop_dep, fun y => ?_⟩
  unfold TopAC0.eval DeMorganAC0.eval
  exact heval_wire y C.output hwf.1

/-- Arithmetic helper: for `w = 3 * Nat.log 2 (s + 1) + 11`, both switching and `R_{1/2}`-trimming
parameter inequalities hold unconditionally for all `s : ℕ`. -/
private theorem boppana_width_params (s : ℕ) :
    let w := 3 * Nat.log 2 (s + 1) + 11
    1 ≤ w ∧ 64 * w * s ≤ 2 ^ w ∧ (s : ℝ) * (3 / 4 : ℝ) ^ w ≤ 1 / 4 := by
  intro w
  let k := Nat.log 2 (s + 1)
  have hs_lt : s + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s + 1)
  have h1 : 1 ≤ w := by omega
  -- Prove `64 * (3 * k + 11) ≤ 2 ^ (2 * k + 10)` by induction on `k`.
  have hlin : ∀ m : ℕ, 64 * (3 * m + 11) ≤ 2 ^ (2 * m + 10) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hpow : 2 ^ (2 * (m + 1) + 10) = 4 * 2 ^ (2 * m + 10) := by
          have : 2 * (m + 1) + 10 = (2 * m + 10) + 2 := by omega
          rw [this, pow_add]; ring
        omega
  have h2 : 64 * w * s ≤ 2 ^ w := by
    calc
      64 * w * s ≤ 2 ^ (2 * k + 10) * 2 ^ (k + 1) := Nat.mul_le_mul (hlin k) (by omega)
      _ = 2 ^ (2 * k + 10 + (k + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ w := by congr 1; omega
  have h3 : (s : ℝ) * (3 / 4 : ℝ) ^ w ≤ 1 / 4 := by
    have hpow3 : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2 := by norm_num
    have hle_w : 3 * (k + 3) ≤ w := by omega
    have hpow_le : (3 / 4 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ (k + 3) := by
      calc
        (3 / 4 : ℝ) ^ w ≤ (3 / 4 : ℝ) ^ (3 * (k + 3)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_w
        _ = ((3 / 4 : ℝ) ^ 3) ^ (k + 3) := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (k + 3) := pow_le_pow_left₀ (by positivity) hpow3 (k + 3)
    have hsR : (s : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast (by omega : s ≤ 2 ^ (k + 1))
    calc
      (s : ℝ) * (3 / 4 : ℝ) ^ w ≤ (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 3) :=
        mul_le_mul hsR hpow_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ 2) := by
            rw [← pow_add]
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k + 1) * (1 / 4 : ℝ) := by rw [mul_pow]; ring
      _ = 1 / 4 := by norm_num
  exact ⟨h1, h2, h3⟩

/-- **Boppana's Main Theorem (`Nat.log` form, zero `n`-dependence):**
Every well-formed depth-`d` (`2 ≤ d`), size-`s` `DeMorganAC0 n` circuit satisfies
`avgSens C.eval ≤ (64 * (3 * Nat.log 2 (s + 1) + 11)) ^ (d - 1)`. -/
theorem boppana97_ac0_avgSens_bound_natLog {n d s : ℕ} (hd : 2 ≤ d) (C₀ : DeMorganAC0 n)
    (hwf₀ : C₀.WellFormed) (hdep₀ : C₀.depth ≤ d) (hlen₀ : C₀.gates.length ≤ s) :
    avgSens C₀.eval ≤ (64 * ((3 * Nat.log 2 (s + 1) + 11 : ℕ) : ℝ)) ^ (d - 1) := by
  classical
  let w := 3 * Nat.log 2 (s + 1) + 11
  obtain ⟨hw1, hws, htrim_prob⟩ := boppana_width_params s
  let S_fn : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.filter (fun f =>
      ∃ C : DeMorganAC0 n, C.WellFormed ∧ C.depth ≤ d ∧ C.gates.length ≤ s ∧ C.eval = f)
  have hne : S_fn.Nonempty := ⟨C₀.eval, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, C₀, hwf₀, hdep₀, hlen₀, rfl⟩⟩
  obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image S_fn avgSens hne
  obtain ⟨C, hwf, hdep, hlen, hfeq⟩ := (Finset.mem_filter.mp hf_mem).2
  have hC0_le : avgSens C₀.eval ≤ avgSens f_max :=
    hf_max C₀.eval (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₀, hwf₀, hdep₀, hlen₀, rfl⟩)
  -- Apply `avgSens_random_restriction` with `p = 1 / 2`.
  have hrr := avgSens_random_restriction (1 / 2) f_max
  let Good := Finset.univ.filter (fun ρ : Restriction n => C.IsTrimmed w ρ)
  let Bad := Finset.univ.filter (fun ρ : Restriction n => ¬C.IsTrimmed w ρ)
  have hgood_bound : ∀ ρ ∈ Good,
      avgSens (restrictBool f_max ρ) ≤ (64 * (w : ℝ)) ^ (d - 2) * (w : ℝ) := by
    intro ρ hρ
    have htr : C.IsTrimmed w ρ := (Finset.mem_filter.mp hρ).2
    obtain ⟨htlen, htwf, htbw, htdep, hteval⟩ := C.toTopAC0_spec hw1 hwf ρ htr
    have heq_fn : restrictBool f_max ρ = (C.toTopAC0 ρ).eval := by
      funext y; simp [restrictBool, ← hfeq, hteval y]
    rw [heq_fn]
    exact topAC0_avgSens_le hw1 hws (d - 2) (C.toTopAC0 ρ) htwf (htlen ▸ hlen) (by omega) htbw
  have hbad_bound : ∀ ρ ∈ Bad, avgSens (restrictBool f_max ρ) ≤ avgSens f_max := by
    intro ρ _
    obtain ⟨hrlen, hrwf, hrdep, hreval⟩ := C.restrict_spec ρ hwf
    have heq_fn : restrictBool f_max ρ = (C.restrict ρ).eval := by
      funext y; simp [restrictBool, ← hfeq, hreval y]
    have hmem : restrictBool f_max ρ ∈ S_fn :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.restrict ρ, hrwf,
        by rw [hrdep]; exact hdep, by rw [hrlen]; exact hlen, heq_fn.symm⟩
    exact hf_max _ hmem
  have hbad_prob : ∑ ρ ∈ Bad, restrictPMF (1 / 2) ρ ≤ 1 / 4 := by
    have h1 := dmAC0_untrimmed_prob_le (w := w) C
    have hlenR : (C.gates.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlen
    exact h1.trans ((mul_le_mul_of_nonneg_right hlenR (pow_nonneg (by norm_num) w)).trans htrim_prob)
  have hpart :
      ∑ ρ : Restriction n, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ) =
        (∑ ρ ∈ Good, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ)) +
        (∑ ρ ∈ Bad, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ)) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ρ : Restriction n => C.IsTrimmed w ρ)
      (fun ρ => restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ))).symm
  have hgood_bound_nn : 0 ≤ (64 * (w : ℝ)) ^ (d - 2) * (w : ℝ) :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg w)) _) (Nat.cast_nonneg w)
  have hgood_sum :
      ∑ ρ ∈ Good, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ) ≤
        (64 * (w : ℝ)) ^ (d - 2) * (w : ℝ) := by
    calc
      ∑ ρ ∈ Good, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ)
          ≤ ∑ ρ ∈ Good, restrictPMF (1 / 2) ρ * ((64 * (w : ℝ)) ^ (d - 2) * (w : ℝ)) :=
            Finset.sum_le_sum (fun ρ hρ =>
              mul_le_mul_of_nonneg_left (hgood_bound ρ hρ)
                (restrictPMF_nonneg (by norm_num) (by norm_num) ρ))
      _ = (∑ ρ ∈ Good, restrictPMF (1 / 2) ρ) * ((64 * (w : ℝ)) ^ (d - 2) * (w : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((64 * (w : ℝ)) ^ (d - 2) * (w : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hgood_bound_nn
            calc
              ∑ ρ ∈ Good, restrictPMF (1 / 2) ρ ≤ ∑ ρ : Restriction n, restrictPMF (1 / 2) ρ :=
                Finset.sum_le_univ_sum_of_nonneg
                  (fun ρ => restrictPMF_nonneg (by norm_num) (by norm_num) ρ)
              _ = 1 := restrictPMF_sum_eq_one (1 / 2)
      _ = (64 * (w : ℝ)) ^ (d - 2) * (w : ℝ) := one_mul _
  have hbad_sum :
      ∑ ρ ∈ Bad, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ) ≤
        (1 / 4 : ℝ) * avgSens f_max := by
    calc
      ∑ ρ ∈ Bad, restrictPMF (1 / 2) ρ * avgSens (restrictBool f_max ρ)
          ≤ ∑ ρ ∈ Bad, restrictPMF (1 / 2) ρ * avgSens f_max :=
            Finset.sum_le_sum (fun ρ hρ =>
              mul_le_mul_of_nonneg_left (hbad_bound ρ hρ)
                (restrictPMF_nonneg (by norm_num) (by norm_num) ρ))
      _ = (∑ ρ ∈ Bad, restrictPMF (1 / 2) ρ) * avgSens f_max := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * avgSens f_max :=
            mul_le_mul_of_nonneg_right hbad_prob (avgSens_nonneg f_max)
  have hboot : avgSens f_max ≤ 4 * ((64 * (w : ℝ)) ^ (d - 2) * (w : ℝ)) := by linarith
  have hfin : 4 * ((64 * (w : ℝ)) ^ (d - 2) * (w : ℝ)) ≤ (64 * (w : ℝ)) ^ (d - 1) := by
    have hd_eq : d - 1 = (d - 2) + 1 := by omega
    rw [hd_eq, pow_succ]
    have hpow_nn : (0 : ℝ) ≤ (64 * (w : ℝ)) ^ (d - 2) :=
      pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg w)) _
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    nlinarith
  exact hC0_le.trans (hboot.trans hfin)

/-- **Boppana's Main Theorem (1997, `Real.logb 2` form, zero `n`-dependence):**
For every `n, d, s : ℕ` with `2 ≤ d` and `2 ≤ s`, every well-formed depth-`d`, size-`s`
`DeMorganAC0 n` circuit satisfies
`avgSens C.eval ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1)`. -/
theorem boppana97_ac0_avgSens_bound {n d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) (C : DeMorganAC0 n)
    (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s) :
    avgSens C.eval ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
  have hnat := boppana97_ac0_avgSens_bound_natLog hd C hwf hdep hlen
  have hlog : (Nat.log 2 (s + 1) : ℝ) ≤ Real.logb 2 (s : ℝ) + 1 :=
    natLog_succ_le_real_logb_add_one (by omega)
  have hlog_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
  have hbase :
      64 * ((3 * Nat.log 2 (s + 1) + 11 : ℕ) : ℝ) ≤ 896 * (Real.logb 2 (s : ℝ) + 1) := by
    push_cast
    linarith
  exact hnat.trans (pow_le_pow_left₀ (by positivity) hbase (d - 1))

/-! ## Section 2: Flagship Corollaries (`PARITY`, `MAJORITY`, and Fourier `L₂` Tail) -/

/-- The `n`-bit parity Boolean function (`true` iff the Hamming weight of `x` is odd). -/
def parityVec {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin n => x i = true)).card % 2 = 1)

/-- Flipping any coordinate complements `parityVec`. -/
theorem parityVec_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parityVec (flipBit x i) = !(parityVec x) := by
  unfold parityVec
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => x j = true)
  let S' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => flipBit x i j = true)
  cases hxi : x i
  · have hnot : i ∉ S := by simp [S, hxi]
    have hEq : S' = insert i S := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [S', S, flipBit_self, hxi]
      · simp [S', S, flipBit_ne x hji, hji]
    have hcard : S'.card = S.card + 1 := by rw [hEq, Finset.card_insert_of_notMem hnot]
    show decide (S'.card % 2 = 1) = !(decide (S.card % 2 = 1))
    rw [hcard]
    by_cases hp : S.card % 2 = 1 <;> simp [hp] <;> omega
  · have hmem : i ∈ S := by simp [S, hxi]
    have hEq : S' = S.erase i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [S', S, flipBit_self, hxi]
      · simp [S', S, flipBit_ne x hji, hji]
    have hcard : S'.card + 1 = S.card := by
      rw [hEq, Finset.card_erase_add_one hmem]
    show decide (S'.card % 2 = 1) = !(decide (S.card % 2 = 1))
    by_cases hp : S.card % 2 = 1
    · have hp' : S'.card % 2 ≠ 1 := by omega
      simp [hp, hp']
    · have hp' : S'.card % 2 = 1 := by omega
      simp [hp, hp']

/-- Every coordinate of `parityVec` has influence `1`. -/
theorem coordInf_parityVec {n : ℕ} (i : Fin n) : coordInf (@parityVec n) i = 1 := by
  unfold coordInf
  have hfilt :
      Finset.univ.filter (fun x : Fin n → Bool => parityVec (flipBit x i) ≠ parityVec x) =
        Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [parityVec_flipBit]
    cases parityVec x <;> decide
  rw [hfilt, Finset.card_univ, card_boolFun]
  push_cast
  rw [inv_pow, inv_mul_cancel₀ (by positivity)]

/-- Exact average sensitivity of `n`-bit parity: `avgSens parityVec = n`. -/
theorem avgSens_parityVec (n : ℕ) : avgSens (@parityVec n) = (n : ℝ) := by
  rw [avgSens_eq_sum_inf]
  simp [coordInf_parityVec]

/-- **Boppana's `PARITY` Depth-`d` `AC⁰` Lower Bound (polynomial-log form):**
Every well-formed depth-`d` (`2 ≤ d`), size-`s` (`2 ≤ s`) `DeMorganAC0 n` circuit computing
`parityVec` satisfies `n ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1)`. -/
theorem boppana97_parity_ac0_size_lb {n d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hcomp : C.eval = @parityVec n) :
    (n : ℝ) ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
  have hb := boppana97_ac0_avgSens_bound hd hs C hwf hdep hlen
  rw [hcomp, avgSens_parityVec] at hb
  exact hb

/-- **Boppana's `PARITY` Depth-`d` `AC⁰` Exponential Size Lower Bound:**
`n ^ (1 / (d - 1)) / 896 - 1 ≤ Real.logb 2 s`, i.e. `s ≥ 2 ^ (n ^ (1 / (d - 1)) / 896 - 1)`. -/
theorem boppana97_parity_ac0_exp_size_lb {n d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hcomp : C.eval = @parityVec n) :
    (n : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) / 896 - 1 ≤ Real.logb 2 (s : ℝ) := by
  have hb := boppana97_parity_ac0_size_lb hd hs C hwf hdep hlen hcomp
  have hlog_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
  have hB_nn : 0 ≤ 896 * (Real.logb 2 (s : ℝ) + 1) := by linarith
  have hd_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hrpow :
      (n : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤
        ((896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) hb (by positivity)
  have hcancel :
      ((896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) =
        896 * (Real.logb 2 (s : ℝ) + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn, mul_one_div_cancel (ne_of_gt hd_pos),
      Real.rpow_one]
  rw [hcancel] at hrpow
  linarith

/-- The `n`-bit majority Boolean function (`true` iff strictly more than `n / 2` bits are `true`,
matching `TC0GateOp.maj` for every `n : ℕ`). -/
def majVec {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (n / 2 < (Finset.univ.filter (fun i : Fin n => x i = true)).card)

/-- Coordinate `i` is sensitive for `majVec` at `x` iff exactly `n / 2` other coordinates are
`true`. -/
theorem majVec_sensitive_iff {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    majVec (flipBit x i) ≠ majVec x ↔
      ((Finset.univ.erase i).filter (fun j : Fin n => x j = true)).card = n / 2 := by
  unfold majVec
  let R : Finset (Fin n) := (Finset.univ.erase i).filter (fun j : Fin n => x j = true)
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => x j = true)
  let S' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => flipBit x i j = true)
  have hRnot : i ∉ R := by simp [R]
  cases hxi : x i
  · have hS : S = R := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [S, R, hxi]
      · simp [S, R, hji]
    have hS' : S' = insert i R := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [S', R, flipBit_self, hxi]
      · simp [S', R, flipBit_ne x hji, hji]
    have hcS : S.card = R.card := congrArg Finset.card hS
    have hcS' : S'.card = R.card + 1 := by rw [hS', Finset.card_insert_of_notMem hRnot]
    show (decide (n / 2 < S'.card) ≠ decide (n / 2 < S.card)) ↔ R.card = n / 2
    rw [hcS, hcS']
    by_cases h1 : n / 2 < R.card + 1 <;> by_cases h2 : n / 2 < R.card <;> simp [h1, h2] <;> omega
  · have hS : S = insert i R := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [S, R, hxi]
      · simp [S, R, hji]
    have hS' : S' = R := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [S', R, flipBit_self, hxi]
      · simp [S', R, flipBit_ne x hji, hji]
    have hcS : S.card = R.card + 1 := by rw [hS, Finset.card_insert_of_notMem hRnot]
    have hcS' : S'.card = R.card := congrArg Finset.card hS'
    show (decide (n / 2 < S'.card) ≠ decide (n / 2 < S.card)) ↔ R.card = n / 2
    rw [hcS, hcS']
    by_cases h1 : n / 2 < R.card <;> by_cases h2 : n / 2 < R.card + 1 <;> simp [h1, h2] <;> omega

/-- Exact count of inputs at which `majVec` is sensitive on coordinate `i`. -/
theorem card_majVec_sensitive {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun x : Fin n → Bool => majVec (flipBit x i) ≠ majVec x)).card =
      2 * (n - 1).choose (n / 2) := by
  let A := Finset.univ.filter (fun x : Fin n → Bool => majVec (flipBit x i) ≠ majVec x)
  let B := (Finset.univ : Finset Bool) ×ˢ (Finset.univ.erase i).powersetCard (n / 2)
  have hbij : A.card = B.card := by
    refine Finset.card_bij
      (fun x _ => (x i, (Finset.univ.erase i).filter (fun j : Fin n => x j = true)))
      ?_ ?_ ?_
    · intro x hx
      have hcard := (majVec_sensitive_iff x i).mp (Finset.mem_filter.mp hx).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
      exact Finset.filter_subset _ _
    · intro x _ y _ hxy
      have h1 : x i = y i := congrArg Prod.fst hxy
      have h2 : (Finset.univ.erase i).filter (fun j : Fin n => x j = true) =
          (Finset.univ.erase i).filter (fun j : Fin n => y j = true) := congrArg Prod.snd hxy
      funext j
      by_cases hji : j = i
      · subst hji; exact h1
      · have hmem := Finset.ext_iff.mp h2 j
        simp only [Finset.mem_filter, Finset.mem_erase, hji, ne_eq, not_false_eq_true,
          Finset.mem_univ, and_true, true_and] at hmem
        exact Bool.eq_iff_iff.mpr hmem
    · intro p hp
      obtain ⟨_, hpS⟩ := Finset.mem_product.mp hp
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpS
      let x : Fin n → Bool := fun j => if j = i then p.1 else decide (j ∈ p.2)
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (majVec_sensitive_iff x i).mpr ?_⟩
        have hEq : (Finset.univ.erase i).filter (fun j : Fin n => x j = true) = p.2 := by
          ext j
          by_cases hji : j = i
          · subst hji
            have hni : j ∉ p.2 := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
            simp [hni]
          · simp [x, hji]
        rw [hEq, hcard]
      · refine Prod.ext (by simp [x]) ?_
        ext j
        by_cases hji : j = i
        · subst hji
          have hni : j ∉ p.2 := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          simp [hni]
        · simp [x, hji]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Exact average sensitivity of `n`-bit majority (`1 ≤ n`). -/
theorem avgSens_majVec_exact {n : ℕ} (hn : 1 ≤ n) :
    avgSens (@majVec n) =
      (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ) / (2 : ℝ) ^ (n - 1) := by
  rw [avgSens_eq_sum_inf]
  have hinf : ∀ i : Fin n,
      coordInf (@majVec n) i = (((n - 1).choose (n / 2) : ℕ) : ℝ) / (2 : ℝ) ^ (n - 1) := by
    intro i
    unfold coordInf
    rw [card_majVec_sensitive i, inv_pow, inv_mul_eq_div]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      have hn' : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn', pow_succ']
    rw [hpow]
    push_cast
    field_simp
  simp_rw [hinf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- Helper: elementary binomial absorption `(n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)`. -/
private theorem add_one_mul_choose :
    ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by decide
  | 0, k + 1 => by
      rw [Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (by omega)]; simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      have ih1 := add_one_mul_choose n k
      have ih2 := add_one_mul_choose n (k + 1)
      have h1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      have h3 : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := ih1.symm
      have h4 : (n + 1).choose (k + 2) * (k + 2) = (n + 1) * n.choose (k + 1) := ih2.symm
      calc
        (n + 2) * (n + 1).choose (k + 1)
            = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by
              rw [h1]; ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [← h3, ← h4]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
        _ = (n + 2).choose (k + 2) * (k + 2) := by rw [h2]

/-- Exact central binomial identity `(m + 1) * (2m + 2).choose (m + 1) = 2 * (2m + 1) * (2m).choose m`
and half-step identity `2 * (2m + 1).choose (m + 1) = (2m + 2).choose (m + 1)`. -/
private theorem central_binom_step (m : ℕ) :
    2 * (2 * m + 1).choose (m + 1) = (2 * m + 2).choose (m + 1) ∧
    (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h1 := Nat.choose_succ_right_eq (2 * m + 1) m
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h1
  have hdouble : 2 * (2 * m + 1).choose (m + 1) = (2 * m + 2).choose (m + 1) := by
    have h2 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m + 1) m
    omega
  have hrec : (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    have h3 := add_one_mul_choose (2 * m) m
    calc
      (m + 1) * (2 * m + 2).choose (m + 1)
          = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [← hdouble]; ring
      _ = 2 * ((2 * m + 1) * (2 * m).choose m) := by rw [← h3]
      _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring
  exact ⟨hdouble, hrec⟩

/-- Exact elementary lower bound on the central binomial coefficient:
`4 ^ (2 * m) ≤ (4 * m + 1) * ((2 * m).choose m) ^ 2` for all `m : ℕ`. -/
theorem pow_four_le_mul_central_binom_sq :
    ∀ m : ℕ, 4 ^ (2 * m) ≤ (4 * m + 1) * ((2 * m).choose m) ^ 2
  | 0 => by norm_num
  | m + 1 => by
      have ih := pow_four_le_mul_central_binom_sq m
      have hrec := (central_binom_step m).2
      have hpoly : 4 * (m + 1) ^ 2 * (4 * m + 1) ≤ (4 * m + 5) * (2 * m + 1) ^ 2 := by
        nlinarith
      have hmul :
          (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) ≤
            (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
        have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
          have : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [this, pow_add]; ring
        have hsq :
            (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
              4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
          calc
            (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2
                = ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 := by ring
            _ = (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by rw [hrec]
            _ = 4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by ring
        calc
          (m + 1) ^ 2 * 4 ^ (2 * (m + 1))
              = 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := by rw [hpow]; ring
          _ ≤ 16 * (m + 1) ^ 2 * ((4 * m + 1) * ((2 * m).choose m) ^ 2) :=
                Nat.mul_le_mul_left _ ih
          _ = 4 * (4 * (m + 1) ^ 2 * (4 * m + 1)) * ((2 * m).choose m) ^ 2 := by ring
          _ ≤ 4 * ((4 * m + 5) * (2 * m + 1) ^ 2) * ((2 * m).choose m) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
          _ = (4 * m + 5) * (4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2) := by ring
          _ = (4 * m + 5) * ((m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by rw [← hsq]
          _ = (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Square-root average sensitivity lower bound for `n`-bit majority (`1 ≤ n`):
`Real.sqrt n / 2 ≤ avgSens majVec`. -/
theorem avgSens_majVec_ge_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) / 2 ≤ avgSens (@majVec n) := by
  rw [avgSens_majVec_exact hn]
  have hnat_sq : (2 ^ (n - 1)) ^ 2 ≤ 4 * n * ((n - 1).choose (n / 2)) ^ 2 := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨m, hm⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hn_eq : n = 2 * m + 2 := by omega
      have hnm1 : n - 1 = 2 * m + 1 := by omega
      have hndiv : n / 2 = m + 1 := by omega
      rw [hnm1, hndiv]
      have hcb := pow_four_le_mul_central_binom_sq (m + 1)
      have hdouble := (central_binom_step m).1
      have hpow4 : 4 ^ (2 * (m + 1)) = 4 * (2 ^ (2 * m + 1)) ^ 2 := by
        have h2 : (2 : ℕ) ^ (2 * m + 1) * 2 ^ (2 * m + 1) = 4 ^ (2 * m + 1) := by
          rw [← mul_pow]; norm_num
        calc
          4 ^ (2 * (m + 1)) = 4 * 4 ^ (2 * m + 1) := by
            have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [this, pow_succ']
          _ = 4 * (2 ^ (2 * m + 1)) ^ 2 := by rw [sq, h2]
      have h4le : 4 * (2 ^ (2 * m + 1)) ^ 2 ≤ 4 * (4 * n * ((2 * m + 1).choose (m + 1)) ^ 2) := by
        calc
          4 * (2 ^ (2 * m + 1)) ^ 2 = 4 ^ (2 * (m + 1)) := hpow4.symm
          _ ≤ (4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 := hcb
          _ = (4 * (m + 1) + 1) * (4 * ((2 * m + 1).choose (m + 1)) ^ 2) := by
                have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
                rw [h2m, ← hdouble]; ring
          _ ≤ (4 * n) * (4 * ((2 * m + 1).choose (m + 1)) ^ 2) :=
                Nat.mul_le_mul_right _ (by omega)
          _ = 4 * (4 * n * ((2 * m + 1).choose (m + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h4le (by norm_num)
    · have hnm1 : n - 1 = 2 * m := by omega
      have hndiv : n / 2 = m := by omega
      rw [hnm1, hndiv]
      have hcb := pow_four_le_mul_central_binom_sq m
      have hpow : (2 ^ (2 * m)) ^ 2 = 4 ^ (2 * m) := by
        rw [sq, ← mul_pow]; norm_num
      rw [hpow]
      exact hcb.trans (Nat.mul_le_mul_right _ (by omega))
  have hreal_sq :
      ((2 : ℝ) ^ (n - 1)) ^ 2 ≤
        (2 * Real.sqrt (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ)) ^ 2 := by
    have hnsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hcast :
        ((2 : ℝ) ^ (n - 1)) ^ 2 ≤ 4 * (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hnat_sq
    calc
      ((2 : ℝ) ^ (n - 1)) ^ 2
          ≤ 4 * (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ) ^ 2 := hcast
      _ = 4 * (Real.sqrt (n : ℝ)) ^ 2 * (((n - 1).choose (n / 2) : ℕ) : ℝ) ^ 2 := by rw [hnsq]
      _ = (2 * Real.sqrt (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ)) ^ 2 := by ring
  have hlin : (2 : ℝ) ^ (n - 1) ≤ 2 * Real.sqrt (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ) := by
    have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by positivity
    have hnn2 : (0 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ) := by
      positivity
    nlinarith [sq_nonneg ((2 : ℝ) ^ (n - 1) - 2 * Real.sqrt (n : ℝ) *
      (((n - 1).choose (n / 2) : ℕ) : ℝ))]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpow_pos]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc
    Real.sqrt (n : ℝ) * (2 : ℝ) ^ (n - 1)
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg _)
    _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (((n - 1).choose (n / 2) : ℕ) : ℝ) * 2 := by
          ring
    _ = (n : ℝ) * (((n - 1).choose (n / 2) : ℕ) : ℝ) * 2 := by rw [hsq]

/-- **Boppana's `MAJORITY` Depth-`d` `AC⁰` Lower Bound:**
Every well-formed depth-`d` (`2 ≤ d`), size-`s` (`2 ≤ s`) `DeMorganAC0 n` circuit computing
`majVec` (`1 ≤ n`) satisfies `Real.sqrt n / 2 ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1)`. -/
theorem boppana97_majority_ac0_size_lb {n d s : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hs : 2 ≤ s)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hcomp : C.eval = @majVec n) :
    Real.sqrt (n : ℝ) / 2 ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
  have hb := boppana97_ac0_avgSens_bound hd hs C hwf hdep hlen
  rw [hcomp] at hb
  exact (avgSens_majVec_ge_sqrt hn).trans hb

/-- **Boppana's `MAJORITY` Depth-`d` `AC⁰` Exponential Size Lower Bound:**
`n ^ (1 / (2 * (d - 1))) / 1792 - 1 ≤ Real.logb 2 s`. -/
theorem boppana97_majority_ac0_exp_size_lb {n d s : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hs : 2 ≤ s)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hcomp : C.eval = @majVec n) :
    (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) / 1792 - 1 ≤ Real.logb 2 (s : ℝ) := by
  have hb := boppana97_majority_ac0_size_lb hn hd hs C hwf hdep hlen hcomp
  have hlog_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
  have hB_nn : 0 ≤ 896 * (Real.logb 2 (s : ℝ) + 1) := by linarith
  have hd_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    have h1 : (1 : ℕ) ≤ d - 1 := by omega
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (1792 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
    calc
      Real.sqrt (n : ℝ) ≤ 2 * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by linarith
      _ ≤ (2 : ℝ) ^ (d - 1) * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right h2pow (pow_nonneg hB_nn _)
      _ = (1792 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by rw [← mul_pow]; ring_nf
  have hrpow :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by positivity : (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ))
  have hB2_nn : 0 ≤ 1792 * (Real.logb 2 (s : ℝ) + 1) := by linarith
  have hlhs :
      (Real.sqrt (n : ℝ)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) =
        (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; ring
  have hrhs :
      ((1792 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) =
        1792 * (Real.logb 2 (s : ℝ) + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB2_nn, mul_one_div_cancel (ne_of_gt hd_pos),
      Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  linarith

/-- **Boppana's Fourier `L₂`-Tail Corollary:**
Every well-formed depth-`d` (`2 ≤ d`), size-`s` (`2 ≤ s`) `DeMorganAC0 n` circuit satisfies
`fourierTailWeight C.eval k ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1) / k` for every `1 ≤ k`. -/
theorem boppana97_fourier_tail_corollary {n d s k : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s) :
    fourierTailWeight C.eval k ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) / (k : ℝ) := by
  have h1 := fourierTailWeight_le_avgSens_div C.eval hk
  have h2 := boppana97_ac0_avgSens_bound hd hs C hwf hdep hlen
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact h1.trans (div_le_div_of_nonneg_right h2 hk_nn)

/-! ## Section 3: Matching Upper-Bound Sharpness Witnesses -/

/-- The `w`-variable conjunction `AND_w`. -/
def andAll {w : ℕ} (x : Fin w → Bool) : Bool :=
  decide (∀ i : Fin w, x i = true)

/-- Exact average sensitivity of `AND_w`: `avgSens andAll = w * 2^{-(w - 1)}`. -/
theorem avgSens_andAll (w : ℕ) :
    avgSens (@andAll w) = (w : ℝ) * (2 : ℝ)⁻¹ ^ (w - 1) := by
  let T : Term w := (List.finRange w).map (fun i => ⟨i, true⟩)
  have hnc : T.isContradictory = false := by
    unfold Term.isContradictory
    apply List.any_eq_false.mpr
    intro l₁ hl₁
    obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hl₁
    rw [Bool.not_eq_true]
    apply List.any_eq_false.mpr
    intro l₂ hl₂
    obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hl₂
    simp
  have hvars : T.vars = Finset.univ := by
    ext i
    simp only [Term.vars, Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_map]
    exact ⟨⟨i, true⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
  have heval : ∀ x : Fin w → Bool, andAll x = Term.eval x T := by
    intro x
    unfold andAll Term.eval
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.all_eq_true, T, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, Lit.eval, ↓reduceIte]
  rw [avgSens_congr heval, term_avgSens_eq T hnc, hvars, Finset.card_univ, Fintype.card_fin]

/-- The `m`-tribe, width-`w` disjoint-term DNF `Tribes_{m, w}` on `m * w` variables. -/
def tribesDNF (m w : ℕ) : DNF (m * w) :=
  (List.finRange m).map (fun j =>
    (List.finRange w).map (fun r => ⟨finProdFinEquiv (j, r), true⟩))

/-- The Boolean function computed by `Tribes_{m, w}` on `Fin (m * w) → Bool`. -/
def tribesFn (m w : ℕ) (x : Fin (m * w) → Bool) : Bool :=
  decide (∃ j : Fin m, ∀ r : Fin w, x (finProdFinEquiv (j, r)) = true)

/-- `tribesDNF m w` has `m` terms, width `w`, and evaluates to `tribesFn m w`. -/
theorem tribesDNF_spec (m w : ℕ) :
    (tribesDNF m w).length = m ∧
    (tribesDNF m w).hasWidth w ∧
    ∀ x : Fin (m * w) → Bool, (tribesDNF m w).eval x = tribesFn m w x := by
  refine ⟨by simp [tribesDNF], ?_, ?_⟩
  · intro T hT
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
    simp
  · intro x
    unfold tribesDNF tribesFn DNF.eval Term.eval
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and,
      List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨T, ⟨j, rfl⟩, hall⟩
      refine ⟨j, fun r => ?_⟩
      have hr := hall ⟨finProdFinEquiv (j, r), true⟩
        (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
      simpa [Lit.eval] using hr
    · rintro ⟨j, hj⟩
      refine ⟨(List.finRange w).map (fun r => ⟨finProdFinEquiv (j, r), true⟩), ⟨j, rfl⟩, ?_⟩
      intro l hl
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
      simpa [Lit.eval] using hj r

/-- Exact coordinate influence of `tribesFn m w` (`1 ≤ m`, `1 ≤ w`). -/
theorem coordInf_tribesFn {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) (i : Fin (m * w)) :
    coordInf (tribesFn m w) i =
      (1 / 2 : ℝ) ^ (w - 1) * (1 - (1 / 2 : ℝ) ^ w) ^ (m - 1) := by
  rcases hpair : finProdFinEquiv.symm i with ⟨j₀, r₀⟩
  have hi_eq : finProdFinEquiv (j₀, r₀) = i := by
    rw [← hpair]; exact Equiv.apply_symm_apply finProdFinEquiv i
  let P : (Fin (m * w) → Bool) → Prop :=
    fun x => tribesFn m w (flipBit x i) ≠ tribesFn m w x
  let Q : (Fin m → (Fin w → Bool)) → Prop := fun y =>
    (∀ r : Fin w, r ≠ r₀ → y j₀ r = true) ∧
    (∀ j : Fin m, j ≠ j₀ → ∃ r : Fin w, y j r = false)
  let e : (Fin (m * w) → Bool) ≃ (Fin m → (Fin w → Bool)) :=
    { toFun := fun x j r => x (finProdFinEquiv (j, r))
      invFun := fun y k => y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun x => by
        funext k; dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun y => by funext j r; simp }
  have hPQ : ∀ x : Fin (m * w) → Bool, P x ↔ Q (e x) := by
    intro x
    dsimp only [P, Q, e, Equiv.coe_fn_mk]
    constructor
    · intro hne
      have hother : ∀ j : Fin m, j ≠ j₀ → ∃ r : Fin w, x (finProdFinEquiv (j, r)) = false := by
        intro j hjj
        by_contra hall
        push Not at hall
        have hall' : ∀ r : Fin w, x (finProdFinEquiv (j, r)) = true := fun r =>
          Bool.eq_true_of_not_eq_false (hall r)
        have ht1 : tribesFn m w x = true := decide_eq_true ⟨j, hall'⟩
        have ht2 : tribesFn m w (flipBit x i) = true := by
          refine decide_eq_true ⟨j, fun r => ?_⟩
          have hne_idx : finProdFinEquiv (j, r) ≠ i := by
            rw [← hi_eq]
            intro h
            have := congrArg Prod.fst (finProdFinEquiv.injective h)
            exact hjj this
          rw [flipBit_ne x hne_idx]
          exact hall' r
        exact hne (by rw [ht1, ht2])
      have hself : ∀ r : Fin w, r ≠ r₀ → x (finProdFinEquiv (j₀, r)) = true := by
        intro r hrr
        by_contra hfalse
        have hfb : x (finProdFinEquiv (j₀, r)) = false := Bool.eq_false_iff.mpr hfalse
        have hne_idx : finProdFinEquiv (j₀, r) ≠ i := by
          rw [← hi_eq]
          intro h
          have := congrArg Prod.snd (finProdFinEquiv.injective h)
          exact hrr this
        have hf1 : tribesFn m w x = false := by
          refine decide_eq_false ?_
          rintro ⟨j, hj⟩
          by_cases hjj : j = j₀
          · subst hjj; have := hj r; rw [hfb] at this; cases this
          · obtain ⟨r', hr'⟩ := hother j hjj
            have := hj r'; rw [hr'] at this; cases this
        have hf2 : tribesFn m w (flipBit x i) = false := by
          refine decide_eq_false ?_
          rintro ⟨j, hj⟩
          by_cases hjj : j = j₀
          · subst hjj
            have := hj r
            rw [flipBit_ne x hne_idx, hfb] at this; cases this
          · obtain ⟨r', hr'⟩ := hother j hjj
            have hne' : finProdFinEquiv (j, r') ≠ i := by
              rw [← hi_eq]; intro h
              exact hjj (congrArg Prod.fst (finProdFinEquiv.injective h))
            have := hj r'
            rw [flipBit_ne x hne', hr'] at this; cases this
        exact hne (by rw [hf1, hf2])
      exact ⟨hself, hother⟩
    · rintro ⟨hself, hother⟩
      have hiff_x : tribesFn m w x = x i := by
        cases hxi : x i
        · refine decide_eq_false ?_
          rintro ⟨j, hj⟩
          by_cases hjj : j = j₀
          · subst hjj; have := hj r₀; rw [hi_eq, hxi] at this; cases this
          · obtain ⟨r', hr'⟩ := hother j hjj
            have := hj r'; rw [hr'] at this; cases this
        · refine decide_eq_true ⟨j₀, fun r => ?_⟩
          by_cases hrr : r = r₀
          · subst hrr; rw [hi_eq]; exact hxi
          · exact hself r hrr
      have hiff_f : tribesFn m w (flipBit x i) = !(x i) := by
        cases hxi : x i
        · refine decide_eq_true ⟨j₀, fun r => ?_⟩
          by_cases hrr : r = r₀
          · subst hrr; rw [hi_eq, flipBit_self, hxi]; rfl
          · have hne_idx : finProdFinEquiv (j₀, r) ≠ i := by
              rw [← hi_eq]; intro h
              exact hrr (congrArg Prod.snd (finProdFinEquiv.injective h))
            rw [flipBit_ne x hne_idx]; exact hself r hrr
        · refine decide_eq_false ?_
          rintro ⟨j, hj⟩
          by_cases hjj : j = j₀
          · subst hjj; have := hj r₀; rw [hi_eq, flipBit_self, hxi] at this; cases this
          · obtain ⟨r', hr'⟩ := hother j hjj
            have hne' : finProdFinEquiv (j, r') ≠ i := by
              rw [← hi_eq]; intro h
              exact hjj (congrArg Prod.fst (finProdFinEquiv.injective h))
            have := hj r'; rw [flipBit_ne x hne', hr'] at this; cases this
      rw [hiff_f, hiff_x]
      cases x i <;> decide
  let S_j : Fin m → Finset (Fin w → Bool) := fun j =>
    if j = j₀ then Finset.univ.filter (fun v : Fin w → Bool => ∀ r : Fin w, r ≠ r₀ → v r = true)
    else Finset.univ.filter (fun v : Fin w → Bool => ∃ r : Fin w, v r = false)
  have hcard_j0 : (S_j j₀).card = 2 := by
    have hEq : S_j j₀ =
        Finset.univ.filter (fun v : Fin w → Bool =>
          ∀ r ∈ (Finset.univ.erase r₀ : Finset (Fin w)), v r = true) := by
      simp only [S_j, ↓reduceIte]
      ext v; simp [Finset.mem_erase]
    rw [hEq, card_filter_eq_pow_of_agree (Finset.univ.erase r₀) (fun _ => true) _ (fun _ => Iff.rfl),
      Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
    have : w - (w - 1) = 1 := by omega
    rw [this]; norm_num
  have hcard_ne : ∀ j : Fin m, j ≠ j₀ → (S_j j).card = 2 ^ w - 1 := by
    intro j hjj
    simp only [S_j, hjj, ↓reduceIte]
    have hEq :
        Finset.univ.filter (fun v : Fin w → Bool => ∃ r : Fin w, v r = false) =
          Finset.univ.erase (fun _ : Fin w => true) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
      constructor
      · rintro ⟨r, hr⟩ hfun
        have := congrFun hfun r; rw [hr] at this; cases this
      · intro hne
        by_contra hall; push Not at hall
        exact hne (funext fun r => Bool.eq_true_of_not_eq_false (hall r))
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_boolFun]
  have hcardP : (Finset.univ.filter P).card = 2 * (2 ^ w - 1) ^ (m - 1) := by
    let PiSet : Finset (Fin m → (Fin w → Bool)) :=
      Fintype.piFinset S_j
    have hbij : (Finset.univ.filter P).card = PiSet.card := by
      refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro x hx
        obtain ⟨h1, h2⟩ := (hPQ x).mp (Finset.mem_filter.mp hx).2
        refine Fintype.mem_piFinset.mpr fun j => ?_
        by_cases hjj : j = j₀
        · subst hjj; simp only [S_j, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h1
        · simp only [S_j, hjj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h2 j hjj
      · intro y hy
        have hyS := Fintype.mem_piFinset.mp hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ (e.symm y)).mpr ?_⟩,
          e.apply_symm_apply y⟩
        rw [e.apply_symm_apply]
        refine ⟨?_, ?_⟩
        · have h0 := hyS j₀
          simp only [S_j, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h0
          exact h0
        · intro j hjj
          have hj := hyS j
          simp only [S_j, hjj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj
    rw [hbij, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (S_j j).card) (Finset.mem_univ j₀),
      hcard_j0]
    congr 1
    calc
      ∏ j ∈ Finset.univ.erase j₀, (S_j j).card
          = ∏ _j ∈ Finset.univ.erase j₀, (2 ^ w - 1) :=
            Finset.prod_congr rfl (fun j hj => hcard_ne j (Finset.mem_erase.mp hj).1)
      _ = (2 ^ w - 1) ^ (m - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
  unfold coordInf
  rw [inv_pow, inv_mul_eq_div]
  change ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (m * w) = _
  rw [hcardP]
  have h1le : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
  have hcast_sub : (((2 ^ w - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ w - 1 := by
    rw [Nat.cast_sub h1le]; push_cast; rfl
  have hpow_split : (2 : ℝ) ^ (m * w) = (2 : ℝ) ^ w * ((2 : ℝ) ^ w) ^ (m - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have : m = 1 + (m - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul, Nat.mul_comm (m - 1) w]
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have h2w_split : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  push_cast
  rw [hcast_sub, hpow_split]
  have hsub_div : ((2 : ℝ) ^ w - 1) / (2 : ℝ) ^ w = 1 - (1 / 2 : ℝ) ^ w := by
    rw [sub_div, div_self (ne_of_gt h2w_pos), one_div_pow]
  have hratio : (2 : ℝ) / (2 : ℝ) ^ w = (1 / 2 : ℝ) ^ (w - 1) := by
    rw [h2w_split, one_div_pow]
    field_simp
  calc
    2 * ((2 : ℝ) ^ w - 1) ^ (m - 1) / ((2 : ℝ) ^ w * ((2 : ℝ) ^ w) ^ (m - 1))
        = (2 / (2 : ℝ) ^ w) * (((2 : ℝ) ^ w - 1) / (2 : ℝ) ^ w) ^ (m - 1) := by
          rw [div_pow]; ring
    _ = (1 / 2 : ℝ) ^ (w - 1) * (1 - (1 / 2 : ℝ) ^ w) ^ (m - 1) := by
          rw [hratio, hsub_div]

/-- Exact average sensitivity of `Tribes_{m, w}` (`1 ≤ m`, `1 ≤ w`). -/
theorem avgSens_tribesFn_exact {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    avgSens (tribesFn m w) =
      (m : ℝ) * (w : ℝ) * (1 / 2 : ℝ) ^ (w - 1) * (1 - (1 / 2 : ℝ) ^ w) ^ (m - 1) := by
  rw [avgSens_eq_sum_inf]
  simp_rw [coordInf_tribesFn hm hw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- **Depth-2 Sharpness Witness (`Tribes`):**
For every width `w ≥ 1`, `tribesDNF (2 ^ w) w` is a width-`w`, size-`s = 2 ^ w` DNF whose average
sensitivity satisfies `(2 / 3) * Real.logb 2 s ≤ avgSens (tribesFn (2 ^ w) w)`, matching Boppana's
depth-2 `O(log s)` and width-`w` bounds up to a constant factor. -/
theorem avgSens_tribes_sharp {w : ℕ} (hw : 1 ≤ w) :
    (2 / 3 : ℝ) * Real.logb 2 ((2 ^ w : ℕ) : ℝ) ≤ avgSens (tribesFn (2 ^ w) w) := by
  have hm : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
  have hm2 : 2 ≤ 2 ^ w := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  rw [avgSens_tribesFn_exact hm hw]
  set M : ℕ := 2 ^ w
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm2
  have hMm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have h1m : 1 - (1 / 2 : ℝ) ^ w = ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
    have hMcast : (M : ℝ) = (2 : ℝ) ^ w := by simp [M]
    have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; simp
    rw [hsub, sub_div, div_self (by linarith), hMcast, one_div_pow]
  have hinv_le : ((1 - (1 / 2 : ℝ) ^ w) ^ (M - 1))⁻¹ ≤ Real.exp 1 := by
    rw [h1m, ← inv_pow, inv_div]
    have hstep : (M : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((M - 1 : ℕ) : ℝ)) := by
      have hEq : (M : ℝ) / ((M - 1 : ℕ) : ℝ) = 1 / ((M - 1 : ℕ) : ℝ) + 1 := by
        have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub hm]; simp
        have hne : (M : ℝ) - 1 ≠ 0 := by linarith
        rw [hsub]
        field_simp
        ring
      rw [hEq]
      exact Real.add_one_le_exp _
    calc
      ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) ^ (M - 1)
          ≤ (Real.exp (1 / ((M - 1 : ℕ) : ℝ))) ^ (M - 1) :=
            pow_le_pow_left₀ (by positivity) hstep (M - 1)
      _ = Real.exp (((M - 1 : ℕ) : ℝ) * (1 / ((M - 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel (ne_of_gt hMm1_pos)]
  have hexp3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hpow_pos : 0 < (1 - (1 / 2 : ℝ) ^ w) ^ (M - 1) := by
    rw [h1m]; positivity
  have hthird : (1 / 3 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ w) ^ (M - 1) := by
    have hle3 : ((1 - (1 / 2 : ℝ) ^ w) ^ (M - 1))⁻¹ ≤ 3 := hinv_le.trans hexp3
    have h1 := one_div_le_one_div_of_le (inv_pos.mpr hpow_pos) hle3
    simpa only [one_div, inv_inv] using h1
  have hlog : Real.logb 2 ((M : ℕ) : ℝ) = (w : ℝ) := by
    have hMcast : ((M : ℕ) : ℝ) = (2 : ℝ) ^ w := by simp [M]
    rw [hMcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hMw : (M : ℝ) * (1 / 2 : ℝ) ^ (w - 1) = 2 := by
    have hMcast : (M : ℝ) = 2 * (2 : ℝ) ^ (w - 1) := by
      have : w = (w - 1) + 1 := by omega
      simp only [M, Nat.cast_pow, Nat.cast_ofNat]
      conv_lhs => rw [this, pow_succ']
    rw [hMcast, one_div_pow]
    field_simp
  rw [hlog]
  calc
    (2 / 3 : ℝ) * (w : ℝ) = 2 * (w : ℝ) * (1 / 3 : ℝ) := by ring
    _ ≤ 2 * (w : ℝ) * (1 - (1 / 2 : ℝ) ^ w) ^ (M - 1) :=
          mul_le_mul_of_nonneg_left hthird (by positivity)
    _ = (M : ℝ) * (w : ℝ) * (1 / 2 : ℝ) ^ (w - 1) * (1 - (1 / 2 : ℝ) ^ w) ^ (M - 1) := by
          have : (M : ℝ) * (w : ℝ) * (1 / 2 : ℝ) ^ (w - 1) = 2 * (w : ℝ) := by
            calc
              (M : ℝ) * (w : ℝ) * (1 / 2 : ℝ) ^ (w - 1)
                  = ((M : ℝ) * (1 / 2 : ℝ) ^ (w - 1)) * (w : ℝ) := by ring
              _ = 2 * (w : ℝ) := by rw [hMw]
          rw [this]

/-- Shift wire indices by `+ off` and remap variables along `f` in a `DMGate`. -/
def dmGateShift {n m : ℕ} (f : Fin n → Fin m) (off : ℕ) : DMGate n → DMGate m
  | .lit l => .lit ⟨f l.var, l.pos⟩
  | .const b => .const b
  | .andGate cs => .andGate (cs.map (· + off))
  | .orGate cs => .orGate (cs.map (· + off))

/-- Helper: `dmEvalGates` on an appended shifted gate list agrees with `dmEvalGates` on the
unshifted list evaluated at `x ∘ f`. -/
private theorem dmEvalGates_append_shift {n m : ℕ} (f : Fin n → Fin m) (x : Fin m → Bool) :
    ∀ (gs : List (DMGate n)) (pre : List Bool) (prev : List Bool),
      (∀ k (hk : k < gs.length), (gs[k]'hk).valid (prev.length + k) = true) →
      dmEvalGates x (gs.map (dmGateShift f pre.length)) (pre ++ prev) =
        pre ++ dmEvalGates (x ∘ f) gs prev
  | [], pre, prev, _ => rfl
  | g :: gs, pre, prev, hval => by
      have hg0 : g.valid prev.length = true := by
        simpa using hval 0 (Nat.zero_lt_succ _)
      have hgeval : (dmGateShift f pre.length g).eval x (pre ++ prev) = g.eval (x ∘ f) prev := by
        cases g with
        | lit l => rfl
        | const b => rfl
        | andGate cs =>
            simp only [dmGateShift, DMGate.eval, List.all_map]
            apply list_all_congr_pred
            intro i hi
            have hilt : i < prev.length := of_decide_eq_true (List.all_eq_true.mp hg0 i hi)
            simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
              Nat.add_comm i pre.length]
            rw [List.getElem?_append_right (Nat.le_add_right pre.length i),
              Nat.add_sub_cancel_left]
        | orGate cs =>
            simp only [dmGateShift, DMGate.eval, List.any_map]
            apply list_any_congr_pred
            intro i hi
            have hilt : i < prev.length := of_decide_eq_true (List.all_eq_true.mp hg0 i hi)
            simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
              Nat.add_comm i pre.length]
            rw [List.getElem?_append_right (Nat.le_add_right pre.length i),
              Nat.add_sub_cancel_left]
      simp only [List.map_cons, dmEvalGates, List.foldl_cons, hgeval, List.append_assoc]
      apply dmEvalGates_append_shift f x gs pre (prev ++ [g.eval (x ∘ f) prev])
      intro k hk
      have h1 := hval (k + 1) (Nat.succ_lt_succ hk)
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 k] using h1

/-- Helper: `dmDepths` on an appended shifted gate list agrees with `dmDepths` on the unshifted
list. -/
private theorem dmDepths_append_shift {n m : ℕ} (f : Fin n → Fin m) :
    ∀ (gs : List (DMGate n)) (pre : List ℕ) (prev : List ℕ),
      (∀ k (hk : k < gs.length), (gs[k]'hk).valid (prev.length + k) = true) →
      (gs.map (dmGateShift f pre.length)).foldl (fun ds g => ds ++ [dmGateDepth ds g]) (pre ++ prev) =
        pre ++ gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) prev
  | [], pre, prev, _ => rfl
  | g :: gs, pre, prev, hval => by
      have hg0 : g.valid prev.length = true := by
        simpa using hval 0 (Nat.zero_lt_succ _)
      have hgd : dmGateDepth (pre ++ prev) (dmGateShift f pre.length g) = dmGateDepth prev g := by
        have hfold : ∀ (cs : List ℕ) (init : ℕ),
            (∀ i ∈ cs, i < prev.length) →
            (cs.map (· + pre.length)).foldl (fun acc i => max acc ((pre ++ prev).getD i 0)) init =
              cs.foldl (fun acc i => max acc (prev.getD i 0)) init := by
          intro cs
          induction cs with
          | nil => intro init _; rfl
          | cons i cs ih =>
              intro init hcs
              simp only [List.map_cons, List.foldl_cons]
              have hget : (pre ++ prev).getD (i + pre.length) 0 = prev.getD i 0 := by
                simp only [List.getD_eq_getElem?_getD, Nat.add_comm i pre.length]
                rw [List.getElem?_append_right (Nat.le_add_right pre.length i),
                  Nat.add_sub_cancel_left]
              rw [hget]
              exact ih _ (fun j hj => hcs j (List.mem_cons_of_mem i hj))
        cases g with
        | lit _ => rfl
        | const _ => rfl
        | andGate cs =>
            simp only [dmGateShift, dmGateDepth]
            congr 1
            exact hfold cs 0 (fun i hi => of_decide_eq_true (List.all_eq_true.mp hg0 i hi))
        | orGate cs =>
            simp only [dmGateShift, dmGateDepth]
            congr 1
            exact hfold cs 0 (fun i hi => of_decide_eq_true (List.all_eq_true.mp hg0 i hi))
      simp only [List.map_cons, List.foldl_cons, hgd, List.append_assoc]
      apply dmDepths_append_shift f gs pre (prev ++ [dmGateDepth prev g])
      intro k hk
      have h1 := hval (k + 1) (Nat.succ_lt_succ hk)
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 k] using h1

/-- Multi-block parity decomposition: parity on `b * m` variables equals parity of the `b`
block parities. -/
theorem parityVec_mul (b m : ℕ) (x : Fin (b * m) → Bool) :
    parityVec x =
      parityVec (fun j : Fin b => parityVec (fun r : Fin m => x (finProdFinEquiv (j, r)))) := by
  unfold parityVec
  let S : Finset (Fin (b * m)) := Finset.univ.filter (fun i => x i = true)
  let B : Fin b → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun r => x (finProdFinEquiv (j, r)) = true)
  have hcard : S.card = ∑ j : Fin b, (B j).card := by
    have hbij : S.card = (Finset.univ.sigma B).card := by
      refine Finset.card_bij (fun i _ => ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2⟩)
        ?_ ?_ ?_
      · intro i hi
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hpair : finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) = i := by
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        rw [hpair]
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        have h1 : (finProdFinEquiv.symm i₁).1 = (finProdFinEquiv.symm i₂).1 := congrArg Sigma.fst h
        have h2 : (finProdFinEquiv.symm i₁).2 = (finProdFinEquiv.symm i₂).2 :=
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have hp : finProdFinEquiv.symm i₁ = finProdFinEquiv.symm i₂ := Prod.ext h1 h2
        exact finProdFinEquiv.symm.injective hp
      · intro p hp
        refine ⟨finProdFinEquiv (p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        · cases p; simp
    rw [hbij, Finset.card_sigma]
  let O : Finset (Fin b) := Finset.univ.filter (fun j => (B j).card % 2 = 1)
  have hmod : (∑ j : Fin b, (B j).card) % 2 = O.card % 2 := by
    have hsum : ∀ (T : Finset (Fin b)),
        (∑ j ∈ T, (B j).card) % 2 = (T.filter (fun j => (B j).card % 2 = 1)).card % 2 := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          by_cases hp : (B a).card % 2 = 1
          · have hna : a ∉ s.filter (fun j => (B j).card % 2 = 1) :=
              fun h => ha (Finset.mem_filter.mp h).1
            simp only [hp, ↓reduceIte, Finset.card_insert_of_notMem hna]
            omega
          · simp only [hp, ↓reduceIte]
            omega
    exact hsum Finset.univ
  show decide (S.card % 2 = 1) = decide ((Finset.univ.filter (fun j : Fin b =>
    decide ((B j).card % 2 = 1) = true)).card % 2 = 1)
  have hOeq : Finset.univ.filter (fun j : Fin b => decide ((B j).card % 2 = 1) = true) = O := by
    ext j; simp [O]
  rw [hOeq, hcard, hmod]

/-- Intermediate alternating-top DAG stage used to construct optimal-size depth-`d` `AC⁰` circuits
for `PARITY` on `b ^ (k + 1)` variables. -/
structure ParityStage (n : ℕ) where
  gates : List (DMGate n)
  posOr : List ℕ
  negOr : List ℕ
  posAnd : List ℕ
  negAnd : List ℕ

/-- Invariant satisfied by a `ParityStage n` at depth parameter `d_mid` (`≥ 1`). -/
def ParityStage.Valid {n : ℕ} (S : ParityStage n) (d_mid : ℕ) : Prop :=
  (∀ k (hk : k < S.gates.length), (S.gates[k]'hk).valid k = true) ∧
  (∀ d ∈ dmDepths S.gates, d ≤ d_mid) ∧
  (∀ i ∈ S.posOr, i < S.gates.length) ∧
  (∀ i ∈ S.negOr, i < S.gates.length) ∧
  (∀ i ∈ S.posAnd, i < S.gates.length) ∧
  (∀ i ∈ S.negAnd, i < S.gates.length) ∧
  (∀ x : Fin n → Bool,
    (S.posOr.any (fun i => (dmEvalGates x S.gates []).getD i false) = parityVec x) ∧
    (S.negOr.any (fun i => (dmEvalGates x S.gates []).getD i false) = !(parityVec x)) ∧
    (S.posAnd.all (fun i => (dmEvalGates x S.gates []).getD i false) = parityVec x) ∧
    (S.negAnd.all (fun i => (dmEvalGates x S.gates []).getD i false) = !(parityVec x)))

/-- All assignments `a : Fin b → Bool`, enumerated as a list of length `2 ^ b`. -/
noncomputable def allBoolAssigns (b : ℕ) : List (Fin b → Bool) :=
  (Finset.univ : Finset (Fin b → Bool)).toList

/-- Length of `allBoolAssigns b` is `2 ^ b`. -/
private theorem allBoolAssigns_length (b : ℕ) : (allBoolAssigns b).length = 2 ^ b := by
  unfold allBoolAssigns
  rw [Finset.length_toList, Finset.card_univ, card_boolFun]

/-- Every assignment `a : Fin b → Bool` occurs in `allBoolAssigns b`. -/
private theorem mem_allBoolAssigns {b : ℕ} (a : Fin b → Bool) : a ∈ allBoolAssigns b :=
  Finset.mem_toList.mpr (Finset.mem_univ a)

/-- Wire-index list selecting `off + idx` for every assignment `a` in `allBoolAssigns b` with
`parityVec a = want`. -/
noncomputable def parityWireList (b off : ℕ) (want : Bool) : List ℕ :=
  (List.finRange (allBoolAssigns b).length).filterMap fun idx =>
    if parityVec ((allBoolAssigns b)[idx.val]'idx.isLt) == want then some (off + idx.val)
    else none

/-- Exact membership characterization of `parityWireList b off want`. -/
private theorem mem_parityWireList_iff {b off : ℕ} {want : Bool} {i : ℕ} :
    i ∈ parityWireList b off want ↔
      ∃ (idx : ℕ) (hidx : idx < (allBoolAssigns b).length),
        i = off + idx ∧ parityVec ((allBoolAssigns b)[idx]'hidx) = want := by
  unfold parityWireList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨idx, hidx⟩, _, hres⟩
    cases hp : (parityVec ((allBoolAssigns b)[idx]'hidx) == want) <;> simp [hp] at hres
    exact ⟨idx, hidx, hres.symm, beq_iff_eq.mp hp⟩
  · rintro ⟨idx, hidx, rfl, hp⟩
    refine ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩
    simp [hp]

/-- Shared specification for the 4 wire lists (`posOr`, `negOr`, `posAnd`, `negAnd`) given
exact minterm (`and`) and maxterm (`or`) wire evaluators at offsets `off` and `off + 2^b`. -/
private theorem parityWireList_quad_spec {b off : ℕ} (evalWire : ℕ → Bool) (bx : Fin b → Bool)
    (hand : ∀ idx (hidx : idx < (allBoolAssigns b).length),
      evalWire (off + idx) = decide (bx = (allBoolAssigns b)[idx]'hidx))
    (hor : ∀ idx (hidx : idx < (allBoolAssigns b).length),
      evalWire (off + (allBoolAssigns b).length + idx) =
        decide (bx ≠ (allBoolAssigns b)[idx]'hidx)) :
    (parityWireList b off true).any evalWire = parityVec bx ∧
    (parityWireList b off false).any evalWire = !(parityVec bx) ∧
    (parityWireList b (off + (allBoolAssigns b).length) false).all evalWire = parityVec bx ∧
    (parityWireList b (off + (allBoolAssigns b).length) true).all evalWire = !(parityVec bx) := by
  obtain ⟨idx_x, hidx_x, hget_x⟩ := List.getElem_of_mem (mem_allBoolAssigns bx)
  have hany : ∀ want : Bool,
      (parityWireList b off want).any evalWire = (parityVec bx == want) := by
    intro want
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨i, hi, hev⟩
      obtain ⟨idx, hidx, rfl, hp⟩ := mem_parityWireList_iff.mp hi
      rw [hand idx hidx] at hev
      have hxa : bx = (allBoolAssigns b)[idx]'hidx := of_decide_eq_true hev
      rwa [hxa]
    · intro hp
      refine ⟨off + idx_x, mem_parityWireList_iff.mpr ⟨idx_x, hidx_x, rfl, by rwa [hget_x]⟩, ?_⟩
      rw [hand idx_x hidx_x, hget_x]; simp
  have hall : ∀ want : Bool,
      (parityWireList b (off + (allBoolAssigns b).length) want).all evalWire =
        !(parityVec bx == want) := by
    intro want
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · intro h heq
      have hi : off + (allBoolAssigns b).length + idx_x ∈
          parityWireList b (off + (allBoolAssigns b).length) want :=
        mem_parityWireList_iff.mpr ⟨idx_x, hidx_x, rfl, by rwa [hget_x]⟩
      have hev := h _ hi
      rw [hor idx_x hidx_x, hget_x] at hev
      simp at hev
    · intro hne i hi
      obtain ⟨idx, hidx, rfl, hp⟩ := mem_parityWireList_iff.mp hi
      rw [hor idx hidx]
      refine decide_eq_true (fun hxa => hne ?_)
      rw [hxa, hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hany true
  · rw [hany false]; cases parityVec bx <;> decide
  · rw [hall false]; cases parityVec bx <;> decide
  · rw [hall true]; cases parityVec bx <;> decide

/-- Base stage (`k = 0`, `n = b`): `2 * b` literal wires + `2 ^ b` AND-minterms + `2 ^ b`
OR-maxterms (depth `≤ 1`, size `2 * b + 2 * 2 ^ b`). -/
noncomputable def parityStageBase (b : ℕ) : ParityStage b :=
  let assigns := allBoolAssigns b
  let posLits : List (DMGate b) := (List.finRange b).map (fun i => DMGate.lit ⟨i, true⟩)
  let negLits : List (DMGate b) := (List.finRange b).map (fun i => DMGate.lit ⟨i, false⟩)
  let andGates : List (DMGate b) := assigns.map fun a =>
    DMGate.andGate ((List.finRange b).map fun i => if a i then i.val else b + i.val)
  let orGates : List (DMGate b) := assigns.map fun a =>
    DMGate.orGate ((List.finRange b).map fun i => if a i then b + i.val else i.val)
  { gates := posLits ++ negLits ++ andGates ++ orGates
    posOr := parityWireList b (2 * b) true
    negOr := parityWireList b (2 * b) false
    posAnd := parityWireList b (2 * b + assigns.length) false
    negAnd := parityWireList b (2 * b + assigns.length) true }

/-- Helper: appending a layer of depth-`≤ d + 1` gates whose children all lie in `pre`. -/
private theorem dmEvalGates_append_layer {n : ℕ} (x : Fin n → Bool) (pre : List Bool)
    (gs : List (DMGate n)) (hval : ∀ g ∈ gs, g.valid pre.length = true) :
    dmEvalGates x gs pre = pre ++ gs.map (fun g => g.eval x pre) := by
  induction gs using List.reverseRecOn with
  | nil => simp [dmEvalGates]
  | append_singleton gs' g ih =>
      have ih' := ih (fun g' hg' => hval g' (List.mem_append_left _ hg'))
      have hgv := hval g (List.mem_append_right _ List.mem_cons_self)
      have hgeval : g.eval x (pre ++ gs'.map (fun g' => g'.eval x pre)) = g.eval x pre := by
        cases g with
        | lit _ => rfl
        | const _ => rfl
        | andGate cs =>
            simp only [DMGate.eval]
            apply list_all_congr_pred
            intro i hi
            have hilt : i < pre.length := of_decide_eq_true (List.all_eq_true.mp hgv i hi)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
        | orGate cs =>
            simp only [DMGate.eval]
            apply list_any_congr_pred
            intro i hi
            have hilt : i < pre.length := of_decide_eq_true (List.all_eq_true.mp hgv i hi)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
      unfold dmEvalGates
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change dmEvalGates x gs' pre ++ [g.eval x (dmEvalGates x gs' pre)] = _
      rw [ih', hgeval, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

/-- Helper: `dmDepths` when appending a layer of gates whose children all lie in `pre` with
depth `≤ d`. -/
private theorem dmDepths_append_layer {n : ℕ} (pre : List ℕ) (d : ℕ)
    (hpre : ∀ x ∈ pre, x ≤ d) (gs : List (DMGate n))
    (hval : ∀ g ∈ gs, g.valid pre.length = true) :
    ∀ x ∈ gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) pre, x ≤ d + 1 := by
  have hgen : ∀ (gs' : List (DMGate n)) (acc : List ℕ),
      pre.length ≤ acc.length →
      (∀ i, i < pre.length → acc.getD i 0 ≤ d) →
      (∀ x ∈ acc, x ≤ d + 1) →
      (∀ g ∈ gs', g.valid pre.length = true) →
      ∀ x ∈ gs'.foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc, x ≤ d + 1 := by
    intro gs'
    induction gs' with
    | nil => intro acc _ _ hacc _; exact hacc
    | cons g gs' ih =>
        intro acc hlen hpre_acc hacc hgs'
        simp only [List.foldl_cons]
        have hgv := hgs' g List.mem_cons_self
        have hgd : dmGateDepth acc g ≤ d + 1 := by
          have hfold : ∀ (cs : List ℕ), (∀ i ∈ cs, i < pre.length) →
              cs.foldl (fun m i => max m (acc.getD i 0)) 0 ≤ d := by
            intro cs hcs
            have h1 := list_foldl_max_le_iff (cs.map (fun i => acc.getD i 0)) 0 d
            have hmap : cs.foldl (fun m i => max m (acc.getD i 0)) 0 =
                (cs.map (fun i => acc.getD i 0)).foldl max 0 := by
              rw [List.foldl_map]
            rw [hmap, h1]
            refine ⟨Nat.zero_le d, fun v hv => ?_⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
            exact hpre_acc i (hcs i hi)
          cases g with
          | lit _ | const _ => simp [dmGateDepth]
          | andGate cs =>
              simp only [dmGateDepth]
              have := hfold cs (fun i hi => of_decide_eq_true (List.all_eq_true.mp hgv i hi))
              omega
          | orGate cs =>
              simp only [dmGateDepth]
              have := hfold cs (fun i hi => of_decide_eq_true (List.all_eq_true.mp hgv i hi))
              omega
        apply ih (acc ++ [dmGateDepth acc g]) (by simp; omega)
        · intro i hi
          have hilt : i < acc.length := lt_of_lt_of_le hi hlen
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
          exact hpre_acc i hi
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hacc x h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hgd
        · intro g' hg'; exact hgs' g' (List.mem_cons_of_mem g hg')
  apply hgen gs pre le_rfl
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hpre _ (List.getElem_mem hi)
  · intro x hx; exact (hpre x hx).trans (Nat.le_succ d)
  · exact hval

/-- Correctness, depth `≤ 1`, and size `2 * b + 2 * 2 ^ b` of `parityStageBase b`. -/
private theorem parityStageBase_spec (b : ℕ) :
    (parityStageBase b).gates.length = 2 * b + 2 * 2 ^ b ∧
    (parityStageBase b).Valid 1 := by
  let assigns := allBoolAssigns b
  let posLits : List (DMGate b) := (List.finRange b).map (fun i => DMGate.lit ⟨i, true⟩)
  let negLits : List (DMGate b) := (List.finRange b).map (fun i => DMGate.lit ⟨i, false⟩)
  let lits := posLits ++ negLits
  let andGates : List (DMGate b) := assigns.map fun a =>
    DMGate.andGate ((List.finRange b).map fun i => if a i then i.val else b + i.val)
  let orGates : List (DMGate b) := assigns.map fun a =>
    DMGate.orGate ((List.finRange b).map fun i => if a i then b + i.val else i.val)
  let layer := andGates ++ orGates
  have hlits_len : lits.length = 2 * b := by simp [lits, posLits, negLits]; omega
  have hand_len : andGates.length = 2 ^ b := by simp [andGates, assigns, allBoolAssigns_length]
  have hor_len : orGates.length = 2 ^ b := by simp [orGates, assigns, allBoolAssigns_length]
  have hgates_eq : (parityStageBase b).gates = lits ++ layer := by
    simp [parityStageBase, lits, layer, posLits, negLits, andGates, orGates, assigns,
      List.append_assoc]
  have hlen : (parityStageBase b).gates.length = 2 * b + 2 * 2 ^ b := by
    rw [hgates_eq, List.length_append, hlits_len, show layer.length = andGates.length + orGates.length
      from List.length_append, hand_len, hor_len]; omega
  have hlayer_val : ∀ g ∈ layer, g.valid (2 * b) = true := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      simp only [DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply,
        decide_eq_true_eq]
      intro i _; cases a i <;> simp <;> omega
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
      simp only [DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply,
        decide_eq_true_eq]
      intro i _; cases a i <;> simp <;> omega
  have hlits_val : ∀ g ∈ lits, g.valid 0 = true := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; rfl
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2; rfl
  have hvalid_gates : ∀ k (hk : k < (parityStageBase b).gates.length),
      ((parityStageBase b).gates[k]'hk).valid k = true := by
    intro k hk
    have hk' : k < (lits ++ layer).length := by rwa [← hgates_eq]
    rw [show (parityStageBase b).gates[k]'hk = (lits ++ layer)[k]'hk' by congr 1]
    by_cases hkl : k < lits.length
    · rw [List.getElem_append_left hkl]
      have hg := hlits_val _ (List.getElem_mem hkl)
      cases h : lits[k]'hkl <;> simp_all [DMGate.valid]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
      have hkl' : k - lits.length < layer.length := by simp at hk'; omega
      have hgv := hlayer_val _ (List.getElem_mem hkl')
      have hge : 2 * b ≤ k := by omega
      cases h : layer[k - lits.length]'hkl' with
      | lit _ | const _ => rfl
      | andGate cs =>
          rw [h] at hgv
          simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hgv ⊢
          intro i hi; exact lt_of_lt_of_le (hgv i hi) hge
      | orGate cs =>
          rw [h] at hgv
          simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hgv ⊢
          intro i hi; exact lt_of_lt_of_le (hgv i hi) hge
  have hdepth : ∀ d ∈ dmDepths (parityStageBase b).gates, d ≤ 1 := by
    rw [hgates_eq]
    unfold dmDepths
    rw [List.foldl_append]
    have hlits_d0 : ∀ d ∈ lits.foldl (fun ds g => ds ++ [dmGateDepth ds g]) [], d ≤ 0 := by
      have haux : ∀ (gs : List (DMGate b)) (acc : List ℕ),
          (∀ d ∈ acc, d ≤ 0) → (∀ g ∈ gs, ∃ l, g = DMGate.lit l) →
          ∀ d ∈ gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc, d ≤ 0 := by
        intro gs
        induction gs with
        | nil => intro acc h _; exact h
        | cons g gs ih =>
            intro acc hacc hgs
            simp only [List.foldl_cons]
            obtain ⟨l, rfl⟩ := hgs g List.mem_cons_self
            apply ih _ _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
            intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hacc d h1
            · simp [dmGateDepth] at h2; omega
      apply haux lits [] (by simp)
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; exact ⟨_, rfl⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2; exact ⟨_, rfl⟩
    have hlits_dlen : (lits.foldl (fun ds g => ds ++ [dmGateDepth ds g]) []).length = 2 * b := by
      have := dmDepths_length lits
      unfold dmDepths at this
      omega
    exact dmDepths_append_layer _ 0 hlits_d0 layer (by rw [hlits_dlen]; exact hlayer_val)
  refine ⟨hlen, hvalid_gates, hdepth, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen]; omega
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen]; omega
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen, allBoolAssigns_length]; omega
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen, allBoolAssigns_length]; omega
  · intro x
    let pre := dmEvalGates x lits []
    have hpre_len : pre.length = 2 * b := by
      simp [pre, dmEvalGates_length, hlits_len]
    have hpre_eq : pre = (List.finRange b).map x ++ (List.finRange b).map (fun i => !(x i)) := by
      have h1 := dmEvalGates_append_layer x [] lits hlits_val
      simp only [pre, h1, List.nil_append, lits, List.map_append, posLits, negLits, List.map_map]
      congr 1
    have hpre_pos : ∀ i : Fin b, pre.getD i.val false = x i := by
      intro i
      rw [hpre_eq]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp : i.val < ((List.finRange b).map x).length),
        List.getElem?_map, List.getElem?_eq_getElem (by simp : i.val < (List.finRange b).length),
        List.getElem_finRange, Option.map_some, Option.getD_some]
      rfl
    have hpre_neg : ∀ i : Fin b, pre.getD (b + i.val) false = !(x i) := by
      intro i
      rw [hpre_eq]
      have hlen1 : ((List.finRange b).map x).length = b := by simp
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem (by simp : i.val < (List.finRange b).length),
        List.getElem_finRange, Option.map_some, Option.getD_some]
      rfl
    have heval_all : dmEvalGates x (parityStageBase b).gates [] =
        pre ++ layer.map (fun g => g.eval x pre) := by
      rw [hgates_eq]
      unfold dmEvalGates
      rw [List.foldl_append]
      exact dmEvalGates_append_layer x pre layer (by rw [hpre_len]; exact hlayer_val)
    have hand_at : ∀ idx (hidx : idx < assigns.length),
        (dmEvalGates x (parityStageBase b).gates []).getD (2 * b + idx) false =
          decide (x = assigns[idx]'hidx) := by
      intro idx hidx
      rw [heval_all]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hpre_len, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_append_left (by simp [andGates, hidx]),
        List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.map_some,
        Option.getD_some]
      simp only [DMGate.eval, List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_finRange, Function.comp_apply, true_implies,
        decide_eq_true_eq, funext_iff]
      constructor
      · intro h i
        have hi := h i
        cases ha : (assigns[idx]'hidx) i
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, hpre_neg] at hi
          cases hx : x i <;> simp_all
        · simp only [ha, ↓reduceIte, hpre_pos] at hi
          exact hi
      · intro h i
        cases ha : (assigns[idx]'hidx) i
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, hpre_neg, h i]; rfl
        · simp only [ha, ↓reduceIte, hpre_pos, h i]
    have hor_at : ∀ idx (hidx : idx < assigns.length),
        (dmEvalGates x (parityStageBase b).gates []).getD (2 * b + assigns.length + idx) false =
          decide (x ≠ assigns[idx]'hidx) := by
      intro idx hidx
      rw [heval_all]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hpre_len,
        show 2 * b + assigns.length + idx - 2 * b = assigns.length + idx by omega,
        List.getElem?_map, List.getElem?_append_right (by simp [andGates]),
        show assigns.length + idx - andGates.length = idx by simp [andGates],
        List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.map_some,
        Option.getD_some]
      simp only [DMGate.eval, List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, Function.comp_apply, true_and,
        decide_eq_true_eq, ne_eq, funext_iff, not_forall]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        cases ha : (assigns[idx]'hidx) i
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, hpre_pos] at hi
          rw [hi]; decide
        · simp only [ha, ↓reduceIte, hpre_neg] at hi
          cases hx : x i <;> simp_all
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        cases ha : (assigns[idx]'hidx) i
        · simp only [Bool.false_eq_true, ↓reduceIte, hpre_pos]
          cases hx : x i <;> simp_all
        · simp only [↓reduceIte, hpre_neg]
          cases hx : x i <;> simp_all
    exact parityWireList_quad_spec
      (fun i => (dmEvalGates x (parityStageBase b).gates []).getD i false) x hand_at hor_at

/-- Inductive stage step (`b` blocks of size `m` -> `b * m` variables): merges top `AND`/`OR`
layers so gate depth increases by only `+ 1` while adding `2 * 2 ^ b` gates. -/
noncomputable def parityStageStep (b m : ℕ) (S : ParityStage m) : ParityStage (b * m) :=
  let L := S.gates.length
  let blockGates : List (DMGate (b * m)) :=
    (List.finRange b).flatMap fun j =>
      S.gates.map (dmGateShift (fun r : Fin m => finProdFinEquiv (j, r)) (j.val * L))
  let assigns := allBoolAssigns b
  let off0 := b * L
  let andGates : List (DMGate (b * m)) := assigns.map fun a =>
    DMGate.andGate ((List.finRange b).flatMap fun j =>
      (if a j then S.posAnd else S.negAnd).map (· + j.val * L))
  let orGates : List (DMGate (b * m)) := assigns.map fun a =>
    DMGate.orGate ((List.finRange b).flatMap fun j =>
      (if a j then S.negOr else S.posOr).map (· + j.val * L))
  { gates := blockGates ++ andGates ++ orGates
    posOr := parityWireList b off0 true
    negOr := parityWireList b off0 false
    posAnd := parityWireList b (off0 + assigns.length) false
    negAnd := parityWireList b (off0 + assigns.length) true }

/-- Correctness, depth `≤ d_mid + 1`, and size `b * S.gates.length + 2 * 2 ^ b` of
`parityStageStep b m S`. -/
private theorem parityStageStep_spec (b m d_mid : ℕ) (S : ParityStage m)
    (hS : S.Valid d_mid) :
    (parityStageStep b m S).gates.length = b * S.gates.length + 2 * 2 ^ b ∧
    (parityStageStep b m S).Valid (d_mid + 1) := by
  obtain ⟨hSval, hSdep, hSposOr, hSnegOr, hSposAnd, hSnegAnd, hSeval⟩ := hS
  let L := S.gates.length
  let blockOf : Fin b → List (DMGate (b * m)) := fun j =>
    S.gates.map (dmGateShift (fun r : Fin m => finProdFinEquiv (j, r)) (j.val * L))
  let blockGates : List (DMGate (b * m)) := (List.finRange b).flatMap blockOf
  let assigns := allBoolAssigns b
  let andGates : List (DMGate (b * m)) := assigns.map fun a =>
    DMGate.andGate ((List.finRange b).flatMap fun j =>
      (if a j then S.posAnd else S.negAnd).map (· + j.val * L))
  let orGates : List (DMGate (b * m)) := assigns.map fun a =>
    DMGate.orGate ((List.finRange b).flatMap fun j =>
      (if a j then S.negOr else S.posOr).map (· + j.val * L))
  let layer := andGates ++ orGates
  have htake_all : (List.finRange b).take b = List.finRange b :=
    List.take_of_length_le (by simp)
  have hpref_len : ∀ k (hk : k ≤ b),
      (((List.finRange b).take k).flatMap blockOf).length = k * L := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
          Option.toList_some, List.flatMap_append, List.length_append, ih (by omega),
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp [blockOf, L, Nat.succ_mul]
  have hbg_len : blockGates.length = b * L := by
    have h := hpref_len b le_rfl
    rwa [htake_all] at h
  have hand_len : andGates.length = 2 ^ b := by simp [andGates, assigns, allBoolAssigns_length]
  have hor_len : orGates.length = 2 ^ b := by simp [orGates, assigns, allBoolAssigns_length]
  have hgates_eq : (parityStageStep b m S).gates = blockGates ++ layer := by
    simp [parityStageStep, blockGates, blockOf, layer, andGates, orGates, assigns, L,
      List.append_assoc]
  have hlen : (parityStageStep b m S).gates.length = b * L + 2 * 2 ^ b := by
    rw [hgates_eq, List.length_append, hbg_len,
      show layer.length = andGates.length + orGates.length from List.length_append,
      hand_len, hor_len]; omega
  -- Evaluate and compute depths across prefix blocks by induction on `k ≤ b`.
  have hbg_eval_pref : ∀ (x : Fin (b * m) → Bool) (k : ℕ) (hk : k ≤ b),
      dmEvalGates x (((List.finRange b).take k).flatMap blockOf) [] =
        ((List.finRange b).take k).flatMap fun j =>
          dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates [] := by
    intro x k
    induction k with
    | zero => intro _; simp [dmEvalGates]
    | succ k ih =>
        intro hk
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
          Option.toList_some, List.getElem_finRange, Fin.cast_mk, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hlen_pre :
            (dmEvalGates x (((List.finRange b).take k).flatMap blockOf) []).length = k * L := by
          rw [dmEvalGates_length, List.length_nil, zero_add, hpref_len k (by omega)]
        unfold dmEvalGates
        rw [List.foldl_append]
        have hsh := dmEvalGates_append_shift (fun r : Fin m => finProdFinEquiv (⟨k, hk⟩, r)) x
          S.gates (dmEvalGates x (((List.finRange b).take k).flatMap blockOf) []) []
          (fun idx hidx => by simpa using hSval idx hidx)
        rw [List.append_nil, hlen_pre] at hsh
        have hfold_eq :
            List.foldl (fun acc g => acc ++ [DMGate.eval x acc g])
              (List.foldl (fun acc g => acc ++ [DMGate.eval x acc g]) []
                (((List.finRange b).take k).flatMap blockOf))
              (blockOf ⟨k, hk⟩) =
            dmEvalGates x (S.gates.map (dmGateShift (fun r : Fin m => finProdFinEquiv (⟨k, hk⟩, r))
              (k * L))) (dmEvalGates x (((List.finRange b).take k).flatMap blockOf) []) := rfl
        rw [hfold_eq, hsh, ih (by omega), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rfl
  have hbg_dep_pref : ∀ (k : ℕ) (hk : k ≤ b),
      dmDepths (((List.finRange b).take k).flatMap blockOf) =
        ((List.finRange b).take k).flatMap (fun _ => dmDepths S.gates) := by
    intro k
    induction k with
    | zero => intro _; simp [dmDepths]
    | succ k ih =>
        intro hk
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
          Option.toList_some, List.getElem_finRange, Fin.cast_mk, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hlen_pre :
            (dmDepths (((List.finRange b).take k).flatMap blockOf)).length = k * L := by
          rw [dmDepths_length, hpref_len k (by omega)]
        unfold dmDepths
        rw [List.foldl_append]
        have hsh := dmDepths_append_shift (fun r : Fin m => finProdFinEquiv (⟨k, hk⟩, r))
          S.gates (dmDepths (((List.finRange b).take k).flatMap blockOf)) []
          (fun idx hidx => by simpa using hSval idx hidx)
        rw [List.append_nil, hlen_pre] at hsh
        have hfold_eq :
            List.foldl (fun ds g => ds ++ [dmGateDepth ds g])
              (List.foldl (fun ds g => ds ++ [dmGateDepth ds g]) []
                (((List.finRange b).take k).flatMap blockOf))
              (blockOf ⟨k, hk⟩) =
            (S.gates.map (dmGateShift (fun r : Fin m => finProdFinEquiv (⟨k, hk⟩, r))
              (k * L))).foldl (fun ds g => ds ++ [dmGateDepth ds g])
              (dmDepths (((List.finRange b).take k).flatMap blockOf)) := rfl
        rw [hfold_eq, hsh, ih (by omega), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rfl
  have hbg_eval : ∀ x : Fin (b * m) → Bool,
      dmEvalGates x blockGates [] =
        (List.finRange b).flatMap fun j =>
          dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates [] := by
    intro x
    have h := hbg_eval_pref x b le_rfl
    rwa [htake_all] at h
  have hbg_dep : dmDepths blockGates = (List.finRange b).flatMap (fun _ => dmDepths S.gates) := by
    have h := hbg_dep_pref b le_rfl
    rwa [htake_all] at h
  have hbg_val : ∀ k (hk : k < blockGates.length), (blockGates[k]'hk).valid k = true := by
    intro k hk
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [hbg_len, hL0, Nat.mul_zero] at hk; omega
    let q := k / L
    let r := k % L
    have hq_lt : q < b := by
      have : q * L ≤ k := Nat.div_mul_le_self k L
      rw [hbg_len] at hk
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr_lt : r < L := Nat.mod_lt k hLpos
    have hk_eq : k = q * L + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k L).symm
    have hsplit : blockGates =
        (((List.finRange b).take q).flatMap blockOf) ++ blockOf ⟨q, hq_lt⟩ ++
        (((List.finRange b).drop (q + 1)).flatMap blockOf) := by
      have hfr : List.finRange b =
          (List.finRange b).take q ++ [⟨q, hq_lt⟩] ++ (List.finRange b).drop (q + 1) := by
        have h2 := List.take_add_one (l := List.finRange b) (i := q)
        rw [List.getElem?_eq_getElem (by simp; exact hq_lt), Option.toList_some,
          List.getElem_finRange] at h2
        have h3 := (List.take_append_drop (q + 1) (List.finRange b)).symm
        rw [h2] at h3; exact h3
      unfold blockGates
      conv_lhs => rw [hfr]
      simp [List.flatMap_append]
    have hget : blockGates[k]'hk =
        dmGateShift (fun t : Fin m => finProdFinEquiv (⟨q, hq_lt⟩, t)) (q * L) (S.gates[r]'hr_lt) := by
      have h1 : ((((List.finRange b).take q).flatMap blockOf)).length = q * L :=
        hpref_len q (Nat.le_of_lt hq_lt)
      have h2 : (blockOf ⟨q, hq_lt⟩).length = L := by simp [blockOf, L]
      have hget? : blockGates[k]? =
          some (dmGateShift (fun t : Fin m => finProdFinEquiv (⟨q, hq_lt⟩, t)) (q * L)
            (S.gates[r]'hr_lt)) := by
        conv_lhs => rw [hsplit, List.append_assoc]
        rw [List.getElem?_append_right (by omega), h1, show k - q * L = r by omega,
          List.getElem?_append_left (by omega)]
        simp [blockOf, List.getElem?_eq_getElem hr_lt]
      rw [List.getElem?_eq_getElem hk] at hget?
      exact Option.some.inj hget?
    rw [hget]
    have hrv := hSval r hr_lt
    cases hg : S.gates[r]'hr_lt with
    | lit _ | const _ => rfl
    | andGate cs =>
        rw [hg] at hrv
        simp only [dmGateShift, DMGate.valid, List.all_map, List.all_eq_true,
          Function.comp_apply, decide_eq_true_eq] at hrv ⊢
        intro i hi; have := hrv i hi; omega
    | orGate cs =>
        rw [hg] at hrv
        simp only [dmGateShift, DMGate.valid, List.all_map, List.all_eq_true,
          Function.comp_apply, decide_eq_true_eq] at hrv ⊢
        intro i hi; have := hrv i hi; omega
  have hlayer_val : ∀ g ∈ layer, g.valid (b * L) = true := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_map]
      rintro i ⟨j, idx, hidx, rfl⟩
      have hilt : idx < L := by
        split_ifs at hidx
        · exact hSposAnd idx hidx
        · exact hSnegAnd idx hidx
      have hjl : (j.val + 1) * L ≤ b * L := Nat.mul_le_mul_right L j.isLt
      rw [Nat.add_mul, one_mul] at hjl; omega
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
      simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_map]
      rintro i ⟨j, idx, hidx, rfl⟩
      have hilt : idx < L := by
        split_ifs at hidx
        · exact hSnegOr idx hidx
        · exact hSposOr idx hidx
      have hjl : (j.val + 1) * L ≤ b * L := Nat.mul_le_mul_right L j.isLt
      rw [Nat.add_mul, one_mul] at hjl; omega
  have hvalid_gates : ∀ k (hk : k < (parityStageStep b m S).gates.length),
      ((parityStageStep b m S).gates[k]'hk).valid k = true := by
    intro k hk
    have hk' : k < (blockGates ++ layer).length := by rwa [← hgates_eq]
    rw [show (parityStageStep b m S).gates[k]'hk = (blockGates ++ layer)[k]'hk' by congr 1]
    by_cases hkb : k < blockGates.length
    · rw [List.getElem_append_left hkb]; exact hbg_val k hkb
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkb)]
      have hkb' : k - blockGates.length < layer.length := by simp at hk'; omega
      have hgv := hlayer_val _ (List.getElem_mem hkb')
      have hge : b * L ≤ k := by omega
      cases h : layer[k - blockGates.length]'hkb' with
      | lit _ | const _ => rfl
      | andGate cs =>
          rw [h] at hgv
          simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hgv ⊢
          intro i hi; exact lt_of_lt_of_le (hgv i hi) hge
      | orGate cs =>
          rw [h] at hgv
          simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hgv ⊢
          intro i hi; exact lt_of_lt_of_le (hgv i hi) hge
  have hdepth : ∀ d ∈ dmDepths (parityStageStep b m S).gates, d ≤ d_mid + 1 := by
    rw [hgates_eq]
    unfold dmDepths
    rw [List.foldl_append]
    have hbg_d : ∀ d ∈ dmDepths blockGates, d ≤ d_mid := by
      rw [hbg_dep]; intro d hd
      obtain ⟨_, _, hds⟩ := List.mem_flatMap.mp hd
      exact hSdep d hds
    have hbg_dlen : (dmDepths blockGates).length = b * L := by
      rw [dmDepths_length, hbg_len]
    exact dmDepths_append_layer (dmDepths blockGates) d_mid hbg_d layer
      (by rw [hbg_dlen]; exact hlayer_val)
  refine ⟨hlen, hvalid_gates, hdepth, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen]; dsimp only [L]; omega
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen]; dsimp only [L]; omega
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen, allBoolAssigns_length]; dsimp only [L]; omega
  · intro i hi
    obtain ⟨idx, hidx, rfl, _⟩ := mem_parityWireList_iff.mp hi
    rw [allBoolAssigns_length] at hidx; rw [hlen, allBoolAssigns_length]; dsimp only [L]; omega
  · intro x
    let pre := dmEvalGates x blockGates []
    have hpre_len : pre.length = b * L := by simp [pre, dmEvalGates_length, hbg_len]
    have hpre_block : ∀ (j : Fin b) (idx : ℕ), idx < L →
        pre.getD (idx + j.val * L) false =
          (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD idx false := by
      intro j idx hidx
      let evOf : Fin b → List Bool := fun j' =>
        dmEvalGates (fun r => x (finProdFinEquiv (j', r))) S.gates []
      have hev_len : ∀ j' : Fin b, (evOf j').length = L := fun j' => by
        simp [evOf, dmEvalGates_length, L]
      have hpre_eq : pre = (List.finRange b).flatMap evOf := hbg_eval x
      have hfr : List.finRange b =
          (List.finRange b).take j.val ++ [j] ++ (List.finRange b).drop (j.val + 1) := by
        have h2 := List.take_add_one (l := List.finRange b) (i := j.val)
        rw [List.getElem?_eq_getElem (by simp), Option.toList_some, List.getElem_finRange] at h2
        have h3 := (List.take_append_drop (j.val + 1) (List.finRange b)).symm
        rw [h2] at h3
        simpa [Fin.eta] using h3
      have htake_len : (((List.finRange b).take j.val).flatMap evOf).length = j.val * L := by
        have haux : ∀ k (hk : k ≤ b),
            (((List.finRange b).take k).flatMap evOf).length = k * L := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
              intro hk
              rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
                Option.toList_some, List.flatMap_append, List.length_append, ih (by omega),
                List.flatMap_cons, List.flatMap_nil, List.append_nil, hev_len, Nat.succ_mul]
        exact haux j.val (Nat.le_of_lt j.isLt)
      rw [hpre_eq]
      conv_lhs => rw [hfr]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), htake_len,
        show idx + j.val * L - j.val * L = idx by omega,
        List.getElem?_append_left (by rw [hev_len]; exact hidx)]
    have heval_all : dmEvalGates x (parityStageStep b m S).gates [] =
        pre ++ layer.map (fun g => g.eval x pre) := by
      rw [hgates_eq]
      unfold dmEvalGates
      rw [List.foldl_append]
      exact dmEvalGates_append_layer x pre layer (by rw [hpre_len]; exact hlayer_val)
    let bx : Fin b → Bool := fun j => parityVec (fun r => x (finProdFinEquiv (j, r)))
    have hand_at : ∀ idx (hidx : idx < assigns.length),
        (dmEvalGates x (parityStageStep b m S).gates []).getD (b * L + idx) false =
          decide (bx = assigns[idx]'hidx) := by
      intro idx hidx
      rw [heval_all]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hpre_len, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_append_left (by simp [andGates, hidx]),
        List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.map_some,
        Option.getD_some]
      simp only [DMGate.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        decide_eq_true_eq, funext_iff]
      constructor
      · intro h j
        have hSe := hSeval (fun r => x (finProdFinEquiv (j, r)))
        cases ha : (assigns[idx]'hidx) j
        · have hall : S.negAnd.all (fun w =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w false) =
                true := by
            refine List.all_eq_true.mpr fun w hw => ?_
            have h1 := h (w + j.val * L) ⟨j, w, by simp [ha, hw], rfl⟩
            rwa [hpre_block j w (hSnegAnd w hw)] at h1
          rw [hSe.2.2.2] at hall
          cases hbx : bx j <;> simp_all [bx]
        · have hall : S.posAnd.all (fun w =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w false) =
                true := by
            refine List.all_eq_true.mpr fun w hw => ?_
            have h1 := h (w + j.val * L) ⟨j, w, by simp [ha, hw], rfl⟩
            rwa [hpre_block j w (hSposAnd w hw)] at h1
          rw [hSe.2.2.1] at hall
          exact hall
      · rintro h i ⟨j, w, hw, rfl⟩
        have hSe := hSeval (fun r => x (finProdFinEquiv (j, r)))
        have hbj := h j
        cases ha : (assigns[idx]'hidx) j
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hw
          rw [hpre_block j w (hSnegAnd w hw)]
          have hall : S.negAnd.all (fun w' =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w' false) =
                true := by rw [hSe.2.2.2, show parityVec _ = bx j from rfl, hbj, ha]; rfl
          exact List.all_eq_true.mp hall w hw
        · simp only [ha, ↓reduceIte] at hw
          rw [hpre_block j w (hSposAnd w hw)]
          have hall : S.posAnd.all (fun w' =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w' false) =
                true := by rw [hSe.2.2.1, show parityVec _ = bx j from rfl, hbj, ha]
          exact List.all_eq_true.mp hall w hw
    have hor_at : ∀ idx (hidx : idx < assigns.length),
        (dmEvalGates x (parityStageStep b m S).gates []).getD (b * L + assigns.length + idx) false =
          decide (bx ≠ assigns[idx]'hidx) := by
      intro idx hidx
      rw [heval_all]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hpre_len,
        show b * L + assigns.length + idx - b * L = assigns.length + idx by omega,
        List.getElem?_map, List.getElem?_append_right (by simp [andGates]),
        show assigns.length + idx - andGates.length = idx by simp [andGates],
        List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.map_some,
        Option.getD_some]
      simp only [DMGate.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        decide_eq_true_eq, ne_eq, funext_iff, not_forall]
      constructor
      · rintro ⟨i, ⟨j, w, hw, rfl⟩, hev⟩
        have hSe := hSeval (fun r => x (finProdFinEquiv (j, r)))
        refine ⟨j, ?_⟩
        cases ha : (assigns[idx]'hidx) j
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hw
          rw [hpre_block j w (hSposOr w hw)] at hev
          have hany : S.posOr.any (fun w' =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w' false) =
                true := List.any_eq_true.mpr ⟨w, hw, hev⟩
          rw [hSe.1] at hany
          change bx j = true at hany
          rw [hany]; decide
        · simp only [ha, ↓reduceIte] at hw
          rw [hpre_block j w (hSnegOr w hw)] at hev
          have hany : S.negOr.any (fun w' =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w' false) =
                true := List.any_eq_true.mpr ⟨w, hw, hev⟩
          rw [hSe.2.1] at hany
          change bx j ≠ true
          have hf : bx j = false := by cases h : bx j <;> simp_all [bx]
          rw [hf]; decide
      · rintro ⟨j, hbj⟩
        have hSe := hSeval (fun r => x (finProdFinEquiv (j, r)))
        cases ha : (assigns[idx]'hidx) j
        · have ht : bx j = true := by rw [ha] at hbj; exact Bool.eq_true_of_not_eq_false hbj
          have hany : S.posOr.any (fun w' =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w' false) =
                true := by rw [hSe.1]; exact ht
          obtain ⟨w, hw, hev⟩ := List.any_eq_true.mp hany
          refine ⟨w + j.val * L, ⟨j, w, by simp [ha, hw], rfl⟩, ?_⟩
          rwa [hpre_block j w (hSposOr w hw)]
        · have hf : bx j = false := by rw [ha] at hbj; exact Bool.eq_false_iff.mpr hbj
          have hany : S.negOr.any (fun w' =>
              (dmEvalGates (fun r => x (finProdFinEquiv (j, r))) S.gates []).getD w' false) =
                true := by rw [hSe.2.1, show parityVec _ = bx j from rfl, hf]; rfl
          obtain ⟨w, hw, hev⟩ := List.any_eq_true.mp hany
          refine ⟨w + j.val * L, ⟨j, w, by simp [ha, hw], rfl⟩, ?_⟩
          rwa [hpre_block j w (hSnegOr w hw)]
    rw [parityVec_mul b m x]
    exact parityWireList_quad_spec
      (fun i => (dmEvalGates x (parityStageStep b m S).gates []).getD i false) bx hand_at hor_at

/-- Transport a `ParityStage` across a variable-count equality. -/
def ParityStage.cast {n m : ℕ} (h : n = m) (S : ParityStage n) : ParityStage m :=
  h ▸ S

/-- Transport preserves gate count and `ParityStage.Valid`. -/
private theorem ParityStage.cast_spec {n m : ℕ} (h : n = m) (S : ParityStage n) (d : ℕ) :
    (S.cast h).gates.length = S.gates.length ∧ ((S.cast h).Valid d ↔ S.Valid d) := by
  subst h; exact ⟨rfl, Iff.rfl⟩

/-- Recursive `k`-stage alternating DAG for `PARITY` on `b ^ (k + 1)` variables. -/
noncomputable def parityStageRec (b : ℕ) : (k : ℕ) → ParityStage (b ^ (k + 1))
  | 0 => (parityStageBase b).cast (pow_one b).symm
  | k + 1 =>
      (parityStageStep b (b ^ (k + 1)) (parityStageRec b k)).cast (pow_succ' b (k + 1)).symm

/-- Stage specification for `parityStageRec b k`: depth `≤ k + 1` and
`gates.length + 2 * 2 ^ b ≤ 6 * b ^ k * 2 ^ b` for `2 ≤ b`. -/
private theorem parityStageRec_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ,
      (parityStageRec b k).gates.length + 2 * 2 ^ b ≤ 6 * b ^ k * 2 ^ b ∧
      (parityStageRec b k).Valid (k + 1)
  | 0 => by
      have h0 := parityStageBase_spec b
      have hb_pow : b ≤ 2 ^ b := Nat.le_of_lt (Nat.lt_two_pow_self)
      obtain ⟨hlen_eq, hval_iff⟩ := ParityStage.cast_spec (pow_one b).symm (parityStageBase b) 1
      refine ⟨?_, hval_iff.mpr h0.2⟩
      show ((parityStageBase b).cast (pow_one b).symm).gates.length + 2 * 2 ^ b ≤
        6 * b ^ 0 * 2 ^ b
      rw [hlen_eq, h0.1, pow_zero, mul_one]; omega
  | k + 1 => by
      obtain ⟨ih_len, ih_val⟩ := parityStageRec_spec hb k
      have hstep := parityStageStep_spec b (b ^ (k + 1)) (k + 1) (parityStageRec b k) ih_val
      obtain ⟨hlen_eq, hval_iff⟩ :=
        ParityStage.cast_spec (pow_succ' b (k + 1)).symm
          (parityStageStep b (b ^ (k + 1)) (parityStageRec b k)) (k + 2)
      refine ⟨?_, hval_iff.mpr hstep.2⟩
      show ((parityStageStep b (b ^ (k + 1)) (parityStageRec b k)).cast
          (pow_succ' b (k + 1)).symm).gates.length + 2 * 2 ^ b ≤ 6 * b ^ (k + 1) * 2 ^ b
      rw [hlen_eq, hstep.1]
      have hmul : b * ((parityStageRec b k).gates.length + 2 * 2 ^ b) ≤ b * (6 * b ^ k * 2 ^ b) :=
        Nat.mul_le_mul_left b ih_len
      have h2b : 4 * 2 ^ b ≤ b * (2 * 2 ^ b) := by
        have : 4 ≤ b * 2 := by omega
        calc
          4 * 2 ^ b ≤ (b * 2) * 2 ^ b := Nat.mul_le_mul_right _ this
          _ = b * (2 * 2 ^ b) := by ring
      have hpow : b ^ (k + 1) = b * b ^ k := pow_succ' b k
      calc
        b * (parityStageRec b k).gates.length + 2 * 2 ^ b + 2 * 2 ^ b
            = b * (parityStageRec b k).gates.length + 4 * 2 ^ b := by ring
        _ ≤ b * (parityStageRec b k).gates.length + b * (2 * 2 ^ b) := Nat.add_le_add_left h2b _
        _ = b * ((parityStageRec b k).gates.length + 2 * 2 ^ b) := by ring
        _ ≤ b * (6 * b ^ k * 2 ^ b) := hmul
        _ = 6 * (b * b ^ k) * 2 ^ b := by ring
        _ = 6 * b ^ (k + 1) * 2 ^ b := by rw [← hpow]

/-- Explicit depth-`d` (`2 ≤ d`) `DeMorganAC0` circuit computing `PARITY` on `b ^ (d - 1)`
variables (`2 ≤ b`) with size `≤ 6 * b ^ (d - 2) * 2 ^ b`. -/
noncomputable def parityAC0Circuit (d b : ℕ) (hd : 2 ≤ d) : DeMorganAC0 (b ^ (d - 1)) :=
  have heq : b ^ ((d - 2) + 1) = b ^ (d - 1) := by congr 1; omega
  let S : ParityStage (b ^ (d - 1)) := (parityStageRec b (d - 2)).cast heq
  { gates := S.gates ++ [DMGate.orGate S.posOr]
    output := S.gates.length }

/-- **Depth-`d` Sharpness Witness (`PARITY` Upper Bound):**
For every depth `d ≥ 2` and block parameter `b ≥ 2`, `parityAC0Circuit d b hd` is a well-formed
depth-`≤ d` `DeMorganAC0` circuit on `n = b ^ (d - 1)` variables computing `parityVec` with at most
`6 * b ^ (d - 2) * 2 ^ b` gates (matching Boppana's `(log s) ^ (d - 1)` exponent tightly for every
depth `d ≥ 2`). -/
theorem parityAC0Circuit_spec {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b) :
    (parityAC0Circuit d b hd).WellFormed ∧
    (parityAC0Circuit d b hd).depth ≤ d ∧
    (parityAC0Circuit d b hd).gates.length ≤ 6 * b ^ (d - 2) * 2 ^ b ∧
    (parityAC0Circuit d b hd).eval = @parityVec (b ^ (d - 1)) := by
  have heq : b ^ ((d - 2) + 1) = b ^ (d - 1) := by congr 1; omega
  let S : ParityStage (b ^ (d - 1)) := (parityStageRec b (d - 2)).cast heq
  obtain ⟨hlen_S, hval_S⟩ :=
    ParityStage.cast_spec heq (parityStageRec b (d - 2)) ((d - 2) + 1)
  obtain ⟨hsize_rec, hvalid_rec⟩ := parityStageRec_spec hb (d - 2)
  have hSval0 : S.Valid ((d - 2) + 1) := hval_S.mpr hvalid_rec
  obtain ⟨hSgval, hSgdep0, hSposOr, _, _, _, hSeval⟩ := hSval0
  have hSgdep : ∀ d' ∈ dmDepths S.gates, d' ≤ d - 1 := fun d' hd' => by
    have := hSgdep0 d' hd'; omega
  have htop_val : (DMGate.orGate S.posOr : DMGate (b ^ (d - 1))).valid S.gates.length = true :=
    List.all_eq_true.mpr (fun i hi => decide_eq_true (hSposOr i hi))
  let C : DeMorganAC0 (b ^ (d - 1)) :=
    { gates := S.gates ++ [DMGate.orGate S.posOr], output := S.gates.length }
  have hC : parityAC0Circuit d b hd = C := rfl
  rw [hC]
  have hwf : C.WellFormed := by
    refine ⟨by simp [C], fun ⟨k, hk⟩ => ?_⟩
    simp only [C, List.length_append, List.length_singleton] at hk ⊢
    by_cases hkl : k < S.gates.length
    · rw [List.getElem_append_left hkl]; exact hSgval k hkl
    · have hkeq : k = S.gates.length := by omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact htop_val
  have hdep : C.depth ≤ d := by
    unfold DeMorganAC0.depth
    rw [list_foldl_max_le_iff]
    refine ⟨Nat.zero_le d, fun x hx => ?_⟩
    have h1 : ∀ y ∈ dmDepths (S.gates ++ [DMGate.orGate S.posOr]), y ≤ (d - 1) + 1 := by
      unfold dmDepths
      rw [List.foldl_append]
      apply dmDepths_append_layer (dmDepths S.gates) (d - 1) hSgdep [DMGate.orGate S.posOr]
      intro g hg
      simp only [List.mem_singleton] at hg; subst hg
      rw [dmDepths_length]; exact htop_val
    have hx' := h1 x hx
    omega
  have hlen : C.gates.length ≤ 6 * b ^ (d - 2) * 2 ^ b := by
    simp only [C, List.length_append, List.length_singleton]
    have h2pos : 1 ≤ 2 * 2 ^ b := by
      have := Nat.one_le_pow b 2 (by omega); omega
    have hSlen : S.gates.length = (parityStageRec b (d - 2)).gates.length := hlen_S
    omega
  have heval : C.eval = @parityVec (b ^ (d - 1)) := by
    funext x
    unfold DeMorganAC0.eval
    dsimp only [C]
    have hpre_len : (dmEvalGates x S.gates []).length = S.gates.length := by
      simp [dmEvalGates_length]
    have happ : dmEvalGates x (S.gates ++ [DMGate.orGate S.posOr]) [] =
        dmEvalGates x S.gates [] ++ [(DMGate.orGate S.posOr).eval x (dmEvalGates x S.gates [])] := by
      unfold dmEvalGates
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [happ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpre_len,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact (hSeval x).1
  exact ⟨hwf, hdep, hlen, heval⟩

end PNP.Boppana97AC0AvgSensTheorem
