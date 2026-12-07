/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS04HalfspaceLearningAndPTFTheorem
import PNP.ThresholdGateRestrictionCore
import PNP.Depth3ThresholdCircuitCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.XORCommFourierSparsityCore

/-!
# Learning Intersections and Thresholds of Halfspaces: Capstone Atlas and Bridges

This module assembles the development of Klivans, O'Donnell, and Servedio, *Learning intersections
and thresholds of halfspaces* (J. Comput. System Sci. 68(4):808–840, 2004) into four pillars and
connects it to the threshold-circuit and Fourier-analytic modules of the library.

## The four pillars

1. `PeresHalfspaceNoiseSensitivity` — Parseval, the spectral formula for noise sensitivity,
   subadditivity under Boolean combinations, and Peres's theorem `NS_ε(h) ≤ √(2ε)` for every
   halfspace.
2. `KHalfspaceFourierTailConcentration` — `NS_ε ≤ k√(2ε)`, Fourier tail `≤ 4k/√d`, and total
   influence `≤ k√n` for functions of `k` halfspaces, with the parity and majority sharpness
   witnesses.
3. `LMNLearningAndPTFDegreeBounds` — the low-degree algorithm guarantee for functions of `k`
   halfspaces and the `O(k log k log N)` polynomial threshold degree of intersections of `k`
   integer-weight halfspaces, contrasted with threshold degree `n` for parity.
4. `PublishedThresholdAndFourierBridges` — the bridges below.

`halfspace_intersections_kos04_atlas` instantiates all four.

## Bridges to the library

* **`PNP.ThresholdGateRestrictionCore`:** for every fixed valuation of the earlier gates, an
  arbitrary-weight threshold gate `Gate n` computes a halfspace of the inputs
  (`gate_fire_isHalfspace`), so its noise sensitivity is at most `√(2ε)`; the library's `parity`
  agrees with `parityFn` (`tg_parity_eq_parityFn`).
* **`PNP.Depth3ThresholdCircuitCore`:** a `THR ∘ MAJ ∘ AND` circuit whose bottom gates have fan-in
  at most one is a function of its `s` middle gates, each a halfspace
  (`depth3_isFunctionOfHalfspaces`); hence computing `PARITY_n` needs `s ≥ √n` middle gates
  (`depth3_parity_lower_bound`), for arbitrary top weights.
* **`PNP.ThresholdAndNaturalProofsFrontier`:** an `LTFGate` is a halfspace (`ltfGate_isHalfspace`)
  and a `MAJ ∘ LTF` circuit with `L` bottom gates is a function of `L` halfspaces
  (`majLTF_isFunctionOfHalfspaces`), so computing `PARITY_n` needs `L ≥ √n` bottom gates of
  arbitrary weight (`majLTF_parity_lower_bound`).
* **`PNP.XORCommFourierSparsityCore`:** the Walsh characters indexed by bit vectors coincide with
  the characters `chi` indexed by supports (`walshCharF_eq_chi`), so the two Fourier transforms
  agree (`xc_fourierCoeff_eq`) and the tail bound transfers (`kos04_fourier_tail_published`).

The module also records that `PARITY_n` is a function of `n` halfspaces
(`parity_isFunctionOfHalfspaces`), so the number of halfspaces needed for parity lies between
`√n` and `n`.

## References

- Adam R. Klivans, Ryan O'Donnell, and Rocco A. Servedio, *Learning intersections and thresholds of
  halfspaces*, J. Comput. System Sci. 68(4):808–840, 2004, `doi:10.1016/j.jcss.2003.11.002`.
- Yuval Peres, *Noise stability of weighted majority*, 2004 (`arXiv:math/0412377`).
- Richard Beigel, Nick Reingold, and Daniel Spielman, *PP is closed under intersection*,
  J. Comput. System Sci. 50(2):191–202, 1995.
-/

namespace PNP.HalfspaceIntersectionsKOS04Atlas

open scoped BigOperators
open Finset
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.KOS04IntersectionSpectralTailCore
open PNP.KOS04HalfspaceLearningAndPTFTheorem

/-! ## Section 1: Affine forms and their thresholds -/

/-- `F` is an affine function `c + ∑_i w_i · sgn (x i)` of the coordinate signs. -/
def IsAffine {n : ℕ} (F : Cube n → ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (c : ℝ), ∀ x, F x = c + linForm w x

/-- Constants are affine. -/
theorem isAffine_const {n : ℕ} (c : ℝ) : IsAffine (fun _ : Cube n => c) :=
  ⟨fun _ => 0, c, fun x => by simp [linForm]⟩

/-- Linear forms are additive in the weights. -/
theorem linForm_add {n : ℕ} (w w' : Fin n → ℝ) (x : Cube n) :
    linForm (fun i => w i + w' i) x = linForm w x + linForm w' x := by
  simp only [linForm, add_mul, Finset.sum_add_distrib]

/-- Linear forms are homogeneous in the weights. -/
theorem linForm_smul {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (x : Cube n) :
    linForm (fun i => a * w i) x = a * linForm w x := by
  simp only [linForm, mul_assoc, Finset.mul_sum]

/-- The linear form of a single-coordinate weight vector. -/
theorem linForm_single {n : ℕ} (v : Fin n) (b : ℝ) (x : Cube n) :
    linForm (fun j => if j = v then b else 0) x = b * sgn (x v) := by
  simp only [linForm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Sums of affine functions are affine. -/
theorem IsAffine.add {n : ℕ} {F G : Cube n → ℝ} (hF : IsAffine F) (hG : IsAffine G) :
    IsAffine (fun x => F x + G x) := by
  obtain ⟨w, c, h⟩ := hF
  obtain ⟨w', c', h'⟩ := hG
  refine ⟨fun i => w i + w' i, c + c', fun x => ?_⟩
  show F x + G x = c + c' + linForm (fun i => w i + w' i) x
  rw [h, h', linForm_add]
  ring

/-- Scalar multiples of affine functions are affine. -/
theorem IsAffine.const_mul {n : ℕ} {F : Cube n → ℝ} (hF : IsAffine F) (a : ℝ) :
    IsAffine (fun x => a * F x) := by
  obtain ⟨w, c, h⟩ := hF
  refine ⟨fun i => a * w i, a * c, fun x => ?_⟩
  show a * F x = a * c + linForm (fun i => a * w i) x
  rw [h, linForm_smul]
  ring

/-- The `0/1` indicator that coordinate `v` equals `pol` is affine. -/
theorem isAffine_bit {n : ℕ} (v : Fin n) (pol : Bool) :
    IsAffine (fun x : Cube n => if x v = pol then (1 : ℝ) else 0) := by
  refine ⟨fun j => if j = v then sgn pol / 2 else 0, 1 / 2, fun x => ?_⟩
  show (if x v = pol then (1 : ℝ) else 0) =
    1 / 2 + linForm (fun j => if j = v then sgn pol / 2 else 0) x
  rw [linForm_single]
  cases x v <;> cases pol <;> norm_num

/-- Finite sums of affine functions are affine. -/
theorem isAffine_finset_sum {n : ℕ} {ι : Type} (s : Finset ι) (F : ι → Cube n → ℝ)
    (h : ∀ i ∈ s, IsAffine (F i)) : IsAffine (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAffine_const (n := n) 0
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hfun]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A threshold of an affine function is a halfspace. -/
theorem isHalfspace_of_affine_threshold {n : ℕ} {F : Cube n → ℝ} (hF : IsAffine F) (θ : ℝ) :
    IsHalfspace (fun x => decide (θ ≤ F x)) := by
  obtain ⟨w, c, h⟩ := hF
  refine ⟨w, fun t => decide (θ ≤ c + t), ?_, fun x => ?_⟩
  swap
  · show decide (θ ≤ F x) = decide (θ ≤ c + linForm w x)
    rw [h]
  intro a b hab
  by_cases ha : θ ≤ c + a
  · have hb : θ ≤ c + b := by linarith
    simp [ha, hb]
  · simp [ha]

/-- The Hamming weight is an affine function of the coordinate signs. -/
theorem isAffine_weight (n : ℕ) : IsAffine (fun x : Cube n => (weight x : ℝ)) := by
  refine ⟨fun _ => -1 / 2, n / 2, fun x => ?_⟩
  have h1 : linForm (fun _ : Fin n => (-1 / 2 : ℝ)) x = 1 / 2 * linForm (fun _ => (-1 : ℝ)) x := by
    simp only [linForm, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, linForm_neg_one]
  ring

/-- The number of indices `j < n` with `j + 1 ≤ w` is `w`, for `w ≤ n`. -/
theorem card_filter_succ_le {n w : ℕ} (hw : w ≤ n) :
    (Finset.univ.filter (fun j : Fin n => (j : ℕ) + 1 ≤ w)).card = w := by
  have himg : Finset.univ.filter (fun j : Fin n => (j : ℕ) + 1 ≤ w) =
      (Finset.univ : Finset (Fin w)).image (Fin.castLE hw) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j, hj⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_univ,
    Fintype.card_fin]

/-- **Parity is a function of `n` halfspaces:** `PARITY_n` is determined by the `n` threshold
functions `x ↦ 1[j + 1 ≤ weight x]`. Together with `parity_halfspaces_lower_bound` the number of
halfspaces needed for parity lies between `√n` and `n`. -/
theorem parity_isFunctionOfHalfspaces (n : ℕ) : IsFunctionOfHalfspaces n (parityFn n) := by
  refine ⟨fun y => decide (Odd (Finset.univ.filter (fun j : Fin n => y j = true)).card),
    fun j x => decide (((j : ℕ) : ℝ) + 1 ≤ (weight x : ℝ)),
    fun j => isHalfspace_of_affine_threshold (isAffine_weight n) _, fun x => ?_⟩
  have hw : weight x ≤ n := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hset : Finset.univ.filter
      (fun j : Fin n => decide (((j : ℕ) : ℝ) + 1 ≤ (weight x : ℝ)) = true) =
        Finset.univ.filter (fun j : Fin n => (j : ℕ) + 1 ≤ weight x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  show parityFn n x = decide (Odd (Finset.univ.filter
    (fun j : Fin n => decide (((j : ℕ) : ℝ) + 1 ≤ (weight x : ℝ)) = true)).card)
  rw [hset, card_filter_succ_le hw]
  rfl

/-! ## Section 2: Bridge to arbitrary-weight threshold gates -/

/-- For a fixed valuation `vals` of the earlier gates, the weighted sum read by a threshold gate
of `PNP.ThresholdGateRestrictionCore` is an affine function of the inputs. -/
theorem wsum_isAffine {n : ℕ} (vals : List Bool)
    (ps : List (PNP.ThresholdGateRestrictionCore.Src n × Int)) :
    IsAffine (fun x : Cube n => ((PNP.ThresholdGateRestrictionCore.wsum
      (PNP.ThresholdGateRestrictionCore.srcVal x vals) ps : ℤ) : ℝ)) := by
  induction ps with
  | nil => simpa using isAffine_const (n := n) 0
  | cons p ps ih =>
    have hhead : IsAffine (fun x : Cube n =>
        (((if PNP.ThresholdGateRestrictionCore.srcVal x vals p.1 then p.2 else 0 : ℤ)) : ℝ)) := by
      rcases p with ⟨s, wgt⟩
      cases s with
      | input i =>
        have hfun : (fun x : Cube n => (((if PNP.ThresholdGateRestrictionCore.srcVal x vals
            (PNP.ThresholdGateRestrictionCore.Src.input i) then wgt else 0 : ℤ)) : ℝ)) =
              fun x => (wgt : ℝ) * (if x i = true then (1 : ℝ) else 0) := by
          funext x
          show (((if x i = true then wgt else 0 : ℤ)) : ℝ) = _
          cases x i <;> simp
        rw [hfun]
        exact (isAffine_bit i true).const_mul _
      | gate j =>
        have hconst := isAffine_const (n := n) (((if vals.getD j false then wgt else 0 : ℤ)) : ℝ)
        exact hconst
    have hfun : (fun x : Cube n => ((PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x vals) (p :: ps) : ℤ) : ℝ)) =
          fun x => (((if PNP.ThresholdGateRestrictionCore.srcVal x vals p.1 then p.2 else 0 : ℤ)) : ℝ) +
            ((PNP.ThresholdGateRestrictionCore.wsum
              (PNP.ThresholdGateRestrictionCore.srcVal x vals) ps : ℤ) : ℝ) := by
      funext x
      rw [PNP.ThresholdGateRestrictionCore.wsum_cons, Int.cast_add]
    rw [hfun]
    exact hhead.add ih

/-- **Threshold gates are halfspaces (`gate_fire_isHalfspace`).** For every arbitrary-weight
threshold gate `g` of `PNP.ThresholdGateRestrictionCore` and every fixed valuation `vals` of the
earlier gates, `x ↦ g.fire (srcVal x vals)` is a halfspace. -/
theorem gate_fire_isHalfspace {n : ℕ} (g : PNP.ThresholdGateRestrictionCore.Gate n)
    (vals : List Bool) :
    IsHalfspace (fun x : Cube n => g.fire (PNP.ThresholdGateRestrictionCore.srcVal x vals)) := by
  have h := isHalfspace_of_affine_threshold (wsum_isAffine vals g.wires) (g.thr : ℝ)
  have heq : (fun x : Cube n => g.fire (PNP.ThresholdGateRestrictionCore.srcVal x vals)) =
      fun x => decide ((g.thr : ℝ) ≤ ((PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires : ℤ) : ℝ)) := by
    funext x
    unfold PNP.ThresholdGateRestrictionCore.Gate.fire
    rw [decide_eq_decide]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [heq]
  exact h

/-- **Noise sensitivity of a threshold gate:** every gate of `PNP.ThresholdGateRestrictionCore`
has `NS_ε ≤ √(2ε)` as a function of the inputs. -/
theorem gate_fire_noise_sensitivity {n : ℕ} (g : PNP.ThresholdGateRestrictionCore.Gate n)
    (vals : List Bool) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    noiseSens ε (fun x : Cube n => g.fire (PNP.ThresholdGateRestrictionCore.srcVal x vals)) ≤
      Real.sqrt (2 * ε) :=
  peres_halfspace_noise_sensitivity (gate_fire_isHalfspace g vals) h0 h1

/-- The library's `countTrue` is the Hamming weight. -/
theorem tg_countTrue_eq_weight {n : ℕ} (x : Cube n) :
    PNP.ThresholdGateRestrictionCore.countTrue x = weight x := by
  unfold PNP.ThresholdGateRestrictionCore.countTrue weight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases x i <;> rfl

/-- **The library's parity is `parityFn` (`tg_parity_eq_parityFn`).** -/
theorem tg_parity_eq_parityFn {n : ℕ} (x : Cube n) :
    PNP.ThresholdGateRestrictionCore.parity x = parityFn n x := by
  rw [PNP.ThresholdGateRestrictionCore.parity_eq_countTrue, tg_countTrue_eq_weight]
  show decide (weight x % 2 = 1) = decide (Odd (weight x))
  rw [decide_eq_decide, Nat.odd_iff]

/-- **Parity versus halfspaces, in the library's vocabulary:** if the library's `parity` on `n`
bits is an arbitrary function of `k` halfspaces, then `n ≤ k²`. -/
theorem tg_parity_halfspaces_lower_bound {n k : ℕ}
    (hf : IsFunctionOfHalfspaces k
      (fun x : Cube n => PNP.ThresholdGateRestrictionCore.parity x)) : n ≤ k ^ 2 := by
  have heq : (fun x : Cube n => PNP.ThresholdGateRestrictionCore.parity x) = parityFn n :=
    funext tg_parity_eq_parityFn
  rw [heq] at hf
  exact parity_halfspaces_lower_bound hf

/-! ## Section 3: Bridge to depth-3 threshold circuits with `AND` gates at the bottom -/

/-- A bottom `AND` gate of fan-in at most one has an affine `0/1` indicator. -/
theorem andGate_isAffine {n : ℕ} (A : PNP.Depth3ThresholdCircuitCore.AndGate (Fin n))
    (hA : A.length ≤ 1) :
    IsAffine (fun x : Cube n => if A.eval x = true then (1 : ℝ) else 0) := by
  match A, hA with
  | [], _ =>
    exact ⟨fun _ => 0, 1, fun x => by simp [PNP.Depth3ThresholdCircuitCore.AndGate.eval, linForm]⟩
  | [l], _ =>
    have heq : (fun x : Cube n =>
        if PNP.Depth3ThresholdCircuitCore.AndGate.eval [l] x = true then (1 : ℝ) else 0) =
          fun x => if x l.var = l.pol then (1 : ℝ) else 0 := by
      funext x
      simp [PNP.Depth3ThresholdCircuitCore.AndGate.eval, PNP.Depth3ThresholdCircuitCore.Lit.eval]
    rw [heq]
    exact isAffine_bit l.var l.pol
  | _ :: _ :: _, h =>
    simp only [List.length_cons] at h
    omega

/-- The count of true bottom gates of a middle gate with bottom fan-in at most one is affine. -/
theorem midGate_count_isAffine {n : ℕ} (g : PNP.Depth3ThresholdCircuitCore.MidGate (Fin n))
    (hg : ∀ i, (g.ands i).length ≤ 1) : IsAffine (fun x : Cube n => ((g.count x : ℕ) : ℝ)) := by
  have heq : (fun x : Cube n => ((g.count x : ℕ) : ℝ)) =
      fun x => ∑ i : Fin g.fanin, if (g.ands i).eval x = true then (1 : ℝ) else 0 := by
    funext x
    rw [Finset.sum_boole]
    rfl
  rw [heq]
  exact isAffine_finset_sum Finset.univ _ (fun i _ => andGate_isAffine (g.ands i) (hg i))

/-- A majority-type middle gate over bottom gates of fan-in at most one is a halfspace. -/
theorem midGate_isHalfspace {n : ℕ} (g : PNP.Depth3ThresholdCircuitCore.MidGate (Fin n))
    (hmaj : g.IsMaj) (hg : ∀ i, (g.ands i).length ≤ 1) :
    IsHalfspace (fun x : Cube n => g.eval x) := by
  obtain ⟨t, ht⟩ := hmaj
  have h := isHalfspace_of_affine_threshold (midGate_count_isAffine g hg) (t : ℝ)
  have heq : (fun x : Cube n => g.eval x) =
      fun x => decide ((t : ℝ) ≤ ((g.count x : ℕ) : ℝ)) := by
    funext x
    unfold PNP.Depth3ThresholdCircuitCore.MidGate.eval
    rw [ht]
    show decide (t ≤ g.count x) = _
    rw [decide_eq_decide]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [heq]
  exact h

/-- **`THR ∘ MAJ` circuits are functions of their middle gates
(`depth3_isFunctionOfHalfspaces`).** A depth-3 circuit of `PNP.Depth3ThresholdCircuitCore` whose
middle gates are majority-type and whose bottom gates have fan-in at most one is a function of
`s` halfspaces, where `s` is the number of middle gates. The top weights are arbitrary. -/
theorem depth3_isFunctionOfHalfspaces {n : ℕ}
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)) (hmid : ∀ j, (C.mid j).IsMaj)
    (hbot : C.BottomFaninLe 1) : IsFunctionOfHalfspaces C.s (fun x : Cube n => C.eval x) :=
  ⟨fun y => decide (C.θ ≤ ∑ j, C.wt j * PNP.Depth3ThresholdCircuitCore.boolInt (y j)),
    fun j x => (C.mid j).eval x,
    fun j => midGate_isHalfspace (C.mid j) (hmid j) (fun i => hbot j i), fun _ => rfl⟩

/-- **Noise sensitivity of `THR ∘ MAJ` circuits:** `NS_ε ≤ s · √(2ε)`. -/
theorem depth3_noise_sensitivity {n : ℕ}
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)) (hmid : ∀ j, (C.mid j).IsMaj)
    (hbot : C.BottomFaninLe 1) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    noiseSens ε (fun x : Cube n => C.eval x) ≤ C.s * Real.sqrt (2 * ε) :=
  kos04_k_halfspaces_noise_sensitivity (depth3_isFunctionOfHalfspaces C hmid hbot) h0 h1

/-- **Parity needs `√n` middle gates (`depth3_parity_lower_bound`).** A `THR ∘ MAJ` circuit with
bottom fan-in at most one that computes `PARITY_n` has `n ≤ s² ≤ size²`. -/
theorem depth3_parity_lower_bound {n : ℕ}
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)) (hmid : ∀ j, (C.mid j).IsMaj)
    (hbot : C.BottomFaninLe 1) (hcomp : C.Computes (parityFn n)) :
    n ≤ C.s ^ 2 ∧ n ≤ C.size ^ 2 := by
  have hfun : (fun x : Cube n => C.eval x) = parityFn n := funext hcomp
  have hf := depth3_isFunctionOfHalfspaces C hmid hbot
  rw [hfun] at hf
  have h1 := parity_halfspaces_lower_bound hf
  exact ⟨h1, h1.trans (Nat.pow_le_pow_left C.s_le_size 2)⟩

/-! ## Section 4: Bridge to linear threshold gates and `MAJ ∘ LTF` circuits -/

/-- The list fold `intSum` is the sum of the mapped list. -/
theorem intSum_eq_sum_map {α : Type} (l : List α) (f : α → ℤ) :
    PNP.ThresholdAndNaturalProofsFrontier.intSum l f = (l.map f).sum := by
  unfold PNP.ThresholdAndNaturalProofsFrontier.intSum
  have key : ∀ (l : List α) (acc : ℤ),
      l.foldl (fun acc a => acc + f a) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      ring
  rw [key]
  simp

/-- The weighted sum of an `LTFGate` is an affine function of the inputs. -/
theorem ltfGate_weightedSum_isAffine {n : ℕ}
    (g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n) :
    IsAffine (fun x : Cube n => ((g.weightedSum x : ℤ) : ℝ)) := by
  have heq : (fun x : Cube n => ((g.weightedSum x : ℤ) : ℝ)) =
      fun x => ∑ i : Fin n, (g.weights i : ℝ) * (if x i = true then (1 : ℝ) else 0) := by
    funext x
    unfold PNP.ThresholdAndNaturalProofsFrontier.LTFGate.weightedSum
    rw [intSum_eq_sum_map, ← Fin.sum_univ_def, Int.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases x i <;> simp
  rw [heq]
  exact isAffine_finset_sum Finset.univ _ (fun i _ => (isAffine_bit i true).const_mul _)

/-- **`LTFGate`s are halfspaces (`ltfGate_isHalfspace`).** -/
theorem ltfGate_isHalfspace {n : ℕ} (g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n) :
    IsHalfspace (fun x : Cube n => g.eval x) := by
  have h := isHalfspace_of_affine_threshold (ltfGate_weightedSum_isAffine g) (g.threshold : ℝ)
  have heq : (fun x : Cube n => g.eval x) =
      fun x => decide ((g.threshold : ℝ) ≤ ((g.weightedSum x : ℤ) : ℝ)) := by
    funext x
    unfold PNP.ThresholdAndNaturalProofsFrontier.LTFGate.eval
    rw [decide_eq_decide]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [heq]
  exact h

/-- The Boolean function on the cube computed by a `MAJ ∘ LTF` circuit of
`PNP.ThresholdAndNaturalProofsFrontier`: strict majority of its bottom gates. -/
def majLTFCube {m : ℕ} (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit m) :
    Cube m → Bool :=
  fun x => decide (C.gates.length + 1 ≤ 2 * (C.gates.filter (fun g => g.eval x)).length)

/-- The word-level evaluation of a `MAJ ∘ LTF` circuit is `majLTFCube` of the word's assignment. -/
theorem majLTF_eval_eq {m : ℕ} (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit m)
    (w : PNP.ThresholdAndNaturalProofsFrontier.Word) :
    C.eval w = majLTFCube C (PNP.ConstructiveKarpLipton.wordAssignment (m := m) w) := rfl

/-- **`MAJ ∘ LTF` circuits are functions of their bottom gates
(`majLTF_isFunctionOfHalfspaces`).** A `MAJ ∘ LTF` circuit with `L` bottom gates of arbitrary
weight is a function of `L` halfspaces. -/
theorem majLTF_isFunctionOfHalfspaces {m : ℕ}
    (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit m) :
    IsFunctionOfHalfspaces C.gates.length (majLTFCube C) := by
  refine ⟨fun y => decide (C.gates.length + 1 ≤ 2 * ((List.ofFn y).filter id).length),
    fun i x => (C.gates.get i).eval x, fun i => ltfGate_isHalfspace (C.gates.get i),
    fun x => ?_⟩
  have hlist : List.ofFn (fun i : Fin C.gates.length => (C.gates.get i).eval x) =
      C.gates.map (fun g => g.eval x) := by
    have h1 : List.ofFn (fun i : Fin C.gates.length => (C.gates.get i).eval x) =
        List.map (fun g => g.eval x) (List.ofFn C.gates.get) :=
      (List.map_ofFn (f := C.gates.get) (g := fun g => g.eval x)).symm
    rw [h1, List.ofFn_get]
  show decide (C.gates.length + 1 ≤ 2 * (C.gates.filter (fun g => g.eval x)).length) =
    decide (C.gates.length + 1 ≤
      2 * ((List.ofFn (fun i : Fin C.gates.length => (C.gates.get i).eval x)).filter id).length)
  rw [hlist, List.filter_map, List.length_map]
  rfl

/-- **Noise sensitivity of `MAJ ∘ LTF` circuits:** `NS_ε ≤ L · √(2ε)` for `L` bottom gates. -/
theorem majLTF_noise_sensitivity {m : ℕ}
    (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit m) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 2) : noiseSens ε (majLTFCube C) ≤ C.gates.length * Real.sqrt (2 * ε) :=
  kos04_k_halfspaces_noise_sensitivity (majLTF_isFunctionOfHalfspaces C) h0 h1

/-- **Parity needs `√n` bottom gates in `MAJ ∘ LTF` (`majLTF_parity_lower_bound`).** A
`MAJ ∘ LTF` circuit computing `PARITY_n` on the cube has at least `√n` bottom gates, whatever
their weights. -/
theorem majLTF_parity_lower_bound {n : ℕ}
    (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit n)
    (hcomp : majLTFCube C = parityFn n) : n ≤ C.gates.length ^ 2 := by
  have hf := majLTF_isFunctionOfHalfspaces C
  rw [hcomp] at hf
  exact parity_halfspaces_lower_bound hf

/-! ## Section 5: Bridge to the Walsh–Hadamard transform of the XOR-communication module -/

/-- The sign of a sum in `ZMod 2` is the product of the signs. -/
theorem walshSign_add (a b : ZMod 2) :
    PNP.XORCommFourierSparsityCore.walshSignF ℝ (decide (a + b = 1)) =
      PNP.XORCommFourierSparsityCore.walshSignF ℝ (decide (a = 1)) *
        PNP.XORCommFourierSparsityCore.walshSignF ℝ (decide (b = 1)) := by
  have h : decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
    fin_cases a <;> fin_cases b <;> decide
  rw [h, PNP.XORCommFourierSparsityCore.walshSignF_xor]

/-- The sign of a finite sum in `ZMod 2` is the product of the signs of the terms. -/
theorem walshSign_sum {ι : Type} (s : Finset ι) (a : ι → ZMod 2) :
    PNP.XORCommFourierSparsityCore.walshSignF ℝ (decide (∑ i ∈ s, a i = 1)) =
      ∏ i ∈ s, PNP.XORCommFourierSparsityCore.walshSignF ℝ (decide (a i = 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : decide ((0 : ZMod 2) = 1) = false := by decide
    rw [Finset.sum_empty, Finset.prod_empty, h0]
    rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, walshSign_add, ih]

/-- **Walsh characters are the characters `chi` (`walshCharF_eq_chi`).** The character of the
XOR-communication module indexed by the bit vector `S` is `chi` of the support of `S`. -/
theorem walshCharF_eq_chi {n : ℕ} (S x : Cube n) :
    PNP.XORCommFourierSparsityCore.walshCharF ℝ S x = chi (suppEquiv n S) x := by
  unfold PNP.XORCommFourierSparsityCore.walshCharF PNP.XORCommFourierSparsityCore.f2Dot
  rw [dotProduct, walshSign_sum, chi_eq_prod_univ]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hmem : i ∈ suppEquiv n S ↔ S i = true := by simp [suppEquiv]
  rcases hS : S i with _ | _ <;> rcases hx : x i with _ | _ <;>
    simp [PNP.XORCommFourierSparsityCore.walshSignF, PNP.XORCommFourierSparsityCore.vecZMod,
      hmem, hS, hx]

/-- **The two Fourier transforms agree (`xc_fourierCoeff_eq`).** -/
theorem xc_fourierCoeff_eq {n : ℕ} (g : Cube n → ℝ) (S : Cube n) :
    PNP.XORCommFourierSparsityCore.fourierCoeff ℝ g S = fourierCoeff g (suppEquiv n S) := by
  unfold PNP.XORCommFourierSparsityCore.fourierCoeff fourierCoeff
  simp only [walshCharF_eq_chi]
  rw [div_eq_inv_mul]

/-- The `±1` encoding of the XOR-communication module is `signFn`. -/
theorem xc_boolSign_eq {n : ℕ} (f : Cube n → Bool) :
    PNP.XORCommFourierSparsityCore.boolSign ℝ f = signFn f := rfl

/-- **Fourier tail concentration in the Walsh basis (`kos04_fourier_tail_published`).** For a
function of `k` halfspaces, the Walsh–Hadamard coefficients of the XOR-communication module on
bit vectors of Hamming weight at least `d` have total squared mass at most `4k/√d`. -/
theorem kos04_fourier_tail_published {n k : ℕ} {f : Cube n → Bool}
    (hf : IsFunctionOfHalfspaces k f) {d : ℕ} (hd : 0 < d) :
    ∑ S ∈ (Finset.univ : Finset (Cube n)).filter (fun S => d ≤ weight S),
        PNP.XORCommFourierSparsityCore.fourierCoeff ℝ
          (PNP.XORCommFourierSparsityCore.boolSign ℝ f) S ^ 2 ≤ 4 * k / Real.sqrt d := by
  have h := kos04_fourier_tail_concentration hf hd
  rw [fourierTail, Finset.sum_filter] at h
  rw [Finset.sum_filter]
  refine le_trans (le_of_eq ?_) h
  refine Fintype.sum_equiv (suppEquiv n) _ _ (fun S => ?_)
  rw [xc_fourierCoeff_eq, xc_boolSign_eq]
  rfl

/-! ## Section 6: The four pillars -/

/-- **Pillar 1: Boolean Fourier analysis, noise sensitivity, and Peres's theorem.** -/
structure PeresHalfspaceNoiseSensitivity : Prop where
  -- Boolean Parseval: `∑_S f̂(S)² = 1`.
  parseval : ∀ {n : ℕ} (f : Cube n → Bool),
    ∑ S : Finset (Fin n), fourierCoeff (signFn f) S ^ 2 = 1
  -- The spectral formula `NS_ε(f) = (1/2) ∑_S (1 - (1 - 2ε)^{|S|}) f̂(S)²`.
  noiseSens_fourier : ∀ {n : ℕ} (ε : ℝ) (f : Cube n → Bool),
    noiseSens ε f = (1 / 2) *
      ∑ S : Finset (Fin n), (1 - (1 - 2 * ε) ^ S.card) * fourierCoeff (signFn f) S ^ 2
  -- Subadditivity: `NS_ε(g(h_1, …, h_k)) ≤ ∑_i NS_ε(h_i)`.
  subadditive : ∀ {n k : ℕ} {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (g : (Fin k → Bool) → Bool)
    (h : Fin k → Cube n → Bool),
    noiseSens ε (fun x => g (fun i => h i x)) ≤ ∑ i, noiseSens ε (h i)
  -- Peres's theorem: `NS_ε(h) ≤ √(2ε)` for every halfspace.
  peres : ∀ {n : ℕ} {h : Cube n → Bool}, IsHalfspace h → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 →
    noiseSens ε h ≤ Real.sqrt (2 * ε)
  -- Peres's theorem for explicit real weights and threshold.
  peres_ltf : ∀ {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 →
    noiseSens ε (ltf w θ) ≤ Real.sqrt (2 * ε)

/-- Pillar 1 holds. -/
theorem peres_halfspace_noise_sensitivity_pillar : PeresHalfspaceNoiseSensitivity where
  parseval := parseval_signFn
  noiseSens_fourier := noiseSens_eq_fourier_sum
  subadditive := fun h0 h1 g h => noiseSens_comp_le_sum h0 h1 g h
  peres := fun hh _ h0 h1 => peres_halfspace_noise_sensitivity hh h0 h1
  peres_ltf := fun w θ _ h0 h1 => peres_ltf_noise_sensitivity w θ h0 h1

/-- **Pillar 2: noise sensitivity, Fourier tails, and influence of functions of `k`
halfspaces.** -/
structure KHalfspaceFourierTailConcentration : Prop where
  -- `NS_ε(f) ≤ k√(2ε)` for functions of `k` halfspaces.
  noise : ∀ {n k : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f → ∀ {ε : ℝ}, 0 ≤ ε →
    ε ≤ 1 / 2 → noiseSens ε f ≤ k * Real.sqrt (2 * ε)
  -- Fourier tail: `∑_{|S| ≥ d} f̂(S)² ≤ 4k/√d`.
  tail : ∀ {n k : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f → ∀ {d : ℕ}, 0 < d →
    fourierTail f d ≤ 4 * k / Real.sqrt d
  -- Low-degree concentration: weight below degree `d ≥ 16k²/γ²` is at least `1 - γ`.
  lowDegree : ∀ {n k : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f → ∀ {d : ℕ}, 0 < d →
    ∀ {γ : ℝ}, 0 < γ → 16 * (k : ℝ) ^ 2 / γ ^ 2 ≤ d → 1 - γ ≤ fourierLow f d
  -- Total influence: `Inf(f) ≤ k√n`.
  influence : ∀ {n k : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f →
    totalInfluence f ≤ k * Real.sqrt n
  -- Parity: `NS_ε(PARITY_n) = (1 - (1 - 2ε)^n)/2`.
  parityNoise : ∀ (n : ℕ) (ε : ℝ), noiseSens ε (parityFn n) = (1 - (1 - 2 * ε) ^ n) / 2
  -- Parity is not a function of fewer than `√n` halfspaces.
  parityLower : ∀ {n k : ℕ}, IsFunctionOfHalfspaces k (parityFn n) → n ≤ k ^ 2
  -- Parity is a function of `n` halfspaces.
  parityUpper : ∀ n : ℕ, IsFunctionOfHalfspaces n (parityFn n)
  -- Majority attains the `√ε` rate up to constants at `ε = 1/(2n)`.
  majorityTight : ∀ m : ℕ,
    Real.sqrt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) / 12 ≤
        noiseSens (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (majority (2 * m + 1)) ∧
      noiseSens (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (majority (2 * m + 1)) ≤
        Real.sqrt (2 * (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))))

/-- Pillar 2 holds. -/
theorem k_halfspace_fourier_tail_concentration_pillar : KHalfspaceFourierTailConcentration where
  noise := fun hf _ h0 h1 => kos04_k_halfspaces_noise_sensitivity hf h0 h1
  tail := fun hf _ hd => kos04_fourier_tail_concentration hf hd
  lowDegree := fun hf _ hd0 _ hγ hd => kos04_low_degree_weight hf hd0 hγ hd
  influence := fun hf => kos04_k_halfspaces_influence_bound hf
  parityNoise := noiseSens_parity
  parityLower := fun hf => parity_halfspaces_lower_bound hf
  parityUpper := parity_isFunctionOfHalfspaces
  majorityTight := majority_noiseSens_tight

/-- **Pillar 3: the low-degree algorithm and polynomial threshold degree.** -/
structure LMNLearningAndPTFDegreeBounds : Prop where
  -- Variance of an empirical Fourier coefficient: `(1 - f̂(S)²)/M`.
  variance : ∀ {n M : ℕ}, 0 < M → ∀ (f : Cube n → Bool) (S : Finset (Fin n)),
    sampleAvg (fun ω : Fin M → Cube n => (empCoeff f ω S - fourierCoeff (signFn f) S) ^ 2) =
      (1 - fourierCoeff (signFn f) S ^ 2) / M
  -- Expected error of the low-degree algorithm for functions of `k` halfspaces.
  learning : ∀ {n k M : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f → 0 < M →
    ∀ d : ℕ, sampleAvg (fun ω : Fin M → Cube n =>
        errorRate f (signHyp (lowDegPoly d (empCoeff f ω)))) ≤
      ((n : ℝ) + 1) ^ d / M + 4 * k / Real.sqrt ((d + 1 : ℕ) : ℝ)
  -- Accuracy `ε` with `d + 1 ≥ 64k²/ε²` and `M ≥ 2(n+1)^d/ε`.
  learningEps : ∀ {n k M d : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f → ∀ {ε : ℝ},
    0 < ε → 64 * (k : ℝ) ^ 2 / ε ^ 2 ≤ ((d + 1 : ℕ) : ℝ) → 2 * ((n : ℝ) + 1) ^ d / ε ≤ M →
    sampleAvg (fun ω : Fin M → Cube n =>
        errorRate f (signHyp (lowDegPoly d (empCoeff f ω)))) ≤ ε
  -- The threshold degree of parity is exactly `n`.
  parityPTF : ∀ n d : ℕ, HasPTFDegree (parityFn n) d ↔ n ≤ d
  -- Thresholds of `k` integer-weight halfspaces have threshold degree `k(⌊log₂ N⌋ + 1)ℓ`.
  thresholdPTF : ∀ {n k : ℕ} (u : Fin k → ℤ) (t : ℤ) (H : Fin k → IntHalfspace n) {N ℓ : ℕ},
    (∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ)) → 1 ≤ ℓ → 6 * ∑ i, |u i| < (3 : ℤ) ^ ℓ →
    HasPTFDegree (intThresholdOfHalfspaces u t H) (k * ((Nat.log 2 N + 1) * ℓ))
  -- Intersections of `k` integer-weight halfspaces have threshold degree `O(k log k log N)`.
  intersectionPTF : ∀ {n k : ℕ} (H : Fin k → IntHalfspace n) {N : ℕ},
    (∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ)) →
    HasPTFDegree (halfspaceIntersection (fun i => (H i).eval))
      (k * ((Nat.log 2 N + 1) * (Nat.log 3 (6 * k) + 1)))
  -- Parity is not an intersection of few integer-weight halfspaces of small margin.
  parityNotIntersection : ∀ {n k : ℕ} (H : Fin k → IntHalfspace n) {N : ℕ},
    (∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ)) →
    parityFn n = halfspaceIntersection (fun i => (H i).eval) →
    n ≤ k * ((Nat.log 2 N + 1) * (Nat.log 3 (6 * k) + 1))

/-- Pillar 3 holds. -/
theorem lmn_learning_and_ptf_degree_bounds_pillar : LMNLearningAndPTFDegreeBounds where
  variance := fun hM f S => sampleAvg_sq_error hM f S
  learning := fun hf hM d => kos04_low_degree_learning hf hM d
  learningEps := fun hf _ hε hd hM => kos04_low_degree_learning_eps hf hε hd hM
  parityPTF := parity_ptf_degree_iff
  thresholdPTF := fun u t H _ _ hN hℓ hW => kos04_threshold_of_halfspaces_ptf u t H hN hℓ hW
  intersectionPTF := fun H _ hN => kos04_intersection_ptf_degree H hN
  parityNotIntersection := fun H _ hN hpar => parity_not_intersection_of_few_halfspaces H hN hpar

/-- **Pillar 4: bridges to the library's threshold-circuit and Fourier modules.** -/
structure PublishedThresholdAndFourierBridges : Prop where
  -- Every arbitrary-weight threshold gate is a halfspace of the inputs.
  gateHalfspace : ∀ {n : ℕ} (g : PNP.ThresholdGateRestrictionCore.Gate n) (vals : List Bool),
    IsHalfspace (fun x : Cube n => g.fire (PNP.ThresholdGateRestrictionCore.srcVal x vals))
  -- The library's parity is `parityFn`.
  parityAgree : ∀ {n : ℕ} (x : Cube n),
    PNP.ThresholdGateRestrictionCore.parity x = parityFn n x
  -- `THR ∘ MAJ` circuits with bottom fan-in at most one computing parity have `n ≤ s²`.
  depth3Parity : ∀ {n : ℕ} (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)),
    (∀ j, (C.mid j).IsMaj) → C.BottomFaninLe 1 → C.Computes (parityFn n) →
    n ≤ C.s ^ 2 ∧ n ≤ C.size ^ 2
  -- Every `LTFGate` is a halfspace.
  ltfHalfspace : ∀ {n : ℕ} (g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n),
    IsHalfspace (fun x : Cube n => g.eval x)
  -- `MAJ ∘ LTF` circuits computing parity have at least `√n` bottom gates.
  majLTFParity : ∀ {n : ℕ} (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit n),
    majLTFCube C = parityFn n → n ≤ C.gates.length ^ 2
  -- The Walsh–Hadamard transform of the XOR-communication module agrees with `fourierCoeff`.
  fourierAgree : ∀ {n : ℕ} (g : Cube n → ℝ) (S : Cube n),
    PNP.XORCommFourierSparsityCore.fourierCoeff ℝ g S = fourierCoeff g (suppEquiv n S)
  -- Fourier tail concentration in the Walsh basis.
  tailPublished : ∀ {n k : ℕ} {f : Cube n → Bool}, IsFunctionOfHalfspaces k f → ∀ {d : ℕ},
    0 < d →
    ∑ S ∈ (Finset.univ : Finset (Cube n)).filter (fun S => d ≤ weight S),
        PNP.XORCommFourierSparsityCore.fourierCoeff ℝ
          (PNP.XORCommFourierSparsityCore.boolSign ℝ f) S ^ 2 ≤ 4 * k / Real.sqrt d

/-- Pillar 4 holds. -/
theorem published_threshold_and_fourier_bridges_pillar : PublishedThresholdAndFourierBridges where
  gateHalfspace := gate_fire_isHalfspace
  parityAgree := tg_parity_eq_parityFn
  depth3Parity := fun C hmid hbot hcomp => depth3_parity_lower_bound C hmid hbot hcomp
  ltfHalfspace := ltfGate_isHalfspace
  majLTFParity := fun C hcomp => majLTF_parity_lower_bound C hcomp
  fourierAgree := xc_fourierCoeff_eq
  tailPublished := fun hf _ hd => kos04_fourier_tail_published hf hd

/-- **The capstone atlas:** the four pillars of the development of Klivans, O'Donnell, and
Servedio's *Learning intersections and thresholds of halfspaces*. -/
structure HalfspaceIntersectionsKOS04AtlasPackage : Prop where
  -- Pillar 1: Fourier analysis, noise sensitivity, and Peres's theorem.
  peres : PeresHalfspaceNoiseSensitivity
  -- Pillar 2: functions of `k` halfspaces.
  tail : KHalfspaceFourierTailConcentration
  -- Pillar 3: the low-degree algorithm and polynomial threshold degree.
  learning : LMNLearningAndPTFDegreeBounds
  -- Pillar 4: bridges to the library.
  bridges : PublishedThresholdAndFourierBridges

/-- **Capstone instantiation (`halfspace_intersections_kos04_atlas`).** All four pillars hold. -/
theorem halfspace_intersections_kos04_atlas : HalfspaceIntersectionsKOS04AtlasPackage where
  peres := peres_halfspace_noise_sensitivity_pillar
  tail := k_halfspace_fourier_tail_concentration_pillar
  learning := lmn_learning_and_ptf_degree_bounds_pillar
  bridges := published_threshold_and_fourier_bridges_pillar

end PNP.HalfspaceIntersectionsKOS04Atlas
