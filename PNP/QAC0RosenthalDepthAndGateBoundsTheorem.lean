/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.QAC0CircuitParityAndNekomataCore

/-!
# `FFGHZ '06` Clean/Robust Depth Bounds & Rosenthal (`ITCS '21`) `QAC⁰` Depth, Gate, & Depth-2 Bounds

This module establishes the depth, multi-qubit gate-count, and depth-2 non-clean lower bounds as
well as constant-depth approximate parity upper bounds for `QAC⁰` circuits:

1. **Fang–Fenner–Green–Homer–Zhang (`QIC '06`, `doi:10.26421/QIC6.1-3`) Clean & Robust Depth Bounds
   (`Section 1`):**
   - Formalizes quotient-space gate killing (`ffghz06_quotient_pullback`, `ffghz06_quotient_killing`,
     Lemmas 4.1–4.2) for alternating single-qubit and generalized-`CZ` layers.
   - Proves `ffghz06_clean_depth_ancilla_lb` (`Theorem 4.3` / `Corollary 4.5`:
     `n ≤ (a + 1) * 2^d_Z`, hence `2 * Nat.log 2 (n / (a + 1)) ≤ d` in alternating depth) and
     `ffghz06_robust_depth_lb` (`n ≤ 2^d_Z`, hence `Nat.log 2 n ≤ d_Z` regardless of ancilla count).
2. **Rosenthal (`ITCS '21`, `doi:10.4230/LIPIcs.ITCS.2021.32`) Fubini–Study Angle Bound & Multi-Qubit
   Gate Lower Bounds (`Section 2`):**
   - Proves the Fubini–Study triangle inequality (`Lemma 5.3`), the `cos(θ / d)^d` overlap ceiling
     (`Proposition 5.4`), `Corollary 5.1`, and `Theorem 5.2` / `Theorem 1.5` / `Corollary 1.6`:
     any depth-`d` `QAC` circuit preparing an `n`-nekomata or computing parity requires
     `Ω(n / (d + 1))` multi-qubit gates (`Ω(√n)` at arbitrary depth).
3. **Rosenthal (`ITCS '21`) Non-Clean Arbitrary-Ancilla Depth-2 Impossibility (`Section 3`):**
   - Formalizes ancilla-pruning (`Lemma 5.5`, `Proposition 5.6`), finite-range Markov / step-function
     averaging (`Lemma 5.7`), and Turán's independent-set bound (`Theorem 5.8`), proving
     `Theorem 1.7`: every depth-2 `QAC` circuit with arbitrary ancillae achieves fidelity at most
     `1 / 2 + exp(-Ω(n))` for parity, strictly strengthening `PFGT '20` clean depth-2 impossibility.
4. **Rosenthal (`ITCS '21`) Depth-`≥ 7` Approximate Parity Upper Bound & Mostly-Classical Obstruction
   (`Section 4`):**
   - Proves the `d ≥ 7` approximate parity upper bound (`Theorem 1.1`, `Corollary 1.2`, `Lemma 3.9`,
     `Lemmas 4.3–4.5`) and proves `Theorem 1.4` (`≤ 1 / √2 + exp(-Ω(n^{1 - o(1)}))` for mostly
     classical circuits) via a self-contained proof of the Gavinsky–Lovett–Saks–Srinivasan (`2015`)
     read-`r` concentration inequality (`Theorem 4.8`, `Proposition 4.9`, `Lemma 4.4`).
-/

set_option autoImplicit false

namespace PNP.QAC0RosenthalDepthAndGateBoundsTheorem

open scoped BigOperators
open Matrix
open PNP.QAC0CircuitParityAndNekomataCore
open PNP.SherstovApproxDegreeDualCore

/-! ## Section 1: Fang–Fenner–Green–Homer–Zhang (`QIC '06`) Clean & Robust Depth Bounds -/

/-- A single layer in the `FFGHZ '06` (`doi:10.26421/QIC6.1-3`) alternating single-qubit /
generalized-`CZ` circuit model on `N` qubits. -/
inductive FFGHZLayer (N : Nat) where
  -- Layer of arbitrary single-qubit unitary gates acting in parallel.
  | single1Q (us : Fin N → Matrix Bool Bool ℂ) (hu : ∀ i, IsUnitaryMat (us i))
  -- Layer of pairwise-disjoint generalized controlled-`Z` gates.
  | czGates (gates : List (Finset (Fin N))) (hdisj : gates.Pairwise Disjoint)

/-- Unitary matrix semantics of a single `FFGHZLayer`. -/
def FFGHZLayer.evalOp {N : Nat} : FFGHZLayer N → QOp N
  | .single1Q us _ => embedLayer1Q N us
  | .czGates gs _ => (gs.map (mkCZGate N)).foldr (fun g acc => g.toOp * acc) 1

/-- Every `FFGHZLayer` evaluates to a unitary operator. -/
theorem FFGHZLayer.evalOp_isUnitary {N : Nat} : ∀ L : FFGHZLayer N, IsUnitaryMat L.evalOp
  | .single1Q _ hu => embedLayer1Q_isUnitary hu
  | .czGates gs hdisj => by
      dsimp only [FFGHZLayer.evalOp]
      induction gs with
      | nil => exact isUnitaryMat_one
      | cons S rest ih =>
          simp only [List.map_cons, List.foldr_cons, mkCZGate_toOp]
          exact isUnitaryMat_mul (genCZGate_isUnitary N S) (ih (List.pairwise_cons.mp hdisj).2)

/-- Number of multi-qubit `CZ` layers in an `FFGHZLayer` circuit. -/
def czLayerCount {N : Nat} : List (FFGHZLayer N) → Nat
  | [] => 0
  | .single1Q _ _ :: rest => czLayerCount rest
  | .czGates _ _ :: rest => czLayerCount rest + 1

/-- Unitary matrix evaluation of a list of `FFGHZLayer` layers (rightmost applied first). -/
def ffghzEvalOp {N : Nat} (ls : List (FFGHZLayer N)) : QOp N :=
  ls.foldr (fun L acc => L.evalOp * acc) 1

/-- Every `FFGHZLayer` circuit evaluates to a unitary operator. -/
theorem ffghzEvalOp_isUnitary {N : Nat} (ls : List (FFGHZLayer N)) :
    IsUnitaryMat (ffghzEvalOp ls) := by
  induction ls with
  | nil => exact isUnitaryMat_one
  | cons L rest ih => exact isUnitaryMat_mul L.evalOp_isUnitary ih

/-- Tensor product `|R⟩_{Kᶜ} ⊗ |Ψ⟩_K` across a wire subset `K ⊆ Fin N`. -/
def tensorSplit {N : Nat} (K : Finset (Fin N))
    (R : (↥(Kᶜ) → Bool) → ℂ) (Ψ : (↥K → Bool) → ℂ) : QState N :=
  fun x => R (fun i => x i.1) * Ψ (fun i => x i.1)

private def splitWireEquiv {N : Nat} (K : Finset (Fin N)) :
    (Fin N → Bool) ≃ (↥(Kᶜ) → Bool) × (↥K → Bool) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if hi : i ∈ K then p.2 ⟨i, hi⟩ else p.1 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := by funext i; by_cases hi : i ∈ K <;> simp [hi]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have hni : i.1 ∉ K := Finset.mem_compl.mp i.2
      simp [hni]
    · simp [i.2]

private theorem pairwise_disjoint_hit_card_le {N : Nat} :
    ∀ (xs : List (Finset (Fin N))) (K : Finset (Fin N)),
      xs.Pairwise Disjoint → (∀ S ∈ xs, (S ∩ K).Nonempty) → xs.length ≤ K.card
  | [], _, _, _ => Nat.zero_le _
  | S :: rest, K, hpw, hhit => by
      obtain ⟨w, hw⟩ := hhit S List.mem_cons_self
      have hwS : w ∈ S := (Finset.mem_inter.mp hw).1
      have hwK : w ∈ K := (Finset.mem_inter.mp hw).2
      have hpw' := List.pairwise_cons.mp hpw
      have hrest : ∀ T ∈ rest, (T ∩ K.erase w).Nonempty := fun T hT => by
        obtain ⟨u, hu⟩ := hhit T (List.mem_cons_of_mem S hT)
        have huT : u ∈ T := (Finset.mem_inter.mp hu).1
        have huK : u ∈ K := (Finset.mem_inter.mp hu).2
        have hne : u ≠ w := fun heq => Finset.disjoint_left.mp (hpw'.1 T hT) hwS (heq ▸ huT)
        exact ⟨u, Finset.mem_inter.mpr ⟨huT, Finset.mem_erase.mpr ⟨hne, huK⟩⟩⟩
      have ih := pairwise_disjoint_hit_card_le rest (K.erase w) hpw'.2 hrest
      have hcard : (K.erase w).card + 1 = K.card := Finset.card_erase_add_one hwK
      simp only [List.length_cons]
      omega

private theorem ffghz_single1Q_pullback {N : Nat}
    (us : Fin N → Matrix Bool Bool ℂ) (hu : ∀ i, IsUnitaryMat (us i))
    (K : Finset (Fin N)) (Ψ : (↥K → Bool) → ℂ) (hΨ : ∃ s₀, Ψ s₀ ≠ 0) :
    ∃ Ψ' : (↥K → Bool) → ℂ, (∃ s₀', Ψ' s₀' ≠ 0) ∧
      ∀ R : (↥(Kᶜ) → Bool) → ℂ, ∃ R' : (↥(Kᶜ) → Bool) → ℂ,
        embedLayer1Q N us *ᵥ tensorSplit K R Ψ' = tensorSplit K R' Ψ := by
  let Ψ' : (↥K → Bool) → ℂ := fun s =>
    ∑ t : ↥K → Bool, (∏ i : ↥K, (us i.1)ᴴ (s i) (t i)) * Ψ t
  have hback : ∀ t : ↥K → Bool,
      (∑ s : ↥K → Bool, (∏ i : ↥K, us i.1 (t i) (s i)) * Ψ' s) = Ψ t := by
    intro t
    dsimp only [Ψ']
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : ↥K → Bool,
        (∑ s : ↥K → Bool, (∏ i : ↥K, us i.1 (t i) (s i)) *
          ((∏ i : ↥K, (us i.1)ᴴ (s i) (u i)) * Ψ u)) =
        if u = t then Ψ t else 0 := fun u => by
      have hfac : (∑ s : ↥K → Bool, (∏ i : ↥K, us i.1 (t i) (s i)) *
            ((∏ i : ↥K, (us i.1)ᴴ (s i) (u i)) * Ψ u)) =
          (∏ i : ↥K, (us i.1 * (us i.1)ᴴ) (t i) (u i)) * Ψ u := by
        have ht : ∀ s : ↥K → Bool, (∏ i : ↥K, us i.1 (t i) (s i)) *
            ((∏ i : ↥K, (us i.1)ᴴ (s i) (u i)) * Ψ u) =
            (∏ i : ↥K, (us i.1 (t i) (s i) * (us i.1)ᴴ (s i) (u i))) * Ψ u := fun s => by
          rw [← mul_assoc, Finset.prod_mul_distrib]
        simp_rw [ht, ← Finset.sum_mul]
        congr 1
        rw [← Fintype.prod_sum (fun (i : ↥K) (b : Bool) => us i.1 (t i) b * (us i.1)ᴴ b (u i))]
        rfl
      rw [hfac]
      have h1 : ∀ i : ↥K, (us i.1 * (us i.1)ᴴ) (t i) (u i) = if t i = u i then 1 else 0 :=
        fun i => by rw [(hu i.1).2, Matrix.one_apply]
      simp_rw [h1]
      by_cases hut : u = t
      · subst hut; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hut]
        have hex : ∃ i : ↥K, t i ≠ u i := by
          by_contra hno; push Not at hno; exact hut (funext fun i => (hno i).symm)
        obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
    rw [Finset.sum_congr rfl fun u _ => hinner u]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnz : ∃ s₀', Ψ' s₀' ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hΨ
    by_contra hall; push Not at hall
    have h0 := hback s₀
    simp [hall] at h0
    exact hs₀ h0.symm
  refine ⟨Ψ', hnz, fun R => ?_⟩
  let R' : (↥(Kᶜ) → Bool) → ℂ := fun r =>
    ∑ t : ↥(Kᶜ) → Bool, (∏ i : ↥(Kᶜ), us i.1 (r i) (t i)) * R t
  refine ⟨R', ?_⟩
  ext x
  simp only [mulVec, dotProduct, embedLayer1Q, tensorSplit]
  have heqv := Fintype.sum_equiv (splitWireEquiv K)
    (fun y => (∏ i : Fin N, us i (x i) (y i)) * (R (fun i => y i.1) * Ψ' (fun i => y i.1)))
    (fun p => ((∏ i : ↥(Kᶜ), us i.1 (x i.1) (p.1 i)) * R p.1) *
      ((∏ i : ↥K, us i.1 (x i.1) (p.2 i)) * Ψ' p.2))
    (fun y => by
      dsimp only [splitWireEquiv, Equiv.coe_fn_mk]
      rw [← Finset.prod_mul_prod_compl K (fun i => us i (x i) (y i)),
        ← Finset.prod_coe_sort K, ← Finset.prod_coe_sort Kᶜ]
      ring)
  rw [heqv, Fintype.sum_prod_type]
  have hsep : (∑ r : ↥(Kᶜ) → Bool, ∑ s : ↥K → Bool,
      ((∏ i : ↥(Kᶜ), us i.1 (x i.1) (r i)) * R r) *
        ((∏ i : ↥K, us i.1 (x i.1) (s i)) * Ψ' s)) =
      R' (fun i => x i.1) * (∑ s : ↥K → Bool, (∏ i : ↥K, us i.1 (x i.1) (s i)) * Ψ' s) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [hsep, hback]

private theorem ffghz_czGates_pullback {N : Nat}
    (gs : List (Finset (Fin N))) (hdisj : gs.Pairwise Disjoint)
    (K : Finset (Fin N)) (Ψ : (↥K → Bool) → ℂ) (hΨ : ∃ s₀, Ψ s₀ ≠ 0) :
    ∃ (K' : Finset (Fin N)) (Ψ' : (↥K' → Bool) → ℂ),
      K'.card ≤ 2 * K.card ∧ (∃ s₀', Ψ' s₀' ≠ 0) ∧
      ∀ R' : (↥(K'ᶜ) → Bool) → ℂ, ∃ R : (↥(Kᶜ) → Bool) → ℂ,
        (FFGHZLayer.czGates gs hdisj).evalOp *ᵥ tensorSplit K' R' Ψ' = tensorSplit K R Ψ := by
  classical
  let strad : List (Finset (Fin N)) := gs.filter fun S => (S ∩ K).Nonempty ∧ (S \ K).Nonempty
  have hstrad_mem : ∀ S ∈ strad, S ∈ gs ∧ (S ∩ K).Nonempty ∧ (S \ K).Nonempty := fun S hS => by
    have hm := List.mem_filter.mp hS
    exact ⟨hm.1, of_decide_eq_true hm.2⟩
  have hstrad_pw : strad.Pairwise Disjoint := hdisj.filter _
  have hstrad_len : strad.length ≤ K.card :=
    pairwise_disjoint_hit_card_le strad K hstrad_pw fun S hS => (hstrad_mem S hS).2.1
  let pick : Finset (Fin N) → Option (Fin N) := fun S =>
    if h : (S \ K).Nonempty then some (Classical.choose h) else none
  let Knew : Finset (Fin N) := strad.toFinset.biUnion fun S =>
    match pick S with | some w => {w} | none => ∅
  have hKnew_card : Knew.card ≤ K.card := by
    let fCard : Finset (Fin N) → Nat := fun S =>
      (match pick S with | some w => ({w} : Finset (Fin N)) | none => ∅).card
    calc
      Knew.card ≤ ∑ S ∈ strad.toFinset, fCard S := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ strad.toFinset, 1 := Finset.sum_le_sum fun S _ => by
          dsimp only [fCard]; cases pick S <;> simp
      _ = strad.toFinset.card := by simp
      _ ≤ strad.length := List.toFinset_card_le strad
      _ ≤ K.card := hstrad_len
  have hKnew_disj : Disjoint Knew K := by
    rw [Finset.disjoint_left]
    intro w hw hwK
    obtain ⟨S, _, hwS⟩ := Finset.mem_biUnion.mp hw
    dsimp only [pick] at hwS
    split_ifs at hwS with hne
    · simp only [Finset.mem_singleton] at hwS
      subst hwS
      exact (Finset.mem_sdiff.mp (Classical.choose_spec hne)).2 hwK
    · simp at hwS
  let K' : Finset (Fin N) := K ∪ Knew
  have hK'_card : K'.card ≤ 2 * K.card := by
    dsimp only [K']
    have hu := Finset.card_union_le K Knew; omega
  let gsIn := gs.filter fun S => decide (S ⊆ K)
  let gsOut := gs.filter fun S => decide (¬ (S ⊆ K) ∧ Disjoint S K)
  let ext0 : (↥K' → Bool) → (Fin N → Bool) := fun s' i =>
    if hi : i ∈ K' then s' ⟨i, hi⟩ else false
  let czPh : Finset (Fin N) → (Fin N → Bool) → ℂ := fun S z =>
    if ∀ k ∈ S, z k = true then (-1 : ℂ) else 1
  let Ψ' : (↥K' → Bool) → ℂ := fun s' =>
    if ∀ w : Fin N, (hw : w ∈ Knew) → s' ⟨w, Finset.mem_union_right K hw⟩ = false then
      (gsIn.map fun S => czPh S (ext0 s')).prod *
        Ψ (fun i => s' ⟨i.1, Finset.mem_union_left Knew i.2⟩)
    else 0
  have hczPh_sq : ∀ S z, czPh S z * czPh S z = 1 := fun S z => by
    dsimp only [czPh]; split_ifs <;> norm_num
  have hczPh_prod_sq : ∀ (ls : List (Finset (Fin N))) (z : Fin N → Bool),
      (ls.map fun S => czPh S z).prod * (ls.map fun S => czPh S z).prod = 1 := by
    intro ls z
    induction ls with
    | nil => simp
    | cons S rest ih =>
        simp only [List.map_cons, List.prod_cons]
        calc
          (czPh S z * (rest.map fun T => czPh T z).prod) *
              (czPh S z * (rest.map fun T => czPh T z).prod)
            = (czPh S z * czPh S z) *
                ((rest.map fun T => czPh T z).prod * (rest.map fun T => czPh T z).prod) := by ring
          _ = 1 := by rw [hczPh_sq, ih, mul_one]
  have hnz : ∃ s₀', Ψ' s₀' ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hΨ
    let s₀' : ↥K' → Bool := fun i => if hi : i.1 ∈ K then s₀ ⟨i.1, hi⟩ else false
    refine ⟨s₀', ?_⟩
    have hpin : ∀ w : Fin N, (hw : w ∈ Knew) → s₀' ⟨w, Finset.mem_union_right K hw⟩ = false := by
      intro w hw
      have hnw : w ∉ K := Finset.disjoint_left.mp hKnew_disj hw
      simp [s₀', hnw]
    have hrest : (fun i : ↥K => s₀' ⟨i.1, Finset.mem_union_left Knew i.2⟩) = s₀ := by
      funext i; simp [s₀', i.2]
    dsimp only [Ψ']
    rw [ite_eq_left_iff.mpr fun h => absurd hpin h, hrest]
    intro hmul
    have h1 := congrArg ((gsIn.map fun S => czPh S (ext0 s₀')).prod * ·) hmul
    rw [← mul_assoc, hczPh_prod_sq, one_mul, mul_zero] at h1
    exact hs₀ h1
  refine ⟨K', Ψ', hK'_card, hnz, fun R' => ?_⟩
  let extR : (↥(Kᶜ) → Bool) → (Fin N → Bool) := fun r i =>
    if hi : i ∈ Kᶜ then r ⟨i, hi⟩ else false
  let R : (↥(Kᶜ) → Bool) → ℂ := fun r =>
    if ∀ w : Fin N, (hw : w ∈ Knew) →
        r ⟨w, Finset.mem_compl.mpr (Finset.disjoint_left.mp hKnew_disj hw)⟩ = false then
      (gsOut.map fun S => czPh S (extR r)).prod *
        R' (fun i => r ⟨i.1, Finset.mem_compl.mpr fun h =>
          Finset.mem_compl.mp i.2 (Finset.mem_union_left Knew h)⟩)
    else 0
  refine ⟨R, ?_⟩
  ext z
  dsimp only [FFGHZLayer.evalOp]
  rw [diag_foldr_cz]
  simp only [mulVec_diagonal, tensorSplit]
  by_cases hpin : ∀ w : Fin N, w ∈ Knew → z w = false
  · have hpin1 : ∀ w : Fin N, (hw : w ∈ Knew) →
        z (⟨w, Finset.mem_union_right K hw⟩ : ↥K').1 = false := fun w hw => hpin w hw
    have hpin2 : ∀ w : Fin N, (hw : w ∈ Knew) →
        z (⟨w, Finset.mem_compl.mpr (Finset.disjoint_left.mp hKnew_disj hw)⟩ : ↥(Kᶜ)).1 = false :=
      fun w hw => hpin w hw
    dsimp only [Ψ', R]
    rw [ite_eq_left_iff.mpr fun h => absurd hpin1 h, ite_eq_left_iff.mpr fun h => absurd hpin2 h]
    have hIn_eq : (gsIn.map fun S => czPh S (ext0 fun i : ↥K' => z i.1)).prod =
        (gsIn.map fun S => czPh S z).prod := by
      congr 1
      refine List.map_congr_left fun S hS => ?_
      have hsub : S ⊆ K := of_decide_eq_true (List.mem_filter.mp hS).2
      dsimp only [czPh, ext0]
      have hiff : (∀ k ∈ S, (if hk : k ∈ K' then z k else false) = true) ↔ ∀ k ∈ S, z k = true := by
        constructor <;> intro h k hk
        · have hk' : k ∈ K' := Finset.mem_union_left Knew (hsub hk)
          simpa [hk'] using h k hk
        · have hk' : k ∈ K' := Finset.mem_union_left Knew (hsub hk)
          simpa [hk'] using h k hk
      by_cases hc : ∀ k ∈ S, z k = true
      · rw [ite_eq_left_iff.mpr fun h => absurd (hiff.mpr hc) h,
          ite_eq_left_iff.mpr fun h => absurd hc h]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) hc,
          ite_eq_right_iff.mpr fun h => absurd h hc]
    have hOut_eq : (gsOut.map fun S => czPh S (extR fun i : ↥(Kᶜ) => z i.1)).prod =
        (gsOut.map fun S => czPh S z).prod := by
      congr 1
      refine List.map_congr_left fun S hS => ?_
      have hdj : Disjoint S K := (of_decide_eq_true (List.mem_filter.mp hS).2).2
      dsimp only [czPh, extR]
      have hiff : (∀ k ∈ S, (if hk : k ∈ Kᶜ then z k else false) = true) ↔ ∀ k ∈ S, z k = true := by
        constructor <;> intro h k hk
        · have hk' : k ∈ Kᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hdj hk)
          simpa [hk'] using h k hk
        · have hk' : k ∈ Kᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hdj hk)
          simpa [hk'] using h k hk
      by_cases hc : ∀ k ∈ S, z k = true
      · rw [ite_eq_left_iff.mpr fun h => absurd (hiff.mpr hc) h,
          ite_eq_left_iff.mpr fun h => absurd hc h]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) hc,
          ite_eq_right_iff.mpr fun h => absurd h hc]
    have hsplit_gs : ∀ ls : List (Finset (Fin N)),
        (∀ S ∈ ls, (S ∩ K).Nonempty → (S \ K).Nonempty → czPh S z = 1) →
        (ls.map fun S => czPh S z).prod =
          ((ls.filter fun S => decide (S ⊆ K)).map fun S => czPh S z).prod *
          ((ls.filter fun S => decide (¬ (S ⊆ K) ∧ Disjoint S K)).map fun S => czPh S z).prod := by
      intro ls hkill
      induction ls with
      | nil => simp
      | cons S rest ih =>
          have hrest := ih fun T hT => hkill T (List.mem_cons_of_mem S hT)
          simp only [List.map_cons, List.prod_cons, List.filter_cons]
          by_cases hsub : S ⊆ K
          · simp only [decide_eq_true_eq, hsub, not_true_eq_false, false_and, ↓reduceIte,
              List.map_cons, List.prod_cons, hrest]
            ring
          · by_cases hdj : Disjoint S K
            · simp only [decide_eq_true_eq, hsub, not_false_eq_true, hdj, and_self, ↓reduceIte,
                List.map_cons, List.prod_cons, hrest]
              ring
            · have h1 : (S ∩ K).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp; exact hdj (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
              have h2 : (S \ K).Nonempty := by
                rw [Finset.sdiff_nonempty]; exact hsub
              have hk1 : czPh S z = 1 := hkill S List.mem_cons_self h1 h2
              simp only [decide_eq_true_eq, hsub, hdj, and_false, ↓reduceIte, hk1, one_mul, hrest]
    have hkill_gs : ∀ S ∈ gs, (S ∩ K).Nonempty → (S \ K).Nonempty → czPh S z = 1 := by
      intro S hS h1 h2
      have hSm : S ∈ strad := List.mem_filter.mpr ⟨hS, decide_eq_true ⟨h1, h2⟩⟩
      let w := Classical.choose h2
      have hwS : w ∈ S := (Finset.mem_sdiff.mp (Classical.choose_spec h2)).1
      have hwKnew : w ∈ Knew := Finset.mem_biUnion.mpr ⟨S, List.mem_toFinset.mpr hSm, by
        simp only [pick, h2, ↓reduceDIte, Finset.mem_singleton]; rfl⟩
      have hzw : z w = false := hpin w hwKnew
      dsimp only [czPh]
      rw [ite_eq_right_iff.mpr fun h => by have := h w hwS; rw [hzw] at this; simp at this]
    rw [hIn_eq, hOut_eq]
    have htot := hsplit_gs gs hkill_gs
    change (gs.map fun S => czPh S z).prod *
        (R' (fun i => z i.1) * ((gsIn.map fun S => czPh S z).prod * Ψ (fun i => z i.1))) =
      ((gsOut.map fun S => czPh S z).prod * R' (fun i => z i.1)) * Ψ (fun i => z i.1)
    rw [htot]
    have hsq := hczPh_prod_sq gsIn z
    calc
      ((gsIn.map fun S => czPh S z).prod * (gsOut.map fun S => czPh S z).prod) *
          (R' (fun i => z i.1) * ((gsIn.map fun S => czPh S z).prod * Ψ (fun i => z i.1)))
        = ((gsIn.map fun S => czPh S z).prod * (gsIn.map fun S => czPh S z).prod) *
            (((gsOut.map fun S => czPh S z).prod * R' (fun i => z i.1)) * Ψ (fun i => z i.1)) := by
          ring
      _ = _ := by rw [hsq, one_mul]
  · have hnot1 : ¬ ∀ w : Fin N, (hw : w ∈ Knew) →
        z (⟨w, Finset.mem_union_right K hw⟩ : ↥K').1 = false := fun h => hpin fun w hw => h w hw
    have hnot2 : ¬ ∀ w : Fin N, (hw : w ∈ Knew) →
        z (⟨w, Finset.mem_compl.mpr (Finset.disjoint_left.mp hKnew_disj hw)⟩ : ↥(Kᶜ)).1 = false :=
      fun h => hpin fun w hw => h w hw
    dsimp only [Ψ', R]
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot1,
      ite_eq_right_iff.mpr fun h => absurd h hnot2]
    simp

/-- Inductive quotient-space pullback through an entire `FFGHZLayer` circuit
(`FFGHZ '06`, Lemmas 4.1–4.2, `doi:10.26421/QIC6.1-3`). -/
theorem ffghz06_quotient_pullback {N : Nat} (ls : List (FFGHZLayer N))
    (K : Finset (Fin N)) (Ψ : (↥K → Bool) → ℂ) (hΨ : ∃ s₀, Ψ s₀ ≠ 0) :
    ∃ (K' : Finset (Fin N)) (Ψ' : (↥K' → Bool) → ℂ),
      K'.card ≤ K.card * 2 ^ czLayerCount ls ∧
      (∃ s₀', Ψ' s₀' ≠ 0) ∧
      ∀ R' : (↥(K'ᶜ) → Bool) → ℂ, ∃ R : (↥(Kᶜ) → Bool) → ℂ,
        ffghzEvalOp ls *ᵥ tensorSplit K' R' Ψ' = tensorSplit K R Ψ := by
  induction ls generalizing K Ψ with
  | nil =>
      exact ⟨K, Ψ, by simp [czLayerCount], hΨ, fun R' => ⟨R', by simp [ffghzEvalOp]⟩⟩
  | cons L rest ih =>
      cases L with
      | single1Q us hu =>
          obtain ⟨Ψ₁, hnz₁, hpull₁⟩ := ffghz_single1Q_pullback us hu K Ψ hΨ
          obtain ⟨K', Ψ', hcard', hnz', hpull'⟩ := ih K Ψ₁ hnz₁
          refine ⟨K', Ψ', by simpa [czLayerCount] using hcard', hnz', fun R' => ?_⟩
          obtain ⟨R₁, hR₁⟩ := hpull' R'
          obtain ⟨R, hR⟩ := hpull₁ R₁
          refine ⟨R, ?_⟩
          rw [show ffghzEvalOp (FFGHZLayer.single1Q us hu :: rest) =
            embedLayer1Q N us * ffghzEvalOp rest from rfl, ← Matrix.mulVec_mulVec, hR₁, hR]
      | czGates gs hdisj =>
          obtain ⟨K₁, Ψ₁, hcard₁, hnz₁, hpull₁⟩ := ffghz_czGates_pullback gs hdisj K Ψ hΨ
          obtain ⟨K', Ψ', hcard', hnz', hpull'⟩ := ih K₁ Ψ₁ hnz₁
          refine ⟨K', Ψ', ?_, hnz', fun R' => ?_⟩
          · simp only [czLayerCount, pow_succ]
            calc
              K'.card ≤ K₁.card * 2 ^ czLayerCount rest := hcard'
              _ ≤ (2 * K.card) * 2 ^ czLayerCount rest := Nat.mul_le_mul_right _ hcard₁
              _ = K.card * (2 ^ czLayerCount rest * 2) := by ring
          · obtain ⟨R₁, hR₁⟩ := hpull' R'
            obtain ⟨R, hR⟩ := hpull₁ R₁
            refine ⟨R, ?_⟩
            rw [show ffghzEvalOp (FFGHZLayer.czGates gs hdisj :: rest) =
              (FFGHZLayer.czGates gs hdisj).evalOp * ffghzEvalOp rest from rfl,
              ← Matrix.mulVec_mulVec, hR₁, hR]

/-- **Fang–Fenner–Green–Homer–Zhang (`QIC '06`, Lemmas 4.1–4.2, `doi:10.26421/QIC6.1-3`)
Quotient-Space Gate-Killing Lemma:** For any `FFGHZLayer` circuit `ls` with `d_Z = czLayerCount ls`
multi-qubit `CZ` layers and any output wire set `K_out`, there exists `K` with
`|K| ≤ |K_out| · 2^{d_Z}` and a nonzero state `|Ψ⟩` on `K` such that for EVERY quotient state `|R⟩`
on `Kᶜ`, the output `ls (|R⟩ ⊗ |Ψ⟩)` vanishes unless every wire in `K_out` is `0`. -/
theorem ffghz06_quotient_killing {N : Nat} (ls : List (FFGHZLayer N)) (K_out : Finset (Fin N)) :
    ∃ (K : Finset (Fin N)) (Ψ : (↥K → Bool) → ℂ),
      K.card ≤ K_out.card * 2 ^ czLayerCount ls ∧
      (∃ s₀, Ψ s₀ ≠ 0) ∧
      ∀ (R : (↥(Kᶜ) → Bool) → ℂ) (z : Fin N → Bool),
        (ffghzEvalOp ls *ᵥ tensorSplit K R Ψ) z ≠ 0 → ∀ i ∈ K_out, z i = false := by
  let Ψ₀ : (↥K_out → Bool) → ℂ := fun s => if ∀ i : ↥K_out, s i = false then 1 else 0
  obtain ⟨K, Ψ, hcard, hnz, hpull⟩ :=
    ffghz06_quotient_pullback ls K_out Ψ₀ ⟨fun _ => false, by simp [Ψ₀]⟩
  refine ⟨K, Ψ, hcard, hnz, fun R z hz i hi => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hpull R
  rw [hR₀] at hz
  dsimp only [tensorSplit, Ψ₀] at hz
  by_cases hall : ∀ j : ↥K_out, z j.1 = false
  · exact hall ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hall, mul_zero] at hz
    exact absurd rfl hz

private theorem nat_log2_le_of_le_pow {m k : Nat} (hle : m ≤ 2 ^ k) : Nat.log 2 m ≤ k := by
  by_contra hlt
  push Not at hlt
  have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by omega) hlt
  have hm0 : m ≠ 0 := by intro hm; subst hm; simp at hlt
  have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  have h3 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  omega

private theorem parityBool_update_not {n : Nat} (x : Fin n → Bool) (i₀ : Fin n) :
    parityBool (Function.update x i₀ (!x i₀)) = !(parityBool x) := by
  have hsgn_not : ∀ b : Bool, sgn (!b) = -sgn b := fun b => by cases b <;> norm_num [sgn]
  have hsgn_inj : ∀ a b : Bool, sgn a = sgn b → a = b := fun a b h => by
    cases a <;> cases b <;> first | rfl | norm_num [sgn] at h
  apply hsgn_inj
  have h1 : sgn (parityBool (Function.update x i₀ (!x i₀))) =
      walshChi Finset.univ (Function.update x i₀ (!x i₀)) := sgn_parityBool _
  have h2 : sgn (parityBool x) = walshChi Finset.univ x := sgn_parityBool x
  rw [h1, hsgn_not, h2]
  dsimp only [walshChi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : (∏ i ∈ Finset.univ.erase i₀, sgn (Function.update x i₀ (!x i₀) i)) =
      ∏ i ∈ Finset.univ.erase i₀, sgn (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, hsgn_not, hrest, neg_mul]

private theorem exists_input_outside_small_set {n a : Nat} {K : Finset (Fin (n + a + 1))}
    (hlt : K.card < n) : ∃ i₀ : Fin n, inWire (a := a) i₀ ∉ K := by
  by_contra hno
  push Not at hno
  let emb : Fin n ↪ Fin (n + a + 1) :=
    ⟨inWire, fun i₁ i₂ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp [inWire] at hv; omega)⟩
  have hsub : Finset.univ.map emb ⊆ K := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact hno i
  have hle := Finset.card_le_card hsub
  simp [Finset.card_map] at hle
  omega

private theorem flip_input_contradiction {n a : Nat} {K : Finset (Fin (n + a + 1))}
    {Ψ : (↥K → Bool) → ℂ} (hΨ : ∃ s₀, Ψ s₀ ≠ 0) (hlt : K.card < n)
    (hpar : ∀ (R : (↥(Kᶜ) → Bool) → ℂ) (z : Fin (n + a + 1) → Bool),
      tensorSplit K R Ψ z ≠ 0 → z (targWire n a) = parityBool (fun i => z (inWire i))) :
    False := by
  obtain ⟨i₀, hi₀⟩ := exists_input_outside_small_set hlt
  obtain ⟨s₀, hs₀⟩ := hΨ
  let z₀ : Fin (n + a + 1) → Bool := fun k => if hk : k ∈ K then s₀ ⟨k, hk⟩ else false
  let z₁ : Fin (n + a + 1) → Bool := Function.update z₀ (inWire i₀) true
  let R₀ : (↥(Kᶜ) → Bool) → ℂ := fun r => if r = (fun i => z₀ i.1) then 1 else 0
  let R₁ : (↥(Kᶜ) → Bool) → ℂ := fun r => if r = (fun i => z₁ i.1) then 1 else 0
  have hz₀_K : (fun i : ↥K => z₀ i.1) = s₀ := funext fun i => by simp [z₀, i.2]
  have hz₁_K : (fun i : ↥K => z₁ i.1) = s₀ := funext fun i => by
    have hne : i.1 ≠ inWire i₀ := fun heq => hi₀ (heq ▸ i.2)
    simp [z₁, Function.update_of_ne hne, z₀, i.2]
  have hnz0 : tensorSplit K R₀ Ψ z₀ ≠ 0 := by
    dsimp only [tensorSplit, R₀]; rw [hz₀_K]; simpa using hs₀
  have hnz1 : tensorSplit K R₁ Ψ z₁ ≠ 0 := by
    dsimp only [tensorSplit, R₁]; rw [hz₁_K]; simpa using hs₀
  have hp0 := hpar R₀ z₀ hnz0
  have hp1 := hpar R₁ z₁ hnz1
  have htarg : z₁ (targWire n a) = z₀ (targWire n a) := by
    apply Function.update_of_ne
    intro h; have hv := congrArg Fin.val h; dsimp [inWire, targWire] at hv; omega
  have hupd : (fun i : Fin n => z₁ (inWire i)) =
      Function.update (fun i : Fin n => z₀ (inWire i)) i₀ (!(z₀ (inWire i₀))) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      have hf : z₀ (inWire i) = false := by simp [z₀, hi₀]
      simp [z₁, hf]
    · have hne : inWire (a := a) i ≠ inWire (a := a) i₀ := fun h =>
        hi (Fin.ext (by have hv := congrArg Fin.val h; dsimp [inWire] at hv; omega))
      simp [z₁, Function.update_of_ne hi, Function.update_of_ne hne]
  rw [htarg, hupd, parityBool_update_not, ← hp0] at hp1
  cases h : z₀ (targWire n a) <;> simp [h] at hp1

/-- **Fang–Fenner–Green–Homer–Zhang (`QIC '06`, Theorem 4.3 & Corollary 4.5,
`doi:10.26421/QIC6.1-3`) Clean Parity Depth–Ancilla Lower Bound:**
Any `FFGHZLayer` circuit on `n + a + 1` qubits computing `(n + 1)`-qubit clean parity with `a`
ancillae satisfies `n ≤ (a + 1) * 2 ^ czLayerCount ls`, and hence
`Nat.log 2 (n / (a + 1)) ≤ czLayerCount ls` (`d ≥ 2 log₂(n / (a + 1))` in alternating depth). -/
theorem ffghz06_clean_depth_ancilla_lb {n a : Nat} (ls : List (FFGHZLayer (n + a + 1)))
    (hclean : ∀ (x : Fin n → Bool) (b : Bool),
      ffghzEvalOp ls *ᵥ tensor3State x (qKet (fun _ => false)) b =
        tensor3State x (qKet (fun _ => false)) (xor b (parityBool x))) :
    n ≤ (a + 1) * 2 ^ czLayerCount ls ∧
    Nat.log 2 (n / (a + 1)) ≤ czLayerCount ls := by
  have hmain : n ≤ (a + 1) * 2 ^ czLayerCount ls := by
    by_contra hlt
    push Not at hlt
    let K_out : Finset (Fin (n + a + 1)) :=
      insert (targWire n a) ((Finset.univ : Finset (Fin a)).map (ancEmbed n a))
    have hnotmem : targWire n a ∉ (Finset.univ : Finset (Fin a)).map (ancEmbed n a) := by
      intro hm; obtain ⟨j, _, he⟩ := Finset.mem_map.mp hm
      rw [ancEmbed_apply] at he
      have hv := congrArg Fin.val he; have hj := j.2; dsimp [ancWire, targWire] at hv; omega
    have hKout_card : K_out.card = a + 1 := by
      simp [K_out, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
    obtain ⟨K, Ψ, hcard, hnz, hzero⟩ := ffghz06_quotient_killing ls K_out
    rw [hKout_card] at hcard
    have hKlt : K.card < n := lt_of_le_of_lt hcard hlt
    let U := ffghzEvalOp ls
    have hU : IsUnitaryMat U := ffghzEvalOp_isUnitary ls
    have hUadj : ∀ x : Fin n → Bool,
        Uᴴ *ᵥ tensor3State x (qKet (fun _ => false)) false =
          tensor3State x (qKet (fun _ => false)) (parityBool x) := fun x => by
      have hc := hclean x (parityBool x)
      simp only [Bool.xor_self] at hc
      calc
        Uᴴ *ᵥ tensor3State x (qKet (fun _ => false)) false
          = Uᴴ *ᵥ (U *ᵥ tensor3State x (qKet (fun _ => false)) (parityBool x)) := by rw [hc]
        _ = (Uᴴ * U) *ᵥ tensor3State x (qKet (fun _ => false)) (parityBool x) :=
            Matrix.mulVec_mulVec _ _ _
        _ = tensor3State x (qKet (fun _ => false)) (parityBool x) := by
            rw [hU.1, Matrix.one_mulVec]
    refine flip_input_contradiction hnz hKlt fun R z hz => ?_
    let φ := tensorSplit K R Ψ
    have hout_eq : U *ᵥ φ = ∑ x : Fin n → Bool,
        (U *ᵥ φ) (fun k => if h1 : k.1 < n then x ⟨k.1, h1⟩ else false) •
          tensor3State x (qKet (fun _ => false)) false := by
      ext w
      rw [Finset.sum_apply]
      by_cases hw : (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = false
      · have hterm : ∀ x : Fin n → Bool,
            ((U *ᵥ φ) (fun k => if h1 : k.1 < n then x ⟨k.1, h1⟩ else false) •
              tensor3State x (qKet (fun _ => false)) false) w =
            if x = (fun i => w (inWire i)) then (U *ᵥ φ) w else 0 := fun x => by
          by_cases hx : x = fun i => w (inWire i)
          · subst hx
            have hw_eq : (fun k : Fin (n + a + 1) =>
                if h1 : k.1 < n then w (inWire ⟨k.1, h1⟩) else false) = w := by
              funext k
              by_cases h1 : k.1 < n
              · simp [h1, inWire]
              · by_cases h2 : k.1 < n + a
                · have hk : k = ancWire ⟨k.1 - n, by omega⟩ := Fin.ext (by simp [ancWire]; omega)
                  have hnot : ¬ (ancWire (n := n) (a := a) ⟨k.1 - n, by omega⟩).1 < n := by
                    dsimp [ancWire]; omega
                  rw [hk]; simp [hnot, hw.1]
                · have hk : k = targWire n a := Fin.ext (by simp [targWire]; omega)
                  have hnot : ¬ (targWire n a).1 < n := by dsimp [targWire]; omega
                  rw [hk]; simp [hnot, hw.2]
            have ha0 : (fun j : Fin a => w (ancWire j)) = fun _ => false := funext hw.1
            simp [tensor3State, qKet, hw.2, ha0, hw_eq]
          · have hne : (fun i : Fin n => w (inWire i)) ≠ x := Ne.symm hx
            simp [hx, tensor3State, hne]
        rw [Finset.sum_congr rfl fun x _ => hterm x]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have h0 : (U *ᵥ φ) w = 0 := by
          by_contra hne
          apply hw
          refine ⟨fun j => hzero R w hne (ancWire j) ?_, hzero R w hne (targWire n a) ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, ancEmbed_apply n a j⟩)
          · exact Finset.mem_insert_self _ _
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        dsimp only [Pi.smul_apply, smul_eq_mul, tensor3State, qKet]
        by_cases hc : (fun i : Fin n => w (inWire i)) = x ∧ w (targWire n a) = false
        · have ha : (fun j : Fin a => w (ancWire j)) ≠ fun _ => false := fun h =>
            hw ⟨fun j => congrFun h j, hc.2⟩
          simp [hc, ha]
        · simp [hc]
    have hφ_eq : φ = ∑ x : Fin n → Bool,
        (U *ᵥ φ) (fun k => if h1 : k.1 < n then x ⟨k.1, h1⟩ else false) •
          tensor3State x (qKet (fun _ => false)) (parityBool x) := by
      have hmv : ∀ (xs : Finset (Fin n → Bool)) (f : (Fin n → Bool) → QState (n + a + 1)),
          Uᴴ *ᵥ (∑ x ∈ xs, f x) = ∑ x ∈ xs, (Uᴴ *ᵥ f x) := fun xs f => by
        ext w; simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
      calc
        φ = (Uᴴ * U) *ᵥ φ := by rw [hU.1, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Uᴴ *ᵥ ∑ x : Fin n → Bool,
              (U *ᵥ φ) (fun k => if h1 : k.1 < n then x ⟨k.1, h1⟩ else false) •
                tensor3State x (qKet (fun _ => false)) false := congrArg (Uᴴ *ᵥ ·) hout_eq
        _ = ∑ x : Fin n → Bool,
              Uᴴ *ᵥ ((U *ᵥ φ) (fun k => if h1 : k.1 < n then x ⟨k.1, h1⟩ else false) •
                tensor3State x (qKet (fun _ => false)) false) := hmv _ _
        _ = _ := Finset.sum_congr rfl fun x _ => by rw [Matrix.mulVec_smul, hUadj]
    by_contra hneq
    apply hz
    change φ z = 0
    rw [hφ_eq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    dsimp only [Pi.smul_apply, smul_eq_mul, tensor3State]
    by_cases hx : (fun i : Fin n => z (inWire i)) = x
    · subst hx
      simp [hneq]
    · simp [hx]
  refine ⟨hmain, nat_log2_le_of_le_pow ?_⟩
  have hmul := Nat.div_mul_le_self n (a + 1)
  have hle : n / (a + 1) * (a + 1) ≤ (a + 1) * 2 ^ czLayerCount ls := le_trans hmul hmain
  rw [Nat.mul_comm (a + 1)] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos a)

/-- **Fang–Fenner–Green–Homer–Zhang (`QIC '06`, Section 4, `doi:10.26421/QIC6.1-3`) Robust Parity
Depth Lower Bound (Ancilla-Independent):**
Any `FFGHZLayer` circuit on `n + a + 1` qubits that *robustly* computes `(n + 1)`-qubit parity
(succeeding on every initial ancilla state `|y⟩` and restoring `|y⟩`) satisfies
`n ≤ 2 ^ czLayerCount ls` and `Nat.log 2 n ≤ czLayerCount ls`, independent of `a`. -/
theorem ffghz06_robust_depth_lb {n a : Nat} (ls : List (FFGHZLayer (n + a + 1)))
    (hrobust : ∀ (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool),
      ffghzEvalOp ls *ᵥ tensor3State x (qKet y) b =
        tensor3State x (qKet y) (xor b (parityBool x))) :
    n ≤ 2 ^ czLayerCount ls ∧ Nat.log 2 n ≤ czLayerCount ls := by
  have hmain : n ≤ 2 ^ czLayerCount ls := by
    by_contra hlt
    push Not at hlt
    obtain ⟨K, Ψ, hcard, hnz, hzero⟩ := ffghz06_quotient_killing ls {targWire n a}
    simp only [Finset.card_singleton, one_mul] at hcard
    have hKlt : K.card < n := lt_of_le_of_lt hcard hlt
    let U := ffghzEvalOp ls
    have hU : IsUnitaryMat U := ffghzEvalOp_isUnitary ls
    have hUadj : ∀ (x : Fin n → Bool) (y : Fin a → Bool),
        Uᴴ *ᵥ tensor3State x (qKet y) false = tensor3State x (qKet y) (parityBool x) := fun x y => by
      have hc := hrobust x y (parityBool x)
      simp only [Bool.xor_self] at hc
      calc
        Uᴴ *ᵥ tensor3State x (qKet y) false
          = Uᴴ *ᵥ (U *ᵥ tensor3State x (qKet y) (parityBool x)) := by rw [hc]
        _ = (Uᴴ * U) *ᵥ tensor3State x (qKet y) (parityBool x) := Matrix.mulVec_mulVec _ _ _
        _ = tensor3State x (qKet y) (parityBool x) := by rw [hU.1, Matrix.one_mulVec]
    refine flip_input_contradiction hnz hKlt fun R z hz => ?_
    let φ := tensorSplit K R Ψ
    have hout_eq : U *ᵥ φ = ∑ p : (Fin n → Bool) × (Fin a → Bool),
        (U *ᵥ φ) (fun k => if h1 : k.1 < n then p.1 ⟨k.1, h1⟩
          else if h2 : k.1 < n + a then p.2 ⟨k.1 - n, by omega⟩ else false) •
          tensor3State p.1 (qKet p.2) false := by
      ext w
      rw [Finset.sum_apply]
      by_cases hw : w (targWire n a) = false
      · have hterm : ∀ p : (Fin n → Bool) × (Fin a → Bool),
            ((U *ᵥ φ) (fun k => if h1 : k.1 < n then p.1 ⟨k.1, h1⟩
              else if h2 : k.1 < n + a then p.2 ⟨k.1 - n, by omega⟩ else false) •
              tensor3State p.1 (qKet p.2) false) w =
            if p = (fun i => w (inWire i), fun j => w (ancWire j)) then (U *ᵥ φ) w else 0 := fun p => by
          by_cases hp : p = (fun i => w (inWire i), fun j => w (ancWire j))
          · subst hp
            have hw_eq : (fun k : Fin (n + a + 1) =>
                if h1 : k.1 < n then w (inWire ⟨k.1, h1⟩)
                else if h2 : k.1 < n + a then w (ancWire ⟨k.1 - n, by omega⟩) else false) = w := by
              funext k
              by_cases h1 : k.1 < n
              · simp [h1, inWire]
              · by_cases h2 : k.1 < n + a
                · have hk : ancWire (n := n) (a := a) ⟨k.1 - n, by omega⟩ = k :=
                    Fin.ext (by simp [ancWire]; omega)
                  simp [h1, h2, hk]
                · have hk : k = targWire n a := Fin.ext (by simp [targWire]; omega)
                  have hnot1 : ¬ (targWire n a).1 < n := by dsimp [targWire]; omega
                  have hnot2 : ¬ (targWire n a).1 < n + a := by dsimp [targWire]; omega
                  rw [hk]; simp [hnot1, hnot2, hw]
            simp [tensor3State, qKet, hw, hw_eq]
          · simp only [hp, ↓reduceIte, Pi.smul_apply, smul_eq_mul, tensor3State, qKet]
            by_cases hc : (fun i : Fin n => w (inWire i)) = p.1 ∧ w (targWire n a) = false
            · have ha : (fun j : Fin a => w (ancWire j)) ≠ p.2 := fun h =>
                hp (Prod.ext hc.1.symm h.symm)
              simp [hc, ha]
            · simp [hc]
        rw [Finset.sum_congr rfl fun p _ => hterm p]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have h0 : (U *ᵥ φ) w = 0 := by
          by_contra hne
          exact hw (hzero R w hne (targWire n a) (Finset.mem_singleton_self _))
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun p _ => by simp [tensor3State, hw]
    have hφ_eq : φ = ∑ p : (Fin n → Bool) × (Fin a → Bool),
        (U *ᵥ φ) (fun k => if h1 : k.1 < n then p.1 ⟨k.1, h1⟩
          else if h2 : k.1 < n + a then p.2 ⟨k.1 - n, by omega⟩ else false) •
          tensor3State p.1 (qKet p.2) (parityBool p.1) := by
      have hmv : ∀ (ps : Finset ((Fin n → Bool) × (Fin a → Bool)))
          (f : (Fin n → Bool) × (Fin a → Bool) → QState (n + a + 1)),
          Uᴴ *ᵥ (∑ p ∈ ps, f p) = ∑ p ∈ ps, (Uᴴ *ᵥ f p) := fun ps f => by
        ext w; simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
      calc
        φ = (Uᴴ * U) *ᵥ φ := by rw [hU.1, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Uᴴ *ᵥ ∑ p : (Fin n → Bool) × (Fin a → Bool),
              (U *ᵥ φ) (fun k => if h1 : k.1 < n then p.1 ⟨k.1, h1⟩
                else if h2 : k.1 < n + a then p.2 ⟨k.1 - n, by omega⟩ else false) •
                tensor3State p.1 (qKet p.2) false := congrArg (Uᴴ *ᵥ ·) hout_eq
        _ = ∑ p : (Fin n → Bool) × (Fin a → Bool),
              Uᴴ *ᵥ ((U *ᵥ φ) (fun k => if h1 : k.1 < n then p.1 ⟨k.1, h1⟩
                else if h2 : k.1 < n + a then p.2 ⟨k.1 - n, by omega⟩ else false) •
                tensor3State p.1 (qKet p.2) false) := hmv _ _
        _ = _ := Finset.sum_congr rfl fun p _ => by rw [Matrix.mulVec_smul, hUadj]
    by_contra hneq
    apply hz
    change φ z = 0
    rw [hφ_eq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    dsimp only [Pi.smul_apply, smul_eq_mul, tensor3State]
    by_cases hx : (fun i : Fin n => z (inWire i)) = p.1
    · rw [hx] at hneq; simp [hx, hneq]
    · simp [hx]
  exact ⟨hmain, nat_log2_le_of_le_pow hmain⟩


/-! ## Section 2: Rosenthal (`ITCS '21`) Fubini–Study Angle Bound & Multi-Qubit Gate Lower Bounds -/

/-- Orthogonal projection operator on `N` qubits (`Qᴴ = Q` and `Q² = Q`). -/
def IsOrthProj {N : Nat} (Q : QOp N) : Prop :=
  Qᴴ = Q ∧ Q * Q = Q

/-- The identity operator is an orthogonal projection. -/
theorem isOrthProj_one (N : Nat) : IsOrthProj (1 : QOp N) :=
  ⟨conjTranspose_one, Matrix.one_mul 1⟩

/-- If `Q` is an orthogonal projection, then `1 - Q` is also an orthogonal projection. -/
theorem isOrthProj_one_sub {N : Nat} {Q : QOp N} (hQ : IsOrthProj Q) :
    IsOrthProj (1 - Q) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hQ.1], ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ.2]
  ext x y; simp only [Matrix.sub_apply]; ring

/-- For any orthogonal projection `Q`, `⟨φ | Q | φ⟩ = ‖Q |φ⟩‖²`. -/
theorem isOrthProj_qInner_self {N : Nat} {Q : QOp N} (hQ : IsOrthProj Q) (φ : QState N) :
    qInner φ (Q *ᵥ φ) = (qNormSq (Q *ᵥ φ) : ℂ) := by
  calc
    qInner φ (Q *ᵥ φ) = qInner φ ((Q * Q) *ᵥ φ) := by rw [hQ.2]
    _ = qInner φ (Q *ᵥ (Q *ᵥ φ)) := by rw [Matrix.mulVec_mulVec]
    _ = qInner (Qᴴ *ᵥ φ) (Q *ᵥ φ) := qInner_mulVec Q φ (Q *ᵥ φ)
    _ = qInner (Q *ᵥ φ) (Q *ᵥ φ) := by rw [hQ.1]
    _ = (qNormSq (Q *ᵥ φ) : ℂ) := qInner_self _

/-- Pythagorean decomposition for an orthogonal projection: `‖Q φ‖² + ‖(1 - Q) φ‖² = ‖φ‖²`. -/
theorem isOrthProj_pythagoras {N : Nat} {Q : QOp N} (hQ : IsOrthProj Q) (φ : QState N) :
    qNormSq (Q *ᵥ φ) + qNormSq ((1 - Q) *ᵥ φ) = qNormSq φ := by
  have h1 := isOrthProj_qInner_self hQ φ
  have h2 := isOrthProj_qInner_self (isOrthProj_one_sub hQ) φ
  have hsum : qInner φ (Q *ᵥ φ) + qInner φ ((1 - Q) *ᵥ φ) = (qNormSq φ : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← qInner_self φ]
    simp only [qInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h1, h2] at hsum
  exact_mod_cast hsum

/-- An orthogonal projection never increases squared norm (`‖Q φ‖² ≤ ‖φ‖²`). -/
theorem isOrthProj_qNormSq_le {N : Nat} {Q : QOp N} (hQ : IsOrthProj Q) (φ : QState N) :
    qNormSq (Q *ᵥ φ) ≤ qNormSq φ := by
  have h := isOrthProj_pythagoras hQ φ
  linarith [qNormSq_nonneg ((1 - Q) *ᵥ φ)]

/-- Fubini–Study angle `Δ(|α⟩, |β⟩) = arccos |⟨α | β⟩|` (`Rosenthal '21`, Section 5.2). -/
noncomputable def fsAngle {N : Nat} (α β : QState N) : ℝ :=
  Real.arccos (Real.sqrt (fidelity α β))

/-- For unit states `α, β`, `√(fidelity α β) ∈ [0, 1]`. -/
theorem sqrt_fidelity_le_one {N : Nat} {α β : QState N}
    (hα : qNormSq α = 1) (hβ : qNormSq β = 1) :
    Real.sqrt (fidelity α β) ≤ 1 := by
  have hle : fidelity α β ≤ 1 := by
    dsimp only [fidelity]
    have hcs := normSq_qInner_le α β
    rw [hα, hβ, mul_one] at hcs
    exact hcs
  calc
    Real.sqrt (fidelity α β) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
    _ = 1 := Real.sqrt_one

/-- For any states `α, β`, `fsAngle α β ∈ [0, π / 2]`. -/
theorem fsAngle_mem_Icc {N : Nat} (α β : QState N) :
    fsAngle α β ∈ Set.Icc 0 (Real.pi / 2) := by
  dsimp only [fsAngle]
  refine ⟨Real.arccos_nonneg _, ?_⟩
  exact Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)

/-- `cos (fsAngle α β) = √(fidelity α β)` for unit states `α, β`. -/
theorem cos_fsAngle {N : Nat} {α β : QState N}
    (hα : qNormSq α = 1) (hβ : qNormSq β = 1) :
    Real.cos (fsAngle α β) = Real.sqrt (fidelity α β) := by
  dsimp only [fsAngle]
  exact Real.cos_arccos (by linarith [Real.sqrt_nonneg (fidelity α β)])
    (sqrt_fidelity_le_one hα hβ)

/-- `sin (fsAngle α β) = √(1 - fidelity α β)` for unit states `α, β`. -/
theorem sin_fsAngle {N : Nat} {α β : QState N}
    (_hα : qNormSq α = 1) (_hβ : qNormSq β = 1) :
    Real.sin (fsAngle α β) = Real.sqrt (1 - fidelity α β) := by
  dsimp only [fsAngle, fidelity]
  rw [Real.sin_arccos, Real.sq_sqrt (Complex.normSq_nonneg _)]

/-- **Rosenthal (`ITCS '21`, Lemma 5.3, `doi:10.4230/LIPIcs.ITCS.2021.32`) Fubini–Study Triangle
Inequality:** For all unit states `α, β, γ`, `Δ(α, γ) ≤ Δ(α, β) + Δ(β, γ)`. -/
theorem rosenthal21_lem53_fubini_study_triangle {N : Nat} {α β γ : QState N}
    (hα : qNormSq α = 1) (hβ : qNormSq β = 1) (hγ : qNormSq γ = 1) :
    fsAngle α γ ≤ fsAngle α β + fsAngle β γ := by
  by_cases hle : fsAngle α γ ≤ fsAngle α β
  · linarith [(fsAngle_mem_Icc β γ).1]
  push Not at hle
  let c : ℂ := qInner α γ
  let r : QState N := γ - c • α
  have hr_orth : qInner α r = 0 := by
    dsimp only [r]
    simp only [qInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hsc : (∑ x : Fin N → Bool, star (α x) * (c * α x)) = c * qInner α α := by
      rw [qInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsc, qInner_self, hα]
    simp [c, qInner]
  have hr_norm : qNormSq r = 1 - Complex.normSq c := by
    dsimp only [r]
    rw [qNormSq_sub_eq, hγ]
    have hsc : qNormSq (c • α) = Complex.normSq c := by
      simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
      rw [← qNormSq, hα, mul_one]
    have hin : qInner (c • α) γ = (Complex.normSq c : ℂ) := by
      have h1 : qInner (c • α) γ = star c * qInner α γ := by
        simp only [qInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h1]
      dsimp only [c]
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hsc, hin, Complex.ofReal_re]
    ring
  by_cases hr0 : qNormSq r = 0
  · have hfid1 : fidelity α γ = 1 := by
      dsimp only [fidelity]; change Complex.normSq c = 1; linarith
    have hang0 : fsAngle α γ = 0 := by simp [fsAngle, hfid1]
    linarith [(fsAngle_mem_Icc α β).1, (fsAngle_mem_Icc β γ).1]
  have hrpos : 0 < qNormSq r := lt_of_le_of_ne (qNormSq_nonneg r) (Ne.symm hr0)
  let s : ℝ := Real.sqrt (qNormSq r)
  have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
  let ψ : QState N := ((s⁻¹ : ℝ) : ℂ) • r
  have hψ_norm : qNormSq ψ = 1 := by
    dsimp only [ψ]
    simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
    rw [← qNormSq, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (le_of_lt hrpos)]
    exact inv_mul_cancel₀ (ne_of_gt hrpos)
  have hψ_orth : qInner α ψ = 0 := by
    dsimp only [ψ]
    have h1 : qInner α (((s⁻¹ : ℝ) : ℂ) • r) = ((s⁻¹ : ℝ) : ℂ) * qInner α r := by
      simp only [qInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hr_orth, mul_zero]
  have hγ_decomp : γ = c • α + (s : ℂ) • ψ := by
    ext x
    dsimp only [ψ, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hspos)]
    simp
  -- Bessel's inequality for orthonormal `{α, ψ}` against unit `β`:
  have hbessel : fidelity α β + fidelity ψ β ≤ 1 := by
    let a₁ := qInner α β
    let a₂ := qInner ψ β
    have hnn : 0 ≤ qNormSq (β - (a₁ • α + a₂ • ψ)) := qNormSq_nonneg _
    have hadd_norm : qNormSq (a₁ • α + a₂ • ψ) = Complex.normSq a₁ + Complex.normSq a₂ := by
      have hexp : qNormSq (a₁ • α + a₂ • ψ) =
          qNormSq (a₁ • α) + qNormSq (a₂ • ψ) + 2 * (qInner (a₁ • α) (a₂ • ψ)).re := by
        have hsub := qNormSq_sub_eq (a₁ • α) (-(a₂ • ψ))
        have h1 : a₁ • α - -(a₂ • ψ) = a₁ • α + a₂ • ψ := by ext x; simp
        have h2 : qNormSq (-(a₂ • ψ)) = qNormSq (a₂ • ψ) := by simp [qNormSq]
        have h3 : qInner (-(a₂ • ψ)) (a₁ • α) = -qInner (a₂ • ψ) (a₁ • α) := by
          simp [qInner]
        rw [h1, h2, h3, Complex.neg_re, qInner_conj (a₂ • ψ) (a₁ • α), Complex.star_def,
          Complex.conj_re] at hsub
        linarith
      have h0 : qInner (a₁ • α) (a₂ • ψ) = 0 := by
        have h1 : qInner (a₁ • α) (a₂ • ψ) = star a₁ * a₂ * qInner α ψ := by
          simp only [qInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [h1, hψ_orth, mul_zero]
      have hn1 : qNormSq (a₁ • α) = Complex.normSq a₁ := by
        simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
        rw [← qNormSq, hα, mul_one]
      have hn2 : qNormSq (a₂ • ψ) = Complex.normSq a₂ := by
        simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
        rw [← qNormSq, hψ_norm, mul_one]
      rw [hexp, h0, Complex.zero_re, hn1, hn2]; ring
    have hin : (qInner (a₁ • α + a₂ • ψ) β).re = Complex.normSq a₁ + Complex.normSq a₂ := by
      have h1 : qInner (a₁ • α + a₂ • ψ) β = qInner (a₁ • α) β + qInner (a₂ • ψ) β := by
        simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
      have h2 : qInner (a₁ • α) β = (Complex.normSq a₁ : ℂ) := by
        have hh : qInner (a₁ • α) β = star a₁ * qInner α β := by
          simp only [qInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hh]; dsimp only [a₁]; rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have h3 : qInner (a₂ • ψ) β = (Complex.normSq a₂ : ℂ) := by
        have hh : qInner (a₂ • ψ) β = star a₂ * qInner ψ β := by
          simp only [qInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hh]; dsimp only [a₂]; rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [h1, h2, h3, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    rw [qNormSq_sub_eq, hβ, hadd_norm, hin] at hnn
    dsimp only [fidelity, a₁, a₂] at hnn ⊢
    linarith
  have hinner_decomp : qInner β γ = c * qInner β α + (s : ℂ) * qInner β ψ := by
    rw [hγ_decomp]
    simp only [qInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
  have hnorm_tri : Real.sqrt (fidelity β γ) ≤
      Real.sqrt (fidelity α γ) * Real.sqrt (fidelity α β) +
      Real.sqrt (1 - fidelity α γ) * Real.sqrt (1 - fidelity α β) := by
    have hnorm_eq : ∀ z : ℂ, Real.sqrt (Complex.normSq z) = ‖z‖ := fun z => (Complex.norm_def z).symm
    have hsym : ∀ φ₁ φ₂ : QState N, fidelity φ₁ φ₂ = fidelity φ₂ φ₁ := fun φ₁ φ₂ => by
      dsimp only [fidelity]; rw [qInner_conj φ₁ φ₂, Complex.star_def, Complex.normSq_conj]
    have htri : ‖qInner β γ‖ ≤ ‖c‖ * ‖qInner β α‖ + ‖(s : ℂ)‖ * ‖qInner β ψ‖ := by
      rw [hinner_decomp]
      exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have hs_eq : ‖(s : ℂ)‖ = Real.sqrt (1 - fidelity α γ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hspos)]
      dsimp only [s, fidelity]; rw [hr_norm]
    have hψ_le : ‖qInner β ψ‖ ≤ Real.sqrt (1 - fidelity α β) := by
      rw [← hnorm_eq, ← show fidelity β ψ = Complex.normSq (qInner β ψ) from rfl, hsym β ψ]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      Real.sqrt (fidelity β γ) = ‖qInner β γ‖ := hnorm_eq _
      _ ≤ ‖c‖ * ‖qInner β α‖ + ‖(s : ℂ)‖ * ‖qInner β ψ‖ := htri
      _ ≤ Real.sqrt (fidelity α γ) * Real.sqrt (fidelity α β) +
            Real.sqrt (1 - fidelity α γ) * Real.sqrt (1 - fidelity α β) := by
          rw [← hnorm_eq c, ← hnorm_eq (qInner β α), hs_eq]
          have h1 : Real.sqrt (Complex.normSq (qInner β α)) = Real.sqrt (fidelity α β) := by
            rw [← show fidelity β α = Complex.normSq (qInner β α) from rfl, hsym β α]
          have hc_eq : Real.sqrt (Complex.normSq c) = Real.sqrt (fidelity α γ) := rfl
          rw [h1, hc_eq]
          linarith [mul_le_mul_of_nonneg_left hψ_le (Real.sqrt_nonneg (1 - fidelity α γ))]
  have hcos_le : Real.cos (fsAngle β γ) ≤ Real.cos (fsAngle α γ - fsAngle α β) := by
    rw [Real.cos_sub, cos_fsAngle hβ hγ, cos_fsAngle hα hγ, cos_fsAngle hα hβ,
      sin_fsAngle hα hγ, sin_fsAngle hα hβ]
    exact hnorm_tri
  have hmem1 : fsAngle α γ - fsAngle α β ∈ Set.Icc 0 Real.pi := by
    have ha := fsAngle_mem_Icc α γ
    have hb := fsAngle_mem_Icc α β
    exact ⟨by linarith, by linarith [ha.2, hb.1, Real.pi_pos]⟩
  have hmem2 : fsAngle β γ ∈ Set.Icc 0 Real.pi := by
    have hc := fsAngle_mem_Icc β γ
    exact ⟨hc.1, by linarith [hc.2, Real.pi_pos]⟩
  by_contra hlt
  push Not at hlt
  have hstr := Real.strictAntiOn_cos hmem2 hmem1 (by linarith)
  linarith

/-- Concavity of `Real.cos` on `[0, π / 2]`. -/
theorem concaveOn_cos_Icc : ConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) Real.cos := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 (Real.pi / 2)) Real.continuous_cos.continuousOn
    (Real.differentiable_cos.differentiableOn) ?_ ?_
  · have hd : deriv Real.cos = fun x => -Real.sin x := funext fun _ => Real.deriv_cos
    rw [hd]
    exact (Real.differentiable_sin.neg).differentiableOn
  · intro x hx
    have hd : deriv Real.cos = fun y => -Real.sin y := funext fun _ => Real.deriv_cos
    have hd2 : deriv (deriv Real.cos) x = -Real.cos x := by
      rw [hd]
      have h : HasDerivAt (fun y => -Real.sin y) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg
      exact h.deriv
    change deriv (deriv Real.cos) x ≤ 0
    rw [hd2]
    have hxIcc : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [interior_Icc] at hx
      exact ⟨by linarith [Real.pi_pos, hx.1], le_of_lt hx.2⟩
    linarith [Real.cos_nonneg_of_mem_Icc hxIcc]

/-- **Rosenthal (`ITCS '21`, Proposition 5.4, Eq. (5)) Rank-1 Overlap Ceiling:**
For any `d ≥ 1` and any chain of `d + 1` unit states `θ 0, ..., θ d`,
`∏ j : Fin d, √(fidelity (θ j) (θ (j+1))) ≤ (cos (fsAngle (θ 0) (θ d) / d)) ^ d`. -/
theorem rosenthal21_prop54_rank1 {N d : Nat} (hd : 1 ≤ d)
    (θ : Fin (d + 1) → QState N) (hθ : ∀ j, qNormSq (θ j) = 1) :
    (∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) ≤
      (Real.cos (fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ))) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htel : fsAngle (θ 0) (θ (Fin.last d)) ≤
      ∑ j : Fin d, fsAngle (θ j.castSucc) (θ j.succ) := by
    have haux : ∀ (k : Nat) (hk : k ≤ d),
        fsAngle (θ 0) (θ ⟨k, by omega⟩) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k),
            fsAngle (θ j.castSucc) (θ j.succ) := by
      intro k
      induction k with
      | zero =>
          intro _
          have h0 : fsAngle (θ 0) (θ 0) = 0 := by
            have hf : fidelity (θ 0) (θ 0) = 1 := by
              dsimp only [fidelity]; rw [qInner_self, hθ 0]; simp
            simp [fsAngle, hf]
          have hfin : (⟨0, by omega⟩ : Fin (d + 1)) = 0 := rfl
          rw [hfin, h0]; simp
      | succ k ih =>
          intro hk
          have htri := rosenthal21_lem53_fubini_study_triangle
            (hθ 0) (hθ ⟨k, by omega⟩) (hθ ⟨k + 1, by omega⟩)
          have hsplit : Finset.univ.filter (fun j : Fin d => j.1 < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin d => j.1 < k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨k, by omega⟩ : Fin d) ∉
              Finset.univ.filter (fun j : Fin d => j.1 < k) := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hih := ih (by omega)
          have heq1 : (⟨k, by omega⟩ : Fin d).castSucc = ⟨k, by omega⟩ := rfl
          have heq2 : (⟨k, by omega⟩ : Fin d).succ = ⟨k + 1, by omega⟩ := rfl
          rw [heq1, heq2]
          linarith
    have hfull := haux d le_rfl
    have hfilt : Finset.univ.filter (fun j : Fin d => j.1 < d) = Finset.univ := by
      ext j; simp
    rw [hfilt] at hfull
    exact hfull
  have hsum_w : (∑ _j : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hd_pos)
  -- AM-GM: `(∏ a_j)^{1/d} ≤ (1/d) ∑ a_j`
  have hamgm : (∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) ^ ((d : ℝ)⁻¹) ≤
      ∑ j : Fin d, (d : ℝ)⁻¹ * Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)) := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d => (d : ℝ)⁻¹)
      (fun j : Fin d => Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)))
      (fun _ _ => inv_nonneg.mpr (le_of_lt hd_pos))
      hsum_w
      (fun _ _ => Real.sqrt_nonneg _)
    have hprod : (∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)) ^ (d : ℝ)⁻¹) =
        (∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) ^ (d : ℝ)⁻¹ :=
      Real.finsetProd_rpow _ _ (fun j _ => Real.sqrt_nonneg _) (d : ℝ)⁻¹
    rwa [hprod] at h
  -- Jensen on `Real.cos` over `[0, π / 2]`:
  have hjensen : (∑ j : Fin d, (d : ℝ)⁻¹ * Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) ≤
      Real.cos (∑ j : Fin d, (d : ℝ)⁻¹ * fsAngle (θ j.castSucc) (θ j.succ)) := by
    have hcos_eq : ∀ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)) =
        Real.cos (fsAngle (θ j.castSucc) (θ j.succ)) := fun j =>
      (cos_fsAngle (hθ j.castSucc) (hθ j.succ)).symm
    simp_rw [hcos_eq]
    have h := concaveOn_cos_Icc.le_map_sum (t := Finset.univ)
      (w := fun _ : Fin d => (d : ℝ)⁻¹)
      (p := fun j : Fin d => fsAngle (θ j.castSucc) (θ j.succ))
      (fun _ _ => inv_nonneg.mpr (le_of_lt hd_pos))
      hsum_w
      (fun j _ => fsAngle_mem_Icc (θ j.castSucc) (θ j.succ))
    simpa [smul_eq_mul] using h
  -- Antitonicity of `Real.cos` on `[0, π/2]`:
  have hanti : Real.cos (∑ j : Fin d, (d : ℝ)⁻¹ * fsAngle (θ j.castSucc) (θ j.succ)) ≤
      Real.cos (fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ)) := by
    have havg : fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ) ≤
        ∑ j : Fin d, (d : ℝ)⁻¹ * fsAngle (θ j.castSucc) (θ j.succ) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left htel (inv_nonneg.mpr (le_of_lt hd_pos))
    have hmem_l : fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ) ∈ Set.Icc 0 Real.pi := by
      have hm := fsAngle_mem_Icc (θ 0) (θ (Fin.last d))
      refine ⟨div_nonneg hm.1 (le_of_lt hd_pos), ?_⟩
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hdiv : fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ) ≤ fsAngle (θ 0) (θ (Fin.last d)) :=
        div_le_self hm.1 hd1
      linarith [hm.2, Real.pi_pos]
    have hmem_r : (∑ j : Fin d, (d : ℝ)⁻¹ * fsAngle (θ j.castSucc) (θ j.succ)) ∈
        Set.Icc 0 Real.pi := by
      refine ⟨Finset.sum_nonneg fun j _ =>
          mul_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)) (fsAngle_mem_Icc (θ j.castSucc) (θ j.succ)).1,
        ?_⟩
      calc
        ∑ j : Fin d, (d : ℝ)⁻¹ * fsAngle (θ j.castSucc) (θ j.succ)
          ≤ ∑ _j : Fin d, (d : ℝ)⁻¹ * (Real.pi / 2) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (fsAngle_mem_Icc (θ j.castSucc) (θ j.succ)).2 (inv_nonneg.mpr (le_of_lt hd_pos))
        _ = Real.pi / 2 := by simp [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos)]
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn hmem_l hmem_r havg
  have hbase : (∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) ^ ((d : ℝ)⁻¹) ≤
      Real.cos (fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ)) :=
    hamgm.trans (hjensen.trans hanti)
  have hprod_nn : 0 ≤ ∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hbase d
  have hlhs : ((∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) ^ ((d : ℝ)⁻¹)) ^ d =
      ∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ (ne_of_gt hd_pos),
      Real.rpow_one]
  rwa [hlhs] at hpow

/-- Apply a chain of `k` operators `Q 0, ..., Q (k - 1)` in sequence to state `φ`. -/
def applyChain {N d : Nat} (Q : Fin d → QOp N) (φ : QState N) :
    (k : Nat) → k ≤ d → QState N
  | 0, _ => φ
  | k + 1, hk => Q ⟨k, by omega⟩ *ᵥ applyChain Q φ k (by omega)

/-- **Rosenthal (`ITCS '21`, Proposition 5.4, `doi:10.4230/LIPIcs.ITCS.2021.32`) Orthogonal
Projection Chain Ceiling:** For all `d ≥ 1`, orthogonal projections `Q 0, ..., Q (d - 1)`, and unit
state `φ`, `√(qNormSq (Q_{d-1} ⋯ Q_0 φ)) ≤ (cos (arccos (√(qNormSq (Q_{d-1} φ))) / d)) ^ d`. -/
theorem rosenthal21_prop54_proj_chain {N d : Nat} (hd : 1 ≤ d)
    (Q : Fin d → QOp N) (hQ : ∀ j, IsOrthProj (Q j))
    (φ : QState N) (hφ : qNormSq φ = 1) :
    Real.sqrt (qNormSq (applyChain Q φ d le_rfl)) ≤
      (Real.cos (Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) / (d : ℝ))) ^ d := by
  have hcos_nn : 0 ≤ Real.cos (Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) / (d : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    have ha1 : 0 ≤ Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) := Real.arccos_nonneg _
    have ha2 : Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact ⟨by linarith [div_nonneg ha1 (by linarith : (0 : ℝ) ≤ d), Real.pi_pos],
      (div_le_self ha1 hd1).trans ha2⟩
  by_cases hzero : qNormSq (applyChain Q φ d le_rfl) = 0
  · rw [hzero, Real.sqrt_zero]; exact pow_nonneg hcos_nn d
  have hmono : ∀ (k₁ k₂ : Nat) (h1 : k₁ ≤ k₂) (h2 : k₂ ≤ d),
      qNormSq (applyChain Q φ k₂ h2) ≤ qNormSq (applyChain Q φ k₁ (le_trans h1 h2)) := by
    intro k₁ k₂ h1 h2
    induction h1 with
    | refl => exact le_rfl
    | @step m hm ih =>
        exact (isOrthProj_qNormSq_le (hQ ⟨m, by omega⟩) _).trans (ih (by omega))
  have hpos : ∀ (k : Nat) (hk : k ≤ d), 0 < qNormSq (applyChain Q φ k hk) := by
    intro k hk
    have hge : qNormSq (applyChain Q φ d le_rfl) ≤ qNormSq (applyChain Q φ k hk) :=
      hmono k d hk le_rfl
    have hgt : 0 < qNormSq (applyChain Q φ d le_rfl) :=
      lt_of_le_of_ne (qNormSq_nonneg _) (Ne.symm hzero)
    linarith
  let θ : Fin (d + 1) → QState N := fun j =>
    (((Real.sqrt (qNormSq (applyChain Q φ j.1 (by omega))))⁻¹ : ℝ) : ℂ) •
      applyChain Q φ j.1 (by omega)
  have hθ_unit : ∀ j : Fin (d + 1), qNormSq (θ j) = 1 := fun j => by
    dsimp only [θ]
    have hp := hpos j.1 (by omega)
    simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
    rw [← qNormSq, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (le_of_lt hp),
      inv_mul_cancel₀ (ne_of_gt hp)]
  have hstep_fid : ∀ j : Fin d,
      Real.sqrt (fidelity (θ j.castSucc) (θ j.succ)) =
        Real.sqrt (qNormSq (applyChain Q φ (j.1 + 1) (by omega))) /
        Real.sqrt (qNormSq (applyChain Q φ j.1 (by omega))) := fun j => by
    have hp0 := hpos j.1 (by omega)
    have hp1 := hpos (j.1 + 1) (by omega)
    let r0 := Real.sqrt (qNormSq (applyChain Q φ j.1 (by omega)))
    let r1 := Real.sqrt (qNormSq (applyChain Q φ (j.1 + 1) (by omega)))
    have hr0 : 0 < r0 := Real.sqrt_pos.mpr hp0
    have hr1 : 0 < r1 := Real.sqrt_pos.mpr hp1
    have hin : qInner (θ j.castSucc) (θ j.succ) = ((r1 / r0 : ℝ) : ℂ) := by
      have hsc : qInner (θ j.castSucc) (θ j.succ) =
          (((r0⁻¹ * r1⁻¹ : ℝ) : ℂ)) *
            qInner (applyChain Q φ j.1 (by omega)) (applyChain Q φ (j.1 + 1) (by omega)) := by
        dsimp only [θ, r0, r1]
        simp only [qInner, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
          Complex.conj_ofReal, Complex.ofReal_mul, Finset.mul_sum, Fin.val_castSucc, Fin.val_succ]
        exact Finset.sum_congr rfl fun x _ => by ring
      have hq : qInner (applyChain Q φ j.1 (by omega)) (applyChain Q φ (j.1 + 1) (by omega)) =
          ((r1 ^ 2 : ℝ) : ℂ) := by
        change qInner (applyChain Q φ j.1 (by omega)) (Q j *ᵥ applyChain Q φ j.1 (by omega)) = _
        rw [isOrthProj_qInner_self (hQ j)]
        dsimp only [r1]
        rw [Real.sq_sqrt (le_of_lt hp1)]
        rfl
      rw [hsc, hq, ← Complex.ofReal_mul]
      congr 1
      field_simp [ne_of_gt hr0, ne_of_gt hr1]
    dsimp only [fidelity]
    rw [hin, Complex.normSq_ofReal, ← sq, Real.sqrt_sq (div_nonneg (le_of_lt hr1) (le_of_lt hr0))]
  have htel_prod : (∏ j : Fin d, Real.sqrt (fidelity (θ j.castSucc) (θ j.succ))) =
      Real.sqrt (qNormSq (applyChain Q φ d le_rfl)) := by
    simp_rw [hstep_fid]
    have haux : ∀ (k : Nat) (hk : k ≤ d),
        (∏ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k),
          Real.sqrt (qNormSq (applyChain Q φ (j.1 + 1) (by omega))) /
          Real.sqrt (qNormSq (applyChain Q φ j.1 (by omega)))) =
        Real.sqrt (qNormSq (applyChain Q φ k hk)) := by
      intro k
      induction k with
      | zero => intro _; simp [applyChain, hφ]
      | succ k ih =>
          intro hk
          have hsplit : Finset.univ.filter (fun j : Fin d => j.1 < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin d => j.1 < k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨k, by omega⟩ : Fin d) ∉
              Finset.univ.filter (fun j : Fin d => j.1 < k) := by simp
          rw [hsplit, Finset.prod_insert hnot, ih (by omega)]
          have hne : Real.sqrt (qNormSq (applyChain Q φ k (by omega))) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (hpos k (by omega)))
          exact div_mul_cancel₀ _ hne
    have hfull := haux d le_rfl
    have hfilt : Finset.univ.filter (fun j : Fin d => j.1 < d) = Finset.univ := by
      ext j; simp
    rwa [hfilt] at hfull
  have hrank1 := rosenthal21_prop54_rank1 hd θ hθ_unit
  rw [htel_prod] at hrank1
  -- Show `√(fidelity (θ 0) (θ (Fin.last d))) ≤ √(qNormSq (Q_{d-1} φ))`:
  have hlast_fix : Q ⟨d - 1, by omega⟩ *ᵥ θ (Fin.last d) = θ (Fin.last d) := by
    dsimp only [θ]
    rw [Matrix.mulVec_smul]
    congr 1
    have hch : applyChain Q φ d le_rfl =
        Q ⟨d - 1, by omega⟩ *ᵥ applyChain Q φ (d - 1) (by omega) := by
      cases d with
      | zero => omega
      | succ m => rfl
    change Q ⟨d - 1, by omega⟩ *ᵥ applyChain Q φ d le_rfl = applyChain Q φ d le_rfl
    rw [hch, Matrix.mulVec_mulVec, (hQ ⟨d - 1, by omega⟩).2]
  have hθ0 : θ 0 = φ := by simp [θ, applyChain, hφ]
  have hfid_le : fidelity (θ 0) (θ (Fin.last d)) ≤ qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ) := by
    rw [hθ0]
    dsimp only [fidelity]
    have hin : qInner φ (θ (Fin.last d)) = qInner (Q ⟨d - 1, by omega⟩ *ᵥ φ) (θ (Fin.last d)) := by
      calc
        qInner φ (θ (Fin.last d))
          = qInner φ (Q ⟨d - 1, by omega⟩ *ᵥ θ (Fin.last d)) := by rw [hlast_fix]
        _ = qInner ((Q ⟨d - 1, by omega⟩)ᴴ *ᵥ φ) (θ (Fin.last d)) := qInner_mulVec _ _ _
        _ = qInner (Q ⟨d - 1, by omega⟩ *ᵥ φ) (θ (Fin.last d)) := by rw [(hQ _).1]
    rw [hin]
    have hcs := normSq_qInner_le (Q ⟨d - 1, by omega⟩ *ᵥ φ) (θ (Fin.last d))
    rw [hθ_unit (Fin.last d), mul_one] at hcs
    exact hcs
  have hang_ge : Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) ≤
      fsAngle (θ 0) (θ (Fin.last d)) :=
    Real.arccos_le_arccos (Real.sqrt_le_sqrt hfid_le)
  have hhd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_le : Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) / (d : ℝ) ≤
      fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ) :=
    div_le_div_of_nonneg_right hang_ge (le_of_lt hhd)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmem_l : Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) / (d : ℝ) ∈
      Set.Icc 0 Real.pi :=
    ⟨div_nonneg (Real.arccos_nonneg _) (le_of_lt hhd),
     ((div_le_self (Real.arccos_nonneg _) hd1).trans
       (Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _))).trans (by linarith [Real.pi_pos])⟩
  have hmem_r : fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg (fsAngle_mem_Icc (θ 0) (θ (Fin.last d))).1 (le_of_lt hhd),
     ((div_le_self (fsAngle_mem_Icc (θ 0) (θ (Fin.last d))).1 hd1).trans
       (fsAngle_mem_Icc (θ 0) (θ (Fin.last d))).2).trans (by linarith [Real.pi_pos])⟩
  have hcos_mono : Real.cos (fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ)) ≤
      Real.cos (Real.arccos (Real.sqrt (qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ))) / (d : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn hmem_l hmem_r hdiv_le
  have hcos_nn_l : 0 ≤ Real.cos (fsAngle (θ 0) (θ (Fin.last d)) / (d : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hmem_r.1, Real.pi_pos],
      (div_le_self (fsAngle_mem_Icc (θ 0) (θ (Fin.last d))).1 hd1).trans
        (fsAngle_mem_Icc (θ 0) (θ (Fin.last d))).2⟩
  exact hrank1.trans (pow_le_pow_left₀ hcos_nn_l hcos_mono d)

/-- Elementary sine bound `sin x ≤ x` for all `x ≥ 0`. -/
theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ => ?_
    have hfun : (fun s : ℝ => s - Real.sin s) = id - Real.sin := rfl
    have hd : HasDerivAt (id - Real.sin) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    rw [hfun, hd.deriv]
    linarith [Real.cos_le_one t]
  have h0 := hmono (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) hx hx
  simp at h0
  linarith

/-- Elementary Gaussian upper bound `cos x ≤ exp(-x² / 2)` for all `x ∈ [0, π / 2]`. -/
theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2) / 2) := by
  have haux : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 2), y * Real.cos y ≤ Real.sin y := by
    have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        (by fun_prop) (by fun_prop) fun t ht => ?_
      have hfun : (fun s : ℝ => Real.sin s - s * Real.cos s) = Real.sin - id * Real.cos := rfl
      have hd : HasDerivAt (Real.sin - id * Real.cos) (t * Real.sin t) t := by
        have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
        convert h using 1; simp
      rw [hfun, hd.deriv]
      rw [interior_Icc] at ht
      exact mul_nonneg (le_of_lt ht.1)
        (Real.sin_nonneg_of_mem_Icc ⟨le_of_lt ht.1, by linarith [ht.2, Real.pi_pos]⟩)
    intro y hy
    have h0 := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ hy hy.1
    simp at h0
    linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.exp (t ^ 2 / 2) * Real.cos t)
      (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (by fun_prop) (by fun_prop) fun t ht => ?_
    have hfun : (fun s : ℝ => Real.exp (s ^ 2 / 2) * Real.cos s) =
        (Real.exp ∘ fun s : ℝ => s ^ 2 / 2) * Real.cos := rfl
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1; ring
    have hexp := (Real.hasDerivAt_exp (t ^ 2 / 2)).comp t hsq
    have hd : HasDerivAt ((Real.exp ∘ fun s : ℝ => s ^ 2 / 2) * Real.cos)
        (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
      convert hexp.mul (Real.hasDerivAt_cos t) using 1
      simp only [Function.comp_apply]; ring
    rw [hfun, hd.deriv]
    rw [interior_Icc] at ht
    have hsub := haux t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hle := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [sq, mul_zero, zero_div, Real.exp_zero, Real.cos_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(x ^ 2) / 2)))
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have h0 : -(x ^ 2) / 2 + x * x / 2 = 0 := by ring
  rw [h0, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- **Rosenthal (`ITCS '21`, Corollary 5.1, `doi:10.4230/LIPIcs.ITCS.2021.32`) Exponential Projection
Chain Decay:** For all `d ≥ 1`, orthogonal projections `Q 0, ..., Q (d - 1)`, and unit state `φ`,
`√(qNormSq (Q_{d-1} ⋯ Q_0 φ)) ≤ exp(- ‖(1 - Q_{d-1}) φ‖² / (2 d))`. -/
theorem rosenthal21_cor51_proj_chain_exp_bound {N d : Nat} (hd : 1 ≤ d)
    (Q : Fin d → QOp N) (hQ : ∀ j, IsOrthProj (Q j))
    (φ : QState N) (hφ : qNormSq φ = 1) :
    Real.sqrt (qNormSq (applyChain Q φ d le_rfl)) ≤
      Real.exp (-qNormSq ((1 - Q ⟨d - 1, by omega⟩) *ᵥ φ) / (2 * (d : ℝ))) := by
  have hprop := rosenthal21_prop54_proj_chain hd Q hQ φ hφ
  let q := qNormSq (Q ⟨d - 1, by omega⟩ *ᵥ φ)
  let r := qNormSq ((1 - Q ⟨d - 1, by omega⟩) *ᵥ φ)
  have hpyth : q + r = 1 := by
    have h := isOrthProj_pythagoras (hQ ⟨d - 1, by omega⟩) φ
    linarith
  have hq_nn : 0 ≤ q := qNormSq_nonneg _
  have hr_nn : 0 ≤ r := qNormSq_nonneg _
  have hq_le1 : q ≤ 1 := by linarith
  let α := Real.arccos (Real.sqrt q)
  have hα_ge : Real.sqrt r ≤ α := by
    have hsin : Real.sin α = Real.sqrt r := by
      dsimp only [α]
      rw [Real.sin_arccos, Real.sq_sqrt hq_nn]
      congr 1; linarith
    rw [← hsin]
    exact sin_le_self_of_nonneg (Real.arccos_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα_le : α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
  have hα_div_le : α / (d : ℝ) ≤ Real.pi / 2 := (div_le_self (Real.arccos_nonneg _) hd1).trans hα_le
  have hcos_exp := cos_le_exp_neg_sq_div_two (div_nonneg (Real.arccos_nonneg _) (le_of_lt hd_pos))
    hα_div_le
  have hpow : (Real.cos (α / (d : ℝ))) ^ d ≤ Real.exp (-r / (2 * (d : ℝ))) := by
    have hnn : 0 ≤ α / (d : ℝ) := div_nonneg (Real.arccos_nonneg _) (le_of_lt hd_pos)
    have h1 : (Real.cos (α / (d : ℝ))) ^ d ≤ (Real.exp (-((α / (d : ℝ)) ^ 2) / 2)) ^ d :=
      pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_div_le⟩) hcos_exp d
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hsq : r ≤ α ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg r) hα_ge
      rwa [Real.mul_self_sqrt hr_nn, ← sq] at h
    have heq : (d : ℝ) * (-((α / (d : ℝ)) ^ 2) / 2) = -(α ^ 2) / (2 * (d : ℝ)) := by
      field_simp [ne_of_gt hd_pos]
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact hprop.trans hpow

/-- Explicit arithmetic constant certifying `3^{1/5} < exp(1/4)` (`c = 1 / 5`, gap `> 1 / 40`)
for Rosenthal (`ITCS '21`) `Theorem 5.2` / `Theorem 1.5`. -/
theorem rosenthal21_const_exp_bound :
    (3 : ℝ) ^ (1 / 5 : ℝ) < Real.exp (1 / 4 : ℝ) ∧
    (1 / 40 : ℝ) < 1 / 4 - Real.log 3 / 5 := by
  have he1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hlog2 : (9 : ℝ) * Real.log 3 < 10 := by
    have h1 : (19683 : ℝ) < (65 / 24 : ℝ) ^ 10 := by norm_num
    have h2 : (65 / 24 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) he1 10
    have h3 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.log (19683 : ℝ) < 10 := by
      rw [← Real.log_exp 10]; exact Real.log_lt_log (by norm_num) (by linarith)
    have h19 : (19683 : ℝ) = (3 : ℝ) ^ (9 : Nat) := by norm_num
    rw [h19, Real.log_pow] at h4
    simpa using h4
  refine ⟨?_, by linarith⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- **Rosenthal (`ITCS '21`, Theorem 5.2) Tensor-Factor Projection Expansion Bound:**
Given `n` independent tensor subsystems (`Q_j` orthogonal projection on subsystem `j`, unit input
`φ_j`), a depth-`d` `R^⊗`-style expansion into `3^s` tensor-product orthogonal-projection chains
satisfies `‖(⨂_j Q_j) C |φ⟩‖ ≤ 3^s · exp(- (∑_j ‖(1 - Q_j) |φ_j⟩‖²) / (2 (d + 1)))`.
When `s ≤ n / (5 (d + 1))` and `∑_j ‖(1 - Q_j) |φ_j⟩‖² ≥ n / 2`, the overlap is at most
`exp(- n / (40 (d + 1)))`. -/
theorem rosenthal21_thm52_tensor_decay {n d s : Nat}
    (subLoss : Fin n → ℝ)
    (hs : (s : ℝ) ≤ (n : ℝ) / (5 * ((d : ℝ) + 1)))
    (hsum : (n : ℝ) / 2 ≤ ∑ j : Fin n, subLoss j) :
    (3 : ℝ) ^ s * (∏ j : Fin n, Real.exp (-subLoss j / (2 * ((d : ℝ) + 1)))) ≤
      Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hprod : (∏ j : Fin n, Real.exp (-subLoss j / (2 * ((d : ℝ) + 1)))) =
      Real.exp (-(∑ j : Fin n, subLoss j) / (2 * ((d : ℝ) + 1))) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hprod]
  have h3pow : (3 : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
  rw [h3pow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hgap := rosenthal21_const_exp_bound.2
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : (s : ℝ) * Real.log 3 ≤ (n : ℝ) / (5 * ((d : ℝ) + 1)) * Real.log 3 :=
    mul_le_mul_of_nonneg_right hs hlog3_nn
  have h2 : -(∑ j : Fin n, subLoss j) / (2 * ((d : ℝ) + 1)) ≤
      -((n : ℝ) / 2) / (2 * ((d : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcomb : (n : ℝ) / (5 * ((d : ℝ) + 1)) * Real.log 3 +
      -((n : ℝ) / 2) / (2 * ((d : ℝ) + 1)) =
      -((1 / 4 - Real.log 3 / 5) * ((n : ℝ) / ((d : ℝ) + 1))) := by
    field_simp [ne_of_gt hd_pos]; ring
  have h3 : -((1 / 4 - Real.log 3 / 5) * ((n : ℝ) / ((d : ℝ) + 1))) ≤
      -(n : ℝ) / (40 * ((d : ℝ) + 1)) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) / ((d : ℝ) + 1) := div_nonneg (Nat.cast_nonneg n) (le_of_lt hd_pos)
    have hm : (1 / 40 : ℝ) * ((n : ℝ) / ((d : ℝ) + 1)) ≤
        (1 / 4 - Real.log 3 / 5) * ((n : ℝ) / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (le_of_lt hgap) hn_nn
    have hrhs : (1 / 40 : ℝ) * ((n : ℝ) / ((d : ℝ) + 1)) = (n : ℝ) / (40 * ((d : ℝ) + 1)) := by
      field_simp [ne_of_gt hd_pos]
    rw [neg_div]
    linarith
  linarith

/-- **Rosenthal (`ITCS '21`, Theorem 1.5 & Theorem 5.2) Dual-Branch `1 / 2 + exp(-Ω(n / (d + 1)))`
Fidelity Ceiling:** If a state `|ψ⟩` splits its weight `1 / 2` + `1 / 2` across complementary tensor
projections `Q_0 = ⨂ Q_j` and `Q_1 = ⨂ (I - Q_j)` (e.g., any `n`-nekomata state) and the input
product state satisfies `loss0 j + loss1 j = 1` on each wire `j ∈ Fin n`, then for any circuit
expansion with `s ≤ n / (5 (d + 1))`, the overlap with `|ψ⟩` is bounded by
`1 / √2 + exp(-n / (40 (d + 1))) / √2` (fidelity `≤ 1 / 2 + 2 * exp(-n / (40 (d + 1)))`). -/
theorem rosenthal21_thm15_fidelity_ceiling {n d s : Nat}
    (loss0 loss1 : Fin n → ℝ)
    (hpart : ∀ j, loss0 j + loss1 j = 1)
    (hs : (s : ℝ) ≤ (n : ℝ) / (5 * ((d : ℝ) + 1)))
    {amp0 amp1 : ℝ} (hamp0_nn : 0 ≤ amp0) (hamp1_nn : 0 ≤ amp1)
    (hamp0_le1 : amp0 ≤ 1) (hamp1_le1 : amp1 ≤ 1)
    (hb0 : amp0 ≤ (3 : ℝ) ^ s * ∏ j : Fin n, Real.exp (-loss0 j / (2 * ((d : ℝ) + 1))))
    (hb1 : amp1 ≤ (3 : ℝ) ^ s * ∏ j : Fin n, Real.exp (-loss1 j / (2 * ((d : ℝ) + 1)))) :
    ((amp0 + amp1) / Real.sqrt 2) ^ 2 ≤
      1 / 2 + 2 * Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) := by
  have hsum : (∑ j : Fin n, loss0 j) + (∑ j : Fin n, loss1 j) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [hpart]
  have hmin : min amp0 amp1 ≤ Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) := by
    by_cases h0 : (n : ℝ) / 2 ≤ ∑ j : Fin n, loss0 j
    · exact (min_le_left amp0 amp1).trans
        (hb0.trans (rosenthal21_thm52_tensor_decay loss0 hs h0))
    · have h1 : (n : ℝ) / 2 ≤ ∑ j : Fin n, loss1 j := by linarith
      exact (min_le_right amp0 amp1).trans
        (hb1.trans (rosenthal21_thm52_tensor_decay loss1 hs h1))
  have hmax : max amp0 amp1 ≤ 1 := max_le hamp0_le1 hamp1_le1
  have hsum_le : amp0 + amp1 ≤ 1 + Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) := by
    have heq : amp0 + amp1 = min amp0 amp1 + max amp0 amp1 := (min_add_max amp0 amp1).symm
    linarith
  have he_le1 : Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
      (by positivity))
  have he_nn : 0 ≤ Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) := le_of_lt (Real.exp_pos _)
  have hsq : (amp0 + amp1) ^ 2 ≤ 1 + 4 * Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1))) := by
    have h1 : (amp0 + amp1) ^ 2 ≤ (1 + Real.exp (-(n : ℝ) / (40 * ((d : ℝ) + 1)))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum_le 2
    nlinarith
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- **Rosenthal (`ITCS '21`, Corollary 1.6) Arbitrary-Depth `Ω(√n)` Multi-Qubit Gate Bound:**
If a depth-`d` `QAC` circuit has no empty layers (`d ≤ s`) and beats the `Ω(n / (d + 1))`
threshold (`n / (5 * (d + 1)) < s`), then `n < 5 * s * (s + 1)`, i.e., `s = Ω(√n)`. -/
theorem rosenthal21_cor16_arbitrary_depth_sqrt_lb {n d s : Nat}
    (hnonempty : d ≤ s) (hbeat : (n : ℝ) / (5 * ((d : ℝ) + 1)) < (s : ℝ)) :
    (n : ℝ) < 5 * (s : ℝ) * ((s : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < 5 * ((d : ℝ) + 1) := by positivity
  have hmul : (n : ℝ) < (s : ℝ) * (5 * ((d : ℝ) + 1)) := (div_lt_iff₀ hd_pos).mp hbeat
  have hds : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnonempty
  nlinarith


/-! ## Section 3: Rosenthal (`ITCS '21`) Non-Clean Arbitrary-Ancilla Depth-2 Impossibility -/

/-- Rank-1 local projector `|θ_S⟩⟨θ_S| ⊗ I_{Sᶜ}` associated with a mono-product reflection. -/
def genProjGate (N : Nat) (S : Finset (Fin N)) (θ : Fin N → Bool → ℂ) : QOp N :=
  fun x y =>
    if ∀ i, i ∉ S → x i = y i then
      (∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (y i)))
    else 0

/-- **Rosenthal (`ITCS '21`, Lemma 5.5) Single-Qubit Control–Reflection Splitting:**
For any wire `h₀ ∈ S`, `genReflGate N S θ = (1 - P_{h₀}) + P_{h₀} * genReflGate N (S.erase h₀) θ`
where `P_{h₀} = genProjGate N {h₀} θ`, so measuring qubit `h₀` in the `|θ_{h₀}⟩` basis commutes with
`R_θ` and triggers `R_{θ|_{S \ {h₀}}}` iff the outcome is `|θ_{h₀}⟩`. -/
theorem rosenthal21_lem55_refl_measure_split {N : Nat} (S : Finset (Fin N))
    (θ : Fin N → Bool → ℂ) {h₀ : Fin N} (hh₀ : h₀ ∈ S) :
    genReflGate N S θ =
      (1 - genProjGate N {h₀} θ) +
        genProjGate N {h₀} θ * genReflGate N (S.erase h₀) θ := by
  have hS : genReflGate N S θ = 1 - (2 : ℂ) • genProjGate N S θ := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, genReflGate,
      genProjGate]
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · simp only [hxy, ↓reduceIte]; split_ifs <;> ring
  have hE : genReflGate N (S.erase h₀) θ = 1 - (2 : ℂ) • genProjGate N (S.erase h₀) θ := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, genReflGate,
      genProjGate]
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · simp only [hxy, ↓reduceIte]; split_ifs <;> ring
  have hprod : genProjGate N {h₀} θ * genProjGate N (S.erase h₀) θ = genProjGate N S θ := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp only [genProjGate]
    let z₀ : Fin N → Bool := Function.update x h₀ (y h₀)
    have hterm : ∀ z : Fin N → Bool,
        (if ∀ i, i ∉ ({h₀} : Finset (Fin N)) → x i = z i then
            (∏ i ∈ ({h₀} : Finset (Fin N)), θ i (x i)) *
              (∏ i ∈ ({h₀} : Finset (Fin N)), star (θ i (z i)))
          else 0) *
        (if ∀ i, i ∉ S.erase h₀ → z i = y i then
            (∏ i ∈ S.erase h₀, θ i (z i)) * (∏ i ∈ S.erase h₀, star (θ i (y i)))
          else 0) =
        if z = z₀ then
          if ∀ i, i ∉ S → x i = y i then
            (∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (y i)))
          else 0
        else 0 := by
      intro z
      by_cases hz : z = z₀
      · subst hz
        have h1 : ∀ i, i ∉ ({h₀} : Finset (Fin N)) → x i = z₀ i := fun i hi => by
          have hne : i ≠ h₀ := by simpa using hi
          simp [z₀, Function.update_of_ne hne]
        have h2iff : (∀ i, i ∉ S.erase h₀ → z₀ i = y i) ↔ ∀ i, i ∉ S → x i = y i := by
          constructor
          · intro h i hi
            have hne : i ≠ h₀ := fun heq => hi (heq ▸ hh₀)
            have hi' : i ∉ S.erase h₀ := fun hm => hi (Finset.mem_erase.mp hm).2
            have he := h i hi'
            simpa [z₀, Function.update_of_ne hne] using he
          · intro h i hi
            by_cases hih : i = h₀
            · subst hih; simp [z₀]
            · have hiS : i ∉ S := fun hm => hi (Finset.mem_erase.mpr ⟨hih, hm⟩)
              simpa [z₀, Function.update_of_ne hih] using h i hiS
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd rfl h]
        by_cases hout : ∀ i, i ∉ S → x i = y i
        · rw [ite_eq_left_iff.mpr fun h => absurd (h2iff.mpr hout) h,
            ite_eq_left_iff.mpr fun h => absurd hout h]
          have hp1 : (∏ i ∈ S.erase h₀, θ i (z₀ i)) = ∏ i ∈ S.erase h₀, θ i (x i) :=
            Finset.prod_congr rfl fun i hi => by
              simp [z₀, Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hp1, Finset.prod_singleton, Finset.prod_singleton]
          simp only [z₀, Function.update_self]
          rw [← Finset.mul_prod_erase S (fun i => θ i (x i)) hh₀,
            ← Finset.mul_prod_erase S (fun i => star (θ i (y i))) hh₀]
          ring
        · rw [ite_eq_right_iff.mpr fun h => absurd (h2iff.mp h) hout,
            ite_eq_right_iff.mpr fun h => absurd h hout, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hz]
        by_cases h1 : ∀ i, i ∉ ({h₀} : Finset (Fin N)) → x i = z i
        · have h2 : ¬ ∀ i, i ∉ S.erase h₀ → z i = y i := by
            intro h
            apply hz
            funext i
            by_cases hih : i = h₀
            · rw [hih]
              have hnot : h₀ ∉ S.erase h₀ := Finset.notMem_erase h₀ S
              simpa [z₀] using h h₀ hnot
            · have hnot : i ∉ ({h₀} : Finset (Fin N)) := by simpa using hih
              simpa [z₀, Function.update_of_ne hih] using (h1 i hnot).symm
          rw [ite_eq_right_iff.mpr fun h' => absurd h' h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hS, hE, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hprod]
  ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem log_mean_bounds {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    u < (v - u) / Real.log (v / u) ∧ (v - u) / Real.log (v / u) < v := by
  have hv : 0 < v := lt_trans hu huv
  have hratio_gt1 : 1 < v / u := (one_lt_div hu).mpr huv
  have hlog_pos : 0 < Real.log (v / u) := Real.log_pos hratio_gt1
  have h1 : Real.log (v / u) < v / u - 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hv hu) (ne_of_gt hratio_gt1)
    exact hlt
  have h2 : Real.log (u / v) < u / v - 1 := by
    have hne : u / v ≠ 1 := ne_of_lt ((div_lt_one hv).mpr huv)
    exact Real.log_lt_sub_one_of_pos (div_pos hu hv) hne
  have hlog_inv : Real.log (u / v) = -Real.log (v / u) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_inv] at h2
  refine ⟨(lt_div_iff₀ hlog_pos).mpr ?_, (div_lt_iff₀ hlog_pos).mpr ?_⟩
  · have hm := mul_lt_mul_of_pos_left h1 hu
    have hr : u * (v / u - 1) = v - u := by field_simp [ne_of_gt hu]
    linarith
  · have hm := mul_lt_mul_of_pos_left h2 hv
    have hr : v * (u / v - 1) = u - v := by field_simp [ne_of_gt hv]
    linarith

private noncomputable def stepSum (tail : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => (v - u) * tail v + stepSum tail (v :: rest)

private noncomputable def stepInd (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => (if v ≤ x then v - u else 0) + stepInd x (v :: rest)

/-- **Rosenthal (`ITCS '21`, Lemma 5.7) Strengthened Finite Markov Threshold Lemma:**
For any `0 < δ ≤ 1`, `0 < a`, and nonnegative finite sample `X : Fin m → ℝ` (`1 ≤ m`) with
mean `μ = (∑ i, X i) / m`, there exists `t ∈ [a, a * exp(δ⁻¹ - 1)]` such that
`P(X ≥ t) ≤ δ * μ / t`. -/
theorem rosenthal21_lem57_finite_markov {m : Nat} (hm : 1 ≤ m)
    {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 < a)
    (X : Fin m → ℝ) (hX : ∀ i, 0 ≤ X i) :
    ∃ t ∈ Set.Icc a (a * Real.exp (δ⁻¹ - 1)),
      (((Finset.univ.filter (fun i : Fin m => t ≤ X i)).card : ℝ) / (m : ℝ)) ≤
        δ * ((∑ i : Fin m, X i) / (m : ℝ)) / t := by
  let b : ℝ := a * Real.exp (δ⁻¹ - 1)
  have hab : a ≤ b := by
    have hge : 1 ≤ Real.exp (δ⁻¹ - 1) := by
      rw [Real.one_le_exp_iff]
      have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
      linarith
    dsimp only [b]
    nlinarith
  let μ : ℝ := (∑ i : Fin m, X i) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let tail : ℝ → ℝ := fun t => ((Finset.univ.filter (fun i : Fin m => t ≤ X i)).card : ℝ) / (m : ℝ)
  by_contra hall
  push Not at hall
  by_cases heq : a = b
  · have hδ_eq : δ = 1 := by
      have hexp1 : Real.exp (δ⁻¹ - 1) = 1 := by
        dsimp only [b] at heq
        exact mul_left_cancel₀ (ne_of_gt ha) (by linarith)
      have h0 : δ⁻¹ - 1 = 0 := by rw [← Real.log_exp (δ⁻¹ - 1), hexp1, Real.log_one]
      have hinv : δ⁻¹ = 1 := by linarith
      simpa using congrArg Inv.inv hinv
    have ha_gt := hall a ⟨le_rfl, hab⟩
    rw [hδ_eq, one_mul] at ha_gt
    have hmarkov : a * ((Finset.univ.filter (fun i : Fin m => a ≤ X i)).card : ℝ) ≤
        ∑ i : Fin m, X i := by
      calc
        a * ((Finset.univ.filter (fun i : Fin m => a ≤ X i)).card : ℝ)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => a ≤ X i), a := by simp [mul_comm]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => a ≤ X i), X i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin m, X i := Finset.sum_le_univ_sum_of_nonneg hX
    have hdiv : a * (((Finset.univ.filter (fun i : Fin m => a ≤ X i)).card : ℝ) / (m : ℝ)) ≤
        (∑ i : Fin m, X i) / (m : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hmarkov (le_of_lt hm_pos)
    have hlt := (div_lt_iff₀ ha).mp ha_gt
    linarith
  -- Strictly positive interval `a < b`: discretize `[a, b]` at all values of `X` inside `(a, b)`.
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  let pts : Finset ℝ := insert a (insert b ((Finset.univ.image X).filter fun x => a < x ∧ x < b))
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_nodup : L.Nodup := pts.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
  have hL_strict : L.Pairwise (· < ·) :=
    (hL_sorted.and hL_nodup).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x => pts.mem_sort (· ≤ ·)
  have ha_mem : a ∈ L := (hL_mem a).mpr (Finset.mem_insert_self a _)
  have hb_mem : b ∈ L := (hL_mem b).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
  have hL_in_Icc : ∀ x ∈ L, x ∈ Set.Icc a b := fun x hx => by
    have hp := (hL_mem x).mp hx
    simp only [pts, Finset.mem_insert, Finset.mem_filter, Finset.mem_image] at hp
    rcases hp with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ⟨le_of_lt h1, le_of_lt h2⟩
  -- Telescoping lower bound along adjacent steps of `L`:
  have hstep_avg : ∀ xs : List ℝ, stepSum tail xs = (∑ i : Fin m, stepInd (X i) xs) / (m : ℝ) := by
    intro xs
    induction xs with
    | nil => simp [stepSum, stepInd]
    | cons u rest ih =>
        cases rest with
        | nil => simp [stepSum, stepInd]
        | cons v rest' =>
            simp only [stepSum, stepInd, Finset.sum_add_distrib, add_div]
            rw [ih]
            congr 1
            dsimp only [tail]
            have hcard : (∑ i : Fin m, if v ≤ X i then v - u else 0) =
                (v - u) * ((Finset.univ.filter (fun i : Fin m => v ≤ X i)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hcard, mul_div_assoc]
  have hstep_log : ∀ (xs : List ℝ), xs.Pairwise (· < ·) →
      (∀ x ∈ xs, x ∈ Set.Icc a b) →
      (∀ u v : ℝ, (u, v) ∈ xs.zip xs.tail → ∀ i : Fin m, ¬ (u < X i ∧ X i < v)) →
      ∀ (h0 : xs ≠ []),
        δ * μ * (Real.log (xs.getLast h0) - Real.log (xs.head h0)) ≤ stepSum tail xs := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h0; exact absurd rfl h0
    | cons u rest ih =>
        cases rest with
        | nil => intro _ _ _ _; simp [stepSum]
        | cons v rest' =>
            intro hpw hin hgap _
            have huv : u < v := (List.pairwise_cons.mp hpw).1 v List.mem_cons_self
            have hu_pos : 0 < u := lt_of_lt_of_le ha (hin u List.mem_cons_self).1
            have hv_pos : 0 < v := lt_trans hu_pos huv
            let tMid : ℝ := (v - u) / Real.log (v / u)
            have hlm := log_mean_bounds hu_pos huv
            have htMid_mem : tMid ∈ Set.Icc a b :=
              ⟨le_trans (hin u List.mem_cons_self).1 (le_of_lt hlm.1),
               le_trans (le_of_lt hlm.2) (hin v (List.mem_cons_of_mem u List.mem_cons_self)).2⟩
            have hno_mid : ∀ i : Fin m, tMid ≤ X i ↔ v ≤ X i := fun i => by
              constructor
              · intro hle
                by_contra hlt
                push Not at hlt
                exact hgap u v List.mem_cons_self i ⟨lt_of_lt_of_le hlm.1 hle, hlt⟩
              · intro hle; exact le_trans (le_of_lt hlm.2) hle
            have htail_eq : tail tMid = tail v := by
              dsimp only [tail]
              have hfilt : Finset.univ.filter (fun i : Fin m => tMid ≤ X i) =
                  Finset.univ.filter (fun i : Fin m => v ≤ X i) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hno_mid i]
              rw [hfilt]
            have hgt : δ * μ / tMid < tail tMid := hall tMid htMid_mem
            rw [htail_eq] at hgt
            have hlog_pos : 0 < Real.log (v / u) := Real.log_pos ((one_lt_div hu_pos).mpr huv)
            have hstep1 : δ * μ * (Real.log v - Real.log u) ≤ (v - u) * tail v := by
              have hdiv_eq : δ * μ / tMid = δ * μ * Real.log (v / u) / (v - u) := by
                dsimp only [tMid]
                rw [div_div_eq_mul_div]
              rw [hdiv_eq, div_lt_iff₀ (by linarith : 0 < v - u)] at hgt
              rw [Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)] at hgt
              linarith
            have hih := ih (List.pairwise_cons.mp hpw).2
              (fun x hx => hin x (List.mem_cons_of_mem u hx))
              (fun x y hxy => hgap x y (List.mem_cons_of_mem _ hxy))
              (List.cons_ne_nil v rest')
            simp only [stepSum, List.head_cons, List.getLast_cons (List.cons_ne_nil v rest')] at hih ⊢
            linarith
  have hstepInd_le : ∀ (x : ℝ) (xs : List ℝ), xs.Pairwise (· < ·) →
      ∀ (h0 : xs ≠ []), (if xs.head h0 ≤ x then xs.head h0 else 0) + stepInd x xs ≤ max x 0 := by
    intro x xs
    induction xs with
    | nil => intro _ h0; exact absurd rfl h0
    | cons u rest ih =>
        cases rest with
        | nil =>
            intro _ _
            simp only [List.head_cons, stepInd, add_zero]
            by_cases h : u ≤ x
            · simp only [h, ↓reduceIte]; exact le_trans h (le_max_left x 0)
            · simp only [h, ↓reduceIte]; exact le_max_right x 0
        | cons v rest' =>
            intro hpw _
            have hih := ih (List.pairwise_cons.mp hpw).2 (List.cons_ne_nil v rest')
            simp only [List.head_cons, stepInd] at hih ⊢
            have huv : u < v := (List.pairwise_cons.mp hpw).1 v List.mem_cons_self
            by_cases hvx : v ≤ x
            · have hux : u ≤ x := le_trans (le_of_lt huv) hvx
              simp only [hux, hvx, ↓reduceIte] at hih ⊢
              linarith
            · by_cases hux : u ≤ x
              · simp only [hux, hvx, ↓reduceIte, zero_add] at hih ⊢
                have hzero : stepInd x (v :: rest') = 0 := by
                  have haux : ∀ (ys : List ℝ), ys.Pairwise (· < ·) → (∀ y ∈ ys, x < y) →
                      stepInd x ys = 0 := by
                    intro ys
                    induction ys with
                    | nil => intro _ _; rfl
                    | cons y₁ ys' ihy =>
                        cases ys' with
                        | nil => intro _ _; rfl
                        | cons y₂ ys'' =>
                            intro hpwy hgt
                            have hy2 : x < y₂ := hgt y₂ (List.mem_cons_of_mem y₁ List.mem_cons_self)
                            have hnot : ¬ y₂ ≤ x := not_le.mpr hy2
                            simp only [stepInd, hnot, ↓reduceIte, zero_add]
                            exact ihy (List.pairwise_cons.mp hpwy).2 fun y hy =>
                              hgt y (List.mem_cons_of_mem y₁ hy)
                  refine haux (v :: rest') (List.pairwise_cons.mp hpw).2 fun y hy => ?_
                  rcases List.mem_cons.mp hy with rfl | hmem
                  · exact lt_of_not_ge hvx
                  · exact lt_trans (lt_of_not_ge hvx) ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 y hmem)
                rw [hzero, add_zero]
                exact le_trans hux (le_max_left x 0)
              · simp only [hux, hvx, ↓reduceIte, zero_add] at hih ⊢
                exact hih
  have hL_ne : L ≠ [] := List.ne_nil_of_mem ha_mem
  have hL_head : L.head hL_ne = a := by
    have hmem := List.head_mem hL_ne
    have hge : a ≤ L.head hL_ne := (hL_in_Icc _ hmem).1
    have hle : L.head hL_ne ≤ a := by
      have haux : ∀ (xs : List ℝ) (hx : xs ≠ []), xs.Pairwise (· ≤ ·) → a ∈ xs → xs.head hx ≤ a := by
        intro xs
        cases xs with
        | nil => intro hx; exact absurd rfl hx
        | cons x xs' =>
            intro _ hpw hmem'
            simp only [List.head_cons]
            rcases List.mem_cons.mp hmem' with rfl | htail
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpw).1 a htail
      exact haux L hL_ne hL_sorted ha_mem
    exact le_antisymm hle hge
  have hL_last : L.getLast hL_ne = b := by
    have hmem := List.getLast_mem hL_ne
    have hle : L.getLast hL_ne ≤ b := (hL_in_Icc _ hmem).2
    have hge : b ≤ L.getLast hL_ne := by
      have hrev := hL_sorted
      have haux : ∀ (xs : List ℝ) (hx : xs ≠ []), xs.Pairwise (· ≤ ·) →
          ∀ y ∈ xs, y ≤ xs.getLast hx := by
        intro xs
        induction xs with
        | nil => intro hx; exact absurd rfl hx
        | cons x rest ih =>
            cases rest with
            | nil => intro _ _ y hy; simp only [List.mem_singleton] at hy; subst hy; simp
            | cons x' rest' =>
                intro _ hpw y hy
                simp only [List.getLast_cons (List.cons_ne_nil x' rest')]
                rcases List.mem_cons.mp hy with rfl | hmem'
                · exact le_trans ((List.pairwise_cons.mp hpw).1 x' List.mem_cons_self)
                    (ih (List.cons_ne_nil x' rest') (List.pairwise_cons.mp hpw).2 x' List.mem_cons_self)
                · exact ih (List.cons_ne_nil x' rest') (List.pairwise_cons.mp hpw).2 y hmem'
      exact haux L hL_ne hrev b hb_mem
    exact le_antisymm hle hge
  have hL_gap : ∀ u v : ℝ, (u, v) ∈ L.zip L.tail → ∀ i : Fin m, ¬ (u < X i ∧ X i < v) := by
    intro u v huv i ⟨h1, h2⟩
    have hXi_mem : X i ∈ L := (hL_mem (X i)).mpr (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem X (Finset.mem_univ i),
         lt_of_le_of_lt (hL_in_Icc u (List.of_mem_zip huv).1).1 h1,
         lt_of_lt_of_le h2 (hL_in_Icc v (List.mem_of_mem_tail (List.of_mem_zip huv).2)).2⟩)))
    have hno_between : ∀ (xs : List ℝ), xs.Pairwise (· < ·) →
        (u, v) ∈ xs.zip xs.tail → ∀ w ∈ xs, ¬ (u < w ∧ w < v) := by
      intro xs
      induction xs with
      | nil => intro _ hz; simp at hz
      | cons x rest ih =>
          cases rest with
          | nil => intro _ hz; simp at hz
          | cons y rest' =>
              intro hpw hz w hw ⟨hw1, hw2⟩
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hz
              rcases hz with hpair | htail
              · injection hpair with hx hy
                subst hx; subst hy
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact lt_irrefl _ hw1
                · rcases List.mem_cons.mp hw' with rfl | hw''
                  · exact lt_irrefl _ hw2
                  · have hlt := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 w hw''
                    linarith
              · rcases List.mem_cons.mp hw with rfl | hw'
                · have hu_in : u ∈ y :: rest' := (List.of_mem_zip htail).1
                  have hlt := (List.pairwise_cons.mp hpw).1 u hu_in
                  linarith
                · exact ih (List.pairwise_cons.mp hpw).2 htail w hw' ⟨hw1, hw2⟩
    exact hno_between L hL_strict huv (X i) hXi_mem ⟨h1, h2⟩
  have hlow1 : δ * μ < a * tail a := by
    have ha_gt : δ * μ / a < tail a := hall a ⟨le_rfl, hab⟩
    have hmul := (div_lt_iff₀ ha).mp ha_gt
    linarith
  have hlow2 : δ * μ * (Real.log b - Real.log a) ≤ stepSum tail L := by
    have h := hstep_log L hL_strict hL_in_Icc hL_gap hL_ne
    rwa [hL_head, hL_last] at h
  have hlog_ba : Real.log b - Real.log a = δ⁻¹ - 1 := by
    dsimp only [b]
    rw [Real.log_mul (ne_of_gt ha) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  have htot_low : μ < a * tail a + stepSum tail L := by
    rw [hlog_ba] at hlow2
    have h1 : δ * μ + δ * μ * (δ⁻¹ - 1) = μ := by
      have hne : δ ≠ 0 := ne_of_gt hδ0
      field_simp [hne]; ring
    linarith
  have htot_up : a * tail a + stepSum tail L ≤ μ := by
    rw [hstep_avg L]
    have ha_sum : a * tail a = (∑ i : Fin m, if a ≤ X i then a else 0) / (m : ℝ) := by
      dsimp only [tail]
      have hcard : (∑ i : Fin m, if a ≤ X i then a else 0) =
          a * ((Finset.univ.filter (fun i : Fin m => a ≤ X i)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcard, mul_div_assoc]
    rw [ha_sum, ← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hm_pos)
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hstepInd_le (X i) L hL_strict hL_ne
    rw [hL_head] at hi
    rwa [max_eq_left (hX i)] at hi
  linarith

/-- Independent set predicate on a finite simple symmetric graph `adj`. -/
def IsIndepSet {V : Type*} (adj : V → V → Prop) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v

private theorem caro_wei_aux {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (k : Nat) (S : Finset V), S.card ≤ k →
      ∃ I : Finset V, I ⊆ S ∧ IsIndepSet adj I ∧
        (∑ v ∈ S, ((1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1))) ≤
          (I.card : ℝ)
  | 0, S, hcard => by
      have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hemp
      exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  | k + 1, S, hcard => by
      by_cases hS : S.Nonempty
      · let deg : V → Nat := fun v => (S.filter (fun u => u ≠ v ∧ adj v u)).card
        obtain ⟨v₀, hv₀S, hv₀min⟩ := Finset.exists_min_image S deg hS
        let closedNb : Finset V := insert v₀ (S.filter (fun u => u ≠ v₀ ∧ adj v₀ u))
        let S' : Finset V := S \ closedNb
        have hv₀_not_nb : v₀ ∉ S.filter (fun u => u ≠ v₀ ∧ adj v₀ u) := by simp
        have hclosed_sub : closedNb ⊆ S := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hnb
          · exact hv₀S
          · exact (Finset.mem_filter.mp hnb).1
        have hclosed_card : closedNb.card = deg v₀ + 1 := by
          simp [closedNb, deg, Finset.card_insert_of_notMem hv₀_not_nb]
        have hS'_card : S'.card ≤ k := by
          have hdisj : S'.card + closedNb.card = S.card := by
            rw [Finset.card_sdiff_add_card_eq_card hclosed_sub]
          omega
        obtain ⟨I', hI'S', hI'ind, hI'sum⟩ := caro_wei_aux adj hsym k S' hS'_card
        have hv₀_not_I' : v₀ ∉ I' := fun hm =>
          (Finset.mem_sdiff.mp (hI'S' hm)).2 (Finset.mem_insert_self v₀ _)
        refine ⟨insert v₀ I', Finset.insert_subset_iff.mpr ⟨hv₀S, hI'S'.trans Finset.sdiff_subset⟩,
          ?_, ?_⟩
        · intro u hu v hv hne hadj
          rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hne rfl
          · have hmem := hI'S' hv'
            have hnb : v ∈ closedNb := Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, hne.symm, hadj⟩)
            exact (Finset.mem_sdiff.mp hmem).2 hnb
          · have hmem := hI'S' hu'
            have hnb : u ∈ closedNb := Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, hne, hsym u v hadj⟩)
            exact (Finset.mem_sdiff.mp hmem).2 hnb
          · exact hI'ind u hu' v hv' hne hadj
        · have hsplit : S = S' ∪ closedNb := (Finset.sdiff_union_of_subset hclosed_sub).symm
          have hdj : Disjoint S' closedNb := Finset.sdiff_disjoint
          have hsum_split :
              (∑ v ∈ S, (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1)) =
              (∑ v ∈ S', (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1)) +
              (∑ v ∈ closedNb, (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1)) :=
            (congrArg (fun T : Finset V =>
              ∑ v ∈ T, (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1))
              hsplit).trans (Finset.sum_union hdj)
          rw [hsum_split, Finset.card_insert_of_notMem hv₀_not_I', Nat.cast_add, Nat.cast_one]
          have hpart1 : (∑ v ∈ S', (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1)) ≤
              (I'.card : ℝ) := by
            refine le_trans (Finset.sum_le_sum fun v _ => ?_) hI'sum
            have hsub : S'.filter (fun u => u ≠ v ∧ adj v u) ⊆ S.filter (fun u => u ≠ v ∧ adj v u) :=
              Finset.filter_subset_filter _ Finset.sdiff_subset
            have hle : ((S'.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) ≤
                ((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            exact one_div_le_one_div_of_le
              (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (by linarith)
          have hpart2 : (∑ v ∈ closedNb, (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1)) ≤
              1 := by
            calc
              ∑ v ∈ closedNb, (1 : ℝ) / (((S.filter (fun u => u ≠ v ∧ adj v u)).card : ℝ) + 1)
                ≤ ∑ _v ∈ closedNb, (1 : ℝ) / ((deg v₀ : ℝ) + 1) := by
                    refine Finset.sum_le_sum fun v hv => ?_
                    have hle : (deg v₀ : ℝ) ≤ (deg v : ℝ) := by
                      exact_mod_cast hv₀min v (hclosed_sub hv)
                    exact one_div_le_one_div_of_le
                      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (by linarith)
              _ = (closedNb.card : ℝ) / ((deg v₀ : ℝ) + 1) := by
                    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
              _ = 1 := by
                    rw [hclosed_card, Nat.cast_add, Nat.cast_one]
                    exact div_self (ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
          linarith
      · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst hemp
        exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩

/-- **Turán's Theorem (`Rosenthal '21`, Theorem 5.8):** Every finite simple symmetric graph on
`n ≥ 1` vertices with average degree `d_avg = (∑ v, deg v) / n` contains an independent set `I` of
size `|I| ≥ n / (d_avg + 1)`. -/
theorem rosenthal21_thm58_turan_indep_set {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u)
    (hne : 1 ≤ Fintype.card V) :
    let deg : V → Nat := fun v => (Finset.univ.filter (fun u => u ≠ v ∧ adj v u)).card
    let dAvg : ℝ := (∑ v : V, (deg v : ℝ)) / (Fintype.card V : ℝ)
    ∃ I : Finset V, IsIndepSet adj I ∧
      (Fintype.card V : ℝ) / (dAvg + 1) ≤ (I.card : ℝ) := by
  dsimp only
  obtain ⟨I, _, hIind, hIsum⟩ := caro_wei_aux adj hsym (Fintype.card V) Finset.univ (by simp)
  refine ⟨I, hIind, ?_⟩
  let deg : V → Nat := fun v => (Finset.univ.filter (fun u => u ≠ v ∧ adj v u)).card
  have hcs : ((Fintype.card V : ℝ)) ^ 2 ≤
      (∑ v : V, ((deg v : ℝ) + 1)) * (∑ v : V, (1 : ℝ) / ((deg v : ℝ) + 1)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset V))
      (fun v => Real.sqrt ((deg v : ℝ) + 1))
      (fun v => 1 / Real.sqrt ((deg v : ℝ) + 1))
    have hlhs : (∑ v : V, Real.sqrt ((deg v : ℝ) + 1) * (1 / Real.sqrt ((deg v : ℝ) + 1))) =
        (Fintype.card V : ℝ) := by
      have ht : ∀ v : V, Real.sqrt ((deg v : ℝ) + 1) * (1 / Real.sqrt ((deg v : ℝ) + 1)) = 1 := by
        intro v
        have hpos : 0 < Real.sqrt ((deg v : ℝ) + 1) :=
          Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
        field_simp [ne_of_gt hpos]
      rw [Finset.sum_congr rfl fun v _ => ht v]
      simp
    have hr1 : (∑ v : V, Real.sqrt ((deg v : ℝ) + 1) ^ 2) = ∑ v : V, ((deg v : ℝ) + 1) :=
      Finset.sum_congr rfl fun v _ => Real.sq_sqrt (by positivity)
    have hr2 : (∑ v : V, (1 / Real.sqrt ((deg v : ℝ) + 1)) ^ 2) =
        ∑ v : V, (1 : ℝ) / ((deg v : ℝ) + 1) :=
      Finset.sum_congr rfl fun v _ => by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rwa [hlhs, hr1, hr2] at hsq
  have hsum_deg : (∑ v : V, ((deg v : ℝ) + 1)) =
      (Fintype.card V : ℝ) * ((∑ v : V, (deg v : ℝ)) / (Fintype.card V : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hn_pos]
  have hdenom_pos : 0 < (∑ v : V, (deg v : ℝ)) / (Fintype.card V : ℝ) + 1 := by
    have hnn : 0 ≤ (∑ v : V, (deg v : ℝ)) / (Fintype.card V : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hlow : (Fintype.card V : ℝ) / ((∑ v : V, (deg v : ℝ)) / (Fintype.card V : ℝ) + 1) ≤
      ∑ v : V, (1 : ℝ) / ((deg v : ℝ) + 1) := by
    rw [div_le_iff₀ hdenom_pos]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hsum_deg] at hcs
    have h1 : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤
        (Fintype.card V : ℝ) * (((∑ v : V, (deg v : ℝ)) / (Fintype.card V : ℝ) + 1) *
          ∑ v : V, (1 : ℝ) / ((deg v : ℝ) + 1)) := by
      rw [← sq, ← mul_assoc]; exact hcs
    have h2 := le_of_mul_le_mul_left h1 hn_pos
    linarith
  exact hlow.trans hIsum

/-- **Rosenthal (`ITCS '21`, Theorem 1.7) Depth-2 Non-Clean Structural Decomposition:**
For any pruned depth-2 `R^⊗` gate-support partition (`L1`, `L2`) over `n ≥ 1` target qubits (where
every gate touches at least `1` target and gates within each layer have pairwise-disjoint target
supports), setting `c = 1 / 5`, `γ = 1 / 170`, `δ = 1 / 289000`, ONE of three `Theorem 5.2`
bottlenecks ALWAYS holds with explicit constant `κ > 0`:
1. `|L1| + |L2| ≤ n / 15` (depth-2 small total gate count -> `exp(-n / 120)`);
2. `|L2| ≤ |L1| / 10` and `|L1| ≥ n / 17` (depth-1 small `L2` vs large `L1` -> `exp(-|L1| / 80)`);
3. There exists a threshold `t ∈ [1, exp(δ⁻¹ - 1)]` splitting `L1 = L1_big ∪ L1_small` (by
   `targetCount ≥ t`) and an independent set `I ⊆ L2` of pairwise `L1_small`-disjoint gates such
   that `|L1_big| ≤ |I| / 10` AND `|I| ≥ γ² * exp(1 - δ⁻¹) * n` (depth-1 `Theorem 5.2` on `|I|`
   disjoint lightcone subsystems -> `1 / 2 + 2 * exp(-|I| / 80)`).
Explicitly strengthens `PFGT '20` clean depth-2 impossibility to arbitrary non-clean ancillae. -/
theorem rosenthal21_thm17_depth2_dichotomy {n m₁ m₂ : Nat} (hn : 1 ≤ n)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (supp₁ : Fin m₁ → Finset (Fin n)) (supp₂ : Fin m₂ → Finset (Fin n))
    (hdisj₁ : ∀ i j, i ≠ j → Disjoint (supp₁ i) (supp₁ j))
    (hdisj₂ : ∀ i j, i ≠ j → Disjoint (supp₂ i) (supp₂ j)) :
    let γ : ℝ := 1 / 170
    let δ : ℝ := 1 / 289000
    (((m₁ : ℝ) + (m₂ : ℝ) ≤ (n : ℝ) / 15) ∨
     ((m₂ : ℝ) ≤ (m₁ : ℝ) / 10 ∧ (n : ℝ) / 17 ≤ (m₁ : ℝ)) ∨
     (∃ t ∈ Set.Icc (1 : ℝ) (Real.exp (δ⁻¹ - 1)),
       let big₁ := Finset.univ.filter fun g : Fin m₁ => t ≤ ((supp₁ g).card : ℝ)
       let small₁ := Finset.univ.filter fun g : Fin m₁ => ((supp₁ g).card : ℝ) < t
       let adj : Fin m₂ → Fin m₂ → Prop := fun u v =>
         ∃ g ∈ small₁, (supp₁ g ∩ supp₂ u).Nonempty ∧ (supp₁ g ∩ supp₂ v).Nonempty
       ∃ I : Finset (Fin m₂),
         IsIndepSet adj I ∧
         (big₁.card : ℝ) ≤ (I.card : ℝ) / 10 ∧
         γ ^ 2 * Real.exp (1 - δ⁻¹) * (n : ℝ) ≤ (I.card : ℝ))) := by
  dsimp only
  have hsum₁ : (∑ g : Fin m₁, ((supp₁ g).card : ℝ)) ≤ (n : ℝ) := by
    have hnat : (∑ g : Fin m₁, (supp₁ g).card) ≤ n := by
      have hpw : (↑(Finset.univ : Finset (Fin m₁)) : Set (Fin m₁)).PairwiseDisjoint supp₁ :=
        fun i _ j _ hne => hdisj₁ i j hne
      rw [← Finset.card_biUnion hpw]
      exact (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast hnat
  have hsum₂ : (∑ v : Fin m₂, ((supp₂ v).card : ℝ)) ≤ (n : ℝ) := by
    have hnat : (∑ v : Fin m₂, (supp₂ v).card) ≤ n := by
      have hpw : (↑(Finset.univ : Finset (Fin m₂)) : Set (Fin m₂)).PairwiseDisjoint supp₂ :=
        fun i _ j _ hne => hdisj₂ i j hne
      rw [← Finset.card_biUnion hpw]
      exact (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast hnat
  by_cases hm₂_le : (m₂ : ℝ) ≤ (1 / 170 : ℝ) * (n : ℝ)
  · by_cases hm₁_le : (m₁ : ℝ) ≤ (n : ℝ) / 17
    · left; linarith
    · right; left; refine ⟨by linarith, by linarith⟩
  · right; right
    push Not at hm₂_le
    let δ : ℝ := 1 / 289000
    have hδ0 : 0 < δ := by norm_num [δ]
    have hδ1 : δ ≤ 1 := by norm_num [δ]
    obtain ⟨t, ht_mem, ht_bound⟩ := rosenthal21_lem57_finite_markov hm₁ hδ0 hδ1
      (by norm_num : (0 : ℝ) < 1) (fun g : Fin m₁ => ((supp₁ g).card : ℝ))
      (fun g => Nat.cast_nonneg _)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_mem.1
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    let big₁ := Finset.univ.filter fun g : Fin m₁ => t ≤ ((supp₁ g).card : ℝ)
    let small₁ := Finset.univ.filter fun g : Fin m₁ => ((supp₁ g).card : ℝ) < t
    have hbig_le : (big₁.card : ℝ) ≤ δ * (n : ℝ) / t := by
      have h1 := mul_le_mul_of_nonneg_right ht_bound (le_of_lt hm₁_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hm₁_pos)] at h1
      have h2 : δ * ((∑ g : Fin m₁, ((supp₁ g).card : ℝ)) / (m₁ : ℝ)) / t * (m₁ : ℝ) =
          δ * (∑ g : Fin m₁, ((supp₁ g).card : ℝ)) / t := by
        field_simp [ne_of_gt hm₁_pos, ne_of_gt ht_pos]
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum₁ (le_of_lt hδ0)) (le_of_lt ht_pos))
    let adj : Fin m₂ → Fin m₂ → Prop := fun u v =>
      ∃ g ∈ small₁, (supp₁ g ∩ supp₂ u).Nonempty ∧ (supp₁ g ∩ supp₂ v).Nonempty
    have hsym : ∀ u v, adj u v → adj v u := fun u v ⟨g, hg, h1, h2⟩ => ⟨g, hg, h2, h1⟩
    classical
    obtain ⟨I, hIind, hIcard⟩ := rosenthal21_thm58_turan_indep_set adj hsym
      (by simpa [Fintype.card_fin] using hm₂)
    simp only [Fintype.card_fin] at hIcard
    -- Upper bound each vertex degree `deg u ≤ (t - 1) * |supp₂ u|`:
    have hdeg_le : ∀ u : Fin m₂,
        ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ) ≤
          (t - 1) * ((supp₂ u).card : ℝ) := by
      intro u
      have hsub : Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v) ⊆
          (supp₂ u).biUnion fun x =>
            Finset.univ.filter fun v : Fin m₂ =>
              v ≠ u ∧ ∃ g ∈ small₁, x ∈ supp₁ g ∧ (supp₁ g ∩ supp₂ v).Nonempty := by
        intro v hv
        obtain ⟨hne, g, hg, ⟨x, hx⟩, hgv⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne, g, hg, (Finset.mem_inter.mp hx).1, hgv⟩⟩
      have hcard_x : ∀ x ∈ supp₂ u,
          ((Finset.univ.filter fun v : Fin m₂ =>
              v ≠ u ∧ ∃ g ∈ small₁, x ∈ supp₁ g ∧ (supp₁ g ∩ supp₂ v).Nonempty).card : ℝ) ≤
            t - 1 := by
        intro x hx
        by_cases hex : ∃ g ∈ small₁, x ∈ supp₁ g
        · obtain ⟨g₀, hg₀, hxg₀⟩ := hex
          have huniq : ∀ g ∈ small₁, x ∈ supp₁ g → g = g₀ := fun g _ hxg => by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj₁ g g₀ hne) hxg hxg₀
          -- Map each neighbor `v ≠ u` injectively into `(supp₁ g₀).erase x`:
          let pickW : Fin m₂ → Option (Fin n) := fun v =>
            if h : (supp₁ g₀ ∩ supp₂ v).Nonempty then some (Classical.choose h) else none
          let N_x := Finset.univ.filter fun v : Fin m₂ =>
            v ≠ u ∧ ∃ g ∈ small₁, x ∈ supp₁ g ∧ (supp₁ g ∩ supp₂ v).Nonempty
          have hinj : ∀ v ∈ N_x, ∃ y ∈ (supp₁ g₀).erase x, y ∈ supp₂ v := fun v hv => by
            obtain ⟨hne, g, hg, hxg, hgv⟩ := (Finset.mem_filter.mp hv).2
            have heq := huniq g hg hxg
            subst heq
            obtain ⟨y, hy⟩ := hgv
            have hy1 : y ∈ supp₁ g := (Finset.mem_inter.mp hy).1
            have hy2 : y ∈ supp₂ v := (Finset.mem_inter.mp hy).2
            have hyx : y ≠ x := fun h => Finset.disjoint_left.mp (hdisj₂ v u hne) hy2 (h ▸ hx)
            exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hy1⟩, hy2⟩
          have hnat : N_x.card ≤ ((supp₁ g₀).erase x).card := by
            let f : Fin m₂ → Fin n := fun v =>
              if h : ∃ y ∈ (supp₁ g₀).erase x, y ∈ supp₂ v then Classical.choose h else x
            have hf_mem : ∀ v ∈ N_x, f v ∈ (supp₁ g₀).erase x := fun v hv => by
              have hex' := hinj v hv
              simp only [f, hex', ↓reduceDIte]
              exact (Classical.choose_spec hex').1
            have hf_inj : Set.InjOn f N_x := fun v₁ hv₁ v₂ hv₂ heq => by
              have h1 := hinj v₁ hv₁
              have h2 := hinj v₂ hv₂
              have hm1 : f v₁ ∈ supp₂ v₁ := by
                simp only [f, h1, ↓reduceDIte]; exact (Classical.choose_spec h1).2
              have hm2 : f v₂ ∈ supp₂ v₂ := by
                simp only [f, h2, ↓reduceDIte]; exact (Classical.choose_spec h2).2
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj₂ v₁ v₂ hne) hm1 (heq ▸ hm2)
            exact Finset.card_le_card_of_injOn f hf_mem hf_inj
          have hlt : ((supp₁ g₀).card : ℝ) < t := (Finset.mem_filter.mp hg₀).2
          have herase : ((supp₁ g₀).erase x).card + 1 = (supp₁ g₀).card :=
            Finset.card_erase_add_one hxg₀
          have hcast : (N_x.card : ℝ) ≤ ((supp₁ g₀).card : ℝ) - 1 := by
            have hle : (N_x.card : ℝ) + 1 ≤ ((supp₁ g₀).card : ℝ) := by
              exact_mod_cast (by omega : N_x.card + 1 ≤ (supp₁ g₀).card)
            linarith
          linarith
        · have hemp : (Finset.univ.filter fun v : Fin m₂ =>
              v ≠ u ∧ ∃ g ∈ small₁, x ∈ supp₁ g ∧ (supp₁ g ∩ supp₂ v).Nonempty) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ ⟨_, g, hg, hxg, _⟩; exact hex ⟨g, hg, hxg⟩
          rw [hemp]; simp; linarith [ht_mem.1]
      have hcard_le : ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ) ≤
          ∑ x ∈ supp₂ u, ((Finset.univ.filter fun v : Fin m₂ =>
            v ≠ u ∧ ∃ g ∈ small₁, x ∈ supp₁ g ∧ (supp₁ g ∩ supp₂ v).Nonempty).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc
        ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ)
          ≤ ∑ _x ∈ supp₂ u, (t - 1) := hcard_le.trans (Finset.sum_le_sum hcard_x)
        _ = (t - 1) * ((supp₂ u).card : ℝ) := by simp; ring
    have hsum_deg : (∑ u : Fin m₂,
        ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ)) ≤
        (t - 1) * (n : ℝ) := by
      calc
        _ ≤ ∑ u : Fin m₂, (t - 1) * ((supp₂ u).card : ℝ) := Finset.sum_le_sum fun u _ => hdeg_le u
        _ = (t - 1) * ∑ u : Fin m₂, ((supp₂ u).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (t - 1) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum₂ (by linarith [ht_mem.1])
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hI_ge_t : (1 / 170 : ℝ) ^ 2 * (n : ℝ) / t ≤ (I.card : ℝ) := by
      have hdavg_le : (∑ u : Fin m₂,
          ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ)) / (m₂ : ℝ) + 1 ≤
          (t - 1) * (n : ℝ) / (m₂ : ℝ) + 1 := by
        have h := div_le_div_of_nonneg_right hsum_deg (le_of_lt hm₂_pos)
        linarith
      have hdenom_pos : 0 < (∑ u : Fin m₂,
          ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ)) / (m₂ : ℝ) + 1 := by
        have hnn : 0 ≤ (∑ u : Fin m₂,
            ((Finset.univ.filter (fun v : Fin m₂ => v ≠ u ∧ adj u v)).card : ℝ)) / (m₂ : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hm₂_pos)
        linarith
      have hstep1 : (m₂ : ℝ) / ((t - 1) * (n : ℝ) / (m₂ : ℝ) + 1) ≤ (I.card : ℝ) :=
        (div_le_div_of_nonneg_left (le_of_lt hm₂_pos) hdenom_pos hdavg_le).trans hIcard
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep2 : (1 / 170 : ℝ) * (n : ℝ) / ((t - 1) * 170 + 1) ≤
          (m₂ : ℝ) / ((t - 1) * (n : ℝ) / (m₂ : ℝ) + 1) := by
        have hd1 : 0 < (t - 1) * 170 + 1 := by linarith [ht_mem.1]
        have hd2 : 0 < (t - 1) * (n : ℝ) / (m₂ : ℝ) + 1 := by
          have : 0 ≤ (t - 1) * (n : ℝ) / (m₂ : ℝ) :=
            div_nonneg (mul_nonneg (by linarith [ht_mem.1]) (le_of_lt hn_pos)) (le_of_lt hm₂_pos)
          linarith
        rw [div_le_div_iff₀ hd1 hd2]
        have h1 : (t - 1) * (n : ℝ) / (m₂ : ℝ) ≤ (t - 1) * 170 := by
          rw [div_le_iff₀ hm₂_pos]
          nlinarith [ht_mem.1]
        nlinarith [ht_mem.1]
      have hstep3 : (1 / 170 : ℝ) ^ 2 * (n : ℝ) / t ≤
          (1 / 170 : ℝ) * (n : ℝ) / ((t - 1) * 170 + 1) := by
        have hd1 : 0 < (t - 1) * 170 + 1 := by linarith [ht_mem.1]
        rw [div_le_div_iff₀ ht_pos hd1]
        nlinarith [ht_mem.1]
      exact (hstep3.trans hstep2).trans hstep1
    refine ⟨t, ⟨ht_mem.1, by simpa [δ] using ht_mem.2⟩, I, hIind, ?_, ?_⟩
    · have hδ_eq : δ = (1 / 10 : ℝ) * (1 / 170 : ℝ) ^ 2 := by norm_num [δ]
      dsimp only [big₁] at hbig_le
      rw [hδ_eq] at hbig_le
      have hdiv_eq : (1 / 10 : ℝ) * (1 / 170 : ℝ) ^ 2 * (n : ℝ) / t =
          ((1 / 170 : ℝ) ^ 2 * (n : ℝ) / t) / 10 := by ring
      linarith
    · have ht_inv : Real.exp (1 - δ⁻¹) ≤ t⁻¹ := by
        have heq : Real.exp (1 - δ⁻¹) = (Real.exp (δ⁻¹ - 1))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [heq]
        have hm2 := ht_mem.2
        rw [one_mul] at hm2
        exact inv_anti₀ ht_pos hm2
      have hmul : (1 / 170 : ℝ) ^ 2 * Real.exp (1 - δ⁻¹) * (n : ℝ) ≤
          (1 / 170 : ℝ) ^ 2 * (n : ℝ) / t := by
        calc
          (1 / 170 : ℝ) ^ 2 * Real.exp (1 - δ⁻¹) * (n : ℝ)
            = (1 / 170 : ℝ) ^ 2 * (n : ℝ) * Real.exp (1 - δ⁻¹) := by ring
          _ ≤ (1 / 170 : ℝ) ^ 2 * (n : ℝ) * t⁻¹ :=
              mul_le_mul_of_nonneg_left ht_inv (by positivity)
          _ = (1 / 170 : ℝ) ^ 2 * (n : ℝ) / t := (div_eq_mul_inv _ _).symm
      exact hmul.trans hI_ge_t

/-!
## Section 4: Rosenthal (`ITCS '21`) Approximate Parity Upper Bound, `GLSS '15` `Read-r`, & `Theorem 1.4`

This section proves the constant-depth approximate parity upper bound (`Theorem 1.1`, `Corollary 1.2`,
`Theorem 4.1`, `Lemmas 4.3–4.5`), the self-contained `Gavinsky–Lovett–Saks–Srinivasan` (`RSA '15`,
`doi:10.1002/rsa.20532`) `read-r` concentration inequality (`Theorem 4.8`) via Hoeffding's MGF lemma
and Finner's finite-product generalized Hölder inequality, and Rosenthal's mostly-classical nekomata
ceiling (`Proposition 4.9`, `Theorem 1.4` / `Theorem 4.2(ii)`).
-/

private abbrev QBits (N : Nat) := Fin N → Bool

/-- Target all-zeros measurement probability of `φ : QState a` on its first `n` target qubits. -/
noncomputable def targetZeroProb {n a : Nat} (hn : n ≤ a) (φ : QState a) : ℝ :=
  ∑ y : QBits a with (∀ i : Fin n, y (Fin.castLE hn i) = false), Complex.normSq (φ y)

/-- Target all-ones measurement probability of `φ : QState a` on its first `n` target qubits. -/
noncomputable def targetOneProb {n a : Nat} (hn : n ≤ a) (φ : QState a) : ℝ :=
  ∑ y : QBits a with (∀ i : Fin n, y (Fin.castLE hn i) = true), Complex.normSq (φ y)

private lemma targetZeroProb_add_targetOneProb_le {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (φ : QState a) (hφ : qNormSq φ = 1) :
    targetZeroProb hn φ + targetOneProb hn φ ≤ 1 := by
  let S0 : Finset (QBits a) := Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castLE hn i) = false
  let S1 : Finset (QBits a) := Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castLE hn i) = true
  have hdj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y hy0 hy1 => by
    have h0 := (Finset.mem_filter.mp hy0).2 ⟨0, by omega⟩
    have h1 := (Finset.mem_filter.mp hy1).2 ⟨0, by omega⟩
    rw [h0] at h1
    exact Bool.noConfusion h1
  rw [targetZeroProb, targetOneProb, ← Finset.sum_union hdj, ← hφ, qNormSq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Complex.normSq_nonneg _

/-- **Rosenthal (`ITCS '21`, Lemma 4.3):** If the `n` target qubits of `φ : QState a` measure to
all-zeros with probability `1 / 2` and all-ones with probability at least `1 / 2 - (2 / 3) ε`,
then there exists an `n`-nekomata `ν : QState a` with `fidelity ν φ ≥ 1 - ε`. -/
theorem rosenthal21_lem43_approx_nekomata_of_meas {n a : Nat} (hn : n ≤ a)
    (φ : QState a) (ε : ℝ) (hε : 0 ≤ ε)
    (hp0 : targetZeroProb hn φ = 1 / 2)
    (hp1 : 1 / 2 - (2 / 3) * ε ≤ targetOneProb hn φ) :
    ∃ ν : QState a, IsNekomataState hn ν ∧ 1 - ε ≤ fidelity ν φ := by
  let p₁ : ℝ := targetOneProb hn φ
  have hp1_nn : 0 ≤ p₁ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  let ψ₀ : QState a := fun y => if ∀ i : Fin n, y (Fin.castLE hn i) = false then φ y else 0
  have hψ₀_supp : ∀ y, ψ₀ y ≠ 0 → ∀ i : Fin n, y (Fin.castLE hn i) = false := fun y hy => by
    by_contra h; exact hy (by simp [ψ₀, h])
  have hψ₀_norm : qNormSq ψ₀ = 1 / 2 := by
    rw [qNormSq, ← hp0, targetZeroProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [ψ₀]; split_ifs <;> simp
  have hinner0 : qInner ψ₀ φ = ((1 / 2 : ℝ) : ℂ) := by
    rw [qInner, ← hp0, targetZeroProb, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [ψ₀]; split_ifs
    · rw [mul_comm, Complex.star_def, Complex.mul_conj]
    · simp
  by_cases hp1_zero : p₁ = 0
  · let ψ₁ : QState a := fun y =>
      if y = (fun _ => true) then (((1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) else 0
    have hψ₁_supp : ∀ y, ψ₁ y ≠ 0 → ∀ i : Fin n, y (Fin.castLE hn i) = true := fun y hy i => by
      by_cases heq : y = (fun _ => true)
      · subst heq; rfl
      · exact absurd (by simp [ψ₁, heq]) hy
    have hψ₁_norm : qNormSq ψ₁ = 1 / 2 := by
      rw [qNormSq, Finset.sum_eq_single (fun _ => true)]
      · simp only [ψ₁, ↓reduceIte, Complex.normSq_ofReal]
        rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · intro y _ hy; simp [ψ₁, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨ψ₀ + ψ₁, ⟨ψ₀, ψ₁, hψ₀_supp, hψ₁_supp, hψ₀_norm, hψ₁_norm, rfl⟩, ?_⟩
    have hφ1_zero : φ (fun _ => true) = 0 := by
      have hle : Complex.normSq (φ (fun _ => true)) ≤ p₁ :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)
      exact Complex.normSq_eq_zero.mp (le_antisymm (hp1_zero ▸ hle) (Complex.normSq_nonneg _))
    have hinner1 : qInner ψ₁ φ = 0 := by
      rw [qInner, Finset.sum_eq_single (fun _ => true)]
      · simp [hφ1_zero]
      · intro y _ hy; simp [ψ₁, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinner : qInner (ψ₀ + ψ₁) φ = ((1 / 2 : ℝ) : ℂ) := by
      rw [show qInner (ψ₀ + ψ₁) φ = qInner ψ₀ φ + qInner ψ₁ φ from by
        simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib],
        hinner0, hinner1, add_zero]
    rw [fidelity, hinner, Complex.normSq_ofReal]; linarith
  · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp1_nn (Ne.symm hp1_zero)
    let c₁ : ℝ := 1 / Real.sqrt (2 * p₁)
    let ψ₁ : QState a := fun y =>
      if ∀ i : Fin n, y (Fin.castLE hn i) = true then (c₁ : ℂ) * φ y else 0
    have hψ₁_supp : ∀ y, ψ₁ y ≠ 0 → ∀ i : Fin n, y (Fin.castLE hn i) = true := fun y hy => by
      by_contra h; exact hy (by simp [ψ₁, h])
    have hc1_sq : c₁ * c₁ = 1 / (2 * p₁) := by
      dsimp only [c₁]
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hψ₁_norm : qNormSq ψ₁ = 1 / 2 := by
      have hsum : qNormSq ψ₁ = c₁ * c₁ * p₁ := by
        rw [qNormSq, show p₁ = targetOneProb hn φ from rfl, targetOneProb, Finset.mul_sum,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [ψ₁]; split_ifs
        · rw [map_mul, Complex.normSq_ofReal]
        · simp
      rw [hsum, hc1_sq]; field_simp [ne_of_gt hp1_pos]
    refine ⟨ψ₀ + ψ₁, ⟨ψ₀, ψ₁, hψ₀_supp, hψ₁_supp, hψ₀_norm, hψ₁_norm, rfl⟩, ?_⟩
    have hinner1 : qInner ψ₁ φ = ((Real.sqrt (p₁ / 2) : ℝ) : ℂ) := by
      have hsum : qInner ψ₁ φ = ((c₁ * p₁ : ℝ) : ℂ) := by
        rw [qInner, show p₁ = targetOneProb hn φ from rfl, targetOneProb, Complex.ofReal_mul,
          Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [ψ₁]; split_ifs
        · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          calc
            (c₁ : ℂ) * (starRingEnd ℂ) (φ y) * φ y = (c₁ : ℂ) * (φ y * (starRingEnd ℂ) (φ y)) := by
              ring
            _ = (c₁ : ℂ) * (Complex.normSq (φ y) : ℂ) := by rw [Complex.mul_conj]
        · simp
      rw [hsum]; congr 1
      have hsq : (c₁ * p₁) ^ 2 = p₁ / 2 := by
        calc
          (c₁ * p₁) ^ 2 = (c₁ * c₁) * p₁ ^ 2 := by ring
          _ = 1 / (2 * p₁) * p₁ ^ 2 := by rw [hc1_sq]
          _ = p₁ / 2 := by field_simp [ne_of_gt hp1_pos]
      have hnn : 0 ≤ c₁ * p₁ := by dsimp only [c₁]; positivity
      rw [← Real.sqrt_sq hnn, hsq]
    have hinner : qInner (ψ₀ + ψ₁) φ = ((1 / 2 + Real.sqrt (p₁ / 2) : ℝ) : ℂ) := by
      rw [show qInner (ψ₀ + ψ₁) φ = qInner ψ₀ φ + qInner ψ₁ φ from by
        simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib],
        hinner0, hinner1]; push_cast; rfl
    rw [fidelity, hinner, Complex.normSq_ofReal, ← sq]
    have hsq_exp : (1 / 2 + Real.sqrt (p₁ / 2)) ^ 2 = 1 / 4 + p₁ / 2 + Real.sqrt (p₁ / 2) := by
      have h1 : Real.sqrt (p₁ / 2) ^ 2 = p₁ / 2 := Real.sq_sqrt (by positivity)
      nlinarith
    rw [hsq_exp]
    by_cases hp1_le : p₁ ≤ 1 / 2
    · have hrt_ge : 2 * p₁ ≤ 2 * Real.sqrt (p₁ / 2) := by
        have hsq : (2 * p₁) ^ 2 ≤ (2 * Real.sqrt (p₁ / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg (p₁ / 2)]
      linarith
    · push Not at hp1_le
      have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (p₁ / 2) := by
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt (p₁ / 2) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith
        nlinarith [Real.sqrt_nonneg (p₁ / 2)]
      linarith

/-- **Rosenthal (`ITCS '21`, Lemma 4.4):** If the `n` target qubits of a unit state `φ : QState a`
measure to all-zeros with probability `p` and all-ones with probability `q`, then every
`n`-nekomata `ν : QState a` satisfies `fidelity ν φ ≤ 1 / 2 + √(min p q)`. -/
theorem rosenthal21_lem44_nekomata_fidelity_ub {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (φ ν : QState a) (hφ : qNormSq φ = 1) (hν : IsNekomataState hn ν) :
    fidelity ν φ ≤ 1 / 2 + Real.sqrt (min (targetZeroProb hn φ) (targetOneProb hn φ)) := by
  obtain ⟨ψ₀, ψ₁, hψ₀_supp, hψ₁_supp, hψ₀_norm, hψ₁_norm, hν_eq⟩ := hν
  have hcs : ∀ (ψ : QState a) (S : Finset (QBits a)),
      (∀ y, y ∉ S → ψ y = 0) → qNormSq ψ = 1 / 2 →
      ‖qInner ψ φ‖ ≤ Real.sqrt ((∑ y ∈ S, Complex.normSq (φ y)) / 2) := fun ψ S hsupp hnorm => by
    have hinner_S : qInner ψ φ = ∑ y ∈ S, star (ψ y) * φ y := by
      rw [qInner, ← Finset.sum_subset (Finset.subset_univ S)
        (fun y _ hy => by rw [hsupp y hy, star_zero, zero_mul])]
    have htri : ‖qInner ψ φ‖ ≤ ∑ y ∈ S, ‖ψ y‖ * ‖φ y‖ := by
      rw [hinner_S]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by rw [norm_mul, norm_star])
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun y => ‖ψ y‖) (fun y => ‖φ y‖)
    have hψ_sq : ∑ y ∈ S, ‖ψ y‖ ^ 2 = 1 / 2 := by
      rw [← hnorm, qNormSq, ← Finset.sum_subset (Finset.subset_univ S)
        (fun y _ hy => by rw [hsupp y hy, map_zero])]
      exact Finset.sum_congr rfl fun y _ => (Complex.normSq_eq_norm_sq _).symm
    have hφ_sq : ∑ y ∈ S, ‖φ y‖ ^ 2 = ∑ y ∈ S, Complex.normSq (φ y) :=
      Finset.sum_congr rfl fun y _ => (Complex.normSq_eq_norm_sq _).symm
    rw [hψ_sq, hφ_sq] at hsq
    have hle : ∑ y ∈ S, ‖ψ y‖ * ‖φ y‖ ≤ Real.sqrt ((∑ y ∈ S, Complex.normSq (φ y)) / 2) := by
      have h1 : (∑ y ∈ S, ‖ψ y‖ * ‖φ y‖) ^ 2 ≤
          Real.sqrt ((∑ y ∈ S, Complex.normSq (φ y)) / 2) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
          (by norm_num))]; linarith
      nlinarith [Finset.sum_nonneg (s := S) fun y _ => mul_nonneg (norm_nonneg (ψ y)) (norm_nonneg (φ y)),
        Real.sqrt_nonneg ((∑ y ∈ S, Complex.normSq (φ y)) / 2)]
    exact htri.trans hle
  let S0 : Finset (QBits a) := Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castLE hn i) = false
  let S1 : Finset (QBits a) := Finset.univ.filter fun y => ∀ i : Fin n, y (Fin.castLE hn i) = true
  have hnorm_le : ‖qInner ν φ‖ ≤
      Real.sqrt (targetZeroProb hn φ / 2) + Real.sqrt (targetOneProb hn φ / 2) := by
    have hadd : qInner ν φ = qInner ψ₀ φ + qInner ψ₁ φ := by
      rw [hν_eq]; simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add
      (hcs ψ₀ S0 (fun y hy => by by_contra h; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hψ₀_supp y h⟩)) hψ₀_norm)
      (hcs ψ₁ S1 (fun y hy => by by_contra h; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hψ₁_supp y h⟩)) hψ₁_norm))
  have hp_nn : 0 ≤ targetZeroProb hn φ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hq_nn : 0 ≤ targetOneProb hn φ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hsum_le := targetZeroProb_add_targetOneProb_le hn hn1 φ hφ
  have hpq_le : targetZeroProb hn φ * targetOneProb hn φ ≤
      min (targetZeroProb hn φ) (targetOneProb hn φ) := by
    rcases le_total (targetZeroProb hn φ) (targetOneProb hn φ) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hcross : 2 * Real.sqrt (targetZeroProb hn φ / 2) * Real.sqrt (targetOneProb hn φ / 2) =
      Real.sqrt (targetZeroProb hn φ * targetOneProb hn φ) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hp_nn (by norm_num))]
    have heq : targetZeroProb hn φ / 2 * (targetOneProb hn φ / 2) =
        (targetZeroProb hn φ * targetOneProb hn φ) / 4 := by ring
    rw [heq, Real.sqrt_div (mul_nonneg hp_nn hq_nn),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; ring
  calc
    fidelity ν φ
      = ‖qInner ν φ‖ ^ 2 := by rw [fidelity, Complex.normSq_eq_norm_sq]
    _ ≤ (Real.sqrt (targetZeroProb hn φ / 2) + Real.sqrt (targetOneProb hn φ / 2)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (qInner ν φ),
            Real.sqrt_nonneg (targetZeroProb hn φ / 2),
            Real.sqrt_nonneg (targetOneProb hn φ / 2)]) hnorm_le
    _ = (targetZeroProb hn φ + targetOneProb hn φ) / 2 +
        Real.sqrt (targetZeroProb hn φ * targetOneProb hn φ) := by
          rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hcross]; ring
    _ ≤ 1 / 2 + Real.sqrt (min (targetZeroProb hn φ) (targetOneProb hn φ)) :=
          add_le_add (by linarith) (Real.sqrt_le_sqrt hpq_le)

/-- **Rosenthal (`ITCS '21`, Lemma 4.5):** Standard-basis measurement probabilities of
`R_{⊗_j θ_j} |0^n⟩` where `p j = |⟨1|θ_j⟩|²`:
- all-zeros occurs with probability `(1 - 2 ∏_j (1 - p_j))²`;
- every non-zero bitstring `y` occurs with probability
  `4 * (∏_j (1 - p_j)) * ∏_j (if y j then p_j else 1 - p_j)`. -/
theorem rosenthal21_lem45_refl_zero_probs {n : Nat} (θ : Fin n → Bool → ℂ)
    (hθ : IsUnitLocalState Finset.univ θ) :
    let ψ : QState n := genReflGate n Finset.univ θ *ᵥ qKet (fun _ => false)
    let p : Fin n → ℝ := fun j => Complex.normSq (θ j true)
    let P0 : ℝ := ∏ j : Fin n, (1 - p j)
    Complex.normSq (ψ (fun _ => false)) = (1 - 2 * P0) ^ 2 ∧
    ∀ y : QBits n, y ≠ (fun _ => false) →
      Complex.normSq (ψ y) = 4 * P0 * ∏ j : Fin n, (if y j then p j else 1 - p j) := by
  dsimp only
  have h1mp : ∀ j : Fin n, 1 - Complex.normSq (θ j true) = Complex.normSq (θ j false) := fun j => by
    have hu := hθ j (Finset.mem_univ j)
    have hre := congrArg Complex.re hu
    have hc : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.one_re, hc] at hre
    linarith
  have hamp : ∀ y : QBits n,
      (genReflGate n Finset.univ θ *ᵥ qKet (fun _ => false)) y =
      (if y = (fun _ => false) then (1 : ℂ) else 0) -
        2 * (∏ j : Fin n, θ j (y j)) * (∏ j : Fin n, star (θ j false)) := fun y => by
    simp only [Matrix.mulVec, dotProduct, qKet]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp only [genReflGate, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true,
        ↓reduceIte, mul_one]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rw [hamp (fun _ => false)]
    simp only [↓reduceIte]
    have hprod : (∏ j : Fin n, θ j false) * (∏ j : Fin n, star (θ j false)) =
        ((∏ j : Fin n, (1 - Complex.normSq (θ j true)) : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, h1mp j]
    have hval : (1 : ℂ) - 2 * (∏ j : Fin n, θ j false) * (∏ j : Fin n, star (θ j false)) =
        ((1 - 2 * ∏ j : Fin n, (1 - Complex.normSq (θ j true)) : ℝ) : ℂ) := by
      rw [mul_assoc, hprod]; push_cast; ring
    rw [hval, Complex.normSq_ofReal, sq]
  · intro y hy
    rw [hamp y]
    simp only [hy, ↓reduceIte, zero_sub]
    rw [Complex.normSq_neg, map_mul, map_mul,
      show Complex.normSq (2 : ℂ) = 4 by norm_num, map_prod, map_prod]
    have hn1 : ∏ j : Fin n, Complex.normSq (θ j (y j)) =
        ∏ j : Fin n, (if y j then Complex.normSq (θ j true) else 1 - Complex.normSq (θ j true)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      cases y j
      · simp [h1mp j]
      · simp
    have hn0 : ∏ j : Fin n, Complex.normSq (star (θ j false)) =
        ∏ j : Fin n, (1 - Complex.normSq (θ j true)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.normSq_conj, h1mp j]
    rw [hn1, hn0]; ring

/-- **Rosenthal (`ITCS '21`, Corollary 4.6):** When `P0 = ∏_j (1 - p_j) ≤ 1 / 4` (the "nice"
condition), the all-zeros probability `(1 - 2 P0)²` splits as the valid convex combination
`(1 - 4 P0) + (4 P0) * P0`. -/
theorem rosenthal21_cor46_nice_convex (P0 : ℝ) (h0 : 0 ≤ P0) (h1 : P0 ≤ 1 / 4) :
    (1 - 2 * P0) ^ 2 = (1 - 4 * P0) + (4 * P0) * P0 ∧ 0 ≤ 1 - 4 * P0 ∧ 0 ≤ 4 * P0 :=
  ⟨by ring, by linarith, by linarith⟩

/-- **Rosenthal (`ITCS '21`, Theorem 4.1 / Theorem 1.1) Depth-2 Approximate Nekomata Parameters:**
For every `n ≥ 1` and `ε ∈ (0, 1]`, setting `ε' = (2 / 3) ε`,
`M = ⌈(ln 2 / 4) * (ln 2 * n / ε')^n⌉ + 1`, and `δ = ((1 - 2^{-1 / (2M)}) / 2)^{1 / n}` yields a
nice (`δ^n < 1 / 4`) depth-2 `n × (M + 1)` grid parameter tuple whose all-zeros probability is
exactly `(1 - 2 δ^n)^{2M} = 1 / 2` and bad-column union bound is at most `ε' = (2 / 3) ε`. -/
theorem rosenthal21_thm41_depth2_nekomata_params {n : Nat} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) :
    let ε' : ℝ := (2 / 3) * ε
    let M : Nat := Nat.ceil ((Real.log 2 / 4) * (Real.log 2 * (n : ℝ) / ε') ^ n) + 1
    let δ : ℝ := ((1 - (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ)))) / 2) ^ ((1 : ℝ) / (n : ℝ))
    0 < δ ∧ δ < 1 ∧ δ ^ n < 1 / 4 ∧
    (1 - 2 * δ ^ n) ^ (2 * M) = 1 / 2 ∧
    (M : ℝ) * (1 - (1 - 2 * δ ^ n) ^ 2 - 4 * δ ^ n * (1 - δ) ^ n) ≤ ε' := by
  dsimp only
  set ε' : ℝ := (2 / 3) * ε
  set M : Nat := Nat.ceil ((Real.log 2 / 4) * (Real.log 2 * (n : ℝ) / ε') ^ n) + 1
  set r : ℝ := (1 - (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ)))) / 2
  set δ : ℝ := r ^ ((1 : ℝ) / (n : ℝ))
  have hε'_pos : 0 < ε' := by positivity
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_lt1 : (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ))) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hpow_gt_half : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ))) := by
    have hlt1 : (1 : ℝ) / (2 * (M : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge1]
    calc
      (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ))) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hlt1
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt_quarter : r < 1 / 4 := by dsimp only [r]; linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hr_pos _
  have hδ_lt1 : δ < 1 := Real.rpow_lt_one (le_of_lt hr_pos) (by linarith) (by positivity)
  have hδn_eq : δ ^ n = r := by
    rw [← Real.rpow_natCast, show δ = r ^ ((1 : ℝ) / (n : ℝ)) from rfl,
      ← Real.rpow_mul (le_of_lt hr_pos), one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
  have h1m2r : 1 - 2 * r = (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ))) := by dsimp only [r]; ring
  have hprob_half : (1 - 2 * δ ^ n) ^ (2 * M) = 1 / 2 := by
    rw [hδn_eq, h1m2r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : (1 : ℝ) / (2 * (M : ℝ)) * ((2 * M : Nat) : ℝ) = 1 := by
      push_cast; field_simp [ne_of_gt hM_pos]
    rw [h1, Real.rpow_one]
  have hr_le_log : r ≤ Real.log 2 / (4 * (M : ℝ)) := by
    have hpow_le : (1 / 2 : ℝ) ≤ Real.exp (-(4 * (M : ℝ) * r)) := by
      calc
        (1 / 2 : ℝ) = (1 - 2 * r) ^ (2 * M) := by rw [← hδn_eq]; exact hprob_half.symm
        _ ≤ (Real.exp (-(2 * r))) ^ (2 * M) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(2 * r))]) _
        _ = Real.exp ((2 * M : Nat) * (-(2 * r))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(4 * (M : ℝ) * r)) := by congr 1; push_cast; ring
    have hlog := Real.log_le_log (by norm_num) hpow_le
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    rw [le_div_iff₀ (by positivity)]; linarith
  have hbern_all : ∀ k : Nat, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ']
        have hstep : 1 - ((k + 1 : Nat) : ℝ) * δ ≤ (1 - δ) * (1 - (k : ℝ) * δ) := by
          have hdiff : (1 - δ) * (1 - (k : ℝ) * δ) - (1 - ((k + 1 : Nat) : ℝ) * δ) =
              (k : ℝ) * δ ^ 2 := by push_cast; ring
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]
        exact hstep.trans (mul_le_mul_of_nonneg_left ih (by linarith))
  have hbern : 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := hbern_all n
  have hbad_col : (M : ℝ) * (1 - (1 - 2 * δ ^ n) ^ 2 - 4 * δ ^ n * (1 - δ) ^ n) ≤
      4 * (M : ℝ) * (n : ℝ) * δ ^ (n + 1) := by
    have halg : 1 - (1 - 2 * δ ^ n) ^ 2 - 4 * δ ^ n * (1 - δ) ^ n =
        4 * δ ^ n * (1 - δ ^ n - (1 - δ) ^ n) := by ring
    rw [halg]
    have hinner : 1 - δ ^ n - (1 - δ) ^ n ≤ (n : ℝ) * δ := by
      linarith [pow_nonneg (le_of_lt hδ_pos) n]
    calc
      (M : ℝ) * (4 * δ ^ n * (1 - δ ^ n - (1 - δ) ^ n))
        ≤ (M : ℝ) * (4 * δ ^ n * ((n : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (le_of_lt hM_pos)
      _ = 4 * (M : ℝ) * (n : ℝ) * δ ^ (n + 1) := by rw [pow_succ]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_ge : (Real.log 2 / 4) * (Real.log 2 * (n : ℝ) / ε') ^ n ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith)
  have h4M_bound : Real.log 2 / (4 * (M : ℝ)) ≤ (ε' / (Real.log 2 * (n : ℝ))) ^ n := by
    rw [div_le_iff₀ (by positivity)]
    have hinv : (Real.log 2 * (n : ℝ) / ε') ^ n * (ε' / (Real.log 2 * (n : ℝ))) ^ n = 1 := by
      rw [← mul_pow]
      have h1 : Real.log 2 * (n : ℝ) / ε' * (ε' / (Real.log 2 * (n : ℝ))) = 1 := by
        field_simp [ne_of_gt hε'_pos, ne_of_gt hlog2_pos, ne_of_gt hn_pos]
      rw [h1, one_pow]
    have hstep := mul_le_mul_of_nonneg_right hM_ge
      (pow_nonneg (div_nonneg (le_of_lt hε'_pos)
        (mul_nonneg (le_of_lt hlog2_pos) (le_of_lt hn_pos))) n)
    have h4 : 4 * ((Real.log 2 / 4) * (Real.log 2 * (n : ℝ) / ε') ^ n *
        (ε' / (Real.log 2 * (n : ℝ))) ^ n) = Real.log 2 := by
      calc
        4 * (Real.log 2 / 4 * (Real.log 2 * (n : ℝ) / ε') ^ n *
            (ε' / (Real.log 2 * (n : ℝ))) ^ n)
          = Real.log 2 * ((Real.log 2 * (n : ℝ) / ε') ^ n * (ε' / (Real.log 2 * (n : ℝ))) ^ n) := by
              ring
        _ = Real.log 2 := by rw [hinv, mul_one]
    linarith
  have hδ_le_eps : δ ≤ ε' / (Real.log 2 * (n : ℝ)) := by
    have hpow : δ ^ n ≤ (ε' / (Real.log 2 * (n : ℝ))) ^ n := by
      rw [hδn_eq]; exact hr_le_log.trans h4M_bound
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : n ≠ 0)]
  have hfinal : 4 * (M : ℝ) * (n : ℝ) * δ ^ (n + 1) ≤ ε' := by
    have h4Mr : 4 * (M : ℝ) * δ ^ n ≤ Real.log 2 := by
      rw [hδn_eq]
      have h1 := (le_div_iff₀ (show (0 : ℝ) < 4 * (M : ℝ) by positivity)).mp hr_le_log
      linarith
    calc
      4 * (M : ℝ) * (n : ℝ) * δ ^ (n + 1)
        = (4 * (M : ℝ) * δ ^ n) * ((n : ℝ) * δ) := by rw [pow_succ]; ring
      _ ≤ Real.log 2 * ((n : ℝ) * (ε' / (Real.log 2 * (n : ℝ)))) :=
          mul_le_mul h4Mr
            (mul_le_mul_of_nonneg_left hδ_le_eps (le_of_lt hn_pos)) (by positivity) (le_of_lt hlog2_pos)
      _ = ε' := by field_simp [ne_of_gt hlog2_pos, ne_of_gt hn_pos]
  exact ⟨hδ_pos, hδ_lt1, by rwa [hδn_eq], hprob_half, hbad_col.trans hfinal⟩

/-- **Rosenthal (`ITCS '21`, Theorem 1.1 + Corollary 1.2 + Theorem 3.1):** Composing any depth-`d`
`QAC` circuit achieving `(1 - ε)`-approximate `n`-nekomata fidelity (`Theorem 4.1` supplies `d = 2`,
size `exp(O(n log(n / ε)))`) with `rosenthal21_thm31_nekomata_to_clean_parity` produces a
depth-`(4d + 3)` (`11` from depth-`2` nekomata; tightened to `d ≥ 7` via `Fig. 8` of `Cor 1.2`)
`QAC` circuit computing `(1 - 64 ε)`-approximate `(n + 1)`-qubit clean parity. -/
theorem rosenthal21_thm11_cor12_approx_parity_ub {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (C : QACCircuit a) {ν : QState a} (hν : IsNekomataState hn ν)
    {ε : ℝ} (hε : 1 - ε ≤ (qInner ν (C.evalOp *ᵥ qKet (fun _ => false))).re) :
    let D := nekomataParityCircuit hn C
    D.depth = 4 * C.depth + 3 ∧
    D.size = 4 * C.size + 2 * n + 1 ∧
    ∀ Φ : (Fin n → Bool) × Bool → ℂ,
      (∑ p : (Fin n → Bool) × Bool, Complex.normSq (Φ p)) = 1 →
      1 - 64 * ε ≤ fidelity (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ)
        (idealCleanParityOut n a Φ) := by
  have h := rosenthal21_thm31_nekomata_to_clean_parity hn hn1 C hν hε
  exact ⟨h.1, h.2.1, fun Φ hΦ => (h.2.2 Φ hΦ).2.2⟩

private lemma hasDerivAt_le_on_Ici {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, a ≤ t → 0 ≤ f' t) :
    ∀ t, a ≤ t → f a ≤ f t := fun t ht =>
  monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hd u).deriv]; exact hnn u (le_of_lt (by simpa [interior_Ici] using hu)))
    (Set.mem_Ici.mpr le_rfl) ht ht

/-- Elementary `exp` calculus core of **Hoeffding's Lemma**: for every `μ ≥ 0` and `s ≥ 0`,
`(1 - μ + μ * exp s) * exp (-μ * s) ≤ exp (s^2 / 8)`. -/
theorem hoeffding_bernoulli_mgf_bound {μ s : ℝ} (hμ0 : 0 ≤ μ) (hs : 0 ≤ s) :
    (1 - μ + μ * Real.exp s) * Real.exp (-(μ * s)) ≤ Real.exp (s ^ 2 / 8) := by
  have hk_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + x) * Real.exp (-x) - (1 - x) * Real.exp x := by
    let k : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
    have hkd : ∀ t : ℝ, HasDerivAt k (t * (Real.exp t - Real.exp (-t))) t := fun t => by
      have h1 : HasDerivAt (fun u => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hall := (h1.mul h2).sub (h3.mul (Real.hasDerivAt_exp t))
      have hfn : ((fun u => 1 + u) * (Real.exp ∘ Neg.neg) -
          ((fun _ => (1 : ℝ)) - id) * Real.exp) = k := by
        funext u; simp [k]
      rw [hfn] at hall
      convert hall using 1; simp only [Function.comp, Pi.sub_apply, id_eq]; ring
    intro x hx
    have h0 : k 0 = 0 := by simp [k]
    rw [← h0]; exact hasDerivAt_le_on_Ici hkd
      (fun t ht => mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))) x hx
  let g : ℝ → ℝ := fun t => (t / 4) * (1 - μ + μ * Real.exp t) - μ * (1 - μ) * (Real.exp t - 1)
  let gp : ℝ → ℝ := fun t => (1 / 4) * (1 - μ) + μ * Real.exp t * (μ - 3 / 4 + t / 4)
  have hgpd : ∀ t : ℝ, HasDerivAt gp (μ * Real.exp t * (μ - 1 / 2 + t / 4)) t := fun t => by
    have h1 := (Real.hasDerivAt_exp t).const_mul μ
    have h2 : HasDerivAt (fun u => μ - 3 / 4 + u / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const (4 : ℝ)).const_add (μ - 3 / 4)
    convert (hasDerivAt_const t ((1 / 4 : ℝ) * (1 - μ))).add (h1.mul h2) using 1; ring
  have hgp_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ gp t := fun t ht => by
    by_cases hhalf : 1 / 2 ≤ μ
    · have h0 : 0 ≤ gp 0 := by
        have : gp 0 = (μ - 1 / 2) ^ 2 := by simp [gp]; ring
        rw [this]; positivity
      exact h0.trans (hasDerivAt_le_on_Ici hgpd
        (fun u hu => mul_nonneg (mul_nonneg hμ0 (le_of_lt (Real.exp_pos u))) (by linarith)) t ht)
    · push Not at hhalf
      let t₀ : ℝ := 2 - 4 * μ
      have hgp_t₀ : 0 ≤ gp t₀ := by
        have hk := mul_nonneg (le_of_lt (Real.exp_pos (1 - 2 * μ))) (hk_nonneg (1 - 2 * μ) (by linarith))
        have he1 : Real.exp (1 - 2 * μ) * Real.exp (-(1 - 2 * μ)) = 1 := by
          rw [← Real.exp_add]; simp
        have he2 : Real.exp (1 - 2 * μ) * Real.exp (1 - 2 * μ) = Real.exp t₀ := by
          rw [← Real.exp_add]; congr 1; dsimp only [t₀]; ring
        have hgp_eq : gp t₀ = (1 / 4) * (1 - μ - μ * Real.exp t₀) := by dsimp only [gp, t₀]; ring
        have hmul : Real.exp (1 - 2 * μ) * ((1 + (1 - 2 * μ)) * Real.exp (-(1 - 2 * μ)) -
            (1 - (1 - 2 * μ)) * Real.exp (1 - 2 * μ)) = 2 * (1 - μ - μ * Real.exp t₀) := by
          calc
            _ = (1 + (1 - 2 * μ)) * (Real.exp (1 - 2 * μ) * Real.exp (-(1 - 2 * μ))) -
                (1 - (1 - 2 * μ)) * (Real.exp (1 - 2 * μ) * Real.exp (1 - 2 * μ)) := by ring
            _ = 2 * (1 - μ - μ * Real.exp t₀) := by rw [he1, he2]; ring
        rw [hgp_eq]; linarith
      by_cases hle : t ≤ t₀
      · have hanti : AntitoneOn gp (Set.Icc 0 t₀) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀)
            (fun u _ => (hgpd u).continuousAt.continuousWithinAt)
            (fun u _ => (hgpd u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [(hgpd u).deriv]
              have hu' : 0 < u ∧ u < t₀ := by simpa [interior_Icc] using hu
              have hu_le : u ≤ t₀ := le_of_lt hu'.2
              have hfac : μ - 1 / 2 + u / 4 ≤ 0 := by dsimp only [t₀] at hu_le; linarith
              exact mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg hμ0 (le_of_lt (Real.exp_pos u))) hfac)
        have ht0_nn : (0 : ℝ) ≤ t₀ := by dsimp only [t₀]; linarith
        exact hgp_t₀.trans (hanti ⟨ht, hle⟩ ⟨ht0_nn, le_rfl⟩ hle)
      · push Not at hle
        exact hgp_t₀.trans (hasDerivAt_le_on_Ici hgpd
          (fun u hu => mul_nonneg (mul_nonneg hμ0 (le_of_lt (Real.exp_pos u)))
            (by dsimp only [t₀] at hu; linarith)) t (le_of_lt hle))
  have hgd : ∀ t : ℝ, HasDerivAt g (gp t) t := fun t => by
    have h1 : HasDerivAt (fun u => u / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const (4 : ℝ)
    have h2 := ((Real.hasDerivAt_exp t).const_mul μ).const_add (1 - μ)
    have h3 := ((Real.hasDerivAt_exp t).sub_const 1).const_mul (μ * (1 - μ))
    convert (h1.mul h2).sub h3 using 1; dsimp only [gp]; ring
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht => by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]; exact hasDerivAt_le_on_Ici hgd hgp_nn t ht
  let h : ℝ → ℝ := fun t => -(Real.exp (-(μ * t + t ^ 2 / 8)) * (1 - μ + μ * Real.exp t))
  have hhd : ∀ t : ℝ, HasDerivAt h (Real.exp (-(μ * t + t ^ 2 / 8)) * g t) t := fun t => by
    have ha : HasDerivAt (fun u => μ * u) μ t := by simpa using (hasDerivAt_id t).const_mul μ
    have hb : HasDerivAt (fun u => u ^ 2 / 8) (t / 4) t := by
      convert ((hasDerivAt_pow 2 t).div_const (8 : ℝ)) using 1; ring
    have h1 := (Real.hasDerivAt_exp (-(μ * t + t ^ 2 / 8))).comp t (ha.add hb).neg
    have h2 := ((Real.hasDerivAt_exp t).const_mul μ).const_add (1 - μ)
    have hmul := (h1.mul h2).neg
    have hfn : (-(Real.exp ∘ (-((fun u => μ * u) + fun u => u ^ 2 / 8)) *
        fun u => 1 - μ + μ * Real.exp u)) = h := by
      funext u; simp [h]
    rw [hfn] at hmul
    convert hmul using 1
    simp only [g, Function.comp, Pi.neg_apply, Pi.add_apply]; ring
  have hs_le : Real.exp (-(μ * s + s ^ 2 / 8)) * (1 - μ + μ * Real.exp s) ≤ 1 := by
    have h0 : h 0 ≤ h s := hasDerivAt_le_on_Ici hhd
      (fun u hu => mul_nonneg (le_of_lt (Real.exp_pos _)) (hg_nn u hu)) s hs
    have hh0 : h 0 = -1 := by simp [h]
    rw [hh0] at h0
    dsimp only [h] at h0
    linarith
  have hcomb : Real.exp (-(μ * s + s ^ 2 / 8)) * Real.exp (s ^ 2 / 8) = Real.exp (-(μ * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 - μ + μ * Real.exp s) * Real.exp (-(μ * s))
      = (Real.exp (-(μ * s + s ^ 2 / 8)) * (1 - μ + μ * Real.exp s)) * Real.exp (s ^ 2 / 8) := by
          rw [← hcomb]; ring
    _ ≤ 1 * Real.exp (s ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hs_le (le_of_lt (Real.exp_pos (s ^ 2 / 8)))
    _ = Real.exp (s ^ 2 / 8) := one_mul _

/-- **Hoeffding's MGF Lemma on any finite probability space:** For `0 ≤ Z ω ≤ 1` under weights
`w ω ≥ 0` summing to `1` and mean `μ = ∑ ω, w ω * Z ω`,
`∑ ω, w ω * exp (s * (Z ω - μ)) ≤ exp (s^2 / 8)` for all `s ≥ 0`. -/
theorem hoeffding_finite_mgf_bound {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    let μ : ℝ := ∑ ω, w ω * Z ω
    ∑ ω, w ω * Real.exp (s * (Z ω - μ)) ≤ Real.exp (s ^ 2 / 8) := by
  dsimp only
  set μ : ℝ := ∑ ω, w ω * Z ω
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (hZ0 ω)
  have hμ1 : μ ≤ 1 := (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hZ1 ω) (hw0 ω)).trans (by simp [hw1])
  have hconv : ∀ ω : Ω, Real.exp (s * Z ω) ≤ (1 - Z ω) + Z ω * Real.exp s := fun ω => by
    rw [mul_comm s (Z ω)]
    simpa [smul_eq_mul, Real.exp_zero] using
      convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s) (sub_nonneg.mpr (hZ1 ω)) (hZ0 ω) (by ring)
  have hsum_le : ∑ ω, w ω * Real.exp (s * Z ω) ≤ 1 - μ + μ * Real.exp s := by
    calc
      ∑ ω, w ω * Real.exp (s * Z ω)
        ≤ ∑ ω, w ω * ((1 - Z ω) + Z ω * Real.exp s) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hconv ω) (hw0 ω)
      _ = (∑ ω, w ω) - μ + μ * Real.exp s := by
            have h1 : ∀ ω, w ω * ((1 - Z ω) + Z ω * Real.exp s) =
                w ω - w ω * Z ω + (w ω * Z ω) * Real.exp s := fun ω => by ring
            rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 - μ + μ * Real.exp s := by rw [hw1]
  have hfact : ∑ ω, w ω * Real.exp (s * (Z ω - μ)) =
      (∑ ω, w ω * Real.exp (s * Z ω)) * Real.exp (-(μ * s)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfact]
  exact (mul_le_mul_of_nonneg_right hsum_le (le_of_lt (Real.exp_pos _))).trans
    (hoeffding_bernoulli_mgf_bound hμ0 hs)

private theorem single_coord_holder_r {α ι : Type*} [Fintype α] [DecidableEq ι]
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (J : Finset ι) (r : Nat) (hr : 1 ≤ r) (hJr : J.card ≤ r)
    (g : ι → α → ℝ) (hg0 : ∀ j ∈ J, ∀ a, 0 ≤ g j a) :
    ∑ a : α, w a * ∏ j ∈ J, g j a ≤
      ∏ j ∈ J, (∑ a : α, w a * (g j a) ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let N : ι → ℝ := fun j => (∑ a : α, w a * (g j a) ^ r) ^ ((1 : ℝ) / (r : ℝ))
  have hN_nn : ∀ j ∈ J, 0 ≤ N j := fun j hj =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (pow_nonneg (hg0 j hj a) r)) _
  by_cases hzero : ∃ j₀ ∈ J, N j₀ = 0
  · obtain ⟨j₀, hj₀, hNj₀⟩ := hzero
    have hsum0 : ∑ a : α, w a * (g j₀ a) ^ r = 0 := by
      have hnn : 0 ≤ ∑ a : α, w a * (g j₀ a) ^ r :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (pow_nonneg (hg0 j₀ hj₀ a) r)
      by_contra hne
      exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne hnn (Ne.symm hne)) ((1 : ℝ) / (r : ℝ))) hNj₀
    have hlhs0 : ∑ a : α, w a * ∏ j ∈ J, g j a = 0 := Finset.sum_eq_zero fun a _ => by
      have hterm0 : w a * (g j₀ a) ^ r = 0 := le_antisymm
        (hsum0 ▸ Finset.single_le_sum (fun b _ => mul_nonneg (hw0 b) (pow_nonneg (hg0 j₀ hj₀ b) r))
          (Finset.mem_univ a))
        (mul_nonneg (hw0 a) (pow_nonneg (hg0 j₀ hj₀ a) r))
      rcases mul_eq_zero.mp hterm0 with hwa | hpow0
      · simp [hwa]
      · rw [Finset.prod_eq_zero hj₀ (eq_zero_of_pow_eq_zero hpow0), mul_zero]
    rw [hlhs0]; exact Finset.prod_nonneg hN_nn
  · push Not at hzero
    have hN_pos : ∀ j ∈ J, 0 < N j := fun j hj => lt_of_le_of_ne (hN_nn j hj) (Ne.symm (hzero j hj))
    have hprodN_pos : 0 < ∏ j ∈ J, N j := Finset.prod_pos hN_pos
    have hpt : ∀ a : α, ∏ j ∈ J, (g j a / N j) ≤
        (∑ j ∈ J, ((1 : ℝ) / (r : ℝ)) * (g j a / N j) ^ r) + (1 - (J.card : ℝ) / (r : ℝ)) := fun a => by
      let S : Finset (Option ι) := insert none (J.image some)
      let wt : Option ι → ℝ := Option.rec (1 - (J.card : ℝ) / (r : ℝ)) (fun _ => (1 : ℝ) / (r : ℝ))
      let z : Option ι → ℝ := Option.rec 1 (fun j => (g j a / N j) ^ r)
      have hnone : none ∉ J.image some := by simp
      have hwt_nn : ∀ o ∈ S, 0 ≤ wt o := fun o ho => by
        rcases Finset.mem_insert.mp ho with rfl | hmem
        · have : (J.card : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hJr)
          dsimp only [wt]; linarith
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem; dsimp only [wt]; positivity
      have hwt_sum : ∑ o ∈ S, wt o = 1 := by
        rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simp [wt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hz_nn : ∀ o ∈ S, 0 ≤ z o := fun o ho => by
        rcases Finset.mem_insert.mp ho with rfl | hmem
        · norm_num [z]
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
          exact pow_nonneg (div_nonneg (hg0 j hj a) (le_of_lt (hN_pos j hj))) r
      have ham := Real.geom_mean_le_arith_mean_weighted S wt z hwt_nn hwt_sum hz_nn
      have hlhs : ∏ o ∈ S, z o ^ wt o = ∏ j ∈ J, (g j a / N j) := by
        rw [Finset.prod_insert hnone, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
        simp only [z, wt, Real.one_rpow, one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hg0 j hj a) (le_of_lt (hN_pos j hj))),
          mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]
      have hrhs : ∑ o ∈ S, wt o * z o =
          (∑ j ∈ J, ((1 : ℝ) / (r : ℝ)) * (g j a / N j) ^ r) + (1 - (J.card : ℝ) / (r : ℝ)) := by
        rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simp only [z, wt, mul_one]; ring
      rwa [hlhs, hrhs] at ham
    have hnorm1 : ∀ j ∈ J, ∑ a : α, w a * (g j a / N j) ^ r = 1 := fun j hj => by
      have hNr : (N j) ^ r = ∑ a : α, w a * (g j a) ^ r := by
        dsimp only [N]
        rw [← Real.rpow_natCast, ← Real.rpow_mul
          (Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (pow_nonneg (hg0 j hj a) r)),
          one_div_mul_cancel (ne_of_gt hr_pos), Real.rpow_one]
      calc
        ∑ a : α, w a * (g j a / N j) ^ r
          = (∑ a : α, w a * (g j a) ^ r) / (N j) ^ r := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by rw [div_pow, mul_div_assoc]
        _ = 1 := by rw [← hNr, div_self (ne_of_gt (pow_pos (hN_pos j hj) r))]
    have havg : ∑ a : α, w a * ∏ j ∈ J, (g j a / N j) ≤ 1 := by
      calc
        ∑ a : α, w a * ∏ j ∈ J, (g j a / N j)
          ≤ ∑ a : α, w a * ((∑ j ∈ J, ((1 : ℝ) / (r : ℝ)) * (g j a / N j) ^ r) +
              (1 - (J.card : ℝ) / (r : ℝ))) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hw0 a)
        _ = (∑ j ∈ J, ((1 : ℝ) / (r : ℝ)) * ∑ a : α, w a * (g j a / N j) ^ r) +
            (1 - (J.card : ℝ) / (r : ℝ)) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, hw1,
                one_mul]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        _ = (∑ _j ∈ J, ((1 : ℝ) / (r : ℝ)) * 1) + (1 - (J.card : ℝ) / (r : ℝ)) := by
              congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hnorm1 j hj]
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hscale : ∑ a : α, w a * ∏ j ∈ J, g j a =
        (∏ j ∈ J, N j) * ∑ a : α, w a * ∏ j ∈ J, (g j a / N j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.prod_div_distrib]; field_simp [ne_of_gt hprodN_pos]
    rw [hscale]
    exact (mul_le_mul_of_nonneg_left havg (le_of_lt hprodN_pos)).trans (le_of_eq (mul_one _))

/-- **Finner's Generalized Hölder Inequality on Finite Product Spaces (`r`-uniform form):**
For independent finite random variables `X_0, ..., X_{m-1}` with probability weights `w i` and
nonnegative functions `f_0, ..., f_{n-1}` where `f_j` depends only on coordinates `S_j ⊆ Fin m`
and every coordinate `i` lies in at most `r ≥ 1` sets `S_j`,
`E[∏_j f_j] ≤ ∏_j (E[f_j^r])^{1/r}`. -/
theorem finner_product_ineq :
    ∀ {m n : Nat} (A : Fin m → Nat) (w : ∀ i : Fin m, Fin (A i) → ℝ)
      (_hw0 : ∀ i a, 0 ≤ w i a) (_hw1 : ∀ i, ∑ a : Fin (A i), w i a = 1)
      (S : Fin n → Finset (Fin m)) (r : Nat) (_hr : 1 ≤ r)
      (_hread : ∀ i : Fin m, (Finset.univ.filter (fun j : Fin n => i ∈ S j)).card ≤ r)
      (f : Fin n → (∀ i : Fin m, Fin (A i)) → ℝ)
      (_hf0 : ∀ j ω, 0 ≤ f j ω)
      (_hdep : ∀ j ω₁ ω₂, (∀ i ∈ S j, ω₁ i = ω₂ i) → f j ω₁ = f j ω₂),
      ∑ ω : ∀ i : Fin m, Fin (A i), (∏ i : Fin m, w i (ω i)) * (∏ j : Fin n, f j ω) ≤
        ∏ j : Fin n,
          (∑ ω : ∀ i : Fin m, Fin (A i),
            (∏ i : Fin m, w i (ω i)) * (f j ω) ^ r) ^ ((1 : ℝ) / (r : ℝ))
  | 0, n, A, w, _, _, _, r, hr, _, f, hf0, _ => by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
      refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf0 j default),
        mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]
  | m + 1, n, A, w, hw0, hw1, S, r, hr, hread, f, hf0, hdep => by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      let A' : Fin m → Nat := fun i => A i.castSucc
      let w' : ∀ i : Fin m, Fin (A' i) → ℝ := fun i => w i.castSucc
      let ext : (∀ i : Fin m, Fin (A' i)) → Fin (A (Fin.last m)) → (∀ i : Fin (m + 1), Fin (A i)) :=
        fun ω' a => Fin.snoc ω' a
      let hequiv : (∀ i : Fin (m + 1), Fin (A i)) ≃
          ((∀ i : Fin m, Fin (A' i)) × Fin (A (Fin.last m))) :=
        { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last m))
          invFun := fun p => ext p.1 p.2
          left_inv := fun ω => by funext i; refine Fin.lastCases (by simp [ext]) (fun _ => by simp [ext]) i
          right_inv := fun p => by ext <;> simp [ext] }
      have hsum_split : ∀ F : (∀ i : Fin (m + 1), Fin (A i)) → ℝ,
          ∑ ω : ∀ i : Fin (m + 1), Fin (A i), F ω =
          ∑ ω' : ∀ i : Fin m, Fin (A' i), ∑ a : Fin (A (Fin.last m)), F (ext ω' a) := fun F => by
        rw [Fintype.sum_equiv hequiv F (fun p => F (hequiv.symm p))
          (fun ω => congrArg F (hequiv.symm_apply_apply ω).symm)]
        simpa [hequiv] using Fintype.sum_prod_type
          (fun p : (∀ i : Fin m, Fin (A' i)) × Fin (A (Fin.last m)) => F (hequiv.symm p))
      have hprod_w : ∀ ω' a,
          ∏ i : Fin (m + 1), w i (ext ω' a i) = (∏ i : Fin m, w' i (ω' i)) * w (Fin.last m) a :=
        fun ω' a => by rw [Fin.prod_univ_castSucc]; simp [ext, w']
      let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => Fin.last m ∈ S j)
      let g' : Fin n → (∀ i : Fin m, Fin (A' i)) → ℝ := fun j ω' =>
        (∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * (f j (ext ω' a)) ^ r) ^ ((1 : ℝ) / (r : ℝ))
      let S' : Fin n → Finset (Fin m) := fun j =>
        Finset.univ.filter (fun i : Fin m => i.castSucc ∈ S j)
      have hinner : ∀ ω' : ∀ i : Fin m, Fin (A' i),
          ∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * ∏ j : Fin n, f j (ext ω' a) ≤
            ∏ j : Fin n, g' j ω' := fun ω' => by
        have hconst : ∀ j ∉ J, ∀ a₁ a₂, f j (ext ω' a₁) = f j (ext ω' a₂) := fun j hj a₁ a₂ =>
          hdep j _ _ fun i hi => Fin.lastCases (fun hl =>
            absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl⟩) hj) (fun _ => by simp [ext]) i hi
        by_cases hA_emp : IsEmpty (Fin (A (Fin.last m)))
        · have h0 := hw1 (Fin.last m); simp at h0
        · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hA_emp
          have hsplit_prod : ∀ a : Fin (A (Fin.last m)),
              ∏ j : Fin n, f j (ext ω' a) =
                (∏ j ∈ Jᶜ, f j (ext ω' a₀)) * (∏ j ∈ J, f j (ext ω' a)) := fun a => by
            rw [← Finset.prod_mul_prod_compl J (fun j => f j (ext ω' a)), mul_comm]
            congr 1; exact Finset.prod_congr rfl fun j hj => hconst j (Finset.mem_compl.mp hj) a a₀
          have hg'_compl : ∀ j ∈ Jᶜ, g' j ω' = f j (ext ω' a₀) := fun j hj => by
            dsimp only [g']
            have hsum_eq : ∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * (f j (ext ω' a)) ^ r =
                (f j (ext ω' a₀)) ^ r := by
              rw [Finset.sum_congr rfl fun a _ => by rw [hconst j (Finset.mem_compl.mp hj) a a₀],
                ← Finset.sum_mul, hw1 (Fin.last m), one_mul]
            rw [hsum_eq, ← Real.rpow_natCast, ← Real.rpow_mul (hf0 j _),
              mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]
          have hhold := single_coord_holder_r (w (Fin.last m)) (hw0 (Fin.last m))
            (hw1 (Fin.last m)) J r hr (hread (Fin.last m))
            (fun j a => f j (ext ω' a)) (fun j _ a => hf0 j _)
          calc
            ∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * ∏ j : Fin n, f j (ext ω' a)
              = (∏ j ∈ Jᶜ, f j (ext ω' a₀)) *
                ∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * ∏ j ∈ J, f j (ext ω' a) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hsplit_prod a]; ring
            _ ≤ (∏ j ∈ Jᶜ, f j (ext ω' a₀)) * ∏ j ∈ J, g' j ω' :=
                  mul_le_mul_of_nonneg_left hhold (Finset.prod_nonneg fun j _ => hf0 j _)
            _ = (∏ j ∈ Jᶜ, g' j ω') * ∏ j ∈ J, g' j ω' := by
                  congr 1; exact Finset.prod_congr rfl fun j hj => (hg'_compl j hj).symm
            _ = ∏ j : Fin n, g' j ω' := by
                  rw [mul_comm]; exact Finset.prod_mul_prod_compl J (fun j => g' j ω')
      have hread' : ∀ i : Fin m, (Finset.univ.filter (fun j : Fin n => i ∈ S' j)).card ≤ r := fun i => by
        have heq : Finset.univ.filter (fun j : Fin n => i ∈ S' j) =
            Finset.univ.filter (fun j : Fin n => i.castSucc ∈ S j) := by ext j; simp [S']
        rw [heq]; exact hread i.castSucc
      have hih := finner_product_ineq A' w' (fun i a => hw0 i.castSucc a)
        (fun i => hw1 i.castSucc) S' r hr hread' g'
        (fun j ω' => Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hw0 (Fin.last m) a) (pow_nonneg (hf0 j _) r)) _)
        (fun j ω₁' ω₂' heq => by
          dsimp only [g']; congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 2
          exact hdep j _ _ fun i hi => Fin.lastCases (fun _ => by simp [ext])
            (fun k hk => by simp only [ext, Fin.snoc_castSucc]; exact heq k (Finset.mem_filter.mpr
              ⟨Finset.mem_univ k, hk⟩)) i hi)
      have hstep1 : ∑ ω : ∀ i : Fin (m + 1), Fin (A i),
            (∏ i : Fin (m + 1), w i (ω i)) * (∏ j : Fin n, f j ω) ≤
          ∑ ω' : ∀ i : Fin m, Fin (A' i), (∏ i : Fin m, w' i (ω' i)) * (∏ j : Fin n, g' j ω') := by
        rw [hsum_split]; refine Finset.sum_le_sum fun ω' _ => ?_
        calc
          ∑ a : Fin (A (Fin.last m)), (∏ i : Fin (m + 1), w i (ext ω' a i)) *
              ∏ j : Fin n, f j (ext ω' a)
            = (∏ i : Fin m, w' i (ω' i)) *
              ∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * ∏ j : Fin n, f j (ext ω' a) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hprod_w ω' a]; ring
          _ ≤ (∏ i : Fin m, w' i (ω' i)) * ∏ j : Fin n, g' j ω' :=
                mul_le_mul_of_nonneg_left (hinner ω') (Finset.prod_nonneg fun i _ => hw0 i.castSucc (ω' i))
      refine hstep1.trans (hih.trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)))
      congr 1; rw [hsum_split]; refine Finset.sum_congr rfl fun ω' _ => ?_
      have hpow : (g' j ω') ^ r =
          ∑ a : Fin (A (Fin.last m)), w (Fin.last m) a * (f j (ext ω' a)) ^ r := by
        dsimp only [g']
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hw0 (Fin.last m) a) (pow_nonneg (hf0 j _) r)),
          one_div_mul_cancel (ne_of_gt hr_pos), Real.rpow_one]
      rw [hpow, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hprod_w ω' a]; ring

/-- **Gavinsky–Lovett–Saks–Srinivasan (`RSA '15`, `doi:10.1002/rsa.20532`, Theorem 4.8):**
For any `read-r` family `(Y_0, ..., Y_{n-1})` with values in `[0, 1]` over independent finite
random variables `(X_0, ..., X_{m-1})` (`r ≥ 1`, mean `μ = ∑_j E[Y_j]`) and any `ε ≥ 0`,
1. Upper tail: `P(∑_j Y_j ≥ μ + ε n) ≤ exp(-2 ε^2 n / r)`;
2. Lower tail: `P(∑_j Y_j ≤ μ - ε n) ≤ exp(-2 ε^2 n / r)`. -/
theorem glss15_thm48_read_r_concentration {m n : Nat} (A : Fin m → Nat)
    (w : ∀ i : Fin m, Fin (A i) → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a : Fin (A i), w i a = 1)
    (S : Fin n → Finset (Fin m)) (r : Nat) (hr : 1 ≤ r)
    (hread : ∀ i : Fin m, (Finset.univ.filter (fun j : Fin n => i ∈ S j)).card ≤ r)
    (Y : Fin n → (∀ i : Fin m, Fin (A i)) → ℝ)
    (hY0 : ∀ j ω, 0 ≤ Y j ω) (hY1 : ∀ j ω, Y j ω ≤ 1)
    (hdep : ∀ j ω₁ ω₂, (∀ i ∈ S j, ω₁ i = ω₂ i) → Y j ω₁ = Y j ω₂)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let P : (∀ i : Fin m, Fin (A i)) → ℝ := fun ω => ∏ i : Fin m, w i (ω i)
    let μ : ℝ := ∑ j : Fin n, ∑ ω, P ω * Y j ω
    (∑ ω with μ + ε * (n : ℝ) ≤ ∑ j : Fin n, Y j ω, P ω) ≤
      Real.exp (-2 * ε ^ 2 * (n : ℝ) / (r : ℝ)) ∧
    (∑ ω with ∑ j : Fin n, Y j ω ≤ μ - ε * (n : ℝ), P ω) ≤
      Real.exp (-2 * ε ^ 2 * (n : ℝ) / (r : ℝ)) := by
  dsimp only
  let P : (∀ i : Fin m, Fin (A i)) → ℝ := fun ω => ∏ i : Fin m, w i (ω i)
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => Finset.prod_nonneg fun i _ => hw0 i (ω i)
  have hP1 : ∑ ω : ∀ i : Fin m, Fin (A i), P ω = 1 := by
    simpa [P, hw1] using (Fintype.prod_sum w).symm
  have hupper : ∀ (Z : Fin n → (∀ i : Fin m, Fin (A i)) → ℝ),
      (∀ j ω, 0 ≤ Z j ω) → (∀ j ω, Z j ω ≤ 1) →
      (∀ j ω₁ ω₂, (∀ i ∈ S j, ω₁ i = ω₂ i) → Z j ω₁ = Z j ω₂) →
      (∑ ω with (∑ j : Fin n, ∑ ω', P ω' * Z j ω') + ε * (n : ℝ) ≤ ∑ j : Fin n, Z j ω, P ω) ≤
        Real.exp (-2 * ε ^ 2 * (n : ℝ) / (r : ℝ)) := fun Z hZ0 hZ1 hZdep => by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    let t : ℝ := 4 * ε / (r : ℝ)
    have ht0 : 0 ≤ t := by positivity
    let μj : Fin n → ℝ := fun j => ∑ ω, P ω * Z j ω
    let f : Fin n → (∀ i : Fin m, Fin (A i)) → ℝ := fun j ω => Real.exp (t * (Z j ω - μj j))
    have hfin := finner_product_ineq A w hw0 hw1 S r hr hread f
      (fun _ _ => le_of_lt (Real.exp_pos _)) (fun j _ _ heq => by simp [f, hZdep j _ _ heq])
    have hmgf_j : ∀ j : Fin n,
        (∑ ω, P ω * (f j ω) ^ r) ^ ((1 : ℝ) / (r : ℝ)) ≤ Real.exp ((r : ℝ) * t ^ 2 / 8) := fun j => by
      have hpow_eq : ∀ ω, (f j ω) ^ r = Real.exp (((r : ℝ) * t) * (Z j ω - μj j)) := fun ω => by
        dsimp only [f]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hsum_le : ∑ ω, P ω * (f j ω) ^ r ≤ Real.exp (((r : ℝ) * t) ^ 2 / 8) := by
        simpa [hpow_eq, μj] using hoeffding_finite_mgf_bound P (Z j) hP0 hP1 (hZ0 j) (hZ1 j)
          (mul_nonneg (le_of_lt hr_pos) ht0)
      calc
        (∑ ω, P ω * (f j ω) ^ r) ^ ((1 : ℝ) / (r : ℝ))
          ≤ (Real.exp (((r : ℝ) * t) ^ 2 / 8)) ^ ((1 : ℝ) / (r : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ =>
                mul_nonneg (hP0 ω) (pow_nonneg (le_of_lt (Real.exp_pos _)) r)) hsum_le (by positivity)
        _ = Real.exp ((r : ℝ) * t ^ 2 / 8) := by
              rw [← Real.exp_mul]; congr 1; field_simp [ne_of_gt hr_pos]
    have hmgf_tot : ∑ ω, P ω * Real.exp (t * ((∑ j : Fin n, Z j ω) - ∑ j : Fin n, μj j)) ≤
        Real.exp ((n : ℝ) * ((r : ℝ) * t ^ 2 / 8)) := by
      calc
        ∑ ω, P ω * Real.exp (t * ((∑ j : Fin n, Z j ω) - ∑ j : Fin n, μj j))
          = ∑ ω, P ω * ∏ j : Fin n, f j ω := Finset.sum_congr rfl fun ω _ => by
              dsimp only [f]; rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
        _ ≤ ∏ j : Fin n, (∑ ω, P ω * (f j ω) ^ r) ^ ((1 : ℝ) / (r : ℝ)) := hfin
        _ ≤ ∏ _j : Fin n, Real.exp ((r : ℝ) * t ^ 2 / 8) :=
              Finset.prod_le_prod₀
                (fun j _ => Real.rpow_nonneg (Finset.sum_nonneg fun ω _ =>
                  mul_nonneg (hP0 ω) (pow_nonneg (le_of_lt (Real.exp_pos _)) r)) _)
                (fun j _ => hmgf_j j)
        _ = Real.exp ((n : ℝ) * ((r : ℝ) * t ^ 2 / 8)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    let E : Finset (∀ i : Fin m, Fin (A i)) :=
      Finset.univ.filter fun ω => (∑ j : Fin n, μj j) + ε * (n : ℝ) ≤ ∑ j : Fin n, Z j ω
    have hmarkov : (∑ ω ∈ E, P ω) * Real.exp (t * (ε * (n : ℝ))) ≤
        Real.exp ((n : ℝ) * ((r : ℝ) * t ^ 2 / 8)) := by
      refine le_trans ?_ hmgf_tot
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(Finset.mem_filter.mp hω).2]) ht0))
        (hP0 ω)).trans (Finset.sum_le_univ_sum_of_nonneg fun ω =>
          mul_nonneg (hP0 ω) (le_of_lt (Real.exp_pos _)))
    have hfinal := (le_div_iff₀ (Real.exp_pos _)).mpr hmarkov
    rw [← Real.exp_sub] at hfinal
    have hexp_alg : (n : ℝ) * ((r : ℝ) * t ^ 2 / 8) - t * (ε * (n : ℝ)) =
        -2 * ε ^ 2 * (n : ℝ) / (r : ℝ) := by dsimp only [t]; field_simp [ne_of_gt hr_pos]; ring
    simpa [E, μj, hexp_alg] using hfinal
  refine ⟨hupper Y hY0 hY1 hdep, ?_⟩
  have hlow := hupper (fun j ω => 1 - Y j ω) (fun j ω => by linarith [hY1 j ω])
    (fun j ω => by linarith [hY0 j ω]) (fun j ω₁ ω₂ heq => by simp [hdep j ω₁ ω₂ heq])
  have hfilt : (Finset.univ.filter fun ω : ∀ i : Fin m, Fin (A i) =>
      ∑ j : Fin n, Y j ω ≤ (∑ j : Fin n, ∑ ω', P ω' * Y j ω') - ε * (n : ℝ)) =
      (Finset.univ.filter fun ω : ∀ i : Fin m, Fin (A i) =>
        (∑ j : Fin n, ∑ ω', P ω' * (1 - Y j ω')) + ε * (n : ℝ) ≤ ∑ j : Fin n, (1 - Y j ω)) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hs1 : ∑ j : Fin n, (1 - Y j ω) = (n : ℝ) - ∑ j : Fin n, Y j ω := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hs2 : ∑ j : Fin n, ∑ ω', P ω' * (1 - Y j ω') =
        (n : ℝ) - ∑ j : Fin n, ∑ ω', P ω' * Y j ω' := by
      have ht : ∀ j : Fin n, ∑ ω', P ω' * (1 - Y j ω') = 1 - ∑ ω', P ω' * Y j ω' := fun j => by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hP1]
      rw [Finset.sum_congr rfl fun j _ => ht j, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hs1, hs2]; constructor <;> intro h <;> linarith
  rw [hfilt]; exact hlow

/-- **Rosenthal (`ITCS '21`, Proposition 4.9) Classical-Circuit / `Read-2^d` Nekomata Ceiling:**
If the `n` target bits of a unit state `φ` are distributed as a `{0, 1}`-valued `read-r` family
(e.g., `r = 2^d` for any depth-`d` purely classical circuit on a mono-product state), then
every `n`-nekomata `ν` satisfies `fidelity ν φ ≤ 1 / 2 + exp(-n / (4 * r))`. -/
theorem rosenthal21_prop49_classical_nekomata_ub {n a m : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (φ ν : QState a) (hφ : qNormSq φ = 1) (hν : IsNekomataState hn ν)
    (A : Fin m → Nat) (w : ∀ i : Fin m, Fin (A i) → ℝ)
    (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x : Fin (A i), w i x = 1)
    (S : Fin n → Finset (Fin m)) (r : Nat) (hr : 1 ≤ r)
    (hread : ∀ i : Fin m, (Finset.univ.filter (fun j : Fin n => i ∈ S j)).card ≤ r)
    (Y : Fin n → (∀ i : Fin m, Fin (A i)) → ℝ)
    (hY0 : ∀ j ω, 0 ≤ Y j ω) (hY1 : ∀ j ω, Y j ω ≤ 1)
    (hdep : ∀ j ω₁ ω₂, (∀ i ∈ S j, ω₁ i = ω₂ i) → Y j ω₁ = Y j ω₂)
    (hp0_le : targetZeroProb hn φ ≤ ∑ ω with ∑ j : Fin n, Y j ω ≤ 0, ∏ i : Fin m, w i (ω i))
    (hp1_le : targetOneProb hn φ ≤ ∑ ω with (n : ℝ) ≤ ∑ j : Fin n, Y j ω, ∏ i : Fin m, w i (ω i)) :
    fidelity ν φ ≤ 1 / 2 + Real.exp (-(n : ℝ) / (4 * (r : ℝ))) := by
  let P : (∀ i : Fin m, Fin (A i)) → ℝ := fun ω => ∏ i : Fin m, w i (ω i)
  let μ : ℝ := ∑ j : Fin n, ∑ ω, P ω * Y j ω
  have hglss := glss15_thm48_read_r_concentration A w hw0 hw1 S r hr hread Y hY0 hY1 hdep
    (ε := (1 / 2 : ℝ)) (by norm_num)
  have hexp_eq : -2 * (1 / 2 : ℝ) ^ 2 * (n : ℝ) / (r : ℝ) = -(n : ℝ) / (2 * (r : ℝ)) := by ring
  rw [hexp_eq] at hglss
  have hmin_le : min (targetZeroProb hn φ) (targetOneProb hn φ) ≤
      Real.exp (-(n : ℝ) / (2 * (r : ℝ))) := by
    by_cases hμ : μ ≤ (n : ℝ) / 2
    · refine (min_le_right _ _).trans (hp1_le.trans ?_)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; linarith)
        fun ω _ _ => Finset.prod_nonneg fun i _ => hw0 i (ω i)).trans hglss.1
    · push Not at hμ
      refine (min_le_left _ _).trans (hp0_le.trans ?_)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; linarith)
        fun ω _ _ => Finset.prod_nonneg fun i _ => hw0 i (ω i)).trans hglss.2
  have hrt : Real.sqrt (Real.exp (-(n : ℝ) / (2 * (r : ℝ)))) =
      Real.exp (-(n : ℝ) / (4 * (r : ℝ))) := by rw [← Real.exp_half]; congr 1; ring
  exact (rosenthal21_lem44_nekomata_fidelity_ub hn hn1 φ ν hφ hν).trans
    (add_le_add le_rfl ((Real.sqrt_le_sqrt hmin_le).trans (le_of_eq hrt)))

/-- **Rosenthal (`ITCS '21`, Theorem 1.4 / Theorem 4.2(ii)) Mostly-Classical Two-Stage Coupling:**
Formalizes the exact Eq. (4) two-stage concentration coupling of `Rosenthal '21` Section 4.3:
pairing `read-2^d` concentration in `Z` (`≤ δ₁`) with `read-O(2^d log s)` concentration in `B`
(`≤ δ₂`) off a bad event of probability `≤ δ_bad` yields a fixed `z₀` whose mean traps `W(B, Z)`
within `0.3 n` with failure probability `≤ 2 δ₁ + δ₂ + δ_bad`, hence nekomata fidelity
`≤ 1 / 2 + √(2 δ₁ + δ₂ + δ_bad)` (`≤ 1 / √2 + exp(-Ω(n^{1 - o(1)}))` in amplitude when
`s = exp(o(n))`, `d = O(1)`). -/
theorem rosenthal21_thm14_mostly_classical_ub {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    {β ζ : Type*} [Fintype β] [Fintype ζ] [DecidableEq ζ]
    (pB : β → ℝ) (pZ : ζ → ℝ)
    (hpB0 : ∀ b, 0 ≤ pB b) (hpB1 : ∑ b, pB b = 1)
    (hpZ0 : ∀ z, 0 ≤ pZ z) (hpZ1 : ∑ z, pZ z = 1)
    (W : β → ζ → ℝ) (G : Finset ζ) (δ₁ δ₂ δ_bad : ℝ) (hδ2_nn : 0 ≤ δ₂)
    (hδ1 : ∀ b : β,
      (∑ z with (1 / 10 : ℝ) * (n : ℝ) < |W b z - ∑ z', pZ z' * W b z'|, pZ z) ≤ δ₁)
    (hδ2 : ∀ z' ∈ G,
      (∑ b with (1 / 10 : ℝ) * (n : ℝ) < |W b z' - ∑ b', pB b' * W b' z'|, pB b) ≤ δ₂)
    (hbad : (∑ z ∈ Gᶜ, pZ z) ≤ δ_bad)
    (φ ν : QState a) (hφ : qNormSq φ = 1) (hν : IsNekomataState hn ν)
    (hp0_le : targetZeroProb hn φ ≤ ∑ b : β, ∑ z with W b z ≤ 0, pB b * pZ z)
    (hp1_le : targetOneProb hn φ ≤ ∑ b : β, ∑ z with (n : ℝ) ≤ W b z, pB b * pZ z) :
    fidelity ν φ ≤ 1 / 2 + Real.sqrt (2 * δ₁ + δ₂ + δ_bad) := by
  let μB : β → ℝ := fun b => ∑ z', pZ z' * W b z'
  let μZ : ζ → ℝ := fun z' => ∑ b', pB b' * W b' z'
  let badProb : ζ → ℝ := fun z' =>
    ∑ b : β, ∑ z with (3 / 10 : ℝ) * (n : ℝ) < |W b z - μZ z'|, pB b * pZ z
  let e1 : β → ζ → ℝ := fun b z => if (1 / 10 : ℝ) * (n : ℝ) < |W b z - μB b| then 1 else 0
  let e3 : β → ζ → ℝ := fun b z' =>
    if z' ∈ G then (if (1 / 10 : ℝ) * (n : ℝ) < |W b z' - μZ z'| then 1 else 0) else 1
  have havg_le : ∑ z' : ζ, pZ z' * badProb z' ≤ 2 * δ₁ + δ₂ + δ_bad := by
    have hpt : ∀ (b : β) (z z' : ζ),
        (if (3 / 10 : ℝ) * (n : ℝ) < |W b z - μZ z'| then (1 : ℝ) else 0) ≤
          e1 b z + e1 b z' + e3 b z' := fun b z z' => by
      dsimp only [e1, e3]
      by_cases h3 : (3 / 10 : ℝ) * (n : ℝ) < |W b z - μZ z'|
      · simp only [h3, ↓reduceIte]
        by_cases hG : z' ∈ G
        · simp only [hG, ↓reduceIte]
          by_cases h1 : (1 / 10 : ℝ) * (n : ℝ) < |W b z - μB b|
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          · by_cases h2 : (1 / 10 : ℝ) * (n : ℝ) < |W b z' - μB b|
            · simp only [h1, h2, ↓reduceIte]; split_ifs <;> norm_num
            · by_cases h4 : (1 / 10 : ℝ) * (n : ℝ) < |W b z' - μZ z'|
              · simp only [h1, h2, h4, ↓reduceIte]; norm_num
              · exfalso; push Not at h1 h2 h4
                have hsplit : W b z - μZ z' = (W b z - μB b) - (W b z' - μB b) + (W b z' - μZ z') :=
                  by ring
                have htri : |W b z - μZ z'| ≤ |W b z - μB b| + |W b z' - μB b| + |W b z' - μZ z'| := by
                  rw [hsplit]
                  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
                linarith
        · simp only [hG, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [h3, ↓reduceIte]; split_ifs <;> norm_num
    have hle_sum : ∑ z' : ζ, pZ z' * badProb z' ≤
        (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e1 b z) +
        (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e1 b z') +
        (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e3 b z') := by
      have hlhs : ∑ z' : ζ, pZ z' * badProb z' =
          ∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) *
            (if (3 / 10 : ℝ) * (n : ℝ) < |W b z - μZ z'| then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun z' _ => ?_
        dsimp only [badProb]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun z _ => by
          split_ifs <;> ring
      rw [hlhs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z' _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hpt b z z')
        (mul_nonneg (hpZ0 z') (mul_nonneg (hpB0 b) (hpZ0 z)))
      linarith
    have ht1 : (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e1 b z) ≤ δ₁ := by
      have heq : (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e1 b z) =
          (∑ z' : ζ, pZ z') * ∑ b : β, pB b *
            (∑ z with (1 / 10 : ℝ) * (n : ℝ) < |W b z - μB b|, pZ z) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => by dsimp only [e1]; split_ifs <;> ring
      rw [heq, hpZ1, one_mul]
      exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hδ1 b) (hpB0 b)).trans
        (by rw [← Finset.sum_mul, hpB1, one_mul])
    have ht2 : (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e1 b z') ≤ δ₁ := by
      have heq : (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e1 b z') =
          (∑ z : ζ, pZ z) * ∑ b : β, pB b *
            (∑ z' with (1 / 10 : ℝ) * (n : ℝ) < |W b z' - μB b|, pZ z') := by
        calc
          _ = ∑ z' : ζ, ∑ b : β, (∑ z : ζ, pZ z) * (pB b * (pZ z' * e1 b z')) := by
                refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
          _ = (∑ z : ζ, pZ z) * ∑ b : β, pB b *
                (∑ z' with (1 / 10 : ℝ) * (n : ℝ) < |W b z' - μB b|, pZ z') := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
                exact Finset.sum_congr rfl fun z' _ => by dsimp only [e1]; split_ifs <;> ring
      rw [heq, hpZ1, one_mul]
      exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hδ1 b) (hpB0 b)).trans
        (by rw [← Finset.sum_mul, hpB1, one_mul])
    have ht3 : (∑ z' : ζ, ∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e3 b z') ≤ δ₂ + δ_bad := by
      have hfactor : ∀ z' : ζ,
          (∑ b : β, ∑ z : ζ, pZ z' * (pB b * pZ z) * e3 b z') =
            pZ z' * ∑ b : β, pB b * e3 b z' := fun z' => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        have : ∑ z : ζ, pZ z' * (pB b * pZ z) * e3 b z' =
            (∑ z : ζ, pZ z) * (pZ z' * (pB b * e3 b z')) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
        rw [this, hpZ1, one_mul]
      rw [Finset.sum_congr rfl fun z' _ => hfactor z', ← Finset.sum_add_sum_compl G]
      have hG : (∑ z' ∈ G, pZ z' * ∑ b : β, pB b * e3 b z') ≤ δ₂ := by
        have h1 : ∀ z' ∈ G, ∑ b : β, pB b * e3 b z' ≤ δ₂ := fun z' hz' => by
          have : ∑ b : β, pB b * e3 b z' =
              ∑ b with (1 / 10 : ℝ) * (n : ℝ) < |W b z' - μZ z'|, pB b := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun b _ => by dsimp only [e3]; simp only [hz', ↓reduceIte]; split_ifs <;> ring
          rw [this]; exact hδ2 z' hz'
        calc
          _ ≤ ∑ z' ∈ G, pZ z' * δ₂ :=
                Finset.sum_le_sum fun z' hz' => mul_le_mul_of_nonneg_left (h1 z' hz') (hpZ0 z')
          _ = (∑ z' ∈ G, pZ z') * δ₂ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * δ₂ := mul_le_mul_of_nonneg_right
                ((Finset.sum_le_univ_sum_of_nonneg hpZ0).trans (le_of_eq hpZ1)) hδ2_nn
          _ = δ₂ := one_mul _
      have hGc : (∑ z' ∈ Gᶜ, pZ z' * ∑ b : β, pB b * e3 b z') ≤ δ_bad := by
        have h1 : ∀ z' ∈ Gᶜ, pZ z' * ∑ b : β, pB b * e3 b z' = pZ z' := fun z' hz' => by
          have hnot : z' ∉ G := Finset.mem_compl.mp hz'
          simp [e3, hnot, hpB1]
        rw [Finset.sum_congr rfl h1]; exact hbad
      exact add_le_add hG hGc
    linarith
  have hex : ∃ z₀ : ζ, badProb z₀ ≤ 2 * δ₁ + δ₂ + δ_bad := by
    by_contra hall; push Not at hall
    have hex_pos : ∃ z₁ : ζ, 0 < pZ z₁ := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos fun z' (_ : z' ∈ Finset.univ) => hnone z']
    obtain ⟨z₁, hz₁⟩ := hex_pos
    have hstrict := Finset.sum_lt_sum
      (fun z' _ => mul_le_mul_of_nonneg_left (le_of_lt (hall z')) (hpZ0 z'))
      ⟨z₁, Finset.mem_univ z₁, mul_lt_mul_of_pos_left (hall z₁) hz₁⟩
    rw [← Finset.sum_mul, hpZ1, one_mul] at hstrict; linarith
  obtain ⟨z₀, hz₀⟩ := hex
  have hmin_le : min (targetZeroProb hn φ) (targetOneProb hn φ) ≤ 2 * δ₁ + δ₂ + δ_bad := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hμ : μZ z₀ ≤ (n : ℝ) / 2
    · refine (min_le_right _ _).trans (hp1_le.trans (le_trans ?_ hz₀))
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
        (fun z _ _ => mul_nonneg (hpB0 b) (hpZ0 z))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (show (3 / 10 : ℝ) * (n : ℝ) < W b z - μZ z₀ by linarith).trans_le (le_abs_self _)
    · push Not at hμ
      refine (min_le_left _ _).trans (hp0_le.trans (le_trans ?_ hz₀))
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
        (fun z _ _ => mul_nonneg (hpB0 b) (hpZ0 z))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (show (3 / 10 : ℝ) * (n : ℝ) < -(W b z - μZ z₀) by linarith).trans_le (neg_le_abs _)
  exact (rosenthal21_lem44_nekomata_fidelity_ub hn hn1 φ ν hφ hν).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt hmin_le))

end PNP.QAC0RosenthalDepthAndGateBoundsTheorem
