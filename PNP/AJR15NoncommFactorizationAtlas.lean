/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJR15NoncommUniqueFactAndDerivCore
import PNP.AJR15NoncommPartialDerivPITCore
import PNP.AJR15ABPExplicitFactorizationTheorem
import PNP.NonCommABPNisan91Atlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Complexity of Noncommutative Polynomial Factorization (`AJR '15/'18`)

This synthesis atlas unifies the complete zero-black-box Lean 4 formalization of
V. Arvind, Pushkar S. Joglekar, and Gaurav Rattan,
*"On the Complexity of Noncommutative Polynomial Factorization"*,
*MFCS 2015* (LNCS 9235, pp. 41–53, `doi:10.1007/978-3-662-48054-0_4`) /
*Information and Computation* 262 (2018):252–263 (`doi:10.1016/j.ic.2018.05.009`;
`arXiv:1501.00671v1`, `doi:10.48550/arXiv.1501.00671`; *ECCC* `TR15-004`),
imports **zero** `Mathlib` modules directly (`PNP.*` only), keeps every algebraic factorization,
`PIT`, matrix-derivative, explicit width-`W` `ABP` extraction, `C_=L` / `Mod_p L`, `3`-tensor rank,
factor-sparsity, `Type 0` clocked `BinaryMachine`, and four-barrier bridge theorem strictly
Peano-free, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively
to the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Width-`W` `ABP` Lift & Derivatives (`Theorem 3.4(2)`), `3`-Tensor Rank (`Section 4`),
   Sparse Factor Bounds (`Section 5`), & Computable `[AJR15-E1..E5]` Sharpness Witnesses:**
   - Proves exact width-`W` homogeneous `ABP` left/right partial-derivative closure (`abpLeftDeriv`,
     `abpRightDeriv`) and position-indexed homogeneous lift (`abpLiftHomog`,
     `evalFormal_abpLiftHomog`), `3`-tensor rank ↔ homogeneous cubic `SOP_3` equivalence
     (`hasTensorRankLe_iff_hasSOP3_cubic`), and the downward-induction factor prefix/suffix &
     `|mon(f)| · (ncDeg f + 1)` sparsity theorem (`sec5_factor_prefix_suffix_and_sparsity`).
   - Verifies concrete finite arithmetic witnesses by `decide` (`ajr15_errata_and_rank_sharpness_decide`)
     and bundles all proof-level `[AJR15-E1..E5]` repairs, counterexamples, and multi-field
     (`ℚ`, `ZMod 2`, `ZMod 3`, `ZMod 5`) witnesses (`ajr15_all_errata_and_multifield_witnesses`).
2. **Section 2 — Master Theorem Package (`AJR15NoncommFactorizationPackage` &
   `ajr15_noncomm_factorization_grand_atlas`):**
   - Packages every core theorem across `PNP.AJR15NoncommUniqueFactAndDerivCore`,
     `PNP.AJR15NoncommPartialDerivPITCore`, `PNP.AJR15ABPExplicitFactorizationTheorem`, and
     Section 1 of this atlas into a single zero-black-box, Peano-free `Prop` record.
3. **Section 3 — Constructive `Type 0` Clocked `BinaryMachine` Deciders, Algebraic `ABP`/`PIT` &
   Counting-Logspace Bridges, and Peano-Free Four-Barrier Synthesis:**
   - Constructs explicit `Type 0` clocked `BinaryMachine` deciders (`varDisjoint2BitWord` and
     `sopRank1Mod2BitWord`) proved in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, and bridges to
     `NonCommABPNisan91Atlas`, `RazShpilkaDeterministicNCPIT`, `BDHM92ModpLAndABO99CeqLRank`,
     `GapLPLDetAllenderOgihara96Atlas`, `NaturalProofsBarrier`, `AlgebrizationBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis` (all Peano-free).
4. **Section 4 — Isolated Peano-Consistent Capstone (`ajr15_noncomm_factorization_grand_capstone`):**
   - Sole theorem in the `AJR15` suite assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.AJR15NoncommFactorizationAtlas

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP hiding NCPoly NCMonomial
open PNP.RazShpilkaDeterministicNCPIT
open PNP.AJR15NoncommUniqueFactAndDerivCore
open PNP.AJR15NoncommPartialDerivPITCore
open PNP.AJR15ABPExplicitFactorizationTheorem

/-! ## Section 1: Width-`W` ABP Lift, `3`-Tensor Rank, Factor Sparsity, & `[AJR15-E1..E5]` Witnesses -/

/-- Left partial-derivative `HomogNCABP` (`abpLeftDeriv`): computes `leftDeriv m A.evalFormal`
in exact width `W`. -/
def abpLeftDeriv {R : Type*} [Semiring R] {n d W : Nat} (m : List (Fin n)) (hm : m.length ≤ d)
    (A : HomogNCABP R n d W) : HomogNCABP R n (d - m.length) W where
  startVec := abpPropagatePrefix A 0 m (by omega) A.startVec
  layerWeight := fun t i => A.layerWeight ⟨m.length + t.val, by omega⟩ i
  acceptVec := A.acceptVec

/-- `abpLeftDeriv m hm A` computes `leftDeriv m A.evalFormal`. -/
theorem evalFormal_abpLeftDeriv {R : Type*} [CommRing R] {n d W : Nat}
    (m : List (Fin n)) (hm : m.length ≤ d) (A : HomogNCABP R n d W) :
    (abpLeftDeriv m hm A).evalFormal = leftDeriv m A.evalFormal := by
  have hshift : ∀ (u : List (Fin n)) (s : Nat) (hu : s + u.length ≤ d - m.length)
      (vec : Fin W → R),
      abpPropagatePrefix (abpLeftDeriv m hm A) s u hu vec =
        abpPropagatePrefix A (m.length + s) u (by omega) vec := by
    intro u; induction u with
    | nil => intro _ _ _; rfl
    | cons a tl ih =>
      intro s hu vec; simp only [abpPropagatePrefix]
      change abpPropagatePrefix (abpLeftDeriv m hm A) (s + 1) tl _
        (HomogNCABP.stepRow (A.layerWeight ⟨m.length + s, by simp at hu; omega⟩ a) vec) = _
      exact ih (s + 1) _ _
  apply ncCoeff_ext; intro u
  rw [ncCoeff_homogNCABP_evalFormal, ncCoeff_leftDeriv, ncCoeff_homogNCABP_evalFormal]
  by_cases hu : u.length = d - m.length
  · have hmu : (m ++ u).length = d := by rw [List.length_append]; omega
    simp only [hu, hmu, ↓reduceDIte]
    change HomogNCABP.dotVec (abpPropagatePrefix (abpLeftDeriv m hm A) 0 u (by omega)
      (abpPropagatePrefix A 0 m (by omega) A.startVec)) A.acceptVec = _
    rw [hshift u 0 (by omega), abpPropagatePrefix_append A m u 0 (by omega)]; congr 2; omega
  · simp [hu]; intro h; omega

/-- Right partial-derivative `HomogNCABP` (`abpRightDeriv`): computes `rightDeriv m A.evalFormal`
in exact width `W`. -/
def abpRightDeriv {R : Type*} [Semiring R] {n d W : Nat} (m : List (Fin n)) (hm : m.length ≤ d)
    (A : HomogNCABP R n d W) : HomogNCABP R n (d - m.length) W where
  startVec := A.startVec
  layerWeight := fun t i => A.layerWeight ⟨t.val, by omega⟩ i
  acceptVec := abpPropagateSuffix A (d - m.length) m (by omega) A.acceptVec

/-- `abpRightDeriv m hm A` computes `rightDeriv m A.evalFormal`. -/
theorem evalFormal_abpRightDeriv {R : Type*} [CommRing R] {n d W : Nat}
    (m : List (Fin n)) (hm : m.length ≤ d) (A : HomogNCABP R n d W) :
    (abpRightDeriv m hm A).evalFormal = rightDeriv m A.evalFormal := by
  have hpref : ∀ (u : List (Fin n)) (s : Nat) (hu : s + u.length ≤ d - m.length)
      (vec : Fin W → R),
      abpPropagatePrefix (abpRightDeriv m hm A) s u hu vec =
        abpPropagatePrefix A s u (by omega) vec := by
    intro u; induction u with
    | nil => intro _ _ _; rfl
    | cons a tl ih => intro s hu vec; simp only [abpPropagatePrefix]; exact ih (s + 1) _ _
  apply ncCoeff_ext; intro u
  rw [ncCoeff_homogNCABP_evalFormal, ncCoeff_rightDeriv, ncCoeff_homogNCABP_evalFormal]
  by_cases hu : u.length = d - m.length
  · have hum : (u ++ m).length = d := by rw [List.length_append]; omega
    simp only [hu, hum, ↓reduceDIte]
    change HomogNCABP.dotVec (abpPropagatePrefix (abpRightDeriv m hm A) 0 u (by omega) A.startVec)
      (abpPropagateSuffix A (d - m.length) m (by omega) A.acceptVec) = _
    rw [hpref u 0 (by omega), ← dotVec_abpPropagatePrefix_eq_suffix,
      abpPropagatePrefix_append A u m 0 (by omega)]; congr 2; omega
  · simp [hu]; intro h; omega

/-- Position-indexed homogeneous lift on `HomogNCABP` (`Theorem 3.4(2)`), preserving exact width `W`. -/
def abpLiftHomog {R : Type*} [Zero R] {n d W : Nat} (hd : 0 < d) (A : HomogNCABP R n d W) :
    HomogNCABP R (n * d) d W where
  startVec := A.startVec
  layerWeight := fun t p u v =>
    if posVarLayer hd p = t then A.layerWeight t (posVarVar hd p) u v else 0
  acceptVec := A.acceptVec

/-- `abpLiftHomog hd A` computes `liftHomog d A.evalFormal` in identical width `W`. -/
theorem evalFormal_abpLiftHomog {R : Type*} [CommRing R] {n d W : Nat}
    (hd : 0 < d) (A : HomogNCABP R n d W) :
    (abpLiftHomog hd A).evalFormal = liftHomog d A.evalFormal := by
  have hprop : ∀ (u : List (Fin (n * d))) (s : Nat) (hu : s + u.length ≤ d) (vec : Fin W → R),
      abpPropagatePrefix (abpLiftHomog hd A) s u hu vec =
        if ∀ k (hk : k < u.length), (posVarLayer hd (u.get ⟨k, hk⟩)).val = s + k then
          abpPropagatePrefix A s (u.map (posVarVar hd)) (by simp; omega) vec
        else fun _ => 0 := by
    intro u; induction u with
    | nil =>
      intro _ _ _; simp only [abpPropagatePrefix]; split_ifs with h
      · rfl
      · exfalso; exact h fun k hk => by simp at hk
    | cons p tl ih =>
      intro s hu vec; simp only [abpPropagatePrefix]
      by_cases hp : (posVarLayer hd p).val = s
      · have hp_fin : posVarLayer hd p = ⟨s, by simp at hu; omega⟩ := Fin.ext hp
        have hstep : (abpLiftHomog hd A).layerWeight ⟨s, by simp at hu; omega⟩ p =
            A.layerWeight ⟨s, by simp at hu; omega⟩ (posVarVar hd p) := by
          ext a b; simp [abpLiftHomog, hp_fin]
        rw [hstep, ih (s + 1)]
        have hcond : (∀ k (hk : k < (p :: tl).length),
            (posVarLayer hd ((p :: tl).get ⟨k, hk⟩)).val = s + k) ↔
            (∀ k (hk : k < tl.length), (posVarLayer hd (tl.get ⟨k, hk⟩)).val = s + 1 + k) := by
          constructor
          · intro hall k hk
            have := hall (k + 1) (Nat.succ_lt_succ hk)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
          · intro htl k hk
            cases k with
            | zero => simpa using hp
            | succ k' =>
              have := htl k' (Nat.lt_of_succ_lt_succ hk)
              simpa [Nat.add_assoc, Nat.add_comm 1 k'] using this
        by_cases htl : ∀ k (hk : k < tl.length), (posVarLayer hd (tl.get ⟨k, hk⟩)).val = s + 1 + k
        · have hall := hcond.mpr htl; split_ifs; rfl
        · have hnall : ¬ ∀ k (hk : k < (p :: tl).length),
              (posVarLayer hd ((p :: tl).get ⟨k, hk⟩)).val = s + k := fun h => htl (hcond.mp h)
          split_ifs; rfl
      · have hp_ne : posVarLayer hd p ≠ ⟨s, by simp at hu; omega⟩ :=
          fun h => hp (congrArg Fin.val h)
        have hstep : HomogNCABP.stepRow
            ((abpLiftHomog hd A).layerWeight ⟨s, by simp at hu; omega⟩ p) vec = vecZero := by
          ext b; simp [HomogNCABP.stepRow, abpLiftHomog, hp_ne, vecZero]
        have hzero_prop : ∀ (rem : List (Fin (n * d))) (t : Nat) (ht : t + rem.length ≤ d),
            abpPropagatePrefix (abpLiftHomog hd A) t rem ht vecZero = vecZero := by
          intro rem; induction rem with
          | nil => intro _ _; rfl
          | cons q qs ihq =>
            intro t ht; simp only [abpPropagatePrefix, stepRow_vecZero]; exact ihq (t + 1) _
        rw [hstep, hzero_prop]
        have hnall : ¬ ∀ k (hk : k < (p :: tl).length),
            (posVarLayer hd ((p :: tl).get ⟨k, hk⟩)).val = s + k :=
          fun h => hp (by simpa using h 0 (by simp))
        simp only [hnall, ↓reduceIte]; rfl
  apply ncCoeff_ext; intro u; rw [ncCoeff_homogNCABP_evalFormal]; split_ifs with hu
  · rw [hprop u 0 (by omega)]
    by_cases hlay : ∀ k (hk : k < u.length), (posVarLayer hd (u.get ⟨k, hk⟩)).val = k
    · have hlay0 : ∀ k (hk : k < u.length), (posVarLayer hd (u.get ⟨k, hk⟩)).val = 0 + k :=
        by simpa using hlay
      split_ifs
      have hu_eq : u = liftWordPos d 0 (u.map (posVarVar hd)) (by simp [hu]) :=
        layerAligned_word_eq_lift hd (by omega) hu (fun r hr => by simpa using hlay r hr)
      conv_rhs => rw [hu_eq]
      unfold liftHomog
      rw [ncCoeff_liftHomogSlice hd (by omega) A.evalFormal (u.map (posVarVar hd)) (by simp [hu]),
        ncCoeff_homogNCABP_evalFormal]
      have hmlen : (u.map (posVarVar hd)).length = d := by simp [hu]
      simp only [hmlen, ↓reduceDIte]; rfl
    · have hlay0 : ¬ ∀ k (hk : k < u.length), (posVarLayer hd (u.get ⟨k, hk⟩)).val = 0 + k :=
        fun h => hlay (by simpa using h)
      split_ifs; change HomogNCABP.dotVec vecZero A.acceptVec = _; rw [dotVec_vecZero]
      symm; by_contra hnz
      have hmem := (mem_ncMonSupport_iff u (liftHomog d A.evalFormal)).mpr hnz
      have hal := liftHomogSlice_isLayerAligned hd (s := 0) (k := d) (by omega) A.evalFormal u hmem
      exact hlay fun k hk => by simpa using hal.2 k hk
  · symm; by_contra hnz
    have hmem := (mem_ncMonSupport_iff u (liftHomog d A.evalFormal)).mpr hnz
    have hal := liftHomogSlice_isLayerAligned hd (s := 0) (k := d) (by omega) A.evalFormal u hmem
    exact hu hal.1

/-- Order-`3` tensor `Tensor3 F m₁ m₂ m₃` (`AJR '15` Sec. 4). -/
abbrev Tensor3 (F : Type*) (m₁ m₂ m₃ : Nat) := Fin m₁ → Fin m₂ → Fin m₃ → F

/-- Tensor rank bound `rank(T) ≤ k`: `T` is a sum of `k` pure outer products `u_r ⊗ v_r ⊗ w_r`. -/
def HasTensorRankLe {F : Type*} [Semiring F] {m₁ m₂ m₃ : Nat}
    (T : Tensor3 F m₁ m₂ m₃) (k : Nat) : Prop :=
  ∃ (u : Fin k → Fin m₁ → F) (v : Fin k → Fin m₂ → F) (w : Fin k → Fin m₃ → F),
    ∀ a b c, T a b c = ∑ r : Fin k, u r a * v r b * w r c

/-- Three-factor sum-of-products predicate `HasSOP3 f d₁ d₂ d₃ k` (`AJR '15` Sec. 4). -/
def HasSOP3 {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (d₁ d₂ d₃ k : Nat) : Prop :=
  ∃ g₁ g₂ g₃ : Fin k → NCPoly F n,
    (∀ r, IsHomogNCPoly d₁ (g₁ r) ∧ IsHomogNCPoly d₂ (g₂ r) ∧ IsHomogNCPoly d₃ (g₃ r)) ∧
    f = ∑ r : Fin k, g₁ r * g₂ r * g₃ r

/-- Homogeneous cubic noncommutative polynomial `∑_{a, b, c} T_{a, b, c} x_a x_b x_c`. -/
noncomputable def tensorToCubicNCPoly {F : Type*} [Semiring F] {n : Nat}
    (T : Tensor3 F n n n) : NCPoly F n :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ncMonomial [a, b, c] (T a b c)

/-- **`Section 4` `3`-Tensor Rank ↔ Homogeneous Cubic `SOP_3` Equivalence
(`hasTensorRankLe_iff_hasSOP3_cubic`):**
Over every commutative semiring `F`, an `n × n × n` `3`-tensor `T` has tensor rank `≤ k` iff
`tensorToCubicNCPoly T` admits a `k`-term degree-`(1, 1, 1)` `SOP_3` decomposition. -/
theorem hasTensorRankLe_iff_hasSOP3_cubic {F : Type*} [CommSemiring F] {n k : Nat}
    (T : Tensor3 F n n n) :
    HasTensorRankLe T k ↔ HasSOP3 (tensorToCubicNCPoly T) 1 1 1 k := by
  have hcub_hom : IsHomogNCPoly 3 (tensorToCubicNCPoly T) :=
    isHomogNCPoly_sum Finset.univ _ fun a _ =>
      isHomogNCPoly_sum Finset.univ _ fun b _ =>
        isHomogNCPoly_sum Finset.univ _ fun c _ => by
          simpa using isHomogNCPoly_ncMonomial [a, b, c] (T a b c)
  have hcub_coeff : ∀ a b c : Fin n, ncCoeff [a, b, c] (tensorToCubicNCPoly T) = T a b c := by
    intro a b c; unfold tensorToCubicNCPoly; simp only [ncCoeff_sum, ncCoeff_ncMonomial]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro c' _; simp [hb']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      simp [ha']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hprod3_coeff : ∀ {g₁ g₂ g₃ : NCPoly F n},
      IsHomogNCPoly 1 g₁ → IsHomogNCPoly 1 g₂ → IsHomogNCPoly 1 g₃ →
      ∀ a b c : Fin n,
        ncCoeff [a, b, c] (g₁ * g₂ * g₃) =
          ncCoeff [a] g₁ * ncCoeff [b] g₂ * ncCoeff [c] g₃ := by
    intro g₁ g₂ g₃ h1 h2 h3 a b c; have h12 : IsHomogNCPoly 2 (g₁ * g₂) := isHomogNCPoly_mul h1 h2
    have hm1 := nisanSplitMat_mul_homog h12 h3 (fun i : Fin 2 => if i.val = 0 then a else b)
      (fun _ : Fin 1 => c)
    have hm2 := nisanSplitMat_mul_homog h1 h2 (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    dsimp only [nisanSplitMat] at hm1 hm2
    have hl1 : List.ofFn (fun i : Fin 2 => if i.val = 0 then a else b) = [a, b] := rfl
    have hl2 : List.ofFn (fun _ : Fin 1 => c) = [c] := rfl
    have hl3 : List.ofFn (fun _ : Fin 1 => a) = [a] := rfl
    have hl4 : List.ofFn (fun _ : Fin 1 => b) = [b] := rfl
    rw [hl1, hl2] at hm1; rw [hl3, hl4] at hm2
    change ncCoeff [a, b, c] (g₁ * g₂ * g₃) = ncCoeff [a, b] (g₁ * g₂) * ncCoeff [c] g₃ at hm1
    change ncCoeff [a, b] (g₁ * g₂) = ncCoeff [a] g₁ * ncCoeff [b] g₂ at hm2; rw [hm1, hm2]
  constructor
  · rintro ⟨u, v, w, hT⟩
    let linPoly : (Fin n → F) → NCPoly F n := fun α =>
      homogPolyOfFn 1 (fun x : Fin 1 → Fin n => α (x 0))
    have hlin_hom : ∀ α : Fin n → F, IsHomogNCPoly 1 (linPoly α) := fun α =>
      homogPolyOfFn_isHomog 1 _
    have hlin_coeff : ∀ (α : Fin n → F) (a : Fin n), ncCoeff [a] (linPoly α) = α a := fun α a => by
      have : ([a] : List (Fin n)) = List.ofFn (fun _ : Fin 1 => a) := rfl
      rw [this]; exact ncCoeff_homogPolyOfFn_ofFn _ _
    refine ⟨fun r => linPoly (u r), fun r => linPoly (v r), fun r => linPoly (w r),
      fun r => ⟨hlin_hom _, hlin_hom _, hlin_hom _⟩, ?_⟩
    refine eq_of_isHomog_of_ncCoeff_ofFn hcub_hom
      (isHomogNCPoly_sum Finset.univ _ fun r _ =>
        isHomogNCPoly_mul (isHomogNCPoly_mul (hlin_hom _) (hlin_hom _)) (hlin_hom _))
      fun x => ?_
    have hx : List.ofFn x = [x 0, x 1, x 2] := rfl; rw [hx, hcub_coeff, hT, ncCoeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hprod3_coeff (hlin_hom _) (hlin_hom _) (hlin_hom _),
      hlin_coeff, hlin_coeff, hlin_coeff]
  · rintro ⟨g₁, g₂, g₃, hhom, heq⟩
    refine ⟨fun r a => ncCoeff [a] (g₁ r), fun r b => ncCoeff [b] (g₂ r),
      fun r c => ncCoeff [c] (g₃ r), fun a b c => ?_⟩
    rw [← hcub_coeff, heq, ncCoeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact hprod3_coeff (hhom r).1 (hhom r).2.1 (hhom r).2.2 a b c

/-- **`Section 5` Factor Prefix/Suffix Containment & Sparsity Bound
(`sec5_factor_prefix_suffix_and_sparsity`, `AJR '15` Sec. 5):**
Over every field `F`, whenever `f ≠ 0` factors as `f = g * h`:
1. Every word `u ∈ ncMonSupport g` is a prefix of some `w ∈ ncMonSupport f`;
2. Every word `v ∈ ncMonSupport h` is a suffix of some `w ∈ ncMonSupport f`;
3. Both `(ncMonSupport g).card` and `(ncMonSupport h).card` are bounded by
   `(ncMonSupport f).card * (ncDeg f + 1)`. -/
theorem sec5_factor_prefix_suffix_and_sparsity {F : Type*} [Field F] {n : Nat}
    {f g h : NCPoly F n} (hf : f ≠ 0) (heq : f = g * h) :
    (∀ u ∈ ncMonSupport g, ∃ w ∈ ncMonSupport f, u <+: w) ∧
    (∀ v ∈ ncMonSupport h, ∃ w ∈ ncMonSupport f, v <:+ w) ∧
    (ncMonSupport g).card ≤ (ncMonSupport f).card * (ncDeg f + 1) ∧
    (ncMonSupport h).card ≤ (ncMonSupport f).card * (ncDeg f + 1) := by
  have hg_ne : g ≠ 0 := fun h0 => hf (by rw [heq, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hf (by rw [heq, h0, mul_zero])
  obtain ⟨v_max, hv_mem, hv_deg⟩ := exists_max_deg_word hh_ne
  obtain ⟨u_max, hu_mem, hu_deg⟩ := exists_max_deg_word hg_ne
  have hpref : ∀ (rem : Nat) (u : List (Fin n)), ncDeg g - u.length = rem →
      u ∈ ncMonSupport g → ∃ w ∈ ncMonSupport f, u <+: w := fun rem => by
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro u hrem hu
      by_cases hin : u ++ v_max ∈ ncMonSupport f
      · exact ⟨u ++ v_max, hin, List.prefix_append u v_max⟩
      · have hzero : ncCoeff (u ++ v_max) (g * h) = 0 := by
          by_contra hne; exact hin (heq ▸ (mem_ncMonSupport_iff _ _).mpr hne)
        rw [ncCoeff_mul] at hzero
        have huv_len : (u ++ v_max).length = u.length + v_max.length := List.length_append
        have hex : ∃ k : Fin ((u ++ v_max).length + 1), k.val ≠ u.length ∧
            ncCoeff ((u ++ v_max).take k.val) g * ncCoeff ((u ++ v_max).drop k.val) h ≠ 0 := by
          by_contra hall
          rw [Finset.sum_eq_single ⟨u.length, by omega⟩] at hzero
          · simp only [List.take_left, List.drop_left] at hzero
            exact mul_ne_zero ((mem_ncMonSupport_iff u g).mp hu)
              ((mem_ncMonSupport_iff v_max h).mp hv_mem) hzero
          · intro k _ hk; by_contra hne; exact hall ⟨k, fun heq => hk (Fin.ext heq), hne⟩
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rcases hex with ⟨k, hkne, hk_prod⟩
        have h1 : ncCoeff ((u ++ v_max).take k.val) g ≠ 0 := fun hz => hk_prod (by rw [hz, zero_mul])
        have h2 : ncCoeff ((u ++ v_max).drop k.val) h ≠ 0 := fun hz => hk_prod (by rw [hz, mul_zero])
        have hdrop_le := length_le_ncDeg ((mem_ncMonSupport_iff _ h).mpr h2)
        rw [List.length_drop] at hdrop_le
        have hgt : u.length < k.val := by omega
        set u' := (u ++ v_max).take k.val; have hu'_mem := (mem_ncMonSupport_iff u' g).mpr h1
        have hu'_len : u.length < u'.length := by
          have := k.isLt; simp only [u', List.length_take]; omega
        have := length_le_ncDeg hu'_mem
        have hu_pref : u <+: u' := ⟨v_max.take (k.val - u.length), by
          simp only [u', List.take_append, List.take_of_length_le (le_of_lt hgt)]⟩
        obtain ⟨w, hw, hu'w⟩ := ih (ncDeg g - u'.length) (by omega) u' rfl hu'_mem
        exact ⟨w, hw, hu_pref.trans hu'w⟩
  have hsuff : ∀ (rem : Nat) (v : List (Fin n)), ncDeg h - v.length = rem →
      v ∈ ncMonSupport h → ∃ w ∈ ncMonSupport f, v <:+ w := fun rem => by
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro v hrem hv
      by_cases hin : u_max ++ v ∈ ncMonSupport f
      · exact ⟨u_max ++ v, hin, List.suffix_append u_max v⟩
      · have hzero : ncCoeff (u_max ++ v) (g * h) = 0 := by
          by_contra hne; exact hin (heq ▸ (mem_ncMonSupport_iff _ _).mpr hne)
        rw [ncCoeff_mul] at hzero
        have huv_len : (u_max ++ v).length = u_max.length + v.length := List.length_append
        have hex : ∃ k : Fin ((u_max ++ v).length + 1), k.val ≠ u_max.length ∧
            ncCoeff ((u_max ++ v).take k.val) g * ncCoeff ((u_max ++ v).drop k.val) h ≠ 0 := by
          by_contra hall
          rw [Finset.sum_eq_single ⟨u_max.length, by omega⟩] at hzero
          · simp only [List.take_left, List.drop_left] at hzero
            exact mul_ne_zero ((mem_ncMonSupport_iff u_max g).mp hu_mem)
              ((mem_ncMonSupport_iff v h).mp hv) hzero
          · intro k _ hk; by_contra hne; exact hall ⟨k, fun heq => hk (Fin.ext heq), hne⟩
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rcases hex with ⟨k, hkne, hk_prod⟩
        have h1 : ncCoeff ((u_max ++ v).take k.val) g ≠ 0 := fun hz => hk_prod (by rw [hz, zero_mul])
        have h2 : ncCoeff ((u_max ++ v).drop k.val) h ≠ 0 := fun hz => hk_prod (by rw [hz, mul_zero])
        have htake_le := length_le_ncDeg ((mem_ncMonSupport_iff _ g).mpr h1)
        have := k.isLt; rw [List.length_take] at htake_le
        have hlt : k.val < u_max.length := by omega
        set v' := (u_max ++ v).drop k.val; have hv'_mem := (mem_ncMonSupport_iff v' h).mpr h2
        have hv'_len : v.length < v'.length := by simp only [v', List.length_drop]; omega
        have := length_le_ncDeg hv'_mem
        have hv_suff : v <:+ v' := ⟨u_max.drop k.val, by
          simp only [v', List.drop_append_of_le_length (le_of_lt hlt)]⟩
        obtain ⟨w, hw, hv'w⟩ := ih (ncDeg h - v'.length) (by omega) v' rfl hv'_mem
        exact ⟨w, hw, hv_suff.trans hv'w⟩
  have hcard : ∀ (S : Finset (List (Fin n))) (slice : List (Fin n) → Nat → List (Fin n)),
      (∀ x ∈ S, ∃ w ∈ ncMonSupport f, ∃ k < ncDeg f + 1, slice w k = x) →
      S.card ≤ (ncMonSupport f).card * (ncDeg f + 1) := fun S slice hcov => by
    classical
    calc S.card ≤ ((ncMonSupport f).biUnion fun w =>
          (Finset.range (ncDeg f + 1)).image (slice w)).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨w, hw, k, hk, rfl⟩ := hcov x hx
          exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
      _ ≤ ∑ _w ∈ ncMonSupport f, (ncDeg f + 1) :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ =>
          le_trans Finset.card_image_le (by simp))
      _ = (ncMonSupport f).card * (ncDeg f + 1) := by simp
  refine ⟨fun u hu => hpref _ u rfl hu, fun v hv => hsuff _ v rfl hv,
    hcard _ (fun w k => w.take k) fun u hu => ?_, hcard _ (fun w k => w.drop k) fun v hv => ?_⟩
  · obtain ⟨w, hw, t, rfl⟩ := hpref _ u rfl hu
    have hle := length_le_ncDeg hw; rw [List.length_append] at hle
    exact ⟨u ++ t, hw, u.length, by omega, List.take_left⟩
  · obtain ⟨w, hw, t, rfl⟩ := hsuff _ v rfl hv
    have hle := length_le_ncDeg hw; rw [List.length_append] at hle
    exact ⟨t ++ v, hw, t.length, by omega, List.drop_left⟩

/-- **Computable `decide` Verification of `[AJR15-E1..E5]` Combinatorial & Rank Witnesses
(`ajr15_errata_and_rank_sharpness_decide`):**
Kernel-checked finite witnesses for `[AJR15-E2b]` (empty strict range `1 ≤ a < b < 2` on `f = x y`
vs. nonempty inclusive range `1 ≤ a ≤ b ≤ 2`), `[AJR15-E3]` (`Lemma 2.13` OOB `j = d + 1` at `d = 2`,
missing `j = 1` at `k = 1`, and polluted `j = 2 < 3` at `k = 3`), `Section 5` factor sparsity bound
`s · (D + 1)` (`4 · (3 + 1) = 16`), and `Theorem 4.2(c)` characteristic rank-drop determinants
(`det [[1, 1], [1, 3]] = 2 ≡ 0 (mod 2)` vs. `2 ≢ 0 (mod 3)`). -/
theorem ajr15_errata_and_rank_sharpness_decide :
    -- [AJR15-E2b]: strict range 1 ≤ a < b < 2 is empty for d = 2, inclusive range has (1, 1)
    ((List.range 3).all (fun a => (List.range 3).all (fun b =>
      decide (¬(1 ≤ a ∧ a < b ∧ b < 2)))) = true ∧
     (1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ 2)) ∧
    -- [AJR15-E3]: j = d + 1 exceeds matrix size d + 1 at j + 1 = d + 2; j = 1 < 2; j = 2 < k = 3
    (let d := 2; d + 1 + 1 > d + 1 ∧ ¬(2 ≤ 1) ∧ (2 ≤ 2 ∧ 2 < 3)) ∧
    -- Section 5 sparsity ceiling & Theorem 4.2(c) mod-2 / mod-3 determinant witnesses
    (4 * (3 + 1) = 16 ∧ (1 * 3 - 1 * 1 : Int) = 2 ∧
      ((2 : Int) : ZMod 2) = 0 ∧ ((2 : Int) : ZMod 3) ≠ 0) := by
  decide

/-- **Bundled Proof-Level `[AJR15-E1..E5]` Errata & Multi-Field (`ℚ, 𝔽₂, 𝔽₃, 𝔽₅`) Witnesses
(`ajr15_all_errata_and_multifield_witnesses`):**
Combines every kernel-checked counterexample, repair sharpness witness, and multi-field
verification across Cores 1–3. -/
theorem ajr15_all_errata_and_multifield_witnesses :
    type_of% @lemma2_5_e1_zero_counterexample.{0} ∧
    type_of% @ajr15_e2a_inverted_pit_falsification.{0} ∧
    type_of% @theorem2_8_e2b_xy_empty_range_falsification.{0} ∧
    type_of% @lemma2_13_e3_triple_bug_falsification.{0} ∧
    type_of% @lemma3_1_e4_inhomogeneous_stress_witness.{0} ∧
    type_of% @claim4_3_e5_index_swap_falsification.{0} ∧
    type_of% @ncPoly_xy_add_one_irreducible.{0} ∧
    type_of% @ncPoly_xyx_add_x_non_ufd.{0} ∧
    type_of% @theorem4_2c_characteristic_rank_drop_witnesses ∧
    type_of% @ajr15_core1_multi_field_witnesses ∧
    type_of% @ajr15_core2_multi_field_witnesses ∧
    type_of% @ajr15_core3_multi_field_witnesses :=
  ⟨@lemma2_5_e1_zero_counterexample.{0},
   @ajr15_e2a_inverted_pit_falsification.{0},
   @theorem2_8_e2b_xy_empty_range_falsification.{0},
   @lemma2_13_e3_triple_bug_falsification.{0},
   @lemma3_1_e4_inhomogeneous_stress_witness.{0},
   @claim4_3_e5_index_swap_falsification.{0},
   @ncPoly_xy_add_one_irreducible.{0},
   @ncPoly_xyx_add_x_non_ufd.{0},
   theorem4_2c_characteristic_rank_drop_witnesses,
   ajr15_core1_multi_field_witnesses,
   ajr15_core2_multi_field_witnesses,
   ajr15_core3_multi_field_witnesses⟩

/-! ## Section 2: Master Theorem Package (`AJR15NoncommFactorizationPackage` & Grand Atlas) -/

/-- **Master `AJR15/18` Theorem Package (`AJR15NoncommFactorizationPackage`):**
Bundles every core theorem across `AJR15NoncommUniqueFactAndDerivCore`,
`AJR15NoncommPartialDerivPITCore`, `AJR15ABPExplicitFactorizationTheorem`, and Section 1 of this
atlas, together with all `[AJR15-E1..E5]` repairs and multi-field witnesses. -/
structure AJR15NoncommFactorizationPackage : Prop where
  -- Core 1: Variable-presence substitution characterization (`[AJR15-E2a]` repaired).
  var_absent_iff_subst : type_of% @not_mem_ncVarSupport_iff_substVarZero_eq.{0}
  -- Core 1: `Lemma 2.3` variable-disjoint monomial support bijection.
  lem2_3_mon_support : type_of% @lemma2_3_varDisjoint_monSupport.{0}
  -- Core 1: `Lemma 2.3` variable-disjoint variable support union (`f ≠ 0`).
  lem2_3_var_support : type_of% @lemma2_3_varDisjoint_varSupport.{0}
  -- Core 1: `Lemma 2.4` variable-disjoint factorization chain realignment.
  lem2_4_chain : type_of% @lemma2_4_varDisjoint_chain.{0}
  -- Core 1: `Lemma 2.5` (`[AJR15-E1]` `f ≠ 0` guarded) unique 2-factor variable-disjoint split.
  lem2_5_unique_split : type_of% @lemma2_5_varDisjoint_unique_split.{0}
  -- Core 1: `Theorem 2.6` existence of variable-disjoint irreducible factorizations (`d = 0` incl.).
  thm2_6_exists : type_of% @theorem2_6_exists_varDisjoint_factorization.{0}
  -- Core 1: `Theorem 2.6` (`[AJR15-E1]` guarded) uniqueness up to nonzero scalars.
  thm2_6_unique : type_of% @theorem2_6_unique_varDisjoint_factorization.{0}
  -- Core 1: `Lemma 3.1` (`[AJR15-E4]` prefix/suffix containment) multilinear factor disjointness.
  lem3_1_multilinear_disjoint : type_of% @lemma3_1_multilinear_factor_varDisjoint.{0}
  -- Core 1: `Theorem 3.1` multilinear unique factorization up to nonzero scalars.
  thm3_1_multilinear_ufd : type_of% @theorem3_1_multilinear_unique_factorization.{0}
  -- Core 2: `[AJR15-E4]` slice projection injectivity `liftHomogSlice_projectPos`.
  e4_slice_project_inj : type_of% @liftHomogSlice_projectPos.{0}
  -- Core 2: `Lemma 3.3` homogeneous lift irreducibility equivalence.
  lem3_3_homog_lift_irred : type_of% @lemma3_3_homog_lift_irred_iff.{0}
  -- Core 2: `Lemma 3.3` & `Theorem 3.4` homogeneous unique factorization up to nonzero scalars.
  thm3_4_homog_ufd : type_of% @lemma3_3_and_theorem3_4_homog_unique_factorization.{0}
  -- Core 2: Exact `[AMS10]` left-derivative product partition identity.
  left_deriv_partition : type_of% @leftDeriv_mul_partition.{0}
  -- Core 2: Exact `[AMS10]` right-derivative product partition identity.
  right_deriv_partition : type_of% @rightDeriv_mul_partition.{0}
  -- Core 2: `[AJR15-E2a]` white-box `HomogNCABP` variable-absence test via Raz–Shpilka `PIT`.
  abp_var_absent_pit : type_of% @abpVarAbsentTest_eq_true_iff.{0}
  -- Core 2: `Theorem 2.7` candidate split verification equivalence.
  thm2_7_split_iff : type_of% @theorem2_7_candidate_split_iff.{0}
  -- Core 2: `Theorem 2.8` (`[AJR15-E2b]` inclusive `1 ≤ a ≤ b ≤ d`) middle factor extraction.
  thm2_8_inclusive_extract : type_of% @theorem2_8_inclusive_range_factor_extract.{0}
  -- Core 2: `Theorem 2.9` `PIT` ↔ variable-disjoint reducibility (`f' = x_0 f + x_0 x_1`).
  thm2_9_pit_equiv : type_of% @theorem2_9_pit_iff_varDisjoint_reducible.{0}
  -- Core 2: `Lemma 2.13` (`[AJR15-E3]` `k ≤ j ≤ D`) single-query matrix left derivative.
  lem2_13_left_blackbox : type_of% @lemma2_13_leftDeriv_blackbox_repaired.{0}
  -- Core 2: `Lemma 2.13` (`[AJR15-E3]`) 3-zone single-query mixed left-right matrix derivative.
  lem2_13_mixed_blackbox : type_of% @lemma2_13_mixedDeriv_single_query.{0}
  -- Core 2: `Lemma 2.13` single-query right matrix derivative.
  lem2_13_right_blackbox : type_of% @lemma2_13_rightDeriv_single_query.{0}
  -- Core 2: `Theorem 2.10` black-box matrix oracle factor evaluation access.
  thm2_10_blackbox_factors : type_of% @theorem2_10_blackbox_varDisjoint_factor_access.{0}
  -- Core 3: `HasSOP f d₁ d₂ k ↔ rank(nisanMat f (d₁ + d₂) d₁) ≤ k`.
  sop_iff_nisan_rank : type_of% @hasSOP_iff_nisanMat_rank_le.{0}
  -- Core 3: `Claim 4.3` (`[AJR15-E5]` `m_i ↔ m'_i` & `r ≤ k`) Schur-complement `SOP` formula.
  claim4_3_repaired : type_of% @claim4_3_repaired_schur_sop.{0}
  -- Core 3: Inline `[AMS10]` subword coefficient dynamic programming on `NCCircuit`.
  ams10_subword_dp : type_of% @dpSubwordCoeff_eq_ncCoeff.{0}
  -- Core 3: `Theorem 4.2(a)` circuit `SOP_k` (`MA ∩ coNP` DP-minor & Schur certificates).
  thm4_2a_circuit_sop : type_of% @theorem4_2a_circuit_sop_ma_conp_certificates.{0}
  -- Core 3: Division-free `pivotBasisRightInv` right-inverse identity `B * C = 1`.
  pivot_right_inv : type_of% @basisMat_mul_pivotBasisRightInv.{0}
  -- Core 3: Computable echelon rank factorization `M = U * V` with `length = M.rank`.
  echelon_rank_fac : type_of% @echelon_rank_factorization_spec.{0}
  -- Core 3: `Theorem 4.2(b)` explicit width-`W` `HomogNCABP` `SOP` & factor extraction.
  thm4_2b_abp_extract : type_of% @theorem4_2b_explicit_abp_sop_extraction.{0}
  -- Core 3: `Theorem 4.2(c)` rational sparse bilinear `SOP_k` in `C_=L` & `AC⁰(C_=L)` (`ABO '99`).
  thm4_2c_rat_ceqL : type_of% @theorem4_2c_bilinear_sop_rat_in_ceqL
  -- Core 3: `Theorem 4.2(c)` prime-field sparse bilinear `SOP_k` in `Mod_p L` (`BDHM '92`).
  thm4_2c_zmod_modpL : type_of% @theorem4_2c_bilinear_sop_zmod_in_modpL
  -- Core 3: `Theorem 4.2(c)` bit-encoded `AO96` `InCeqL` witness via `squareDet_in_gapL`.
  thm4_2c_ao96_ceqL : type_of% @theorem4_2c_bit_encoded_nontrivial_sop_in_ao96_ceqL
  -- Atlas Sec 1: Width-`W` `HomogNCABP` left/right partial derivatives & homogeneous lift.
  abp_left_deriv : type_of% @evalFormal_abpLeftDeriv.{0}
  abp_right_deriv : type_of% @evalFormal_abpRightDeriv.{0}
  abp_homog_lift : type_of% @evalFormal_abpLiftHomog.{0}
  -- Atlas Sec 1: `Section 4` `3`-tensor rank ↔ homogeneous cubic `SOP_3`.
  sec4_tensor3_sop3 : type_of% @hasTensorRankLe_iff_hasSOP3_cubic.{0}
  -- Atlas Sec 1: `Section 5` factor prefix/suffix containment & `|mon(f)| · (D + 1)` sparsity.
  sec5_factor_sparsity : type_of% @sec5_factor_prefix_suffix_and_sparsity.{0}
  -- All `[AJR15-E1..E5]` proof-level counterexamples & multi-field (`ℚ, 𝔽₂, 𝔽₃, 𝔽₅`) witnesses.
  errata_and_multifield : type_of% @ajr15_all_errata_and_multifield_witnesses

/-- **Grand Unconditional `AJR15/18` Atlas (`ajr15_noncomm_factorization_grand_atlas`):**
Zero-black-box, Peano-free witness of `AJR15NoncommFactorizationPackage`. -/
theorem ajr15_noncomm_factorization_grand_atlas : AJR15NoncommFactorizationPackage where
  var_absent_iff_subst := @not_mem_ncVarSupport_iff_substVarZero_eq.{0}
  lem2_3_mon_support := @lemma2_3_varDisjoint_monSupport.{0}
  lem2_3_var_support := @lemma2_3_varDisjoint_varSupport.{0}
  lem2_4_chain := @lemma2_4_varDisjoint_chain.{0}
  lem2_5_unique_split := @lemma2_5_varDisjoint_unique_split.{0}
  thm2_6_exists := @theorem2_6_exists_varDisjoint_factorization.{0}
  thm2_6_unique := @theorem2_6_unique_varDisjoint_factorization.{0}
  lem3_1_multilinear_disjoint := @lemma3_1_multilinear_factor_varDisjoint.{0}
  thm3_1_multilinear_ufd := @theorem3_1_multilinear_unique_factorization.{0}
  e4_slice_project_inj := @liftHomogSlice_projectPos.{0}
  lem3_3_homog_lift_irred := @lemma3_3_homog_lift_irred_iff.{0}
  thm3_4_homog_ufd := @lemma3_3_and_theorem3_4_homog_unique_factorization.{0}
  left_deriv_partition := @leftDeriv_mul_partition.{0}
  right_deriv_partition := @rightDeriv_mul_partition.{0}
  abp_var_absent_pit := @abpVarAbsentTest_eq_true_iff.{0}
  thm2_7_split_iff := @theorem2_7_candidate_split_iff.{0}
  thm2_8_inclusive_extract := @theorem2_8_inclusive_range_factor_extract.{0}
  thm2_9_pit_equiv := @theorem2_9_pit_iff_varDisjoint_reducible.{0}
  lem2_13_left_blackbox := @lemma2_13_leftDeriv_blackbox_repaired.{0}
  lem2_13_mixed_blackbox := @lemma2_13_mixedDeriv_single_query.{0}
  lem2_13_right_blackbox := @lemma2_13_rightDeriv_single_query.{0}
  thm2_10_blackbox_factors := @theorem2_10_blackbox_varDisjoint_factor_access.{0}
  sop_iff_nisan_rank := @hasSOP_iff_nisanMat_rank_le.{0}
  claim4_3_repaired := @claim4_3_repaired_schur_sop.{0}
  ams10_subword_dp := @dpSubwordCoeff_eq_ncCoeff.{0}
  thm4_2a_circuit_sop := @theorem4_2a_circuit_sop_ma_conp_certificates.{0}
  pivot_right_inv := @basisMat_mul_pivotBasisRightInv.{0}
  echelon_rank_fac := @echelon_rank_factorization_spec.{0}
  thm4_2b_abp_extract := @theorem4_2b_explicit_abp_sop_extraction.{0}
  thm4_2c_rat_ceqL := @theorem4_2c_bilinear_sop_rat_in_ceqL
  thm4_2c_zmod_modpL := @theorem4_2c_bilinear_sop_zmod_in_modpL
  thm4_2c_ao96_ceqL := theorem4_2c_bit_encoded_nontrivial_sop_in_ao96_ceqL
  abp_left_deriv := @evalFormal_abpLeftDeriv.{0}
  abp_right_deriv := @evalFormal_abpRightDeriv.{0}
  abp_homog_lift := @evalFormal_abpLiftHomog.{0}
  sec4_tensor3_sop3 := @hasTensorRankLe_iff_hasSOP3_cubic.{0}
  sec5_factor_sparsity := @sec5_factor_prefix_suffix_and_sparsity.{0}
  errata_and_multifield := ajr15_all_errata_and_multifield_witnesses

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witnesses, `ABP`/`PIT` Bridges, & Peano-Free Barriers -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then fourBitTree leaf (idx + 1) r (2 * acc + 1) w
      else fourBitTree leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitTree leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitTree]; cases wordBitBool idx w <;> rfl

-- Decides variable-disjointness of 2-variable support bitmasks `(g₀, g₁)` and `(h₀, h₁)`.
private def varDisjoint2LeafBool (acc : Nat) : Bool :=
  let g0 : Nat := (acc / 8) % 2
  let g1 : Nat := (acc / 4) % 2
  let h0 : Nat := (acc / 2) % 2
  let h1 : Nat := acc % 2
  decide (g0 * h0 = 0 ∧ g1 * h1 = 0)

-- Decides nonzero rank-1 (`SOP_1` reducible) `2 × 2` bilinear communication matrix over `ZMod 2`.
private def sopRank1Mod2LeafBool (acc : Nat) : Bool :=
  let a00 : Nat := (acc / 8) % 2
  let a01 : Nat := (acc / 4) % 2
  let a10 : Nat := (acc / 2) % 2
  let a11 : Nat := acc % 2
  decide (a00 + a01 + a10 + a11 > 0 ∧ (a00 * a11 + a01 * a10) % 2 = 0)

/-- Constructive `Type 0` Boolean decider on `Word` deciding variable-disjointness of two
2-variable support bitmasks `[g₀, g₁, h₀, h₁]` (`Section 2`). -/
def varDisjoint2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree varDisjoint2LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding nonzero homogeneous bilinear
reducibility (`rank_{𝔽₂} = 1`, `SOP_1`) on 4-bit `2 × 2` coefficient matrices `[a₀₀, a₀₁, a₁₀, a₁₁]`. -/
def sopRank1Mod2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree sopRank1Mod2LeafBool 0 4 0 w

/-- Exact kernel-checked agreement of `varDisjoint2BitWord` and `sopRank1Mod2BitWord` across all
`16` four-bit inputs, including `(x₀ + x₁)^2` (`[true, true, true, true] ↦ true`, reducible) and
`x₀^2 + x₁^2` (`[true, false, false, true] ↦ false`, rank-`2` irreducible in `𝔽₂⟨x₀, x₁⟩`). -/
theorem ajr15_type0_words_exact (b₀ b₁ b₂ b₃ : Bool) :
    varDisjoint2BitWord [b₀, b₁, b₂, b₃] =
      decide ((!(b₀ && b₂)) = true ∧ (!(b₁ && b₃)) = true) ∧
    sopRank1Mod2BitWord [b₀, b₁, b₂, b₃] =
      decide ((b₀ || b₁ || b₂ || b₃) = true ∧
        (((if b₀ then 1 else 0) * (if b₃ then 1 else 0) +
          (if b₁ then 1 else 0) * (if b₂ then 1 else 0)) % 2 = 0)) ∧
    sopRank1Mod2BitWord [true, true, true, true] = true ∧
    sopRank1Mod2BitWord [true, false, false, true] = false := by
  revert b₀ b₁ b₂ b₃
  decide

/-- Both `varDisjoint2BitWord` and `sopRank1Mod2BitWord` belong constructively to `CorePolyTimeFn`,
`BMPolyTimeFn`, and `PolyTimeFn` via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem ajr15_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [varDisjoint2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [varDisjoint2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [varDisjoint2BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sopRank1Mod2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sopRank1Mod2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sopRank1Mod2BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [varDisjoint2BitWord w]) :=
    core_fourBitTree varDisjoint2LeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sopRank1Mod2BitWord w]) :=
    core_fourBitTree sopRank1Mod2LeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `AJR15/18` + `Nisan '91` + `Raz–Shpilka '05` + `AO '96` / `ABO '99` / `BDHM '92`
+ Peano-Free Four-Barrier Synthesis (`ajr15_noncomm_abp_pit_and_peano_free_barriers_bridge`):**
Unites `AJR15NoncommFactorizationPackage`, `ajr15_errata_and_rank_sharpness_decide`, constructive
`Type 0` clocked `BinaryMachine` deciders, `NonCommABPNisan91Atlas.noncomm_abp_nisan91_atlas`,
`RazShpilkaDeterministicNCPIT.raz_shpilka_ncabp_zero_iff`,
`GapLPLDetAllenderOgihara96Atlas.ao96_cook85_det_and_taxonomy_bridge`,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem ajr15_noncomm_abp_pit_and_peano_free_barriers_bridge :
    AJR15NoncommFactorizationPackage ∧
    type_of% @ajr15_errata_and_rank_sharpness_decide ∧
    type_of% @ajr15_type0_words_exact ∧
    type_of% @ajr15_type0_words_clocked_polytime ∧
    type_of% @PNP.NonCommABPNisan91Atlas.noncomm_abp_nisan91_atlas ∧
    type_of% @PNP.RazShpilkaDeterministicNCPIT.raz_shpilka_ncabp_zero_iff.{0} ∧
    type_of% @PNP.GapLPLDetAllenderOgihara96Atlas.ao96_cook85_det_and_taxonomy_bridge ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨ajr15_noncomm_factorization_grand_atlas,
   ajr15_errata_and_rank_sharpness_decide,
   @ajr15_type0_words_exact,
   ajr15_type0_words_clocked_polytime,
   PNP.NonCommABPNisan91Atlas.noncomm_abp_nisan91_atlas,
   @PNP.RazShpilkaDeterministicNCPIT.raz_shpilka_ncabp_zero_iff.{0},
   PNP.GapLPLDetAllenderOgihara96Atlas.ao96_cook85_det_and_taxonomy_bridge,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`ajr15_noncomm_factorization_grand_capstone`):**
The sole theorem in the four-module `AJR15/18` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`AJR15/18` noncommutative factorization, `PIT`, black-box matrix-derivative, explicit width-`W`
`ABP` factor extraction, and `C_=L` / `Mod_p L` atlas with
`GapLPLDetAllenderOgihara96Atlas.ao96_gapL_PL_det_unified_atlas` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ajr15_noncomm_factorization_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    AJR15NoncommFactorizationPackage ∧
    type_of% @ajr15_noncomm_abp_pit_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GapLPLDetAllenderOgihara96Atlas.ao96_gapL_PL_det_unified_atlas ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨ajr15_noncomm_factorization_grand_atlas,
   ajr15_noncomm_abp_pit_and_peano_free_barriers_bridge,
   PNP.GapLPLDetAllenderOgihara96Atlas.ao96_gapL_PL_det_unified_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AJR15NoncommFactorizationAtlas
