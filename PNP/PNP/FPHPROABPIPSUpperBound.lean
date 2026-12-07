/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FunctionalLowerBoundMethodIPS
import PNP.RazborovPCPHPLowerBound

/-!
# Polynomial-Size `ROABP-IPS_LIN` Refutations of `FPHP_n^{n+1}`

This module constructs explicit polynomial-size fixed-order `ROABP-IPS_LIN` refutations
(`FixedOrderROABPIPSProof ℚ (fphpAxioms ℚ (n + 1) n)`) over `ℚ`, together with a
size-transparent linear `FPHP` presentation (`linFphpAxioms`) that bridges directly to
Razborov's exponential `NS` and `PC` lower bounds for strict circuit proof complexity
separations `NS_ℚ, PC_ℚ ⊊_p ROABP-IPS_LIN_ℚ` (Forbes–Shpilka–Tzameret–Wigderson,
*CCC 2016* / *Theory of Computing* 17(10), 2021, `ECCC TR16-098`).
-/

namespace PNP.FPHPROABPIPSUpperBound

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.RazborovPCPHPLowerBound
open PNP.ROABPAndEvalDimension
open PNP.FunctionalLowerBoundMethodIPS

private def fallingPoly {S : Type} [CommRing S] (T : S) : Nat → S
  | 0 => 1
  | r + 1 => fallingPoly T r * (T - (r : S))

private theorem list_map_finRange_sum_eq {S : Type} [CommSemiring S] :
    ∀ (m : Nat) (f : Fin m → S), ((List.finRange m).map f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
        List.map_map]
      congr 1

/-! ## Section 3: Polynomial-Size `ROABP-IPS_LIN` Refutation of `FPHP_n^{n+1}` & `NS, PC ⊊_p ROABP-IPS_LIN` -/

section FPHPRefutationAndLowerHierarchy

/-- Reciprocal factorial `1 / d!` in `ℚ`, positive and exact for all `d : Nat`. -/
private def invFactRat (d : Nat) : ℚ :=
  (d.factorial : ℚ)⁻¹

private theorem invFactRat_zero : invFactRat 0 = 1 := by
  simp [invFactRat]

private theorem invFactRat_mul_factorial (d : Nat) :
    invFactRat d * (d.factorial : ℚ) = 1 := by
  unfold invFactRat
  have hne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.factorial_pos d))
  exact inv_mul_cancel₀ hne

private theorem choose_mul_invFactRat (d r : Nat) (hr : r ≤ d) :
    (d.choose r : ℚ) * invFactRat d = invFactRat r * invFactRat (d - r) := by
  have hmul : (d.choose r * r.factorial * (d - r).factorial : Nat) = d.factorial := by
    exact Nat.choose_mul_factorial_mul_factorial hr
  have hq : (d.choose r : ℚ) * (r.factorial : ℚ) * ((d - r).factorial : ℚ) = (d.factorial : ℚ) := by
    exact_mod_cast hmul
  have hd_ne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.factorial_pos d))
  have hch_ne : (d.choose r : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hq
    exact hd_ne hq.symm
  unfold invFactRat
  have hinv : (d.factorial : ℚ)⁻¹ =
      (d.choose r : ℚ)⁻¹ * (r.factorial : ℚ)⁻¹ * ((d - r).factorial : ℚ)⁻¹ := by
    rw [← hq, mul_inv, mul_inv]
  rw [hinv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hch_ne, one_mul]

/-- Superdiagonal nilpotent shift matrix `(N)_{a,b} = 1` iff `b = a + 1`. -/
private def nilpShiftMat (R : Type) [Zero R] [One R] (w : Nat) : Matrix (Fin w) (Fin w) R :=
  fun a b => if b.val = a.val + 1 then 1 else 0

private theorem nilpShiftMat_pow {S : Type} [CommRing S] (w : Nat) :
    ∀ (d : Nat) (a b : Fin w),
      (nilpShiftMat S w ^ d) a b = if b.val = a.val + d then 1 else 0
  | 0, a, b => by
      simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
      by_cases h : a = b
      · subst h; simp
      · have hne : b.val ≠ a.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hne]
  | d + 1, a, b => by
      rw [pow_succ, Matrix.mul_apply]
      have ih := nilpShiftMat_pow (S := S) w d a
      have hterm : ∀ k : Fin w,
          (nilpShiftMat S w ^ d) a k * nilpShiftMat S w k b =
            if k.val = a.val + d ∧ b.val = a.val + (d + 1) then 1 else 0 := by
        intro k
        rw [ih k]
        dsimp only [nilpShiftMat]
        split_ifs with h1 h2 h3 <;> try simp_all <;> omega
      simp_rw [hterm]
      by_cases hb : b.val = a.val + (d + 1)
      · have hk_lt : a.val + d < w := by have := b.isLt; omega
        let k₀ : Fin w := ⟨a.val + d, hk_lt⟩
        rw [Finset.sum_eq_single k₀]
        · simp [k₀, hb]
        · intro k _ hkne
          have hv : k.val ≠ a.val + d := fun hv => hkne (Fin.ext hv)
          simp [hv]
        · intro hk_not
          exfalso; exact hk_not (Finset.mem_univ k₀)
      · simp [hb]

/-- Truncated nilpotent exponential matrix `expNilpMat w ι t`, entry `(a, b)` equals
`ι(1/(b-a)!) * t^(b-a)` for `a ≤ b` and `0` otherwise. -/
private def expNilpMat {S : Type} [CommRing S] (w : Nat) (ι : ℚ →+* S) (t : S) :
    Matrix (Fin w) (Fin w) S :=
  fun a b => if _h : a.val ≤ b.val then ι (invFactRat (b.val - a.val)) * t ^ (b.val - a.val) else 0

private theorem expNilpMat_zero {S : Type} [CommRing S] (w : Nat) (ι : ℚ →+* S) :
    expNilpMat w ι 0 = 1 := by
  ext a b
  dsimp only [expNilpMat, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp [invFactRat_zero]
  · by_cases hle : a.val ≤ b.val
    · have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
      have hpos : b.val - a.val ≠ 0 := by omega
      simp [hab, hle, zero_pow hpos]
    · simp [hab, hle]

private theorem expNilpMat_add {S : Type} [CommRing S] (w : Nat) (ι : ℚ →+* S) (s t : S) :
    expNilpMat w ι s * expNilpMat w ι t = expNilpMat w ι (s + t) := by
  ext a b
  dsimp only [Matrix.mul_apply, expNilpMat]
  by_cases hab : a.val ≤ b.val
  · simp only [hab, ↓reduceDIte]
    let d := b.val - a.val
    have hsplit : (∑ k : Fin w,
        (if _hk1 : a.val ≤ k.val then ι (invFactRat (k.val - a.val)) * s ^ (k.val - a.val) else 0) *
        (if _hk2 : k.val ≤ b.val then ι (invFactRat (b.val - k.val)) * t ^ (b.val - k.val) else 0)) =
        ∑ r : Fin (d + 1),
          (ι (invFactRat r.val) * s ^ r.val) *
            (ι (invFactRat (d - r.val)) * t ^ (d - r.val)) := by
      let f : Nat → S := fun k =>
        if _h : a.val ≤ k ∧ k ≤ b.val then
          (ι (invFactRat (k - a.val)) * s ^ (k - a.val)) *
            (ι (invFactRat (b.val - k)) * t ^ (b.val - k))
        else 0
      have hL : (∑ k : Fin w,
          (if _hk1 : a.val ≤ k.val then ι (invFactRat (k.val - a.val)) * s ^ (k.val - a.val) else 0) *
          (if _hk2 : k.val ≤ b.val then ι (invFactRat (b.val - k.val)) * t ^ (b.val - k.val) else 0)) =
          ∑ k : Fin w, f k.val := by
        apply Finset.sum_congr rfl; intro k _
        by_cases h1 : a.val ≤ k.val <;> by_cases h2 : k.val ≤ b.val <;> simp [f, h1, h2]
      have hFinW : ∑ k : Fin w, f k.val = ∑ k ∈ Finset.range w, f k :=
        Fin.sum_univ_eq_sum_range _ w
      have hSub : ∀ k ∈ Finset.range w, k ∉ Finset.Icc a.val b.val → f k = 0 := by
        intro k _ hk; dsimp only [f]; rw [Finset.mem_Icc] at hk; split_ifs <;> simp_all
      have hIcc_sub : Finset.Icc a.val b.val ⊆ Finset.range w := by
        intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; exact lt_of_le_of_lt hk.2 b.isLt
      rw [hL, hFinW, ← Finset.sum_subset hIcc_sub hSub]
      have hIco : Finset.Icc a.val b.val = Finset.image (fun r => a.val + r) (Finset.range (d + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, d]
        constructor
        · intro hk; exact ⟨k - a.val, by omega, by omega⟩
        · rintro ⟨r, hr, rfl⟩; omega
      rw [hIco, Finset.sum_image (fun r₁ _ r₂ _ h => Nat.add_left_cancel h)]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      have hr_le : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
      have h1 : a.val ≤ a.val + r.val := Nat.le_add_right _ _
      have h2 : a.val + r.val ≤ b.val := by dsimp only [d] at hr_le; omega
      have h3 : b.val - (a.val + r.val) = d - r.val := by dsimp only [d]; omega
      dsimp only [f]
      simp [h1, h2, h3]
    rw [hsplit]
    have hbin : ι (invFactRat d) * (s + t) ^ d =
        ∑ r : Fin (d + 1), ι (invFactRat d * (d.choose r.val : ℚ)) * (s ^ r.val * t ^ (d - r.val)) := by
      rw [add_pow, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_mul, map_natCast]
      ring
    rw [hbin]
    apply Finset.sum_congr rfl
    intro r _
    have hr_le : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
    have hch := choose_mul_invFactRat d r.val hr_le
    rw [mul_comm (invFactRat d), hch, map_mul]
    ring
  · simp only [hab, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h1 h2
    · exfalso; exact hab (le_trans h1 h2)
    · simp
    · simp
    · simp

/-- Coefficient list `[c₀, c₁, ..., c_{w-1}]` for `expNilpMat w ι s`. -/
private def expNilpMatPoly (w : Nat) : MatPoly ℚ w :=
  (List.finRange w).map fun d => invFactRat d.val • nilpShiftMat ℚ w ^ d.val

private theorem expNilpMatPoly_length (w : Nat) : (expNilpMatPoly w).length = w := by
  simp [expNilpMatPoly]

private theorem evalMatPoly_expNilpMatPoly {S : Type} [CommRing S] (w : Nat) (ι : ℚ →+* S) (s : S) :
    evalMatPoly ι s (expNilpMatPoly w) = expNilpMat w ι s := by
  have hgen : ∀ (k r : Nat), k + r ≤ w →
      evalMatPoly ι s ((List.finRange k).map fun d =>
        invFactRat (r + d.val) • nilpShiftMat ℚ w ^ (r + d.val)) =
      fun a b =>
        if _h : a.val + r ≤ b.val ∧ b.val < a.val + r + k then
          ι (invFactRat (b.val - a.val)) * s ^ (b.val - a.val - r)
        else 0 := by
    intro k
    induction k with
    | zero =>
        intro r _
        ext a b
        simp only [List.finRange_zero, List.map_nil, evalMatPoly, Matrix.zero_apply, Nat.add_zero]
        by_cases h : a.val + r ≤ b.val ∧ b.val < a.val + r
        · exfalso; omega
        · simp [h]
    | succ k ih =>
        intro r hkr
        rw [List.finRange_succ, List.map_cons, evalMatPoly, List.map_map]
        have hcomp : ((List.finRange k).map ((fun d : Fin (k + 1) =>
            invFactRat (r + d.val) • nilpShiftMat ℚ w ^ (r + d.val)) ∘ Fin.succ)) =
            (List.finRange k).map fun d : Fin k =>
              invFactRat (r + 1 + d.val) • nilpShiftMat ℚ w ^ (r + 1 + d.val) := by
          apply List.map_congr_left
          intro d _
          have hadd : r + (d.val + 1) = r + 1 + d.val := by omega
          simp [hadd]
        rw [hcomp, ih (r + 1) (by omega)]
        ext a b
        change ι ((invFactRat r • nilpShiftMat ℚ w ^ r) a b) +
            s * (if _h : a.val + (r + 1) ≤ b.val ∧ b.val < a.val + (r + 1) + k then
              ι (invFactRat (b.val - a.val)) * s ^ (b.val - a.val - (r + 1)) else 0) =
          if _h : a.val + r ≤ b.val ∧ b.val < a.val + r + (k + 1) then
            ι (invFactRat (b.val - a.val)) * s ^ (b.val - a.val - r) else 0
        dsimp only [Matrix.smul_apply, smul_eq_mul]
        rw [nilpShiftMat_pow (S := ℚ) w r a b]
        by_cases h1 : b.val = a.val + r
        · simp [h1]
        · have heq : (a.val + (r + 1) ≤ b.val ∧ b.val < a.val + (r + 1) + k) ↔
              (a.val + r ≤ b.val ∧ b.val < a.val + r + (k + 1)) := by omega
          by_cases h2 : a.val + (r + 1) ≤ b.val ∧ b.val < a.val + (r + 1) + k
          · have h3 : a.val + r ≤ b.val ∧ b.val < a.val + r + (k + 1) := heq.mp h2
            have hsub : b.val - a.val - r = (b.val - a.val - (r + 1)) + 1 := by omega
            simp [h1, h2, h3]
            rw [hsub, pow_succ']
            ring
          · have h3 : ¬ (a.val + r ≤ b.val ∧ b.val < a.val + r + (k + 1)) := fun h => h2 (heq.mpr h)
            simp [h1, h2, h3]
  have hres := hgen w 0 (by omega)
  simp only [Nat.zero_add] at hres
  rw [expNilpMatPoly, hres]
  ext a b
  dsimp only [expNilpMat]
  by_cases hle : a.val ≤ b.val
  · have hlt : b.val < a.val + w := by have := b.isLt; omega
    simp [hle, hlt]
  · simp [hle]

/-- Exponential state vector `v(s)_a = ι(1/a!) * s^a` for `a : Fin w`. -/
private def expStateVec (w : Nat) {S : Type} [CommRing S] (ι : ℚ →+* S) (s : S) : Fin w → S :=
  fun a => ι (invFactRat a.val) * s ^ a.val

private theorem expStateVec_zero {S : Type} [CommRing S] (w : Nat) (ι : ℚ →+* S) :
    expStateVec w ι 0 = fun a => if a.val = 0 then 1 else 0 := by
  ext a
  dsimp only [expStateVec]
  cases ha : a.val with
  | zero => simp [invFactRat_zero]
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

private theorem vecMul_expStateVec_expNilpMat {S : Type} [CommRing S] (w : Nat)
    (ι : ℚ →+* S) (s t : S) :
    vecMul (expStateVec w ι s) (expNilpMat w ι t) = expStateVec w ι (s + t) := by
  cases w with
  | zero => ext a; exact Fin.elim0 a
  | succ w' =>
      have hrow : ∀ a : Fin (w' + 1),
          (expNilpMat (w' + 1) ι s) ⟨0, Nat.zero_lt_succ w'⟩ a = expStateVec (w' + 1) ι s a := by
        intro a; simp [expNilpMat, expStateVec]
      have hprod := congrFun (congrFun (expNilpMat_add (w' + 1) ι s t) ⟨0, Nat.zero_lt_succ w'⟩)
      ext b
      have hb := hprod b
      dsimp only [Matrix.mul_apply, Matrix.vecMul, dotProduct]
      calc ∑ a : Fin (w' + 1), expStateVec (w' + 1) ι s a * expNilpMat (w' + 1) ι t a b
          = ∑ a : Fin (w' + 1),
              expNilpMat (w' + 1) ι s ⟨0, Nat.zero_lt_succ w'⟩ a * expNilpMat (w' + 1) ι t a b := by
            apply Finset.sum_congr rfl; intro a _; rw [hrow a]
        _ = expNilpMat (w' + 1) ι (s + t) ⟨0, Nat.zero_lt_succ w'⟩ b := hb
        _ = expStateVec (w' + 1) ι (s + t) b := by simp [expNilpMat, expStateVec]

/-- Univariate polynomial in the sum `∑_{v : Fin N} x v` compiled to an `ROABP ℚ N (D + 1)` in
any variable ordering `σ`, provided `cs.length ≤ D + 1`. -/
private def polyOfSumROABP {N : Nat} (σ : VarOrder N) (D : Nat) (cs : List ℚ) :
    ROABP ℚ N (D + 1) where
  order := σ
  init := fun a => if a.val = 0 then 1 else 0
  layers := fun _ => expNilpMatPoly (D + 1)
  final := fun b => (b.val.factorial : ℚ) * cs.getD b.val 0

private theorem polyOfSumROABP_maxLayerLen {N : Nat} (σ : VarOrder N) (D : Nat) (cs : List ℚ) :
    (polyOfSumROABP σ D cs).maxLayerLen ≤ D + 1 := by
  unfold ROABP.maxLayerLen
  have hfold : ∀ (ks : List (Fin N)),
      (ks.map fun k => ((polyOfSumROABP σ D cs).layers k).length).foldr max 0 ≤ D + 1 := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hlen : ((polyOfSumROABP σ D cs).layers k).length = D + 1 := expNilpMatPoly_length _
        rw [hlen]
        exact max_le (le_refl _) ih
  exact hfold (List.finRange N)

private theorem evalUniPoly_sum_getD {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (u : S) :
    ∀ (k : Nat) (cs : List R), cs.length ≤ k →
      (∑ b : Fin k, u ^ b.val * ι (cs.getD b.val 0)) = evalUniPoly ι u cs
  | _, [], _ => by simp [evalUniPoly]
  | 0, _ :: _, hlen => by simp at hlen
  | k + 1, c :: cs, hlen => by
      have ih := evalUniPoly_sum_getD ι u k cs (by simp at hlen; omega)
      rw [Fin.sum_univ_succ, evalUniPoly, ← ih]
      simp only [Fin.val_zero, pow_zero, one_mul, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, Fin.val_succ, List.getElem?_cons_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_succ']
      ring

private theorem evalHom_polyOfSumROABP {N : Nat} (σ : VarOrder N) (D : Nat) (cs : List ℚ)
    (hcs : cs.length ≤ D + 1) {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin N → S) :
    (polyOfSumROABP σ D cs).evalHom ι x = evalUniPoly ι ((List.finRange N).map x |>.sum) cs := by
  have hlayer : ∀ ks : List (Fin N),
      (polyOfSumROABP σ D cs).evalLayerList ι x ks =
        expNilpMat (D + 1) ι ((ks.map fun k => x (σ.posToVar k)).sum) := by
    intro ks
    induction ks with
    | nil =>
        simp only [ROABP.evalLayerList, List.map_nil, prodMatList, List.sum_nil]
        exact (expNilpMat_zero (D + 1) ι).symm
    | cons k ks ih =>
        simp only [ROABP.evalLayerList, List.map_cons, prodMatList, List.sum_cons] at ih ⊢
        change evalMatPoly ι (x (σ.posToVar k)) (expNilpMatPoly (D + 1)) *
            (polyOfSumROABP σ D cs).evalLayerList ι x ks = _
        rw [evalMatPoly_expNilpMatPoly]
        change expNilpMat (D + 1) ι (x (σ.posToVar k)) *
            prodMatList (List.map (fun k =>
              evalMatPoly ι (x ((polyOfSumROABP σ D cs).order.posToVar k))
                ((polyOfSumROABP σ D cs).layers k)) ks) = _
        rw [ih, expNilpMat_add]
  unfold ROABP.evalHom
  rw [hlayer]
  have hinit : (fun a : Fin (D + 1) => ι ((polyOfSumROABP σ D cs).init a)) =
      expStateVec (D + 1) ι 0 := by
    rw [expStateVec_zero]
    ext a
    dsimp only [polyOfSumROABP]
    split_ifs <;> simp
  have hsum_perm : ((List.finRange N).map fun k => x (σ.posToVar k)).sum =
      ((List.finRange N).map x).sum := by
    rw [list_map_finRange_sum_eq N (fun k => x (σ.posToVar k)), list_map_finRange_sum_eq N x]
    let e : Fin N ≃ Fin N :=
      { toFun := σ.posToVar
        invFun := σ.varToPos
        left_inv := σ.left_inv
        right_inv := σ.right_inv }
    exact Fintype.sum_equiv e (fun k => x (σ.posToVar k)) x (fun _ => rfl)
  rw [hinit, hsum_perm]
  have hvm : vecMul (expStateVec (D + 1) ι 0) (expNilpMat (D + 1) ι (((List.finRange N).map x).sum)) =
      expStateVec (D + 1) ι (((List.finRange N).map x).sum) := by
    rw [vecMul_expStateVec_expNilpMat, zero_add]
  rw [hvm]
  dsimp only [dotProduct, expStateVec, polyOfSumROABP]
  have hdot : (∑ b : Fin (D + 1),
      (ι (invFactRat b.val) * ((List.finRange N).map x).sum ^ b.val) *
        ι ((b.val.factorial : ℚ) * cs.getD b.val 0)) =
      ∑ b : Fin (D + 1), ((List.finRange N).map x).sum ^ b.val * ι (cs.getD b.val 0) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [map_mul]
    calc (ι (invFactRat b.val) * ((List.finRange N).map x).sum ^ b.val) *
          (ι (b.val.factorial : ℚ) * ι (cs.getD b.val 0))
        = (ι (invFactRat b.val * (b.val.factorial : ℚ))) *
            (((List.finRange N).map x).sum ^ b.val * ι (cs.getD b.val 0)) := by
          rw [map_mul]; ring
      _ = ((List.finRange N).map x).sum ^ b.val * ι (cs.getD b.val 0) := by
          rw [invFactRat_mul_factorial, map_one, one_mul]
  rw [hdot]
  exact evalUniPoly_sum_getD ι _ (D + 1) cs hcs

/-! ### Univariate Pigeon Quotient and Bivariate Column-Telescoping Identities -/

private def listScaleℚ (c : ℚ) (cs : List ℚ) : List ℚ :=
  cs.map fun a => c * a

private theorem listScaleℚ_length (c : ℚ) (cs : List ℚ) :
    (listScaleℚ c cs).length = cs.length := by
  simp [listScaleℚ]

private theorem evalUniPoly_listScaleℚ {S : Type} [CommRing S] (ι : ℚ →+* S) (u : S) (c : ℚ) :
    ∀ cs : List ℚ, evalUniPoly ι u (listScaleℚ c cs) = ι c * evalUniPoly ι u cs
  | [] => by simp [listScaleℚ, evalUniPoly]
  | a :: as => by
      simp only [listScaleℚ, List.map_cons, evalUniPoly, map_mul]
      rw [← listScaleℚ, evalUniPoly_listScaleℚ ι u c as]
      ring

private def listAddℚ : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAddℚ xs ys

private theorem listAddℚ_length_le :
    ∀ xs ys : List ℚ, (listAddℚ xs ys).length ≤ max xs.length ys.length
  | [], ys => by simp [listAddℚ]
  | x :: xs, [] => by simp [listAddℚ]
  | x :: xs, y :: ys => by
      have ih := listAddℚ_length_le xs ys
      simp only [listAddℚ, List.length_cons] at ih ⊢
      omega

private theorem evalUniPoly_listAddℚ {S : Type} [CommRing S] (ι : ℚ →+* S) (u : S) :
    ∀ xs ys : List ℚ,
      evalUniPoly ι u (listAddℚ xs ys) = evalUniPoly ι u xs + evalUniPoly ι u ys
  | [], ys => by simp [listAddℚ, evalUniPoly]
  | x :: xs, [] => by simp [listAddℚ, evalUniPoly]
  | x :: xs, y :: ys => by
      rw [listAddℚ, evalUniPoly, evalUniPoly, evalUniPoly, evalUniPoly_listAddℚ ι u xs ys, map_add]
      ring

private def fallingCoeffs : Nat → List ℚ
  | 0 => [1]
  | k + 1 => listAddℚ (0 :: fallingCoeffs k) (listScaleℚ (-(k : ℚ)) (fallingCoeffs k))

private theorem fallingCoeffs_length_le : ∀ k : Nat, (fallingCoeffs k).length ≤ k + 1
  | 0 => by simp [fallingCoeffs]
  | k + 1 => by
      have ih := fallingCoeffs_length_le k
      have h1 : (0 :: fallingCoeffs k).length ≤ k + 2 := by simp; omega
      have h2 : (listScaleℚ (-(k : ℚ)) (fallingCoeffs k)).length ≤ k + 1 := by
        rw [listScaleℚ_length]; exact ih
      rw [fallingCoeffs]
      exact le_trans (listAddℚ_length_le _ _) (max_le h1 (by omega))

private theorem evalUniPoly_fallingCoeffs {S : Type} [CommRing S] (ι : ℚ →+* S) (u : S) :
    ∀ k : Nat, evalUniPoly ι u (fallingCoeffs k) = fallingPoly u k
  | 0 => by simp [fallingCoeffs, evalUniPoly, fallingPoly]
  | k + 1 => by
      have ih := evalUniPoly_fallingCoeffs ι u k
      rw [fallingCoeffs, evalUniPoly_listAddℚ, evalUniPoly, map_zero, zero_add,
        evalUniPoly_listScaleℚ, ih, map_neg, map_natCast]
      change u * fallingPoly u k + -(k : S) * fallingPoly u k = fallingPoly u k * (u - (k : S))
      ring

private def pigeonDivPoly {S : Type} [CommRing S] (a : S) : Nat → S → S
  | 0, _ => 0
  | k + 1, u => (a - (k : S)) * pigeonDivPoly a k u + fallingPoly u k

private theorem mul_pigeonDivPoly {S : Type} [CommRing S] (a u : S) :
    ∀ k : Nat, (a - u) * pigeonDivPoly a k u = fallingPoly a k - fallingPoly u k
  | 0 => by simp [pigeonDivPoly, fallingPoly]
  | k + 1 => by
      have ih := mul_pigeonDivPoly a u k
      rw [pigeonDivPoly]
      change (a - u) * ((a - (k : S)) * pigeonDivPoly a k u + fallingPoly u k) =
        fallingPoly a k * (a - (k : S)) - fallingPoly u k * (u - (k : S))
      calc (a - u) * ((a - (k : S)) * pigeonDivPoly a k u + fallingPoly u k)
          = (a - (k : S)) * ((a - u) * pigeonDivPoly a k u) + (a - u) * fallingPoly u k := by ring
        _ = (a - (k : S)) * (fallingPoly a k - fallingPoly u k) + (a - u) * fallingPoly u k := by
            rw [ih]
        _ = fallingPoly a k * (a - (k : S)) - fallingPoly u k * (u - (k : S)) := by ring

private def pigeonDivCoeffs (a : ℚ) : Nat → List ℚ
  | 0 => []
  | k + 1 => listAddℚ (listScaleℚ (a - (k : ℚ)) (pigeonDivCoeffs a k)) (fallingCoeffs k)

private theorem pigeonDivCoeffs_length_le (a : ℚ) :
    ∀ k : Nat, (pigeonDivCoeffs a k).length ≤ k
  | 0 => by simp [pigeonDivCoeffs]
  | k + 1 => by
      have ih := pigeonDivCoeffs_length_le a k
      have h1 : (listScaleℚ (a - (k : ℚ)) (pigeonDivCoeffs a k)).length ≤ k := by
        rw [listScaleℚ_length]; exact ih
      have h2 : (fallingCoeffs k).length ≤ k + 1 := fallingCoeffs_length_le k
      rw [pigeonDivCoeffs]
      exact le_trans (listAddℚ_length_le _ _) (max_le (by omega) h2)

private theorem evalUniPoly_pigeonDivCoeffs {S : Type} [CommRing S]
    (ι : ℚ →+* S) (a : ℚ) (u : S) :
    ∀ k : Nat, evalUniPoly ι u (pigeonDivCoeffs a k) = pigeonDivPoly (ι a) k u
  | 0 => by simp [pigeonDivCoeffs, pigeonDivPoly, evalUniPoly]
  | k + 1 => by
      have ih := evalUniPoly_pigeonDivCoeffs ι a u k
      rw [pigeonDivCoeffs, evalUniPoly_listAddℚ, evalUniPoly_listScaleℚ, ih,
        evalUniPoly_fallingCoeffs, pigeonDivPoly, map_sub, map_natCast]

private def linColStep {S : Type} [CommRing S] (k : Nat) (T C : S) : S :=
  (T - ((k + 1 : Nat) : S)) + ((k + 2 : Nat) : S) * C

private def holeQuotRec {S : Type} [CommRing S] : Nat → S → S → S
  | 0, _, _ => 1
  | k + 1, T, C =>
      holeQuotRec k T C * (T + C - ((k + 2 : Nat) : S)) +
        ((k + 2 : Nat) : S) * fallingPoly T (k + 1)

private theorem mul_holeQuotRec {S : Type} [CommRing S] (T C : S) :
    ∀ k : Nat,
      (C ^ 2 - C) * holeQuotRec k T C =
        fallingPoly (T + C) (k + 2) - linColStep k T C * fallingPoly T (k + 1)
  | 0 => by
      simp [holeQuotRec, linColStep, fallingPoly]
      ring
  | k + 1 => by
      have ih := mul_holeQuotRec T C k
      rw [holeQuotRec]
      change (C ^ 2 - C) * (holeQuotRec k T C * (T + C - ((k + 2 : Nat) : S)) +
            ((k + 2 : Nat) : S) * fallingPoly T (k + 1)) =
          fallingPoly (T + C) (k + 2) * (T + C - ((k + 2 : Nat) : S)) -
            linColStep (k + 1) T C * (fallingPoly T (k + 1) * (T - ((k + 1 : Nat) : S)))
      calc (C ^ 2 - C) * (holeQuotRec k T C * (T + C - ((k + 2 : Nat) : S)) +
              ((k + 2 : Nat) : S) * fallingPoly T (k + 1))
          = ((C ^ 2 - C) * holeQuotRec k T C) * (T + C - ((k + 2 : Nat) : S)) +
              ((k + 2 : Nat) : S) * (C ^ 2 - C) * fallingPoly T (k + 1) := by ring
        _ = (fallingPoly (T + C) (k + 2) - linColStep k T C * fallingPoly T (k + 1)) *
              (T + C - ((k + 2 : Nat) : S)) +
              ((k + 2 : Nat) : S) * (C ^ 2 - C) * fallingPoly T (k + 1) := by rw [ih]
        _ = fallingPoly (T + C) (k + 2) * (T + C - ((k + 2 : Nat) : S)) -
              linColStep (k + 1) T C * (fallingPoly T (k + 1) * (T - ((k + 1 : Nat) : S))) := by
            unfold linColStep
            push_cast
            ring

private def evalBivarPoly {S : Type} [CommRing S] (ι : ℚ →+* S) (T C : S) :
    List (List ℚ) → S
  | [] => 0
  | row :: rows => evalUniPoly ι C row + T * evalBivarPoly ι T C rows

private def bivarAdd : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], ps => ps
  | ps, [] => ps
  | r₁ :: rs₁, r₂ :: rs₂ => listAddℚ r₁ r₂ :: bivarAdd rs₁ rs₂

private theorem evalBivarPoly_bivarAdd {S : Type} [CommRing S]
    (ι : ℚ →+* S) (T C : S) :
    ∀ ps qs : List (List ℚ),
      evalBivarPoly ι T C (bivarAdd ps qs) = evalBivarPoly ι T C ps + evalBivarPoly ι T C qs
  | [], qs => by simp [bivarAdd, evalBivarPoly]
  | r₁ :: rs₁, [] => by simp [bivarAdd, evalBivarPoly]
  | r₁ :: rs₁, r₂ :: rs₂ => by
      rw [bivarAdd, evalBivarPoly, evalBivarPoly, evalBivarPoly, evalUniPoly_listAddℚ,
        evalBivarPoly_bivarAdd ι T C rs₁ rs₂]
      ring

private theorem bivarAdd_bounds :
    ∀ (ps qs : List (List ℚ)) (L R : Nat),
      ps.length ≤ L → qs.length ≤ L →
      (∀ row ∈ ps, row.length ≤ R) → (∀ row ∈ qs, row.length ≤ R) →
      (bivarAdd ps qs).length ≤ L ∧ ∀ row ∈ bivarAdd ps qs, row.length ≤ R
  | [], qs, L, R, _, hq, _, hqr => by dsimp only [bivarAdd]; exact ⟨hq, hqr⟩
  | p :: ps, [], L, R, hp, _, hpr, _ => by dsimp only [bivarAdd]; exact ⟨hp, hpr⟩
  | p :: ps, q :: qs, L, R, hp, hq, hpr, hqr => by
      have hp' : ps.length ≤ L - 1 := by simp at hp; omega
      have hq' : qs.length ≤ L - 1 := by simp at hq; omega
      have ih := bivarAdd_bounds ps qs (L - 1) R hp' hq'
        (fun r hr => hpr r (List.mem_cons_of_mem p hr))
        (fun r hr => hqr r (List.mem_cons_of_mem q hr))
      have hhead : (listAddℚ p q).length ≤ R :=
        le_trans (listAddℚ_length_le p q)
          (max_le (hpr p List.mem_cons_self) (hqr q List.mem_cons_self))
      simp only [bivarAdd, List.length_cons, List.mem_cons]
      refine ⟨by have := ih.1; simp at hp; omega, ?_⟩
      rintro r (rfl | hr)
      · exact hhead
      · exact ih.2 r hr

private def bivarScale (c : ℚ) (ps : List (List ℚ)) : List (List ℚ) :=
  ps.map (listScaleℚ c)

private theorem evalBivarPoly_bivarScale {S : Type} [CommRing S]
    (ι : ℚ →+* S) (T C : S) (c : ℚ) :
    ∀ ps : List (List ℚ), evalBivarPoly ι T C (bivarScale c ps) = ι c * evalBivarPoly ι T C ps
  | [] => by simp [bivarScale, evalBivarPoly]
  | row :: rows => by
      simp only [bivarScale, List.map_cons, evalBivarPoly, evalUniPoly_listScaleℚ]
      rw [← bivarScale, evalBivarPoly_bivarScale ι T C c rows]
      ring

private theorem bivarScale_bounds (c : ℚ) (ps : List (List ℚ)) (L R : Nat)
    (hl : ps.length ≤ L) (hr : ∀ row ∈ ps, row.length ≤ R) :
    (bivarScale c ps).length ≤ L ∧ ∀ row ∈ bivarScale c ps, row.length ≤ R := by
  refine ⟨by simp [bivarScale, hl], ?_⟩
  intro row hrow
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hrow
  rw [listScaleℚ_length]
  exact hr r hr_mem

private def bivarMulC (ps : List (List ℚ)) : List (List ℚ) :=
  ps.map fun row => 0 :: row

private theorem evalBivarPoly_bivarMulC {S : Type} [CommRing S]
    (ι : ℚ →+* S) (T C : S) :
    ∀ ps : List (List ℚ), evalBivarPoly ι T C (bivarMulC ps) = C * evalBivarPoly ι T C ps
  | [] => by simp [bivarMulC, evalBivarPoly]
  | row :: rows => by
      simp only [bivarMulC, List.map_cons, evalBivarPoly, evalUniPoly, map_zero, zero_add]
      rw [← bivarMulC, evalBivarPoly_bivarMulC ι T C rows]
      ring

private def bivarOfUniT (cs : List ℚ) : List (List ℚ) :=
  cs.map fun c => [c]

private theorem evalBivarPoly_bivarOfUniT {S : Type} [CommRing S]
    (ι : ℚ →+* S) (T C : S) :
    ∀ cs : List ℚ, evalBivarPoly ι T C (bivarOfUniT cs) = evalUniPoly ι T cs
  | [] => by simp [bivarOfUniT, evalBivarPoly, evalUniPoly]
  | c :: cs => by
      simp only [bivarOfUniT, List.map_cons, evalBivarPoly, evalUniPoly, mul_zero,
        add_zero]
      rw [← bivarOfUniT, evalBivarPoly_bivarOfUniT ι T C cs]

private def holeQuotCoeffs : Nat → List (List ℚ)
  | 0 => [[1]]
  | k + 1 =>
      bivarAdd (bivarAdd ([] :: holeQuotCoeffs k) (bivarMulC (holeQuotCoeffs k)))
        (bivarAdd (bivarScale (-((k + 2 : Nat) : ℚ)) (holeQuotCoeffs k))
          (bivarScale ((k + 2 : Nat) : ℚ) (bivarOfUniT (fallingCoeffs (k + 1)))))

private theorem holeQuotCoeffs_bounds :
    ∀ k : Nat, (holeQuotCoeffs k).length ≤ k + 2 ∧ ∀ row ∈ holeQuotCoeffs k, row.length ≤ k + 2
  | 0 => by simp [holeQuotCoeffs]
  | k + 1 => by
      have ih := holeQuotCoeffs_bounds k
      have hbT : ([] :: holeQuotCoeffs k).length ≤ k + 3 ∧
          ∀ row ∈ ([] :: holeQuotCoeffs k), row.length ≤ k + 3 := by
        refine ⟨by simp; omega, ?_⟩
        intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hr
        · simp
        · exact le_trans (ih.2 row hr) (by omega)
      have hbC : (bivarMulC (holeQuotCoeffs k)).length ≤ k + 3 ∧
          ∀ row ∈ bivarMulC (holeQuotCoeffs k), row.length ≤ k + 3 := by
        refine ⟨by simp [bivarMulC]; omega, ?_⟩
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        simp only [List.length_cons]
        exact Nat.succ_le_succ (ih.2 r hr)
      have hb1 := bivarAdd_bounds _ _ (k + 3) (k + 3) hbT.1 hbC.1 hbT.2 hbC.2
      have hbS1 := bivarScale_bounds (-((k + 2 : Nat) : ℚ)) (holeQuotCoeffs k) (k + 3) (k + 3)
        (by omega) (fun r hr => le_trans (ih.2 r hr) (by omega))
      have hbU : (bivarOfUniT (fallingCoeffs (k + 1))).length ≤ k + 3 ∧
          ∀ row ∈ bivarOfUniT (fallingCoeffs (k + 1)), row.length ≤ k + 3 := by
        refine ⟨?_, ?_⟩
        · simp only [bivarOfUniT, List.length_map]
          exact le_trans (fallingCoeffs_length_le (k + 1)) (by omega)
        · intro row hrow
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hrow
          simp
      have hbS2 := bivarScale_bounds ((k + 2 : Nat) : ℚ) (bivarOfUniT (fallingCoeffs (k + 1)))
        (k + 3) (k + 3) hbU.1 hbU.2
      have hb2 := bivarAdd_bounds _ _ (k + 3) (k + 3) hbS1.1 hbS2.1 hbS1.2 hbS2.2
      rw [holeQuotCoeffs]
      exact bivarAdd_bounds _ _ (k + 3) (k + 3) hb1.1 hb2.1 hb1.2 hb2.2

private theorem evalBivarPoly_holeQuotCoeffs {S : Type} [CommRing S]
    (ι : ℚ →+* S) (T C : S) :
    ∀ k : Nat, evalBivarPoly ι T C (holeQuotCoeffs k) = holeQuotRec k T C
  | 0 => by simp [holeQuotCoeffs, holeQuotRec, evalBivarPoly, evalUniPoly]
  | k + 1 => by
      have ih := evalBivarPoly_holeQuotCoeffs ι T C k
      rw [holeQuotCoeffs, evalBivarPoly_bivarAdd, evalBivarPoly_bivarAdd, evalBivarPoly_bivarAdd,
        evalBivarPoly, evalUniPoly, zero_add, evalBivarPoly_bivarMulC,
        evalBivarPoly_bivarScale, evalBivarPoly_bivarScale, evalBivarPoly_bivarOfUniT,
        evalUniPoly_fallingCoeffs, ih, holeQuotRec, map_neg, map_natCast]
      ring

/-! ### Column-Major `ROABP`s for Bivariate Prefix-Column Quotients & Suffix Products -/

private theorem div_lt_of_lt_mul_comm {a m n : Nat} (h : a < m * n) : a / m < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ h)

private theorem pos_left_of_lt_mul {a m n : Nat} (h : a < m * n) : 0 < m :=
  Nat.pos_of_ne_zero fun hm => by subst hm; simp at h

private theorem pos_right_of_lt_mul {a m n : Nat} (h : a < m * n) : 0 < n :=
  Nat.pos_of_ne_zero fun hn => by subst hn; simp at h

/-- Column-major variable ordering on `Fin (m * n)`: visits column `0` top-to-bottom
(`(0,0), (1,0), ..., (m-1,0)`), then column `1`, and so on. -/
private def colMajorOrder (m n : Nat) : VarOrder (m * n) where
  posToVar pos :=
    phpVarIdx m n
      ⟨pos.val % m, Nat.mod_lt _ (pos_left_of_lt_mul pos.isLt)⟩
      ⟨pos.val / m, div_lt_of_lt_mul_comm pos.isLt⟩
  varToPos v :=
    ⟨(v.val % n) * m + v.val / n, by
      have hn : 0 < n := pos_right_of_lt_mul v.isLt
      have h1 : v.val % n < n := Nat.mod_lt _ hn
      have h2 : v.val / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ v.isLt)
      calc (v.val % n) * m + v.val / n
          < (v.val % n) * m + m := Nat.add_lt_add_left h2 _
        _ = (v.val % n + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m h1
        _ = m * n := Nat.mul_comm n m⟩
  left_inv pos := by
    apply Fin.ext
    dsimp only [phpVarIdx]
    have hm : 0 < m := pos_left_of_lt_mul pos.isLt
    have hn : 0 < n := pos_right_of_lt_mul pos.isLt
    have hlt1 : pos.val / m < n := div_lt_of_lt_mul_comm pos.isLt
    have hlt2 : pos.val % m < m := Nat.mod_lt _ hm
    have hmod : ((pos.val % m) * n + pos.val / m) % n = pos.val / m := by
      rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
    have hdiv : ((pos.val % m) * n + pos.val / m) / n = pos.val % m := by
      rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    rw [hmod, hdiv]
    calc (pos.val / m) * m + pos.val % m
        = m * (pos.val / m) + pos.val % m := by ring
      _ = pos.val := Nat.div_add_mod pos.val m
  right_inv v := by
    apply Fin.ext
    dsimp only [phpVarIdx]
    have hm : 0 < m := pos_left_of_lt_mul v.isLt
    have hn : 0 < n := pos_right_of_lt_mul v.isLt
    have hlt1 : v.val / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ v.isLt)
    have hlt2 : v.val % n < n := Nat.mod_lt _ hn
    have hmod : ((v.val % n) * m + v.val / n) % m = v.val / n := by
      rw [Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
    have hdiv : ((v.val % n) * m + v.val / n) / m = v.val % n := by
      rw [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    rw [hmod, hdiv]
    calc (v.val / n) * n + v.val % n
        = n * (v.val / n) + v.val % n := by ring
      _ = v.val := Nat.div_add_mod v.val n

private def colPos (m n : Nat) (c : Fin n) (r : Fin m) : Fin (m * n) :=
  ⟨c.val * m + r.val, by
    calc c.val * m + r.val
        < c.val * m + m := Nat.add_lt_add_left r.isLt _
      _ = (c.val + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m c.isLt
      _ = m * n := Nat.mul_comm n m⟩

private theorem colMajorOrder_posToVar_colPos (m n : Nat) (c : Fin n) (r : Fin m) :
    (colMajorOrder m n).posToVar (colPos m n c r) = phpVarIdx m n r c := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 r
  have hmod : (c.val * m + r.val) % m = r.val := by
    rw [Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hdiv : (c.val * m + r.val) / m = c.val := by
    rw [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  apply Fin.ext
  dsimp only [colMajorOrder, colPos, phpVarIdx]
  rw [hmod, hdiv]

private theorem list_finRange_add (a b : Nat) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hia : i < a
    · have hlt : i < ((List.finRange a).map (Fin.castAdd b)).length := by simp [hia]
      rw [List.getElem_append_left hlt]
      simp
    · have hge : ((List.finRange a).map (Fin.castAdd b)).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge]
      simp only [List.getElem_finRange, List.getElem_map, List.length_map, List.length_finRange]
      apply Fin.ext
      simp
      omega

private theorem list_finRange_mul_eq_flatMap (m n : Nat) :
    List.finRange (m * n) =
      (List.finRange n).flatMap fun c : Fin n =>
        (List.finRange m).map fun r : Fin m => colPos m n c r := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul : m * (n + 1) = m * n + m := by ring
      have ih_cast : ((List.finRange (m * n)).map (Fin.castAdd m)) =
          (List.finRange n).flatMap fun c : Fin n =>
            (List.finRange m).map fun r : Fin m =>
              colPos m (n + 1) c.castSucc r := by
        rw [ih]
        clear ih
        induction (List.finRange n) with
        | nil => simp
        | cons c cs ihc =>
            simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, ihc]
            congr 2
      have hlast : (List.finRange m).map (Fin.natAdd (m * n)) =
          (List.finRange m).map fun r : Fin m =>
            colPos m (n + 1) (Fin.last n) r := by
        apply List.map_congr_left; intro r _; apply Fin.ext; simp [colPos, Nat.mul_comm n m]
      have hsplit : List.finRange (m * (n + 1)) =
          (List.finRange (m * n)).map (Fin.castAdd m) ++
            (List.finRange m).map (Fin.natAdd (m * n)) := by
        have hcast := congrArg (List.map (Fin.cast hmul.symm)) (list_finRange_add (m * n) m)
        have hlhs : (List.finRange (m * n + m)).map (Fin.cast hmul.symm) =
            List.finRange (m * (n + 1)) := by
          apply List.ext_getElem (by simp [hmul])
          intro k _ _; simp
        rw [hlhs, List.map_append, List.map_map, List.map_map] at hcast
        rw [hcast]
        congr 1
      rw [hsplit, ih_cast, hlast, @List.finRange_succ_last n, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_map]

private theorem prodMatList_flatMap {α S : Type} [CommRing S] {w : Nat}
    (xs : List α) (g : α → List (Matrix (Fin w) (Fin w) S)) :
    prodMatList (xs.flatMap g) = prodMatList (xs.map fun a => prodMatList (g a)) := by
  induction xs with
  | nil => simp [prodMatList]
  | cons a xs ih =>
      rw [List.flatMap_cons, prodMatList_append, List.map_cons, prodMatList, ih]

private def kronDiv (w : Nat) (i : Fin (w * w)) : Fin w :=
  ⟨i.val / w, Nat.div_lt_of_lt_mul i.isLt⟩

private def kronMod (w : Nat) (i : Fin (w * w)) : Fin w :=
  ⟨i.val % w, Nat.mod_lt _ (pos_left_of_lt_mul i.isLt)⟩

private def kronSqEquiv (w : Nat) : Fin w × Fin w ≃ Fin (w * w) where
  toFun p := ⟨p.1.val * w + p.2.val, by
    calc p.1.val * w + p.2.val < p.1.val * w + w := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * w := by ring
      _ ≤ w * w := Nat.mul_le_mul_right w p.1.isLt⟩
  invFun i := (kronDiv w i, kronMod w i)
  left_inv p := by
    have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    ext
    · simp only [kronDiv]
      rw [Nat.mul_comm p.1.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · simp only [kronMod]
      rw [Nat.mul_comm p.1.val w, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    apply Fin.ext
    simp only [kronDiv, kronMod]
    rw [Nat.mul_comm (i.val / w) w, Nat.div_add_mod]

private theorem kronDiv_kronSqEquiv (w : Nat) (a b : Fin w) :
    kronDiv w (kronSqEquiv w (a, b)) = a :=
  congrArg Prod.fst ((kronSqEquiv w).left_inv (a, b))

private theorem kronMod_kronSqEquiv (w : Nat) (a b : Fin w) :
    kronMod w (kronSqEquiv w (a, b)) = b :=
  congrArg Prod.snd ((kronSqEquiv w).left_inv (a, b))

private def kronVecSq {S : Type} [Mul S] (w : Nat) (u v : Fin w → S) : Fin (w * w) → S :=
  fun i => u (kronDiv w i) * v (kronMod w i)

private def kronMatSq {S : Type} [Mul S] (w : Nat)
    (A B : Matrix (Fin w) (Fin w) S) : Matrix (Fin (w * w)) (Fin (w * w)) S :=
  fun i j => A (kronDiv w i) (kronDiv w j) * B (kronMod w i) (kronMod w j)

private theorem kronMatSq_map {R S : Type} [CommRing R] [CommRing S] (w : Nat)
    (ι : R →+* S) (A B : Matrix (Fin w) (Fin w) R) :
    (kronMatSq w A B).map ι = kronMatSq w (A.map ι) (B.map ι) := by
  ext i j
  simp [kronMatSq, map_mul]

private theorem kronMatSq_one {S : Type} [CommRing S] (w : Nat) :
    kronMatSq w (1 : Matrix (Fin w) (Fin w) S) 1 = 1 := by
  ext i j
  dsimp only [kronMatSq, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : kronDiv w i ≠ kronDiv w j ∨ kronMod w i ≠ kronMod w j := by
      by_contra hboth
      push Not at hboth
      apply hij
      have h1 := (kronSqEquiv w).right_inv i
      have h2 := (kronSqEquiv w).right_inv j
      rw [← h1, ← h2]
      exact congrArg (kronSqEquiv w) (Prod.ext hboth.1 hboth.2)
    rcases hne with hl | hr
    · simp [hij, hl]
    · simp [hij, hr]

private theorem kronMatSq_mul {S : Type} [CommRing S] (w : Nat)
    (A₁ A₂ B₁ B₂ : Matrix (Fin w) (Fin w) S) :
    kronMatSq w A₁ B₁ * kronMatSq w A₂ B₂ = kronMatSq w (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  dsimp only [Matrix.mul_apply, kronMatSq]
  rw [← Equiv.sum_comp (kronSqEquiv w), Fintype.sum_prod_type]
  have hterm : ∀ (a b : Fin w),
      (A₁ (kronDiv w i) (kronDiv w (kronSqEquiv w (a, b))) *
        B₁ (kronMod w i) (kronMod w (kronSqEquiv w (a, b)))) *
      (A₂ (kronDiv w (kronSqEquiv w (a, b))) (kronDiv w j) *
        B₂ (kronMod w (kronSqEquiv w (a, b))) (kronMod w j)) =
      (A₁ (kronDiv w i) a * A₂ a (kronDiv w j)) *
        (B₁ (kronMod w i) b * B₂ b (kronMod w j)) := by
    intro a b
    rw [kronDiv_kronSqEquiv, kronMod_kronSqEquiv]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem vecMul_kronMatSq {S : Type} [CommRing S] (w : Nat)
    (u v : Fin w → S) (A B : Matrix (Fin w) (Fin w) S) :
    vecMul (kronVecSq w u v) (kronMatSq w A B) = kronVecSq w (vecMul u A) (vecMul v B) := by
  ext j
  dsimp only [Matrix.vecMul, dotProduct, kronVecSq, kronMatSq]
  rw [← Equiv.sum_comp (kronSqEquiv w), Fintype.sum_prod_type]
  have hterm : ∀ (a b : Fin w),
      (u (kronDiv w (kronSqEquiv w (a, b))) * v (kronMod w (kronSqEquiv w (a, b)))) *
      (A (kronDiv w (kronSqEquiv w (a, b))) (kronDiv w j) *
        B (kronMod w (kronSqEquiv w (a, b))) (kronMod w j)) =
      (u a * A a (kronDiv w j)) * (v b * B b (kronMod w j)) := by
    intro a b
    rw [kronDiv_kronSqEquiv, kronMod_kronSqEquiv]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem evalMatPoly_kronLeft {R S : Type} [CommRing R] [CommRing S] (w : Nat)
    (ι : R →+* S) (s : S) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s (mp.map fun A => kronMatSq w A 1) =
        kronMatSq w (evalMatPoly ι s mp) 1
  | [] => by
      ext i j
      simp [evalMatPoly, kronMatSq]
  | A :: As => by
      have ih := evalMatPoly_kronLeft w ι s As
      rw [List.map_cons, evalMatPoly, evalMatPoly, ih, kronMatSq_map]
      ext i j
      dsimp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, kronMatSq, smul_eq_mul]
      simp only [Matrix.one_apply]
      by_cases hm : kronMod w i = kronMod w j <;> simp [hm, map_one, map_zero]

private theorem evalMatPoly_kronRight {R S : Type} [CommRing R] [CommRing S] (w : Nat)
    (ι : R →+* S) (s : S) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s (mp.map fun B => kronMatSq w 1 B) =
        kronMatSq w 1 (evalMatPoly ι s mp)
  | [] => by
      ext i j
      simp [evalMatPoly, kronMatSq]
  | B :: Bs => by
      have ih := evalMatPoly_kronRight w ι s Bs
      rw [List.map_cons, evalMatPoly, evalMatPoly, ih, kronMatSq_map]
      ext i j
      dsimp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, kronMatSq, smul_eq_mul]
      simp only [Matrix.one_apply]
      by_cases hd : kronDiv w i = kronDiv w j <;> simp [hd, map_one, map_zero]

private def colSum {S : Type} [AddCommMonoid S] {m n : Nat} (x : Fin (m * n) → S) (c : Fin n) : S :=
  ((List.finRange m).map fun i => x (phpVarIdx m n i c)).sum

private def colPrefixSum {S : Type} [AddCommMonoid S] {m n : Nat} (x : Fin (m * n) → S)
    (r : Nat) (hr : r ≤ n) : S :=
  ((List.finRange r).map fun c => colSum x ⟨c.val, lt_of_lt_of_le c.isLt hr⟩).sum

private theorem colPrefixSum_zero {S : Type} [AddCommMonoid S] {m n : Nat} (x : Fin (m * n) → S)
    (h0 : 0 ≤ n) : colPrefixSum x 0 h0 = 0 := by
  simp [colPrefixSum]

private theorem colPrefixSum_succ {S : Type} [AddCommMonoid S] {m n : Nat} (x : Fin (m * n) → S)
    (r : Nat) (hr : r + 1 ≤ n) :
    colPrefixSum x (r + 1) hr =
      colPrefixSum x r (Nat.le_of_lt hr) + colSum x ⟨r, hr⟩ := by
  unfold colPrefixSum
  rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]
  congr 1
  rw [List.map_map]
  congr 1

private def bivarColPrefixROABP (n : Nat) (k : Fin n) (ps : List (List ℚ)) :
    ROABP ℚ ((n + 1) * n) ((n + 1) * (n + 1)) where
  order := colMajorOrder (n + 1) n
  init a := if a.val = 0 then 1 else 0
  layers pos :=
    let c := pos.val / (n + 1)
    if c < k.val then (expNilpMatPoly (n + 1)).map fun A => kronMatSq (n + 1) A 1
    else if c = k.val then (expNilpMatPoly (n + 1)).map fun B => kronMatSq (n + 1) 1 B
    else [1]
  final b :=
    (((b.val / (n + 1)).factorial * (b.val % (n + 1)).factorial : Nat) : ℚ) *
      ((ps.getD (b.val / (n + 1)) []).getD (b.val % (n + 1)) 0)

private theorem bivarColPrefixROABP_maxLayerLen (n : Nat) (k : Fin n) (ps : List (List ℚ)) :
    (bivarColPrefixROABP n k ps).maxLayerLen ≤ n + 1 := by
  unfold ROABP.maxLayerLen
  have hfold : ∀ (ks : List (Fin ((n + 1) * n))),
      (ks.map fun pos => ((bivarColPrefixROABP n k ps).layers pos).length).foldr max 0 ≤ n + 1 := by
    intro ks
    induction ks with
    | nil => simp
    | cons pos ks ih =>
        simp only [List.map_cons, List.foldr_cons]
        refine max_le ?_ ih
        dsimp only [bivarColPrefixROABP]
        split_ifs <;> simp [expNilpMatPoly_length]
  exact hfold (List.finRange ((n + 1) * n))

private theorem evalHom_bivarColPrefixROABP (n : Nat) (k : Fin n) (ps : List (List ℚ))
    (hps1 : ps.length ≤ n + 1) (hps2 : ∀ row ∈ ps, row.length ≤ n + 1)
    {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin ((n + 1) * n) → S) :
    (bivarColPrefixROABP n k ps).evalHom ι x =
      evalBivarPoly ι (colPrefixSum x k.val (Nat.le_of_lt k.isLt)) (colSum x k) ps := by
  let B := bivarColPrefixROABP n k ps
  have hcol_div : ∀ (c : Fin n) (r : Fin (n + 1)),
      (colPos (n + 1) n c r).val / (n + 1) = c.val := fun c r => by
    dsimp only [colPos]
    rw [Nat.mul_comm _ (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n),
      Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hcol_prod : ∀ c : Fin n,
      B.evalLayerList ι x ((List.finRange (n + 1)).map fun r => colPos (n + 1) n c r) =
        if c.val < k.val then kronMatSq (n + 1) (expNilpMat (n + 1) ι (colSum x c)) 1
        else if c.val = k.val then kronMatSq (n + 1) 1 (expNilpMat (n + 1) ι (colSum x c))
        else 1 := by
    intro c
    have hrow : ∀ rs : List (Fin (n + 1)),
        B.evalLayerList ι x (rs.map fun r => colPos (n + 1) n c r) =
          if c.val < k.val then
            kronMatSq (n + 1) (expNilpMat (n + 1) ι
              ((rs.map fun r => x (phpVarIdx (n + 1) n r c)).sum)) 1
          else if c.val = k.val then
            kronMatSq (n + 1) 1 (expNilpMat (n + 1) ι
              ((rs.map fun r => x (phpVarIdx (n + 1) n r c)).sum))
          else 1 := by
      intro rs
      induction rs with
      | nil =>
          simp only [ROABP.evalLayerList, List.map_nil, prodMatList, List.sum_nil,
            expNilpMat_zero, kronMatSq_one]
          split_ifs <;> rfl
      | cons r rs ih =>
          rw [List.map_cons, ROABP.evalLayerList, List.map_cons, prodMatList, List.map_cons,
            List.sum_cons]
          have hlay : evalMatPoly ι (x (B.order.posToVar (colPos (n + 1) n c r)))
              (B.layers (colPos (n + 1) n c r)) =
              if c.val < k.val then
                kronMatSq (n + 1) (expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n r c))) 1
              else if c.val = k.val then
                kronMatSq (n + 1) 1 (expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n r c)))
              else 1 := by
            have hvar : B.order.posToVar (colPos (n + 1) n c r) = phpVarIdx (n + 1) n r c :=
              colMajorOrder_posToVar_colPos (n + 1) n c r
            rw [hvar]
            dsimp only [B, bivarColPrefixROABP]
            rw [hcol_div c r]
            split_ifs
            · rw [evalMatPoly_kronLeft, evalMatPoly_expNilpMatPoly]
            · rw [evalMatPoly_kronRight, evalMatPoly_expNilpMatPoly]
            · simp [evalMatPoly]
          have htail : prodMatList (List.map (fun k =>
              evalMatPoly ι (x (B.order.posToVar k)) (B.layers k))
              (List.map (colPos (n + 1) n c) rs)) =
              B.evalLayerList ι x (rs.map fun r => colPos (n + 1) n c r) := rfl
          rw [hlay, htail, ih]
          split_ifs
          · rw [kronMatSq_mul, expNilpMat_add, Matrix.mul_one]
          · rw [kronMatSq_mul, Matrix.one_mul, expNilpMat_add]
          · exact Matrix.mul_one _
    exact hrow (List.finRange (n + 1))
  have hprefix : ∀ (r : Nat) (hr : r ≤ n),
      B.evalLayerList ι x (((List.finRange r).flatMap fun c =>
        (List.finRange (n + 1)).map fun row =>
          colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt hr⟩ row)) =
        if r ≤ k.val then kronMatSq (n + 1) (expNilpMat (n + 1) ι (colPrefixSum x r hr)) 1
        else kronMatSq (n + 1) (expNilpMat (n + 1) ι (colPrefixSum x k.val (Nat.le_of_lt k.isLt)))
          (expNilpMat (n + 1) ι (colSum x k)) := by
    intro r
    induction r with
    | zero =>
        intro hr
        simp only [List.finRange_zero, List.flatMap_nil, ROABP.evalLayerList, List.map_nil,
          prodMatList, Nat.zero_le, ↓reduceIte, colPrefixSum_zero, expNilpMat_zero, kronMatSq_one]
    | succ r ih =>
        intro hr
        have hfl : ((List.finRange (r + 1)).flatMap fun c =>
            (List.finRange (n + 1)).map fun row =>
              colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt hr⟩ row) =
            ((List.finRange r).flatMap fun c =>
              (List.finRange (n + 1)).map fun row =>
                colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt (Nat.le_of_lt hr)⟩ row) ++
            ((List.finRange (n + 1)).map fun row => colPos (n + 1) n ⟨r, hr⟩ row) := by
          rw [@List.finRange_succ_last r, List.flatMap_append, List.flatMap_singleton]
          simp only [List.flatMap_map]
          rfl
        have heval_app : ∀ xs ys : List (Fin ((n + 1) * n)),
            B.evalLayerList ι x (xs ++ ys) = B.evalLayerList ι x xs * B.evalLayerList ι x ys := by
          intro xs ys; simp only [ROABP.evalLayerList, List.map_append, prodMatList_append]
        rw [hfl, heval_app, ih (Nat.le_of_lt hr), hcol_prod ⟨r, hr⟩]
        by_cases hrk : r + 1 ≤ k.val
        · have h1 : r ≤ k.val := by omega
          have h2 : (⟨r, hr⟩ : Fin n).val < k.val := by simp; omega
          simp only [hrk, h1, h2, ↓reduceIte]
          rw [kronMatSq_mul, expNilpMat_add, Matrix.mul_one, colPrefixSum_succ x r hr]
        · by_cases heqk : r = k.val
          · subst heqk
            have h1 : k.val ≤ k.val := le_refl _
            have h2 : ¬ ((⟨k.val, hr⟩ : Fin n).val < k.val) := by simp
            have hk_eq : (⟨k.val, hr⟩ : Fin n) = k := rfl
            have hnot1 : ¬ (k.val + 1 ≤ k.val) := by omega
            simp only [hnot1, h1, h2, ↓reduceIte, hk_eq]
            rw [kronMatSq_mul, Matrix.mul_one, Matrix.one_mul]
          · have h1 : ¬ (r ≤ k.val) := by omega
            have h2 : ¬ ((⟨r, hr⟩ : Fin n).val < k.val) := by simp; omega
            have h3 : (⟨r, hr⟩ : Fin n).val ≠ k.val := by simp [heqk]
            simp only [hrk, h1, h2, h3, ↓reduceIte, Matrix.mul_one]
  have hfull : B.evalLayerList ι x (List.finRange ((n + 1) * n)) =
      kronMatSq (n + 1) (expNilpMat (n + 1) ι (colPrefixSum x k.val (Nat.le_of_lt k.isLt)))
        (expNilpMat (n + 1) ι (colSum x k)) := by
    have heq_list : List.finRange ((n + 1) * n) =
        (List.finRange n).flatMap fun c : Fin n =>
          (List.finRange (n + 1)).map fun row : Fin (n + 1) => colPos (n + 1) n c row :=
      list_finRange_mul_eq_flatMap (n + 1) n
    have hnot : ¬ (n ≤ k.val) := by omega
    have hr := hprefix n (le_refl n)
    simp only [hnot, ↓reduceIte] at hr
    rw [heq_list]
    exact hr
  unfold ROABP.evalHom
  change (vecMul (fun a => ι (B.init a)) (B.evalLayerList ι x (List.finRange ((n + 1) * n)))) ⬝ᵥ
      (fun b => ι (B.final b)) = _
  rw [hfull]
  have hinit : (fun a : Fin ((n + 1) * (n + 1)) => ι (B.init a)) =
      kronVecSq (n + 1) (expStateVec (n + 1) ι 0) (expStateVec (n + 1) ι 0) := by
    ext a
    rw [expStateVec_zero]
    dsimp only [B, bivarColPrefixROABP, kronVecSq, kronDiv, kronMod]
    have hiff : a.val = 0 ↔ a.val / (n + 1) = 0 ∧ a.val % (n + 1) = 0 := by
      constructor
      · intro h; simp [h]
      · rintro ⟨hd, hm⟩
        have hdm := Nat.div_add_mod a.val (n + 1)
        rw [hd, hm, mul_zero, add_zero] at hdm
        exact hdm.symm
    by_cases ha : a.val = 0
    · simp [ha]
    · have hpair : ¬ (a.val / (n + 1) = 0 ∧ a.val % (n + 1) = 0) := fun hp => ha (hiff.mpr hp)
      by_cases h1 : a.val / (n + 1) = 0
      · have h2 : a.val % (n + 1) ≠ 0 := fun h2 => hpair ⟨h1, h2⟩
        simp [ha, h1, h2]
      · simp [ha, h1]
  rw [hinit, vecMul_kronMatSq, vecMul_expStateVec_expNilpMat, vecMul_expStateVec_expNilpMat,
    zero_add, zero_add]
  dsimp only [dotProduct, kronVecSq]
  rw [← Equiv.sum_comp (kronSqEquiv (n + 1)), Fintype.sum_prod_type]
  have hterm : ∀ (a b : Fin (n + 1)),
      (expStateVec (n + 1) ι (colPrefixSum x k.val (Nat.le_of_lt k.isLt))
          (kronDiv (n + 1) (kronSqEquiv (n + 1) (a, b))) *
        expStateVec (n + 1) ι (colSum x k)
          (kronMod (n + 1) (kronSqEquiv (n + 1) (a, b)))) *
        ι (B.final (kronSqEquiv (n + 1) (a, b))) =
      (colPrefixSum x k.val (Nat.le_of_lt k.isLt) ^ a.val) *
        ((colSum x k) ^ b.val * ι ((ps.getD a.val []).getD b.val 0)) := by
    intro a b
    have hdiv : (kronSqEquiv (n + 1) (a, b)).val / (n + 1) = a.val :=
      congrArg Fin.val (kronDiv_kronSqEquiv (n + 1) a b)
    have hmod : (kronSqEquiv (n + 1) (a, b)).val % (n + 1) = b.val :=
      congrArg Fin.val (kronMod_kronSqEquiv (n + 1) a b)
    rw [kronDiv_kronSqEquiv, kronMod_kronSqEquiv]
    dsimp only [B, bivarColPrefixROABP, expStateVec]
    rw [hdiv, hmod, Nat.cast_mul, map_mul, map_mul, map_natCast, map_natCast]
    have hca : ι (invFactRat a.val) * ι (a.val.factorial : ℚ) = 1 := by
      rw [← map_mul, invFactRat_mul_factorial, map_one]
    have hcb : ι (invFactRat b.val) * ι (b.val.factorial : ℚ) = 1 := by
      rw [← map_mul, invFactRat_mul_factorial, map_one]
    calc (ι (invFactRat a.val) * colPrefixSum x k.val (Nat.le_of_lt k.isLt) ^ a.val) *
          (ι (invFactRat b.val) * colSum x k ^ b.val) *
          (↑a.val.factorial * ↑b.val.factorial * ι ((ps.getD a.val []).getD b.val 0))
        = (ι (invFactRat a.val) * ↑a.val.factorial) * (ι (invFactRat b.val) * ↑b.val.factorial) *
            (colPrefixSum x k.val (Nat.le_of_lt k.isLt) ^ a.val *
              (colSum x k ^ b.val * ι ((ps.getD a.val []).getD b.val 0))) := by ring
      _ = colPrefixSum x k.val (Nat.le_of_lt k.isLt) ^ a.val *
            (colSum x k ^ b.val * ι ((ps.getD a.val []).getD b.val 0)) := by
          have ha' : (↑a.val.factorial : S) = ι (a.val.factorial : ℚ) := (map_natCast ι _).symm
          have hb' : (↑b.val.factorial : S) = ι (b.val.factorial : ℚ) := (map_natCast ι _).symm
          rw [ha', hb', hca, hcb, one_mul, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hrow_sum : ∀ a : Fin (n + 1),
      (∑ b : Fin (n + 1), colSum x k ^ b.val * ι ((ps.getD a.val []).getD b.val 0)) =
        evalUniPoly ι (colSum x k) (ps.getD a.val []) := fun a => by
    apply evalUniPoly_sum_getD
    by_cases ha : a.val < ps.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      exact hps2 _ (List.getElem_mem ha)
    · have ha' : ps.length ≤ a.val := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha', Option.getD_none]
      simp
  simp_rw [hrow_sum]
  clear hterm hrow_sum hfull hprefix hcol_prod hcol_div hinit
  have houter : ∀ (k0 : Nat) (qs : List (List ℚ)), qs.length ≤ k0 →
      (∑ a : Fin k0, colPrefixSum x k.val (Nat.le_of_lt k.isLt) ^ a.val *
        evalUniPoly ι (colSum x k) (qs.getD a.val [])) =
        evalBivarPoly ι (colPrefixSum x k.val (Nat.le_of_lt k.isLt)) (colSum x k) qs := by
    intro k0
    induction k0 with
    | zero =>
        intro qs hq
        cases qs with
        | nil => simp [evalBivarPoly]
        | cons _ _ => simp at hq
    | succ k0 ih =>
        intro qs hq
        cases qs with
        | nil =>
            simp only [evalBivarPoly, List.getD_nil, evalUniPoly, mul_zero, Finset.sum_const_zero]
        | cons q qs =>
            rw [Fin.sum_univ_succ, evalBivarPoly, ← ih qs (by simp at hq; omega)]
            simp only [Fin.val_zero, pow_zero, one_mul, List.getD_eq_getElem?_getD,
              List.getElem?_cons_zero, Option.getD_some, Fin.val_succ, List.getElem?_cons_succ]
            rw [Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            rw [pow_succ']
            ring
  exact houter (n + 1) ps hps1

private def twoBlock {S : Type} [Zero S] {w : Nat}
    (A B C D : Matrix (Fin w) (Fin w) S) : Matrix (Fin (w + w)) (Fin (w + w)) S :=
  fun i j =>
    if hi : i.val < w then
      if hj : j.val < w then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - w, by omega⟩
    else
      if hj : j.val < w then C ⟨i.val - w, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - w, by omega⟩ ⟨j.val - w, by omega⟩

private def twoBlockVec {S : Type} {w : Nat} (u v : Fin w → S) : Fin (w + w) → S :=
  fun i => if hi : i.val < w then u ⟨i.val, hi⟩ else v ⟨i.val - w, by omega⟩

private theorem fin_sum_add {M : Type} [AddCommMonoid M] (w : Nat) (f : Fin (w + w) → M) :
    (∑ k : Fin (w + w), f k) =
      (∑ k : Fin w, f ⟨k.val, by omega⟩) + (∑ k : Fin w, f ⟨w + k.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

private theorem twoBlock_one {S : Type} [CommRing S] {w : Nat} :
    twoBlock (1 : Matrix (Fin w) (Fin w) S) 0 0 1 = 1 := by
  ext i j
  dsimp only [twoBlock, Matrix.one_apply, Matrix.zero_apply]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w
  · have hiff : i = j ↔ (⟨i.val, hi⟩ : Fin w) = ⟨j.val, hj⟩ := by
      simp [Fin.ext_iff]
    simp [hi, hj, hiff]
  · have hne : i ≠ j := fun h => by subst h; exact hj hi
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h => by subst h; exact hi hj
    simp [hi, hj, hne]
  · have hiff : i = j ↔ (⟨i.val - w, by omega⟩ : Fin w) = ⟨j.val - w, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    simp [hi, hj, hiff]

private theorem twoBlock_mul {S : Type} [CommRing S] {w : Nat}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin w) (Fin w) S) :
    twoBlock A₁ B₁ C₁ D₁ * twoBlock A₂ B₂ C₂ D₂ =
      twoBlock (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  dsimp only [Matrix.mul_apply, twoBlock, Matrix.add_apply]
  rw [fin_sum_add w]
  have hk1 : ∀ k : Fin w, k.val < w := fun k => k.isLt
  have hk2 : ∀ k : Fin w, ¬ (w + k.val < w) := fun k => by omega
  by_cases hi : i.val < w <;> by_cases hj : j.val < w
  · simp [hi, hj, hk1, hk2]
  · simp [hi, hj, hk1, hk2]
  · simp [hi, hj, hk1, hk2]
  · simp [hi, hj, hk1, hk2]

private theorem vecMul_twoBlock {S : Type} [CommRing S] {w : Nat}
    (u v : Fin w → S) (A B C D : Matrix (Fin w) (Fin w) S) :
    vecMul (twoBlockVec u v) (twoBlock A B C D) =
      twoBlockVec (vecMul u A + vecMul v C) (vecMul u B + vecMul v D) := by
  ext j
  dsimp only [Matrix.vecMul, dotProduct, twoBlockVec, twoBlock, Pi.add_apply]
  rw [fin_sum_add w]
  have hk1 : ∀ k : Fin w, k.val < w := fun k => k.isLt
  have hk2 : ∀ k : Fin w, ¬ (w + k.val < w) := fun k => by omega
  by_cases hj : j.val < w
  · simp [hj, hk1, hk2]
  · simp [hj, hk1, hk2]

private theorem twoBlock_map {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (A B C D : Matrix (Fin w) (Fin w) R) :
    (twoBlock A B C D).map ι = twoBlock (A.map ι) (B.map ι) (C.map ι) (D.map ι) := by
  ext i j
  dsimp only [Matrix.map_apply, twoBlock]
  split_ifs <;> simp

private theorem twoBlock_smul {S : Type} [CommRing S] {w : Nat}
    (s : S) (A B C D : Matrix (Fin w) (Fin w) S) :
    s • twoBlock A B C D = twoBlock (s • A) (s • B) (s • C) (s • D) := by
  ext i j
  dsimp only [Matrix.smul_apply, twoBlock, smul_eq_mul]
  split_ifs <;> simp

private theorem twoBlock_add {S : Type} [CommRing S] {w : Nat}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin w) (Fin w) S) :
    twoBlock A₁ B₁ C₁ D₁ + twoBlock A₂ B₂ C₂ D₂ =
      twoBlock (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  dsimp only [Matrix.add_apply, twoBlock]
  split_ifs <;> simp

private def twoBlockMatPoly {w : Nat} (A B C D : MatPoly ℚ w) : MatPoly ℚ (w + w) :=
  let L := max (max A.length B.length) (max C.length D.length)
  (List.finRange L).map fun d =>
    twoBlock (A.getD d.val 0) (B.getD d.val 0) (C.getD d.val 0) (D.getD d.val 0)

private theorem twoBlockMatPoly_length {w : Nat} (A B C D : MatPoly ℚ w) :
    (twoBlockMatPoly A B C D).length = max (max A.length B.length) (max C.length D.length) := by
  simp [twoBlockMatPoly]

private theorem evalMatPoly_twoBlockMatPoly {S : Type} [CommRing S] {w : Nat}
    (ι : ℚ →+* S) (s : S) (A B C D : MatPoly ℚ w) :
    evalMatPoly ι s (twoBlockMatPoly A B C D) =
      twoBlock (evalMatPoly ι s A) (evalMatPoly ι s B)
        (evalMatPoly ι s C) (evalMatPoly ι s D) := by
  have hgen : ∀ (L : Nat) (A B C D : MatPoly ℚ w),
      A.length ≤ L → B.length ≤ L → C.length ≤ L → D.length ≤ L →
      evalMatPoly ι s ((List.finRange L).map fun d =>
        twoBlock (A.getD d.val 0) (B.getD d.val 0) (C.getD d.val 0) (D.getD d.val 0)) =
        twoBlock (evalMatPoly ι s A) (evalMatPoly ι s B)
          (evalMatPoly ι s C) (evalMatPoly ι s D) := by
    intro L
    induction L with
    | zero =>
        intro A B C D ha hb hc hd
        have ha0 : A = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
        have hb0 : B = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hb)
        have hc0 : C = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hc)
        have hd0 : D = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd)
        subst ha0 hb0 hc0 hd0
        ext i j; simp [evalMatPoly, twoBlock]
    | succ L ih =>
        intro A B C D ha hb hc hd
        rw [List.finRange_succ, List.map_cons, evalMatPoly, List.map_map]
        have hcomp : ((List.finRange L).map
            ((fun d : Fin (L + 1) => twoBlock (A.getD d.val 0) (B.getD d.val 0)
              (C.getD d.val 0) (D.getD d.val 0)) ∘ Fin.succ)) =
            (List.finRange L).map fun d : Fin L =>
              twoBlock (A.tail.getD d.val 0) (B.tail.getD d.val 0)
                (C.tail.getD d.val 0) (D.tail.getD d.val 0) := by
          apply List.map_congr_left
          intro d _
          have htail_getD : ∀ mp : MatPoly ℚ w, mp.getD (d.val + 1) 0 = mp.tail.getD d.val 0 := by
            intro mp; cases mp <;> simp [List.getD_eq_getElem?_getD]
          rw [Function.comp_apply, Fin.val_succ, htail_getD, htail_getD, htail_getD, htail_getD]
        rw [hcomp, ih A.tail B.tail C.tail D.tail (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega), twoBlock_map, twoBlock_smul, twoBlock_add]
        have hstep : ∀ mp : MatPoly ℚ w,
            (mp.getD 0 0).map ι + s • evalMatPoly ι s mp.tail = evalMatPoly ι s mp := by
          intro mp
          cases mp with
          | nil => simp [evalMatPoly]
          | cons m ms => simp [evalMatPoly, List.getD_eq_getElem?_getD]
        simp only [Fin.val_zero, hstep]
  exact hgen _ A B C D (by omega) (by omega) (by omega) (by omega)

private def mulShiftMat (R : Type) [CommRing R] (w : Nat) : Matrix (Fin w) (Fin w) R :=
  fun a b => if a.val = b.val + 1 then (a.val : R) else 0

private theorem mulShiftMat_map {S : Type} [CommRing S] (w : Nat) (ι : ℚ →+* S) :
    (mulShiftMat ℚ w).map ι = mulShiftMat S w := by
  ext a b
  dsimp only [Matrix.map_apply, mulShiftMat]
  split_ifs <;> simp

private theorem invFactRat_succ_mul (d : Nat) :
    invFactRat (d + 1) * ((d + 1 : Nat) : ℚ) = invFactRat d := by
  unfold invFactRat
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have h1 : ((d + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rw [mul_right_comm, inv_mul_cancel₀ h1, one_mul]

private theorem vecMul_prefix_expNilpMat {S : Type} [CommRing S] (w r : Nat)
    (ι : ℚ →+* S) (t : S) (u₁ u₂ : Fin w → S) (hu : ∀ a : Fin w, a.val < r → u₁ a = u₂ a) :
    ∀ b : Fin w, b.val < r → vecMul u₁ (expNilpMat w ι t) b = vecMul u₂ (expNilpMat w ι t) b := by
  intro b hb
  dsimp only [Matrix.vecMul, dotProduct, expNilpMat]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : a.val ≤ b.val
  · simp [hab, hu a (lt_of_le_of_lt hab hb)]
  · simp [hab]

private theorem vecMul_prefix_mulShiftMat {S : Type} [CommRing S] (w r : Nat) (hr : r ≤ w)
    (ι : ℚ →+* S) (c s : S) (u : Fin w → S)
    (hu : ∀ b : Fin w, b.val < r → u b = c * expStateVec w ι s b) :
    ∀ b : Fin w, b.val + 1 < r → vecMul u (mulShiftMat S w) b = c * s * expStateVec w ι s b := by
  intro b hb
  have hbw : b.val + 1 < w := lt_of_lt_of_le hb hr
  let a₀ : Fin w := ⟨b.val + 1, hbw⟩
  dsimp only [Matrix.vecMul, dotProduct, mulShiftMat]
  rw [Finset.sum_eq_single a₀]
  · have hu0 := hu a₀ hb
    have hval : a₀.val = b.val + 1 := rfl
    simp only [hval, ↓reduceIte, hu0, expStateVec, Nat.cast_add, Nat.cast_one]
    have hinv : ι (invFactRat (b.val + 1)) * ((b.val : S) + 1) = ι (invFactRat b.val) := by
      have hc := congrArg ι (invFactRat_succ_mul b.val)
      rw [map_mul, map_natCast, Nat.cast_succ] at hc
      exact hc
    calc c * (ι (invFactRat (b.val + 1)) * s ^ (b.val + 1)) * ((b.val : S) + 1)
        = c * s * ((ι (invFactRat (b.val + 1)) * ((b.val : S) + 1)) * s ^ b.val) := by
          rw [pow_succ]; ring
      _ = c * s * (ι (invFactRat b.val) * s ^ b.val) := by rw [hinv]
  · intro a _ hne
    have hv : a.val ≠ b.val + 1 := fun h => hne (Fin.ext h)
    simp [hv]
  · intro hnot
    exfalso; exact hnot (Finset.mem_univ a₀)

private theorem vecMul_prefix_linStep {S : Type} [CommRing S] (w r : Nat) (hr : r ≤ w)
    (ι : ℚ →+* S) (P_m T_m C_m : S) (m : Nat) (u : Fin w → S)
    (hu : ∀ b : Fin w, b.val < r → u b = P_m * expStateVec w ι T_m b) :
    ∀ b : Fin w, b.val + 1 < r →
      vecMul u (expNilpMat w ι C_m * (mulShiftMat S w - ((m + 1 : Nat) : S) • 1) +
        ((m + 1 : Nat) : S) • (C_m • expNilpMat w ι C_m)) b =
      (P_m * linColStep m T_m C_m) * expStateVec w ι (T_m + C_m) b := by
  intro b hb
  have huE : ∀ b' : Fin w, b'.val < r →
      vecMul u (expNilpMat w ι C_m) b' = P_m * expStateVec w ι (T_m + C_m) b' := by
    intro b' hb'
    rw [vecMul_prefix_expNilpMat w r ι C_m u (fun a => P_m * expStateVec w ι T_m a) hu b' hb']
    have hsm : vecMul (fun a => P_m * expStateVec w ι T_m a) (expNilpMat w ι C_m) =
        fun a => P_m * vecMul (expStateVec w ι T_m) (expNilpMat w ι C_m) a := by
      ext j
      simp only [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]
    rw [hsm, vecMul_expStateVec_expNilpMat]
  have h1 : vecMul u (expNilpMat w ι C_m * (mulShiftMat S w - ((m + 1 : Nat) : S) • 1)) b =
      P_m * ((T_m + C_m) - ((m + 1 : Nat) : S)) * expStateVec w ι (T_m + C_m) b := by
    rw [← Matrix.vecMul_vecMul]
    have hsub : ∀ v : Fin w → S,
        vecMul v (mulShiftMat S w - ((m + 1 : Nat) : S) • 1) b =
        vecMul v (mulShiftMat S w) b - ((m + 1 : Nat) : S) * v b := by
      intro v
      dsimp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      simp [mul_comm]
    rw [hsub, vecMul_prefix_mulShiftMat w r hr ι P_m (T_m + C_m) _ huE b hb,
      huE b (by omega)]
    ring
  have h2 : vecMul u (((m + 1 : Nat) : S) • (C_m • expNilpMat w ι C_m)) b =
      ((m + 1 : Nat) : S) * C_m * (P_m * expStateVec w ι (T_m + C_m) b) := by
    have hsm : vecMul u (((m + 1 : Nat) : S) • (C_m • expNilpMat w ι C_m)) b =
        ((m + 1 : Nat) : S) * (C_m * vecMul u (expNilpMat w ι C_m) b) := by
      dsimp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul]
      have hterm : ∀ x : Fin w,
          u x * (((m + 1 : Nat) : S) * (C_m * expNilpMat w ι C_m x b)) =
          ((m + 1 : Nat) : S) * (C_m * (u x * expNilpMat w ι C_m x b)) := fun x => by ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hsm, huE b (by omega)]
    ring
  have hadd : vecMul u (expNilpMat w ι C_m * (mulShiftMat S w - ((m + 1 : Nat) : S) • 1) +
      ((m + 1 : Nat) : S) • (C_m • expNilpMat w ι C_m)) b =
      vecMul u (expNilpMat w ι C_m * (mulShiftMat S w - ((m + 1 : Nat) : S) • 1)) b +
        vecMul u (((m + 1 : Nat) : S) • (C_m • expNilpMat w ι C_m)) b := by
    dsimp only [Matrix.vecMul, dotProduct, Matrix.add_apply]
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hadd, h1, h2]
  unfold linColStep
  push_cast
  ring

private def suffixLastTopLeft (n c : Nat) : MatPoly ℚ (n + 1) :=
  let K := mulShiftMat ℚ (n + 1) - ((c + 1 : Nat) : ℚ) • 1
  matPolyAdd (matPolyMulRight (expNilpMatPoly (n + 1)) K)
    (matPolySmul ((c + 1 : Nat) : ℚ) (0 :: expNilpMatPoly (n + 1)))

private def colSuffixROABP (n : Nat) (k : Fin n) :
    ROABP ℚ ((n + 1) * n) ((n + 1) + (n + 1)) where
  order := colMajorOrder (n + 1) n
  init := twoBlockVec (fun a : Fin (n + 1) => if a.val = 0 then 1 else 0) 0
  layers pos :=
    let c := pos.val / (n + 1)
    let r := pos.val % (n + 1)
    if c ≤ k.val then twoBlockMatPoly (expNilpMatPoly (n + 1)) [] [] []
    else if r < n then
      twoBlockMatPoly (expNilpMatPoly (n + 1)) (0 :: expNilpMatPoly (n + 1)) []
        (expNilpMatPoly (n + 1))
    else
      twoBlockMatPoly (suffixLastTopLeft n c) []
        (matPolySmul ((c + 1 : Nat) : ℚ) (expNilpMatPoly (n + 1))) []
  final := twoBlockVec (fun b : Fin (n + 1) => if b.val = 0 then 1 else 0) 0

private theorem colSuffixROABP_maxLayerLen (n : Nat) (k : Fin n) :
    (colSuffixROABP n k).maxLayerLen ≤ n + 2 := by
  unfold ROABP.maxLayerLen
  have hlen_sub : ∀ c, (suffixLastTopLeft n c).length ≤ n + 2 := fun c => by
    unfold suffixLastTopLeft
    have h1 : (matPolyMulRight (expNilpMatPoly (n + 1))
        (mulShiftMat ℚ (n + 1) - ((c + 1 : Nat) : ℚ) • 1)).length ≤ n + 1 := by
      simp [matPolyMulRight, expNilpMatPoly_length]
    have h2 : (matPolySmul ((c + 1 : Nat) : ℚ) (0 :: expNilpMatPoly (n + 1))).length ≤ n + 2 := by
      simp [matPolySmul, expNilpMatPoly_length]
    exact le_trans (matPolyAdd_length_le _ _) (max_le (by omega) h2)
  have hfold : ∀ (ks : List (Fin ((n + 1) * n))),
      (ks.map fun pos => ((colSuffixROABP n k).layers pos).length).foldr max 0 ≤ n + 2 := by
    intro ks
    induction ks with
    | nil => simp
    | cons pos ks ih =>
        simp only [List.map_cons, List.foldr_cons]
        refine max_le ?_ ih
        dsimp only [colSuffixROABP]
        split_ifs with h1 h2
        · simp [twoBlockMatPoly_length, expNilpMatPoly_length]
        · simp [twoBlockMatPoly_length, expNilpMatPoly_length]
        · rw [twoBlockMatPoly_length]
          have h3 : (matPolySmul ((pos.val / (n + 1) + 1 : Nat) : ℚ)
              (expNilpMatPoly (n + 1))).length ≤ n + 1 := by
            simp [matPolySmul, expNilpMatPoly_length]
          have h4 := hlen_sub (pos.val / (n + 1))
          simp only [List.length_nil]
          omega
  exact hfold (List.finRange ((n + 1) * n))

private def suffixProd {S : Type} [CommRing S] {n : Nat} (k_start r : Nat)
    (x : Fin ((n + 1) * n) → S) (hr : r ≤ n) : S :=
  ((List.finRange r).map fun c =>
    if k_start ≤ c.val then
      linColStep c.val (colPrefixSum x c.val (Nat.le_of_lt (lt_of_lt_of_le c.isLt hr)))
        (colSum x ⟨c.val, lt_of_lt_of_le c.isLt hr⟩)
    else 1).prod

private theorem suffixProd_eq_one_of_le {S : Type} [CommRing S] {n : Nat}
    (k_start r : Nat) (hk : r ≤ k_start) (x : Fin ((n + 1) * n) → S) (hr : r ≤ n) :
    suffixProd k_start r x hr = 1 := by
  unfold suffixProd
  apply List.prod_eq_one
  intro u hu
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
  have hnot : ¬ (k_start ≤ c.val) := by have := c.isLt; omega
  simp [hnot]

private theorem suffixProd_succ {S : Type} [CommRing S] {n : Nat}
    (k_start r : Nat) (hkr : k_start ≤ r) (x : Fin ((n + 1) * n) → S) (hr : r + 1 ≤ n) :
    suffixProd k_start (r + 1) x hr =
      suffixProd k_start r x (Nat.le_of_lt hr) *
        linColStep r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) := by
  unfold suffixProd
  rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
    List.prod_singleton]
  simp only [Fin.val_last, hkr, ↓reduceIte]
  congr 2
  rw [List.map_map]
  congr 1

private theorem evalMatPoly_smul_aux {S : Type} [CommRing S] {w : Nat}
    (ι : ℚ →+* S) (s : S) (c : ℚ) :
    ∀ mp : MatPoly ℚ w, evalMatPoly ι s (matPolySmul c mp) = ι c • evalMatPoly ι s mp
  | [] => by simp [matPolySmul, evalMatPoly]
  | M :: Ms => by
      have ih := evalMatPoly_smul_aux ι s c Ms
      rw [matPolySmul, List.map_cons, evalMatPoly, evalMatPoly, ← matPolySmul, ih]
      ext i j
      dsimp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [map_mul]
      ring

private theorem evalMatPoly_zero_cons {S : Type} [CommRing S] {w : Nat}
    (ι : ℚ →+* S) (s : S) (mp : MatPoly ℚ w) :
    evalMatPoly ι s ((0 : Matrix (Fin w) (Fin w) ℚ) :: mp) = s • evalMatPoly ι s mp := by
  rw [evalMatPoly]
  ext i j
  simp

private theorem evalHom_colSuffixROABP (n : Nat) (k : Fin n) {S : Type} [CommRing S]
    (ι : ℚ →+* S) (x : Fin ((n + 1) * n) → S) :
    (colSuffixROABP n k).evalHom ι x =
      suffixProd (k.val + 1) n x (le_refl n) := by
  let B := colSuffixROABP n k
  have hcol_div : ∀ (c : Fin n) (r : Fin (n + 1)),
      (colPos (n + 1) n c r).val / (n + 1) = c.val := fun c r => by
    dsimp only [colPos]
    rw [Nat.mul_comm _ (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n),
      Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hcol_mod : ∀ (c : Fin n) (r : Fin (n + 1)),
      (colPos (n + 1) n c r).val % (n + 1) = r.val := fun c r => by
    dsimp only [colPos]
    rw [Nat.mul_comm _ (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hcol_le : ∀ c : Fin n, c.val ≤ k.val →
      B.evalLayerList ι x ((List.finRange (n + 1)).map fun row => colPos (n + 1) n c row) =
        twoBlock (expNilpMat (n + 1) ι (colSum x c)) 0 0 0 := by
    intro c hc
    have hrow : ∀ rs : List (Fin (n + 1)), 0 < rs.length →
        B.evalLayerList ι x (rs.map fun row => colPos (n + 1) n c row) =
          twoBlock (expNilpMat (n + 1) ι ((rs.map fun row => x (phpVarIdx (n + 1) n row c)).sum))
            0 0 0 := by
      intro rs
      induction rs with
      | nil => intro h0; simp at h0
      | cons r rs ih =>
          intro _
          have hlay : evalMatPoly ι (x (B.order.posToVar (colPos (n + 1) n c r)))
              (B.layers (colPos (n + 1) n c r)) =
              twoBlock (expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n r c))) 0 0 0 := by
            dsimp only [B, colSuffixROABP]
            rw [colMajorOrder_posToVar_colPos]
            rw [hcol_div c r]
            simp only [hc, ↓reduceIte, evalMatPoly_twoBlockMatPoly, evalMatPoly_expNilpMatPoly]
            simp [evalMatPoly]
          cases rs with
          | nil =>
              simp only [ROABP.evalLayerList, List.map_cons, List.map_nil, prodMatList,
                Matrix.mul_one, List.sum_cons, List.sum_nil, add_zero]
              exact hlay
          | cons r2 rs2 =>
              have htail_eq : B.evalLayerList ι x
                  ((r :: r2 :: rs2).map fun row => colPos (n + 1) n c row) =
                  evalMatPoly ι (x (B.order.posToVar (colPos (n + 1) n c r)))
                    (B.layers (colPos (n + 1) n c r)) *
                  B.evalLayerList ι x ((r2 :: rs2).map fun row => colPos (n + 1) n c row) := rfl
              rw [htail_eq, hlay, ih (by simp), twoBlock_mul]
              simp [expNilpMat_add]
    exact hrow (List.finRange (n + 1)) (by simp)
  have hcol_gt : ∀ c : Fin n, ¬ (c.val ≤ k.val) →
      B.evalLayerList ι x ((List.finRange (n + 1)).map fun row => colPos (n + 1) n c row) =
        twoBlock
          (expNilpMat (n + 1) ι (colSum x c) * (mulShiftMat S (n + 1) - ((c.val + 1 : Nat) : S) • 1) +
            ((c.val + 1 : Nat) : S) • (colSum x c • expNilpMat (n + 1) ι (colSum x c)))
          0 (((c.val + 1 : Nat) : S) • expNilpMat (n + 1) ι (colSum x c)) 0 := by
    intro c hc
    have hmid : ∀ (t : Nat) (ht : t ≤ n),
        B.evalLayerList ι x ((List.finRange t).map fun row : Fin t =>
          colPos (n + 1) n c ⟨row.val, by omega⟩) =
        twoBlock
          (expNilpMat (n + 1) ι ((List.finRange t).map fun row : Fin t =>
            x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum)
          (((List.finRange t).map fun row : Fin t =>
            x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum •
            expNilpMat (n + 1) ι ((List.finRange t).map fun row : Fin t =>
              x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum)
          0
          (expNilpMat (n + 1) ι ((List.finRange t).map fun row : Fin t =>
            x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum) := by
      intro t
      induction t with
      | zero =>
          intro _
          simp only [List.finRange_zero, List.map_nil, ROABP.evalLayerList, prodMatList,
            List.sum_nil, expNilpMat_zero, zero_smul]
          exact twoBlock_one.symm
      | succ t ih =>
          intro ht
          have hfl : ((List.finRange (t + 1)).map fun row : Fin (t + 1) =>
              colPos (n + 1) n c ⟨row.val, by omega⟩) =
              ((List.finRange t).map fun row : Fin t =>
                colPos (n + 1) n c ⟨row.val, by omega⟩) ++
              [colPos (n + 1) n c ⟨t, by omega⟩] := by
            rw [@List.finRange_succ_last t, List.map_append, List.map_singleton]
            simp only [List.map_map]
            rfl
          have heval_app : ∀ xs ys : List (Fin ((n + 1) * n)),
              B.evalLayerList ι x (xs ++ ys) = B.evalLayerList ι x xs * B.evalLayerList ι x ys := by
            intro xs ys; simp only [ROABP.evalLayerList, List.map_append, prodMatList_append]
          have hlay : evalMatPoly ι (x (B.order.posToVar (colPos (n + 1) n c ⟨t, by omega⟩)))
              (B.layers (colPos (n + 1) n c ⟨t, by omega⟩)) =
              twoBlock
                (expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n ⟨t, by omega⟩ c)))
                (x (phpVarIdx (n + 1) n ⟨t, by omega⟩ c) •
                  expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n ⟨t, by omega⟩ c)))
                0
                (expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n ⟨t, by omega⟩ c))) := by
            dsimp only [B, colSuffixROABP]
            rw [colMajorOrder_posToVar_colPos, hcol_div, hcol_mod]
            have htn : t < n := by omega
            simp only [hc, htn, ↓reduceIte, evalMatPoly_twoBlockMatPoly, evalMatPoly_expNilpMatPoly]
            rw [evalMatPoly_zero_cons, evalMatPoly_expNilpMatPoly]
            ext i j; simp [evalMatPoly]
          have hlast_lay : B.evalLayerList ι x [colPos (n + 1) n c ⟨t, by omega⟩] =
              evalMatPoly ι (x (B.order.posToVar (colPos (n + 1) n c ⟨t, by omega⟩)))
                (B.layers (colPos (n + 1) n c ⟨t, by omega⟩)) := by
            simp [ROABP.evalLayerList, prodMatList]
          have hsum_step : ((List.finRange (t + 1)).map fun row : Fin (t + 1) =>
              x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum =
              ((List.finRange t).map fun row : Fin t =>
                x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum +
                x (phpVarIdx (n + 1) n ⟨t, by omega⟩ c) := by
            rw [@List.finRange_succ_last t, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            simp only [List.map_map]
            rfl
          rw [hfl, heval_app, ih (Nat.le_of_lt ht), hlast_lay, hlay, hsum_step, twoBlock_mul]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, expNilpMat_add]
          congr 1
          simp only [Matrix.mul_smul, Matrix.smul_mul, expNilpMat_add, ← add_smul, add_comm]
    have hsplit_col : ((List.finRange (n + 1)).map fun row => colPos (n + 1) n c row) =
        ((List.finRange n).map fun row : Fin n => colPos (n + 1) n c ⟨row.val, by omega⟩) ++
          [colPos (n + 1) n c ⟨n, Nat.lt_succ_self n⟩] := by
      rw [@List.finRange_succ_last n, List.map_append, List.map_singleton]
      simp only [List.map_map]
      rfl
    have heval_app : ∀ xs ys : List (Fin ((n + 1) * n)),
        B.evalLayerList ι x (xs ++ ys) = B.evalLayerList ι x xs * B.evalLayerList ι x ys := by
      intro xs ys; simp only [ROABP.evalLayerList, List.map_append, prodMatList_append]
    have hlast_lay : B.evalLayerList ι x [colPos (n + 1) n c ⟨n, Nat.lt_succ_self n⟩] =
        twoBlock
          (expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n ⟨n, Nat.lt_succ_self n⟩ c)) *
            (mulShiftMat S (n + 1) - ((c.val + 1 : Nat) : S) • 1) +
            ((c.val + 1 : Nat) : S) • (x (phpVarIdx (n + 1) n ⟨n, Nat.lt_succ_self n⟩ c) •
              expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n ⟨n, Nat.lt_succ_self n⟩ c))))
          0 (((c.val + 1 : Nat) : S) •
            expNilpMat (n + 1) ι (x (phpVarIdx (n + 1) n ⟨n, Nat.lt_succ_self n⟩ c))) 0 := by
      simp only [ROABP.evalLayerList, List.map_singleton, prodMatList, Matrix.mul_one]
      dsimp only [B, colSuffixROABP]
      rw [colMajorOrder_posToVar_colPos, hcol_div, hcol_mod]
      have hnn : ¬ (n < n) := Nat.lt_irrefl n
      simp only [hc, hnn, ↓reduceIte, evalMatPoly_twoBlockMatPoly, evalMatPoly]
      congr 1
      · unfold suffixLastTopLeft
        rw [evalMatPoly_matPolyAdd, evalMatPoly_matPolyMulRight, evalMatPoly_smul_aux,
          evalMatPoly_zero_cons, evalMatPoly_expNilpMatPoly, map_natCast]
        congr 1
        congr 1
        ext i j
        dsimp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mulShiftMat]
        split_ifs <;> simp
      · rw [evalMatPoly_smul_aux, evalMatPoly_expNilpMatPoly, map_natCast]
    have hsum_col : colSum x c =
        ((List.finRange n).map fun row : Fin n =>
          x (phpVarIdx (n + 1) n ⟨row.val, by omega⟩ c)).sum +
          x (phpVarIdx (n + 1) n ⟨n, Nat.lt_succ_self n⟩ c) := by
      unfold colSum
      rw [@List.finRange_succ_last n, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      simp only [List.map_map]
      rfl
    rw [hsplit_col, heval_app, hmid n (le_refl n), hlast_lay, hsum_col, twoBlock_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · have hA1 : ∀ (E1 E2 K : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (s1 s2 m : S),
          E1 * (E2 * K + m • (s2 • E2)) + (s1 • E1) * (m • E2) =
          (E1 * E2) * K + m • ((s1 + s2) • (E1 * E2)) := by
        intro E1 E2 K s1 s2 m
        rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hA1, expNilpMat_add]
    · ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (expNilpMat (n + 1) ι _ i _), ← Finset.mul_sum]
      rw [← Matrix.mul_apply, expNilpMat_add]
  have hprefix : ∀ (r : Nat) (hr : r ≤ n),
      let u := vecMul (fun a => ι (B.init a)) (B.evalLayerList ι x
        ((List.finRange r).flatMap fun c =>
          (List.finRange (n + 1)).map fun row =>
            colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt hr⟩ row))
      (∀ j : Fin (n + 1), u ⟨(n + 1) + j.val, by omega⟩ = 0) ∧
      (∀ b : Fin (n + 1), b.val < (n + 1) - (r - min r (k.val + 1)) →
        u ⟨b.val, by omega⟩ =
          suffixProd (k.val + 1) r x hr * expStateVec (n + 1) ι (colPrefixSum x r hr) b) := by
    intro r
    induction r with
    | zero =>
        intro hr
        simp only [List.finRange_zero, List.flatMap_nil, ROABP.evalLayerList, List.map_nil,
          prodMatList, Matrix.vecMul_one, Nat.zero_min, Nat.sub_zero]
        have hs1 : suffixProd (k.val + 1) 0 x hr = 1 :=
          suffixProd_eq_one_of_le (k.val + 1) 0 (Nat.zero_le _) x hr
        simp only [hs1, one_mul, colPrefixSum_zero, expStateVec_zero]
        refine ⟨?_, ?_⟩
        · intro j
          have hnot : ¬ ((n + 1) + j.val < n + 1) := by omega
          simp [B, colSuffixROABP, twoBlockVec, hnot]
        · intro b _
          simp [B, colSuffixROABP, twoBlockVec, b.isLt]
    | succ r ih =>
        intro hr
        have hfl : ((List.finRange (r + 1)).flatMap fun c =>
            (List.finRange (n + 1)).map fun row =>
              colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt hr⟩ row) =
            ((List.finRange r).flatMap fun c =>
              (List.finRange (n + 1)).map fun row =>
                colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt (Nat.le_of_lt hr)⟩ row) ++
            ((List.finRange (n + 1)).map fun row => colPos (n + 1) n ⟨r, hr⟩ row) := by
          rw [@List.finRange_succ_last r, List.flatMap_append, List.flatMap_singleton]
          simp only [List.flatMap_map, Fin.val_castSucc, Fin.val_last]
        have heval_app : ∀ xs ys : List (Fin ((n + 1) * n)),
            B.evalLayerList ι x (xs ++ ys) = B.evalLayerList ι x xs * B.evalLayerList ι x ys := by
          intro xs ys; simp only [ROABP.evalLayerList, List.map_append, prodMatList_append]
        obtain ⟨ih_bot, ih_top⟩ := ih (Nat.le_of_lt hr)
        set uPrev := vecMul (fun a => ι (B.init a)) (B.evalLayerList ι x
          ((List.finRange r).flatMap fun c =>
            (List.finRange (n + 1)).map fun row =>
              colPos (n + 1) n ⟨c.val, lt_of_lt_of_le c.isLt (Nat.le_of_lt hr)⟩ row))
        have huPrev_eq : uPrev = twoBlockVec (fun b : Fin (n + 1) => uPrev ⟨b.val, by omega⟩) 0 := by
          ext i
          dsimp only [twoBlockVec]
          by_cases hi : i.val < n + 1
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Pi.zero_apply]
            have heq_idx : i = ⟨(n + 1) + (i.val - (n + 1)), by omega⟩ := by
              apply Fin.ext; simp; omega
            rw [heq_idx]
            exact ih_bot ⟨i.val - (n + 1), by omega⟩
        dsimp only
        rw [hfl, heval_app, ← Matrix.vecMul_vecMul]
        change vecMul uPrev (B.evalLayerList ι x ((List.finRange (n + 1)).map fun row =>
          colPos (n + 1) n ⟨r, hr⟩ row)) |> fun uNext =>
            (∀ j : Fin (n + 1), uNext ⟨(n + 1) + j.val, by omega⟩ = 0) ∧
            (∀ b : Fin (n + 1), b.val < (n + 1) - (r + 1 - min (r + 1) (k.val + 1)) →
              uNext ⟨b.val, by omega⟩ =
                suffixProd (k.val + 1) (r + 1) x hr *
                  expStateVec (n + 1) ι (colPrefixSum x (r + 1) hr) b)
        by_cases hrc : r ≤ k.val
        · rw [hcol_le ⟨r, hr⟩ hrc, huPrev_eq, vecMul_twoBlock]
          simp only [Matrix.vecMul_zero, add_zero]
          refine ⟨?_, ?_⟩
          · intro j
            have hnot : ¬ ((n + 1) + j.val < n + 1) := by omega
            simp [twoBlockVec, hnot]
          · intro b hb
            simp only [twoBlockVec, b.isLt, ↓reduceDIte]
            have hmin0 : r - min r (k.val + 1) = 0 := by omega
            have hmin1 : r + 1 - min (r + 1) (k.val + 1) = 0 := by omega
            have hs0 : suffixProd (k.val + 1) r x (Nat.le_of_lt hr) = 1 :=
              suffixProd_eq_one_of_le (k.val + 1) r (by omega) x (Nat.le_of_lt hr)
            have hs1 : suffixProd (k.val + 1) (r + 1) x hr = 1 :=
              suffixProd_eq_one_of_le (k.val + 1) (r + 1) (by omega) x hr
            rw [hs1, one_mul, colPrefixSum_succ x r hr]
            have hu_all : ∀ a : Fin (n + 1), a.val < n + 1 →
                uPrev ⟨a.val, by omega⟩ = expStateVec (n + 1) ι (colPrefixSum x r (Nat.le_of_lt hr)) a := by
              intro a ha
              have ha' : a.val < (n + 1) - (r - min r (k.val + 1)) := by omega
              rw [ih_top a ha', hs0, one_mul]
            have hret := vecMul_prefix_expNilpMat (n + 1) (n + 1) ι (colSum x ⟨r, hr⟩)
              (fun a => uPrev ⟨a.val, by omega⟩) _ hu_all ⟨b.val, b.isLt⟩ b.isLt
            rw [hret, vecMul_expStateVec_expNilpMat]
        · rw [hcol_gt ⟨r, hr⟩ hrc, huPrev_eq, vecMul_twoBlock]
          simp only [Matrix.vecMul_zero, add_zero]
          refine ⟨?_, ?_⟩
          · intro j
            have hnot : ¬ ((n + 1) + j.val < n + 1) := by omega
            simp [twoBlockVec, hnot]
          · intro b hb
            simp only [twoBlockVec, b.isLt, ↓reduceDIte, Matrix.zero_vecMul, add_zero]
            have hkr : k.val + 1 ≤ r := by omega
            have hmin0 : r - min r (k.val + 1) = r - (k.val + 1) := by omega
            have hmin1 : r + 1 - min (r + 1) (k.val + 1) = r + 1 - (k.val + 1) := by omega
            have hb_step : b.val + 1 < (n + 1) - (r - min r (k.val + 1)) := by omega
            have hrr : (n + 1) - (r - min r (k.val + 1)) ≤ n + 1 := Nat.sub_le _ _
            rw [suffixProd_succ (k.val + 1) r hkr x hr, colPrefixSum_succ x r hr]
            have hret := vecMul_prefix_linStep (n + 1) ((n + 1) - (r - min r (k.val + 1))) hrr ι
              (suffixProd (k.val + 1) r x (Nat.le_of_lt hr))
              (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) r
              (fun a => uPrev ⟨a.val, by omega⟩) ih_top b hb_step
            exact hret
  have hfull := (hprefix n (le_refl n)).2 ⟨0, Nat.zero_lt_succ n⟩ (by
    have hk_lt : k.val + 1 ≤ n := k.isLt
    have hmin : min n (k.val + 1) = k.val + 1 := Nat.min_eq_right hk_lt
    change (0 : Nat) < (n + 1) - (n - min n (k.val + 1))
    rw [hmin]
    omega)
  unfold ROABP.evalHom
  have heq_list : List.finRange ((n + 1) * n) =
      (List.finRange n).flatMap fun c : Fin n =>
        (List.finRange (n + 1)).map fun row : Fin (n + 1) => colPos (n + 1) n c row :=
    list_finRange_mul_eq_flatMap (n + 1) n
  rw [heq_list]
  set uFinal := vecMul (fun a => ι (B.init a)) (B.evalLayerList ι x
    ((List.finRange n).flatMap fun c =>
      (List.finRange (n + 1)).map fun row => colPos (n + 1) n c row))
  change uFinal ⬝ᵥ (fun b => ι (B.final b)) = _
  dsimp only [dotProduct]
  have hfin_eq : ∀ b : Fin ((n + 1) + (n + 1)),
      ι (B.final b) = if b.val = 0 then (1 : S) else 0 := by
    intro b
    dsimp only [B, colSuffixROABP, twoBlockVec]
    by_cases hb : b.val < n + 1
    · simp only [hb, ↓reduceDIte]
      by_cases hb0 : b.val = 0 <;> simp [hb0]
    · have hb0 : b.val ≠ 0 := by omega
      simp [hb, hb0]
  simp_rw [hfin_eq]
  let b₀ : Fin ((n + 1) + (n + 1)) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single b₀]
  · simp only [b₀, ↓reduceIte, mul_one]
    change uFinal ⟨0, by omega⟩ = _
    rw [hfull]
    simp [expStateVec, invFactRat_zero]
  · intro b _ hne
    have hb0 : b.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [hb0]
  · intro hnot
    exfalso; exact hnot (Finset.mem_univ b₀)

private theorem sum_finRange_sq_sub {S : Type} [CommRing S] :
    ∀ (m : Nat) (f : Fin m → S),
      ((List.finRange m).map f).sum ^ 2 - ((List.finRange m).map f).sum =
        ((List.finRange m).map fun i => f i ^ 2 - f i).sum +
        2 * ((List.finRange m).flatMap fun i₁ =>
          ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
            f i₁ * f i₂).sum
  | 0, _ => by simp
  | m + 1, f => by
      have ih := sum_finRange_sq_sub m (fun i => f i.succ)
      have h0_filt : ((List.finRange (m + 1)).filter fun i₂ => decide ((0 : Fin (m + 1)).val < i₂.val)) =
          (List.finRange m).map Fin.succ := by
        rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.val_zero, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply List.filter_eq_self.mpr
        intro a ha
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        simp
      have hs_filt : ∀ u : Fin m,
          ((List.finRange (m + 1)).filter fun i₂ => decide (u.succ.val < i₂.val)) =
          ((List.finRange m).filter fun i₂ => decide (u.val < i₂.val)).map Fin.succ := by
        intro u
        rw [List.finRange_succ, List.filter_cons]
        have hfalse : decide (u.succ.val < (0 : Fin (m + 1)).val) = false := by simp
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.filter_map]
        apply congrArg (List.map Fin.succ)
        apply List.filter_congr
        intro i₂ _; simp
      have hflat : ∀ (xs : List (Fin m)) (g : Fin m → List S),
          (xs.flatMap g).sum = (xs.map fun a => (g a).sum).sum := by
        intro xs g; induction xs with | nil => simp | cons a xs ihx => simp [List.flatMap_cons, ihx]
      have hmul_s : ∀ (xs : List (Fin m)) (c : S) (g : Fin m → S),
          c * (xs.map g).sum = (xs.map fun a => c * g a).sum := by
        intro xs c g; induction xs with | nil => simp | cons a xs ihx => simp [mul_add, ihx]
      have hhead_pairs : (((0 :: (List.finRange m).map Fin.succ).filter fun i₂ =>
          decide ((0 : Fin (m + 1)).val < i₂.val)).map fun i₂ => f 0 * f i₂).sum =
          f 0 * ((List.finRange m).map fun i => f i.succ).sum := by
        rw [← List.finRange_succ, h0_filt, List.map_map, hmul_s]
        rfl
      have htail_pairs : ((List.finRange m).flatMap fun u =>
          ((0 :: (List.finRange m).map Fin.succ).filter fun i₂ => decide (u.succ.val < i₂.val)).map
            fun i₂ => f u.succ * f i₂).sum =
          ((List.finRange m).flatMap fun i₁ =>
            ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
              f i₁.succ * f i₂.succ).sum := by
        rw [hflat, hflat]
        congr 1
        apply List.map_congr_left
        intro u _
        rw [← List.finRange_succ, hs_filt u, List.map_map]
        rfl
      conv_lhs => rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      conv_rhs => rw [List.finRange_succ, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.sum_append, hhead_pairs, List.flatMap_map, htail_pairs]
      dsimp only [Function.comp_def] at ih ⊢
      have hsq : ∀ A B : S, (A + B) ^ 2 - (A + B) = (A ^ 2 - A) + (B ^ 2 - B) + 2 * (A * B) :=
        fun A B => by ring
      rw [hsq, ih]
      simp only [List.map_map, Function.comp_def]
      ring

private theorem colSum_sq_sub (n : Nat) (k : Fin n) {S : Type} [CommRing S]
    (x : Fin ((n + 1) * n) → S) :
    colSum x k ^ 2 - colSum x k =
      ((List.finRange (n + 1)).map fun i =>
        x (phpVarIdx (n + 1) n i k) ^ 2 - x (phpVarIdx (n + 1) n i k)).sum +
      2 * ((List.finRange (n + 1)).flatMap fun i₁ =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
          x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)).sum :=
  sum_finRange_sq_sub (n + 1) (fun i => x (phpVarIdx (n + 1) n i k))

private theorem colPrefixSum_n_eq_totalSum (n : Nat) {S : Type} [CommSemiring S]
    (x : Fin ((n + 1) * n) → S) :
    colPrefixSum x n (le_refl n) = ((List.finRange ((n + 1) * n)).map x).sum := by
  have hperm : ((List.finRange ((n + 1) * n)).map x).sum =
      ((List.finRange ((n + 1) * n)).map fun p => x ((colMajorOrder (n + 1) n).posToVar p)).sum := by
    rw [list_map_finRange_sum_eq ((n + 1) * n) x,
      list_map_finRange_sum_eq ((n + 1) * n) (fun p => x ((colMajorOrder (n + 1) n).posToVar p))]
    let e : Fin ((n + 1) * n) ≃ Fin ((n + 1) * n) :=
      { toFun := (colMajorOrder (n + 1) n).posToVar
        invFun := (colMajorOrder (n + 1) n).varToPos
        left_inv := (colMajorOrder (n + 1) n).left_inv
        right_inv := (colMajorOrder (n + 1) n).right_inv }
    exact (Fintype.sum_equiv e (fun p => x ((colMajorOrder (n + 1) n).posToVar p)) x
      (fun _ => rfl)).symm
  rw [hperm, list_finRange_mul_eq_flatMap (n + 1) n]
  have hflat : ∀ (xs : List (Fin n)) (g : Fin n → List (Fin ((n + 1) * n))),
      ((xs.flatMap g).map fun p => x ((colMajorOrder (n + 1) n).posToVar p)).sum =
        (xs.map fun c => ((g c).map fun p => x ((colMajorOrder (n + 1) n).posToVar p)).sum).sum := by
    intro xs g
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, ih]
  rw [hflat]
  unfold colPrefixSum colSum
  congr 1
  apply List.map_congr_left
  intro c _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  dsimp only [Function.comp_def]
  rw [colMajorOrder_posToVar_colPos]

private theorem suffixProd_step_split {S : Type} [CommRing S] {n : Nat}
    (r : Nat) (hr : r + 1 ≤ n) (x : Fin ((n + 1) * n) → S) :
    ∀ t : Nat, ∀ ht : t ≤ n, r + 1 ≤ t →
      suffixProd r t x ht =
        linColStep r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) *
          suffixProd (r + 1) t x ht
  | 0, _, hrt => by omega
  | t + 1, ht, hrt => by
      by_cases heq : t = r
      · subst t
        rw [suffixProd_succ r r (le_refl r) x ht,
          suffixProd_eq_one_of_le r r (le_refl r) x (Nat.le_of_lt ht),
          suffixProd_eq_one_of_le (r + 1) (r + 1) (le_refl (r + 1)) x ht]
        ring
      · have hrt' : r + 1 ≤ t := by omega
        have ih := suffixProd_step_split r hr x t (Nat.le_of_lt ht) hrt'
        rw [suffixProd_succ r t (by omega) x ht, suffixProd_succ (r + 1) t hrt' x ht, ih]
        ring

private theorem col_telescoping_identity (n : Nat) {S : Type} [CommRing S]
    (x : Fin ((n + 1) * n) → S) :
    ((List.finRange n).map fun k : Fin n =>
      (holeQuotRec k.val (colPrefixSum x k.val (Nat.le_of_lt k.isLt)) (colSum x k) *
        suffixProd (k.val + 1) n x (le_refl n)) *
      (colSum x k ^ 2 - colSum x k)).sum =
      fallingPoly (colPrefixSum x n (le_refl n)) (n + 1) := by
  have hgen : ∀ (r : Nat) (hr : r ≤ n),
      ((List.finRange r).map fun k : Fin r =>
        (holeQuotRec k.val (colPrefixSum x k.val (Nat.le_of_lt (lt_of_lt_of_le k.isLt hr)))
          (colSum x ⟨k.val, lt_of_lt_of_le k.isLt hr⟩) *
          suffixProd (k.val + 1) n x (le_refl n)) *
        (colSum x ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ ^ 2 -
          colSum x ⟨k.val, lt_of_lt_of_le k.isLt hr⟩)).sum =
        fallingPoly (colPrefixSum x r hr) (r + 1) * suffixProd r n x (le_refl n) := by
    intro r
    induction r with
    | zero =>
        intro hr
        simp [colPrefixSum_zero, fallingPoly]
    | succ r ih =>
        intro hr
        have hstep := ih (Nat.le_of_lt hr)
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        have hprefix_eq : ((List.finRange r).map ((fun k : Fin (r + 1) =>
            (holeQuotRec k.val (colPrefixSum x k.val (Nat.le_of_lt (lt_of_lt_of_le k.isLt hr)))
              (colSum x ⟨k.val, lt_of_lt_of_le k.isLt hr⟩) *
              suffixProd (k.val + 1) n x (le_refl n)) *
            (colSum x ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ ^ 2 -
              colSum x ⟨k.val, lt_of_lt_of_le k.isLt hr⟩)) ∘ Fin.castSucc)) =
            (List.finRange r).map fun k : Fin r =>
              (holeQuotRec k.val
                (colPrefixSum x k.val (Nat.le_of_lt (lt_of_lt_of_le k.isLt (Nat.le_of_lt hr))))
                (colSum x ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt hr)⟩) *
                suffixProd (k.val + 1) n x (le_refl n)) *
              (colSum x ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt hr)⟩ ^ 2 -
                colSum x ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt hr)⟩) := by
          apply List.map_congr_left; intro k _; rfl
        rw [List.map_map, hprefix_eq, hstep]
        simp only [Fin.val_last]
        rw [suffixProd_step_split r hr x n (le_refl n) hr, colPrefixSum_succ x r hr]
        have hq := mul_holeQuotRec (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) r
        have hq' : (colSum x ⟨r, hr⟩ ^ 2 - colSum x ⟨r, hr⟩) *
            holeQuotRec r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) =
            fallingPoly (colPrefixSum x r (Nat.le_of_lt hr) + colSum x ⟨r, hr⟩) (r + 2) -
            linColStep r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) *
              fallingPoly (colPrefixSum x r (Nat.le_of_lt hr)) (r + 1) := hq
        calc fallingPoly (colPrefixSum x r (Nat.le_of_lt hr)) (r + 1) *
              (linColStep r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) *
                suffixProd (r + 1) n x (le_refl n)) +
              (holeQuotRec r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) *
                suffixProd (r + 1) n x (le_refl n)) *
              (colSum x ⟨r, hr⟩ ^ 2 - colSum x ⟨r, hr⟩)
            = linColStep r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩) *
                fallingPoly (colPrefixSum x r (Nat.le_of_lt hr)) (r + 1) *
                suffixProd (r + 1) n x (le_refl n) +
              ((colSum x ⟨r, hr⟩ ^ 2 - colSum x ⟨r, hr⟩) *
                holeQuotRec r (colPrefixSum x r (Nat.le_of_lt hr)) (colSum x ⟨r, hr⟩)) *
                suffixProd (r + 1) n x (le_refl n) := by ring
          _ = fallingPoly (colPrefixSum x r (Nat.le_of_lt hr) + colSum x ⟨r, hr⟩) (r + 2) *
                suffixProd (r + 1) n x (le_refl n) := by rw [hq']; ring
  have hres := hgen n (le_refl n)
  rw [suffixProd_eq_one_of_le n n (le_refl n) x (le_refl n), mul_one] at hres
  exact hres

/-! ### Full `FPHP_n^{n+1}` `FixedOrderROABPIPSProof` Assembly & Size-Transparent `linFphpAxioms` -/

private theorem list_sum_zipWith_eq_finRange {S : Type} [CommRing S] {α β : Type} :
    ∀ (k : Nat) (xs : List α) (ys : List β) (hx : xs.length = k) (hy : ys.length = k)
      (f : α → β → S),
      ((List.finRange k).map fun j =>
        f (xs[j.val]'(by omega)) (ys[j.val]'(by omega))).sum = (List.zipWith f xs ys).sum
  | 0, [], [], _, _, _ => by simp
  | 0, _ :: _, _, hx, _, _ => by simp at hx
  | 0, _, _ :: _, _, hy, _ => by simp at hy
  | k + 1, xs, ys, hx, hy, f => by
      cases xs with
      | nil => simp at hx
      | cons x xs =>
          cases ys with
          | nil => simp at hy
          | cons y ys =>
              have hx' : xs.length = k := by simpa using hx
              have hy' : ys.length = k := by simpa using hy
              rw [List.finRange_succ, List.map_cons, List.sum_cons, List.zipWith_cons_cons,
                List.sum_cons, ← list_sum_zipWith_eq_finRange k xs ys hx' hy' f, List.map_map]
              simp only [Fin.val_zero, List.getElem_cons_zero]
              congr 1

private theorem flatMap_filter_length_le_mul {α β : Type} (xs : List α) (g : α → List β) (B : Nat)
    (hg : ∀ a ∈ xs, (g a).length ≤ B) :
    (xs.flatMap g).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hg a List.mem_cons_self
      have hxs := ih (fun u hu => hg u (List.mem_cons_of_mem a hu))
      omega

private def fphpFixedOrderProofZero : FixedOrderROABPIPSProof ℚ (fphpAxioms ℚ 1 0) where
  order := colMajorOrder 1 0
  axMultWidths := fun _ => 1
  axMults := fun _ => ROABP.const ℚ (colMajorOrder 1 0) 1
  axOrder := fun _ => rfl
  boolMultWidths := fun _ => 1
  boolMults := fun _ => ROABP.const ℚ (colMajorOrder 1 0) 0
  boolOrder := fun _ => rfl
  sum_eq_one := fun {S} _ ι x => by
    let axs := fphpAxioms ℚ 1 0
    have hlen : axs.length = 1 := by
      simp [axs, fphpAxioms, fphpPigeonBlock, fphpColBlock, fphpFuncBlock]
    have hget : ∀ j : Fin axs.length,
        axs[j.val]'j.isLt = fphpPigeonCircuit ℚ 1 0 ⟨0, Nat.zero_lt_one⟩ := fun j => by
      have hj0 : j.val = 0 := by omega
      simp only [axs, fphpAxioms, fphpPigeonBlock, fphpColBlock, fphpFuncBlock, hj0]
      rfl
    have hsum1 : ((List.finRange axs.length).map fun j =>
        (ROABP.const ℚ (colMajorOrder 1 0) 1).evalHom ι x *
          (axs[j.val]'j.isLt).evalHom ι x).sum = 1 := by
      have hmap : ((List.finRange axs.length).map fun j =>
          (ROABP.const ℚ (colMajorOrder 1 0) 1).evalHom ι x *
            (axs[j.val]'j.isLt).evalHom ι x) = [1] := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _
          rw [List.length_map, List.length_finRange, hlen] at hi1
          have hi0 : i = 0 := by omega
          subst hi0
          have hax0 : axs[0]'(by omega) = fphpPigeonCircuit ℚ 1 0 ⟨0, Nat.zero_lt_one⟩ :=
            hget ⟨0, by omega⟩
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_singleton,
            Fin.val_cast]
          rw [hax0, ROABP.evalHom_const, map_one, one_mul, evalHom_fphpPigeonCircuit]
          simp
      rw [hmap]
      simp
    simp only [Nat.mul_zero, List.finRange_zero, List.map_nil, List.sum_nil, add_zero]
    exact hsum1

private def fphpColMultROABP (n : Nat) (k : Fin n) :
    ROABP ℚ ((n + 1) * n) (((n + 1) * (n + 1)) * ((n + 1) + (n + 1))) :=
  (bivarColPrefixROABP n k (holeQuotCoeffs k.val)).mul (colSuffixROABP n k) rfl

private theorem fphpColMultROABP_size_le (n : Nat) (k : Fin n) :
    (fphpColMultROABP n k).size ≤ 16 * (n + 2) ^ 9 := by
  unfold fphpColMultROABP ROABP.size
  have hmax : ((bivarColPrefixROABP n k (holeQuotCoeffs k.val)).mul (colSuffixROABP n k) rfl).maxLayerLen ≤
      (n + 1) + (n + 2) :=
    le_trans (ROABP.maxLayerLen_mul_le (bivarColPrefixROABP n k (holeQuotCoeffs k.val)) (colSuffixROABP n k) rfl)
      (Nat.add_le_add (bivarColPrefixROABP_maxLayerLen n k (holeQuotCoeffs k.val))
        (colSuffixROABP_maxLayerLen n k))
  let W := ((n + 1) * (n + 1)) * ((n + 1) + (n + 1))
  have hW : W ≤ 2 * (n + 2) ^ 3 := by
    dsimp only [W]
    nlinarith [sq_nonneg (n + 2)]
  have hW2 : W * W ≤ 4 * (n + 2) ^ 6 := by
    have h1 : W * W ≤ (2 * (n + 2) ^ 3) * (2 * (n + 2) ^ 3) := Nat.mul_le_mul hW hW
    calc W * W ≤ (2 * (n + 2) ^ 3) * (2 * (n + 2) ^ 3) := h1
      _ = 4 * (n + 2) ^ 6 := by ring
  have hN : (n + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  let L := ((bivarColPrefixROABP n k (holeQuotCoeffs k.val)).mul (colSuffixROABP n k) rfl).maxLayerLen + 1
  change (n + 1) * n * (W * W * L) + W + 1 ≤ 16 * (n + 2) ^ 9
  have hL : L ≤ 2 * (n + 2) := by
    dsimp only [L]
    omega
  have hprod1 : W * W * L ≤ 8 * (n + 2) ^ 7 := by
    calc W * W * L ≤ (4 * (n + 2) ^ 6) * (2 * (n + 2)) := Nat.mul_le_mul hW2 hL
      _ = 8 * (n + 2) ^ 7 := by ring
  have hprod2 : (n + 1) * n * (W * W * L) ≤ 8 * (n + 2) ^ 9 := by
    calc (n + 1) * n * (W * W * L) ≤ (n + 2) ^ 2 * (8 * (n + 2) ^ 7) := Nat.mul_le_mul hN hprod1
      _ = 8 * (n + 2) ^ 9 := by ring
  have htail : W + 1 ≤ 8 * (n + 2) ^ 9 := by
    have hpow : (n + 2) ^ 3 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc (n + 1) * n * (W * W * L) + W + 1
      = (n + 1) * n * (W * W * L) + (W + 1) := by ring
    _ ≤ 8 * (n + 2) ^ 9 + 8 * (n + 2) ^ 9 := Nat.add_le_add hprod2 htail
    _ = 16 * (n + 2) ^ 9 := by ring

private abbrev fphpFixedOrderMultEntry (n : Nat) :=
  Σ w, { B : ROABP ℚ ((n + 1) * n) w // B.order = colMajorOrder (n + 1) n }

private def fphpPigeonMults (n : Nat) : List (fphpFixedOrderMultEntry n) :=
  let cNorm : ℚ := invFactRat (n + 1)
  let G : ROABP ℚ ((n + 1) * n) (n + 1) :=
    (polyOfSumROABP (colMajorOrder (n + 1) n) n (pigeonDivCoeffs ((n + 1 : Nat) : ℚ) (n + 1))).scale cNorm
  (List.finRange (n + 1)).map fun _ => ⟨n + 1, ⟨G, rfl⟩⟩

private def fphpColMults (n : Nat) : List (fphpFixedOrderMultEntry n) :=
  let cNorm : ℚ := invFactRat (n + 1)
  (List.finRange (n + 1)).flatMap fun i₁ =>
    ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun _ =>
      (List.finRange n).map fun k =>
        ⟨_, ⟨(fphpColMultROABP n k).scale (2 * cNorm), rfl⟩⟩

private def fphpFuncMults (n : Nat) : List (fphpFixedOrderMultEntry n) :=
  let Z : ROABP ℚ ((n + 1) * n) 1 := ROABP.const ℚ (colMajorOrder (n + 1) n) 0
  (List.finRange (n + 1)).flatMap fun _ =>
    (List.finRange n).flatMap fun j₁ =>
      ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ => ⟨1, ⟨Z, rfl⟩⟩

private theorem fphpAllMults_length (n : Nat) :
    (fphpPigeonMults n ++ fphpColMults n ++ fphpFuncMults n).length =
      (fphpAxioms ℚ (n + 1) n).length := by
  have h1 : (fphpPigeonMults n).length = (fphpPigeonBlock ℚ (n + 1) n).length := by
    unfold fphpPigeonMults fphpPigeonBlock
    erw [List.length_map, List.length_map, List.length_finRange]
  have h2 : (fphpColMults n).length = (fphpColBlock ℚ (n + 1) n).length := by
    unfold fphpColMults fphpColBlock
    have hfl : ∀ {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ),
        (∀ a ∈ xs, (f a).length = (g a).length) → (xs.flatMap f).length = (xs.flatMap g).length := by
      intro α β γ xs f g h
      induction xs with
      | nil => simp
      | cons a xs ih =>
          simp [List.flatMap_cons, h a List.mem_cons_self,
            ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    refine hfl _ _ _ (fun i₁ _ => hfl _ _ _ (fun i₂ _ => by erw [List.length_map, List.length_map]))
  have h3 : (fphpFuncMults n).length = (fphpFuncBlock ℚ (n + 1) n).length := by
    unfold fphpFuncMults fphpFuncBlock
    have hfl : ∀ {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ),
        (∀ a ∈ xs, (f a).length = (g a).length) → (xs.flatMap f).length = (xs.flatMap g).length := by
      intro α β γ xs f g h
      induction xs with
      | nil => simp
      | cons a xs ih =>
          simp [List.flatMap_cons, h a List.mem_cons_self,
            ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    refine hfl _ _ _ (fun i _ => hfl _ _ _ (fun j₁ _ => by erw [List.length_map, List.length_map]))
  simp only [fphpAxioms, List.length_append, h1, h2, h3]

private theorem fphpColMults_sum_eval {S : Type} [CommRing S] (n : Nat) (ι : ℚ →+* S)
    (x : Fin ((n + 1) * n) → S) :
    (List.zipWith (fun (e : fphpFixedOrderMultEntry n) (ax : AlgCircuit ℚ ((n + 1) * n)) =>
        e.2.1.evalHom ι x * ax.evalHom ι x) (fphpColMults n) (fphpColBlock ℚ (n + 1) n)).sum =
      ((List.finRange n).map fun k =>
        2 * ι (invFactRat (n + 1)) * (fphpColMultROABP n k).evalHom ι x *
          ((List.finRange (n + 1)).flatMap fun i₁ =>
            ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
              x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)).sum).sum := by
  have hflat_zw : ∀ {α : Type} (xs : List α)
      (f : α → List (fphpFixedOrderMultEntry n)) (g : α → List (AlgCircuit ℚ ((n + 1) * n))),
      (∀ a ∈ xs, (f a).length = (g a).length) →
      (List.zipWith (fun e ax => e.2.1.evalHom ι x * ax.evalHom ι x)
        (xs.flatMap f) (xs.flatMap g)).sum =
      (xs.map fun a => (List.zipWith (fun e ax => e.2.1.evalHom ι x * ax.evalHom ι x)
        (f a) (g a)).sum).sum := by
    intro α xs f g hfl
    induction xs with
    | nil => simp
    | cons a xs ih =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
        rw [List.zipWith_append (hfl a List.mem_cons_self), List.sum_append,
          ih (fun b hb => hfl b (List.mem_cons_of_mem a hb))]
  have hfl_len : ∀ {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ),
      (∀ a ∈ xs, (f a).length = (g a).length) → (xs.flatMap f).length = (xs.flatMap g).length := by
    intro α β γ xs f g h
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
  unfold fphpColMults fphpColBlock
  rw [hflat_zw _ _ _ (fun i₁ _ => hfl_len _ _ _ (fun i₂ _ => by erw [List.length_map, List.length_map]))]
  have hinner : ∀ i₁ : Fin (n + 1),
      ((List.map (fun i₂ => (List.zipWith (fun e ax => e.2.1.evalHom ι x * ax.evalHom ι x)
          ((List.finRange n).map fun k =>
            (⟨_, ⟨(fphpColMultROABP n k).scale (2 * invFactRat (n + 1)), rfl⟩⟩ : fphpFixedOrderMultEntry n))
          ((List.finRange n).map fun k => fphpColCircuit ℚ (n + 1) n i₁ i₂ k)).sum)
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val))).sum) =
      ((List.finRange n).map fun k =>
        2 * ι (invFactRat (n + 1)) * (fphpColMultROABP n k).evalHom ι x *
          (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
            x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)).sum).sum := by
    intro i₁
    have hdiag_k : ∀ i₂ : Fin (n + 1),
        (List.zipWith (fun e ax => e.2.1.evalHom ι x * ax.evalHom ι x)
          ((List.finRange n).map fun k =>
            (⟨_, ⟨(fphpColMultROABP n k).scale (2 * invFactRat (n + 1)), rfl⟩⟩ : fphpFixedOrderMultEntry n))
          ((List.finRange n).map fun k => fphpColCircuit ℚ (n + 1) n i₁ i₂ k)).sum =
        ((List.finRange n).map fun k =>
          2 * ι (invFactRat (n + 1)) * (fphpColMultROABP n k).evalHom ι x *
            (x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k))).sum := by
      intro i₂
      rw [List.zipWith_map_left, List.zipWith_map_right]
      have hzw_diag : ∀ ks : List (Fin n),
          (List.zipWith (fun (k₁ k₂ : Fin n) =>
            ((⟨_, ⟨(fphpColMultROABP n k₁).scale (2 * invFactRat (n + 1)), rfl⟩⟩ :
                fphpFixedOrderMultEntry n).2.1.evalHom ι x *
              (fphpColCircuit ℚ (n + 1) n i₁ i₂ k₂).evalHom ι x)) ks ks) =
          ks.map fun k => 2 * ι (invFactRat (n + 1)) * (fphpColMultROABP n k).evalHom ι x *
            (x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)) := by
        intro ks
        induction ks with
        | nil => simp
        | cons k ks ihk =>
            rw [List.zipWith_cons_cons, List.map_cons, ihk]
            congr 1
            rw [ROABP.evalHom_scale, map_mul, evalHom_fphpColCircuit]
            simp [map_ofNat]
      rw [hzw_diag]
    have hswap : ∀ (ys : List (Fin (n + 1))) (g : Fin (n + 1) → Fin n → S),
        (ys.map fun y => ((List.finRange n).map fun k => g y k).sum).sum =
        ((List.finRange n).map fun k => (ys.map fun y => g y k).sum).sum := by
      intro ys g
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons, ihy]
          clear ihy
          induction (List.finRange n) with
          | nil => simp
          | cons k ks ihk =>
              simp only [List.map_cons, List.sum_cons]
              rw [← ihk]
              ring
    simp_rw [hdiag_k]
    rw [hswap]
    apply congrArg List.sum; apply List.map_congr_left; intro k _
    have hmul_s : ∀ (ys : List (Fin (n + 1))) (c : S) (g : Fin (n + 1) → S),
        c * (ys.map g).sum = (ys.map fun y => c * g y).sum := by
      intro ys c g; induction ys with | nil => simp | cons y ys ihy => simp [mul_add, ihy]
    exact (hmul_s _ _ _).symm
  have hflat1 : ∀ i₁ : Fin (n + 1),
      (List.zipWith (fun e ax => e.2.1.evalHom ι x * ax.evalHom ι x)
        (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun _ =>
          (List.finRange n).map fun k =>
            (⟨_, ⟨(fphpColMultROABP n k).scale (2 * invFactRat (n + 1)), rfl⟩⟩ :
              fphpFixedOrderMultEntry n))
        (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
          (List.finRange n).map fun k => fphpColCircuit ℚ (n + 1) n i₁ i₂ k)).sum =
      ((List.finRange n).map fun k =>
        2 * ι (invFactRat (n + 1)) * (fphpColMultROABP n k).evalHom ι x *
          (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
            x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)).sum).sum := by
    intro i₁
    rw [hflat_zw _ _ _ (fun i₂ _ => by simp)]
    exact hinner i₁
  simp_rw [hflat1]
  have hswap2 : ∀ (xs : List (Fin (n + 1))) (g : Fin (n + 1) → Fin n → S),
      (xs.map fun y => ((List.finRange n).map fun k => g y k).sum).sum =
      ((List.finRange n).map fun k => (xs.map fun y => g y k).sum).sum := by
    intro xs g
    induction xs with
    | nil => simp
    | cons y xs ihy =>
        simp only [List.map_cons, List.sum_cons, ihy]
        clear ihy
        induction (List.finRange n) with
        | nil => simp
        | cons k ks ihk =>
            simp only [List.map_cons, List.sum_cons]
            rw [← ihk]
            ring
  rw [hswap2]
  apply congrArg List.sum; apply List.map_congr_left; intro k _
  have hflat_sum : ∀ (xs : List (Fin (n + 1))) (g : Fin (n + 1) → List S),
      (xs.flatMap g).sum = (xs.map fun a => (g a).sum).sum := by
    intro xs g; induction xs with | nil => simp | cons a xs ih => simp [List.flatMap_cons, ih]
  rw [hflat_sum]
  have hmul_s : ∀ (ys : List (Fin (n + 1))) (c : S) (g : Fin (n + 1) → S),
      c * (ys.map g).sum = (ys.map fun y => c * g y).sum := by
    intro ys c g; induction ys with | nil => simp | cons y ys ihy => simp [mul_add, ihy]
  exact (hmul_s _ _ _).symm

private def fphpFixedOrderProofPos (n : Nat) (hn : 0 < n) :
    FixedOrderROABPIPSProof ℚ (fphpAxioms ℚ (n + 1) n) :=
  let allM := fphpPigeonMults n ++ fphpColMults n ++ fphpFuncMults n
  let hlen := fphpAllMults_length n
  { order := colMajorOrder (n + 1) n
    axMultWidths := fun j => (allM[j.val]'(by rw [hlen]; exact j.isLt)).1
    axMults := fun j => (allM[j.val]'(by rw [hlen]; exact j.isLt)).2.1
    axOrder := fun j => (allM[j.val]'(by rw [hlen]; exact j.isLt)).2.2
    boolMultWidths := fun _ => ((n + 1) * (n + 1)) * ((n + 1) + (n + 1))
    boolMults := fun v => (fphpColMultROABP n ⟨v.val % n, Nat.mod_lt _ hn⟩).scale (invFactRat (n + 1))
    boolOrder := fun _ => rfl
    sum_eq_one := fun {S} _ ι x => by
      let fAx : fphpFixedOrderMultEntry n → AlgCircuit ℚ ((n + 1) * n) → S :=
        fun e ax => e.2.1.evalHom ι x * ax.evalHom ι x
      rw [list_sum_zipWith_eq_finRange (fphpAxioms ℚ (n + 1) n).length allM
        (fphpAxioms ℚ (n + 1) n) hlen rfl fAx]
      have hlen_p : (fphpPigeonMults n).length = (fphpPigeonBlock ℚ (n + 1) n).length := by
        unfold fphpPigeonMults fphpPigeonBlock
        erw [List.length_map, List.length_map, List.length_finRange]
      have hlen_c : (fphpColMults n).length = (fphpColBlock ℚ (n + 1) n).length := by
        unfold fphpColMults fphpColBlock
        have hfl : ∀ {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ),
            (∀ a ∈ xs, (f a).length = (g a).length) →
              (xs.flatMap f).length = (xs.flatMap g).length := by
          intro α β γ xs f g h
          induction xs with
          | nil => simp
          | cons a xs ih =>
              simp [List.flatMap_cons, h a List.mem_cons_self,
                ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
        refine hfl _ _ _ (fun _ _ => hfl _ _ _ (fun _ _ => by erw [List.length_map, List.length_map]))
      have hsplit : List.zipWith fAx allM (fphpAxioms ℚ (n + 1) n) =
          List.zipWith fAx (fphpPigeonMults n) (fphpPigeonBlock ℚ (n + 1) n) ++
          List.zipWith fAx (fphpColMults n) (fphpColBlock ℚ (n + 1) n) ++
          List.zipWith fAx (fphpFuncMults n) (fphpFuncBlock ℚ (n + 1) n) := by
        dsimp only [allM, fphpAxioms]
        rw [List.zipWith_append (by simp [hlen_p, hlen_c]), List.zipWith_append hlen_p]
      rw [hsplit, List.sum_append, List.sum_append]
      have hfunc0 : (List.zipWith fAx (fphpFuncMults n) (fphpFuncBlock ℚ (n + 1) n)).sum = 0 := by
        apply List.sum_eq_zero
        intro u hu
        have hmem : ∃ e ∈ fphpFuncMults n, ∃ ax ∈ fphpFuncBlock ℚ (n + 1) n, fAx e ax = u := by
          clear hsplit hlen hlen_p hlen_c
          generalize fphpFuncMults n = xs at hu
          generalize fphpFuncBlock ℚ (n + 1) n = ys at hu
          induction xs generalizing ys with
          | nil => cases ys <;> simp at hu
          | cons a xs ih =>
              cases ys with
              | nil => simp at hu
              | cons b ys =>
                  simp only [List.zipWith_cons_cons, List.mem_cons] at hu
                  rcases hu with rfl | hm
                  · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
                  · obtain ⟨e, he, ax, hax, rfl⟩ := ih ys hm
                    exact ⟨e, List.mem_cons_of_mem a he, ax, List.mem_cons_of_mem b hax, rfl⟩
        obtain ⟨e, he, ax, _, rfl⟩ := hmem
        unfold fphpFuncMults at he
        obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp he
        obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
        dsimp only [fAx]
        rw [← heq]
        simp [ROABP.evalHom_const]
      let cN : ℚ := invFactRat (n + 1)
      let totS : S := ((List.finRange ((n + 1) * n)).map x).sum
      let Gval : S := pigeonDivPoly ((n + 1 : Nat) : S) (n + 1) totS
      have hpig_sum : (List.zipWith fAx (fphpPigeonMults n) (fphpPigeonBlock ℚ (n + 1) n)).sum =
          ι cN * (((n + 1 : Nat) : S) - totS) * Gval := by
        unfold fphpPigeonMults fphpPigeonBlock
        rw [List.zipWith_map_left, List.zipWith_map_right]
        have hdiag : ∀ is : List (Fin (n + 1)),
            (List.zipWith (fun i₁ i₂ =>
              fAx ⟨n + 1, ⟨(polyOfSumROABP (colMajorOrder (n + 1) n) n
                (pigeonDivCoeffs ((n + 1 : Nat) : ℚ) (n + 1))).scale cN, rfl⟩⟩
                (fphpPigeonCircuit ℚ (n + 1) n i₂)) is is).sum =
            ι cN * Gval * (is.map fun i => (1 - ((List.finRange n).map fun j =>
              x (phpVarIdx (n + 1) n i j)).sum)).sum := by
          intro is
          induction is with
          | nil => simp
          | cons i is ih =>
              rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
              dsimp only [fAx]
              rw [ROABP.evalHom_scale, evalHom_polyOfSumROABP _ _ _
                (pigeonDivCoeffs_length_le _ _), evalUniPoly_pigeonDivCoeffs,
                evalHom_fphpPigeonCircuit, map_natCast]
              change ι cN * Gval * (1 - ((List.finRange n).map fun j => x (phpVarIdx (n + 1) n i j)).sum) +
                ι cN * Gval * _ = _
              ring
        rw [hdiag]
        have hsum_rows : ((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
            1 - ((List.finRange n).map fun j => x (phpVarIdx (n + 1) n i j)).sum).sum =
            ((n + 1 : Nat) : S) - totS := by
          have hsub_sum : ∀ (xs : List (Fin (n + 1))) (g : Fin (n + 1) → S),
              (xs.map fun i => 1 - g i).sum = (xs.length : S) - (xs.map g).sum := by
            intro xs g
            induction xs with
            | nil => simp
            | cons a xs ih =>
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
                  List.length_cons, Nat.cast_succ]
                ring
          rw [hsub_sum, List.length_finRange]
          congr 1
          have hrow_perm : ((List.finRange (n + 1)).map fun i =>
              ((List.finRange n).map fun j => x (phpVarIdx (n + 1) n i j)).sum).sum = totS := by
            dsimp only [totS]
            rw [list_map_finRange_sum_eq (n + 1), list_map_finRange_sum_eq ((n + 1) * n)]
            let e : Fin (n + 1) × Fin n ≃ Fin ((n + 1) * n) :=
              { toFun := fun p => phpVarIdx (n + 1) n p.1 p.2
                invFun := fun v => ⟨⟨v.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (n + 1) n ▸ v.isLt)⟩,
                  ⟨v.val % n, Nat.mod_lt _ hn⟩⟩
                left_inv := fun p => by
                  ext
                  · simp only [phpVarIdx]
                    rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
                  · simp only [phpVarIdx]
                    rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
                right_inv := fun v => by
                  apply Fin.ext
                  simp only [phpVarIdx]
                  rw [Nat.mul_comm _ n]
                  exact Nat.div_add_mod v.val n }
            have hsum_inner : ∀ i : Fin (n + 1),
                ((List.finRange n).map fun j => x (phpVarIdx (n + 1) n i j)).sum =
                ∑ j : Fin n, x (phpVarIdx (n + 1) n i j) := fun i =>
              list_map_finRange_sum_eq n (fun j => x (phpVarIdx (n + 1) n i j))
            simp_rw [hsum_inner]
            exact (Fintype.sum_prod_type
                (fun p : Fin (n + 1) × Fin n => x (phpVarIdx (n + 1) n p.1 p.2))).symm.trans
              (Fintype.sum_equiv e (fun p => x (phpVarIdx (n + 1) n p.1 p.2)) x (fun _ => rfl))
          exact hrow_perm
        rw [hsum_rows]
        ring
      have hcol_sum := fphpColMults_sum_eval n ι x
      have hbool_sum : ((List.finRange ((n + 1) * n)).map fun v : Fin ((n + 1) * n) =>
          ((fphpColMultROABP n ⟨v.val % n, Nat.mod_lt _ hn⟩).scale (invFactRat (n + 1))).evalHom ι x *
            (x v ^ 2 - x v)).sum =
          ((List.finRange n).map fun k =>
            ι cN * (fphpColMultROABP n k).evalHom ι x *
              ((List.finRange (n + 1)).map fun i =>
                x (phpVarIdx (n + 1) n i k) ^ 2 - x (phpVarIdx (n + 1) n i k)).sum).sum := by
        rw [list_map_finRange_sum_eq ((n + 1) * n)]
        let e : Fin n × Fin (n + 1) ≃ Fin ((n + 1) * n) :=
          { toFun := fun p => phpVarIdx (n + 1) n p.2 p.1
            invFun := fun v => ⟨⟨v.val % n, Nat.mod_lt _ hn⟩,
              ⟨v.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (n + 1) n ▸ v.isLt)⟩⟩
            left_inv := fun p => by
              ext
              · simp only [phpVarIdx]
                rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
              · simp only [phpVarIdx]
                rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.1.isLt, Nat.add_zero]
            right_inv := fun v => by
              apply Fin.ext
              simp only [phpVarIdx]
              rw [Nat.mul_comm _ n]
              exact Nat.div_add_mod v.val n }
        rw [← Fintype.sum_equiv e (fun p =>
          ((fphpColMultROABP n ⟨(phpVarIdx (n + 1) n p.2 p.1).val % n,
              Nat.mod_lt _ hn⟩).scale cN).evalHom ι x *
            (x (phpVarIdx (n + 1) n p.2 p.1) ^ 2 - x (phpVarIdx (n + 1) n p.2 p.1)))
          (fun v =>
            ((fphpColMultROABP n ⟨v.val % n, Nat.mod_lt _ hn⟩).scale cN).evalHom ι x *
              (x v ^ 2 - x v))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        rw [list_map_finRange_sum_eq n]
        apply Finset.sum_congr rfl
        intro k _
        have hk_mod : ∀ i : Fin (n + 1),
            (⟨(phpVarIdx (n + 1) n i k).val % n, Nat.mod_lt _ hn⟩ : Fin n) = k := fun i => by
          apply Fin.ext
          simp only [phpVarIdx]
          rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        have hmul_s : ∀ (ys : List (Fin (n + 1))) (c : S) (g : Fin (n + 1) → S),
            c * (ys.map g).sum = (ys.map fun y => c * g y).sum := by
          intro ys c g; induction ys with | nil => simp | cons y ys ihy => simp [mul_add, ihy]
        rw [hmul_s, list_map_finRange_sum_eq (n + 1)]
        apply Finset.sum_congr rfl
        intro i _
        rw [hk_mod i, ROABP.evalHom_scale]
      have hcol_eval : ∀ k : Fin n,
          (fphpColMultROABP n k).evalHom ι x =
            holeQuotRec k.val (colPrefixSum x k.val (Nat.le_of_lt k.isLt)) (colSum x k) *
              suffixProd (k.val + 1) n x (le_refl n) := fun k => by
        unfold fphpColMultROABP
        have hmul := ROABP.evalHom_mul
          (bivarColPrefixROABP n k (holeQuotCoeffs k.val)) (colSuffixROABP n k) rfl ι x
        erw [hmul]
        rw [evalHom_bivarColPrefixROABP n k (holeQuotCoeffs k.val)
            (le_trans (holeQuotCoeffs_bounds k.val).1 (by have := k.isLt; omega))
            (fun r hr => le_trans ((holeQuotCoeffs_bounds k.val).2 r hr) (by have := k.isLt; omega)),
          evalBivarPoly_holeQuotCoeffs, evalHom_colSuffixROABP]
      rw [hfunc0, add_zero, hpig_sum, hcol_sum, hbool_sum]
      have hcombine : ((List.finRange n).map fun k =>
            2 * ι cN * (fphpColMultROABP n k).evalHom ι x *
              ((List.finRange (n + 1)).flatMap fun i₁ =>
                ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
                  x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)).sum).sum +
          ((List.finRange n).map fun k =>
            ι cN * (fphpColMultROABP n k).evalHom ι x *
              ((List.finRange (n + 1)).map fun i =>
                x (phpVarIdx (n + 1) n i k) ^ 2 - x (phpVarIdx (n + 1) n i k)).sum).sum =
          ι cN * fallingPoly totS (n + 1) := by
        have hadd_map : ∀ (ks : List (Fin n)) (f g : Fin n → S),
            (ks.map f).sum + (ks.map g).sum = (ks.map fun k => f k + g k).sum := by
          intro ks f g
          induction ks with
          | nil => simp
          | cons k ks ihk =>
              simp only [List.map_cons, List.sum_cons]
              rw [← ihk]
              ring
        rw [hadd_map]
        have hterm_eq : ((List.finRange n).map fun k =>
            2 * ι cN * (fphpColMultROABP n k).evalHom ι x *
              ((List.finRange (n + 1)).flatMap fun i₁ =>
                ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
                  x (phpVarIdx (n + 1) n i₁ k) * x (phpVarIdx (n + 1) n i₂ k)).sum +
            ι cN * (fphpColMultROABP n k).evalHom ι x *
              ((List.finRange (n + 1)).map fun i =>
                x (phpVarIdx (n + 1) n i k) ^ 2 - x (phpVarIdx (n + 1) n i k)).sum) =
            ((List.finRange n).map fun k =>
              ι cN * ((holeQuotRec k.val (colPrefixSum x k.val (Nat.le_of_lt k.isLt)) (colSum x k) *
                suffixProd (k.val + 1) n x (le_refl n)) * (colSum x k ^ 2 - colSum x k))) := by
          apply List.map_congr_left
          intro k _
          rw [hcol_eval k, colSum_sq_sub n k x]
          ring
        have hmul_s : ∀ (ks : List (Fin n)) (c : S) (g : Fin n → S),
            (ks.map fun k => c * g k).sum = c * (ks.map g).sum := by
          intro ks c g; induction ks with | nil => simp | cons k ks ihk => simp [mul_add, ihk]
        rw [hterm_eq, hmul_s, col_telescoping_identity, colPrefixSum_n_eq_totalSum]
      rw [add_assoc, hcombine]
      have hpig_id := mul_pigeonDivPoly ((n + 1 : Nat) : S) totS (n + 1)
      have hfact_eq : fallingPoly ((n + 1 : Nat) : S) (n + 1) = (((n + 1).factorial : Nat) : S) := by
        clear hpig_id hcombine hbool_sum hcol_sum hpig_sum
        have hfac : ∀ k : Nat, k ≤ n + 1 →
            fallingPoly ((n + 1 : Nat) : S) k * (((n + 1 - k).factorial : Nat) : S) =
              (((n + 1).factorial : Nat) : S) := by
          intro k
          induction k with
          | zero => intro _; simp [fallingPoly]
          | succ k ih =>
              intro hk
              rw [fallingPoly]
              have hstep : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
              have ih' := ih (by omega)
              rw [hstep, Nat.factorial_succ, Nat.cast_mul] at ih'
              have hc : ((n + 1 : Nat) : S) - (k : S) = (((n + 1 - (k + 1) : Nat) : S) + 1) := by
                have hNat : (n + 1 : Nat) = (n + 1 - (k + 1)) + 1 + k := by omega
                conv_lhs => rw [hNat]
                push_cast
                ring
              have hc2 : (((n + 1 - (k + 1) + 1 : Nat) : S)) =
                  (((n + 1 - (k + 1) : Nat) : S) + 1) := by
                push_cast
                rfl
              calc fallingPoly ((n + 1 : Nat) : S) k * (((n + 1 : Nat) : S) - (k : S)) *
                    (((n + 1 - (k + 1)).factorial : Nat) : S)
                  = fallingPoly ((n + 1 : Nat) : S) k *
                      ((((n + 1 - (k + 1) + 1 : Nat) : S)) *
                        (((n + 1 - (k + 1)).factorial : Nat) : S)) := by
                    rw [hc, hc2]; ring
                _ = (((n + 1).factorial : Nat) : S) := ih'
        have hres := hfac (n + 1) (le_refl _)
        simpa using hres
      calc ι cN * (((n + 1 : Nat) : S) - totS) * Gval + ι cN * fallingPoly totS (n + 1)
          = ι cN * ((((n + 1 : Nat) : S) - totS) * Gval + fallingPoly totS (n + 1)) := by ring
        _ = ι cN * fallingPoly ((n + 1 : Nat) : S) (n + 1) := by rw [hpig_id]; ring
        _ = ι cN * (((n + 1).factorial : Nat) : S) := by rw [hfact_eq]
        _ = ι (cN * ((n + 1).factorial : ℚ)) := by rw [map_mul, map_natCast]
        _ = 1 := by
            have h1 := invFactRat_mul_factorial (n + 1)
            dsimp only [cN]
            rw [h1, map_one] }

/-- **Polynomial-Size Fixed-Order `ROABP-IPS_LIN` Refutation of `FPHP_n^{n+1}` (`ℚ`):**
For every `n : Nat`, `fphpAxioms ℚ (n + 1) n` has an explicit fixed-order (`colMajorOrder`)
`ROABP-IPS_LIN` refutation of total size `≤ 40 * (n + 2) ^ 12`. -/
def fphp_fixedOrder_roabp_ips_lin_poly_ub (n : Nat) :
    { π : FixedOrderROABPIPSProof ℚ (fphpAxioms ℚ (n + 1) n) // π.size ≤ 40 * (n + 2) ^ 12 } :=
  if hn : 0 < n then
    ⟨fphpFixedOrderProofPos n hn, by
      let allM := fphpPigeonMults n ++ fphpColMults n ++ fphpFuncMults n
      have hlen := fphpAllMults_length n
      have hlist_sum : ∀ {α : Type} (xs : List α) (f : α → Nat) (B : Nat),
          (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B := by
        intro α xs f B hB
        induction xs with
        | nil => simp
        | cons a xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hB a List.mem_cons_self
            have := ih (fun y hy => hB y (List.mem_cons_of_mem a hy))
            omega
      have hpig_sz : (((polyOfSumROABP (colMajorOrder (n + 1) n) n
          (pigeonDivCoeffs ((n + 1 : Nat) : ℚ) (n + 1))).scale (invFactRat (n + 1))).size) ≤
          16 * (n + 2) ^ 9 := by
        unfold ROABP.scale ROABP.size
        have hm := polyOfSumROABP_maxLayerLen (colMajorOrder (n + 1) n) n
          (pigeonDivCoeffs ((n + 1 : Nat) : ℚ) (n + 1))
        let maxL := (polyOfSumROABP (colMajorOrder (n + 1) n) n
          (pigeonDivCoeffs ((n + 1 : Nat) : ℚ) (n + 1))).maxLayerLen
        have hm' : maxL + 1 ≤ n + 2 := by
          dsimp only [maxL]
          omega
        have hN : (n + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
        have hW : n + 1 ≤ n + 2 := by omega
        have h1 : (n + 1) * (n + 1) * (maxL + 1) ≤ (n + 2) ^ 3 := by
          calc _ ≤ (n + 2) * (n + 2) * (n + 2) := Nat.mul_le_mul (Nat.mul_le_mul hW hW) hm'
            _ = (n + 2) ^ 3 := by ring
        change (n + 1) * n * ((n + 1) * (n + 1) * (maxL + 1)) + (n + 1) + 1 ≤ 16 * (n + 2) ^ 9
        have h2 : (n + 1) * n * ((n + 1) * (n + 1) * (maxL + 1)) ≤ (n + 2) ^ 5 := by
          calc _ ≤ (n + 2) ^ 2 * (n + 2) ^ 3 := Nat.mul_le_mul hN h1
            _ = (n + 2) ^ 5 := by ring
        have hp5 : (n + 2) ^ 5 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hcol_sz : ∀ k : Fin n,
          ((fphpColMultROABP n k).scale (2 * invFactRat (n + 1))).size ≤ 16 * (n + 2) ^ 9 :=
        fun k => by
          have h := fphpColMultROABP_size_le n k
          unfold ROABP.scale ROABP.size at h ⊢
          exact h
      have hfunc_sz : (ROABP.const ℚ (colMajorOrder (n + 1) n) 0).size ≤ 16 * (n + 2) ^ 9 := by
        unfold ROABP.const ROABP.size ROABP.maxLayerLen
        have h1 : ((List.finRange ((n + 1) * n)).map fun _ : Fin ((n + 1) * n) =>
            ([1] : MatPoly ℚ 1).length).foldr max 0 ≤ 1 := by
          induction (List.finRange ((n + 1) * n)) with
          | nil => simp
          | cons _ _ ih =>
              simp only [List.map_cons, List.foldr_cons, List.length_singleton]
              exact max_le (le_refl 1) ih
        have hN : (n + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
        have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith [h1, hN, h2, Nat.one_le_pow 9 (n + 2) (by omega)]
      have hall_mem : ∀ e ∈ allM, e.2.1.size ≤ 16 * (n + 2) ^ 9 := by
        intro e he
        rcases List.mem_append.mp he with h1 | hf
        · rcases List.mem_append.mp h1 with hp | hc
          · unfold fphpPigeonMults at hp
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
            exact hpig_sz
          · unfold fphpColMults at hc
            obtain ⟨i₁, _, hc1⟩ := List.mem_flatMap.mp hc
            obtain ⟨i₂, _, hc2⟩ := List.mem_flatMap.mp hc1
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc2
            exact hcol_sz k
        · unfold fphpFuncMults at hf
          obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hf
          obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf2
          exact hfunc_sz
      have hax_len : allM.length ≤ 2 * (n + 2) ^ 3 := by
        have hp_l : (fphpPigeonMults n).length = n + 1 := by simp [fphpPigeonMults]
        have hc_l : (fphpColMults n).length ≤ (n + 1) * ((n + 1) * n) := by
          unfold fphpColMults
          have hb := flatMap_filter_length_le_mul (List.finRange (n + 1))
            (fun i₁ => ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap
              fun _ => (List.finRange n).map fun k =>
                (⟨_, ⟨(fphpColMultROABP n k).scale (2 * invFactRat (n + 1)), rfl⟩⟩ :
                  fphpFixedOrderMultEntry n))
            ((n + 1) * n)
            (fun i₁ _ => by
              have hb2 := flatMap_filter_length_le_mul
                ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val))
                (fun _ => (List.finRange n).map fun k =>
                  (⟨_, ⟨(fphpColMultROABP n k).scale (2 * invFactRat (n + 1)), rfl⟩⟩ :
                    fphpFixedOrderMultEntry n))
                n (fun _ _ => by simp)
              exact le_trans hb2 (Nat.mul_le_mul_right n
                (le_trans (List.length_filter_le _ _) (by simp))))
          simpa [Function.comp_def] using hb
        have hf_l : (fphpFuncMults n).length ≤ (n + 1) * (n * n) := by
          unfold fphpFuncMults
          have hb := flatMap_filter_length_le_mul (List.finRange (n + 1))
            (fun _ => (List.finRange n).flatMap fun j₁ =>
              ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
                (⟨1, ⟨ROABP.const ℚ (colMajorOrder (n + 1) n) 0, rfl⟩⟩ :
                  fphpFixedOrderMultEntry n))
            (n * n)
            (fun _ _ => by
              have hb2 := flatMap_filter_length_le_mul (List.finRange n)
                (fun j₁ => ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
                  (⟨1, ⟨ROABP.const ℚ (colMajorOrder (n + 1) n) 0, rfl⟩⟩ :
                    fphpFixedOrderMultEntry n))
                n (fun _ _ => by
                  simp only [List.length_map]
                  exact le_trans (List.length_filter_le _ _) (by simp))
              simpa [Function.comp_def] using hb2)
          simpa [Function.comp_def] using hb
        have hcub : (n + 1) + (n + 1) * ((n + 1) * n) + (n + 1) * (n * n) ≤ 2 * (n + 2) ^ 3 := by
          nlinarith
        simp only [allM, List.length_append]
        omega
      have hax_sum : ((List.finRange (fphpAxioms ℚ (n + 1) n).length).map fun j =>
          ((fphpFixedOrderProofPos n hn).axMults j).size).sum ≤ 32 * (n + 2) ^ 12 := by
        have hmap_eq : ((List.finRange (fphpAxioms ℚ (n + 1) n).length).map fun j =>
            ((fphpFixedOrderProofPos n hn).axMults j).size) = allM.map fun e => e.2.1.size := by
          have haux : ∀ (m : Nat) (hm : m = allM.length)
              (f : Fin m → Nat) (hf : ∀ j : Fin m, f j = (allM[j.val]'(by omega)).2.1.size),
              (List.finRange m).map f = allM.map fun e => e.2.1.size := by
            intro m hm f hf
            apply List.ext_getElem (by simp [hm])
            intro i hi1 hi2
            have hi : i < m := by simpa using hi1
            let xs := (List.finRange m).map f
            let ys := allM.map fun e => e.2.1.size
            have h1 : xs[i]'hi1 = f ⟨i, hi⟩ := by simp [xs]
            have h2 : ys[i]'hi2 = (allM[i]'(by omega)).2.1.size := by simp [ys]
            change xs[i]'hi1 = ys[i]'hi2
            rw [h1, h2, hf ⟨i, hi⟩]
          exact haux _ hlen.symm _ (fun j => rfl)
        rw [hmap_eq]
        calc (allM.map fun e => e.2.1.size).sum
            ≤ allM.length * (16 * (n + 2) ^ 9) := hlist_sum allM _ _ hall_mem
          _ ≤ (2 * (n + 2) ^ 3) * (16 * (n + 2) ^ 9) := Nat.mul_le_mul_right _ hax_len
          _ = 32 * (n + 2) ^ 12 := by ring
      have hbool_sum : ((List.finRange ((n + 1) * n)).map fun v =>
          ((fphpFixedOrderProofPos n hn).boolMults v).size).sum ≤ 16 * (n + 2) ^ 11 := by
        have hmem : ∀ v ∈ List.finRange ((n + 1) * n),
            ((fphpFixedOrderProofPos n hn).boolMults v).size ≤ 16 * (n + 2) ^ 9 := fun v _ => by
          change ((fphpColMultROABP n ⟨v.val % n, Nat.mod_lt _ hn⟩).scale (invFactRat (n + 1))).size ≤ _
          have h := fphpColMultROABP_size_le n ⟨v.val % n, Nat.mod_lt _ hn⟩
          unfold ROABP.scale ROABP.size at h ⊢
          exact h
        have hle := hlist_sum (List.finRange ((n + 1) * n))
          (fun v => ((fphpFixedOrderProofPos n hn).boolMults v).size) (16 * (n + 2) ^ 9) hmem
        have hN : (List.finRange ((n + 1) * n)).length ≤ (n + 2) ^ 2 := by
          simp; nlinarith
        calc _ ≤ (n + 2) ^ 2 * (16 * (n + 2) ^ 9) := le_trans hle (Nat.mul_le_mul_right _ hN)
          _ = 16 * (n + 2) ^ 11 := by ring
      have htail : (fphpAxioms ℚ (n + 1) n).length + (n + 1) * n + 1 ≤ 4 * (n + 2) ^ 3 := by
        rw [← hlen]
        have hp12 : (n + 1) * n + 1 ≤ 2 * (n + 2) ^ 3 := by
          have : (n + 1) * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
          have : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        linarith [hax_len, hp12]
      have hp11 : 16 * (n + 2) ^ 11 + 4 * (n + 2) ^ 3 ≤ 8 * (n + 2) ^ 12 := by
        have h1 : 3 * (n + 2) ^ 11 ≤ (n + 2) ^ 12 := by
          have : (n + 2) ^ 12 = (n + 2) * (n + 2) ^ 11 := by ring
          nlinarith [Nat.one_le_pow 11 (n + 2) (by omega)]
        have h2 : (n + 2) ^ 3 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      dsimp only [FixedOrderROABPIPSProof.size]
      linarith [hax_sum, hbool_sum, htail, hp11]⟩
  else
    have hn0 : n = 0 := by omega
    ⟨hn0 ▸ fphpFixedOrderProofZero, by
      subst hn0
      dsimp only [FixedOrderROABPIPSProof.size, fphpFixedOrderProofZero]
      simp [fphpAxioms, fphpPigeonBlock, fphpColBlock, fphpFuncBlock,
        ROABP.const, ROABP.size, ROABP.maxLayerLen]⟩

/-! ### Size-Transparent Linear `FPHP` Presentation & `NS`/`PC` Lower-Bound Transport -/

private def emitVarSumAux {R : Type} [CommRing R] {N : Nat} :
    AlgBuilder R N → Nat → List (Fin N) → AlgBuilder R N × Nat
  | b, wAcc, [] => (b, wAcc)
  | b, wAcc, v :: vs =>
      let r1 := b.emitVar v
      let r2 := r1.1.emitAdd wAcc r1.2
      emitVarSumAux r2.1 r2.2 vs

private theorem emitVarSumAux_spec {R : Type} [CommRing R] {N : Nat} :
    ∀ (vs : List (Fin N)) (b : AlgBuilder R N) (wAcc : Nat),
      wAcc < b.gates.length →
      let res := emitVarSumAux b wAcc vs
      res.1.gates.length = b.gates.length + 2 * vs.length ∧
      res.2 < res.1.gates.length ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        res.1.evalWire ι x res.2 = b.evalWire ι x wAcc + (vs.map x).sum
  | [], b, wAcc, hw => by
      simp [emitVarSumAux, hw]
  | v :: vs, b, wAcc, hw => by
      let r1 := b.emitVar v
      let r2 := r1.1.emitAdd wAcc r1.2
      have h1 := b.emitVar_spec v (RingHom.id R) (fun _ => 0)
      have h2 := r1.1.emitAdd_spec wAcc r1.2 (RingHom.id R) (fun _ => 0)
      have ih := emitVarSumAux_spec vs r2.1 r2.2 h2.2.2.1
      have hp12 : b.IsPrefix r2.1 := h1.1.trans h2.1
      refine ⟨?_, ih.2.1, fun {S} _ ι x => ?_⟩
      · change (emitVarSumAux r2.1 r2.2 vs).1.gates.length = b.gates.length + 2 * (vs.length + 1)
        rw [ih.1, h2.2.1, h1.2.1]
        omega
      · have ih_ev := ih.2.2 ι x
        have h1s := b.emitVar_spec v ι x
        have h2s := r1.1.emitAdd_spec wAcc r1.2 ι x
        change (emitVarSumAux r2.1 r2.2 vs).1.evalWire ι x (emitVarSumAux r2.1 r2.2 vs).2 =
          b.evalWire ι x wAcc + (x v + (vs.map x).sum)
        rw [ih_ev, h2s.2.2.2.1, h1s.2.2.2.1, h1.1.evalWire_eq hw]
        ring

/-- Transparent linear pigeonhole circuit `1 - ∑_{j < n} x_{i, j}` with explicit gate-count
bound `numGates ≤ 2 * n + 9` and identical `evalHom` to `fphpPigeonCircuit`. -/
def linFphpPigeonCircuit (R : Type) [CommRing R] (m n : Nat) (i : Fin m) : AlgCircuit R (m * n) :=
  let r0 := (AlgBuilder.init R (m * n)).emitConst 0
  let rSum := emitVarSumAux r0.1 r0.2 ((List.finRange n).map fun j => phpVarIdx m n i j)
  let rNegOne := rSum.1.emitConst (-1)
  let rNeg := rNegOne.1.emitMul rNegOne.2 rSum.2
  let rOne := rNeg.1.emitConst 1
  let rOut := rOne.1.emitAdd rOne.2 rNeg.2
  rOut.1.toCircuit rOut.2

/-- Identical `evalHom` between `linFphpPigeonCircuit` and `fphpPigeonCircuit`. -/
theorem evalHom_linFphpPigeonCircuit {R S : Type} [CommRing R] [CommRing S] (m n : Nat)
    (i : Fin m) (ι : R →+* S) (x : Fin (m * n) → S) :
    (linFphpPigeonCircuit R m n i).evalHom ι x =
      (fphpPigeonCircuit R m n i).evalHom ι x := by
  let b₀ := AlgBuilder.init R (m * n)
  let r0 := b₀.emitConst 0
  let vs := (List.finRange n).map fun j => phpVarIdx m n i j
  let rSum := emitVarSumAux r0.1 r0.2 vs
  let rNegOne := rSum.1.emitConst (-1)
  let rNeg := rNegOne.1.emitMul rNegOne.2 rSum.2
  let rOne := rNeg.1.emitConst 1
  let rOut := rOne.1.emitAdd rOne.2 rNeg.2
  have s0 := b₀.emitConst_spec 0 ι x
  have sSum := emitVarSumAux_spec vs r0.1 r0.2 s0.2.2.1
  have sNegOne := rSum.1.emitConst_spec (-1) ι x
  have sNeg := rNegOne.1.emitMul_spec rNegOne.2 rSum.2 ι x
  have sOne := rNeg.1.emitConst_spec 1 ι x
  have sOut := rOne.1.emitAdd_spec rOne.2 rNeg.2 ι x
  have hcircuit : (rOut.1.toCircuit rOut.2).evalHom ι x = rOut.1.evalWire ι x rOut.2 :=
    rOut.1.evalHom_toCircuit rOut.2 ι x
  change (rOut.1.toCircuit rOut.2).evalHom ι x = _
  rw [hcircuit, sOut.2.2.2.1, sOne.2.2.2.1, sOne.1.evalWire_eq sNeg.2.2.1, sNeg.2.2.2.1,
    sNegOne.2.2.2.1, sNegOne.1.evalWire_eq sSum.2.1, sSum.2.2 ι x, s0.2.2.2.1,
    map_zero, map_one, map_neg, map_one, zero_add, evalHom_fphpPigeonCircuit]
  dsimp only [vs]
  rw [List.map_map]
  change 1 + (-1 : S) * ((List.finRange n).map fun j => x (phpVarIdx m n i j)).sum = _
  ring

/-- Gate-count bound `(linFphpPigeonCircuit R m n i).size ≤ 2 * n + 9`. -/
theorem linFphpPigeonCircuit_size_le (R : Type) [CommRing R] (m n : Nat) (i : Fin m) :
    (linFphpPigeonCircuit R m n i).size ≤ 2 * n + 9 := by
  let b₀ := AlgBuilder.init R (m * n)
  let r0 := b₀.emitConst 0
  let vs := (List.finRange n).map fun j => phpVarIdx m n i j
  let rSum := emitVarSumAux r0.1 r0.2 vs
  let rNegOne := rSum.1.emitConst (-1)
  let rNeg := rNegOne.1.emitMul rNegOne.2 rSum.2
  let rOne := rNeg.1.emitConst 1
  let rOut := rOne.1.emitAdd rOne.2 rNeg.2
  have s0 := b₀.emitConst_spec 0 (RingHom.id R) (fun _ => 0)
  have sSum := emitVarSumAux_spec vs r0.1 r0.2 s0.2.2.1
  have sNegOne := rSum.1.emitConst_spec (-1) (RingHom.id R) (fun _ => 0)
  have sNeg := rNegOne.1.emitMul_spec rNegOne.2 rSum.2 (RingHom.id R) (fun _ => 0)
  have sOne := rNeg.1.emitConst_spec 1 (RingHom.id R) (fun _ => 0)
  have sOut := rOne.1.emitAdd_spec rOne.2 rNeg.2 (RingHom.id R) (fun _ => 0)
  have hb0 : b₀.gates.length = 3 := (AlgBuilder.init_seeded R (m * n)).2
  have hvs : vs.length = n := by simp [vs]
  change rOut.1.gates.length + 1 ≤ 2 * n + 9
  rw [sOut.2.1, sOne.2.1, sNeg.2.1, sNegOne.2.1, sSum.1, s0.2.1, hb0, hvs]
  omega

/-- Size-transparent linear `FPHP` axiom list matching `fphpAxioms R m n` extensionally. -/
def linFphpAxioms (R : Type) [CommRing R] (m n : Nat) : List (AlgCircuit R (m * n)) :=
  (List.finRange m).map (linFphpPigeonCircuit R m n) ++ fphpColBlock R m n ++ fphpFuncBlock R m n

/-- Exact polynomial size bound on `(linFphpAxioms R (n + 1) n).map AlgCircuit.size |>.sum`. -/
theorem linFphpAxioms_size_sum_le (R : Type) [CommRing R] (n : Nat) :
    ((linFphpAxioms R (n + 1) n).map AlgCircuit.size).sum ≤ 10 * (n + 2) ^ 3 := by
  have hlist_sum : ∀ {α : Type} (xs : List α) (f : α → Nat) (B : Nat),
      (∀ a ∈ xs, f a ≤ B) → (xs.map f).sum ≤ xs.length * B := by
    intro α xs f B hB
    induction xs with
    | nil => simp
    | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hB a List.mem_cons_self
        have := ih (fun y hy => hB y (List.mem_cons_of_mem a hy))
        omega
  have hpig : (((List.finRange (n + 1)).map (linFphpPigeonCircuit R (n + 1) n)).map
      AlgCircuit.size).sum ≤ (n + 1) * (2 * n + 9) := by
    rw [List.map_map]
    have hb := hlist_sum (List.finRange (n + 1))
      (fun i => (linFphpPigeonCircuit R (n + 1) n i).size) (2 * n + 9)
      (fun i _ => linFphpPigeonCircuit_size_le R (n + 1) n i)
    simpa [Function.comp_def] using hb
  have hcol : ((fphpColBlock R (n + 1) n).map AlgCircuit.size).sum ≤
      (n + 1) * ((n + 1) * n) * 4 := by
    have hmem : ∀ c ∈ fphpColBlock R (n + 1) n, c.size ≤ 4 := fun c hc => by
      unfold fphpColBlock at hc
      obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hc
      obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      have : (fphpColCircuit R (n + 1) n i₁ i₂ j).size = 4 := rfl
      omega
    have hlen : (fphpColBlock R (n + 1) n).length ≤ (n + 1) * ((n + 1) * n) := by
      unfold fphpColBlock
      have hb := flatMap_filter_length_le_mul (List.finRange (n + 1))
        (fun i₁ => ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap
          fun i₂ => (List.finRange n).map fun j => fphpColCircuit R (n + 1) n i₁ i₂ j)
        ((n + 1) * n)
        (fun i₁ _ => by
          have hb2 := flatMap_filter_length_le_mul
            ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val))
            (fun i₂ => (List.finRange n).map fun j => fphpColCircuit R (n + 1) n i₁ i₂ j)
            n (fun _ _ => by simp)
          exact le_trans hb2 (Nat.mul_le_mul_right n
            (le_trans (List.length_filter_le _ _) (by simp))))
      simpa using hb
    exact le_trans (hlist_sum _ _ 4 hmem) (Nat.mul_le_mul_right 4 hlen)
  have hfunc : ((fphpFuncBlock R (n + 1) n).map AlgCircuit.size).sum ≤
      (n + 1) * (n * n) * 4 := by
    have hmem : ∀ c ∈ fphpFuncBlock R (n + 1) n, c.size ≤ 4 := fun c hc => by
      unfold fphpFuncBlock at hc
      obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc
      obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp h2
      have : (fphpFuncCircuit R (n + 1) n i j₁ j₂).size = 4 := rfl
      omega
    have hlen : (fphpFuncBlock R (n + 1) n).length ≤ (n + 1) * (n * n) := by
      unfold fphpFuncBlock
      have hb := flatMap_filter_length_le_mul (List.finRange (n + 1))
        (fun i => (List.finRange n).flatMap fun j₁ =>
          ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map
            fun j₂ => fphpFuncCircuit R (n + 1) n i j₁ j₂)
        (n * n)
        (fun i _ => by
          have hb2 := flatMap_filter_length_le_mul (List.finRange n)
            (fun j₁ => ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map
              fun j₂ => fphpFuncCircuit R (n + 1) n i j₁ j₂)
            n
            (fun _ _ => by
              simp only [List.length_map]
              exact le_trans (List.length_filter_le _ _) (by simp))
          simpa [Function.comp_def] using hb2)
      simpa [Function.comp_def] using hb
    exact le_trans (hlist_sum _ _ 4 hmem) (Nat.mul_le_mul_right 4 hlen)
  simp only [linFphpAxioms, List.map_append, List.sum_append]
  have hpoly : (n + 1) * (2 * n + 9) + (n + 1) * ((n + 1) * n) * 4 + (n + 1) * (n * n) * 4 ≤
      10 * (n + 2) ^ 3 := by
    nlinarith
  omega

/-- Length and circuit-evaluation equivalence between `linFphpAxioms` and `fphpAxioms`. -/
theorem linFphpAxioms_equiv {R : Type} [CommRing R] (m n : Nat) :
    (linFphpAxioms R m n).length = (fphpAxioms R m n).length ∧
    ∀ j : Fin (linFphpAxioms R m n).length,
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (m * n) → S),
        ((linFphpAxioms R m n).get j).evalHom ι x =
          ((fphpAxioms R m n).get ⟨j.val, by
            simpa [linFphpAxioms, fphpAxioms, fphpPigeonBlock] using j.isLt⟩).evalHom ι x := by
  have hlen : (linFphpAxioms R m n).length = (fphpAxioms R m n).length := by
    simp [linFphpAxioms, fphpAxioms, fphpPigeonBlock]
  refine ⟨hlen, fun j {S} _ ι x => ?_⟩
  let laxs := linFphpAxioms R m n
  let faxs := fphpAxioms R m n
  by_cases hj : j.val < m
  · have ha : laxs.get j = linFphpPigeonCircuit R m n ⟨j.val, hj⟩ := by
      rw [List.get_eq_getElem]
      simp only [laxs, linFphpAxioms]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hj])]
      simp
    have hb : faxs.get ⟨j.val, by rw [← hlen]; exact j.isLt⟩ =
        fphpPigeonCircuit R m n ⟨j.val, hj⟩ := by
      rw [List.get_eq_getElem]
      simp only [faxs, fphpAxioms]
      rw [List.getElem_append_left (by simp [fphpPigeonBlock]; omega),
        List.getElem_append_left (by simp [fphpPigeonBlock, hj])]
      simp [fphpPigeonBlock]
    change (laxs.get j).evalHom ι x = (faxs.get ⟨j.val, by rw [← hlen]; exact j.isLt⟩).evalHom ι x
    rw [ha, hb]
    exact evalHom_linFphpPigeonCircuit m n ⟨j.val, hj⟩ ι x
  · have hge1 : m ≤ j.val := by omega
    have hrest_eq : laxs.drop m = faxs.drop m := by
      simp only [laxs, faxs, linFphpAxioms, fphpAxioms, List.append_assoc]
      rw [List.drop_append_of_le_length (by simp),
        List.drop_append_of_le_length (by simp [fphpPigeonBlock])]
      rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp [fphpPigeonBlock])]
    let laxsDrop := laxs.drop m
    let faxsDrop := faxs.drop m
    have hdrop1 : laxs.get j = laxsDrop[j.val - m]'(by simp [laxsDrop, laxs]; omega) := by
      simp only [List.get_eq_getElem, laxsDrop, List.getElem_drop, Nat.add_sub_cancel' hge1]
    have hdrop2 : faxs.get ⟨j.val, by rw [← hlen]; exact j.isLt⟩ =
        faxsDrop[j.val - m]'(by simp [faxsDrop, faxs, ← hlen]; omega) := by
      simp only [List.get_eq_getElem, faxsDrop, List.getElem_drop, Nat.add_sub_cancel' hge1]
    change (laxs.get j).evalHom ι x = (faxs.get ⟨j.val, by rw [← hlen]; exact j.isLt⟩).evalHom ι x
    rw [hdrop1, hdrop2]
    congr 1
    simp only [laxsDrop, faxsDrop, hrest_eq]

/-- Polynomial-size fixed-order `ROABP-IPS_LIN` refutation of `linFphpAxioms ℚ (n + 1) n`. -/
def linFphp_fixedOrder_roabp_ips_lin_poly_ub (n : Nat) :
    { π : FixedOrderROABPIPSProof ℚ (linFphpAxioms ℚ (n + 1) n) // π.size ≤ 40 * (n + 2) ^ 12 } :=
  let base := fphp_fixedOrder_roabp_ips_lin_poly_ub n
  have heq := linFphpAxioms_equiv (R := ℚ) (n + 1) n
  let laxs := linFphpAxioms ℚ (n + 1) n
  let faxs := fphpAxioms ℚ (n + 1) n
  ⟨{ order := base.1.order
     axMultWidths := fun j => base.1.axMultWidths ⟨j.val, by rw [← heq.1]; exact j.isLt⟩
     axMults := fun j => base.1.axMults ⟨j.val, by rw [← heq.1]; exact j.isLt⟩
     axOrder := fun j => base.1.axOrder ⟨j.val, by rw [← heq.1]; exact j.isLt⟩
     boolMultWidths := base.1.boolMultWidths
     boolMults := base.1.boolMults
     boolOrder := base.1.boolOrder
     sum_eq_one := fun {S} _ ι x => by
       have hs := base.1.sum_eq_one ι x
       have hax : ((List.finRange laxs.length).map fun j =>
           (base.1.axMults ⟨j.val, by rw [← heq.1]; exact j.isLt⟩).evalHom ι x *
             (laxs[j.val]'j.isLt).evalHom ι x) =
           ((List.finRange faxs.length).map fun j =>
             (base.1.axMults j).evalHom ι x *
               (faxs[j.val]'j.isLt).evalHom ι x) := by
         have hlist : ∀ (m k : Nat) (hmk : m = k) (f : Fin m → S) (g : Fin k → S),
             (∀ (i : Nat) (hm : i < m) (hk : i < k), f ⟨i, hm⟩ = g ⟨i, hk⟩) →
             (List.finRange m).map f = (List.finRange k).map g := by
           intro m k hmk f g hfg
           subst hmk
           congr 1
           funext j
           exact hfg j.val j.isLt j.isLt
         refine hlist laxs.length faxs.length heq.1 _ _ fun i hi1 hi2 => ?_
         have he := heq.2 ⟨i, hi1⟩ ι x
         simp only [List.get_eq_getElem] at he
         exact congrArg ((base.1.axMults ⟨i, hi2⟩).evalHom ι x * ·) he
       rw [hax]
       exact hs },
   by
     have hsz : ((List.finRange laxs.length).map fun j =>
         (base.1.axMults ⟨j.val, by rw [← heq.1]; exact j.isLt⟩).size).sum =
         ((List.finRange faxs.length).map fun j =>
           (base.1.axMults j).size).sum := by
       have hsum : ∀ (m k : Nat) (hmk : m = k) (f : Fin m → Nat) (g : Fin k → Nat),
           (∀ (i : Nat) (hm : i < m) (hk : i < k), f ⟨i, hm⟩ = g ⟨i, hk⟩) →
           ((List.finRange m).map f).sum = ((List.finRange k).map g).sum := by
         intro m k hmk f g hfg
         subst hmk
         congr 1
         congr 1
         funext j
         exact hfg j.val j.isLt j.isLt
       exact hsum laxs.length faxs.length heq.1 _ _ fun _ _ _ => rfl
     dsimp only [FixedOrderROABPIPSProof.size]
     rw [hsz, heq.1]
     exact base.2⟩

/-- Exponential `NS_F` size lower bound (`≥ 2 ^ (n / 8)`) transferred to `linFphpAxioms`. -/
theorem linFphp_ns_exp_lb (F : Type) [Field F] (n : Nat)
    (π : NSProof F (linFphpAxioms F (n + 1) n)) :
    2 ^ (n / 8) ≤ π.size := by
  have heq := linFphpAxioms_equiv (R := F) (n + 1) n
  let laxs := linFphpAxioms F (n + 1) n
  let faxs := fphpAxioms F (n + 1) n
  let π' : NSProof F (fphpAxioms F (n + 1) n) :=
    { axPolys := π.axPolys
      axLen := π.axLen.trans heq.1
      boolPolys := π.boolPolys
      sum_eq_one := fun {S} _ ι x => by
        have hs := π.sum_eq_one ι x
        have hax : ((List.finRange faxs.length).map fun j =>
            (π.axPolys[j.val]'(by rw [π.axLen, heq.1]; exact j.isLt)).evalHom ι x *
              (faxs[j.val]'j.isLt).evalHom ι x) =
            ((List.finRange laxs.length).map fun j =>
              (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom ι x *
                (laxs[j.val]'j.isLt).evalHom ι x) := by
          apply List.ext_getElem (by simp [laxs, faxs, heq.1])
          intro k hk1 _
          simp only [List.getElem_map, List.getElem_finRange]
          have he := heq.2 ⟨k, by rw [heq.1]; simpa [faxs] using hk1⟩ ι x
          simp only [List.get_eq_getElem] at he
          exact congrArg (fun z => _ * z) he.symm
        rw [hax]
        exact hs }
  have hsz : π'.size = π.size := by
    unfold NSProof.size
    simp only [π']
    rw [heq.1]
  exact hsz ▸ ns_fphp_exponential_size_lower_bound F n π'

/-- Exponential `PC_F` monomial/size lower bound (`≥ 2 ^ (n / 8)`) transferred to `linFphpAxioms`. -/
theorem linFphp_pc_exp_lb (F : Type) [Field F] (n : Nat)
    (π : PCProof F (linFphpAxioms F (n + 1) n)) :
    2 ^ (n / 8) ≤ π.monomialCount := by
  have heq := linFphpAxioms_equiv (R := F) (n + 1) n
  let laxs := linFphpAxioms F (n + 1) n
  let faxs := fphpAxioms F (n + 1) n
  have hmv : ∀ (idx : Nat) (h1 : idx < laxs.length) (h2 : idx < faxs.length),
      (laxs[idx]'h1).toMvPoly = (faxs[idx]'h2).toMvPoly := fun idx h1 h2 => by
    unfold AlgCircuit.toMvPoly
    have he := heq.2 ⟨idx, h1⟩ MvPolynomial.C MvPolynomial.X
    simp only [List.get_eq_getElem] at he
    exact he
  have hval_trans : ∀ (prev : List (SparsePoly F ((n + 1) * n))) (ls : List (PCLine F ((n + 1) * n))),
      PCValid (linFphpAxioms F (n + 1) n) prev ls → PCValid (fphpAxioms F (n + 1) n) prev ls := by
    intro prev ls hval
    induction ls generalizing prev with
    | nil => trivial
    | cons l ls ih =>
        refine ⟨?_, ih (prev ++ [l.poly]) hval.2⟩
        have hvl := hval.1
        cases hrule : l.rule with
        | zeroStep => simpa [PCLine.Valid, hrule] using hvl
        | axiomStep idx =>
            simp only [PCLine.Valid, hrule] at hvl ⊢
            obtain ⟨hidx, hp⟩ := hvl
            have hidx' : idx < (fphpAxioms F (n + 1) n).length := heq.1 ▸ hidx
            exact ⟨hidx', hp.trans (hmv idx hidx hidx')⟩
        | boolStep v => simpa [PCLine.Valid, hrule] using hvl
        | linCombStep a b i j => simpa [PCLine.Valid, hrule] using hvl
        | mulVarStep v i => simpa [PCLine.Valid, hrule] using hvl
  let π' : PCProof F (fphpAxioms F (n + 1) n) :=
    { lines := π.lines
      valid := hval_trans [] π.lines π.valid
      nonempty := π.nonempty
      derives_one := π.derives_one }
  exact pc_fphp_exponential_monomial_size_lower_bound F n π'

end FPHPRefutationAndLowerHierarchy

end PNP.FPHPROABPIPSUpperBound
