/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SyntacticMultilinearCalculusCore
import PNP.RazTzameretMultilinearPHPCore
import PNP.RazborovPCPHPLowerBound
import PNP.AC0FregeTseitinSeparations
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Raz–Tzameret (2008) Extension-Free Multilinear `PHP_n` Refutations & Separations

Instantiates the generic `SymOracle` refutation engine (`PNP.RazTzameretMultilinearPHPCore`) via:
1. **Ben-Or / Raz–Tzameret Polynomial-Size Oracle (`benOrSymOracle`):** Vandermonde interpolation
   over any infinite field (`CharZero`, `ℚ`, etc.) yielding `O(n^7)` extension-free `fMC_F` refutations;
2. **Balanced Binary-Tree Oracle (`treeSymOracle`):** `n^{O(log n)}` refutations over every
   nontrivial `[CommRing F]`, strictly separating `fMC_F` above `NS_F` and `PC_F` over every `[Field F]`.
-/

namespace PNP.RazTzameretMultilinearPHPProof

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_phpCNF_le exp_dominates_poly)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.SyntacticMultilinearCalculusCore
open PNP.RazTzameretMultilinearPHPCore

export PNP.RazTzameretMultilinearPHPCore
  (phpPC_to_algCorePC phpPC_to_algCorePC_size_le fmc_p_simulates_polyCalcPHP
   algCorePC_to_phpPC_monomial algCorePC_php_exponential_size_lb algNS_php_exponential_size_lb
   sumForms sumForms_vars_subset sumForms_size_le rowVars rowVars_disjoint
   activeRowVars activeRowVars_disjoint_of_zero SymOracle uSeg uSeg_spec
   uSeg_vars_subset_rowVars uSeg_zero php_refute_from_oracle)

/-! ## Section 4: Polynomial-Size `PHP_n` Refutation Over Infinite Fields (Ben-Or Oracle) -/

-- Guard a row polynomial so its syntactic variables always lie inside `rowVars n i`.
private noncomputable def safeRow {F : Type} [CommRing F] (n : Nat) (i : Fin (n + 1))
    (f : SynMultilinearForm F ((n + 1) * n)) : SynMultilinearForm F ((n + 1) * n) := by
  classical exact if f.vars ⊆ rowVars n i then f else .zero

private theorem safeRow_vars {F : Type} [CommRing F] (n : Nat) (i : Fin (n + 1))
    (f : SynMultilinearForm F ((n + 1) * n)) : (safeRow n i f).vars ⊆ rowVars n i := by
  classical dsimp only [safeRow]; split_ifs with h <;> [exact h; simp]

private theorem safeRow_eq_self {F : Type} [CommRing F] (n : Nat) (i : Fin (n + 1))
    {f : SynMultilinearForm F ((n + 1) * n)} (h : f.vars ⊆ rowVars n i) : safeRow n i f = f := by
  classical dsimp only [safeRow]; simp [h]

private theorem safeRow_size_le {F : Type} [CommRing F] (n : Nat) (i : Fin (n + 1))
    (f : SynMultilinearForm F ((n + 1) * n)) : (safeRow n i f).size ≤ f.size := by
  classical dsimp only [safeRow]; split_ifs
  · exact le_rfl
  · exact le_trans (by simp [SynMultilinearForm.zero, SynMultilinearForm.size_const])
      (SynMultilinearForm.size_pos f)

private theorem safeRow_vars_sub_active {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (i : Fin (n + 1)) :
    (safeRow n i (xs i)).vars ⊆ activeRowVars xs := by
  classical dsimp only [safeRow]; split_ifs with h
  · intro x hx
    dsimp only [activeRowVars]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  · simp

private theorem disjMul_ext_prop {F : Type} [CommRing F] {N : Nat}
    {a₁ a₂ b₁ b₂ : SynMultilinearForm F N} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {h₁ : Disjoint a₁.vars b₁.vars} {h₂ : Disjoint a₂.vars b₂.vars} :
    SynMultilinearForm.disjMul a₁ b₁ h₁ = SynMultilinearForm.disjMul a₂ b₂ h₂ := by
  subst ha hb; rfl

/-- Fold a list of scalar constants via syntactic addition into a single constant formula. -/
private def sumFormsConst {F : Type} [CommRing F] (n : Nat) :
    ∀ cs : List F, SynMLEqProof F (sumForms F (cs.map (@SynMultilinearForm.const F n))) (.const cs.sum)
  | [] => SynMLEqProof.refl .zero
  | c :: cs =>
      (SynMLEqProof.congrAdd (SynMLEqProof.refl (.const c)) (sumFormsConst n cs)).trans
        (SynMLEqProof.constAdd c cs.sum)

private theorem sumFormsConst_size_le {F : Type} [CommRing F] (n : Nat) :
    ∀ cs : List F, (sumFormsConst (F := F) n cs).size ≤ 4 * cs.length + 1
  | [] => by dsimp only [sumFormsConst]; erw [synML_size_refl]; simp
  | c :: cs => by
      have ih := sumFormsConst_size_le (F := F) n cs
      dsimp only [sumFormsConst]; erw [synML_size_trans, synML_size_congrAdd, synML_size_refl]
      have hca : (SynMLEqProof.constAdd (F := F) (n := n) c cs.sum).size = 1 := rfl
      simp only [List.length_cons]; omega

private noncomputable def benOrRoot (F : Type) [Field F] [Infinite F] (n : Nat) : Fin (n + 2) → F :=
  fun j => Infinite.natEmbedding F j.val

private theorem benOrRoot_inj (F : Type) [Field F] [Infinite F] (n : Nat) :
    Function.Injective (benOrRoot F n) :=
  fun _ _ h => Fin.ext ((Infinite.natEmbedding F).injective h)

private noncomputable def benOrCoeff (F : Type) [Field F] [Infinite F] (n : Nat)
    (d j : Fin (n + 2)) : F :=
  (Matrix.vandermonde (benOrRoot F n))⁻¹ d j

private theorem benOr_ortho (F : Type) [Field F] [Infinite F] (n : Nat) (d k : Fin (n + 2)) :
    ∑ j : Fin (n + 2), benOrCoeff F n d j * (benOrRoot F n j) ^ k.val = if d = k then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde (benOrRoot F n)).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr (benOrRoot_inj F n)).isUnit
  have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.vandermonde (benOrRoot F n)) hdet) d) k
  simpa [benOrCoeff, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] using hmul

private theorem benOr_one_add_sum (F : Type) [Field F] [Infinite F] (n : Nat) :
    ∑ j : Fin (n + 2), benOrCoeff F n ⟨n + 1, by omega⟩ j * (1 + benOrRoot F n j) ^ (n + 1) = 1 := by
  have hbin : ∀ j : Fin (n + 2), (1 + benOrRoot F n j) ^ (n + 1) =
      ∑ k : Fin (n + 2), (Nat.choose (n + 1) k.val : F) * (benOrRoot F n j) ^ k.val := by
    intro j; rw [add_comm (1 : F), add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => by simp [one_pow, mul_comm]
  simp_rw [hbin, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ k : Fin (n + 2),
      (∑ j : Fin (n + 2), benOrCoeff F n ⟨n + 1, by omega⟩ j *
        ((Nat.choose (n + 1) k.val : F) * (benOrRoot F n j) ^ k.val)) =
        if k = ⟨n + 1, by omega⟩ then 1 else 0 := by
    intro k
    calc ∑ j : Fin (n + 2), benOrCoeff F n ⟨n + 1, by omega⟩ j *
          ((Nat.choose (n + 1) k.val : F) * (benOrRoot F n j) ^ k.val)
        = (Nat.choose (n + 1) k.val : F) *
            ∑ j : Fin (n + 2), benOrCoeff F n ⟨n + 1, by omega⟩ j * (benOrRoot F n j) ^ k.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (Nat.choose (n + 1) k.val : F) * (if (⟨n + 1, by omega⟩ : Fin (n + 2)) = k then 1 else 0) := by
          rw [benOr_ortho]
      _ = if k = ⟨n + 1, by omega⟩ then 1 else 0 := by
          split_ifs with h1 h2 h2
          · simp [h2]
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · simp
  simp_rw [hterm]; simp

private theorem benOr_mul_root_eq (F : Type) [Field F] [Infinite F] (n : Nat) (d' : Nat) (hd : d' ≤ n) :
    let c := ∑ j : Fin (n + 2), benOrCoeff F n ⟨d' + 1, by omega⟩ j * (benOrRoot F n j) ^ (n + 2)
    ∀ j : Fin (n + 2),
      benOrCoeff F n ⟨d' + 1, by omega⟩ j * benOrRoot F n j =
        benOrCoeff F n ⟨d', by omega⟩ j + c * benOrCoeff F n ⟨n + 1, by omega⟩ j := by
  intro c j
  let w : Fin (n + 2) → F := fun i =>
    benOrCoeff F n ⟨d' + 1, by omega⟩ i * benOrRoot F n i -
      (benOrCoeff F n ⟨d', by omega⟩ i + c * benOrCoeff F n ⟨n + 1, by omega⟩ i)
  have hw0 : ∀ k : Fin (n + 2), ∑ i : Fin (n + 2), w i * (benOrRoot F n i) ^ k.val = 0 := by
    intro k
    have hsplit : ∑ i : Fin (n + 2), w i * (benOrRoot F n i) ^ k.val =
        (∑ i : Fin (n + 2), benOrCoeff F n ⟨d' + 1, by omega⟩ i * (benOrRoot F n i) ^ (k.val + 1)) -
        ((∑ i : Fin (n + 2), benOrCoeff F n ⟨d', by omega⟩ i * (benOrRoot F n i) ^ k.val) +
          c * ∑ i : Fin (n + 2), benOrCoeff F n ⟨n + 1, by omega⟩ i * (benOrRoot F n i) ^ k.val) := by
      simp_rw [w, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, benOr_ortho F n ⟨d', by omega⟩ k, benOr_ortho F n ⟨n + 1, by omega⟩ k]
    by_cases hk : k.val < n + 1
    · have ho1 := benOr_ortho F n ⟨d' + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      have hne : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ k := by
        intro h; have hv : n + 1 = k.val := congrArg Fin.val h; omega
      simp only [hne, ↓reduceIte, mul_zero, add_zero, ho1]
      split_ifs with h1 h2 h2 <;> try simp
      · exfalso; apply h2; ext; have hv : d' + 1 = k.val + 1 := congrArg Fin.val h1; dsimp only; omega
      · exfalso; apply h1; ext; have hv : d' = k.val := congrArg Fin.val h2; dsimp only; omega
    · have hkeq : k = ⟨n + 1, by omega⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.le_of_not_lt hk))
      have hne : (⟨d', by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
        intro h; have hv : d' = n + 1 := congrArg Fin.val h; omega
      rw [hkeq]; simp only [hne, ↓reduceIte, zero_add, mul_one]
      have hsum : (∑ i : Fin (n + 2), benOrCoeff F n ⟨d' + 1, by omega⟩ i *
          (benOrRoot F n i) ^ ((⟨n + 1, by omega⟩ : Fin (n + 2)).val + 1)) = c := rfl
      rw [hsum, sub_self]
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (benOrRoot_inj F n) hw0
  exact sub_eq_zero.mp (congrFun hzero j)

private noncomputable def benOrFactor {F : Type} [CommRing F] (n : Nat) (r : F) (i : Fin (n + 1))
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) : SynMultilinearForm F ((n + 1) * n) :=
  .add .one (.smul r (safeRow n i (xs i)))

private theorem benOrFactor_vars {F : Type} [CommRing F] (n : Nat) (r : F) (i : Fin (n + 1))
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) :
    (benOrFactor n r i xs).vars ⊆ rowVars n i := by
  dsimp only [benOrFactor]; rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_one,
    Finset.empty_union, SynMultilinearForm.vars_smul]; exact safeRow_vars n i (xs i)

private noncomputable def benOrProdAux {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (lo : Nat) :
    (len : Nat) → { f : SynMultilinearForm F ((n + 1) * n) //
      ∀ {x}, x ∈ f.vars → ∃ j : Fin (n + 1), lo ≤ j.val ∧ j.val < lo + len ∧ x ∈ (safeRow n j (xs j)).vars }
  | 0 => ⟨.one, fun hx => by simp at hx⟩
  | len + 1 =>
      if hlo : lo < n + 1 then
        let rest := benOrProdAux n r xs (lo + 1) len
        have hdisj : Disjoint (benOrFactor n r ⟨lo, hlo⟩ xs).vars rest.1.vars := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨j, hj1, _, hjx⟩ := rest.2 hx2
          exact Finset.disjoint_left.mp (rowVars_disjoint (fun heq => by
            have hv : lo = j.val := by simpa using congrArg Fin.val heq
            omega))
            (benOrFactor_vars n r ⟨lo, hlo⟩ xs hx1) (safeRow_vars n j (xs j) hjx)
        ⟨SynMultilinearForm.disjMul (benOrFactor n r ⟨lo, hlo⟩ xs) rest.1 hdisj, by
          intro x hx; rw [SynMultilinearForm.vars_disjMul, Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact ⟨⟨lo, hlo⟩, le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos len),
              by dsimp only [benOrFactor] at hx; simpa using hx⟩
          · obtain ⟨j, hj1, hj2, hjx⟩ := rest.2 hx
            exact ⟨j, by omega, by omega, hjx⟩⟩
      else ⟨.one, fun hx => by simp at hx⟩
termination_by len => len

private noncomputable def benOrProd {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (lo len : Nat) :
    SynMultilinearForm F ((n + 1) * n) :=
  (benOrProdAux n r xs lo len).1

private theorem benOrProd_vars {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (lo len : Nat) {x : Fin ((n + 1) * n)}
    (hx : x ∈ (benOrProd n r xs lo len).vars) :
    ∃ j : Fin (n + 1), lo ≤ j.val ∧ j.val < lo + len ∧ x ∈ (safeRow n j (xs j)).vars :=
  (benOrProdAux n r xs lo len).2 hx

private theorem benOrProd_size_le {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (hsz : ∀ i, (xs i).size ≤ 16 * (n + 2)) :
    ∀ (lo len : Nat), (benOrProd n r xs lo len).size ≤ len * (16 * (n + 2) + 6) + 1
  | _, 0 => by simp [benOrProd, benOrProdAux, SynMultilinearForm.size_one]
  | lo, len + 1 => by
      dsimp only [benOrProd]; rw [benOrProdAux]; split_ifs with hlo
      · rw [SynMultilinearForm.size_disjMul]
        have hf : (benOrFactor n r ⟨lo, hlo⟩ xs).size ≤ 16 * (n + 2) + 5 := by
          dsimp only [benOrFactor]
          rw [SynMultilinearForm.size_add, SynMultilinearForm.size_one, SynMultilinearForm.size_smul]
          have := le_trans (safeRow_size_le n ⟨lo, hlo⟩ (xs ⟨lo, hlo⟩)) (hsz ⟨lo, hlo⟩)
          omega
        have ih := benOrProd_size_le n r xs hsz (lo + 1) len
        dsimp only [benOrProd] at ih
        have hmul : (len + 1) * (16 * (n + 2) + 6) = len * (16 * (n + 2) + 6) + (16 * (n + 2) + 6) :=
          Nat.succ_mul _ _
        omega
      · simp [SynMultilinearForm.size_one]

private noncomputable def benOrProd_const {F : Type} [CommRing F] (n : Nat) (r : F) (a : F)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (hxs : ∀ i, xs i = .const a) :
    ∀ (lo len : Nat), lo + len ≤ n + 1 →
      { p : SynMLEqProof F (benOrProd n r xs lo len) (.const ((1 + r * a) ^ len)) //
        p.size ≤ 20 * len + 1 }
  | _, 0, _ => ⟨(SynMLEqProof.refl .one).castEq (by simp [benOrProd, benOrProdAux])
        (by simp [SynMultilinearForm.one]),
      by erw [SynMLEqProof.size_castEq]; have hr := synML_size_refl (.one : SynMultilinearForm F ((n + 1) * n)); omega⟩
  | lo, len + 1, hle => by
      have hlo : lo < n + 1 := by omega
      have hsafe : safeRow n ⟨lo, hlo⟩ (xs ⟨lo, hlo⟩) = .const a := by
        rw [hxs ⟨lo, hlo⟩]; exact safeRow_eq_self n ⟨lo, hlo⟩ (by simp)
      have hfac_eq : benOrFactor n r ⟨lo, hlo⟩ xs = .add .one (.smul r (.const a)) := by
        dsimp only [benOrFactor]; rw [hsafe]
      let pFac : SynMLEqProof F (benOrFactor n r ⟨lo, hlo⟩ xs) (.const (1 + r * a)) :=
        ((SynMLEqProof.congrAdd (SynMLEqProof.refl .one) (SynMLEqProof.constSmul r a)).trans
          (SynMLEqProof.constAdd 1 (r * a))).castEq hfac_eq.symm rfl
      have hpFac : pFac.size ≤ 5 := by
        dsimp only [pFac]; erw [SynMLEqProof.size_castEq]
        erw [synML_size_trans, synML_size_congrAdd, synML_size_refl]
      let ih := benOrProd_const n r a xs hxs (lo + 1) len (by omega)
      have h1d : Disjoint (benOrFactor n r ⟨lo, hlo⟩ xs).vars (benOrProd n r xs (lo + 1) len).vars := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨j, hj1, _, hjx⟩ := benOrProd_vars n r xs (lo + 1) len hx2
        exact Finset.disjoint_left.mp (rowVars_disjoint (fun h => by
          have hv : lo = j.val := by simpa using congrArg Fin.val h
          omega))
          (benOrFactor_vars n r ⟨lo, hlo⟩ xs hx1) (safeRow_vars n j (xs j) hjx)
      have h2d : Disjoint (SynMultilinearForm.const (1 + r * a) : SynMultilinearForm F ((n + 1) * n)).vars
          (SynMultilinearForm.const ((1 + r * a) ^ len) : SynMultilinearForm F ((n + 1) * n)).vars := by simp
      let pMul := (SynMLEqProof.congrDisjMul h1d h2d pFac ih.1).trans
        ((SynMLEqProof.constMulEqSmul (1 + r * a) (.const ((1 + r * a) ^ len))).trans
          (SynMLEqProof.constSmul (1 + r * a) ((1 + r * a) ^ len)))
      have hpMul : pMul.size ≤ 20 * (len + 1) + 1 := by
        have hcm : (SynMLEqProof.constMulEqSmul (1 + r * a)
            (SynMultilinearForm.const ((1 + r * a) ^ len) : SynMultilinearForm F ((n + 1) * n))).size = 1 := rfl
        have hcs : (SynMLEqProof.constSmul (F := F) (n := (n + 1) * n)
            (1 + r * a) ((1 + r * a) ^ len)).size = 1 := rfl
        have h1 : pMul.size = 1 + (1 + pFac.size + ih.1.size) + (1 + 1 + 1) := by
          dsimp only [pMul, SynMLEqProof.size]
        have := ih.2; omega
      refine ⟨pMul.castEq (by dsimp only [benOrProd]; rw [benOrProdAux]; simp only [hlo, ↓reduceDIte])
        (by congr 1; rw [pow_succ, mul_comm]), ?_⟩
      erw [SynMLEqProof.size_castEq]; exact hpMul

private theorem benOrProd_eq_of_out {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs₁ xs₂ : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (heq : ∀ i, i ≠ s → xs₁ i = xs₂ i) :
    ∀ (lo len : Nat), (s.val < lo ∨ lo + len ≤ s.val) →
      benOrProd n r xs₁ lo len = benOrProd n r xs₂ lo len
  | _, 0, _ => by simp [benOrProd, benOrProdAux]
  | lo, len + 1, hout => by
      dsimp only [benOrProd]; simp only [benOrProdAux]; split_ifs with hlo
      · dsimp only
        have hne : (⟨lo, hlo⟩ : Fin (n + 1)) ≠ s := by
          intro h; have hv : lo = s.val := by simpa using congrArg Fin.val h
          omega
        have hf : benOrFactor n r ⟨lo, hlo⟩ xs₁ = benOrFactor n r ⟨lo, hlo⟩ xs₂ := by
          dsimp only [benOrFactor]; rw [heq ⟨lo, hlo⟩ hne]
        exact disjMul_ext_prop hf (benOrProd_eq_of_out n r xs₁ xs₂ s heq (lo + 1) len (by omega))
      · rfl

private theorem benOrProd_disj_row_zero {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (_hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    {A : SynMultilinearForm F ((n + 1) * n)} (hA : A.vars ⊆ rowVars n s)
    (lo len : Nat) : Disjoint A.vars (benOrProd n r xs' lo len).vars := by
  rw [Finset.disjoint_left]; intro x hxA hxP
  obtain ⟨j, _, _, hjx⟩ := benOrProd_vars n r xs' lo len hxP
  by_cases hjs : j = s
  · subst hjs; rw [hz, safeRow_eq_self n j (by simp)] at hjx; simp at hjx
  · exact Finset.disjoint_left.mp (rowVars_disjoint (Ne.symm hjs)) (hA hxA) (safeRow_vars n j (xs' j) hjx)

private noncomputable def benOrProd_split_here {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (_hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s)
    (lo len : Nat) (hlo : lo < n + 1) (hslo : s.val = lo) :
    { p : SynMLEqProof F (benOrProd n r (Function.update xs' s A) lo (len + 1))
        (.add (benOrProd n r xs' lo (len + 1))
          (.smul r (.disjMul A (benOrProd n r xs' lo (len + 1))
            (benOrProd_disj_row_zero n r xs' s hz _hrow' hA lo (len + 1))))) //
      p.size ≤ 60 } := by
  let xsA := Function.update xs' s A
  let R' := benOrProd n r xs' (lo + 1) len
  let F_A := benOrFactor n r ⟨lo, hlo⟩ xsA
  let F' := benOrFactor n r ⟨lo, hlo⟩ xs'
  have hdisj_head' : Disjoint F'.vars R'.vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨j, hj1, _, hjx⟩ := benOrProd_vars n r xs' (lo + 1) len hx2
    exact Finset.disjoint_left.mp (rowVars_disjoint (fun h => by
      have hv : lo = j.val := by simpa using congrArg Fin.val h
      omega))
      (benOrFactor_vars n r ⟨lo, hlo⟩ xs' hx1) (safeRow_vars n j (xs' j) hjx)
  have hs_eq : (⟨lo, hlo⟩ : Fin (n + 1)) = s := Fin.ext hslo.symm
  have hR_eq : benOrProd n r xsA (lo + 1) len = R' :=
    benOrProd_eq_of_out n r xsA xs' s (fun i hi => Function.update_of_ne hi A xs')
      (lo + 1) len (Or.inl (by omega))
  have hAR' : Disjoint A.vars R'.vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨j, hj1, _, hjx⟩ := benOrProd_vars n r xs' (lo + 1) len hx2
    exact Finset.disjoint_left.mp (rowVars_disjoint (fun h => by
      have hv : s.val = j.val := by simpa using congrArg Fin.val h
      omega))
      (hA hx1) (safeRow_vars n j (xs' j) hjx)
  have hFA_eq : F_A = .add .one (.smul r A) := by
    dsimp only [F_A, benOrFactor, xsA]; rw [hs_eq, Function.update_self, safeRow_eq_self n s hA]
  have hF'_eq : F' = .add .one (.smul r .zero) := by
    dsimp only [F', benOrFactor]; rw [hs_eq, hz, safeRow_eq_self n s (by simp)]
  have h1R : Disjoint (SynMultilinearForm.one : SynMultilinearForm F ((n + 1) * n)).vars R'.vars := by simp
  have hrAR' : Disjoint (.smul r A : SynMultilinearForm F ((n + 1) * n)).vars R'.vars := by
    simpa [SynMultilinearForm.vars_smul] using hAR'
  have hsmAR' : Disjoint (.add .one (.smul r A) : SynMultilinearForm F ((n + 1) * n)).vars R'.vars := by
    simpa [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul] using hAR'
  let pLHS : SynMLEqProof F (benOrProd n r xsA lo (len + 1))
      (.add R' (.smul r (.disjMul A R' hAR'))) :=
    ((SynMLEqProof.rightDistrib .one (.smul r A) R' h1R hrAR' hsmAR').trans
      (SynMLEqProof.congrAdd (SynMLEqProof.oneMul R') (SynMLEqProof.smulMulLeft r A R' hAR'))).castEq
      (by
        dsimp only [benOrProd]; rw [benOrProdAux]; simp only [hlo, ↓reduceDIte]
        exact disjMul_ext_prop hFA_eq.symm hR_eq.symm)
      rfl
  let pF'_one : SynMLEqProof F F' .one :=
    ((SynMLEqProof.congrAdd (SynMLEqProof.refl .one) (SynMLEqProof.constSmul r 0)).trans
      ((SynMLEqProof.constAdd 1 (r * 0)).castEq rfl (by congr 1; ring))).castEq hF'_eq.symm rfl
  let pRHS_back : SynMLEqProof F (.disjMul F' R' hdisj_head') R' :=
    (SynMLEqProof.congrDisjMul hdisj_head' h1R pF'_one (SynMLEqProof.refl R')).trans (SynMLEqProof.oneMul R')
  have hFull_eq : SynMultilinearForm.disjMul F' R' hdisj_head' = benOrProd n r xs' lo (len + 1) := by
    dsimp only [benOrProd]; rw [benOrProdAux]; simp only [hlo, ↓reduceDIte]; rfl
  have hA_FR' : Disjoint A.vars (SynMultilinearForm.disjMul F' R' hdisj_head').vars := by
    rw [hFull_eq]; exact benOrProd_disj_row_zero n r xs' s hz _hrow' hA lo (len + 1)
  let pRHS_wrap : SynMLEqProof F
      (.add (benOrProd n r xs' lo (len + 1))
        (.smul r (.disjMul A (benOrProd n r xs' lo (len + 1))
          (benOrProd_disj_row_zero n r xs' s hz _hrow' hA lo (len + 1)))))
      (.add R' (.smul r (.disjMul A R' hAR'))) :=
    (SynMLEqProof.congrAdd pRHS_back
      (SynMLEqProof.congrSmul r (SynMLEqProof.congrDisjMul hA_FR' hAR'
        (SynMLEqProof.refl A) pRHS_back))).castEq
      (by simp only [hFull_eq]) rfl
  refine ⟨pLHS.trans pRHS_wrap.symm, ?_⟩
  have hpLHS : pLHS.size ≤ 20 := by
    dsimp only [pLHS]
    erw [SynMLEqProof.size_castEq, synML_size_trans, synML_size_rightDistrib,
      synML_size_congrAdd, synML_size_oneMul]
    have hsmL : (SynMLEqProof.smulMulLeft r A R' hAR').size ≤ 8 := by simp [SynMLEqProof.size]
    omega
  have hpF' : pF'_one.size ≤ 8 := by
    dsimp only [pF'_one]; erw [SynMLEqProof.size_castEq, synML_size_trans, SynMLEqProof.size_castEq,
      synML_size_congrAdd, synML_size_refl]; omega
  have hpRHS_b : pRHS_back.size ≤ 15 := by
    dsimp only [pRHS_back]; rw [synML_size_trans, synML_size_congrDisjMul, synML_size_refl, synML_size_oneMul]
    omega
  have hpRHS : pRHS_wrap.size ≤ 38 := by
    dsimp only [pRHS_wrap]
    erw [SynMLEqProof.size_castEq, synML_size_congrAdd, synML_size_congrSmul,
      synML_size_congrDisjMul, synML_size_refl]
    omega
  rw [synML_size_trans, synML_size_symm]; omega

private noncomputable def benOrProd_split_step {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s)
    (lo len : Nat) (hlo : lo < n + 1) (hne_val : s.val ≠ lo)
    (ih : SynMLEqProof F (benOrProd n r (Function.update xs' s A) (lo + 1) len)
        (.add (benOrProd n r xs' (lo + 1) len)
          (.smul r (.disjMul A (benOrProd n r xs' (lo + 1) len)
            (benOrProd_disj_row_zero n r xs' s hz hrow' hA (lo + 1) len)))))
    (hih : ih.size ≤ 60 * len + 1) :
    { p : SynMLEqProof F (benOrProd n r (Function.update xs' s A) lo (len + 1))
        (.add (benOrProd n r xs' lo (len + 1))
          (.smul r (.disjMul A (benOrProd n r xs' lo (len + 1))
            (benOrProd_disj_row_zero n r xs' s hz hrow' hA lo (len + 1))))) //
      p.size ≤ 60 * (len + 1) + 1 } := by
  let xsA := Function.update xs' s A
  let R' := benOrProd n r xs' (lo + 1) len
  let F_A := benOrFactor n r ⟨lo, hlo⟩ xsA
  let F' := benOrFactor n r ⟨lo, hlo⟩ xs'
  have hdisj_head : Disjoint F_A.vars (benOrProd n r xsA (lo + 1) len).vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨j, hj1, _, hjx⟩ := benOrProd_vars n r xsA (lo + 1) len hx2
    exact Finset.disjoint_left.mp (rowVars_disjoint (fun h => by
      have hv : lo = j.val := by simpa using congrArg Fin.val h
      omega))
      (benOrFactor_vars n r ⟨lo, hlo⟩ xsA hx1) (safeRow_vars n j (xsA j) hjx)
  have hdisj_head' : Disjoint F'.vars R'.vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨j, hj1, _, hjx⟩ := benOrProd_vars n r xs' (lo + 1) len hx2
    exact Finset.disjoint_left.mp (rowVars_disjoint (fun h => by
      have hv : lo = j.val := by simpa using congrArg Fin.val h
      omega))
      (benOrFactor_vars n r ⟨lo, hlo⟩ xs' hx1) (safeRow_vars n j (xs' j) hjx)
  have hne : (⟨lo, hlo⟩ : Fin (n + 1)) ≠ s := fun h => hne_val (congrArg Fin.val h).symm
  have hF_eq : F_A = F' := by dsimp only [F_A, F', benOrFactor, xsA]; rw [Function.update_of_ne hne]
  have hFA : Disjoint F'.vars A.vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp (rowVars_disjoint hne) (benOrFactor_vars n r ⟨lo, hlo⟩ xs' hx1) (hA hx2)
  have hAR' := benOrProd_disj_row_zero n r xs' s hz hrow' hA (lo + 1) len
  let M := SynMultilinearForm.disjMul A R' hAR'
  have hF_M : Disjoint F'.vars M.vars := by
    dsimp only [M]; rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hFA, hdisj_head'⟩
  have hF_smM : Disjoint F'.vars (.smul r M : SynMultilinearForm F ((n + 1) * n)).vars := by
    simpa [SynMultilinearForm.vars_smul] using hF_M
  have hF_add : Disjoint F'.vars (SynMultilinearForm.add R' (.smul r M)).vars := by
    rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_right.mpr ⟨hdisj_head', hF_smM⟩
  have hFA_vars : Disjoint (SynMultilinearForm.disjMul F' A hFA).vars R'.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hdisj_head', hAR'⟩
  have hAF_vars : Disjoint (SynMultilinearForm.disjMul A F' hFA.symm).vars R'.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hAR', hdisj_head'⟩
  have hA_FR' : Disjoint A.vars (SynMultilinearForm.disjMul F' R' hdisj_head').vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hFA.symm, hAR'⟩
  let pStep1 := SynMLEqProof.congrDisjMul hdisj_head hF_add
    ((SynMLEqProof.refl F').castEq hF_eq.symm rfl) ih
  let pStep2 := (SynMLEqProof.leftDistrib F' R' (.smul r M) hdisj_head' hF_smM hF_add).trans
    (SynMLEqProof.congrAdd (SynMLEqProof.refl (.disjMul F' R' hdisj_head'))
      ((SynMLEqProof.smulMulRight r F' M hF_M).trans
        (SynMLEqProof.congrSmul r
          ((SynMLEqProof.symm (SynMLEqProof.mulAssoc F' A R' hFA hFA_vars hAR' hF_M)).trans
            ((SynMLEqProof.congrDisjMul hFA_vars hAF_vars
              (SynMLEqProof.mulComm F' A hFA) (SynMLEqProof.refl R')).trans
              (SynMLEqProof.mulAssoc A F' R' hFA.symm hAF_vars hdisj_head' hA_FR'))))))
  have ha : benOrProd n r xsA lo (len + 1) = .disjMul F_A (benOrProd n r xsA (lo + 1) len) hdisj_head := by
    dsimp only [benOrProd]; rw [benOrProdAux]; simp only [hlo, ↓reduceDIte]; rfl
  have hb : SynMultilinearForm.add (.disjMul F' R' hdisj_head')
      (.smul r (.disjMul A (.disjMul F' R' hdisj_head') hA_FR')) =
      .add (benOrProd n r xs' lo (len + 1))
        (.smul r (.disjMul A (benOrProd n r xs' lo (len + 1))
          (benOrProd_disj_row_zero n r xs' s hz hrow' hA lo (len + 1)))) := by
    have heq : SynMultilinearForm.disjMul F' R' hdisj_head' = benOrProd n r xs' lo (len + 1) := by
      dsimp only [benOrProd]; rw [benOrProdAux]; simp only [hlo, ↓reduceDIte]; rfl
    simp only [heq]
  refine ⟨(pStep1.trans pStep2).castEq ha.symm hb, ?_⟩
  have hp1 : pStep1.size ≤ 60 * len + 5 := by
    dsimp only [pStep1]; rw [synML_size_congrDisjMul, SynMLEqProof.size_castEq, synML_size_refl]; omega
  have hp2 : pStep2.size ≤ 45 := by
    dsimp only [pStep2]
    erw [synML_size_trans, synML_size_leftDistrib, synML_size_congrAdd, synML_size_refl,
      synML_size_trans, synML_size_smulMulRight, synML_size_congrSmul, synML_size_trans,
      synML_size_symm, synML_size_mulAssoc, synML_size_trans, synML_size_congrDisjMul,
      synML_size_mulComm]
    omega
  rw [SynMLEqProof.size_castEq, synML_size_trans]; omega

private noncomputable def benOrProd_split {F : Type} [CommRing F] (n : Nat) (r : F)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s) :
    ∀ (lo len : Nat), lo + len ≤ n + 1 → lo ≤ s.val → s.val < lo + len →
      { p : SynMLEqProof F (benOrProd n r (Function.update xs' s A) lo len)
          (.add (benOrProd n r xs' lo len)
            (.smul r (.disjMul A (benOrProd n r xs' lo len)
              (benOrProd_disj_row_zero n r xs' s hz hrow' hA lo len)))) //
        p.size ≤ 60 * len + 1 }
  | _, 0, _, _, hlt => by omega
  | lo, len + 1, hle, hlo_s, hs_hi =>
      if hslo : s.val = lo then
        let res := benOrProd_split_here n r xs' s hz hrow' A hA lo len (by omega) hslo
        ⟨res.1, le_trans res.2 (by omega)⟩
      else
        let ih := benOrProd_split n r xs' s hz hrow' A hA (lo + 1) len (by omega) (by omega) (by omega)
        benOrProd_split_step n r xs' s hz hrow' A hA lo len (by omega) hslo ih.1 ih.2

private noncomputable def benOrSym {F : Type} [Field F] [Infinite F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (d : Nat) :
    SynMultilinearForm F ((n + 1) * n) :=
  if hd : d ≤ n + 1 then
    sumForms F ((List.finRange (n + 2)).map fun j =>
      .smul (benOrCoeff F n ⟨d, by omega⟩ j) (benOrProd n (benOrRoot F n j) xs 0 (n + 1)))
  else .zero

private theorem benOrSym_vars {F : Type} [Field F] [Infinite F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (d : Nat) :
    (benOrSym n xs d).vars ⊆ activeRowVars xs := by
  dsimp only [benOrSym]; split_ifs with hd
  · refine sumForms_vars_subset F fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    rw [SynMultilinearForm.vars_smul]; intro x hx
    obtain ⟨i, _, _, hxi⟩ := benOrProd_vars n (benOrRoot F n j) xs 0 (n + 1) hx
    exact safeRow_vars_sub_active n xs i hxi
  · simp

private theorem benOrSym_size_le {F : Type} [Field F] [Infinite F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (d : Nat) (_hd : d ≤ n + 1)
    (hsz : ∀ i, (xs i).size ≤ 16 * (n + 2)) :
    (benOrSym n xs d).size ≤ 25 * (n + 2) ^ 3 := by
  dsimp only [benOrSym]; split_ifs
  refine le_trans (sumForms_size_le F (22 * (n + 2) ^ 2) fun y hy => ?_) ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    rw [SynMultilinearForm.size_smul]
    have hp := benOrProd_size_le n (benOrRoot F n j) xs hsz 0 (n + 1)
    nlinarith
  · simp only [List.length_map, List.length_finRange]; nlinarith

private noncomputable def benOrSym_const {F : Type} [Field F] [Infinite F] (n : Nat)
    (d : Nat) (hd : d ≤ n + 1) (a : F) :
    { p : SynMLEqProof F (benOrSym n (fun _ => .const a) d)
        (.const (∑ j : Fin (n + 2), benOrCoeff F n ⟨d, by omega⟩ j *
          (1 + benOrRoot F n j * a) ^ (n + 1))) //
      p.size ≤ 40 * (n + 2) ^ 2 } := by
  let js := List.finRange (n + 2)
  let lhsTerms := js.map fun j =>
    SynMultilinearForm.smul (benOrCoeff F n ⟨d, by omega⟩ j)
      (benOrProd n (benOrRoot F n j) (fun _ => .const a) 0 (n + 1))
  let constVals := js.map fun j =>
    benOrCoeff F n ⟨d, by omega⟩ j * (1 + benOrRoot F n j * a) ^ (n + 1)
  let rhsTerms := constVals.map (@SynMultilinearForm.const F ((n + 1) * n))
  have hlen : lhsTerms.length = rhsTerms.length := by
    simp [lhsTerms, rhsTerms, constVals]
  let pTerms : (i : Fin lhsTerms.length) →
      SynMLEqProof F (lhsTerms[i.val]) (rhsTerms[i.val]'(by simpa [hlen] using i.isLt)) :=
    fun i =>
    let j := js[i.val]'(by simpa [lhsTerms] using i.isLt)
    let pP := benOrProd_const n (benOrRoot F n j) a (fun _ => .const a) (fun _ => rfl)
      0 (n + 1) (by omega)
    let q := (SynMLEqProof.congrSmul (benOrCoeff F n ⟨d, by omega⟩ j) pP.1).trans
      (SynMLEqProof.constSmul (benOrCoeff F n ⟨d, by omega⟩ j) ((1 + benOrRoot F n j * a) ^ (n + 1)))
    q.castEq (by simp [lhsTerms, j]) (by simp [rhsTerms, constVals, j])
  have hpTerms_sz : ∀ i : Fin lhsTerms.length, (pTerms i).size ≤ 20 * (n + 2) + 5 := fun i => by
    let j := js[i.val]'(by simpa [lhsTerms] using i.isLt)
    dsimp only [pTerms]; erw [SynMLEqProof.size_castEq, synML_size_trans, synML_size_congrSmul]
    have hcs : (SynMLEqProof.constSmul (F := F) (n := (n + 1) * n)
        (benOrCoeff F n ⟨d, by omega⟩ j) ((1 + benOrRoot F n j * a) ^ (n + 1))).size = 1 := rfl
    have hbp := (benOrProd_const n (benOrRoot F n j) a (fun _ => .const a)
      (fun _ => rfl) 0 (n + 1) (by omega)).2
    dsimp only [j] at hcs hbp
    omega
  let pCongr := sumFormsCongr hlen pTerms
  let pSum := sumFormsConst ((n + 1) * n) constVals
  have hsum_eq : constVals.sum =
      ∑ j : Fin (n + 2), benOrCoeff F n ⟨d, by omega⟩ j * (1 + benOrRoot F n j * a) ^ (n + 1) := by
    dsimp only [constVals, js]; rw [← Fin.sum_univ_def]
  refine ⟨(pCongr.trans pSum).castEq (by simp [benOrSym, hd, lhsTerms, js])
    (by rw [hsum_eq]), ?_⟩
  erw [SynMLEqProof.size_castEq, synML_size_trans]
  have hpc := sumFormsCongr_size_le (20 * (n + 2) + 5) hlen pTerms hpTerms_sz
  have hps := sumFormsConst_size_le (F := F) ((n + 1) * n) constVals
  have hjl1 : lhsTerms.length = n + 2 := by simp [lhsTerms, js]
  have hjl2 : constVals.length = n + 2 := by simp [constVals, js]
  rw [hjl1] at hpc; rw [hjl2] at hps; nlinarith

private noncomputable def benOrSym_extract {F : Type} [Field F] [Infinite F] (n : Nat)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (d' : Nat) (hd' : d' ≤ n) (A : SynMultilinearForm F ((n + 1) * n)) (hrowA : A.vars ⊆ rowVars n s) :
    let c : F := ∑ j : Fin (n + 2), benOrCoeff F n ⟨d' + 1, by omega⟩ j * (benOrRoot F n j) ^ (n + 2)
    have hdisj : Disjoint A.vars (SynMultilinearForm.add (benOrSym n xs' d')
        (.smul c (benOrSym n xs' (n + 1)))).vars := by
      rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul]
      exact Finset.disjoint_union_right.mpr
        ⟨(activeRowVars_disjoint_of_zero xs' hrow' hz).mono hrowA (benOrSym_vars n xs' d'),
         (activeRowVars_disjoint_of_zero xs' hrow' hz).mono hrowA (benOrSym_vars n xs' (n + 1))⟩
    { p : SynMLEqProof F (benOrSym n (Function.update xs' s A) (d' + 1))
        (.add (benOrSym n xs' (d' + 1))
          (.disjMul A (.add (benOrSym n xs' d') (.smul c (benOrSym n xs' (n + 1)))) hdisj)) //
      p.size ≤ 400 * (n + 2) ^ 3 } := by
  intro c hdisj
  let js := List.finRange (n + 2); let xsA := Function.update xs' s A
  let d₁ : Fin (n + 2) := ⟨d' + 1, by omega⟩; let d₀ : Fin (n + 2) := ⟨d', by omega⟩
  let dₙ : Fin (n + 2) := ⟨n + 1, by omega⟩
  let P : Fin (n + 2) → SynMultilinearForm F ((n + 1) * n) := fun j =>
    benOrProd n (benOrRoot F n j) xs' 0 (n + 1)
  have hAP : ∀ j, Disjoint A.vars (P j).vars := fun j =>
    benOrProd_disj_row_zero n (benOrRoot F n j) xs' s hz hrow' hrowA 0 (n + 1)
  let lhsList := js.map fun j => SynMultilinearForm.smul (benOrCoeff F n d₁ j)
    (benOrProd n (benOrRoot F n j) xsA 0 (n + 1))
  let t1List := js.map fun j => SynMultilinearForm.smul (benOrCoeff F n d₁ j) (P j)
  let u0List := js.map fun j => SynMultilinearForm.smul (benOrCoeff F n d₀ j) (P j)
  let unList := js.map fun j => SynMultilinearForm.smul (benOrCoeff F n dₙ j) (P j)
  let u2List := js.map fun j => SynMultilinearForm.smul c (SynMultilinearForm.smul (benOrCoeff F n dₙ j) (P j))
  let innerList := js.map fun j => SynMultilinearForm.add
    (.smul (benOrCoeff F n d₀ j) (P j)) (.smul c (.smul (benOrCoeff F n dₙ j) (P j)))
  have hA_in : ∀ j, Disjoint A.vars (SynMultilinearForm.add (.smul (benOrCoeff F n d₀ j) (P j))
      (.smul c (.smul (benOrCoeff F n dₙ j) (P j)))).vars := fun j => by
    rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul,
      SynMultilinearForm.vars_smul, SynMultilinearForm.vars_smul]
    exact Finset.disjoint_union_right.mpr ⟨hAP j, hAP j⟩
  let t2List := js.map fun j => SynMultilinearForm.disjMul A
    (.add (.smul (benOrCoeff F n d₀ j) (P j)) (.smul c (.smul (benOrCoeff F n dₙ j) (P j)))) (hA_in j)
  let midList := js.map fun j => SynMultilinearForm.add (.smul (benOrCoeff F n d₁ j) (P j))
    (SynMultilinearForm.disjMul A
      (.add (.smul (benOrCoeff F n d₀ j) (P j)) (.smul c (.smul (benOrCoeff F n dₙ j) (P j)))) (hA_in j))
  have hlen1 : lhsList.length = midList.length := by simp [lhsList, midList]
  let pTerm : (i : Fin lhsList.length) → SynMLEqProof F lhsList[i.val] midList[i.val] := fun i =>
    let j := js[i.val]'(by simpa [lhsList] using i.isLt)
    let rj := benOrRoot F n j; let M := SynMultilinearForm.disjMul A (P j) (hAP j)
    let pSp := benOrProd_split n rj xs' s hz hrow' A hrowA 0 (n + 1) (by omega) (Nat.zero_le _)
      (by simpa using s.isLt)
    let pA := (SynMLEqProof.congrSmul (benOrCoeff F n d₁ j) pSp.1).trans
      (SynMLEqProof.smulAdd (benOrCoeff F n d₁ j) (P j) (.smul rj M))
    let pRel : SynMLEqProof F (.smul (benOrCoeff F n d₁ j) (.smul rj M))
        (.smul (benOrCoeff F n d₀ j + c * benOrCoeff F n dₙ j) M) :=
      (SynMLEqProof.smulSmul (benOrCoeff F n d₁ j) rj M).castEq rfl
        (by dsimp only [d₁, d₀, dₙ, rj]; rw [benOr_mul_root_eq F n d' hd' j])
    have hA0 : Disjoint A.vars (SynMultilinearForm.smul (benOrCoeff F n d₀ j) (P j)).vars := by
      simpa using hAP j
    have hAn : Disjoint A.vars (SynMultilinearForm.smul (benOrCoeff F n dₙ j) (P j)).vars := by
      simpa using hAP j
    have hAc : Disjoint A.vars
        (SynMultilinearForm.smul c (SynMultilinearForm.smul (benOrCoeff F n dₙ j) (P j))).vars := by
      simpa using hAP j
    let pB := pRel.trans ((SynMLEqProof.addSmul (benOrCoeff F n d₀ j) (c * benOrCoeff F n dₙ j) M).trans
      ((SynMLEqProof.congrAdd
        (SynMLEqProof.symm (SynMLEqProof.smulMulRight (benOrCoeff F n d₀ j) A (P j) (hAP j)))
        ((SynMLEqProof.symm (SynMLEqProof.smulSmul c (benOrCoeff F n dₙ j) M)).trans
          ((SynMLEqProof.congrSmul c
            (SynMLEqProof.symm (SynMLEqProof.smulMulRight (benOrCoeff F n dₙ j) A (P j) (hAP j)))).trans
            (SynMLEqProof.symm (SynMLEqProof.smulMulRight c A (.smul (benOrCoeff F n dₙ j) (P j)) hAn))))).trans
        (SynMLEqProof.symm (SynMLEqProof.leftDistrib A _ _ hA0 hAc (hA_in j)))))
    (pA.trans (SynMLEqProof.congrAdd (SynMLEqProof.refl _) pB)).castEq
      (by simp only [lhsList, List.getElem_map]; dsimp only [j, rj, xsA])
      (by simp only [midList, List.getElem_map]; dsimp only [j])
  have hpTerm_sz : ∀ i : Fin lhsList.length, (pTerm i).size ≤ 70 * (n + 2) + 50 := fun i => by
    let j := js[i.val]'(by simpa [lhsList] using i.isLt)
    dsimp only [pTerm]; erw [SynMLEqProof.size_castEq, synML_size_trans]
    have hSp := (benOrProd_split n (benOrRoot F n j) xs' s hz hrow' A hrowA
      0 (n + 1) (by omega) (Nat.zero_le _) (by simpa using s.isLt)).2
    have hm1 : (SynMLEqProof.smulSmul (benOrCoeff F n d₁ j) (benOrRoot F n j)
        (.disjMul A (P j) (hAP j))).size = 1 := rfl
    have hm2 : (SynMLEqProof.smulSmul c (benOrCoeff F n dₙ j)
        (.disjMul A (P j) (hAP j))).size = 1 := rfl
    have had : (SynMLEqProof.addSmul (benOrCoeff F n d₀ j) (c * benOrCoeff F n dₙ j)
        (.disjMul A (P j) (hAP j))).size = 1 := rfl
    have hsa : (SynMLEqProof.smulAdd (benOrCoeff F n d₁ j) (P j)
        (.smul (benOrRoot F n j) (.disjMul A (P j) (hAP j)))).size = 1 := rfl
    erw [synML_size_trans, synML_size_congrSmul, hsa, synML_size_congrAdd, synML_size_refl,
      synML_size_trans, SynMLEqProof.size_castEq, hm1, synML_size_trans, had,
      synML_size_trans, synML_size_congrAdd, synML_size_symm, synML_size_smulMulRight,
      synML_size_trans, synML_size_symm, hm2, synML_size_trans, synML_size_congrSmul, synML_size_symm,
      synML_size_smulMulRight]
    dsimp only [j] at hSp
    omega
  have hmid_len : t1List.length = t2List.length := by simp [t1List, t2List]
  have hA_t2 : ∀ x ∈ innerList, Disjoint A.vars x.vars := by
    intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hA_in j
  have hin_len : u0List.length = u2List.length := by simp [u0List, u2List]
  let pZip1 : SynMLEqProof F ((sumForms F t1List).add (sumForms F t2List)) (sumForms F midList) :=
    (sumFormsAddZip t1List t2List hmid_len).castEq rfl
      (congrArg (sumForms F) (List.ext_getElem (by simp [t1List, t2List, midList])
        (fun k _ _ => by simp [t1List, t2List, midList])))
  have hdisj_map : ∀ (l : List (Fin (n + 2)))
      (hl : ∀ x ∈ l.map (fun j => SynMultilinearForm.add
        (.smul (benOrCoeff F n d₀ j) (P j)) (.smul c (.smul (benOrCoeff F n dₙ j) (P j)))),
        Disjoint A.vars x.vars),
      disjMulList A (l.map (fun j => SynMultilinearForm.add
        (.smul (benOrCoeff F n d₀ j) (P j)) (.smul c (.smul (benOrCoeff F n dₙ j) (P j))))) hl =
        l.map (fun j => SynMultilinearForm.disjMul A
          (.add (.smul (benOrCoeff F n d₀ j) (P j)) (.smul c (.smul (benOrCoeff F n dₙ j) (P j))))
          (hA_in j)) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons j l ih =>
        intro hl; simp only [List.map_cons, disjMulList]; congr 1
        exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  have hpull_eq : sumForms F (disjMulList A innerList hA_t2) = sumForms F t2List :=
    congrArg (sumForms F) (hdisj_map js _)
  let pPullA := (sumFormsDisjMulLeft A innerList hA_t2).castEq rfl hpull_eq
  let pZip2 : SynMLEqProof F ((sumForms F u0List).add (sumForms F u2List)) (sumForms F innerList) :=
    (sumFormsAddZip u0List u2List hin_len).castEq rfl
      (congrArg (sumForms F) (List.ext_getElem (by simp [innerList, u0List, u2List])
        (fun k _ _ => by simp [innerList, u0List, u2List])))
  have hsmul_eq : sumForms F (unList.map (SynMultilinearForm.smul c)) = sumForms F u2List := by
    simp only [unList, u2List, List.map_map, Function.comp_def]
  let pSmulC := (sumFormsSmul c unList).castEq rfl hsmul_eq
  have hin_eq : SynMultilinearForm.add (sumForms F u0List) (.smul c (sumForms F unList)) =
      .add (benOrSym n xs' d') (.smul c (benOrSym n xs' (n + 1))) := by
    dsimp only [u0List, unList, benOrSym, P, js, d₀, dₙ]
    simp [Nat.le_succ_of_le hd']
  let pIn := (pZip2.symm.trans (SynMLEqProof.congrAdd (SynMLEqProof.refl _) pSmulC.symm)).castEq rfl hin_eq
  have hdisj_in : Disjoint A.vars (sumForms F innerList).vars :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      have hv := sumForms_vars_subset F (U := Finset.univ \ A.vars) (fun x hx => by
        intro u hu; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_right.mp (hA_t2 x hx) hu⟩) hv2
      exact (Finset.mem_sdiff.mp hv).2 hv1
  let pRight := SynMLEqProof.congrDisjMul hdisj_in hdisj (SynMLEqProof.refl A) pIn
  let pFinal := (sumFormsCongr hlen1 pTerm).trans
    (pZip1.symm.trans (SynMLEqProof.congrAdd (SynMLEqProof.refl _) (pPullA.symm.trans pRight)))
  refine ⟨pFinal.castEq
    (by dsimp only [benOrSym, lhsList, xsA, js, d₁]; simp [Nat.succ_le_of_lt (Nat.lt_succ_of_le hd')])
    (by congr 1; dsimp only [t1List, benOrSym, P, js, d₁]
        simp [Nat.succ_le_of_lt (Nat.lt_succ_of_le hd')]), ?_⟩
  erw [SynMLEqProof.size_castEq]
  have hC := sumFormsCongr_size_le (70 * (n + 2) + 50) hlen1 pTerm hpTerm_sz
  have hZ1 := sumFormsAddZip_size_le t1List t2List hmid_len
  have hPA := sumFormsDisjMulLeft_size_le A innerList hA_t2
  have hZ2 := sumFormsAddZip_size_le u0List u2List hin_len
  have hSC := sumFormsSmul_size_le c unList
  have hl : lhsList.length = n + 2 := by simp [lhsList, js]
  have ht : t1List.length = n + 2 := by simp [t1List, js]
  have hi : innerList.length = n + 2 := by simp [innerList, js]
  have hu0 : u0List.length = n + 2 := by simp [u0List, js]
  have hun : unList.length = n + 2 := by simp [unList, js]
  dsimp only [pFinal, pZip1, pPullA, pRight, pIn, pZip2, pSmulC]
  erw [synML_size_trans, synML_size_trans, synML_size_symm, SynMLEqProof.size_castEq,
    synML_size_congrAdd, synML_size_refl, synML_size_trans, synML_size_symm, SynMLEqProof.size_castEq,
    synML_size_congrDisjMul, synML_size_refl, SynMLEqProof.size_castEq, synML_size_trans,
    synML_size_symm, SynMLEqProof.size_castEq, synML_size_congrAdd, synML_size_refl,
    synML_size_symm, SynMLEqProof.size_castEq]
  rw [hl] at hC; rw [ht] at hZ1; rw [hi] at hPA; rw [hu0] at hZ2; rw [hun] at hSC
  nlinarith

/-- **Raz–Tzameret (2008) / Ben-Or Polynomial-Size `SymOracle` over Infinite Fields.** -/
noncomputable def benOrSymOracle (F : Type) [Field F] [Infinite F] (n : Nat) :
    SymOracle F n (400 * (n + 2) ^ 3) where
  sym := benOrSym n
  sym_vars := benOrSym_vars n
  sym_size_le xs d hd hsz :=
    le_trans (benOrSym_size_le n xs d hd hsz) (Nat.mul_le_mul_right _ (by decide))
  sym_all_zero d hd1 hd2 := by
    let p := benOrSym_const (F := F) n d hd2 0
    have h0 : (∑ j : Fin (n + 2), benOrCoeff F n ⟨d, by omega⟩ j * (1 + benOrRoot F n j * 0) ^ (n + 1)) = 0 := by
      have ho := benOr_ortho F n ⟨d, by omega⟩ ⟨0, by omega⟩
      have hd0 : d ≠ 0 := by omega
      simpa [hd0] using ho
    have hbd : 40 * (n + 2) ^ 2 ≤ 400 * (n + 2) ^ 3 := by
      have hp2 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans (Nat.mul_le_mul_left 40 hp2) (Nat.mul_le_mul_right _ (by decide))
    exact ⟨p.1.castEq rfl (by rw [h0]; rfl),
      by erw [SynMLEqProof.size_castEq]; exact le_trans p.2 hbd⟩
  sym_all_one := by
    let p := benOrSym_const (F := F) n (n + 1) le_rfl 1
    have h1 : (∑ j : Fin (n + 2), benOrCoeff F n ⟨n + 1, by omega⟩ j * (1 + benOrRoot F n j * 1) ^ (n + 1)) = 1 := by
      simpa only [mul_one] using benOr_one_add_sum F n
    have hbd : 40 * (n + 2) ^ 2 ≤ 400 * (n + 2) ^ 3 := by
      have hp2 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans (Nat.mul_le_mul_left 40 hp2) (Nat.mul_le_mul_right _ (by decide))
    exact ⟨p.1.castEq rfl (by rw [h1]; rfl),
      by erw [SynMLEqProof.size_castEq]; exact le_trans p.2 hbd⟩
  sym_row_extract xs' s hz hrow' _ d' hd' := by
    refine ⟨_, fun A hrowA _ => ⟨(benOrSym_extract n xs' s hz hrow' d' hd' A hrowA).1,
      (benOrSym_extract n xs' s hz hrow' d' hd' A hrowA).2⟩⟩

/-- **Raz–Tzameret Main Upper Bound Over Infinite Fields:**
`fMC_F` refutes `phpCNF n` in extension-free formula size `≤ 802000 * (n + 4) ^ 7`. -/
theorem raz_tzameret_php_poly_of_infinite (F : Type) [Field F] [Infinite F] (n : Nat) :
    ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)), π.size ≤ 802000 * (n + 4) ^ 7 := by
  obtain ⟨π, hπ⟩ := php_refute_from_oracle (benOrSymOracle F n)
  refine ⟨π, le_trans hπ ?_⟩
  have ha : (n + 2) ^ 3 ≤ (n + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hb : n + 4 ≤ (n + 4) ^ 3 := Nat.le_self_pow (by omega) (n + 4)
  have h1 : 400 * (n + 2) ^ 3 + n + 4 ≤ 401 * (n + 4) ^ 3 := by omega
  calc 2000 * (n + 4) ^ 4 * (400 * (n + 2) ^ 3 + n + 4)
      ≤ 2000 * (n + 4) ^ 4 * (401 * (n + 4) ^ 3) := Nat.mul_le_mul_left _ h1
    _ = 802000 * (n + 4) ^ 7 := by ring

/-- **Raz–Tzameret Upper Bound Over Arbitrary Characteristic-Zero Fields:**
specialization of `raz_tzameret_php_poly_of_infinite`. -/
theorem raz_tzameret_php_poly_of_charZero (F : Type) [Field F] [CharZero F] (n : Nat) :
    ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)), π.size ≤ 802000 * (n + 4) ^ 7 := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  exact raz_tzameret_php_poly_of_infinite F n

/-- **Raz–Tzameret Upper Bound Over `ℚ` (`O(n^7)`):**
extension-free syntactic multilinear formula refutation of `phpCNF n` over `Rat`. -/
theorem raz_tzameret_php_poly_rat (n : Nat) :
    ∃ π : fMCProof Rat (cnfToMLForms Rat (phpCNF n)), π.size ≤ 802000 * (n + 4) ^ 7 :=
  raz_tzameret_php_poly_of_infinite Rat n

/-! ## Section 5: General-Ring `n^{O(log n)}` Balanced-Tree Oracle & `NS_F`/`PC_F` Separations -/

private def idxList : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => a :: idxList (a + 1) k

private theorem idxList_length (a : Nat) : ∀ k : Nat, (idxList a k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (idxList_length (a + 1) k)

private theorem idxList_getElem (a : Nat) :
    ∀ (k i : Nat) (h : i < (idxList a k).length), GetElem.getElem (idxList a k) i h = a + i
  | 0, _, h => absurd h (by simp [idxList])
  | k + 1, 0, _ => by simp [idxList]
  | k + 1, i + 1, h => by
      have hi : i < (idxList (a + 1) k).length := by simpa [idxList] using h
      simpa [idxList, Nat.add_assoc, Nat.add_comm 1 i] using idxList_getElem (a + 1) k i hi

private theorem idxList_snoc (a : Nat) : ∀ k : Nat, idxList a (k + 1) = idxList a k ++ [a + k]
  | 0 => rfl
  | k + 1 => by
      change a :: idxList (a + 1) (k + 1) = a :: idxList (a + 1) k ++ [a + (k + 1)]
      rw [idxList_snoc (a + 1) k]; simp only [List.cons_append, Nat.add_assoc, Nat.add_comm 1 k]

private def sumFormsSnoc {F : Type} [CommRing F] {n : Nat} (x : SynMultilinearForm F n) :
    ∀ xs : List (SynMultilinearForm F n),
      SynMLEqProof F (sumForms F (xs ++ [x])) (.add (sumForms F xs) x)
  | [] => (SynMLEqProof.addZero x).trans (SynMLEqProof.zeroAdd x).symm
  | y :: xs =>
      (SynMLEqProof.congrAdd (.refl y) (sumFormsSnoc x xs)).trans
        (SynMLEqProof.symm (SynMLEqProof.addAssoc y (sumForms F xs) x))

private theorem sumFormsSnoc_size_le {F : Type} [CommRing F] {n : Nat} (x : SynMultilinearForm F n) :
    ∀ xs : List (SynMultilinearForm F n), (sumFormsSnoc x xs).size ≤ 5 * xs.length + 6
  | [] => by
      simp only [sumFormsSnoc, SynMLEqProof.size, SynMLEqProof.addZero, List.length_nil]
      omega
  | y :: xs => by
      have hih := sumFormsSnoc_size_le x xs
      dsimp only [sumFormsSnoc]
      erw [synML_size_trans, synML_size_congrAdd, synML_size_refl, synML_size_symm, synML_size_addAssoc]
      dsimp only [List.length_cons]
      omega

private def sumFormsZero {F : Type} [CommRing F] {n : Nat} (S : Nat) :
    ∀ (xs : List (SynMultilinearForm F n)),
      (∀ i : Fin xs.length, { p : SynMLEqProof F (xs[i.val]'i.isLt) .zero // p.size ≤ S }) →
      { p : SynMLEqProof F (sumForms F xs) .zero // p.size ≤ xs.length * (S + 5) + 1 }
  | [], _ => ⟨.refl .zero, by dsimp only [SynMLEqProof.size, List.length_nil]; omega⟩
  | x :: xs, hz =>
      let p0 := hz ⟨0, Nat.succ_pos _⟩
      let ptl := sumFormsZero S xs fun i => hz ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      ⟨(SynMLEqProof.congrAdd p0.1 ptl.1).trans (SynMLEqProof.zeroAdd .zero), by
        dsimp only [SynMLEqProof.size, List.length_cons]
        have h0 := p0.2; have h1 := ptl.2
        rw [Nat.succ_mul]; omega⟩

private def sumFormsPickOne {F : Type} [CommRing F] {n : Nat} (S P1 : Nat) :
    ∀ (xs : List (SynMultilinearForm F n)) (idx : Nat) (hidx : idx < xs.length)
      (p1 : SynMLEqProof F (xs[idx]'hidx) .one), p1.size ≤ P1 →
      (∀ i : Fin xs.length, i.val ≠ idx →
        { p : SynMLEqProof F (xs[i.val]'i.isLt) .zero // p.size ≤ S }) →
      { p : SynMLEqProof F (sumForms F xs) .one // p.size ≤ xs.length * (S + 5) + P1 + 8 }
  | [], _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, _, p1, hp1, p0 =>
      let ptl := sumFormsZero S xs fun i => p0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by simp)
      ⟨(SynMLEqProof.congrAdd p1 ptl.1).trans (SynMLEqProof.addZero .one), by
        simp only [SynMLEqProof.size, SynMLEqProof.addZero, List.length_cons]
        have hptl := ptl.2
        rw [Nat.succ_mul]; omega⟩
  | x :: xs, idx + 1, hidx, p1, hp1, p0 =>
      let ph := p0 ⟨0, Nat.succ_pos _⟩ (by simp)
      let ptl := sumFormsPickOne S P1 xs idx (Nat.lt_of_succ_lt_succ hidx) p1 hp1
        (fun i hi => p0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by simpa using hi))
      ⟨(SynMLEqProof.congrAdd ph.1 ptl.1).trans (SynMLEqProof.zeroAdd .one), by
        simp only [SynMLEqProof.size, List.length_cons]
        have hph := ph.2; have hptl := ptl.2
        rw [Nat.succ_mul]; omega⟩

private def addSwapMid {F : Type} [CommRing F] {n : Nat}
    (a b c : SynMultilinearForm F n) :
    { p : SynMLEqProof F (.add (.add a b) c) (.add (.add a c) b) // p.size ≤ 8 } :=
  ⟨(SynMLEqProof.addAssoc a b c).trans
    ((SynMLEqProof.congrAdd (SynMLEqProof.refl a) (SynMLEqProof.addComm b c)).trans
      (SynMLEqProof.symm (SynMLEqProof.addAssoc a c b))), by
    rw [synML_size_trans, synML_size_addAssoc, synML_size_trans, synML_size_congrAdd,
      synML_size_refl, synML_size_symm, synML_size_addAssoc]
    have hc : (SynMLEqProof.addComm b c).size = 1 := rfl
    omega⟩

private theorem safeRow_vars_sub {F : Type} [CommRing F] (n : Nat) (i : Fin (n + 1))
    (f : SynMultilinearForm F ((n + 1) * n)) : (safeRow n i f).vars ⊆ f.vars := by
  dsimp only [safeRow]
  split_ifs <;> simp

private def rowRangeVars (n lo len : Nat) : Finset (Fin ((n + 1) * n)) :=
  Finset.univ.filter fun v => ∃ i : Fin (n + 1), lo ≤ i.val ∧ i.val < lo + len ∧ v ∈ rowVars n i

private theorem rowRangeVars_disjoint {n lo₁ len₁ lo₂ len₂ : Nat} (hle : lo₁ + len₁ ≤ lo₂) :
    Disjoint (rowRangeVars n lo₁ len₁) (rowRangeVars n lo₂ len₂) := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  obtain ⟨i₁, _, hi1, hrv1⟩ := (Finset.mem_filter.mp hv1).2
  obtain ⟨i₂, hi2, _, hrv2⟩ := (Finset.mem_filter.mp hv2).2
  have hne : i₁ ≠ i₂ := fun h => by
    have : i₁.val = i₂.val := congrArg Fin.val h
    omega
  exact Finset.disjoint_left.mp (rowVars_disjoint hne) hrv1 hrv2

private noncomputable def treeLeaf {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (lo len d : Nat) :
    SynMultilinearForm F ((n + 1) * n) :=
  if d = 0 then .one
  else if len = 1 ∧ d = 1 then
    if hlo : lo < n + 1 then safeRow n ⟨lo, hlo⟩ (xs ⟨lo, hlo⟩) else .zero
  else .zero

private theorem treeLeaf_vars_support {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (lo len d : Nat) {x : Fin ((n + 1) * n)}
    (hx : x ∈ (treeLeaf n xs lo len d).vars) :
    ∃ i : Fin (n + 1), lo ≤ i.val ∧ i.val < lo + len ∧ x ∈ (safeRow n i (xs i)).vars := by
  dsimp only [treeLeaf] at hx
  split_ifs at hx with hd h1 hlo
  · simp at hx
  · exact ⟨⟨lo, hlo⟩, le_rfl, by dsimp only; have hlen : len = 1 := h1.1; omega, hx⟩
  · simp at hx
  · simp at hx

private noncomputable def treeSymBundle {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) :
    Nat → (lo len d : Nat) →
    { f : SynMultilinearForm F ((n + 1) * n) //
      ∀ ⦃x⦄, x ∈ f.vars → ∃ i : Fin (n + 1), lo ≤ i.val ∧ i.val < lo + len ∧ x ∈ (safeRow n i (xs i)).vars }
  | 0, lo, len, d => ⟨treeLeaf n xs lo len d, fun _ hx => treeLeaf_vars_support n xs lo len d hx⟩
  | t + 1, lo, len, d =>
      if hlen : len ≤ 1 then
        ⟨treeLeaf n xs lo len d, fun _ hx => treeLeaf_vars_support n xs lo len d hx⟩
      else
        let mid := len / 2
        let mkTerm (k : Nat) :
            { f : SynMultilinearForm F ((n + 1) * n) //
              ∀ ⦃x⦄, x ∈ f.vars → ∃ i : Fin (n + 1), lo ≤ i.val ∧ i.val < lo + len ∧
                x ∈ (safeRow n i (xs i)).vars } :=
          let L := treeSymBundle n xs t lo mid k
          let R := treeSymBundle n xs t (lo + mid) (len - mid) (d - k)
          have hdisj : Disjoint L.1.vars R.1.vars :=
            (rowRangeVars_disjoint (n := n) (by omega : lo + mid ≤ lo + mid)).mono
              (fun v hv => by
                obtain ⟨j, hj1, hj2, hjv⟩ := L.2 hv
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, hj1, hj2, safeRow_vars n j (xs j) hjv⟩)
              (fun v hv => by
                obtain ⟨j, hj1, hj2, hjv⟩ := R.2 hv
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, hj1, hj2, safeRow_vars n j (xs j) hjv⟩)
          ⟨.disjMul L.1 R.1 hdisj, fun _ hx => by
            rw [SynMultilinearForm.vars_disjMul] at hx
            rcases Finset.mem_union.mp hx with hL | hR
            · obtain ⟨j, hj1, hj2, hjv⟩ := L.2 hL
              exact ⟨j, hj1, by omega, hjv⟩
            · obtain ⟨j, hj1, hj2, hjv⟩ := R.2 hR
              exact ⟨j, by omega, by omega, hjv⟩⟩
        ⟨sumForms F ((idxList 0 (d + 1)).map fun k => (mkTerm k).1), fun _ hx => by
          have hsub := sumForms_vars_subset F (U := Finset.univ.filter fun v =>
            ∃ i : Fin (n + 1), lo ≤ i.val ∧ i.val < lo + len ∧ v ∈ (safeRow n i (xs i)).vars)
            (fun y hy => by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
              intro v hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mkTerm k).2 hv⟩) hx
          exact (Finset.mem_filter.mp hsub).2⟩

private noncomputable def treeSymAux {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo len d : Nat) :
    SynMultilinearForm F ((n + 1) * n) :=
  (treeSymBundle n xs t lo len d).1

private theorem treeSymAux_vars_support {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo len d : Nat) {x : Fin ((n + 1) * n)}
    (hx : x ∈ (treeSymAux n xs t lo len d).vars) :
    ∃ i : Fin (n + 1), lo ≤ i.val ∧ i.val < lo + len ∧ x ∈ (safeRow n i (xs i)).vars :=
  (treeSymBundle n xs t lo len d).2 hx

private theorem treeSymAux_vars_range {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo len d : Nat) :
    (treeSymAux n xs t lo len d).vars ⊆ rowRangeVars n lo len := by
  intro v hv
  obtain ⟨j, hj1, hj2, hjv⟩ := treeSymAux_vars_support n xs t lo len d hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, hj1, hj2, safeRow_vars n j (xs j) hjv⟩

private theorem treeSymAux_vars_active {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo len d : Nat) :
    (treeSymAux n xs t lo len d).vars ⊆ activeRowVars xs := by
  intro v hv
  obtain ⟨j, _, _, hjv⟩ := treeSymAux_vars_support n xs t lo len d hv
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, safeRow_vars_sub n j (xs j) hjv⟩

private theorem treeDisj {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo mid len k d : Nat) :
    Disjoint (treeSymAux n xs t lo mid k).vars
      (treeSymAux n xs t (lo + mid) (len - mid) (d - k)).vars :=
  (rowRangeVars_disjoint (n := n) (by omega : lo + mid ≤ lo + mid)).mono
    (treeSymAux_vars_range n xs t lo mid k)
    (treeSymAux_vars_range n xs t (lo + mid) (len - mid) (d - k))

private theorem treeSymAux_base0 {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (lo len d : Nat) :
    treeSymAux n xs 0 lo len d = treeLeaf n xs lo len d := rfl

private theorem treeSymAux_le1 {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo len d : Nat) (hlen : len ≤ 1) :
    treeSymAux n xs (t + 1) lo len d = treeLeaf n xs lo len d := by
  dsimp only [treeSymAux, treeSymBundle]; simp only [hlen, ↓reduceDIte]

private theorem treeSymAux_branch {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (t lo len d : Nat) (hlen : ¬ len ≤ 1) :
    treeSymAux n xs (t + 1) lo len d =
      sumForms F ((idxList 0 (d + 1)).map fun k =>
        .disjMul (treeSymAux n xs t lo (len / 2) k)
          (treeSymAux n xs t (lo + len / 2) (len - len / 2) (d - k))
          (treeDisj n xs t lo (len / 2) len k d)) := by
  dsimp only [treeSymAux, treeSymBundle]; simp only [hlen, ↓reduceDIte]

private theorem treeSymAux_degZero {F : Type} [CommRing F] (n : Nat)
    (xs₁ xs₂ : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) :
    ∀ (t lo len : Nat), treeSymAux n xs₁ t lo len 0 = treeSymAux n xs₂ t lo len 0
  | 0, lo, len => by simp [treeSymAux_base0, treeLeaf]
  | t + 1, lo, len => by
      by_cases hlen : len ≤ 1
      · simp [treeSymAux_le1 n _ t lo len 0 hlen, treeLeaf]
      · rw [treeSymAux_branch n xs₁ t lo len 0 hlen, treeSymAux_branch n xs₂ t lo len 0 hlen]
        congr 1; apply List.map_congr_left
        intro k hk
        have hk0 : k = 0 := by simp [idxList] at hk; exact hk
        subst hk0
        exact disjMul_ext_prop (treeSymAux_degZero n xs₁ xs₂ t lo (len / 2))
          (treeSymAux_degZero n xs₁ xs₂ t (lo + len / 2) (len - len / 2))

private theorem treeLeaf_eq_of_out {F : Type} [CommRing F] (n : Nat)
    (xs₁ xs₂ : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (heq : ∀ i, i ≠ s → xs₁ i = xs₂ i) (lo len d : Nat) (hout : s.val < lo ∨ lo + len ≤ s.val) :
    treeLeaf n xs₁ lo len d = treeLeaf n xs₂ lo len d := by
  dsimp only [treeLeaf]
  split_ifs with hd h1 hlo
  · rfl
  · have hne : (⟨lo, hlo⟩ : Fin (n + 1)) ≠ s := fun h => by
      have : lo = s.val := congrArg Fin.val h; omega
    rw [heq ⟨lo, hlo⟩ hne]
  · rfl
  · rfl

private theorem treeSymAux_eq_of_out {F : Type} [CommRing F] (n : Nat)
    (xs₁ xs₂ : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (heq : ∀ i, i ≠ s → xs₁ i = xs₂ i) :
    ∀ (t lo len d : Nat), (s.val < lo ∨ lo + len ≤ s.val) →
      treeSymAux n xs₁ t lo len d = treeSymAux n xs₂ t lo len d
  | 0, lo, len, d, hout => treeLeaf_eq_of_out n xs₁ xs₂ s heq lo len d hout
  | t + 1, lo, len, d, hout => by
      by_cases hlen : len ≤ 1
      · rw [treeSymAux_le1 n xs₁ t lo len d hlen, treeSymAux_le1 n xs₂ t lo len d hlen]
        exact treeLeaf_eq_of_out n xs₁ xs₂ s heq lo len d hout
      · rw [treeSymAux_branch n xs₁ t lo len d hlen, treeSymAux_branch n xs₂ t lo len d hlen]
        congr 1; apply List.map_congr_left
        intro k _
        exact disjMul_ext_prop
          (treeSymAux_eq_of_out n xs₁ xs₂ s heq t lo (len / 2) k (by omega))
          (treeSymAux_eq_of_out n xs₁ xs₂ s heq t (lo + len / 2) (len - len / 2) (d - k) (by omega))

private theorem treeSymAux_disj_row_zero {F : Type} [CommRing F] (n : Nat)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) {A : SynMultilinearForm F ((n + 1) * n)} (hA : A.vars ⊆ rowVars n s)
    (t lo len d : Nat) :
    Disjoint A.vars (treeSymAux n xs' t lo len d).vars := by
  rw [Finset.disjoint_left]; intro x hxA hxP
  obtain ⟨j, _, _, hjx⟩ := treeSymAux_vars_support n xs' t lo len d hxP
  by_cases hjs : j = s
  · subst hjs; rw [hz, safeRow_eq_self n j (by simp)] at hjx; simp at hjx
  · exact Finset.disjoint_left.mp (rowVars_disjoint (Ne.symm hjs)) (hA hxA) (safeRow_vars n j (xs' j) hjx)

private def treeFSize (n t : Nat) : Nat := (16 * (n + 2) + 1) * (4 * (n + 2)) ^ t

private theorem treeLeaf_size_le {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (hsz : ∀ i, (xs i).size ≤ 16 * (n + 2)) (lo len d : Nat) :
    (treeLeaf n xs lo len d).size ≤ 16 * (n + 2) + 1 := by
  dsimp only [treeLeaf]
  split_ifs with hd h1 hlo
  · simp [SynMultilinearForm.size_one]
  · exact le_trans (safeRow_size_le n ⟨lo, hlo⟩ (xs ⟨lo, hlo⟩)) (le_trans (hsz ⟨lo, hlo⟩) (by omega))
  · simp [SynMultilinearForm.size_zero]
  · simp [SynMultilinearForm.size_zero]

private theorem treeSymAux_size_le {F : Type} [CommRing F] (n : Nat)
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (hsz : ∀ i, (xs i).size ≤ 16 * (n + 2)) :
    ∀ (t lo len d : Nat), d ≤ n + 1 → (treeSymAux n xs t lo len d).size ≤ treeFSize n t
  | 0, lo, len, d, _ => by
      rw [treeSymAux_base0]; simpa [treeFSize] using treeLeaf_size_le n xs hsz lo len d
  | t + 1, lo, len, d, hd => by
      by_cases hlen : len ≤ 1
      · rw [treeSymAux_le1 n xs t lo len d hlen]
        have h1 : 1 ≤ (4 * (n + 2)) ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
        calc (treeLeaf n xs lo len d).size
            ≤ 16 * (n + 2) + 1 := treeLeaf_size_le n xs hsz lo len d
          _ ≤ (16 * (n + 2) + 1) * (4 * (n + 2)) ^ (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
      · rw [treeSymAux_branch n xs t lo len d hlen]
        have hterm : ∀ y ∈ (idxList 0 (d + 1)).map (fun k =>
            SynMultilinearForm.disjMul (treeSymAux n xs t lo (len / 2) k)
              (treeSymAux n xs t (lo + len / 2) (len - len / 2) (d - k))
              (treeDisj n xs t lo (len / 2) len k d)),
            y.size ≤ 2 * treeFSize n t + 1 := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
          have hk_le : k ≤ d := by
            obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hk
            rw [idxList_getElem 0 (d + 1) i hi] at hik
            rw [idxList_length] at hi; omega
          rw [SynMultilinearForm.size_disjMul]
          have hL := treeSymAux_size_le n xs hsz t lo (len / 2) k (by omega)
          have hR := treeSymAux_size_le n xs hsz t (lo + len / 2) (len - len / 2) (d - k) (by omega)
          omega
        have hsum := sumForms_size_le F (2 * treeFSize n t + 1) hterm
        have hlen_list : ((idxList 0 (d + 1)).map (fun k =>
            SynMultilinearForm.disjMul (treeSymAux n xs t lo (len / 2) k)
              (treeSymAux n xs t (lo + len / 2) (len - len / 2) (d - k))
              (treeDisj n xs t lo (len / 2) len k d))).length ≤ n + 2 := by
          rw [List.length_map, idxList_length]; omega
        have hpos : 2 ≤ treeFSize n t := by
          dsimp only [treeFSize]
          have hpow : 1 ≤ (4 * (n + 2)) ^ t := Nat.one_le_pow _ _ (by omega)
          nlinarith only [hpow]
        calc (sumForms F _).size
            ≤ (n + 2) * (2 * treeFSize n t + 2) + 1 := le_trans hsum (by nlinarith only [hlen_list])
          _ ≤ (n + 2) * (4 * treeFSize n t) := by nlinarith only [hpos]
          _ = treeFSize n (t + 1) := by dsimp only [treeFSize]; rw [Nat.pow_succ]; ring

private def treeZeroPSize (n t : Nat) : Nat := 30 * (16 * (n + 4)) ^ (t + 1)

private noncomputable def treeZeroTerm {F : Type} [CommRing F] (n : Nat)
    (L R : SynMultilinearForm F ((n + 1) * n)) (hdisj : Disjoint L.vars R.vars)
    (hLR : Sum (SynMLEqProof F L .zero) (SynMLEqProof F R .zero)) :
    SynMLEqProof F (.disjMul L R hdisj) .zero :=
  match hLR with
  | .inl pL =>
      (SynMLEqProof.congrDisjMul hdisj (by simp) pL (.refl R)).trans (SynMLEqProof.zeroMul R)
  | .inr pR =>
      (SynMLEqProof.congrDisjMul hdisj (by simp) (.refl L) pR).trans (SynMLEqProof.mulZero L)

private theorem treeZeroTerm_size_le {F : Type} [CommRing F] (n : Nat)
    (L R : SynMultilinearForm F ((n + 1) * n)) (hdisj : Disjoint L.vars R.vars)
    (S : Nat) (hLR : Sum { p : SynMLEqProof F L .zero // p.size ≤ S } { p : SynMLEqProof F R .zero // p.size ≤ S }) :
    match hLR with
    | .inl pL => (treeZeroTerm n L R hdisj (.inl pL.1)).size ≤ S + 10
    | .inr pR => (treeZeroTerm n L R hdisj (.inr pR.1)).size ≤ S + 10 := by
  cases hLR with
  | inl pL =>
      simp only [treeZeroTerm, SynMLEqProof.size, SynMLEqProof.zeroMul]
      have h1 := pL.2; omega
  | inr pR =>
      simp only [treeZeroTerm, SynMLEqProof.size, SynMLEqProof.mulZero, SynMLEqProof.zeroMul]
      have h1 := pR.2; omega

private noncomputable def treeSym_allZero {F : Type} [CommRing F] (n : Nat) :
    ∀ (t lo len d : Nat), 1 ≤ d → d ≤ n + 1 →
      { p : SynMLEqProof F (treeSymAux n (fun _ => .zero) t lo len d) .zero // p.size ≤ treeZeroPSize n t }
  | 0, lo, len, d, hd1, _ =>
      have hleaf : treeSymAux n (fun _ => .zero) 0 lo len d = .zero := by
        rw [treeSymAux_base0]; dsimp only [treeLeaf]
        have hd0 : d ≠ 0 := by omega
        simp only [hd0, ↓reduceIte]
        split_ifs with h1 hlo
        · exact safeRow_eq_self n ⟨lo, hlo⟩ (by simp)
        · rfl
        · rfl
      ⟨(SynMLEqProof.refl .zero).castEq hleaf.symm rfl, by
        erw [SynMLEqProof.size_castEq]; rw [synML_size_refl]
        dsimp only [treeZeroPSize]
        exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩
  | t + 1, lo, len, d, hd1, hd2 =>
      if hlen : len ≤ 1 then
        have hleaf : treeSymAux n (fun _ => .zero) (t + 1) lo len d = .zero := by
          rw [treeSymAux_le1 n _ t lo len d hlen]; dsimp only [treeLeaf]
          have hd0 : d ≠ 0 := by omega
          simp only [hd0, ↓reduceIte]
          split_ifs with h1 hlo
          · exact safeRow_eq_self n ⟨lo, hlo⟩ (by simp)
          · rfl
          · rfl
        ⟨(SynMLEqProof.refl .zero).castEq hleaf.symm rfl, by
          erw [SynMLEqProof.size_castEq]; rw [synML_size_refl]
          dsimp only [treeZeroPSize]
          exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩
      else
        let mid := len / 2
        let xs0 : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) := fun _ => .zero
        let il := idxList 0 (d + 1)
        let terms := il.map fun k =>
          SynMultilinearForm.disjMul (treeSymAux n xs0 t lo mid k)
            (treeSymAux n xs0 t (lo + mid) (len - mid) (d - k)) (treeDisj n xs0 t lo mid len k d)
        let pTerms : ∀ i : Fin terms.length,
            { p : SynMLEqProof F (terms[i.val]'i.isLt) .zero // p.size ≤ treeZeroPSize n t + 10 } :=
          fun i =>
          have hi : i.val < il.length := by simpa [terms, il] using i.isLt
          have hki : il[i.val]'hi = i.val := by
            simpa [il] using idxList_getElem 0 (d + 1) i.val hi
          have hid : i.val ≤ d := by simpa [il, idxList_length] using hi
          let L := treeSymAux n xs0 t lo mid i.val
          let R := treeSymAux n xs0 t (lo + mid) (len - mid) (d - i.val)
          let hdisj := treeDisj n xs0 t lo mid len i.val d
          let res : { p : SynMLEqProof F (.disjMul L R hdisj) .zero // p.size ≤ treeZeroPSize n t + 10 } :=
            if hk1 : 1 ≤ i.val then
              let pL := treeSym_allZero n t lo mid i.val hk1 (by omega)
              ⟨treeZeroTerm n L R hdisj (.inl pL.1),
                treeZeroTerm_size_le n L R hdisj (treeZeroPSize n t) (.inl pL)⟩
            else
              have hdr : 1 ≤ d - i.val := by omega
              let pR := treeSym_allZero n t (lo + mid) (len - mid) (d - i.val) hdr (by omega)
              ⟨treeZeroTerm n L R hdisj (.inr pR.1),
                treeZeroTerm_size_le n L R hdisj (treeZeroPSize n t) (.inr pR)⟩
          have heq : SynMultilinearForm.disjMul L R hdisj = terms[i.val]'i.isLt := by
            simp only [terms, List.getElem_map, hki]; rfl
          ⟨res.1.castEq heq rfl, by erw [SynMLEqProof.size_castEq]; exact res.2⟩
        let pSum := sumFormsZero (treeZeroPSize n t + 10) terms pTerms
        ⟨pSum.1.castEq (treeSymAux_branch n xs0 t lo len d hlen).symm rfl, by
          erw [SynMLEqProof.size_castEq]
          have hlen_t : terms.length ≤ n + 2 := by simp [terms, il, idxList_length]; omega
          have hp := pSum.2
          have hpow : 1 ≤ (16 * (n + 4)) ^ (t + 1) := Nat.pow_pos (by omega)
          have hbd : (n + 2) * (treeZeroPSize n t + 15) + 1 ≤ treeZeroPSize n (t + 1) := by
            dsimp only [treeZeroPSize]
            let P := (16 * (n + 4)) ^ (t + 1)
            have hP : 1 ≤ P := hpow
            have h30 : 30 * P + 16 ≤ 46 * P := by omega
            have hm1 : (n + 2) * (30 * P + 15) + 1 ≤ (n + 2) * (30 * P + 16) := by
              rw [show 30 * P + 16 = (30 * P + 15) + 1 by rfl, Nat.mul_add (n + 2) (30 * P + 15) 1, Nat.mul_one]
              omega
            have hm2 : (n + 2) * (30 * P + 16) ≤ (n + 2) * (46 * P) := Nat.mul_le_mul_left (n + 2) h30
            have hm3 : (n + 2) * (46 * P) ≤ 30 * (P * (16 * (n + 4))) := by
              rw [show (n + 2) * (46 * P) = (46 * (n + 2)) * P by ring]
              rw [show 30 * (P * (16 * (n + 4))) = (480 * (n + 4)) * P by ring]
              exact Nat.mul_le_mul_right P (by omega)
            rw [Nat.pow_succ]; exact le_trans hm1 (le_trans hm2 hm3)
          exact le_trans hp (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen_t) 1) hbd)⟩

private noncomputable def treeSym_allOne_gt {F : Type} [CommRing F] (n : Nat) :
    ∀ (t lo len d : Nat), len ≤ 2 ^ t → len < d → d ≤ n + 1 →
      { p : SynMLEqProof F (treeSymAux n (fun _ => .one) t lo len d) .zero // p.size ≤ treeZeroPSize n t }
  | 0, lo, len, d, ht, hgt, _ =>
      have hleaf : treeSymAux n (fun _ => .one) 0 lo len d = .zero := by
        rw [treeSymAux_base0]; dsimp only [treeLeaf]
        have hd0 : d ≠ 0 := by omega
        have hlen1 : ¬ (len = 1 ∧ d = 1) := fun ⟨a, b⟩ => by omega
        simp only [hd0, hlen1, ↓reduceIte]
      ⟨(SynMLEqProof.refl .zero).castEq hleaf.symm rfl, by
        erw [SynMLEqProof.size_castEq]; rw [synML_size_refl]
        dsimp only [treeZeroPSize]
        exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩
  | t + 1, lo, len, d, ht, hgt, hd =>
      if hlen : len ≤ 1 then
        have hleaf : treeSymAux n (fun _ => .one) (t + 1) lo len d = .zero := by
          rw [treeSymAux_le1 n _ t lo len d hlen]; dsimp only [treeLeaf]
          have hd0 : d ≠ 0 := by omega
          have hlen1 : ¬ (len = 1 ∧ d = 1) := fun ⟨a, b⟩ => by omega
          simp only [hd0, hlen1, ↓reduceIte]
        ⟨(SynMLEqProof.refl .zero).castEq hleaf.symm rfl, by
          erw [SynMLEqProof.size_castEq]; rw [synML_size_refl]
          dsimp only [treeZeroPSize]
          exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩
      else
        let mid := len / 2
        let xs1 : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) := fun _ => .one
        let il := idxList 0 (d + 1)
        let terms := il.map fun k =>
          SynMultilinearForm.disjMul (treeSymAux n xs1 t lo mid k)
            (treeSymAux n xs1 t (lo + mid) (len - mid) (d - k)) (treeDisj n xs1 t lo mid len k d)
        let pTerms : ∀ i : Fin terms.length,
            { p : SynMLEqProof F (terms[i.val]'i.isLt) .zero // p.size ≤ treeZeroPSize n t + 10 } :=
          fun i =>
          have hi : i.val < il.length := by simpa [terms, il] using i.isLt
          have hki : il[i.val]'hi = i.val := by
            simpa [il] using idxList_getElem 0 (d + 1) i.val hi
          have hid : i.val ≤ d := by simpa [il, idxList_length] using hi
          have hmid_le : mid ≤ 2 ^ t := by dsimp only [mid]; rw [Nat.pow_succ] at ht; omega
          have hrem_le : len - mid ≤ 2 ^ t := by dsimp only [mid]; rw [Nat.pow_succ] at ht; omega
          let L := treeSymAux n xs1 t lo mid i.val
          let R := treeSymAux n xs1 t (lo + mid) (len - mid) (d - i.val)
          let hdisj := treeDisj n xs1 t lo mid len i.val d
          let res : { p : SynMLEqProof F (.disjMul L R hdisj) .zero // p.size ≤ treeZeroPSize n t + 10 } :=
            if hk : mid < i.val then
              let pL := treeSym_allOne_gt n t lo mid i.val hmid_le hk (by omega)
              ⟨treeZeroTerm n L R hdisj (.inl pL.1),
                treeZeroTerm_size_le n L R hdisj (treeZeroPSize n t) (.inl pL)⟩
            else
              have hrem_gt : len - mid < d - i.val := by dsimp only [mid]; omega
              let pR := treeSym_allOne_gt n t (lo + mid) (len - mid) (d - i.val) hrem_le hrem_gt (by omega)
              ⟨treeZeroTerm n L R hdisj (.inr pR.1),
                treeZeroTerm_size_le n L R hdisj (treeZeroPSize n t) (.inr pR)⟩
          have heq : SynMultilinearForm.disjMul L R hdisj = terms[i.val]'i.isLt := by
            simp only [terms, List.getElem_map, hki]; rfl
          ⟨res.1.castEq heq rfl, by erw [SynMLEqProof.size_castEq]; exact res.2⟩
        let pSum := sumFormsZero (treeZeroPSize n t + 10) terms pTerms
        ⟨pSum.1.castEq (treeSymAux_branch n xs1 t lo len d hlen).symm rfl, by
          erw [SynMLEqProof.size_castEq]
          have hlen_t : terms.length ≤ n + 2 := by simp [terms, il, idxList_length]; omega
          have hp := pSum.2
          have hpow : 1 ≤ (16 * (n + 4)) ^ (t + 1) := Nat.pow_pos (by omega)
          have hbd : (n + 2) * (treeZeroPSize n t + 15) + 1 ≤ treeZeroPSize n (t + 1) := by
            dsimp only [treeZeroPSize]
            let P := (16 * (n + 4)) ^ (t + 1)
            have hP : 1 ≤ P := hpow
            have h30 : 30 * P + 16 ≤ 46 * P := by omega
            have hm1 : (n + 2) * (30 * P + 15) + 1 ≤ (n + 2) * (30 * P + 16) := by
              rw [show 30 * P + 16 = (30 * P + 15) + 1 by rfl, Nat.mul_add (n + 2) (30 * P + 15) 1, Nat.mul_one]
              omega
            have hm2 : (n + 2) * (30 * P + 16) ≤ (n + 2) * (46 * P) := Nat.mul_le_mul_left (n + 2) h30
            have hm3 : (n + 2) * (46 * P) ≤ 30 * (P * (16 * (n + 4))) := by
              rw [show (n + 2) * (46 * P) = (46 * (n + 2)) * P by ring]
              rw [show 30 * (P * (16 * (n + 4))) = (480 * (n + 4)) * P by ring]
              exact Nat.mul_le_mul_right P (by omega)
            rw [Nat.pow_succ]; exact le_trans hm1 (le_trans hm2 hm3)
          exact le_trans hp (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen_t) 1) hbd)⟩

private def treeOneEqPSize (n t : Nat) : Nat := 40 * (16 * (n + 4)) ^ (t + 2)

private noncomputable def treeOneEqStep {F : Type} [CommRing F] (n t lo len : Nat)
    (ht : len ≤ 2 ^ (t + 1)) (hbd : lo + len ≤ n + 1) (hlen : ¬ len ≤ 1)
    (pL : { p : SynMLEqProof F (treeSymAux n (fun _ => .one) t lo (len / 2) (len / 2)) .one //
      p.size ≤ treeOneEqPSize n t })
    (pR : { p : SynMLEqProof F (treeSymAux n (fun _ => .one) t (lo + len / 2) (len - len / 2) (len - len / 2)) .one //
      p.size ≤ treeOneEqPSize n t }) :
    { p : SynMLEqProof F (treeSymAux n (fun _ => .one) (t + 1) lo len len) .one //
      p.size ≤ treeOneEqPSize n (t + 1) } :=
  let mid := len / 2
  let xs1 : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) := fun _ => .one
  let il := idxList 0 (len + 1)
  let terms := il.map fun k =>
    SynMultilinearForm.disjMul (treeSymAux n xs1 t lo mid k)
      (treeSymAux n xs1 t (lo + mid) (len - mid) (len - k)) (treeDisj n xs1 t lo mid len k len)
  have hmid_lt : mid < terms.length := by simp [terms, il, idxList_length]; dsimp only [mid]; omega
  have hmid_le : mid ≤ 2 ^ t := by dsimp only [mid]; rw [Nat.pow_succ] at ht; omega
  have hrem_le : len - mid ≤ 2 ^ t := by dsimp only [mid]; rw [Nat.pow_succ] at ht; omega
  have hmid_il : mid < il.length := by simp [il, idxList_length]; dsimp only [mid]; omega
  have hmid_k : il[mid]'hmid_il = mid := by
    simpa [il] using idxList_getElem 0 (len + 1) mid hmid_il
  have hmid_eq : SynMultilinearForm.disjMul (treeSymAux n xs1 t lo mid mid)
      (treeSymAux n xs1 t (lo + mid) (len - mid) (len - mid))
      (treeDisj n xs1 t lo mid len mid len) = terms[mid]'hmid_lt := by
    simp only [terms, List.getElem_map, hmid_k]
  let pMid : SynMLEqProof F (terms[mid]'hmid_lt) .one :=
    ((SynMLEqProof.congrDisjMul (treeDisj n xs1 t lo mid len mid len) (by simp) pL.1 pR.1).trans
      (SynMLEqProof.oneMul .one)).castEq hmid_eq rfl
  have hpMid_sz : pMid.size ≤ 2 * treeOneEqPSize n t + 5 := by
    dsimp only [pMid]; erw [SynMLEqProof.size_castEq]
    simp only [SynMLEqProof.size, SynMLEqProof.oneMul]
    have hl := pL.2; have hr := pR.2; omega
  let pOther : ∀ i : Fin terms.length, i.val ≠ mid →
      { p : SynMLEqProof F (terms[i.val]'i.isLt) .zero // p.size ≤ treeZeroPSize n t + 10 } :=
    fun i hne =>
    have hi : i.val < il.length := by simpa [terms, il] using i.isLt
    have hki : il[i.val]'hi = i.val := by
      simpa [il] using idxList_getElem 0 (len + 1) i.val hi
    have hilen : i.val ≤ len := by simpa [il, idxList_length] using hi
    let L := treeSymAux n xs1 t lo mid i.val
    let R := treeSymAux n xs1 t (lo + mid) (len - mid) (len - i.val)
    let hdisj := treeDisj n xs1 t lo mid len i.val len
    let res : { p : SynMLEqProof F (.disjMul L R hdisj) .zero // p.size ≤ treeZeroPSize n t + 10 } :=
      if hk : mid < i.val then
        let pz := treeSym_allOne_gt n t lo mid i.val hmid_le hk (by omega)
        ⟨treeZeroTerm n L R hdisj (.inl pz.1),
          treeZeroTerm_size_le n L R hdisj (treeZeroPSize n t) (.inl pz)⟩
      else
        have hrem_gt : len - mid < len - i.val := by dsimp only [mid]; omega
        let pz := treeSym_allOne_gt n t (lo + mid) (len - mid) (len - i.val) hrem_le hrem_gt (by omega)
        ⟨treeZeroTerm n L R hdisj (.inr pz.1),
          treeZeroTerm_size_le n L R hdisj (treeZeroPSize n t) (.inr pz)⟩
    have heq : SynMultilinearForm.disjMul L R hdisj = terms[i.val]'i.isLt := by
      simp only [terms, List.getElem_map, hki]; rfl
    ⟨res.1.castEq heq rfl, by erw [SynMLEqProof.size_castEq]; exact res.2⟩
  let pPick := sumFormsPickOne (treeZeroPSize n t + 10) (2 * treeOneEqPSize n t + 5)
    terms mid hmid_lt pMid hpMid_sz pOther
  ⟨pPick.1.castEq (treeSymAux_branch n xs1 t lo len len hlen).symm rfl, by
    erw [SynMLEqProof.size_castEq]
    have hlen_t : terms.length ≤ n + 2 := by simp [terms, il, idxList_length]; omega
    let P := (16 * (n + 4)) ^ (t + 1)
    have hP : 16 ≤ P :=
      le_trans (by omega : 16 ≤ 16 * (n + 4)) (Nat.le_self_pow (by omega : t + 1 ≠ 0) (16 * (n + 4)))
    have hmul1 : terms.length * (treeZeroPSize n t + 15) ≤ 2 * (16 * (n + 4)) ^ (t + 2) := by
      have h32 : treeZeroPSize n t + 15 ≤ 32 * P := by
        dsimp only [treeZeroPSize]; change 30 * P + 15 ≤ 32 * P; omega
      have hmul_a := Nat.mul_le_mul hlen_t h32
      have hmul_b : (n + 2) * (32 * P) ≤ 2 * (16 * (n + 4)) ^ (t + 2) := by
        have hstep : (n + 2) * (32 * P) ≤ 2 * ((16 * (n + 4)) * P) := by
          rw [show (n + 2) * (32 * P) = (32 * (n + 2)) * P by ring]
          rw [show 2 * ((16 * (n + 4)) * P) = (32 * (n + 4)) * P by ring]
          exact Nat.mul_le_mul_right P (by omega)
        dsimp only [P] at hstep; rwa [Nat.pow_succ']
      exact le_trans hmul_a hmul_b
    have hp := pPick.2
    let Q := (16 * (n + 4)) ^ (t + 2)
    have hQ : 1 ≤ Q := Nat.pow_pos (by omega)
    have hfinal : 2 * Q + 2 * treeOneEqPSize n t + 13 ≤ treeOneEqPSize n (t + 1) := by
      dsimp only [treeOneEqPSize]
      have h95 : 2 * Q + 2 * (40 * Q) + 13 ≤ 95 * Q := by omega
      have hmul_q : 95 * Q ≤ 40 * (Q * (16 * (n + 4))) := by
        rw [show 40 * (Q * (16 * (n + 4))) = (640 * (n + 4)) * Q by ring]
        rw [Nat.mul_comm 95 Q, Nat.mul_comm (640 * (n + 4)) Q]
        exact Nat.mul_le_mul_left Q (by omega)
      have hsucc : (16 * (n + 4)) ^ (t + 3) = Q * (16 * (n + 4)) := Nat.pow_succ _ _
      rw [hsucc]; exact le_trans h95 hmul_q
    have hstep1 : terms.length * (treeZeroPSize n t + 15) + (2 * treeOneEqPSize n t + 5) + 8 ≤
        2 * Q + 2 * treeOneEqPSize n t + 13 := by omega
    exact le_trans hp (le_trans hstep1 hfinal)⟩

private noncomputable def treeSym_allOne_eq {F : Type} [CommRing F] (n : Nat) :
    ∀ (t lo len : Nat), len ≤ 2 ^ t → lo + len ≤ n + 1 →
      { p : SynMLEqProof F (treeSymAux n (fun _ => .one) t lo len len) .one // p.size ≤ treeOneEqPSize n t }
  | 0, lo, len, ht, hbd =>
      have hleaf : treeSymAux n (fun _ => .one) 0 lo len len = .one := by
        rw [treeSymAux_base0]; dsimp only [treeLeaf]
        rcases (by omega : len = 0 ∨ len = 1) with rfl | rfl
        · simp
        · have hlo : lo < n + 1 := by omega
          simp only [Nat.one_ne_zero, ↓reduceIte, true_and, hlo, ↓reduceDIte]
          exact safeRow_eq_self n ⟨lo, hlo⟩ (by simp)
      ⟨(SynMLEqProof.refl .one).castEq hleaf.symm rfl, by
        erw [SynMLEqProof.size_castEq]; rw [synML_size_refl]
        dsimp only [treeOneEqPSize]
        exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩
  | t + 1, lo, len, ht, hbd =>
      if hlen : len ≤ 1 then
        have hleaf : treeSymAux n (fun _ => .one) (t + 1) lo len len = .one := by
          rw [treeSymAux_le1 n _ t lo len len hlen]; dsimp only [treeLeaf]
          rcases (by omega : len = 0 ∨ len = 1) with rfl | rfl
          · simp
          · have hlo : lo < n + 1 := by omega
            simp only [Nat.one_ne_zero, ↓reduceIte, true_and, hlo, ↓reduceDIte]
            exact safeRow_eq_self n ⟨lo, hlo⟩ (by simp)
        ⟨(SynMLEqProof.refl .one).castEq hleaf.symm rfl, by
          erw [SynMLEqProof.size_castEq]; rw [synML_size_refl]
          dsimp only [treeOneEqPSize]
          exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩
      else
        have hmid_le : len / 2 ≤ 2 ^ t := by rw [Nat.pow_succ] at ht; omega
        have hrem_le : len - len / 2 ≤ 2 ^ t := by rw [Nat.pow_succ] at ht; omega
        treeOneEqStep n t lo len ht hbd hlen
          (treeSym_allOne_eq n t lo (len / 2) hmid_le (by omega))
          (treeSym_allOne_eq n t (lo + len / 2) (len - len / 2) hrem_le (by omega))

private def treeExtPSize (n t : Nat) : Nat := 60 * (n + 4) ^ (t + 2)

private noncomputable def treeLeaf_extract {F : Type} [CommRing F] (n : Nat)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s)
    (lo len d' : Nat) (hlo : lo ≤ s.val) (hhi : s.val < lo + len) (hlen : len ≤ 1)
    (hdisj : Disjoint A.vars (treeLeaf n xs' lo len d').vars) :
    { p : SynMLEqProof F (treeLeaf n (Function.update xs' s A) lo len (d' + 1))
        (.add (treeLeaf n xs' lo len (d' + 1)) (.disjMul A (treeLeaf n xs' lo len d') hdisj)) //
      p.size ≤ 12 } := by
  have hlen1 : len = 1 := by omega
  have hsl : s.val = lo := by omega
  have hs_eq : (⟨lo, by omega⟩ : Fin (n + 1)) = s := Fin.ext hsl.symm
  have hlt : lo < n + 1 := by omega
  by_cases hd0 : d' = 0
  · subst hd0
    have hL : treeLeaf n (Function.update xs' s A) lo len 1 = A := by
      dsimp only [treeLeaf]
      simp only [Nat.one_ne_zero, ↓reduceIte, hlen1, and_self, hlt, ↓reduceDIte, hs_eq, Function.update_self]
      exact safeRow_eq_self n s hA
    have hR1 : treeLeaf n xs' lo len 1 = .zero := by
      dsimp only [treeLeaf]
      simp only [Nat.one_ne_zero, ↓reduceIte, hlen1, and_self, hlt, ↓reduceDIte, hs_eq, hz]
      exact safeRow_eq_self n s (by simp)
    have hR0 : treeLeaf n xs' lo len 0 = .one := by simp [treeLeaf]
    have hdisj1 : Disjoint A.vars (.one : SynMultilinearForm F ((n + 1) * n)).vars := by simp
    have hadd : SynMultilinearForm.add .zero (.disjMul A .one hdisj1) =
        .add (treeLeaf n xs' lo len 1) (.disjMul A (treeLeaf n xs' lo len 0) hdisj) := by
      simp [hR1, hR0]
    exact ⟨((SynMLEqProof.mulOne A).symm.trans
        (SynMLEqProof.zeroAdd (.disjMul A .one hdisj1)).symm).castEq hL.symm hadd, by
      erw [SynMLEqProof.size_castEq]
      simp only [SynMLEqProof.size, SynMLEqProof.mulOne, SynMLEqProof.oneMul]
      omega⟩
  · have hL : treeLeaf n (Function.update xs' s A) lo len (d' + 1) = .zero := by
      dsimp only [treeLeaf]; simp [hd0]
    have hR1 : treeLeaf n xs' lo len (d' + 1) = .zero := by
      dsimp only [treeLeaf]; simp [hd0]
    have hR0 : treeLeaf n xs' lo len d' = .zero := by
      dsimp only [treeLeaf]; simp only [hd0, ↓reduceIte, hlen1, true_and, hlt, ↓reduceDIte]
      split_ifs
      · rw [hs_eq, hz]; exact safeRow_eq_self n s (by simp)
      · rfl
    have hdisj0 : Disjoint A.vars (.zero : SynMultilinearForm F ((n + 1) * n)).vars := by simp
    have hadd : SynMultilinearForm.add .zero (.disjMul A .zero hdisj0) =
        .add (treeLeaf n xs' lo len (d' + 1)) (.disjMul A (treeLeaf n xs' lo len d') hdisj) := by
      simp [hR1, hR0]
    let p0 := ((SynMLEqProof.zeroAdd (.zero : SynMultilinearForm F ((n + 1) * n))).symm).trans
      (SynMLEqProof.congrAdd (SynMLEqProof.refl .zero) (SynMLEqProof.mulZero A).symm)
    exact ⟨p0.castEq hL.symm hadd, by
      erw [SynMLEqProof.size_castEq]; dsimp only [p0]
      simp only [SynMLEqProof.size, SynMLEqProof.mulZero, SynMLEqProof.zeroMul]
      omega⟩

private theorem disjMulList_length' {F : Type} [CommRing F] {n : Nat}
    (A : SynMultilinearForm F n) :
    ∀ (xs : List (SynMultilinearForm F n)) (h : ∀ x ∈ xs, Disjoint A.vars x.vars),
      (disjMulList A xs h).length = xs.length
  | [], _ => rfl
  | _ :: xs, h =>
      congrArg Nat.succ (disjMulList_length' A xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem disjMulList_getElem' {F : Type} [CommRing F] {n : Nat}
    (A : SynMultilinearForm F n) :
    ∀ (xs : List (SynMultilinearForm F n)) (h : ∀ x ∈ xs, Disjoint A.vars x.vars)
      (i : Nat) (hi : i < (disjMulList A xs h).length),
      GetElem.getElem (disjMulList A xs h) i hi =
        SynMultilinearForm.disjMul A (xs[i]'(disjMulList_length' A xs h ▸ hi))
          (h _ (List.getElem_mem _))
  | [], _, _, hi => absurd hi (by simp [disjMulList])
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, h, i + 1, hi => by
      have hi' : i < (disjMulList A xs (fun y hy => h y (List.mem_cons_of_mem _ hy))).length := by
        simpa [disjMulList] using hi
      exact disjMulList_getElem' A xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) i hi'

private noncomputable def treeExtLeftStep {F : Type} [CommRing F] (n : Nat)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s)
    (t lo len d' B : Nat) (hlen : ¬ len ≤ 1) (hs_left : s.val < lo + len / 2)
    (hdisj_top : Disjoint A.vars (treeSymAux n xs' (t + 1) lo len d').vars)
    (p_k : ∀ k : Fin (d' + 1),
      let mid := len / 2
      have hdisjL : Disjoint A.vars (treeSymAux n xs' t lo mid k.val).vars :=
        treeSymAux_disj_row_zero n xs' s hz hA t lo mid k.val
      { p : SynMLEqProof F (treeSymAux n (Function.update xs' s A) t lo mid (k.val + 1))
          (.add (treeSymAux n xs' t lo mid (k.val + 1))
            (.disjMul A (treeSymAux n xs' t lo mid k.val) hdisjL)) //
        p.size ≤ B }) :
    { p : SynMLEqProof F (treeSymAux n (Function.update xs' s A) (t + 1) lo len (d' + 1))
        (.add (treeSymAux n xs' (t + 1) lo len (d' + 1))
          (.disjMul A (treeSymAux n xs' (t + 1) lo len d') hdisj_top)) //
      p.size ≤ (d' + 3) * (B + 18) + 28 * (d' + 2) + 20 } := by
  let mid := len / 2
  let xsA := Function.update xs' s A
  let L_A (k : Nat) := treeSymAux n xsA t lo mid k
  let L' (k : Nat) := treeSymAux n xs' t lo mid k
  let R' (k : Nat) := treeSymAux n xs' t (lo + mid) (len - mid) k
  have hReq : ∀ j, treeSymAux n xsA t (lo + mid) (len - mid) j = R' j := fun j =>
    treeSymAux_eq_of_out n xsA xs' s (fun i hi => Function.update_of_ne hi A xs') t _ _ j (Or.inl (by omega))
  have hL0 : L_A 0 = L' 0 := treeSymAux_degZero n xsA xs' t lo mid
  let il1 := idxList 1 (d' + 1)
  let il0 := idxList 0 (d' + 1)
  let tailA := il1.map fun k =>
    SynMultilinearForm.disjMul (L_A k) (R' (d' + 1 - k)) (by
      have hsub := hReq (d' + 1 - k)
      rw [← hsub]; exact treeDisj n xsA t lo mid len k (d' + 1))
  let tail1 := il1.map fun k =>
    SynMultilinearForm.disjMul (L' k) (R' (d' + 1 - k)) (treeDisj n xs' t lo mid len k (d' + 1))
  let tail2 := il0.map fun k =>
    SynMultilinearForm.disjMul (L' k) (R' (d' - k)) (treeDisj n xs' t lo mid len k d')
  have hdisj_A_tail2 : ∀ x ∈ tail2, Disjoint A.vars x.vars := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_right.mpr
      ⟨treeSymAux_disj_row_zero n xs' s hz hA t lo mid k,
       treeSymAux_disj_row_zero n xs' s hz hA t (lo + mid) (len - mid) (d' - k)⟩
  let tail2A := disjMulList A tail2 hdisj_A_tail2
  let zipped := List.zipWith SynMultilinearForm.add tail1 tail2A
  have hlen_t12 : tail1.length = tail2A.length := by
    simp [tail1, tail2A, tail2, disjMulList_length', il1, il0, idxList_length]
  have hlen_A12 : tailA.length = zipped.length := by
    simp [zipped, tailA, tail1, tail2A, tail2, disjMulList_length', il1, il0, idxList_length]
  let pTerm : ∀ i : Fin tailA.length,
      { p : SynMLEqProof F (tailA[i.val]'i.isLt) (zipped[i.val]'(hlen_A12 ▸ i.isLt)) //
        p.size ≤ B + 18 } := fun i =>
    have hi : i.val < d' + 1 := by simpa [tailA, il1, idxList_length] using i.isLt
    let k : Fin (d' + 1) := ⟨i.val, hi⟩
    have hi1 : i.val < il1.length := by dsimp only [il1]; rw [idxList_length]; exact hi
    have hidx1 : il1[i.val]'hi1 = i.val + 1 := by
      simpa [il1, Nat.add_comm] using idxList_getElem 1 (d' + 1) i.val hi1
    have hi0 : i.val < il0.length := by dsimp only [il0]; rw [idxList_length]; exact hi
    have hidx0 : il0[i.val]'hi0 = i.val := by
      simpa [il0] using idxList_getElem 0 (d' + 1) i.val hi0
    have hdisjL : Disjoint A.vars (L' k.val).vars := treeSymAux_disj_row_zero n xs' s hz hA t lo mid k.val
    let pL := p_k k
    let Rk := R' (d' - k.val)
    have hdisj_ARk : Disjoint A.vars Rk.vars := treeSymAux_disj_row_zero n xs' s hz hA t (lo + mid) (len - mid) _
    have hdisj_LRk : Disjoint (L' k.val).vars Rk.vars := treeDisj n xs' t lo mid len k.val d'
    have hdisj_AL_Rk : Disjoint (SynMultilinearForm.disjMul A (L' k.val) hdisjL).vars Rk.vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hdisj_ARk, hdisj_LRk⟩
    have hdisj_L1_Rk : Disjoint (L' (k.val + 1)).vars Rk.vars := by
      simpa [k, show d' + 1 - (i.val + 1) = d' - i.val by omega] using
        treeDisj n xs' t lo mid len (i.val + 1) (d' + 1)
    have hdisj_add_Rk :
        Disjoint (SynMultilinearForm.add (L' (k.val + 1)) (.disjMul A (L' k.val) hdisjL)).vars Rk.vars := by
      rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_left.mpr ⟨hdisj_L1_Rk, hdisj_AL_Rk⟩
    have hdisj_A_LRk : Disjoint A.vars (SynMultilinearForm.disjMul (L' k.val) Rk hdisj_LRk).vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hdisjL, hdisj_ARk⟩
    have hdisj_tailA : Disjoint (L_A (k.val + 1)).vars Rk.vars := by
      simpa [L_A, Rk, hReq, show d' + 1 - (i.val + 1) = d' - i.val by omega] using
        treeDisj n xsA t lo mid len (i.val + 1) (d' + 1)
    let q := (SynMLEqProof.congrDisjMul hdisj_tailA hdisj_add_Rk pL.1 (.refl Rk)).trans
      ((SynMLEqProof.rightDistrib (L' (k.val + 1)) (.disjMul A (L' k.val) hdisjL) Rk
        hdisj_L1_Rk hdisj_AL_Rk hdisj_add_Rk).trans
      (SynMLEqProof.congrAdd (SynMLEqProof.refl _)
        (SynMLEqProof.mulAssoc A (L' k.val) Rk hdisjL hdisj_AL_Rk hdisj_LRk hdisj_A_LRk)))
    have ha : SynMultilinearForm.disjMul (L_A (k.val + 1)) Rk hdisj_tailA = tailA[i.val]'i.isLt := by
      simp only [tailA, List.getElem_map, hidx1, k]; apply disjMul_ext_prop rfl
      dsimp only [Rk]; rw [show d' - i.val = d' + 1 - (i.val + 1) by omega]
    have hb : SynMultilinearForm.add (.disjMul (L' (k.val + 1)) Rk hdisj_L1_Rk)
        (.disjMul A (.disjMul (L' k.val) Rk hdisj_LRk) hdisj_A_LRk) =
        zipped[i.val]'(hlen_A12 ▸ i.isLt) := by
      dsimp only [zipped]; rw [List.getElem_zipWith]
      have h1e : tail1[i.val]'(by simp [tail1, il1, idxList_length]; omega) =
          SynMultilinearForm.disjMul (L' (k.val + 1)) Rk hdisj_L1_Rk := by
        simp only [tail1, List.getElem_map, hidx1, k]; apply disjMul_ext_prop rfl
        dsimp only [Rk]; rw [show d' + 1 - (i.val + 1) = d' - i.val by omega]
      have h2e : tail2A[i.val]'(by simp [tail2A, tail2, disjMulList_length', il0, idxList_length]; omega) =
          SynMultilinearForm.disjMul A (.disjMul (L' k.val) Rk hdisj_LRk) hdisj_A_LRk := by
        dsimp only [tail2A]; rw [disjMulList_getElem']
        apply disjMul_ext_prop rfl
        simp only [tail2, List.getElem_map, hidx0]; rfl
      rw [h1e, h2e]
    ⟨q.castEq ha hb, by
      erw [SynMLEqProof.size_castEq]; dsimp only [q]
      rw [synML_size_trans, synML_size_congrDisjMul, synML_size_refl, synML_size_trans,
        synML_size_rightDistrib, synML_size_congrAdd, synML_size_refl, synML_size_mulAssoc]
      have hsz := pL.2; omega⟩
  let headForm := SynMultilinearForm.disjMul (L' 0) (R' (d' + 1)) (treeDisj n xs' t lo mid len 0 (d' + 1))
  let pCongr := sumFormsCongr hlen_A12 (fun i => (pTerm i).1)
  let pZip := sumFormsAddZip tail1 tail2A hlen_t12
  let pPull := sumFormsDisjMulLeft A tail2 hdisj_A_tail2
  let pAll := (SynMLEqProof.congrAdd (SynMLEqProof.refl headForm) (pCongr.trans pZip.symm)).trans
    ((SynMLEqProof.addAssoc headForm (sumForms F tail1) (sumForms F tail2A)).symm.trans
    (SynMLEqProof.congrAdd (SynMLEqProof.refl (.add headForm (sumForms F tail1))) pPull.symm))
  have ha_top : SynMultilinearForm.add headForm (sumForms F tailA) =
      treeSymAux n xsA (t + 1) lo len (d' + 1) := by
    rw [treeSymAux_branch n xsA t lo len (d' + 1) hlen]
    dsimp only [idxList]; simp only [List.map_cons, sumForms, Nat.sub_zero]
    congr 1
    · exact disjMul_ext_prop hL0.symm (hReq (d' + 1)).symm
    · dsimp only [tailA, il1]
      exact congrArg (sumForms F) (List.map_congr_left fun k _ => disjMul_ext_prop rfl (hReq (d' + 1 - k)).symm)
  have hdisj_sum_tail2 : Disjoint A.vars (sumForms F tail2).vars := by
    have hv := sumForms_vars_subset F (U := Finset.univ \ A.vars) (fun x hx => by
      have := hdisj_A_tail2 x hx
      intro v hvx; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact Finset.disjoint_right.mp this hvx)
    exact Finset.disjoint_left.mpr fun v hvA hvS => (Finset.mem_sdiff.mp (hv hvS)).2 hvA
  have hb_top : SynMultilinearForm.add (.add headForm (sumForms F tail1))
        (.disjMul A (sumForms F tail2) hdisj_sum_tail2) =
      .add (treeSymAux n xs' (t + 1) lo len (d' + 1))
        (.disjMul A (treeSymAux n xs' (t + 1) lo len d') hdisj_top) := by
    congr 1
    · rw [treeSymAux_branch n xs' t lo len (d' + 1) hlen]
      dsimp only [idxList]; simp only [List.map_cons, sumForms, Nat.sub_zero]; rfl
    · apply disjMul_ext_prop rfl
      rw [treeSymAux_branch n xs' t lo len d' hlen]
  refine ⟨pAll.castEq ha_top hb_top, ?_⟩
  erw [SynMLEqProof.size_castEq]; dsimp only [pAll]
  rw [synML_size_trans, synML_size_congrAdd, synML_size_refl, synML_size_trans, synML_size_symm,
    synML_size_trans, synML_size_symm, synML_size_addAssoc, synML_size_congrAdd, synML_size_refl,
    synML_size_symm]
  have hC := sumFormsCongr_size_le (B + 18) hlen_A12 (fun i => (pTerm i).1) (fun i => (pTerm i).2)
  have hZ := sumFormsAddZip_size_le tail1 tail2A hlen_t12
  have hP := sumFormsDisjMulLeft_size_le A tail2 hdisj_A_tail2
  have hla : tailA.length = d' + 1 := by simp [tailA, il1, idxList_length]
  have hl1 : tail1.length = d' + 1 := by simp [tail1, il1, idxList_length]
  have hl2 : tail2.length = d' + 1 := by simp [tail2, il0, idxList_length]
  have hC' : (sumFormsCongr hlen_A12 (fun i => (pTerm i).1)).size ≤ (d' + 2) * (B + 19) :=
    le_trans hC (by rw [hla])
  rw [hl1] at hZ; rw [hl2] at hP
  nlinarith

private noncomputable def treeExtRightStep {F : Type} [CommRing F] (n : Nat)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s)
    (t lo len d' B : Nat) (hlen : ¬ len ≤ 1) (hs_right : lo + len / 2 ≤ s.val)
    (hdisj_top : Disjoint A.vars (treeSymAux n xs' (t + 1) lo len d').vars)
    (p_k : ∀ k : Fin (d' + 1),
      let mid := len / 2
      have hdisjR : Disjoint A.vars (treeSymAux n xs' t (lo + mid) (len - mid) (d' - k.val)).vars :=
        treeSymAux_disj_row_zero n xs' s hz hA t (lo + mid) (len - mid) (d' - k.val)
      { p : SynMLEqProof F (treeSymAux n (Function.update xs' s A) t (lo + mid) (len - mid) (d' - k.val + 1))
          (.add (treeSymAux n xs' t (lo + mid) (len - mid) (d' - k.val + 1))
            (.disjMul A (treeSymAux n xs' t (lo + mid) (len - mid) (d' - k.val)) hdisjR)) //
        p.size ≤ B }) :
    { p : SynMLEqProof F (treeSymAux n (Function.update xs' s A) (t + 1) lo len (d' + 1))
        (.add (treeSymAux n xs' (t + 1) lo len (d' + 1))
          (.disjMul A (treeSymAux n xs' (t + 1) lo len d') hdisj_top)) //
      p.size ≤ (d' + 3) * (B + 22) + 36 * (d' + 2) + 36 } := by
  let mid := len / 2
  let xsA := Function.update xs' s A
  let L' (k : Nat) := treeSymAux n xs' t lo mid k
  let R_A (k : Nat) := treeSymAux n xsA t (lo + mid) (len - mid) k
  let R' (k : Nat) := treeSymAux n xs' t (lo + mid) (len - mid) k
  have hLeq : ∀ j, treeSymAux n xsA t lo mid j = L' j := fun j =>
    treeSymAux_eq_of_out n xsA xs' s (fun i hi => Function.update_of_ne hi A xs') t _ _ j (Or.inr hs_right)
  have hR0 : R_A 0 = R' 0 := treeSymAux_degZero n xsA xs' t (lo + mid) (len - mid)
  let il0 := idxList 0 (d' + 1)
  let prefA := il0.map fun k =>
    SynMultilinearForm.disjMul (L' k) (R_A (d' + 1 - k)) (by
      have hsub := hLeq k; rw [← hsub]; exact treeDisj n xsA t lo mid len k (d' + 1))
  let pref1 := il0.map fun k =>
    SynMultilinearForm.disjMul (L' k) (R' (d' + 1 - k)) (treeDisj n xs' t lo mid len k (d' + 1))
  let pref2 := il0.map fun k =>
    SynMultilinearForm.disjMul (L' k) (R' (d' - k)) (treeDisj n xs' t lo mid len k d')
  have hdisj_A_pref2 : ∀ x ∈ pref2, Disjoint A.vars x.vars := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_right.mpr
      ⟨treeSymAux_disj_row_zero n xs' s hz hA t lo mid k,
       treeSymAux_disj_row_zero n xs' s hz hA t (lo + mid) (len - mid) (d' - k)⟩
  let pref2A := disjMulList A pref2 hdisj_A_pref2
  let zipped := List.zipWith SynMultilinearForm.add pref1 pref2A
  have hlen_p12 : pref1.length = pref2A.length := by
    simp [pref1, pref2A, pref2, disjMulList_length', il0, idxList_length]
  have hlen_A12 : prefA.length = zipped.length := by
    simp [zipped, prefA, pref1, pref2A, pref2, disjMulList_length', il0, idxList_length]
  let pTerm : ∀ i : Fin prefA.length,
      { p : SynMLEqProof F (prefA[i.val]'i.isLt) (zipped[i.val]'(hlen_A12 ▸ i.isLt)) //
        p.size ≤ B + 22 } := fun i =>
    have hi : i.val < d' + 1 := by simpa [prefA, il0, idxList_length] using i.isLt
    let k : Fin (d' + 1) := ⟨i.val, hi⟩
    have hi0 : i.val < il0.length := by dsimp only [il0]; rw [idxList_length]; exact hi
    have hidx0 : il0[i.val]'hi0 = i.val := by
      simpa [il0] using idxList_getElem 0 (d' + 1) i.val hi0
    let Lk := L' k.val
    let R1 := R' (d' - k.val + 1)
    let R0 := R' (d' - k.val)
    have hdisjR0 : Disjoint A.vars R0.vars := treeSymAux_disj_row_zero n xs' s hz hA t (lo + mid) (len - mid) _
    have hdisjLA : Disjoint Lk.vars A.vars := (treeSymAux_disj_row_zero n xs' s hz hA t lo mid k.val).symm
    have hdisjLR0 : Disjoint Lk.vars R0.vars := treeDisj n xs' t lo mid len k.val d'
    have hdisj_Lk_AR0 : Disjoint Lk.vars (SynMultilinearForm.disjMul A R0 hdisjR0).vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hdisjLA, hdisjLR0⟩
    have hdisj_Lk_R1 : Disjoint Lk.vars R1.vars := by
      simpa [Lk, R1, k, show d' - i.val + 1 = d' + 1 - i.val by omega] using
        treeDisj n xs' t lo mid len i.val (d' + 1)
    have hdisj_Lk_add : Disjoint Lk.vars (SynMultilinearForm.add R1 (.disjMul A R0 hdisjR0)).vars := by
      rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_right.mpr ⟨hdisj_Lk_R1, hdisj_Lk_AR0⟩
    have hdisj_LA_R0 : Disjoint (SynMultilinearForm.disjMul Lk A hdisjLA).vars R0.vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hdisjLR0, hdisjR0⟩
    have hdisj_AL_R0 : Disjoint (SynMultilinearForm.disjMul A Lk hdisjLA.symm).vars R0.vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hdisjR0, hdisjLR0⟩
    have hdisj_A_LR0 : Disjoint A.vars (SynMultilinearForm.disjMul Lk R0 hdisjLR0).vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hdisjLA.symm, hdisjR0⟩
    have hdisj_prefA : Disjoint Lk.vars (R_A (d' - k.val + 1)).vars := by
      simpa [Lk, R_A, hLeq, k, show d' - i.val + 1 = d' + 1 - i.val by omega] using
        treeDisj n xsA t lo mid len i.val (d' + 1)
    let pR := p_k k
    let pMid := (SynMLEqProof.mulAssoc Lk A R0 hdisjLA hdisj_LA_R0 hdisjR0 hdisj_Lk_AR0).symm.trans
      ((SynMLEqProof.congrDisjMul hdisj_LA_R0 hdisj_AL_R0 (SynMLEqProof.mulComm Lk A hdisjLA) (.refl R0)).trans
      (SynMLEqProof.mulAssoc A Lk R0 hdisjLA.symm hdisj_AL_R0 hdisjLR0 hdisj_A_LR0))
    let q := (SynMLEqProof.congrDisjMul hdisj_prefA hdisj_Lk_add (.refl Lk) pR.1).trans
      ((SynMLEqProof.leftDistrib Lk R1 (.disjMul A R0 hdisjR0) hdisj_Lk_R1 hdisj_Lk_AR0 hdisj_Lk_add).trans
      (SynMLEqProof.congrAdd (SynMLEqProof.refl _) pMid))
    have ha : SynMultilinearForm.disjMul Lk (R_A (d' - k.val + 1)) hdisj_prefA = prefA[i.val]'i.isLt := by
      simp only [prefA, List.getElem_map, hidx0, k]; apply disjMul_ext_prop rfl
      rw [show d' - i.val + 1 = d' + 1 - i.val by omega]
    have hb : SynMultilinearForm.add (.disjMul Lk R1 hdisj_Lk_R1)
        (.disjMul A (.disjMul Lk R0 hdisjLR0) hdisj_A_LR0) =
        zipped[i.val]'(hlen_A12 ▸ i.isLt) := by
      dsimp only [zipped]; rw [List.getElem_zipWith]
      have h1e : pref1[i.val]'(by simp [pref1, il0, idxList_length]; omega) =
          SynMultilinearForm.disjMul Lk R1 hdisj_Lk_R1 := by
        simp only [pref1, List.getElem_map, hidx0]; apply disjMul_ext_prop rfl
        dsimp only [R1]; rw [show d' + 1 - i.val = d' - i.val + 1 by omega]
      have h2e : pref2A[i.val]'(by simp [pref2A, pref2, disjMulList_length', il0, idxList_length]; omega) =
          SynMultilinearForm.disjMul A (.disjMul Lk R0 hdisjLR0) hdisj_A_LR0 := by
        dsimp only [pref2A]; rw [disjMulList_getElem']
        apply disjMul_ext_prop rfl
        simp only [pref2, List.getElem_map, hidx0]; rfl
      rw [h1e, h2e]
    ⟨q.castEq ha hb, by
      erw [SynMLEqProof.size_castEq]; dsimp only [q, pMid]
      rw [synML_size_trans, synML_size_congrDisjMul, synML_size_refl, synML_size_trans,
        synML_size_leftDistrib, synML_size_congrAdd, synML_size_refl, synML_size_trans, synML_size_symm,
        synML_size_mulAssoc, synML_size_trans, synML_size_congrDisjMul, synML_size_mulComm,
        synML_size_refl, synML_size_mulAssoc]
      have hsz := pR.2; omega⟩
  let lastForm := SynMultilinearForm.disjMul (L' (d' + 1)) (R' 0)
    (by simpa [Nat.sub_self] using treeDisj n xs' t lo mid len (d' + 1) (d' + 1))
  let pSnocA := sumFormsSnoc lastForm prefA
  let pCongr := sumFormsCongr hlen_A12 (fun i => (pTerm i).1)
  let pZip := sumFormsAddZip pref1 pref2A hlen_p12
  let pSwap := addSwapMid (sumForms F pref1) (sumForms F pref2A) lastForm
  let pSnoc1 := sumFormsSnoc lastForm pref1
  let pPull := sumFormsDisjMulLeft A pref2 hdisj_A_pref2
  let pAll := pSnocA.trans
    ((SynMLEqProof.congrAdd (pCongr.trans pZip.symm) (SynMLEqProof.refl lastForm)).trans
    (pSwap.1.trans (SynMLEqProof.congrAdd pSnoc1.symm pPull.symm)))
  have ha_top : sumForms F (prefA ++ [lastForm]) = treeSymAux n xsA (t + 1) lo len (d' + 1) := by
    rw [treeSymAux_branch n xsA t lo len (d' + 1) hlen]
    rw [idxList_snoc 0 (d' + 1), List.map_append, List.map_singleton, Nat.zero_add]
    refine congrArg (sumForms F) (congrArg₂ (· ++ ·) ?_ (congrArg (· :: []) ?_))
    · dsimp only [prefA, il0]; exact List.map_congr_left fun k _ => disjMul_ext_prop (hLeq k).symm rfl
    · dsimp only [lastForm]
      exact disjMul_ext_prop (hLeq (d' + 1)).symm (by rw [Nat.sub_self]; exact hR0.symm)
  have hdisj_sum_pref2 : Disjoint A.vars (sumForms F pref2).vars := by
    have hv := sumForms_vars_subset F (U := Finset.univ \ A.vars) (fun x hx => by
      have := hdisj_A_pref2 x hx
      intro v hvx; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact Finset.disjoint_right.mp this hvx)
    exact Finset.disjoint_left.mpr fun v hvA hvS => (Finset.mem_sdiff.mp (hv hvS)).2 hvA
  have hb_top : SynMultilinearForm.add (sumForms F (pref1 ++ [lastForm]))
        (.disjMul A (sumForms F pref2) hdisj_sum_pref2) =
      .add (treeSymAux n xs' (t + 1) lo len (d' + 1))
        (.disjMul A (treeSymAux n xs' (t + 1) lo len d') hdisj_top) := by
    congr 1
    · rw [treeSymAux_branch n xs' t lo len (d' + 1) hlen]
      rw [idxList_snoc 0 (d' + 1), List.map_append, List.map_singleton, Nat.zero_add]
      refine congrArg (sumForms F) (congrArg (pref1 ++ ·) (congrArg (· :: []) ?_))
      dsimp only [lastForm]; exact disjMul_ext_prop rfl (by rw [Nat.sub_self])
    · apply disjMul_ext_prop rfl
      rw [treeSymAux_branch n xs' t lo len d' hlen]
  refine ⟨pAll.castEq ha_top hb_top, ?_⟩
  erw [SynMLEqProof.size_castEq]; dsimp only [pAll]
  rw [synML_size_trans, synML_size_trans, synML_size_congrAdd, synML_size_trans, synML_size_symm,
    synML_size_refl, synML_size_trans, synML_size_congrAdd, synML_size_symm, synML_size_symm]
  have hS1 := sumFormsSnoc_size_le lastForm prefA
  have hC := sumFormsCongr_size_le (B + 22) hlen_A12 (fun i => (pTerm i).1) (fun i => (pTerm i).2)
  have hZ := sumFormsAddZip_size_le pref1 pref2A hlen_p12
  have hSw := pSwap.2
  have hS2 := sumFormsSnoc_size_le lastForm pref1
  have hP := sumFormsDisjMulLeft_size_le A pref2 hdisj_A_pref2
  have hpa : prefA.length = d' + 1 := by simp [prefA, il0, idxList_length]
  have hp1 : pref1.length = d' + 1 := by simp [pref1, il0, idxList_length]
  have hp2 : pref2.length = d' + 1 := by simp [pref2, il0, idxList_length]
  have hC' : (sumFormsCongr hlen_A12 (fun i => (pTerm i).1)).size ≤ (d' + 2) * (B + 23) :=
    le_trans hC (by rw [hpa])
  rw [hpa] at hS1; rw [hp1] at hZ hS2; rw [hp2] at hP
  nlinarith

private noncomputable def treeSymAux_extract {F : Type} [CommRing F] (n : Nat)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) (s : Fin (n + 1))
    (hz : xs' s = .zero) (A : SynMultilinearForm F ((n + 1) * n)) (hA : A.vars ⊆ rowVars n s) :
    ∀ (t lo len d' : Nat), len ≤ 2 ^ t → lo ≤ s.val → s.val < lo + len → d' ≤ n →
      let hdisj : Disjoint A.vars (treeSymAux n xs' t lo len d').vars :=
        treeSymAux_disj_row_zero n xs' s hz hA t lo len d'
      { p : SynMLEqProof F (treeSymAux n (Function.update xs' s A) t lo len (d' + 1))
          (.add (treeSymAux n xs' t lo len (d' + 1))
            (.disjMul A (treeSymAux n xs' t lo len d') hdisj)) //
        p.size ≤ treeExtPSize n t }
  | 0, lo, len, d', ht, hlo, hhi, _ =>
      have hlen : len ≤ 1 := by simpa using ht
      let res := treeLeaf_extract n xs' s hz A hA lo len d' hlo hhi hlen
        (treeSymAux_disj_row_zero n xs' s hz hA 0 lo len d')
      ⟨res.1, le_trans res.2 (by
        dsimp only [treeExtPSize]
        exact le_trans (by decide : 12 ≤ 60) (Nat.le_mul_of_pos_right 60 (Nat.pow_pos (by omega))))⟩
  | t + 1, lo, len, d', ht, hlo, hhi, hd' =>
      if hlen : len ≤ 1 then
        have hdisj_leaf : Disjoint A.vars (treeLeaf n xs' lo len d').vars := by
          rw [← treeSymAux_le1 n xs' t lo len d' hlen]
          exact treeSymAux_disj_row_zero n xs' s hz hA (t + 1) lo len d'
        let res := treeLeaf_extract n xs' s hz A hA lo len d' hlo hhi hlen hdisj_leaf
        have ha : treeLeaf n (Function.update xs' s A) lo len (d' + 1) =
            treeSymAux n (Function.update xs' s A) (t + 1) lo len (d' + 1) :=
          (treeSymAux_le1 n (Function.update xs' s A) t lo len (d' + 1) hlen).symm
        have hb : SynMultilinearForm.add (treeLeaf n xs' lo len (d' + 1))
              (.disjMul A (treeLeaf n xs' lo len d') hdisj_leaf) =
            .add (treeSymAux n xs' (t + 1) lo len (d' + 1))
              (.disjMul A (treeSymAux n xs' (t + 1) lo len d')
                (treeSymAux_disj_row_zero n xs' s hz hA (t + 1) lo len d')) := by
          congr 1
          · exact (treeSymAux_le1 n xs' t lo len (d' + 1) hlen).symm
          · exact disjMul_ext_prop rfl (treeSymAux_le1 n xs' t lo len d' hlen).symm
        ⟨res.1.castEq ha hb, by
          erw [SynMLEqProof.size_castEq]
          dsimp only [treeExtPSize]
          exact le_trans res.2
            (le_trans (by decide : 12 ≤ 60) (Nat.le_mul_of_pos_right 60 (Nat.pow_pos (by omega))))⟩
      else
        let mid := len / 2
        have hmid_le : mid ≤ 2 ^ t := by dsimp only [mid]; rw [Nat.pow_succ] at ht; omega
        have hrem_le : len - mid ≤ 2 ^ t := by dsimp only [mid]; rw [Nat.pow_succ] at ht; omega
        if hs_left : s.val < lo + mid then
          let res := treeExtLeftStep n xs' s hz A hA t lo len d' (treeExtPSize n t) hlen hs_left
            (treeSymAux_disj_row_zero n xs' s hz hA (t + 1) lo len d')
            (fun k => treeSymAux_extract n xs' s hz A hA t lo mid k.val hmid_le hlo hs_left (by omega))
          ⟨res.1, le_trans res.2 (by
            let B := treeExtPSize n t
            have h16 : n + 4 ≤ (n + 4) ^ (t + 2) := Nat.le_self_pow (by omega : t + 2 ≠ 0) (n + 4)
            have hB : B = 60 * (n + 4) ^ (t + 2) := rfl
            have htail : 18 * (d' + 3) + 28 * (d' + 2) + 20 ≤ B := by omega
            have hm : (d' + 3) * B ≤ (n + 3) * B := Nat.mul_le_mul_right B (by omega)
            have hstep : (d' + 3) * (B + 18) + 28 * (d' + 2) + 20 ≤ (n + 4) * B := by
              rw [Nat.mul_add, show (n + 4) * B = (n + 3) * B + B by ring]; omega
            have hB1 : (n + 4) * B = treeExtPSize n (t + 1) := by
              dsimp only [B, treeExtPSize]; rw [Nat.pow_succ]; ring
            exact hB1 ▸ hstep)⟩
        else
          have hs_right : lo + mid ≤ s.val := by omega
          let res := treeExtRightStep n xs' s hz A hA t lo len d' (treeExtPSize n t) hlen hs_right
            (treeSymAux_disj_row_zero n xs' s hz hA (t + 1) lo len d')
            (fun k => treeSymAux_extract n xs' s hz A hA t (lo + mid) (len - mid) (d' - k.val)
              hrem_le hs_right (by dsimp only [mid] at hs_right ⊢; omega) (by omega))
          ⟨res.1, le_trans res.2 (by
            let B := treeExtPSize n t
            have h16 : n + 4 ≤ (n + 4) ^ (t + 2) := Nat.le_self_pow (by omega : t + 2 ≠ 0) (n + 4)
            have hB : B = 60 * (n + 4) ^ (t + 2) := rfl
            have htail : 22 * (d' + 3) + 36 * (d' + 2) + 36 ≤ B := by omega
            have hm : (d' + 3) * B ≤ (n + 3) * B := Nat.mul_le_mul_right B (by omega)
            have hstep : (d' + 3) * (B + 22) + 36 * (d' + 2) + 36 ≤ (n + 4) * B := by
              rw [Nat.mul_add, show (n + 4) * B = (n + 3) * B + B by ring]; omega
            have hB1 : (n + 4) * B = treeExtPSize n (t + 1) := by
              dsimp only [B, treeExtPSize]; rw [Nat.pow_succ]; ring
            exact hB1 ▸ hstep)⟩

private theorem lt_pow_log2_succ (m : Nat) : m < 2 ^ (m.log2 + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rw [Nat.log2_def]
      split_ifs with h
      · have hdiv : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
        have hrec := ih (m / 2) hdiv
        rw [Nat.pow_succ]; omega
      · simp; omega

private theorem log2_le_of_lt_pow_succ : ∀ (k m : Nat), m < 2 ^ (k + 1) → m.log2 ≤ k
  | 0, m, hm => by
      rw [Nat.log2_def]
      split_ifs with h
      · simp at hm; omega
      · omega
  | k + 1, m, hm => by
      rw [Nat.log2_def]
      split_ifs with h
      · rw [Nat.pow_succ] at hm
        have := log2_le_of_lt_pow_succ k (m / 2) (by omega)
        omega
      · omega

/-- Binary-tree depth `⌊log₂(n + 1)⌋ + 1` used by the general-ring `SymOracle`. -/
def treeHeight (n : Nat) : Nat := Nat.log2 (n + 1) + 1

private theorem len_le_two_pow_treeHeight (n : Nat) : n + 1 ≤ 2 ^ treeHeight n :=
  Nat.le_of_lt (lt_pow_log2_succ (n + 1))

/-- Quasipolynomial size bound `60 * (16 * (n + 4)) ^ (treeHeight n + 2)` (`n^{O(log n)}`)
of the balanced binary-tree `SymOracle` over any commutative ring. -/
def treeSymBound (n : Nat) : Nat := 60 * (16 * (n + 4)) ^ (treeHeight n + 2)

/-- **Balanced Binary-Tree Convolution `SymOracle` Over Any `[CommRing F]`:**
builds `e_d(x_0, ..., x_n)` in size `n^{O(log n)}` with zero-constant extraction (`c = 0`),
requiring no field division and no distinct interpolation points. -/
noncomputable def treeSymOracle (F : Type) [CommRing F] (n : Nat) :
    SymOracle F n (treeSymBound n) where
  sym xs d := treeSymAux n xs (treeHeight n) 0 (n + 1) d
  sym_vars xs d := treeSymAux_vars_active n xs (treeHeight n) 0 (n + 1) d
  sym_size_le xs d hd hsz := by
    refine le_trans (treeSymAux_size_le n xs hsz (treeHeight n) 0 (n + 1) d hd) ?_
    dsimp only [treeFSize, treeSymBound]
    have h1 : 16 * (n + 2) + 1 ≤ 16 * (n + 4) := by omega
    have h2 : 4 * (n + 2) ≤ 16 * (n + 4) := by omega
    have hpow : (4 * (n + 2)) ^ treeHeight n ≤ (16 * (n + 4)) ^ treeHeight n := Nat.pow_le_pow_left h2 _
    have hmul : (16 * (n + 2) + 1) * (4 * (n + 2)) ^ treeHeight n ≤
        (16 * (n + 4)) ^ (treeHeight n + 1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul h1 hpow
    have hgrow : (16 * (n + 4)) ^ (treeHeight n + 1) ≤ (16 * (n + 4)) ^ (treeHeight n + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans hmul (le_trans hgrow (Nat.le_mul_of_pos_left _ (by decide)))
  sym_all_zero d hd1 hd2 := by
    let p := treeSym_allZero (F := F) n (treeHeight n) 0 (n + 1) d hd1 hd2
    have hpow : 1 ≤ (16 * (n + 4)) ^ (treeHeight n + 1) := Nat.one_le_pow _ _ (by omega)
    have hbd : treeZeroPSize n (treeHeight n) ≤ treeSymBound n := by
      dsimp only [treeZeroPSize, treeSymBound]
      rw [Nat.pow_succ (16 * (n + 4)) (treeHeight n + 1)]
      nlinarith
    exact ⟨p.1, le_trans p.2 hbd⟩
  sym_all_one := by
    let p := treeSym_allOne_eq (F := F) n (treeHeight n) 0 (n + 1) (len_le_two_pow_treeHeight n) (by omega)
    have hbd : treeOneEqPSize n (treeHeight n) ≤ treeSymBound n := by
      dsimp only [treeOneEqPSize, treeSymBound]
      exact Nat.mul_le_mul_right _ (by decide)
    exact ⟨p.1, le_trans p.2 hbd⟩
  sym_row_extract xs' s hz _hrow' _hsz' d' hd' := by
    refine ⟨0, fun A hrowA _ => ?_⟩
    let X := treeSymAux n xs' (treeHeight n) 0 (n + 1) d'
    let Y := treeSymAux n xs' (treeHeight n) 0 (n + 1) (n + 1)
    have hdisj0 : Disjoint A.vars X.vars :=
      treeSymAux_disj_row_zero n xs' s hz hrowA (treeHeight n) 0 (n + 1) d'
    have hres := treeSymAux_extract n xs' s hz A hrowA (treeHeight n) 0 (n + 1) d'
      (len_le_two_pow_treeHeight n) (Nat.zero_le _) (by have := s.isLt; omega) hd'
    have hdisj_top : Disjoint A.vars (SynMultilinearForm.add X (.smul (0 : F) Y)).vars := by
      rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul]
      exact Finset.disjoint_union_right.mpr
        ⟨hdisj0, treeSymAux_disj_row_zero n xs' s hz hrowA (treeHeight n) 0 (n + 1) (n + 1)⟩
    let pZero : SynMLEqProof F X (.add X (.smul (0 : F) Y)) :=
      (SynMLEqProof.addZero X).symm.trans
        (SynMLEqProof.congrAdd (SynMLEqProof.refl X) (SynMLEqProof.zeroSmul Y).symm)
    let pBridge : SynMLEqProof F (.disjMul A X hdisj0) (.disjMul A (.add X (.smul (0 : F) Y)) hdisj_top) :=
      SynMLEqProof.congrDisjMul hdisj0 hdisj_top (SynMLEqProof.refl A) pZero
    let pFull := hres.1.trans (SynMLEqProof.congrAdd (SynMLEqProof.refl _) pBridge)
    refine ⟨pFull, ?_⟩
    dsimp only [pFull, pBridge, pZero]
    simp only [SynMLEqProof.size, SynMLEqProof.addZero]
    have h1 : treeExtPSize n (treeHeight n) = 60 * (n + 4) ^ (treeHeight n + 2) := rfl
    have h2 : treeSymBound n = 60 * (16 * (n + 4)) ^ (treeHeight n + 2) := rfl
    have hth : 3 ≤ treeHeight n + 2 := by dsimp only [treeHeight]; omega
    have h16 : (16 : Nat) ^ (treeHeight n + 2) ≥ 16 ^ 3 :=
      Nat.pow_le_pow_right (by decide : 0 < 16) hth
    have hmul : (16 * (n + 4)) ^ (treeHeight n + 2) = 16 ^ (treeHeight n + 2) * (n + 4) ^ (treeHeight n + 2) :=
      Nat.mul_pow _ _ _
    have hp := hres.2
    have hpow : 1 ≤ (n + 4) ^ (treeHeight n + 2) := Nat.pow_pos (by omega)
    nlinarith only [h1, h2, h16, hmul, hp, hpow]

/-- **Raz–Tzameret General-Ring Quasipolynomial `fMC` Upper Bound (`n^{O(log n)}`):**
over EVERY commutative ring `F` (including all finite fields `GF(2)`, `GF(p)`, `ZMod m`),
`fMC_F` refutes `phpCNF n` in extension-free formula size `≤ 2000 * (n + 4) ^ 4 * (treeSymBound n + n + 4)`. -/
theorem fmc_quasipoly_php_all_rings (F : Type) [CommRing F] (n : Nat) :
    ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)),
      π.size ≤ 2000 * (n + 4) ^ 4 * (treeSymBound n + n + 4) :=
  let res := php_refute_from_oracle (treeSymOracle F n)
  ⟨res.1, res.2⟩

private theorem not_pSimulates_fmc_of_php_lb (F : Type) [Field F] {S : CNFProofSystem}
    (hS : ∀ n : Nat, ∀ π : S.Proof (phpCNF n),
      2 ^ (n / 8) ≤ 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * S.size π) :
    ¬ PSimulates S (fmcCNFSystem F) := by
  intro ⟨c, k, hsim⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : Nat, 4 * c ≤ 2 ^ C0 := ⟨4 * c, Nat.le_of_lt Nat.lt_two_pow_self⟩
  let A : Nat := 25 * (2 * k + C0 + 14)
  obtain ⟨M, hM2, hMdom⟩ := exp_dominates_poly 2 A
  let n : Nat := 2 ^ (M + 3)
  obtain ⟨πT, hπT⟩ := fmc_quasipoly_php_all_rings F n
  obtain ⟨πS, hπS⟩ := hsim (π := πT)
  have hdiv8 : n / 8 = 2 ^ M := by
    have : n = 2 ^ M * 8 := by dsimp only [n]; rw [Nat.pow_add]
    rw [this]; exact Nat.mul_div_cancel _ (by omega)
  have hn_lt : n + 1 < 2 ^ (M + 4) := by
    have h8 : 1 < 2 ^ (M + 3) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ M + 3))
    calc n + 1 = 2 ^ (M + 3) + 1 := rfl
      _ < 2 ^ (M + 3) + 2 ^ (M + 3) := Nat.add_lt_add_left h8 _
      _ = 2 ^ (M + 4) := by rw [← Nat.mul_two, ← Nat.pow_succ]
  have hlog : treeHeight n ≤ M + 4 := by
    have hle := log2_le_of_lt_pow_succ (M + 3) (n + 1) hn_lt
    dsimp only [treeHeight]; omega
  have hn4 : n + 4 ≤ 2 ^ (M + 4) := by
    have h4 : 4 ≤ 2 ^ (M + 3) :=
      le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ M + 3))
    calc n + 4 = 2 ^ (M + 3) + 4 := rfl
      _ ≤ 2 ^ (M + 3) + 2 ^ (M + 3) := Nat.add_le_add_left h4 _
      _ = 2 ^ (M + 4) := by rw [← Nat.mul_two, ← Nat.pow_succ]
  have h16n4 : 16 * (n + 4) ≤ 2 ^ (M + 8) := by
    have : 2 ^ (M + 8) = 16 * 2 ^ (M + 4) := by rw [show M + 8 = (M + 4) + 4 by omega, Nat.pow_add]; ring
    rw [this]; exact Nat.mul_le_mul_left 16 hn4
  have hsym_bd : treeSymBound n ≤ 2 ^ ((M + 8) * (M + 6) + 6) := by
    dsimp only [treeSymBound]
    have h60 : 60 ≤ 2 ^ 6 := by decide
    have hpow1 : (16 * (n + 4)) ^ (treeHeight n + 2) ≤ (2 ^ (M + 8)) ^ (M + 6) :=
      le_trans (Nat.pow_le_pow_left h16n4 _) (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (by omega))
    calc 60 * (16 * (n + 4)) ^ (treeHeight n + 2)
        ≤ 2 ^ 6 * (2 ^ (M + 8)) ^ (M + 6) := Nat.mul_le_mul h60 hpow1
      _ = 2 ^ ((M + 8) * (M + 6) + 6) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm 6]
  have hcnf : cnfSize (phpCNF n) ≤ 4 * (n + 2) ^ 3 := cnfSize_phpCNF_le n
  have hn2 : n + 2 ≤ 2 ^ (M + 4) := by omega
  have hextra : (n + 1) * n + cnfSize (phpCNF n) + 2 ≤ 2 ^ (3 * (M + 5)) := by
    have h3 : (n + 2) ^ 3 ≤ (2 ^ (M + 4)) ^ 3 := Nat.pow_le_pow_left hn2 3
    have hmul : (n + 1) * n ≤ (n + 2) ^ 3 := by
      have hsq : (n + 1) * n ≤ (n + 2) ^ 2 := by nlinarith only [Nat.zero_le n]
      exact le_trans hsq (Nat.pow_le_pow_right (by omega : 0 < n + 2) (by omega : 2 ≤ 3))
    have hsum : (n + 1) * n + cnfSize (phpCNF n) + 2 ≤ 6 * (2 ^ (M + 4)) ^ 3 := by nlinarith only [hcnf, h3, hmul]
    have h8 : 6 ≤ 2 ^ 3 := by decide
    calc (n + 1) * n + cnfSize (phpCNF n) + 2
        ≤ 2 ^ 3 * (2 ^ (M + 4)) ^ 3 := le_trans hsum (Nat.mul_le_mul_right _ h8)
      _ = 2 ^ (3 * (M + 5)) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have hpiT_bd : (fmcCNFSystem F).size πT + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 2 ^ (2 * (M + 10) ^ 2) := by
    have h2000 : 2000 ≤ 2 ^ 11 := by decide
    have h4pow : (n + 4) ^ 4 ≤ (2 ^ (M + 4)) ^ 4 := Nat.pow_le_pow_left hn4 4
    have hsym_plus : treeSymBound n + n + 4 ≤ 2 ^ ((M + 8) * (M + 6) + 7) := by
      have hn_sm : n + 4 ≤ 2 ^ ((M + 8) * (M + 6) + 6) :=
        le_trans hn4 (Nat.pow_le_pow_right (by decide) (by nlinarith only))
      rw [Nat.pow_succ]; omega
    have hpi_le : (fmcCNFSystem F).size πT ≤ 2 ^ (4 * (M + 4) + (M + 8) * (M + 6) + 18) := by
      calc (fmcCNFSystem F).size πT
          ≤ 2000 * (n + 4) ^ 4 * (treeSymBound n + n + 4) := hπT
        _ ≤ 2 ^ 11 * (2 ^ (M + 4)) ^ 4 * 2 ^ ((M + 8) * (M + 6) + 7) :=
            Nat.mul_le_mul (Nat.mul_le_mul h2000 h4pow) hsym_plus
        _ = 2 ^ (4 * (M + 4) + (M + 8) * (M + 6) + 18) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hexp1 : 4 * (M + 4) + (M + 8) * (M + 6) + 18 + 1 ≤ 2 * (M + 10) ^ 2 := by nlinarith only
    have hexp2 : 3 * (M + 5) + 1 ≤ 2 * (M + 10) ^ 2 := by nlinarith only
    have hA_le : (fmcCNFSystem F).size πT ≤ 2 ^ (2 * (M + 10) ^ 2 - 1) :=
      le_trans hpi_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hB_le : cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 2 ^ (2 * (M + 10) ^ 2 - 1) :=
      le_trans (by omega) (le_trans hextra (Nat.pow_le_pow_right (by decide) (by omega)))
    have hhalf : 2 * 2 ^ (2 * (M + 10) ^ 2 - 1) = 2 ^ (2 * (M + 10) ^ 2) := by
      have hpos : 1 ≤ 2 * (M + 10) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega
  have hRHS_bd : 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * S.size πS < 2 ^ (2 ^ M) := by
    have hS1 : S.size πS ≤ c * (2 ^ (2 * (M + 10) ^ 2)) ^ k :=
      le_trans hπS (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hpiT_bd k))
    have hhex : ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 ≤ (2 ^ (3 * (M + 5))) ^ 3 :=
      Nat.pow_le_pow_left hextra 3
    have hmain : 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * S.size πS ≤
        2 ^ (C0 + 9 * (M + 5) + 2 * k * (M + 10) ^ 2) := by
      calc 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * S.size πS
          ≤ (4 * c) * ((2 ^ (3 * (M + 5))) ^ 3 * (2 ^ (2 * (M + 10) ^ 2)) ^ k) := by
            have h4c := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hhex hS1)
            calc 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * S.size πS
                = 4 * (((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * S.size πS) := Nat.mul_assoc _ _ _
              _ ≤ 4 * ((2 ^ (3 * (M + 5))) ^ 3 * (c * (2 ^ (2 * (M + 10) ^ 2)) ^ k)) := h4c
              _ = (4 * c) * ((2 ^ (3 * (M + 5))) ^ 3 * (2 ^ (2 * (M + 10) ^ 2)) ^ k) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ 2 ^ C0 * (2 ^ (9 * (M + 5)) * 2 ^ (2 * k * (M + 10) ^ 2)) := by
            have h33 : (3 : Nat) * 3 = 9 := rfl
            have ha : (2 ^ (3 * (M + 5))) ^ 3 = 2 ^ (9 * (M + 5)) := by
              rw [← Nat.pow_mul, Nat.mul_right_comm, h33]
            have hb : (2 ^ (2 * (M + 10) ^ 2)) ^ k = 2 ^ (2 * k * (M + 10) ^ 2) := by
              rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm ((M + 10) ^ 2) k, ← Nat.mul_assoc]
            rw [ha, hb]
            exact Nat.mul_le_mul_right _ hC0
        _ = 2 ^ (C0 + 9 * (M + 5) + 2 * k * (M + 10) ^ 2) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc]
    have hexp_lt : C0 + 9 * (M + 5) + 2 * k * (M + 10) ^ 2 < 2 ^ M := by
      have hM25 : M + 10 ≤ 5 * (M + 2) := by omega
      have hm10 : (M + 10) ^ 2 ≤ 25 * (M + 2) ^ 2 := by
        calc (M + 10) ^ 2 ≤ (5 * (M + 2)) ^ 2 := Nat.pow_le_pow_left hM25 2
          _ = 25 * (M + 2) ^ 2 := by ring
      have hM2_pos : 1 ≤ 25 * (M + 2) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      have hC0_bd : C0 ≤ C0 * (25 * (M + 2) ^ 2) := Nat.le_mul_of_pos_right C0 hM2_pos
      have h9M_bd : 9 * (M + 5) ≤ 14 * (25 * (M + 2) ^ 2) := by nlinarith only [hM2]
      have hk_bd : 2 * k * (M + 10) ^ 2 ≤ 2 * k * (25 * (M + 2) ^ 2) := Nat.mul_le_mul_left (2 * k) hm10
      have hsum_A : C0 * (25 * (M + 2) ^ 2) + 14 * (25 * (M + 2) ^ 2) + 2 * k * (25 * (M + 2) ^ 2) =
          A * (M + 2) ^ 2 := by
        dsimp only [A]; ring
      have h1 : C0 + 9 * (M + 5) + 2 * k * (M + 10) ^ 2 ≤ A * (M + 2) ^ 2 := by omega
      exact lt_of_le_of_lt h1 hMdom
    exact lt_of_le_of_lt hmain (Nat.pow_lt_pow_right (by decide) hexp_lt)
  have hlb := hS n πS
  rw [hdiv8] at hlb
  exact absurd (lt_of_le_of_lt hlb hRHS_bd) (lt_irrefl _)

/-- **Strict Algebraic Separation Over Every Field (`{NS_F, PC_F} ⊊_p fMC_F`):**
over every `[Field F]`, `fMC_F` strictly `p`-simulates algebraic Nullstellensatz (`algNSCNFSystem F`),
core Polynomial Calculus (`AlgebraicProofCore.pcCNFSystem F`), and `PolynomialCalculusPHP`
(`PNP.PolynomialCalculusPHP.pcCNFSystem F`), matching Raz–Tzameret (*APAL* 2008). -/
theorem ns_pc_strictly_below_fmc_all_fields (F : Type) [Field F] :
    StrictPSimulates (fmcCNFSystem F) (AlgebraicProofCore.algNSCNFSystem F) ∧
    StrictPSimulates (fmcCNFSystem F) (AlgebraicProofCore.pcCNFSystem F) ∧
    StrictPSimulates (fmcCNFSystem F) (PNP.PolynomialCalculusPHP.pcCNFSystem F) := by
  refine ⟨⟨fmc_p_simulates_algNS F, not_pSimulates_fmc_of_php_lb F (algNS_php_exponential_size_lb F)⟩,
    ⟨fmc_p_simulates_pc F, not_pSimulates_fmc_of_php_lb F fun n π => ?_⟩,
    ⟨fmc_p_simulates_polyCalcPHP F, not_pSimulates_fmc_of_php_lb F fun n π => ?_⟩⟩
  · have hlb := algCorePC_php_exponential_size_lb F n π
    have hdiv : 2 ^ (n / 8) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 8)
    have hmul : 1 ≤ 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 := by
      have : 1 ≤ ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    exact le_trans (le_trans hdiv hlb) (Nat.le_mul_of_pos_left _ hmul)
  · have hlb := PNP.RazborovPCPHPLowerBound.pc_php_exponential_monomial_size_lower_bound F n π
    have hdiv : 2 ^ (n / 8) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 8)
    have hsz : π.monomialCount ≤ (PNP.PolynomialCalculusPHP.pcCNFSystem F).size π := π.monomialCount_le_size
    have hmul : 1 ≤ 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 := by
      have : 1 ≤ ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    exact le_trans (le_trans hdiv (le_trans hlb hsz)) (Nat.le_mul_of_pos_left _ hmul)

end PNP.RazTzameretMultilinearPHPProof
