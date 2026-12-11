/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.DynamicSemiAlgGHP02Core
import PNP.MaltsevLinearCSPSeparations

/-!
# Sparse Duals, Shared Boolean-Product Engine, & `𝔽₂` Gaussian Elimination (`Atserias15 Thm 1`)

Develops the sparse left-kernel dual engine, shared multilinear Boolean-product (`signedProd`)
derivation machinery, and polynomial-size `LS_{w+2}` refutations over `𝔽₂` from Albert Atserias
(*A Note on Semi-Algebraic Proofs and Gaussian Elimination over Prime Fields*,
`https://arxiv.org/abs/1502.03974`):

1. **Sparse Gaussian-Elimination Left-Kernel Dual (`Section 1`):**
   - `field_inconsistent_has_dual_sparse`: over any `[Field F]`, every inconsistent `m × n`
     linear system `A x = b` admits a dual certificate `u` with `uᵀ A = 0`, `uᵀ b = 1`, and
     support `|{i | u i ≠ 0}| ≤ n + 1` (covering `n = 0` and `n = 1`).

2. **Shared Multilinear Boolean-Product Engine (`Section 2`):**
   - `signedFactor`, `signedProd`, `extMulSignedList`, `extMulEqBySignedList`,
     `extSignedProd`, `extSignedProdEqZeroOfClause`, `extVarValMulSignedProdZero`, `extClauseAx`,
     and `extSumEqIdxs`, shared uniformly across both `𝔽₂` and `𝔽_p` proofs.

3. **`𝔽₂` Linear Systems (`Section 3`, `Atserias15 Lemmas 3–4 & Theorem 1`):**
   - `allSignedLists`, `atserias15_lemma_3`, `atserias15_lemma_4`, and
     `atserias15_theorem_1_f2`: every unsatisfiable bounded-weight `𝔽₂` linear CNF
     `f2LinearSystemCNF A b` (row weight `≤ w`) has an explicit `DynamicSemiAlgCNFProof (w + 2)`
     refutation of steps `≤ 10^3 * (n + 2)^7 * (2^w)^3` and size
     `≤ 10^5 * (n + 2)^11 * (2^w)^7` via DAG `GHP02 Lemma 5.1` (`LS₃`).
-/

namespace PNP.AtseriasF2GaussianCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (xorList parityClausesAux parityClausesAux_eval)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff)
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le)
open PNP.MaltsevLinearCSPSeparations (field_inconsistent_has_dual)
open PNP.DynamicSemiAlgProofCore
open PNP.DynamicSemiAlgGHP02Core

/-! ## Section 1: Sparse Left-Kernel Duals Over Any Field -/

private theorem field_homog_kernel_exists {F : Type} [Field F] [DecidableEq F] :
    ∀ (r k : Nat) (M : Fin k → Fin r → F), r < k →
      ∃ w : Fin k → F, (∃ i₀ : Fin k, w i₀ ≠ 0) ∧
        ∀ j : Fin r, ∑ i : Fin k, w i * M i j = 0
  | 0, k, _, hk => by
      let i0 : Fin k := ⟨0, hk⟩
      refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, fun j => j.elim0⟩
  | r + 1, k, M, hk => by
      by_cases hex : ∃ p : Fin k, M p 0 ≠ 0
      · obtain ⟨p, hp0⟩ := hex
        match k with
        | 0 => exact False.elim (Nat.not_lt_zero _ hk)
        | m + 1 =>
            let M' : Fin m → Fin r → F := fun q j =>
              M (p.succAbove q) j.succ - (M (p.succAbove q) 0 / M p 0) * M p j.succ
            have hrm : r < m := by omega
            obtain ⟨w', ⟨q0, hq0⟩, hw'⟩ := field_homog_kernel_exists r m M' hrm
            let c0 : F := -(∑ q : Fin m, w' q * M (p.succAbove q) 0) / M p 0
            let w : Fin (m + 1) → F := Fin.insertNth p c0 w'
            refine ⟨w, ⟨p.succAbove q0, ?_⟩, fun j => ?_⟩
            · simpa [w] using hq0
            · cases j using Fin.cases with
              | zero =>
                  rw [Fin.sum_univ_succAbove _ p]
                  simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                  dsimp only [c0]
                  rw [div_mul_cancel₀ _ hp0, neg_add_cancel]
              | succ j' =>
                  rw [Fin.sum_univ_succAbove _ p]
                  simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                  have hj := hw' j'
                  have hlin : (∑ q : Fin m, w' q * M (p.succAbove q) j'.succ) =
                      (∑ q : Fin m, w' q * M' q j') +
                        (∑ q : Fin m, w' q * M (p.succAbove q) 0) / M p 0 * M p j'.succ := by
                    have hmul1 : ∀ q : Fin m,
                        w' q * (M (p.succAbove q) 0 / M p 0 * M p j'.succ) =
                        (w' q * M (p.succAbove q) 0) * (M p j'.succ / M p 0) := fun q => by ring
                    simp_rw [M', mul_sub, Finset.sum_sub_distrib, hmul1, ← Finset.sum_mul]
                    have hdiv : (∑ q : Fin m, w' q * M (p.succAbove q) 0) * (M p j'.succ / M p 0) =
                        (∑ q : Fin m, w' q * M (p.succAbove q) 0) / M p 0 * M p j'.succ := by ring
                    rw [hdiv, sub_add_cancel]
                  rw [hlin, hj, zero_add]
                  dsimp only [c0]
                  rw [neg_div, neg_mul, neg_add_cancel]
      · push Not at hex
        let M' : Fin k → Fin r → F := fun i j => M i j.succ
        obtain ⟨w, hwnz, hw⟩ := field_homog_kernel_exists r k M' (by omega)
        refine ⟨w, hwnz, fun j => ?_⟩
        cases j using Fin.cases with
        | zero => simp [hex]
        | succ j' => exact hw j'

/-- **Sparse Gaussian-Elimination Farkas Dual (`field_inconsistent_has_dual_sparse`):**
Every inconsistent `m × n` linear system `A x = b` over `[Field F]` admits a dual vector `u` with
`uᵀ A = 0`, `uᵀ b = 1`, and support size `|{i | u i ≠ 0}| ≤ n + 1`. -/
theorem field_inconsistent_has_dual_sparse {F : Type} [Field F] [DecidableEq F]
    (m n : Nat) (A : Fin m → Fin n → F) (b : Fin m → F)
    (hinc : ∀ x : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A i j * x j) ≠ b i) :
    ∃ u : Fin m → F,
      (∀ j : Fin n, ∑ i : Fin m, u i * A i j = 0) ∧
      (∑ i : Fin m, u i * b i = 1) ∧
      (Finset.univ.filter fun i : Fin m => u i ≠ 0).card ≤ n + 1 := by
  have hstep : ∀ s : Nat, ∀ u : Fin m → F,
      (Finset.univ.filter fun i : Fin m => u i ≠ 0).card = s →
      (∀ j : Fin n, ∑ i : Fin m, u i * A i j = 0) →
      (∑ i : Fin m, u i * b i = 1) →
      ∃ u' : Fin m → F,
        (∀ j : Fin n, ∑ i : Fin m, u' i * A i j = 0) ∧
        (∑ i : Fin m, u' i * b i = 1) ∧
        (Finset.univ.filter fun i : Fin m => u' i ≠ 0).card ≤ n + 1 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro u hs_card huA hub
        by_cases hs_le : s ≤ n + 1
        · exact ⟨u, huA, hub, hs_card ▸ hs_le⟩
        · have hs_gt : n + 1 < s := Nat.lt_of_not_le hs_le
          let supp : Finset (Fin m) := Finset.univ.filter fun i : Fin m => u i ≠ 0
          let S : List (Fin m) := supp.toList
          have hS_len : S.length = s := by
            dsimp only [S, supp]; rw [Finset.length_toList, hs_card]
          have hS_nd : S.Nodup := Finset.nodup_toList supp
          let elemAt : Fin s → Fin m := fun r => S[r.val]'(by omega)
          let M : Fin s → Fin (n + 1) → F := fun r c =>
            Fin.cases (b (elemAt r)) (fun j => A (elemAt r) j) c
          obtain ⟨w, ⟨r0, hr0⟩, hw⟩ := field_homog_kernel_exists (n + 1) s M hs_gt
          let i0 : Fin m := elemAt r0
          let wFull : Fin m → F := fun i =>
            ∑ r : Fin s, if i = elemAt r then w r else 0
          have hi0_mem : i0 ∈ supp := Finset.mem_toList.mp (List.getElem_mem _)
          have hwFull_i0 : wFull i0 = w r0 := by
            dsimp only [wFull]
            rw [Finset.sum_eq_single r0]
            · simp [i0]
            · intro r _ hne
              have hne_i : i0 ≠ elemAt r := by
                intro heq
                dsimp only [i0, elemAt] at heq
                rw [hS_nd.getElem_inj_iff] at heq
                exact hne (Fin.ext heq.symm)
              simp only [hne_i, ↓reduceIte]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have hwFull_supp : ∀ i : Fin m, i ∉ supp → wFull i = 0 := by
            intro i hi
            dsimp only [wFull]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hne : i ≠ elemAt r := fun heq =>
              hi (Finset.mem_toList.mp (heq ▸ List.getElem_mem _))
            simp only [hne, ↓reduceIte]
          have hwFull_dot : ∀ f : Fin m → F,
              ∑ i : Fin m, wFull i * f i = ∑ r : Fin s, w r * f (elemAt r) := by
            intro f
            dsimp only [wFull]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hwFull_A : ∀ j : Fin n, ∑ i : Fin m, wFull i * A i j = 0 := fun j => by
            rw [hwFull_dot (fun i => A i j)]
            simpa [M] using hw j.succ
          have hwFull_b : ∑ i : Fin m, wFull i * b i = 0 := by
            rw [hwFull_dot b]
            simpa [M] using hw 0
          let α : F := u i0 / w r0
          let u1 : Fin m → F := fun i => u i - α * wFull i
          have hu1_i0 : u1 i0 = 0 := by
            dsimp only [u1, α]
            rw [hwFull_i0, div_mul_cancel₀ _ hr0, sub_self]
          have hsub : (Finset.univ.filter fun i : Fin m => u1 i ≠ 0) ⊆ supp.erase i0 := by
            intro i hi
            have hu1_ne := (Finset.mem_filter.mp hi).2
            have hi_ne : i ≠ i0 := fun heq => hu1_ne (heq ▸ hu1_i0)
            have hi_supp : i ∈ supp := by
              by_contra hni
              have hu0 : u i = 0 := by
                by_contra hnz
                exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
              apply hu1_ne
              simp [u1, hu0, hwFull_supp i hni]
            exact Finset.mem_erase.mpr ⟨hi_ne, hi_supp⟩
          have hlt_card : (Finset.univ.filter fun i : Fin m => u1 i ≠ 0).card < s := by
            calc
              (Finset.univ.filter fun i : Fin m => u1 i ≠ 0).card
                  ≤ (supp.erase i0).card := Finset.card_le_card hsub
              _ = supp.card - 1 := Finset.card_erase_of_mem hi0_mem
              _ < s := by dsimp only [supp]; omega
          refine ih _ hlt_card u1 rfl (fun j => ?_) ?_
          · simp_rw [u1, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, huA j,
              hwFull_A j, mul_zero, sub_zero]
          · simp_rw [u1, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hub,
              hwFull_b, mul_zero, sub_zero]
  obtain ⟨u, huA, hub⟩ := field_inconsistent_has_dual m n A b hinc
  exact hstep _ u rfl huA hub

/-! ## Section 2: Shared Multilinear Boolean-Product Engine -/

/-- Canonical `{0, 1}` Boolean factor `X v` (if `b = true`) or `1 - X v` (if `b = false`). -/
noncomputable def signedFactor {N : Nat} (p : Fin N × Bool) : MvPolynomial (Fin N) ℚ :=
  if p.2 then MvPolynomial.X p.1 else 1 - MvPolynomial.X p.1

/-- Multilinear Boolean product `∏_{p ∈ ls} signedFactor p`. -/
noncomputable def signedProd {N : Nat} (ls : List (Fin N × Bool)) : MvPolynomial (Fin N) ℚ :=
  (ls.map signedFactor).prod

/-- Degree bound `polyDeg (signedProd ls) ≤ ls.length`. -/
theorem polyDeg_signedProd_le {N : Nat} (ls : List (Fin N × Bool)) :
    polyDeg (signedProd ls) ≤ ls.length := by
  induction ls with
  | nil => simp [signedProd]
  | cons p ps ih =>
      simp only [signedProd, List.map_cons, List.prod_cons, List.length_cons]
      change polyDeg (signedProd ps) ≤ ps.length at ih
      have hm : polyDeg (signedFactor p * signedProd ps) ≤
          polyDeg (signedFactor p) + polyDeg (signedProd ps) :=
        polyDeg_mul_le (signedFactor p) (signedProd ps)
      have hf : polyDeg (signedFactor p) ≤ 1 := by
        dsimp only [signedFactor]
        cases p.2
        · exact polyDeg_one_sub_X_le p.1
        · exact polyDeg_X_le p.1
      change polyDeg (signedFactor p * signedProd ps) ≤ ps.length + 1
      omega

/-- Size bound `polyTermSize (signedProd ls) ≤ 3 ^ ls.length`. -/
theorem polyTermSize_signedProd_le {N : Nat} (ls : List (Fin N × Bool)) :
    polyTermSize (signedProd ls) ≤ 3 ^ ls.length := by
  induction ls with
  | nil => simp [signedProd]
  | cons p ps ih =>
      simp only [signedProd, List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ']
      have hm := polyTermSize_mul_le (signedFactor p) ((ps.map signedFactor).prod)
      have hf : polyTermSize (signedFactor p) ≤ 3 := by
        dsimp only [signedFactor]
        cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
        · have := polyTermSize_sub_le (1 : MvPolynomial (Fin N) ℚ) (MvPolynomial.X p.1)
          have := polyTermSize_X_le p.1
          rw [polyTermSize_one] at *
          omega
        · exact le_trans (polyTermSize_X_le p.1) (by decide)
      exact le_trans hm (Nat.mul_le_mul hf ih)

/-- `signedProd (xs ++ ys) = signedProd xs * signedProd ys`. -/
theorem signedProd_append {N : Nat} (xs ys : List (Fin N × Bool)) :
    signedProd (xs ++ ys) = signedProd xs * signedProd ys := by
  simp [signedProd]

/-- Enumerate all one-element splits `(pref, x, suf)` of a list. -/
def listSplits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listSplits xs).map fun s => (x :: s.1, s.2.1, s.2.2)

/-- Length of `listSplits xs` equals `xs.length`. -/
theorem listSplits_length {α : Type} (xs : List α) :
    (listSplits xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listSplits, ih]

/-- Every split `(pref, x, suf) ∈ listSplits xs` satisfies `pref ++ x :: suf = xs`. -/
theorem listSplits_mem_eq {α : Type} :
    ∀ {xs : List α} {s : List α × α × List α},
      s ∈ listSplits xs → s.1 ++ s.2.1 :: s.2.2 = xs
  | [], _, hs => by cases hs
  | x :: xs, s, hs => by
      dsimp only [listSplits] at hs
      rcases List.mem_cons.mp hs with rfl | hm
      · rfl
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        exact congrArg (x :: ·) (listSplits_mem_eq ht)

end PNP.AtseriasF2GaussianCore

namespace PNP.DynamicSemiAlgProofCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le)
open PNP.AtseriasF2GaussianCore (signedFactor signedProd polyDeg_signedProd_le
  polyTermSize_signedProd_le signedProd_append listSplits listSplits_length listSplits_mem_eq)

private theorem signedFactor_mul_one_sub {N : Nat} (p : Fin N × Bool) :
    signedFactor p * (1 - signedFactor p) = -(MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.1) := by
  dsimp only [signedFactor]
  cases p.2 <;> simp <;> ring

private theorem signedProd_split_one_sub {N : Nat} (pref : List (Fin N × Bool))
    (p : Fin N × Bool) (suf : List (Fin N × Bool)) :
    (MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.1) * signedProd (pref ++ suf) =
      -((1 - signedFactor p) * signedProd (pref ++ p :: suf)) := by
  rw [signedProd_append, signedProd_append]
  change (MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.1) * (signedProd pref * signedProd suf) =
    -((1 - signedFactor p) * (signedProd pref * (signedFactor p * signedProd suf)))
  have hsq : -(MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.1) =
      signedFactor p * (1 - signedFactor p) := (signedFactor_mul_one_sub p).symm
  calc
    (MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.1) * (signedProd pref * signedProd suf)
        = -(-(MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.1)) * (signedProd pref * signedProd suf) := by
          ring
    _ = -(signedFactor p * (1 - signedFactor p)) * (signedProd pref * signedProd suf) := by
          rw [hsq]
    _ = -((1 - signedFactor p) * (signedProd pref * (signedFactor p * signedProd suf))) := by
          ring

private noncomputable def SemiAlgState.extMulSignedOne {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idx : Nat} (hidx : idx < S.steps.length)
    (hP : S.line idx = P) (p : Fin N × Bool) (hdeg : polyDeg P + 1 ≤ d) :
    SemiAlgExt S (P * signedFactor p) 1 (3 * polyTermSize P + 1) := by
  by_cases hp : p.2 = true
  · have hP_deg : polyDeg (S.line idx) + 1 ≤ d := by rw [hP]; exact hdeg
    let e := S.extMulVar hidx p.1 hP_deg
    have heq : S.line idx * MvPolynomial.X p.1 = P * signedFactor p := by
      rw [hP]; simp [signedFactor, hp]
    have hsz : polyTermSize (S.line idx * MvPolynomial.X p.1) + 1 ≤ 3 * polyTermSize P + 1 := by
      rw [hP]
      have hm := polyTermSize_mul_le P (MvPolynomial.X p.1)
      have hx := polyTermSize_X_le p.1
      nlinarith
    exact e.cast heq (le_refl 1) hsz
  · have hpf : p.2 = false := Bool.eq_false_iff.mpr hp
    have hP_deg : polyDeg (S.line idx) + 1 ≤ d := by rw [hP]; exact hdeg
    let e := S.extMulOneSub hidx p.1 hP_deg
    have heq : S.line idx * (1 - MvPolynomial.X p.1) = P * signedFactor p := by
      rw [hP]; simp [signedFactor, hpf]
    have hsz : polyTermSize (S.line idx * (1 - MvPolynomial.X p.1)) + 1 ≤ 3 * polyTermSize P + 1 := by
      rw [hP]
      have hm := polyTermSize_mul_le P (1 - MvPolynomial.X p.1)
      have hsub := polyTermSize_sub_le (1 : MvPolynomial (Fin N) ℚ) (MvPolynomial.X p.1)
      have hx := polyTermSize_X_le p.1
      rw [polyTermSize_one] at hsub
      nlinarith
    exact e.cast heq (le_refl 1) hsz

private theorem extMulSignedList_size_arith (len S0 S1 S2 p sz1 : Nat)
    (h1 : S1 ≤ S0 + (3 * sz1 + 1)) (h2 : S2 ≤ S1 + len * (p + 1))
    (hsz1 : 3 * sz1 ≤ p) :
    S2 ≤ S0 + (len + 1) * (p + 1) := by
  have : (len + 1) * (p + 1) = (p + 1) + len * (p + 1) := by ring
  omega

/-- Multiply `P ≥ 0` sequentially by `signedProd ls` in `ls.length` steps. -/
noncomputable def SemiAlgState.extMulSignedList {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idx : Nat} (hidx : idx < S.steps.length)
    (hP : S.line idx = P) (ls : List (Fin N × Bool))
    (hdeg : polyDeg P + ls.length ≤ d) :
    SemiAlgExt S (P * signedProd ls) ls.length
      (ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1)) := by
  have hgen : ∀ (rem pref : List (Fin N × Bool)) (Scur : SemiAlgState axioms d)
      (iCur : Nat) (hiCur : iCur < Scur.steps.length)
      (hEq : Scur.line iCur = P * signedProd pref)
      (hrem : polyDeg P + pref.length + rem.length ≤ d),
      SemiAlgExt Scur (P * signedProd (pref ++ rem)) rem.length
        (rem.length * (3 ^ (pref.length + rem.length + 1) * polyTermSize P + 1)) := by
    intro rem
    induction rem with
    | nil =>
        intro pref Scur iCur hiCur hEq _
        exact
          { state := Scur
            idx := iCur
            idx_lt := hiCur
            line_eq := by simpa using hEq
            len_le := le_refl _
            steps_le := by simp
            size_le := by simp
            preserves := fun _ _ => rfl }
    | cons p rest ih =>
        intro pref Scur iCur hiCur hEq hrem
        have hdeg_step : polyDeg (P * signedProd pref) + 1 ≤ d := by
          have hp1 := polyDeg_mul_le P (signedProd pref)
          have hp2 := polyDeg_signedProd_le pref
          simp only [List.length_cons] at hrem
          omega
        let e1 := Scur.extMulSignedOne hiCur hEq p hdeg_step
        have hnext_eq : P * signedProd pref * signedFactor p = P * signedProd (pref ++ [p]) := by
          simp only [signedProd, List.map_append, List.map_singleton, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        have hrem_next : polyDeg P + (pref ++ [p]).length + rest.length ≤ d := by
          rw [List.length_cons] at hrem
          rw [List.length_append, List.length_singleton]
          omega
        let e2 := ih (pref ++ [p]) e1.state e1.idx e1.idx_lt (e1.line_eq.trans hnext_eq) hrem_next
        have hlen_next : (pref ++ [p]).length + rest.length + 1 =
            pref.length + (p :: rest).length + 1 := by
          rw [List.length_append, List.length_singleton, List.length_cons]
          omega
        have hassoc : (pref ++ [p]) ++ rest = pref ++ (p :: rest) := by simp
        have hsz1 : 3 * polyTermSize (P * signedProd pref) ≤
            3 ^ (pref.length + (p :: rest).length + 1) * polyTermSize P := by
          have hm := polyTermSize_mul_le P (signedProd pref)
          have hs := polyTermSize_signedProd_le pref
          have hpow_le : 3 ^ (pref.length + 1) ≤ 3 ^ (pref.length + (p :: rest).length + 1) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by simp only [List.length_cons]; omega)
          calc
            3 * polyTermSize (P * signedProd pref)
                ≤ 3 * (polyTermSize P * polyTermSize (signedProd pref)) :=
              Nat.mul_le_mul_left 3 hm
            _ ≤ 3 * (polyTermSize P * 3 ^ pref.length) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hs)
            _ = 3 ^ (pref.length + 1) * polyTermSize P := by rw [Nat.pow_succ']; ring
            _ ≤ 3 ^ (pref.length + (p :: rest).length + 1) * polyTermSize P :=
              Nat.mul_le_mul_right _ hpow_le
        have ha2 : e2.state.totalSize ≤ e1.state.totalSize +
            rest.length * (3 ^ (pref.length + (p :: rest).length + 1) * polyTermSize P + 1) := by
          simpa only [hlen_next] using e2.size_le
        have hst1 := e1.steps_le
        have hst2 := e2.steps_le
        exact
          { state := e2.state
            idx := e2.idx
            idx_lt := e2.idx_lt
            line_eq := by rw [e2.line_eq, hassoc]
            len_le := le_trans e1.len_le e2.len_le
            steps_le := by simp only [List.length_cons]; omega
            size_le := by
              rw [List.length_cons]
              exact extMulSignedList_size_arith rest.length Scur.totalSize e1.state.totalSize
                e2.state.totalSize _ _ e1.size_le ha2 hsz1
            preserves := fun i hi =>
              (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }
  simpa using hgen ls [] S idx hidx (by simpa [signedProd] using hP) (by simpa using hdeg)

/-- Multiply an equation `P = 0` by `signedProd ls` in `2 * ls.length` steps. -/
noncomputable def SemiAlgState.extMulEqBySignedList {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    {P : MvPolynomial (Fin N) ℚ} {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = P) (hN : S.line idxNeg = -P)
    (ls : List (Fin N × Bool)) (hdeg : polyDeg P + ls.length ≤ d) :
    SemiAlgEqExt S (P * signedProd ls) (2 * ls.length)
      (2 * ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1)) := by
  let e1 := S.extMulSignedList hPos hP ls hdeg
  let e2 := e1.state.extMulSignedList (lt_of_lt_of_le hNeg e1.len_le)
    ((e1.preserves idxNeg hNeg).trans hN) ls (by simpa [polyDeg_neg] using hdeg)
  have hnegP : polyTermSize (-P) ≤ polyTermSize P := by rw [polyTermSize_neg]
  have h1sz : e1.state.totalSize ≤
      S.totalSize + ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1) := e1.size_le
  have h2sz : e2.state.totalSize ≤
      e1.state.totalSize + ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1) := by
    have ha := e2.size_le
    have hm := Nat.mul_le_mul_left (3 ^ (ls.length + 1)) hnegP
    have hm2 := Nat.mul_le_mul_left ls.length (Nat.add_le_add_right hm 1)
    omega
  exact
    { state := e2.state
      idxPos := e1.idx
      idxNeg := e2.idx
      pos_lt := lt_of_lt_of_le e1.idx_lt e2.len_le
      neg_lt := e2.idx_lt
      pos_eq := (e2.preserves e1.idx e1.idx_lt).trans e1.line_eq
      neg_eq := by rw [e2.line_eq, neg_mul]
      len_le := le_trans e1.len_le e2.len_le
      steps_le := by have := e1.steps_le; have := e2.steps_le; omega
      size_le := by
        have htwo : 2 * ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1) =
            ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1) +
            ls.length * (3 ^ (ls.length + 1) * polyTermSize P + 1) := by ring
        omega
      preserves := fun i hi =>
        (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }

/-- Derive `signedProd ls ≥ 0` in `ls.length + 2` steps. -/
noncomputable def SemiAlgState.extSignedProd {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (ls : List (Fin N × Bool)) (hdeg : ls.length ≤ d) :
    SemiAlgExt S (signedProd ls) (ls.length + 2)
      (ls.length * (3 ^ (ls.length + 1) + 1) + 4) := by
  let e1 := S.extConst 1 zero_le_one
  have he1_eq : e1.state.line e1.idx = 1 := by rw [e1.line_eq, map_one]
  let e2 := e1.state.extMulSignedList e1.idx_lt he1_eq ls (by simpa using hdeg)
  have hsz1 : e1.state.totalSize ≤ S.totalSize + 4 := e1.size_le
  have hsz2 : e2.state.totalSize ≤
      e1.state.totalSize + ls.length * (3 ^ (ls.length + 1) + 1) := by
    have ha := e2.size_le
    have h1 := polyTermSize_one (N := N)
    have hpow : 3 ^ (ls.length + 1) * polyTermSize (1 : MvPolynomial (Fin N) ℚ) ≤
        3 ^ (ls.length + 1) := by
      rw [h1, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left ls.length (Nat.add_le_add_right hpow 1)
    omega
  exact
    { state := e2.state
      idx := e2.idx
      idx_lt := e2.idx_lt
      line_eq := by rw [e2.line_eq, one_mul]
      len_le := le_trans e1.len_le e2.len_le
      steps_le := by have := e1.steps_le; have := e2.steps_le; omega
      size_le := by omega
      preserves := fun i hi =>
        (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }

private theorem listSplits_mem_len {α : Type} {xs : List α} {s : List α × α × List α}
    (hs : s ∈ listSplits xs) : (s.1 ++ s.2.2).length + 1 = xs.length := by
  have heq := congrArg List.length (listSplits_mem_eq hs)
  simp only [List.length_append, List.length_cons] at heq ⊢
  omega

private theorem listSplits_map_mid {α : Type} (xs : List α) :
    (listSplits xs).map (fun s => s.2.1) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [listSplits, List.map_cons, List.map_map]
      congr 1

private theorem clauseToSemiAlgPoly_negSigned {N : Nat} (ls : List (Fin N × Bool)) :
    clauseToSemiAlgPoly (ls.map fun p => ⟨p.1, !p.2⟩) =
      (ls.map fun p => 1 - signedFactor p).sum - 1 := by
  dsimp only [clauseToSemiAlgPoly]
  rw [List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  dsimp only [Function.comp_apply, signedFactor]
  cases p.2 <;> simp

private theorem signedProd_neg_sum_eq {N : Nat} (ls : List (Fin N × Bool)) :
    signedProd ls * clauseToSemiAlgPoly (ls.map fun p => ⟨p.1, !p.2⟩) +
      ((listSplits ls).map fun s =>
        (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1) *
          signedProd (s.1 ++ s.2.2)).sum =
      -signedProd ls := by
  rw [clauseToSemiAlgPoly_negSigned]
  have hterm : ((listSplits ls).map fun s =>
      (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1) * signedProd (s.1 ++ s.2.2)).sum =
      ((listSplits ls).map fun s => -(1 - signedFactor s.2.1) * signedProd ls).sum := by
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [signedProd_split_one_sub s.1 s.2.1 s.2.2, listSplits_mem_eq hs]
    ring
  have hmid : signedProd ls * (ls.map fun p => 1 - signedFactor p).sum =
      ((listSplits ls).map fun s => (1 - signedFactor s.2.1) * signedProd ls).sum := by
    have hm := listSplits_map_mid ls
    conv_lhs => rhs; rw [← hm]
    clear hterm
    induction (listSplits ls) with
    | nil => simp
    | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih]
        congr 1
        ring
  have hcancel : ∀ ts : List (List (Fin N × Bool) × (Fin N × Bool) × List (Fin N × Bool)),
      (ts.map fun s => (1 - signedFactor s.2.1) * signedProd ls).sum +
        (ts.map fun s => -(1 - signedFactor s.2.1) * signedProd ls).sum = 0 := by
    intro ts
    induction ts with
    | nil => simp
    | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons]
        calc
          (1 - signedFactor s.2.1) * signedProd ls +
              (ss.map fun s => (1 - signedFactor s.2.1) * signedProd ls).sum +
              (-(1 - signedFactor s.2.1) * signedProd ls +
                (ss.map fun s => -(1 - signedFactor s.2.1) * signedProd ls).sum)
              = ((ss.map fun s => (1 - signedFactor s.2.1) * signedProd ls).sum +
                  (ss.map fun s => -(1 - signedFactor s.2.1) * signedProd ls).sum) +
                  ((1 - signedFactor s.2.1) * signedProd ls +
                    -(1 - signedFactor s.2.1) * signedProd ls) := by ring
          _ = 0 := by rw [ih]; ring
  rw [hterm, mul_sub, mul_one, hmid]
  calc
    ((listSplits ls).map fun s => (1 - signedFactor s.2.1) * signedProd ls).sum - signedProd ls +
        ((listSplits ls).map fun s => -(1 - signedFactor s.2.1) * signedProd ls).sum
        = (((listSplits ls).map fun s => (1 - signedFactor s.2.1) * signedProd ls).sum +
            ((listSplits ls).map fun s => -(1 - signedFactor s.2.1) * signedProd ls).sum) -
            signedProd ls := by ring
    _ = -signedProd ls := by rw [hcancel (listSplits ls), zero_sub]

private def findClausePos {N : Nat} : CNF N → Clause N → Nat
  | [], _ => 0
  | d :: ds, c => if c = d then 0 else findClausePos ds c + 1

private theorem findClausePos_spec {N : Nat} : ∀ (F : CNF N) (c : Clause N), c ∈ F →
    findClausePos F c < F.length ∧ F.getD (findClausePos F c) [] = c
  | [], _, hc => by cases hc
  | d :: ds, c, hc => by
      dsimp only [findClausePos]
      by_cases hcd : c = d
      · subst hcd; simp
      · have hds : c ∈ ds := (List.mem_cons.mp hc).resolve_left hcd
        obtain ⟨hlt, hget⟩ := findClausePos_spec ds c hds
        simp only [hcd, ↓reduceIte]
        refine ⟨Nat.succ_lt_succ hlt, ?_⟩
        simpa [List.getD_eq_getElem?_getD] using hget

/-- Introduce clause `c ∈ cnf` into `S` in `1` step. -/
noncomputable def SemiAlgState.extClauseAx {N d : Nat} {cnf : CNF N}
    (S : SemiAlgState (cnfToSemiAlgAxioms cnf) d) (hd : 1 ≤ d) (c : Clause N) (hc : c ∈ cnf) :
    SemiAlgExt S (clauseToSemiAlgPoly c) 1 (3 * c.length + 2) := by
  let axIdx := findClausePos cnf c
  have hax := findClausePos_spec cnf c hc
  have hax_lt : axIdx < cnf.length := hax.1
  have hax_eq : cnf[axIdx] = c := by
    have h2 := hax.2
    dsimp only [axIdx] at hax_lt h2 ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax_lt, Option.getD_some] at h2
    exact h2
  have hlt_ax : axIdx < (cnfToSemiAlgAxioms cnf).length := by
    dsimp only [cnfToSemiAlgAxioms]; rwa [List.length_map]
  have heval_eq : SemiAlgStep.eval (cnfToSemiAlgAxioms cnf)
      (semiAlgLines (cnfToSemiAlgAxioms cnf) S.steps) (.ax axIdx) =
      clauseToSemiAlgPoly c := by
    dsimp only [SemiAlgStep.eval, cnfToSemiAlgAxioms]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hax_lt,
      Option.map_some, Option.getD_some, hax_eq]
  have hdeg_ax : polyDeg (SemiAlgStep.eval (cnfToSemiAlgAxioms cnf)
      (semiAlgLines (cnfToSemiAlgAxioms cnf) S.steps) (.ax axIdx)) ≤ d := by
    rw [heval_eq]
    exact le_trans (clauseToSemiAlgPoly_deg_le c) hd
  let e := S.extPush (.ax axIdx) (by simp [SemiAlgStep.isWellFormed, hlt_ax]) hdeg_ax
  have hsz : polyTermSize (SemiAlgStep.eval (cnfToSemiAlgAxioms cnf)
      (semiAlgLines (cnfToSemiAlgAxioms cnf) S.steps) (.ax axIdx)) + 1 ≤ 3 * c.length + 2 := by
    rw [heval_eq]
    exact Nat.add_le_add_right (clauseToSemiAlgPoly_termSize_le c) 1
  exact e.cast heval_eq (le_refl 1) hsz

private noncomputable def buildSignedCancelList {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (ls : List (Fin N × Bool))
    (splits : List (List (Fin N × Bool) × (Fin N × Bool) × List (Fin N × Bool)))
    (hsplits : ∀ s ∈ splits, s.1 ++ s.2.1 :: s.2.2 = ls)
    (hdeg : max 2 (ls.length + 1) ≤ d) :
    { out : SemiAlgState axioms d × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + splits.length * (ls.length + 1) ∧
      out.1.totalSize ≤ S.totalSize + splits.length * (ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 7) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = splits.length ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line =
        splits.map fun s =>
          (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1) * signedProd (s.1 ++ s.2.2)) } := by
  induction splits generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, ?_, rfl⟩
      intro _ h; nomatch h
  | cons s rest ih =>
      have hs_mem : s ∈ s :: rest := List.mem_cons_self
      have heq_len : (s.1 ++ s.2.2).length + 1 = ls.length := by
        have := congrArg List.length (hsplits s hs_mem)
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      let eSq := S.extPush (.varSqSub s.2.1.1) rfl (le_trans (polyDeg_varSqSub_le s.2.1.1) (by omega))
      have heSq_eq : eSq.state.line eSq.idx =
          MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1 := by
        rw [eSq.line_eq]; dsimp only [SemiAlgStep.eval]
      have hdeg_mul : polyDeg ((MvPolynomial.X s.2.1.1 ^ 2 -
          MvPolynomial.X s.2.1.1 : MvPolynomial (Fin N) ℚ)) + (s.1 ++ s.2.2).length ≤ d := by
        have h1 := polyDeg_varSqSub_le s.2.1.1
        omega
      let eMul := eSq.state.extMulSignedList eSq.idx_lt heSq_eq (s.1 ++ s.2.2) hdeg_mul
      have hr2 := ih eMul.state (fun t ht => hsplits t (List.mem_cons_of_mem s ht))
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hid2_lt, hmap2⟩ := hr2.property
      have hlen_tot : S.steps.length ≤ eMul.state.steps.length := le_trans eSq.len_le eMul.len_le
      have hsq_sz : polyTermSize (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1) ≤ 6 := by
        have hsub := polyTermSize_sub_le (MvPolynomial.X s.2.1.1 ^ 2 : MvPolynomial (Fin N) ℚ)
          (MvPolynomial.X s.2.1.1)
        have hsq : polyTermSize (MvPolynomial.X s.2.1.1 ^ 2 : MvPolynomial (Fin N) ℚ) ≤ 4 := by
          rw [sq]
          have hm := polyTermSize_mul_le (MvPolynomial.X s.2.1.1 : MvPolynomial (Fin N) ℚ)
            (MvPolynomial.X s.2.1.1)
          have hx := polyTermSize_X_le s.2.1.1
          nlinarith
        have hx := polyTermSize_X_le s.2.1.1
        omega
      have hmul_sz : (s.1 ++ s.2.2).length *
            (3 ^ ((s.1 ++ s.2.2).length + 1) *
              polyTermSize (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1) + 1) ≤
          ls.length * (3 ^ (ls.length + 1) * 6 + 1) := by
        have hpow : 3 ^ ((s.1 ++ s.2.2).length + 1) ≤ 3 ^ (ls.length + 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
        have h1 := Nat.mul_le_mul hpow hsq_sz
        exact Nat.mul_le_mul (by omega) (by omega)
      have hesq_sz : eSq.state.totalSize ≤ S.totalSize + 7 := by
        have hle : eSq.state.totalSize ≤ S.totalSize +
            (polyTermSize (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1 :
              MvPolynomial (Fin N) ℚ) + 1) := eSq.size_le
        omega
      have hemul_sz : eMul.state.totalSize ≤
          eSq.state.totalSize + ls.length * (3 ^ (ls.length + 1) * 6 + 1) := le_trans eMul.size_le (by omega)
      refine ⟨(hr2.1.1, eMul.idx :: hr2.1.2), le_trans hlen_tot hlen2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have h1 := eSq.steps_le
        have h2 := eMul.steps_le
        rw [List.length_cons, Nat.succ_mul]
        omega
      · dsimp only
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro i hi
        exact (hpres2 i (lt_of_lt_of_le hi hlen_tot)).trans
          ((eMul.preserves i (lt_of_lt_of_le hi eSq.len_le)).trans (eSq.preserves i hi))
      · simp [hlen2_eq]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le eMul.idx_lt hlen2
        · exact hid2_lt idx hm
      · simp only [List.map_cons, hpres2 eMul.idx eMul.idx_lt, eMul.line_eq, hmap2]

private theorem signed_cancel_add_size_arith (len S0 S1 S2 : Nat)
    (h1 : S1 ≤ S0 + (len + 1) * (3 ^ (len + 1) * (3 * len + 3) + 1) +
        len * (len * (3 ^ (len + 1) * 6 + 1) + 7) + 14)
    (h2 : S2 ≤ S1 + (len + 3) * ((len + 1) * (3 ^ (len + 1) * (3 * len + 3)) + 2)) :
    S2 ≤ S0 + ((len + 1) * (3 ^ (len + 1) * (3 * len + 3) + 1) +
      len * (len * (3 ^ (len + 1) * 6 + 1) + 7) +
      (len + 3) * ((len + 1) * (3 ^ (len + 1) * (3 * len + 3)) + 2) + 14) := by
  omega

/-- Derive `signedProd ls = 0` from the negated clause `ls.map (fun p => ⟨p.1, !p.2⟩) ∈ cnf`
in `≤ (ls.length + 1) ^ 2 + 8` steps and polynomial size in `ls.length, 3 ^ ls.length`. -/
noncomputable def SemiAlgState.extSignedProdEqZeroOfClause {N d : Nat} {cnf : CNF N}
    (S : SemiAlgState (cnfToSemiAlgAxioms cnf) d)
    (ls : List (Fin N × Bool)) (hc : (ls.map fun p => ⟨p.1, !p.2⟩) ∈ cnf)
    (hdeg : max 2 (ls.length + 1) ≤ d) :
    SemiAlgEqExt S (signedProd ls)
      (ls.length * (ls.length + 1) + 3 * ls.length + 6)
      ((ls.length + 1) * (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) +
        ls.length * (ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 7) +
        (ls.length + 3) * ((ls.length + 1) * (3 ^ (ls.length + 1) * (3 * ls.length + 3)) + 2) + 18) := by
  let c : Clause N := ls.map fun p => ⟨p.1, !p.2⟩
  have hc_len : c.length = ls.length := by simp [c]
  let ePos := S.extSignedProd ls (by omega)
  let eAx := ePos.state.extClauseAx (by omega) c hc
  have hdeg_ax_mul : polyDeg (clauseToSemiAlgPoly c) + ls.length ≤ d :=
    le_trans (Nat.add_le_add_right (clauseToSemiAlgPoly_deg_le c) ls.length) (by omega)
  let eMul := eAx.state.extMulSignedList eAx.idx_lt eAx.line_eq ls hdeg_ax_mul
  let splits := listSplits ls
  let rCanc := buildSignedCancelList eMul.state ls splits
    (fun s hs => listSplits_mem_eq hs) hdeg
  obtain ⟨hlenC, hstC, hszC, hpresC, hlenC_eq, hidC_lt, hmapC⟩ := rCanc.property
  let S_C := rCanc.1.1
  let cancIdxs := rCanc.1.2
  have heMul_lt : eMul.idx < S_C.steps.length := lt_of_lt_of_le eMul.idx_lt hlenC
  let allIdxs := eMul.idx :: cancIdxs
  have hall_lt : ∀ idx ∈ allIdxs, idx < S_C.steps.length := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · exact heMul_lt
    · exact hidC_lt idx hm
  let B := 3 ^ (ls.length + 1) * (3 * ls.length + 3)
  have hB_bound : ∀ idx ∈ allIdxs, polyTermSize (S_C.line idx) ≤ B := by
    intro idx hidx
    rcases List.mem_cons.mp hidx with rfl | hm
    · rw [hpresC eMul.idx eMul.idx_lt, eMul.line_eq]
      have h1 := polyTermSize_mul_le (clauseToSemiAlgPoly c) (signedProd ls)
      have h2 := clauseToSemiAlgPoly_termSize_le c
      rw [hc_len] at h2
      have h3 := polyTermSize_signedProd_le ls
      have hp : 3 ^ ls.length ≤ 3 ^ (ls.length + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      calc
        polyTermSize (clauseToSemiAlgPoly c * signedProd ls)
            ≤ (3 * ls.length + 1) * 3 ^ ls.length := Nat.le_trans h1 (Nat.mul_le_mul h2 h3)
        _ ≤ (3 * ls.length + 3) * 3 ^ (ls.length + 1) := Nat.mul_le_mul (by omega) hp
        _ = B := Nat.mul_comm _ _
    · have hmem : S_C.line idx ∈ cancIdxs.map S_C.line := List.mem_map.mpr ⟨idx, hm, rfl⟩
      rw [hmapC] at hmem
      obtain ⟨s, hs_s, hs_eq⟩ := List.mem_map.mp hmem
      rw [← hs_eq]
      have hlen_s := listSplits_mem_len hs_s
      have h1 := polyTermSize_mul_le (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1)
        (signedProd (s.1 ++ s.2.2))
      have hsq6 : polyTermSize (MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1 :
          MvPolynomial (Fin N) ℚ) ≤ 6 := by
        have := polyTermSize_sub_le (MvPolynomial.X s.2.1.1 ^ 2 : MvPolynomial (Fin N) ℚ)
          (MvPolynomial.X s.2.1.1)
        have hsq : polyTermSize (MvPolynomial.X s.2.1.1 ^ 2 : MvPolynomial (Fin N) ℚ) ≤ 4 := by
          rw [sq]
          have := polyTermSize_mul_le (MvPolynomial.X s.2.1.1 : MvPolynomial (Fin N) ℚ)
            (MvPolynomial.X s.2.1.1)
          have := polyTermSize_X_le s.2.1.1
          nlinarith
        have := polyTermSize_X_le s.2.1.1
        omega
      have h3 := polyTermSize_signedProd_le (s.1 ++ s.2.2)
      have hp : 3 ^ (s.1 ++ s.2.2).length ≤ 3 ^ (ls.length + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      calc
        polyTermSize ((MvPolynomial.X s.2.1.1 ^ 2 - MvPolynomial.X s.2.1.1) *
            signedProd (s.1 ++ s.2.2))
            ≤ 6 * 3 ^ (ls.length + 1) := le_trans h1 (Nat.mul_le_mul hsq6 (le_trans h3 hp))
        _ ≤ (3 * ls.length + 3) * 3 ^ (ls.length + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = B := Nat.mul_comm _ _
  let eAdd := S_C.extAddList allIdxs hall_lt B hB_bound
  have hsum_eq : (allIdxs.map S_C.line).sum = -signedProd ls := by
    dsimp only [allIdxs]
    rw [List.map_cons, List.sum_cons, hpresC eMul.idx eMul.idx_lt, eMul.line_eq, hmapC,
      mul_comm (clauseToSemiAlgPoly c) (signedProd ls)]
    exact signedProd_neg_sum_eq ls
  have hpres_pos : ∀ i < S.steps.length, eAdd.state.line i = S.line i := fun i hi => by
    have h1 := ePos.preserves i hi
    have h2 := eAx.preserves i (lt_of_lt_of_le hi ePos.len_le)
    have h3 := eMul.preserves i (lt_of_lt_of_le hi (le_trans ePos.len_le eAx.len_le))
    have h4 := hpresC i (lt_of_lt_of_le hi (le_trans ePos.len_le (le_trans eAx.len_le eMul.len_le)))
    have h5 := eAdd.preserves i (lt_of_lt_of_le hi (le_trans ePos.len_le
      (le_trans eAx.len_le (le_trans eMul.len_le hlenC))))
    exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  have hpos_idx_lt : ePos.idx < eAdd.state.steps.length :=
    lt_of_lt_of_le ePos.idx_lt (le_trans eAx.len_le (le_trans eMul.len_le (le_trans hlenC eAdd.len_le)))
  have hpos_line : eAdd.state.line ePos.idx = signedProd ls := by
    have h2 := eAx.preserves ePos.idx ePos.idx_lt
    have h3 := eMul.preserves ePos.idx (lt_of_lt_of_le ePos.idx_lt eAx.len_le)
    have h4 := hpresC ePos.idx (lt_of_lt_of_le ePos.idx_lt (le_trans eAx.len_le eMul.len_le))
    have h5 := eAdd.preserves ePos.idx (lt_of_lt_of_le ePos.idx_lt
      (le_trans eAx.len_le (le_trans eMul.len_le hlenC)))
    exact h5.trans (h4.trans (h3.trans (h2.trans ePos.line_eq)))
  have hsplits_len : splits.length = ls.length := listSplits_length ls
  have hall_len : allIdxs.length = ls.length + 1 := by
    dsimp only [allIdxs]; rw [List.length_cons, hlenC_eq, hsplits_len]
  have hePos_sz : ePos.state.totalSize ≤
      S.totalSize + (ls.length * (3 ^ (ls.length + 1) + 1) + 4) := ePos.size_le
  have heAx_sz : eAx.state.totalSize ≤ ePos.state.totalSize + (3 * ls.length + 2) :=
    le_trans eAx.size_le (by rw [hc_len])
  have heMul_sz : eMul.state.totalSize ≤
      eAx.state.totalSize + ls.length * (3 ^ (ls.length + 1) * (3 * ls.length + 1) + 1) := by
    have ha := eMul.size_le
    have hct := clauseToSemiAlgPoly_termSize_le c
    rw [hc_len] at hct
    have hm := Nat.mul_le_mul_left (3 ^ (ls.length + 1)) hct
    have hm2 := Nat.mul_le_mul_left ls.length (Nat.add_le_add_right hm 1)
    omega
  have hpre_sz : eMul.state.totalSize ≤ S.totalSize +
      ((ls.length + 1) * (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) + 10) := by
    have hp1 : 1 ≤ 3 ^ (ls.length + 1) := Nat.pow_pos (by decide : 0 < 3)
    have hm_a : ls.length * (3 ^ (ls.length + 1) + 1) +
        ls.length * (3 ^ (ls.length + 1) * (3 * ls.length + 1) + 1) =
        ls.length * (3 ^ (ls.length + 1) * (3 * ls.length + 2) + 2) := by ring
    have hm_b : 3 ^ (ls.length + 1) * (3 * ls.length + 2) + 2 ≤
        3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1 := by
      have hm_eq : 3 ^ (ls.length + 1) * (3 * ls.length + 3) =
          3 ^ (ls.length + 1) * (3 * ls.length + 2) + 3 ^ (ls.length + 1) := by ring
      omega
    have hm_c : ls.length * (3 ^ (ls.length + 1) * (3 * ls.length + 2) + 2) ≤
        ls.length * (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) :=
      Nat.mul_le_mul_left _ hm_b
    have h4 : 4 + (3 * ls.length + 2) ≤ 10 + 3 ^ (ls.length + 1) * (3 * ls.length + 3) := by
      have : ls.length ≤ 3 ^ (ls.length + 1) := by
        calc ls.length ≤ ls.length + 1 := Nat.le_succ _
          _ ≤ 2 ^ ls.length := Nat.lt_two_pow_self
          _ ≤ 3 ^ ls.length := Nat.pow_le_pow_left (by decide) _
          _ ≤ 3 ^ (ls.length + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have hmul : 3 * ls.length ≤ 3 ^ (ls.length + 1) * 3 := by omega
      have : 3 ^ (ls.length + 1) * 3 ≤ 3 ^ (ls.length + 1) * (3 * ls.length + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hsucc : (ls.length + 1) * (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) =
        ls.length * (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) +
          (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) := by ring
    omega
  have hC_sz : S_C.totalSize ≤
      eMul.state.totalSize + ls.length * (ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 7) := by
    refine le_trans hszC ?_
    rw [hsplits_len]
  have heAdd_sz : eAdd.state.totalSize ≤
      S_C.totalSize + (ls.length + 3) * ((ls.length + 1) * B + 2) := by
    refine le_trans eAdd.size_le ?_
    rw [hall_len]
  exact
    { state := eAdd.state
      idxPos := ePos.idx
      idxNeg := eAdd.idx
      pos_lt := hpos_idx_lt
      neg_lt := eAdd.idx_lt
      pos_eq := hpos_line
      neg_eq := eAdd.line_eq.trans hsum_eq
      len_le := le_trans ePos.len_le (le_trans eAx.len_le (le_trans eMul.len_le
        (le_trans hlenC eAdd.len_le)))
      steps_le := by
        have h1 := ePos.steps_le
        have h2 := eAx.steps_le
        have h3 := eMul.steps_le
        have h4 : S_C.steps.length ≤ eMul.state.steps.length + ls.length * (ls.length + 1) := by
          refine le_trans hstC ?_; rw [hsplits_len]
        have h5 : eAdd.state.steps.length ≤ S_C.steps.length + (ls.length + 3) := by
          refine le_trans eAdd.steps_le ?_; rw [hall_len]
        omega
      size_le := by
        have hs_c : S_C.totalSize ≤ S.totalSize + (ls.length + 1) * (3 ^ (ls.length + 1) * (3 * ls.length + 3) + 1) +
            ls.length * (ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 7) + 14 := by omega
        have hfin := signed_cancel_add_size_arith ls.length S.totalSize S_C.totalSize
          eAdd.state.totalSize hs_c (by dsimp only [B] at heAdd_sz; exact heAdd_sz)
        omega
      preserves := hpres_pos }

/-- Derive `(X v - (if b then 1 else 0)) * signedProd ls = 0` whenever
`pref ++ (v, b) :: suf = ls` at degree `≤ max 2 (ls.length + 1)`. -/
noncomputable def SemiAlgState.extVarValMulSignedProdZero {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (pref : List (Fin N × Bool)) (v : Fin N) (b : Bool) (suf : List (Fin N × Bool))
    (hdeg : max 2 ((pref ++ (v, b) :: suf).length + 1) ≤ d) :
    SemiAlgEqExt S
      ((MvPolynomial.X v - (if b then 1 else 0)) * signedProd (pref ++ (v, b) :: suf))
      (2 * (pref ++ suf).length + 2)
      (2 * (pref ++ suf).length * (3 ^ ((pref ++ suf).length + 1) * 6 + 1) + 14) := by
  let ePos := S.extPush (.varSqSub v) rfl (le_trans (polyDeg_varSqSub_le v) (by omega))
  let eNeg := ePos.state.extPush (.varSubSq v) rfl (le_trans (polyDeg_varSubSq_le v) (by omega))
  have hpos_lt : ePos.idx < eNeg.state.steps.length := lt_of_lt_of_le ePos.idx_lt eNeg.len_le
  have heP : eNeg.state.line ePos.idx = MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
    rw [eNeg.preserves ePos.idx ePos.idx_lt, ePos.line_eq]; dsimp only [SemiAlgStep.eval]
  have heN : eNeg.state.line eNeg.idx = -(MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
    rw [eNeg.line_eq]; dsimp only [SemiAlgStep.eval]; ring
  let eqBase : SemiAlgEqExt eNeg.state
      (if b then MvPolynomial.X v ^ 2 - MvPolynomial.X v
        else -(MvPolynomial.X v ^ 2 - MvPolynomial.X v)) 0 0 :=
    if hb : b then
      { state := eNeg.state
        idxPos := ePos.idx
        idxNeg := eNeg.idx
        pos_lt := hpos_lt
        neg_lt := eNeg.idx_lt
        pos_eq := by simp [hb, heP]
        neg_eq := by simp [hb, heN]
        len_le := le_refl _
        steps_le := by simp
        size_le := by simp
        preserves := fun _ _ => rfl }
    else
      { state := eNeg.state
        idxPos := eNeg.idx
        idxNeg := ePos.idx
        pos_lt := eNeg.idx_lt
        neg_lt := hpos_lt
        pos_eq := by simp [hb, heN]
        neg_eq := by simp [hb, heP]
        len_le := le_refl _
        steps_le := by simp
        size_le := by simp
        preserves := fun _ _ => rfl }
  have hdeg_mul : polyDeg (if b then
        (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ)
        else -(MvPolynomial.X v ^ 2 - MvPolynomial.X v)) + (pref ++ suf).length ≤ d := by
    have hlen_eq : (pref ++ (v, b) :: suf).length = (pref ++ suf).length + 1 := by
      simp only [List.length_append, List.length_cons]; omega
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, polyDeg_neg] <;>
      exact le_trans (Nat.add_le_add_right (polyDeg_varSqSub_le v) _) (by omega)
  let eMul := eqBase.state.extMulEqBySignedList eqBase.pos_lt eqBase.neg_lt
    eqBase.pos_eq eqBase.neg_eq (pref ++ suf) hdeg_mul
  have halg : (if b then MvPolynomial.X v ^ 2 - MvPolynomial.X v
        else -(MvPolynomial.X v ^ 2 - MvPolynomial.X v)) * signedProd (pref ++ suf) =
      (MvPolynomial.X v - (if b then 1 else 0)) * signedProd (pref ++ (v, b) :: suf) := by
    rw [signedProd_append, signedProd_append]
    change _ * (signedProd pref * signedProd suf) =
      (MvPolynomial.X v - if b then 1 else 0) *
        (signedProd pref * (signedFactor (v, b) * signedProd suf))
    dsimp only [signedFactor]
    cases b <;> simp <;> ring
  have hbase_sz : eNeg.state.totalSize ≤ S.totalSize + 14 := by
    have hp_sz : polyTermSize (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 6 := by
      have := polyTermSize_sub_le (MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) (MvPolynomial.X v)
      have hsq : polyTermSize (MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) ≤ 4 := by
        rw [sq]
        have := polyTermSize_mul_le (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) (MvPolynomial.X v)
        have := polyTermSize_X_le v
        nlinarith
      have := polyTermSize_X_le v
      omega
    have h1' : ePos.state.totalSize ≤ S.totalSize + 7 := by
      have h1 : ePos.state.totalSize ≤ S.totalSize +
          (polyTermSize (MvPolynomial.X v ^ 2 - MvPolynomial.X v :
            MvPolynomial (Fin N) ℚ) + 1) := ePos.size_le
      omega
    have h2' : eNeg.state.totalSize ≤ ePos.state.totalSize + 7 := by
      have h2 : eNeg.state.totalSize ≤ ePos.state.totalSize +
          (polyTermSize (MvPolynomial.X v - MvPolynomial.X v ^ 2 :
            MvPolynomial (Fin N) ℚ) + 1) := eNeg.size_le
      have hneg_eq : (MvPolynomial.X v - MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) =
          -(MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by ring
      rw [hneg_eq, polyTermSize_neg] at h2
      omega
    omega
  have hmul_sz : eMul.state.totalSize ≤ eNeg.state.totalSize +
      2 * (pref ++ suf).length * (3 ^ ((pref ++ suf).length + 1) * 6 + 1) := by
    have h1 := eMul.size_le
    have heq_sz := eqBase.size_le
    have hp6 : polyTermSize (if b then (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ)
        else -(MvPolynomial.X v ^ 2 - MvPolynomial.X v)) ≤ 6 := by
      have hp_sz : polyTermSize (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 6 := by
        have := polyTermSize_sub_le (MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) (MvPolynomial.X v)
        have hsq : polyTermSize (MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) ℚ) ≤ 4 := by
          rw [sq]
          have := polyTermSize_mul_le (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) (MvPolynomial.X v)
          have := polyTermSize_X_le v
          nlinarith
        have := polyTermSize_X_le v
        omega
      cases b
      · simpa only [Bool.false_eq_true, ↓reduceIte, polyTermSize_neg] using hp_sz
      · simpa only [↓reduceIte] using hp_sz
    have hmul_b := Nat.mul_le_mul_left (3 ^ ((pref ++ suf).length + 1)) hp6
    have hmul_c := Nat.mul_le_mul_left (2 * (pref ++ suf).length) (Nat.add_le_add_right hmul_b 1)
    omega
  exact
    { state := eMul.state
      idxPos := eMul.idxPos
      idxNeg := eMul.idxNeg
      pos_lt := eMul.pos_lt
      neg_lt := eMul.neg_lt
      pos_eq := eMul.pos_eq.trans halg
      neg_eq := eMul.neg_eq.trans (congrArg Neg.neg halg)
      len_le := le_trans ePos.len_le (le_trans eNeg.len_le (le_trans eqBase.len_le eMul.len_le))
      steps_le := by
        have h1 := ePos.steps_le
        have h2 := eNeg.steps_le
        have hB := eqBase.steps_le
        have h3 := eMul.steps_le
        omega
      size_le := by
        have := eqBase.size_le
        omega
      preserves := fun i hi => by
        have h1 := ePos.preserves i hi
        have h2 := eNeg.preserves i (lt_of_lt_of_le hi ePos.len_le)
        have hB := eqBase.preserves i (lt_of_lt_of_le hi (le_trans ePos.len_le eNeg.len_le))
        have h3 := eMul.preserves i (lt_of_lt_of_le hi
          (le_trans ePos.len_le (le_trans eNeg.len_le eqBase.len_le)))
        exact h3.trans (hB.trans (h2.trans h1)) }

/-- Sum matching `posIdxs` and `negIdxs` into a `SemiAlgEqExt S P` equation using uniform bound `B`. -/
noncomputable def SemiAlgState.extSumEqIdxs {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (posIdxs negIdxs : List Nat)
    (hpos : ∀ idx ∈ posIdxs, idx < S.steps.length)
    (hneg : ∀ idx ∈ negIdxs, idx < S.steps.length)
    (B : Nat)
    (hB_pos : ∀ idx ∈ posIdxs, polyTermSize (S.line idx) ≤ B)
    (hB_neg : ∀ idx ∈ negIdxs, polyTermSize (S.line idx) ≤ B)
    (P : MvPolynomial (Fin N) ℚ)
    (hP : (posIdxs.map S.line).sum = P)
    (hN : (negIdxs.map S.line).sum = -P) :
    SemiAlgEqExt S P (posIdxs.length + negIdxs.length + 4)
      ((posIdxs.length + 2) * (posIdxs.length * B + 2) +
        (negIdxs.length + 2) * (negIdxs.length * B + 2)) := by
  let e1 := S.extAddList posIdxs hpos B hB_pos
  have hB_neg' : ∀ idx ∈ negIdxs, polyTermSize (e1.state.line idx) ≤ B := fun idx hidx => by
    rw [e1.preserves idx (hneg idx hidx)]
    exact hB_neg idx hidx
  let e2 := e1.state.extAddList negIdxs
    (fun idx hidx => lt_of_lt_of_le (hneg idx hidx) e1.len_le) B hB_neg'
  have hneg_sum : (negIdxs.map e1.state.line).sum = -P := by
    rw [← hN]
    congr 1
    exact List.map_congr_left fun idx hidx => e1.preserves idx (hneg idx hidx)
  exact
    { state := e2.state
      idxPos := e1.idx
      idxNeg := e2.idx
      pos_lt := lt_of_lt_of_le e1.idx_lt e2.len_le
      neg_lt := e2.idx_lt
      pos_eq := (e2.preserves e1.idx e1.idx_lt).trans (e1.line_eq.trans hP)
      neg_eq := e2.line_eq.trans hneg_sum
      len_le := le_trans e1.len_le e2.len_le
      steps_le := by have := e1.steps_le; have := e2.steps_le; omega
      size_le := by have := e1.size_le; have := e2.size_le; omega
      preserves := fun i hi =>
        (e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi) }

end PNP.DynamicSemiAlgProofCore

namespace PNP.AtseriasF2GaussianCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (xorList parityClausesAux parityClausesAux_eval)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff)
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le)
open PNP.MaltsevLinearCSPSeparations (field_inconsistent_has_dual)
open PNP.DynamicSemiAlgProofCore
open PNP.DynamicSemiAlgGHP02Core

/-! ## Section 3: `𝔽₂` Gaussian Elimination (`Atserias15 Lemmas 3–4 & Theorem 1`) -/

/-- Enumerate all `2 ^ vs.length` signed variable lists over `vs : List (Fin n)`. -/
def allSignedLists {n : Nat} : List (Fin n) → List (List (Fin n × Bool))
  | [] => [[]]
  | v :: vs =>
      (allSignedLists vs).map (fun s => (v, true) :: s) ++
      (allSignedLists vs).map (fun s => (v, false) :: s)

/-- `allSignedLists vs` has exact length `2 ^ vs.length`. -/
theorem allSignedLists_length {n : Nat} (vs : List (Fin n)) :
    (allSignedLists vs).length = 2 ^ vs.length := by
  induction vs with
  | nil => simp [allSignedLists]
  | cons v vs ih =>
      simp only [allSignedLists, List.length_append, List.length_map, ih, List.length_cons,
        Nat.pow_succ']
      ring

/-- Every `s ∈ allSignedLists vs` projects back to `s.map Prod.fst = vs`. -/
theorem allSignedLists_map_fst {n : Nat} :
    ∀ {vs : List (Fin n)} {s : List (Fin n × Bool)},
      s ∈ allSignedLists vs → s.map Prod.fst = vs
  | [], s, hs => by simp only [allSignedLists, List.mem_singleton] at hs; subst hs; rfl
  | v :: vs, s, hs => by
      dsimp only [allSignedLists] at hs
      rcases List.mem_append.mp hs with hm | hm <;>
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hm <;>
        simp [allSignedLists_map_fst hs']

/-- Every `s ∈ allSignedLists vs` has length `vs.length`. -/
theorem allSignedLists_elem_length {n : Nat} {vs : List (Fin n)} {s : List (Fin n × Bool)}
    (hs : s ∈ allSignedLists vs) : s.length = vs.length := by
  have := congrArg List.length (allSignedLists_map_fst hs)
  simpa using this

/-- Algebraic partition of unity over `allSignedLists vs`: `∑_{s} signedProd s = 1`. -/
theorem sum_signedProd_allSignedLists {n : Nat} (vs : List (Fin n)) :
    ((allSignedLists vs).map signedProd).sum = 1 := by
  induction vs with
  | nil => simp [allSignedLists, signedProd]
  | cons v vs ih =>
      dsimp only [allSignedLists]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have hT : ((allSignedLists vs).map fun s => signedProd ((v, true) :: s)).sum =
          MvPolynomial.X v * ((allSignedLists vs).map signedProd).sum := by
        clear ih
        induction (allSignedLists vs) with
        | nil => simp
        | cons s ss ihs =>
            simp only [List.map_cons, List.sum_cons, mul_add, ihs]
            congr 1
      have hF : ((allSignedLists vs).map fun s => signedProd ((v, false) :: s)).sum =
          (1 - MvPolynomial.X v) * ((allSignedLists vs).map signedProd).sum := by
        clear ih hT
        induction (allSignedLists vs) with
        | nil => simp
        | cons s ss ihs =>
            simp only [List.map_cons, List.sum_cons, mul_add, ihs]
            congr 1
      change ((allSignedLists vs).map fun s => signedProd ((v, true) :: s)).sum +
        ((allSignedLists vs).map fun s => signedProd ((v, false) :: s)).sum = 1
      rw [hT, hF, ih, mul_one, mul_one]
      ring

/-- Count of positively signed (`true`) coordinates in `s : List (Fin n × Bool)`. -/
def countTrue {n : Nat} (s : List (Fin n × Bool)) : Nat :=
  (s.filter fun p => p.2).length

private theorem countTrue_le_length {n : Nat} (s : List (Fin n × Bool)) :
    countTrue s ≤ s.length :=
  List.length_filter_le _ _

private theorem parity_mismatch_mem_parityClausesAux {n : Nat} :
    ∀ {vs : List (Fin n)} {target : Bool} {s : List (Fin n × Bool)},
      s ∈ allSignedLists vs →
      (countTrue s % 2 == 1) ≠ target →
      (s.map fun p => ⟨p.1, !p.2⟩) ∈ parityClausesAux vs target
  | [], target, s, hs, hmis => by
      simp only [allSignedLists, List.mem_singleton] at hs
      subst hs
      cases target with
      | false => simp [countTrue] at hmis
      | true => simp [parityClausesAux]
  | v :: vs, target, s, hs, hmis => by
      dsimp only [allSignedLists] at hs
      rcases List.mem_append.mp hs with hm | hm <;>
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hm
      · have hct : countTrue ((v, true) :: s') = countTrue s' + 1 := by
          simp [countTrue]
        have hmis' : (countTrue s' % 2 == 1) ≠ !target := by
          rcases Nat.mod_two_eq_zero_or_one (countTrue s') with h0 | h1 <;>
            cases target <;> simp_all [Nat.add_mod]
        have hmem := parity_mismatch_mem_parityClausesAux hs' hmis'
        dsimp only [parityClausesAux]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      · have hct : countTrue ((v, false) :: s') = countTrue s' := by
          simp [countTrue]
        have hmis' : (countTrue s' % 2 == 1) ≠ target := by simpa [hct] using hmis
        have hmem := parity_mismatch_mem_parityClausesAux hs' hmis'
        dsimp only [parityClausesAux]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)

/-- **Atserias15 Lemma 3 (`atserias15_lemma_3`):**
For any `𝔽₂` parity constraint `rowSupport M i` with RHS `b i` and any assignment pattern
`s ∈ allSignedLists (rowSupport M i)` whose parity disagrees with `b i`, derives
`signedProd s = 0` at degree `≤ max 2 ((rowSupport M i).length + 1)` in `poly(|row|, 3^|row|)`
steps and size. -/
noncomputable def atserias15_lemma_3 {m n d : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF M b)) d)
    (i : Fin m) {s : List (Fin n × Bool)} (hs : s ∈ allSignedLists (rowSupport M i))
    (hmis : (countTrue s % 2 == 1) ≠ b i)
    (hdeg : max 2 ((rowSupport M i).length + 1) ≤ d) :
    SemiAlgEqExt S (signedProd s)
      (s.length * (s.length + 1) + 3 * s.length + 6)
      ((s.length + 1) * (3 ^ (s.length + 1) * (3 * s.length + 3) + 1) +
        s.length * (s.length * (3 ^ (s.length + 1) * 6 + 1) + 7) +
        (s.length + 3) * ((s.length + 1) * (3 ^ (s.length + 1) * (3 * s.length + 3)) + 2) + 18) := by
  have hc : (s.map fun p => ⟨p.1, !p.2⟩) ∈ f2LinearSystemCNF M b := by
    dsimp only [f2LinearSystemCNF]
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, parity_mismatch_mem_parityClausesAux hs hmis⟩
  have hlen : s.length = (rowSupport M i).length := allSignedLists_elem_length hs
  exact S.extSignedProdEqZeroOfClause s hc (by omega)

private theorem signedProd_linear_eval_eq {n : Nat} :
    ∀ s : List (Fin n × Bool),
      (((s.map Prod.fst).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℚ)).sum -
        MvPolynomial.C (countTrue s : ℚ)) * signedProd s =
      ((listSplits s).map fun t =>
        (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd s).sum
  | [] => by simp [listSplits, countTrue]
  | (v, sg) :: rest => by
      have ih := signedProd_linear_eval_eq rest
      have hct : countTrue ((v, sg) :: rest) = (if sg then 1 else 0) + countTrue rest := by
        cases sg <;> simp [countTrue, Nat.add_comm]
      have hmid : (listSplits ((v, sg) :: rest)).map (fun t =>
          (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) *
            signedProd ((v, sg) :: rest)) =
          ((MvPolynomial.X v - (if sg then 1 else 0)) * signedProd ((v, sg) :: rest)) ::
          ((listSplits rest).map fun t =>
            signedFactor (v, sg) *
              ((MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd rest)) := by
        dsimp only [listSplits]
        rw [List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        dsimp only [Function.comp_apply, signedProd]
        rw [List.map_cons, List.prod_cons]
        ring
      rw [hmid, List.sum_cons]
      have hmul : ((listSplits rest).map fun t =>
          signedFactor (v, sg) *
            ((MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd rest)).sum =
          signedFactor (v, sg) * ((listSplits rest).map fun t =>
            (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd rest).sum := by
        clear ih hct hmid
        induction (listSplits rest) with
        | nil => simp
        | cons t ts iht => simp only [List.map_cons, List.sum_cons, iht, mul_add]
      rw [hmul, ← ih]
      simp only [List.map_cons, List.sum_cons, hct, Nat.cast_add, map_add]
      have hsp : signedProd ((v, sg) :: rest) = signedFactor (v, sg) * signedProd rest := by
        simp [signedProd]
      rw [hsp]
      cases sg <;> simp <;> ring

private noncomputable def buildVarValSplits {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (ls : List (Fin N × Bool))
    (splits : List (List (Fin N × Bool) × (Fin N × Bool) × List (Fin N × Bool)))
    (hsplits : ∀ t ∈ splits, t.1 ++ t.2.1 :: t.2.2 = ls)
    (hdeg : max 2 (ls.length + 1) ≤ d) :
    { out : SemiAlgState axioms d × List Nat × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + splits.length * (2 * ls.length + 2) ∧
      out.1.totalSize ≤ S.totalSize + splits.length * (2 * ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 14) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.1.length = splits.length ∧
      out.2.2.length = splits.length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line =
        splits.map fun t => (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd ls) ∧
      (out.2.2.map out.1.line =
        splits.map fun t => -((MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd ls)) } := by
  induction splits generalizing S with
  | nil =>
      refine ⟨(S, [], []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, rfl,
        (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
  | cons t rest ih =>
      have ht_eq := hsplits t List.mem_cons_self
      have ht_len : (t.1 ++ t.2.1 :: t.2.2).length = ls.length := congrArg List.length ht_eq
      have ht_rem_len : (t.1 ++ t.2.2).length + 1 = ls.length := by
        simp only [List.length_append, List.length_cons] at ht_len ⊢; omega
      let e1 := S.extVarValMulSignedProdZero t.1 t.2.1.1 t.2.1.2 t.2.2 (by simpa only [ht_len] using hdeg)
      let r2 := ih e1.state (fun u hu => hsplits u (List.mem_cons_of_mem t hu))
      obtain ⟨hle2, hst2, hsz2, hpres2, hl2a, hl2b, hid2a, hid2b, hm2a, hm2b⟩ := r2.property
      have he1_st : e1.state.steps.length ≤ S.steps.length + (2 * ls.length + 2) := by
        have h := e1.steps_le; omega
      have he1_sz : e1.state.totalSize ≤
          S.totalSize + (2 * ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 14) := by
        have h := e1.size_le
        have hpow : 3 ^ ((t.1 ++ t.2.2).length + 1) ≤ 3 ^ (ls.length + 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
        have hmul := Nat.mul_le_mul (show 2 * (t.1 ++ t.2.2).length ≤ 2 * ls.length by omega)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 6 hpow) 1)
        omega
      refine ⟨(r2.1.1, e1.idxPos :: r2.1.2.1, e1.idxNeg :: r2.1.2.2),
        le_trans e1.len_le hle2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have h1 := e1.steps_le
        have hst : rest.length * (2 * ls.length + 2) + (2 * ls.length + 2) =
            (rest.length + 1) * (2 * ls.length + 2) := by ring
        rw [List.length_cons]
        omega
      · dsimp only
        have h1 := e1.size_le
        have hsz : rest.length * (2 * ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 14) +
            (2 * ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 14) =
            (rest.length + 1) * (2 * ls.length * (3 ^ (ls.length + 1) * 6 + 1) + 14) := by ring
        rw [List.length_cons]
        omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hl2a]
      · simp [hl2b]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.pos_lt hle2
        · exact hid2a idx hm
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.neg_lt hle2
        · exact hid2b idx hm
      · simp only [List.map_cons, hpres2 e1.idxPos e1.pos_lt, e1.pos_eq, hm2a, ht_eq]
      · simp only [List.map_cons, hpres2 e1.idxNeg e1.neg_lt, e1.neg_eq, hm2b, ht_eq]

private theorem lem4_sum_size_arith (len S0 S1 S2 B : Nat)
    (h1 : S1 ≤ S0 + len * (2 * len * B + 14))
    (h2 : S2 ≤ S1 + 2 * ((len + 2) * (len * (3 * 3 ^ len) + 2))) :
    S2 ≤ S0 + (len * (2 * len * B + 14) + 2 * ((len + 2) * (len * (3 * 3 ^ len) + 2))) := by
  omega

/-- **Atserias15 Lemma 4 (`atserias15_lemma_4`):**
For any variable list `vs` and sign pattern `s ∈ allSignedLists vs`, derives
`((vs.map X).sum - countTrue s) * signedProd s = 0` at degree `≤ max 2 (vs.length + 1)` in
`poly(vs.length, 3 ^ vs.length)` steps and size. -/
noncomputable def atserias15_lemma_4 {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (vs : List (Fin N)) {s : List (Fin N × Bool)} (hs : s ∈ allSignedLists vs)
    (hdeg : max 2 (vs.length + 1) ≤ d) :
    SemiAlgEqExt S (((vs.map MvPolynomial.X).sum - MvPolynomial.C (countTrue s : ℚ)) * signedProd s)
      (s.length * (2 * s.length + 4) + 4)
      (s.length * (2 * s.length * (3 ^ (s.length + 1) * 6 + 1) + 14) +
        2 * ((s.length + 2) * (s.length * (3 * 3 ^ s.length) + 2))) := by
  have hfst : s.map Prod.fst = vs := allSignedLists_map_fst hs
  have hlen : s.length = vs.length := allSignedLists_elem_length hs
  let splits := listSplits s
  have hsplits_len : splits.length = s.length := listSplits_length s
  let r1 := buildVarValSplits S s splits (fun t ht => listSplits_mem_eq ht) (by omega)
  obtain ⟨hlen1, hst1, hsz1, hpres1, hlen1a, hlen1b, hid1a, hid1b, hmap1a, hmap1b⟩ := r1.property
  let S1 := r1.1.1
  let posIdxs := r1.1.2.1
  let negIdxs := r1.1.2.2
  have hsumP : (posIdxs.map S1.line).sum =
      ((vs.map MvPolynomial.X).sum - MvPolynomial.C (countTrue s : ℚ)) * signedProd s := by
    rw [hmap1a, ← hfst]
    exact (signedProd_linear_eval_eq s).symm
  have hsumN : (negIdxs.map S1.line).sum =
      -(((vs.map MvPolynomial.X).sum - MvPolynomial.C (countTrue s : ℚ)) * signedProd s) := by
    have hneg_sum : ∀ ts : List (List (Fin N × Bool) × (Fin N × Bool) × List (Fin N × Bool)),
        (ts.map fun t => -((MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd s)).sum =
        -((ts.map fun t => (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) * signedProd s)).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t rest iht => simp only [List.map_cons, List.sum_cons, iht]; ring
    rw [hmap1b, hneg_sum, ← hfst, ← signedProd_linear_eval_eq s]
  let B := 3 * 3 ^ s.length
  have hB1 : ∀ idx ∈ posIdxs, polyTermSize (S1.line idx) ≤ B := fun idx hidx => by
    have hmem : S1.line idx ∈ posIdxs.map S1.line := List.mem_map.mpr ⟨idx, hidx, rfl⟩
    rw [hmap1a] at hmem
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
    rw [← ht]
    have hm := polyTermSize_mul_le (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) (signedProd s)
    have hf : polyTermSize (MvPolynomial.X t.2.1.1 -
        (if t.2.1.2 then (1 : MvPolynomial (Fin N) ℚ) else 0)) ≤ 3 := by
      have hsub := polyTermSize_sub_le (MvPolynomial.X t.2.1.1 : MvPolynomial (Fin N) ℚ)
        (if t.2.1.2 then 1 else 0)
      have hx := polyTermSize_X_le t.2.1.1
      have hc : polyTermSize (if t.2.1.2 then (1 : MvPolynomial (Fin N) ℚ) else 0) ≤ 1 := by
        cases t.2.1.2 <;> simp
      omega
    exact le_trans hm (Nat.mul_le_mul hf (polyTermSize_signedProd_le s))
  have hB2 : ∀ idx ∈ negIdxs, polyTermSize (S1.line idx) ≤ B := fun idx hidx => by
    have hmem : S1.line idx ∈ negIdxs.map S1.line := List.mem_map.mpr ⟨idx, hidx, rfl⟩
    rw [hmap1b] at hmem
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
    rw [← ht]
    rw [polyTermSize_neg]
    have hm := polyTermSize_mul_le (MvPolynomial.X t.2.1.1 - (if t.2.1.2 then 1 else 0)) (signedProd s)
    have hf : polyTermSize (MvPolynomial.X t.2.1.1 -
        (if t.2.1.2 then (1 : MvPolynomial (Fin N) ℚ) else 0)) ≤ 3 := by
      have hsub := polyTermSize_sub_le (MvPolynomial.X t.2.1.1 : MvPolynomial (Fin N) ℚ)
        (if t.2.1.2 then 1 else 0)
      have hx := polyTermSize_X_le t.2.1.1
      have hc : polyTermSize (if t.2.1.2 then (1 : MvPolynomial (Fin N) ℚ) else 0) ≤ 1 := by
        cases t.2.1.2 <;> simp
      omega
    exact le_trans hm (Nat.mul_le_mul hf (polyTermSize_signedProd_le s))
  let eAdd := S1.extSumEqIdxs posIdxs negIdxs hid1a hid1b B hB1 hB2 _ hsumP hsumN
  have hr1_st : S1.steps.length ≤ S.steps.length + s.length * (2 * s.length + 2) := by
    refine le_trans hst1 ?_; rw [hsplits_len]
  have hr1_sz : S1.totalSize ≤ S.totalSize + s.length * (2 * s.length * (3 ^ (s.length + 1) * 6 + 1) + 14) := by
    refine le_trans hsz1 ?_; rw [hsplits_len]
  have heAdd_st : eAdd.state.steps.length ≤ S1.steps.length + (s.length + s.length + 4) := by
    refine le_trans eAdd.steps_le ?_; rw [hlen1a, hlen1b, hsplits_len]
  have heAdd_sz : eAdd.state.totalSize ≤ S1.totalSize +
      2 * ((s.length + 2) * (s.length * B + 2)) := by
    refine le_trans eAdd.size_le ?_
    rw [hlen1a, hlen1b, hsplits_len]
    omega
  refine
    { state := eAdd.state
      idxPos := eAdd.idxPos
      idxNeg := eAdd.idxNeg
      pos_lt := eAdd.pos_lt
      neg_lt := eAdd.neg_lt
      pos_eq := eAdd.pos_eq
      neg_eq := eAdd.neg_eq
      len_le := le_trans hlen1 eAdd.len_le
      steps_le := by
        have hmul : s.length * (2 * s.length + 4) = s.length * (2 * s.length + 2) + 2 * s.length := by ring
        omega
      size_le := lem4_sum_size_arith s.length S.totalSize S1.totalSize eAdd.state.totalSize
        (3 ^ (s.length + 1) * 6 + 1) hr1_sz heAdd_sz
      preserves := fun i hi =>
        (eAdd.preserves i (lt_of_lt_of_le hi hlen1)).trans (hpres1 i hi) }

private noncomputable def f2RowSum {n : Nat} (vs : List (Fin n)) : MvPolynomial (Fin n) ℚ :=
  (vs.map MvPolynomial.X).sum

private noncomputable def f2L {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) (k : Nat) : MvPolynomial (Fin n) ℚ :=
  (1 / 2 : ℚ) • ((J.take k).map fun j => f2RowSum (rowSupport A j)).sum +
    MvPolynomial.C ((1 / 2 : ℚ) * ((J.drop k).map fun j => if b j then (1 : ℚ) else 0).sum)

private def f2Occ {m n : Nat} (A : F2Matrix m n) (J : List (Fin m)) (v : Fin n) : Nat :=
  (J.map fun j => if A j v then 1 else 0).sum

private theorem f2RowSum_eq_finRange {m n : Nat} (A : F2Matrix m n) (j : Fin m) :
    f2RowSum (rowSupport A j) =
      ((List.finRange n).map fun v => (if A j v then (1 : ℚ) else 0) • MvPolynomial.X v).sum := by
  dsimp only [f2RowSum, rowSupport]
  induction (List.finRange n) with
  | nil => simp
  | cons v vs ih =>
      rw [List.filter_cons]
      cases hj : A j v <;> simp [hj, ih]

private theorem f2Sum_rowSum_eq_occ {m n : Nat} (A : F2Matrix m n) (J : List (Fin m)) :
    (J.map fun j => f2RowSum (rowSupport A j)).sum =
      ((List.finRange n).map fun v => (f2Occ A J v : ℚ) • MvPolynomial.X v).sum := by
  induction J with
  | nil =>
      simp only [List.map_nil, List.sum_nil, f2Occ]
      exact (List.sum_eq_zero fun p hp => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp; simp).symm
  | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, ih, f2RowSum_eq_finRange A j]
      clear ih
      induction (List.finRange n) with
      | nil => simp
      | cons v vs ihv =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, ← ihv]
          have hpt : (if A j v = true then (1 : ℚ) else 0) • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ) +
              (f2Occ A js v : ℚ) • MvPolynomial.X v =
              (f2Occ A (j :: js) v : ℚ) • MvPolynomial.X v := by
            dsimp only [f2Occ]
            rw [List.map_cons, List.sum_cons, Nat.cast_add, add_smul]
            congr 1
            cases A j v <;> simp
          rw [← hpt]
          abel

private theorem f2Occ_sum_le {m n : Nat} (A : F2Matrix m n) (J : List (Fin m)) :
    ((List.finRange n).map (f2Occ A J)).sum ≤ J.length * n := by
  induction J with
  | nil =>
      have hz : ((List.finRange n).map (f2Occ A [])).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          simp [f2Occ]
      rw [hz]; exact Nat.zero_le _
  | cons j js ih =>
      rw [List.length_cons, Nat.succ_mul]
      have hsplit : ((List.finRange n).map (f2Occ A (j :: js))).sum =
          ((List.finRange n).map fun v => if A j v then 1 else 0).sum +
            ((List.finRange n).map (f2Occ A js)).sum := by
        clear ih
        induction (List.finRange n) with
        | nil => simp
        | cons v vs ihv =>
            simp only [List.map_cons, List.sum_cons, ihv, f2Occ]
            omega
      have hrow_gen : ∀ vs : List (Fin n),
          (vs.map fun v => if A j v then 1 else 0).sum ≤ vs.length := by
        intro vs
        induction vs with
        | nil => simp
        | cons v vs ihv =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            cases A j v <;> simp <;> omega
      have hrow : ((List.finRange n).map fun v => if A j v then 1 else 0).sum ≤ n := by
        simpa [List.length_finRange] using hrow_gen (List.finRange n)
      rw [hsplit]
      omega

private theorem zmod2_sum_map_eq_nat {α : Type} (xs : List α) (P : α → Bool) :
    (xs.map fun i => if P i then (1 : ZMod 2) else 0).sum =
      (((xs.map fun i => if P i then (1 : Nat) else 0).sum : Nat) : ZMod 2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
      cases P x <;> simp

private theorem zmod2_eq_zero_or_one_local (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := x.val_lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h0 | h1
  · left
    exact ZMod.val_injective 2 (by simp [Nat.lt_one_iff.mp h0])
  · right
    exact ZMod.val_injective 2 (by rw [h1]; rfl)

private theorem f2L_base_eq_ghpLin {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) (heven : ∀ v : Fin n, 2 ∣ f2Occ A J v) :
    let terms := ((List.finRange n).map fun v => (v, ((f2Occ A J v / 2 : Nat) : Int))).filter
      fun t => decide (t.2 ≠ 0)
    f2L A b J J.length = ghpLin (unaryTermsOfIntVec terms) := by
  intro terms
  rw [ghpLin_unaryTermsOfIntVec]
  dsimp only [f2L]
  rw [List.take_length, List.drop_length, List.map_nil, List.sum_nil, mul_zero, map_zero, add_zero,
    f2Sum_rowSum_eq_occ]
  have hhalf : (1 / 2 : ℚ) • ((List.finRange n).map fun v =>
        (f2Occ A J v : ℚ) • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum =
      ((List.finRange n).map fun v =>
        ((f2Occ A J v / 2 : Nat) : ℚ) • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum := by
    have hmul : ∀ xs : List (MvPolynomial (Fin n) ℚ),
        (1 / 2 : ℚ) • xs.sum = (xs.map ((1 / 2 : ℚ) • ·)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]
    rw [hmul, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    dsimp only [Function.comp_apply]
    rw [smul_smul]
    congr 1
    obtain ⟨k, hk⟩ := heven v
    rw [hk, Nat.mul_div_right k (by decide : 0 < 2)]
    push_cast
    ring
  rw [hhalf]
  dsimp only [terms]
  clear hhalf heven
  induction (List.finRange n) with
  | nil => simp
  | cons v vs ih =>
      rw [List.map_cons, List.sum_cons]
      conv_rhs => rw [List.map_cons, List.filter_cons]
      by_cases hz : ((f2Occ A J v / 2 : Nat) : Int) = 0
      · have hq : ((f2Occ A J v / 2 : Nat) : ℚ) = 0 := by exact_mod_cast hz
        simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          hq, zero_smul, zero_add]
        exact ih
      · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
          List.sum_cons, Int.cast_natCast, ih]

private theorem f2L_base_terms_len_le {m n : Nat} (A : F2Matrix m n) (J : List (Fin m))
    (hJ : J.length ≤ n + 1) :
    let terms := ((List.finRange n).map fun v => (v, ((f2Occ A J v / 2 : Nat) : Int))).filter
      fun t => decide (t.2 ≠ 0)
    (unaryTermsOfIntVec terms).length ≤ (n + 1) ^ 2 := by
  intro terms
  rw [unaryTermsOfIntVec_length]
  have h1 : (terms.map fun t => t.2.natAbs).sum ≤
      ((List.finRange n).map fun v => f2Occ A J v / 2).sum := by
    dsimp only [terms]
    clear hJ
    induction (List.finRange n) with
    | nil => simp
    | cons v vs ih =>
        rw [List.map_cons, List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hne : ((f2Occ A J v / 2 : Nat) : Int) ≠ 0
        · have hdec : decide (((f2Occ A J v / 2 : Nat) : Int) ≠ 0) = true := decide_eq_true hne
          simp only [hdec, ↓reduceIte, List.map_cons, List.sum_cons, Int.natAbs_natCast]
          omega
        · have hdec : decide (((f2Occ A J v / 2 : Nat) : Int) ≠ 0) = false := decide_eq_false hne
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          omega
  have h2 : ((List.finRange n).map fun v => f2Occ A J v / 2).sum ≤
      ((List.finRange n).map (f2Occ A J)).sum := by
    clear h1 hJ
    induction (List.finRange n) with
    | nil => simp
    | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hd := Nat.div_le_self (f2Occ A J v) 2
        omega
  have h3 := f2Occ_sum_le A J
  have h4 : J.length * n ≤ (n + 1) ^ 2 := by nlinarith
  omega

private theorem f2L_base_terms_empty_of_w0 {m n : Nat} (A : F2Matrix m n) (J : List (Fin m))
    (hw0 : ∀ i : Fin m, (rowSupport A i).length ≤ 0) :
    let terms := ((List.finRange n).map fun v => (v, ((f2Occ A J v / 2 : Nat) : Int))).filter
      fun t => decide (t.2 ≠ 0)
    unaryTermsOfIntVec terms = [] := by
  intro terms
  have hall0 : ∀ v : Fin n, f2Occ A J v = 0 := fun v => by
    dsimp only [f2Occ]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have hmem : v ∉ rowSupport A j := by
      have h0 : rowSupport A j = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hw0 j))
      rw [h0]; exact List.not_mem_nil
    dsimp only [rowSupport] at hmem
    cases hA : A j v
    · simp
    · exfalso; exact hmem (List.mem_filter.mpr ⟨List.mem_finRange v, hA⟩)
  have hflt : terms = [] := by
    dsimp only [terms]
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    simp [hall0 v]
  simp [hflt, unaryTermsOfIntVec]

private theorem f2L_deg_le {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) (k : Nat) :
    polyDeg (f2L A b J k) ≤ 1 := by
  dsimp only [f2L]
  refine le_trans (polyDeg_add_le _ _) (max_le (le_trans (polyDeg_smul_le _ _) ?_)
    (by rw [polyDeg_C]; omega))
  refine polyDeg_list_sum_le _ 1 fun p hp => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  dsimp only [f2RowSum]
  refine polyDeg_list_sum_le _ 1 fun q hq => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
  exact polyDeg_X_le v

private theorem f2L_termSize_le {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) (k : Nat) (hJ : J.length ≤ n + 1) :
    polyTermSize (f2L A b J k) ≤ 2 * (n + 1) ^ 2 + 1 := by
  dsimp only [f2L]
  refine le_trans (polyTermSize_add_le _ _) ?_
  have hC := polyTermSize_C_le (N := n)
    ((1 / 2 : ℚ) * ((J.drop k).map fun j => if b j then (1 : ℚ) else 0).sum)
  have hsum : polyTermSize ((1 / 2 : ℚ) • ((J.take k).map fun j => f2RowSum (rowSupport A j)).sum) ≤
      2 * (n + 1) ^ 2 := by
    refine le_trans (polyTermSize_smul_le _ _) (le_trans (polyTermSize_list_sum_le _) ?_)
    have htake : (J.take k).length ≤ n + 1 :=
      le_trans (by rw [List.length_take]; exact Nat.min_le_right k J.length) hJ
    have hrow : ∀ p ∈ (J.take k).map (fun j => f2RowSum (rowSupport A j)),
        polyTermSize p ≤ 2 * n := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      dsimp only [f2RowSum]
      refine le_trans (polyTermSize_list_sum_le _) ?_
      have hlen : (rowSupport A j).length ≤ n := by
        dsimp only [rowSupport]
        exact le_trans (List.length_filter_le _ _) (by simp)
      have hterm : ((rowSupport A j).map fun v =>
          polyTermSize (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum ≤
          (rowSupport A j).length * 2 := by
        clear hlen htake hJ hC
        induction (rowSupport A j) with
        | nil => simp
        | cons v vs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have hx := polyTermSize_X_le v
            omega
      rw [List.map_map]
      have hcomm : (rowSupport A j).length * 2 ≤ 2 * n := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 hlen
      exact le_trans hterm hcomm
    have htot_gen : ∀ js : List (Fin m),
        (∀ j ∈ js, polyTermSize (f2RowSum (rowSupport A j)) ≤ 2 * n) →
        ((js.map fun j => f2RowSum (rowSupport A j)).map polyTermSize).sum ≤ js.length * (2 * n) := by
      intro js hjs
      induction js with
      | nil => simp
      | cons j rest ihj =>
          have hhd := hjs j List.mem_cons_self
          have htl := ihj fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')
          calc
            (((j :: rest).map fun j => f2RowSum (rowSupport A j)).map polyTermSize).sum
                = polyTermSize (f2RowSum (rowSupport A j)) +
                  ((rest.map fun j => f2RowSum (rowSupport A j)).map polyTermSize).sum := by simp
            _ ≤ 2 * n + rest.length * (2 * n) := Nat.add_le_add hhd htl
            _ = (j :: rest).length * (2 * n) := by
                rw [List.length_cons]
                ring
    have htot : ((J.take k).map (fun j => f2RowSum (rowSupport A j)) |>.map polyTermSize).sum ≤
        (J.take k).length * (2 * n) :=
      htot_gen (J.take k) fun j hj => hrow (f2RowSum (rowSupport A j)) (List.mem_map.mpr ⟨j, hj, rfl⟩)
    have hmul : (J.take k).length * (2 * n) ≤ (n + 1) * (2 * (n + 1)) :=
      Nat.mul_le_mul htake (by omega : 2 * n ≤ 2 * (n + 1))
    have heq : (n + 1) * (2 * (n + 1)) = 2 * (n + 1) ^ 2 := by ring
    omega
  have hn1 : 1 ≤ n + 2 := by omega
  have h12 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : 2 * (n + 1) ^ 2 + 1 ≤ 2 * (n + 2) ^ 2 := by
    have hdiff : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    omega
  omega

private theorem ghpQuad_f2L_termSize_le {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) (k : Nat) (hJ : J.length ≤ n + 1) (c : Int) :
    polyTermSize (ghpQuad (f2L A b J k) c) ≤ 4 * (n + 2) ^ 4 := by
  dsimp only [ghpQuad]
  have h12 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn2 : 4 ≤ (n + 2) ^ 2 := by
    have h : (2 : Nat) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact le_trans (by decide) h
  have h1 : polyTermSize (f2L A b J k - MvPolynomial.C (c : ℚ)) ≤ 2 * (n + 2) ^ 2 := by
    have hsub := polyTermSize_sub_le (f2L A b J k) (MvPolynomial.C (c : ℚ))
    have hL := f2L_termSize_le A b J k hJ
    have hC := polyTermSize_C_le (N := n) (c : ℚ)
    have hdiff : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    omega
  have h2 : polyTermSize (f2L A b J k - MvPolynomial.C ((c : ℚ) + 1)) ≤ 2 * (n + 2) ^ 2 := by
    have hsub := polyTermSize_sub_le (f2L A b J k) (MvPolynomial.C ((c : ℚ) + 1))
    have hL := f2L_termSize_le A b J k hJ
    have hC := polyTermSize_C_le (N := n) ((c : ℚ) + 1)
    have hdiff : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    omega
  have hm := polyTermSize_mul_le (f2L A b J k - MvPolynomial.C (c : ℚ))
    (f2L A b J k - MvPolynomial.C ((c : ℚ) + 1))
  have hmul := le_trans hm (Nat.mul_le_mul h1 h2)
  have heq : 2 * (n + 2) ^ 2 * (2 * (n + 2) ^ 2) = 4 * (n + 2) ^ 4 := by ring
  omega

private theorem f2L_succ_sub {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) {k : Nat} (hk : k < J.length) :
    f2L A b J (k + 1) - f2L A b J k =
      (1 / 2 : ℚ) • (f2RowSum (rowSupport A J[k]) -
        MvPolynomial.C (if b J[k] then (1 : ℚ) else 0)) := by
  dsimp only [f2L]
  have htake : J.take (k + 1) = J.take k ++ [J[k]] := List.take_succ_eq_append_getElem hk
  have hdrop : J.drop k = J[k] :: J.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [htake, hdrop, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    List.map_cons, List.sum_cons]
  simp only [smul_add, map_add, map_mul, ← MvPolynomial.smul_eq_C_mul]
  rw [smul_sub]
  abel

private noncomputable def f2BranchDNext {m : Nat} (b : Fin m → Bool)
    (j : Fin m) (c t : Nat) : Nat :=
  c + (t - (if b j then 1 else 0)) / 2

private noncomputable def f2BranchQ {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) {k : Nat} (hk : k < J.length) (c t : Nat) : MvPolynomial (Fin n) ℚ :=
  -(1 / 2 : ℚ) • ((f2L A b J k - MvPolynomial.C (c : ℚ)) +
    (f2L A b J (k + 1) - MvPolynomial.C ((f2BranchDNext b J[k] c t : Nat) : ℚ) - 1))

private theorem f2BranchQ_deg_le {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) {k : Nat} (hk : k < J.length) (c t : Nat) :
    polyDeg (f2BranchQ A b J hk c t) ≤ 1 := by
  dsimp only [f2BranchQ]
  refine le_trans (polyDeg_smul_le _ _) (le_trans (polyDeg_add_le _ _) (max_le ?_ ?_))
  · refine le_trans (polyDeg_sub_le _ _) (max_le (f2L_deg_le A b J k) (by rw [polyDeg_C]; omega))
  · refine le_trans (polyDeg_sub_le _ _) (max_le (le_trans (polyDeg_sub_le _ _)
      (max_le (f2L_deg_le A b J (k + 1)) (by rw [polyDeg_C]; omega))) (by rw [polyDeg_one]; omega))

private theorem f2BranchQ_termSize_le {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) {k : Nat} (hk : k < J.length) (c t : Nat) (hJ : J.length ≤ n + 1) :
    polyTermSize (f2BranchQ A b J hk c t) ≤ 5 * (n + 2) ^ 2 := by
  dsimp only [f2BranchQ]
  refine le_trans (polyTermSize_smul_le _ _) (le_trans (polyTermSize_add_le _ _) ?_)
  have hL1 := f2L_termSize_le A b J k hJ
  have hL2 := f2L_termSize_le A b J (k + 1) hJ
  have h1 := le_trans (polyTermSize_sub_le (f2L A b J k) (MvPolynomial.C (c : ℚ)))
    (Nat.add_le_add hL1 (polyTermSize_C_le (N := n) _))
  have h2a := le_trans (polyTermSize_sub_le (f2L A b J (k + 1))
      (MvPolynomial.C ((f2BranchDNext b J[k] c t : Nat) : ℚ)))
    (Nat.add_le_add hL2 (polyTermSize_C_le (N := n) _))
  have h2 := le_trans (polyTermSize_sub_le _ (1 : MvPolynomial (Fin n) ℚ))
    (Nat.add_le_add h2a (polyTermSize_one (N := n)).le)
  have h12 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hdiff : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
  have hn2 : 4 ≤ (n + 2) ^ 2 :=
    le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2)
  omega

private theorem f2Quad_shift_eq {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (J : List (Fin m)) {k : Nat} (hk : k < J.length) (c t : Nat)
    (heq_par : (t % 2 == 1) = b J[k]) :
    ghpQuad (f2L A b J (k + 1)) (f2BranchDNext b J[k] c t : Int) +
        (f2RowSum (rowSupport A J[k]) - MvPolynomial.C (t : ℚ)) * f2BranchQ A b J hk c t =
      ghpQuad (f2L A b J k) (c : Int) := by
  let dNext := f2BranchDNext b J[k] c t
  let Q := f2BranchQ A b J hk c t
  let bjNat : Nat := if b J[k] then 1 else 0
  have ht_mod : t % 2 = bjNat := by
    dsimp only [bjNat]
    cases hb : b J[k] <;> rw [hb] at heq_par
    · rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · simp [h0]
      · simp [h1] at heq_par
    · rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · simp [h0] at heq_par
      · simp [h1]
  have hbj_le : bjNat ≤ t := by
    have hmod_le := Nat.mod_le t 2
    omega
  have hdiv2 : 2 * ((t - bjNat) / 2) = t - bjNat := by
    have hdvd : 2 ∣ t - bjNat := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.mul_div_cancel' hdvd
  have hdiff_c : (((dNext : Nat) : ℚ) - (c : ℚ)) = (1 / 2 : ℚ) * ((t : ℚ) - (bjNat : ℚ)) := by
    change (((c + (t - bjNat) / 2 : Nat) : ℚ) - (c : ℚ)) = _
    push_cast
    have hcast : ((2 * ((t - bjNat) / 2) : Nat) : ℚ) = ((t - bjNat : Nat) : ℚ) :=
      congrArg Nat.cast hdiv2
    push_cast at hcast
    rw [Nat.cast_sub hbj_le] at hcast
    linarith
  have hbj_q : (bjNat : ℚ) = if b J[k] then 1 else 0 := by
    dsimp only [bjNat]; cases b J[k] <;> simp
  have hlin : f2L A b J (k + 1) - MvPolynomial.C ((dNext : Nat) : ℚ) -
      (f2L A b J k - MvPolynomial.C (c : ℚ)) =
      (1 / 2 : ℚ) • (f2RowSum (rowSupport A J[k]) - MvPolynomial.C (t : ℚ)) := by
    have h1 : f2L A b J (k + 1) - MvPolynomial.C ((dNext : Nat) : ℚ) -
        (f2L A b J k - MvPolynomial.C (c : ℚ)) =
        (f2L A b J (k + 1) - f2L A b J k) - MvPolynomial.C (((dNext : Nat) : ℚ) - (c : ℚ)) := by
      rw [map_sub]; ring
    rw [h1, f2L_succ_sub A b J hk, hdiff_c, hbj_q, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul]
    simp only [map_mul, map_sub]
    ring
  have hB_eq : f2L A b J (k + 1) =
      f2L A b J k + (1 / 2 : ℚ) • (f2RowSum (rowSupport A J[k]) - MvPolynomial.C (t : ℚ)) +
        (MvPolynomial.C ((dNext : Nat) : ℚ) - MvPolynomial.C (c : ℚ)) := by
    rw [← hlin]
    ring
  change ghpQuad (f2L A b J (k + 1)) (dNext : Int) +
      (f2RowSum (rowSupport A J[k]) - MvPolynomial.C (t : ℚ)) * Q =
    ghpQuad (f2L A b J k) (c : Int)
  dsimp only [ghpQuad, Q, f2BranchQ]
  change _ + _ * (-(1 / 2 : ℚ) • ((f2L A b J k - MvPolynomial.C (c : ℚ)) +
    (f2L A b J (k + 1) - MvPolynomial.C ((dNext : Nat) : ℚ) - 1))) = _
  push_cast
  rw [hB_eq, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  simp only [map_neg, map_add, map_one]
  generalize (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin n) ℚ) = half
  generalize f2L A b J k = L₀
  generalize f2RowSum (rowSupport A J[k]) = R₀
  ring

private theorem pow3_le_pow2_sq (w : Nat) : 3 ^ w ≤ (2 ^ w) ^ 2 := by
  calc
    3 ^ w ≤ 4 ^ w := Nat.pow_le_pow_left (by decide : 3 ≤ 4) w
    _ = (2 ^ 2) ^ w := by norm_num
    _ = (2 ^ w) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm 2 w, Nat.pow_mul]

private theorem f2_lem3_sz_pow2 (len w : Nat) (h : len ≤ w) :
    (len + 1) * (3 ^ (len + 1) * (3 * len + 3) + 1) +
      len * (len * (3 ^ (len + 1) * 6 + 1) + 7) +
      (len + 3) * ((len + 1) * (3 ^ (len + 1) * (3 * len + 3)) + 2) + 18 ≤
      500 * (2 ^ w) ^ 6 := by
  have hlt : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h3s : 3 ^ len ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) h) (pow3_le_pow2_sq w)
  have h3p : 3 ^ (len + 1) ≤ 3 * (2 ^ w) ^ 2 := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_left 3 h3s
  have hl1 : len + 1 ≤ 2 ^ w := by omega
  have hl3 : len + 3 ≤ 3 * 2 ^ w := by omega
  have h3l3 : 3 * len + 3 ≤ 3 * 2 ^ w := by omega
  have hp4 : 1 ≤ (2 ^ w) ^ 4 := Nat.pow_pos hp1
  have hp6 : 1 ≤ (2 ^ w) ^ 6 := Nat.pow_pos hp1
  have hw26 : (2 ^ w) ^ 2 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hw46 : (2 ^ w) ^ 4 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hA : (len + 1) * (3 ^ (len + 1) * (3 * len + 3) + 1) ≤ 10 * (2 ^ w) ^ 4 := by
    have ha1 := Nat.mul_le_mul h3p h3l3
    have ha2 : 3 * (2 ^ w) ^ 2 * (3 * 2 ^ w) + 1 ≤ 10 * (2 ^ w) ^ 3 := by
      have : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
      have hcu : (2 ^ w) ^ 3 = (2 ^ w) ^ 2 * 2 ^ w := by ring
      nlinarith
    have ha3 := Nat.mul_le_mul hl1 (le_trans (Nat.add_le_add_right ha1 1) ha2)
    have h4 : 2 ^ w * (10 * (2 ^ w) ^ 3) = 10 * (2 ^ w) ^ 4 := by ring
    omega
  have hB : len * (len * (3 ^ (len + 1) * 6 + 1) + 7) ≤ 26 * (2 ^ w) ^ 4 := by
    have hb1 : 3 ^ (len + 1) * 6 + 1 ≤ 19 * (2 ^ w) ^ 2 := by
      have : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
      nlinarith
    have hb2 := Nat.mul_le_mul (by omega : len ≤ 2 ^ w) hb1
    have hb3 : len * (3 ^ (len + 1) * 6 + 1) + 7 ≤ 26 * (2 ^ w) ^ 3 := by
      have hcu : (2 ^ w) ^ 3 = 2 ^ w * (2 ^ w) ^ 2 := by ring
      have : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
      nlinarith
    have hb4 := Nat.mul_le_mul (by omega : len ≤ 2 ^ w) hb3
    have h4 : 2 ^ w * (26 * (2 ^ w) ^ 3) = 26 * (2 ^ w) ^ 4 := by ring
    omega
  have hC : (len + 3) * ((len + 1) * (3 ^ (len + 1) * (3 * len + 3)) + 2) ≤ 33 * (2 ^ w) ^ 6 := by
    have hc1 := Nat.mul_le_mul h3p h3l3
    have hc2 : (len + 1) * (3 ^ (len + 1) * (3 * len + 3)) ≤ 9 * (2 ^ w) ^ 4 := by
      have h1 := Nat.mul_le_mul hl1 hc1
      have h4 : 2 ^ w * (3 * (2 ^ w) ^ 2 * (3 * 2 ^ w)) = 9 * (2 ^ w) ^ 4 := by ring
      omega
    have hc3 : (len + 1) * (3 ^ (len + 1) * (3 * len + 3)) + 2 ≤ 11 * (2 ^ w) ^ 4 := by omega
    have hc4 := Nat.mul_le_mul hl3 hc3
    have h5 : 3 * 2 ^ w * (11 * (2 ^ w) ^ 4) = 33 * (2 ^ w) ^ 5 := by ring
    have hw56 : (2 ^ w) ^ 5 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
    omega
  nlinarith

private theorem f2_lem4_sz_pow2 (len w : Nat) (h : len ≤ w) :
    len * (2 * len * (3 ^ (len + 1) * 6 + 1) + 14) +
      2 * ((len + 2) * (len * (3 * 3 ^ len) + 2)) ≤ 100 * (2 ^ w) ^ 4 := by
  have hlt : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h3s : 3 ^ len ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) h) (pow3_le_pow2_sq w)
  have h3p : 3 ^ (len + 1) ≤ 3 * (2 ^ w) ^ 2 := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_left 3 h3s
  have hlen : len ≤ 2 ^ w := by omega
  have hl2 : len + 2 ≤ 2 * 2 ^ w := by omega
  have hsq : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
  have hp3 : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
  have hp4 : 1 ≤ (2 ^ w) ^ 4 := Nat.pow_pos hp1
  have h1 : len * (2 * len * (3 ^ (len + 1) * 6 + 1) + 14) ≤ 52 * (2 ^ w) ^ 4 := by
    have ha : 3 ^ (len + 1) * 6 + 1 ≤ 19 * (2 ^ w) ^ 2 := by nlinarith
    have hb := Nat.mul_le_mul (by omega : 2 * len ≤ 2 * 2 ^ w) ha
    have hcu : 2 * 2 ^ w * (19 * (2 ^ w) ^ 2) = 38 * (2 ^ w) ^ 3 := by ring
    have hc : 2 * len * (3 ^ (len + 1) * 6 + 1) + 14 ≤ 52 * (2 ^ w) ^ 3 := by omega
    have hd := Nat.mul_le_mul hlen hc
    have h4 : 2 ^ w * (52 * (2 ^ w) ^ 3) = 52 * (2 ^ w) ^ 4 := by ring
    omega
  have h2 : 2 * ((len + 2) * (len * (3 * 3 ^ len) + 2)) ≤ 20 * (2 ^ w) ^ 4 := by
    have ha := Nat.mul_le_mul hlen (Nat.mul_le_mul_left 3 h3s)
    have hcu : 2 ^ w * (3 * (2 ^ w) ^ 2) = 3 * (2 ^ w) ^ 3 := by ring
    have hb : len * (3 * 3 ^ len) + 2 ≤ 5 * (2 ^ w) ^ 3 := by omega
    have hc := Nat.mul_le_mul hl2 hb
    have h4 : 2 * 2 ^ w * (5 * (2 ^ w) ^ 3) = 10 * (2 ^ w) ^ 4 := by ring
    omega
  omega

private theorem f2_branch1_sz_arith (len w n S0 S1 S2 S3 S4 Qsz Lsz : Nat)
    (hl : len ≤ w)
    (hs1 : S1 ≤ S0 + len * (3 ^ (len + 1) * (4 * (n + 2) ^ 4) + 1))
    (hs2 : S2 ≤ S1 + 100 * (2 ^ w) ^ 4)
    (hs3 : S3 ≤ S2 + (4 * Qsz + 2) * (2 * Qsz * Lsz + 2))
    (hs4 : S4 ≤ S3 + (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 1))
    (hQ : Qsz ≤ 5 * (n + 2) ^ 2) (hL : Lsz ≤ 2 * (w + 1) * (2 ^ w) ^ 2) :
    S4 ≤ S0 + 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
  have hlt : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hn1 : 1 ≤ n + 2 := by omega
  have hlen : len ≤ 2 ^ w := by omega
  have h3s : 3 ^ len ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hl) (pow3_le_pow2_sq w)
  have h3p : 3 ^ (len + 1) ≤ 3 * (2 ^ w) ^ 2 := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_left 3 h3s
  have hn2 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos hn1
  have hn4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos hn1
  have hn8 : 1 ≤ (n + 2) ^ 8 := Nat.pow_pos hn1
  have hw2 : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
  have hw3 : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
  have hw6 : 1 ≤ (2 ^ w) ^ 6 := Nat.pow_pos hp1
  have hn48 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right hn1 (by decide)
  have hw26 : (2 ^ w) ^ 2 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hw36 : (2 ^ w) ^ 3 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hw46 : (2 ^ w) ^ 4 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have h1 : S1 ≤ S0 + 13 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have hm1 := Nat.mul_le_mul_right (4 * (n + 2) ^ 4) h3p
    have ha : 3 ^ (len + 1) * (4 * (n + 2) ^ 4) + 1 ≤ 13 * (n + 2) ^ 4 * (2 ^ w) ^ 2 := by
      have : 1 ≤ (n + 2) ^ 4 * (2 ^ w) ^ 2 := Nat.mul_pos hn4 hw2
      nlinarith
    have hb := Nat.mul_le_mul hlen ha
    have hcu : 2 ^ w * (13 * (n + 2) ^ 4 * (2 ^ w) ^ 2) = 13 * (n + 2) ^ 4 * (2 ^ w) ^ 3 := by ring
    have hc : 13 * (n + 2) ^ 4 * (2 ^ w) ^ 3 ≤ 13 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 13 hn48) hw36
    omega
  have h2 : S2 ≤ S1 + 100 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have ha : 100 * (2 ^ w) ^ 4 ≤ 100 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
      le_trans (Nat.mul_le_mul_left 100 hw46) (by nlinarith)
    omega
  have h3 : S3 ≤ S2 + 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have hL2 : Lsz ≤ 2 * (2 ^ w) ^ 3 := by
      have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ((2 ^ w) ^ 2) hlt)
      have hL_assoc : 2 * (w + 1) * (2 ^ w) ^ 2 = 2 * ((w + 1) * (2 ^ w) ^ 2) := by ring
      have hcu : 2 * (2 ^ w * (2 ^ w) ^ 2) = 2 * (2 ^ w) ^ 3 := by ring
      omega
    have ha : 4 * Qsz + 2 ≤ 22 * (n + 2) ^ 2 := by omega
    have hb : 2 * Qsz * Lsz + 2 ≤ 22 * (n + 2) ^ 2 * (2 ^ w) ^ 3 := by
      have hm := Nat.mul_le_mul (by omega : 2 * Qsz ≤ 10 * (n + 2) ^ 2) hL2
      have hpos : 1 ≤ (n + 2) ^ 2 * (2 ^ w) ^ 3 := Nat.mul_pos hn2 hw3
      nlinarith
    have hmul := Nat.mul_le_mul ha hb
    have h4 : 22 * (n + 2) ^ 2 * (22 * (n + 2) ^ 2 * (2 ^ w) ^ 3) =
        484 * (n + 2) ^ 4 * (2 ^ w) ^ 3 := by ring
    have h484 : 484 * (n + 2) ^ 4 * (2 ^ w) ^ 3 ≤ 500 * (n + 2) ^ 4 * (2 ^ w) ^ 3 :=
      Nat.mul_le_mul_right ((2 ^ w) ^ 3) (Nat.mul_le_mul_right ((n + 2) ^ 4) (by decide : 484 ≤ 500))
    have h5 : 484 * (n + 2) ^ 4 * (2 ^ w) ^ 3 ≤ 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
      le_trans h484 (Nat.mul_le_mul (Nat.mul_le_mul_left 500 hn48) hw36)
    omega
  have h4 : S4 ≤ S3 + 5 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have ha : 4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 1 ≤ 5 * (n + 2) ^ 4 * (2 ^ w) ^ 2 := by
      have : 1 ≤ (n + 2) ^ 4 * (2 ^ w) ^ 2 := Nat.mul_pos hn4 hw2
      have h5 : 5 * (n + 2) ^ 4 * (2 ^ w) ^ 2 =
          4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + (n + 2) ^ 4 * (2 ^ w) ^ 2 := by ring
      omega
    have hb : 5 * (n + 2) ^ 4 * (2 ^ w) ^ 2 ≤ 5 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 hn48) hw26
    omega
  have hcoeff : 13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 100 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) +
      500 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) ≤
      10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have : 618 ≤ 10 ^ 4 := by decide
    have hmul := Nat.mul_le_mul_right ((n + 2) ^ 8 * (2 ^ w) ^ 6) this
    have hring : 618 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) =
        13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 100 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) +
        500 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
    have hring2 : 10 ^ 4 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) = 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by ring
    omega
  have ha1 : 13 * (n + 2) ^ 8 * (2 ^ w) ^ 6 = 13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
  have ha2 : 100 * (n + 2) ^ 8 * (2 ^ w) ^ 6 = 100 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
  have ha3 : 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 = 500 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
  have ha4 : 5 * (n + 2) ^ 8 * (2 ^ w) ^ 6 = 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
  omega

private theorem f2_branch2_sz_arith (len w n S0 S1 S2 : Nat) (hl : len ≤ w)
    (hs1 : S1 ≤ S0 + 500 * (2 ^ w) ^ 6)
    (hs2 : S2 ≤ S1 + (4 * (4 * (n + 2) ^ 4) + 2) * (2 * (4 * (n + 2) ^ 4) * 3 ^ len + 2)) :
    S2 ≤ S0 + 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hn1 : 1 ≤ n + 2 := by omega
  have h3s : 3 ^ len ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hl) (pow3_le_pow2_sq w)
  have hn4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos hn1
  have hn8 : 1 ≤ (n + 2) ^ 8 := Nat.pow_pos hn1
  have hw2 : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
  have hw6 : 1 ≤ (2 ^ w) ^ 6 := Nat.pow_pos hp1
  have hw26 : (2 ^ w) ^ 2 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have ha : 4 * (4 * (n + 2) ^ 4) + 2 ≤ 18 * (n + 2) ^ 4 := by omega
  have hb : 2 * (4 * (n + 2) ^ 4) * 3 ^ len + 2 ≤ 10 * (n + 2) ^ 4 * (2 ^ w) ^ 2 := by
    have hm := Nat.mul_le_mul_left (8 * (n + 2) ^ 4) h3s
    have hpos : 1 ≤ (n + 2) ^ 4 * (2 ^ w) ^ 2 := Nat.mul_pos hn4 hw2
    have h8 : 2 * (4 * (n + 2) ^ 4) * 3 ^ len = 8 * (n + 2) ^ 4 * 3 ^ len := by ring
    have h10 : 10 * (n + 2) ^ 4 * (2 ^ w) ^ 2 =
        8 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 2 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) := by ring
    have ha' : 8 * (n + 2) ^ 4 * 3 ^ len = 8 * (n + 2) ^ 4 * 3 ^ len := rfl
    omega
  have hmul := Nat.mul_le_mul ha hb
  have heq : 18 * (n + 2) ^ 4 * (10 * (n + 2) ^ 4 * (2 ^ w) ^ 2) =
      180 * (n + 2) ^ 8 * (2 ^ w) ^ 2 := by ring
  have h2_b : 180 * (n + 2) ^ 8 * (2 ^ w) ^ 2 ≤ 180 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
    Nat.mul_le_mul_left _ hw26
  have h1_b : 500 * (2 ^ w) ^ 6 ≤ 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
    Nat.mul_le_mul_right ((2 ^ w) ^ 6) (Nat.mul_le_mul_left 500 hn8)
  have hsum : 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 + 180 * (n + 2) ^ 8 * (2 ^ w) ^ 6 ≤
      10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have hmul' := Nat.mul_le_mul_right ((n + 2) ^ 8 * (2 ^ w) ^ 6) (by decide : 680 ≤ 10 ^ 4)
    have hring1 : 680 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) =
        500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 + 180 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by ring
    have hring2 : 10 ^ 4 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) = 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by ring
    omega
  omega

private theorem f2_branch1_st_arith (w n S0 S1 S2 S3 S4 Qsz : Nat)
    (h1 : S1 ≤ S0 + w) (h2 : S2 ≤ S1 + (w * (2 * w + 4) + 4))
    (h3 : S3 ≤ S2 + (4 * Qsz + 2)) (h4 : S4 ≤ S3 + 1) (hQ : Qsz ≤ 5 * (n + 2) ^ 2) :
    S4 ≤ S0 + (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) := by
  have hn2 : 4 ≤ (n + 2) ^ 2 :=
    le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2)
  have hmul : 4 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hn2
  have h4' : (n + 2) ^ 2 * (n + 2) ^ 2 = (n + 2) ^ 4 := by ring
  have ha : w * (2 * w + 4) = 2 * (w * w) + 4 * w := by ring
  have hb : 2 * (w + 3) ^ 2 + 12 = 2 * (w * w) + 12 * w + 30 := by ring
  omega

private theorem f2_branch1_mulq_sz_arith (len w n S0 S1 S2 Qsz Lsz : Nat)
    (_hl : len ≤ w) (hs1 : S1 ≤ S0 + 100 * (2 ^ w) ^ 4)
    (hs2 : S2 ≤ S1 + (4 * Qsz + 2) * (2 * Qsz * Lsz + 2))
    (hQ : Qsz ≤ 5 * (n + 2) ^ 2) (hL : Lsz ≤ 2 * (w + 1) * (2 ^ w) ^ 2) :
    S2 ≤ S0 + (100 * (2 ^ w) ^ 4 + 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6) := by
  have hlt : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hn1 : 1 ≤ n + 2 := by omega
  have hn2 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos hn1
  have hn48 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right hn1 (by decide)
  have hw2 : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
  have hw3 : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
  have hw36 : (2 ^ w) ^ 3 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hL2 : Lsz ≤ 2 * (2 ^ w) ^ 3 := by
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ((2 ^ w) ^ 2) hlt)
    have hL_assoc : 2 * (w + 1) * (2 ^ w) ^ 2 = 2 * ((w + 1) * (2 ^ w) ^ 2) := by ring
    have hcu : 2 * (2 ^ w * (2 ^ w) ^ 2) = 2 * (2 ^ w) ^ 3 := by ring
    omega
  have ha : 4 * Qsz + 2 ≤ 22 * (n + 2) ^ 2 := by omega
  have hb : 2 * Qsz * Lsz + 2 ≤ 22 * (n + 2) ^ 2 * (2 ^ w) ^ 3 := by
    have hm := Nat.mul_le_mul (by omega : 2 * Qsz ≤ 10 * (n + 2) ^ 2) hL2
    have hpos : 1 ≤ (n + 2) ^ 2 * (2 ^ w) ^ 3 := Nat.mul_pos hn2 hw3
    nlinarith
  have hmul := Nat.mul_le_mul ha hb
  have h4 : 22 * (n + 2) ^ 2 * (22 * (n + 2) ^ 2 * (2 ^ w) ^ 3) = 484 * (n + 2) ^ 4 * (2 ^ w) ^ 3 := by ring
  have h484 : 484 * (n + 2) ^ 4 * (2 ^ w) ^ 3 ≤ 500 * (n + 2) ^ 4 * (2 ^ w) ^ 3 :=
    Nat.mul_le_mul_right ((2 ^ w) ^ 3) (Nat.mul_le_mul_right ((n + 2) ^ 4) (by decide : 484 ≤ 500))
  have h5 : 484 * (n + 2) ^ 4 * (2 ^ w) ^ 3 ≤ 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 :=
    le_trans h484 (Nat.mul_le_mul (Nat.mul_le_mul_left 500 hn48) hw36)
  omega

private noncomputable def buildF2BranchMulQ {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (j : Fin m)
    (hj_w : (rowSupport A j).length ≤ w)
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (s : List (Fin n × Bool)) (hs : s ∈ allSignedLists (rowSupport A j)) (Q : MvPolynomial (Fin n) ℚ)
    (_hQ_deg : polyDeg Q ≤ 1) (hQ_sz2 : polyTermSize Q ≤ 5 * (n + 2) ^ 2) :
    SemiAlgEqExt S
      (Q * ((f2RowSum (rowSupport A j) - MvPolynomial.C (countTrue s : ℚ)) * signedProd s))
      (w * (2 * w + 4) + 4 + (20 * (n + 2) ^ 2 + 2))
      (100 * (2 ^ w) ^ 4 + 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6) := by
  have hs_len : s.length = (rowSupport A j).length := allSignedLists_elem_length hs
  have hdeg_lem : max 2 ((rowSupport A j).length + 1) ≤ w + 2 := by omega
  let eLem := atserias15_lemma_4 S (rowSupport A j) hs hdeg_lem
  have hLem_deg : polyDeg ((f2RowSum (rowSupport A j) - MvPolynomial.C (countTrue s : ℚ)) *
      signedProd s) + polyDeg Q ≤ w + 2 := by
    have hm := polyDeg_mul_le (f2RowSum (rowSupport A j) - MvPolynomial.C (countTrue s : ℚ))
      (signedProd s)
    have hr : polyDeg (f2RowSum (rowSupport A j) - MvPolynomial.C (countTrue s : ℚ)) ≤ 1 := by
      refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (by rw [polyDeg_C]; omega))
      dsimp only [f2RowSum]
      refine polyDeg_list_sum_le _ 1 fun p hp => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      exact polyDeg_X_le v
    have hs_d := polyDeg_signedProd_le s
    omega
  let eMulQ := eLem.state.extMulEqByPoly eLem.pos_lt eLem.neg_lt eLem.pos_eq eLem.neg_eq Q hLem_deg
  have hs_3 : 3 ^ s.length ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)) (pow3_le_pow2_sq w)
  have hLemP_sz : polyTermSize ((f2RowSum (rowSupport A j) - MvPolynomial.C (countTrue s : ℚ)) *
      signedProd s) ≤ 2 * (w + 1) * (2 ^ w) ^ 2 := by
    have hm := polyTermSize_mul_le (f2RowSum (rowSupport A j) - MvPolynomial.C (countTrue s : ℚ))
      (signedProd s)
    have hsub := polyTermSize_sub_le (f2RowSum (rowSupport A j)) (MvPolynomial.C (countTrue s : ℚ))
    have hr : polyTermSize (f2RowSum (rowSupport A j)) ≤ 2 * w := by
      dsimp only [f2RowSum]
      refine le_trans (polyTermSize_list_sum_le _) ?_
      have hgo : ∀ vs : List (Fin n),
          (vs.map fun v => polyTermSize (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum ≤
          2 * vs.length := by
        intro vs; induction vs with
        | nil => simp
        | cons v vs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have := polyTermSize_X_le v; omega
      rw [List.map_map]
      exact le_trans (hgo _) (by omega)
    have hC := polyTermSize_C_le (N := n) (countTrue s : ℚ)
    have hs_sz := le_trans (polyTermSize_signedProd_le s) hs_3
    exact le_trans hm (Nat.mul_le_mul (by omega) hs_sz)
  have heLem_sz : eLem.state.totalSize ≤ S.totalSize + 100 * (2 ^ w) ^ 4 :=
    le_trans eLem.size_le (Nat.add_le_add_left (f2_lem4_sz_pow2 s.length w (by omega)) _)
  have heLem_st : eLem.state.steps.length ≤ S.steps.length + (w * (2 * w + 4) + 4) := by
    have hm := Nat.mul_le_mul (by omega : s.length ≤ w) (by omega : 2 * s.length + 4 ≤ 2 * w + 4)
    exact le_trans eLem.steps_le (Nat.add_le_add_left (Nat.add_le_add_right hm 4) _)
  have heMulQ_st : eMulQ.state.steps.length ≤ eLem.state.steps.length + (20 * (n + 2) ^ 2 + 2) :=
    le_trans eMulQ.steps_le (Nat.add_le_add_left (by omega) _)
  exact
    { state := eMulQ.state
      idxPos := eMulQ.idxPos
      idxNeg := eMulQ.idxNeg
      pos_lt := eMulQ.pos_lt
      neg_lt := eMulQ.neg_lt
      pos_eq := eMulQ.pos_eq
      neg_eq := eMulQ.neg_eq
      len_le := le_trans eLem.len_le eMulQ.len_le
      steps_le := by omega
      size_le := f2_branch1_mulq_sz_arith s.length w n S.totalSize eLem.state.totalSize
        eMulQ.state.totalSize _ _ (by omega) heLem_sz eMulQ.size_le hQ_sz2 hLemP_sz
      preserves := fun i hi =>
        (eMulQ.preserves i (lt_of_lt_of_le hi eLem.len_le)).trans (eLem.preserves i hi) }

private theorem f2_branch1_outer_st_arith (w n S0 S1 S2 S3 : Nat)
    (h1 : S1 ≤ S0 + w)
    (h2 : S2 ≤ S1 + (w * (2 * w + 4) + 4 + (20 * (n + 2) ^ 2 + 2)))
    (h3 : S3 ≤ S2 + 1) :
    S3 ≤ S0 + (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) := by
  have hn2 : 4 ≤ (n + 2) ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2)
  have hmul : 4 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hn2
  have h4' : (n + 2) ^ 2 * (n + 2) ^ 2 = (n + 2) ^ 4 := by ring
  have ha : w * (2 * w + 4) = 2 * (w * w) + 4 * w := by ring
  have hb : 2 * (w + 3) ^ 2 + 12 = 2 * (w * w) + 12 * w + 30 := by ring
  omega

private theorem f2_branch1_outer_sz_arith (len w n S0 S1 S2 S3 : Nat) (hl : len ≤ w)
    (hs1 : S1 ≤ S0 + len * (3 ^ (len + 1) * (4 * (n + 2) ^ 4) + 1))
    (hs2 : S2 ≤ S1 + (100 * (2 ^ w) ^ 4 + 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6))
    (hs3 : S3 ≤ S2 + (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 1)) :
    S3 ≤ S0 + 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
  have hlt : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hlen : len ≤ 2 ^ w := by omega
  have h3s : 3 ^ len ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hl) (pow3_le_pow2_sq w)
  have h3p : 3 ^ (len + 1) ≤ 3 * (2 ^ w) ^ 2 := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_left 3 h3s
  have hn1 : 1 ≤ n + 2 := by omega
  have hn4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos hn1
  have hn8 : 1 ≤ (n + 2) ^ 8 := Nat.pow_pos hn1
  have hw2 : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
  have hw6 : 1 ≤ (2 ^ w) ^ 6 := Nat.pow_pos hp1
  have hn48 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right hn1 (by decide)
  have hw26 : (2 ^ w) ^ 2 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hw36 : (2 ^ w) ^ 3 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have hw46 : (2 ^ w) ^ 4 ≤ (2 ^ w) ^ 6 := Nat.pow_le_pow_right hp1 (by decide)
  have h1 : S1 ≤ S0 + 13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by
    have hm1 := Nat.mul_le_mul_right (4 * (n + 2) ^ 4) h3p
    have ha : 3 ^ (len + 1) * (4 * (n + 2) ^ 4) + 1 ≤ 13 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) := by
      have hm1' : 3 ^ (len + 1) * (4 * (n + 2) ^ 4) ≤ 12 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) := by
        have hring : 3 * (2 ^ w) ^ 2 * (4 * (n + 2) ^ 4) = 12 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) := by ring
        omega
      have : 1 ≤ (n + 2) ^ 4 * (2 ^ w) ^ 2 := Nat.mul_pos hn4 hw2
      omega
    have hb := Nat.mul_le_mul hlen ha
    have hcu : 2 ^ w * (13 * ((n + 2) ^ 4 * (2 ^ w) ^ 2)) = 13 * ((n + 2) ^ 4 * (2 ^ w) ^ 3) := by ring
    have hc : 13 * ((n + 2) ^ 4 * (2 ^ w) ^ 3) ≤ 13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) :=
      Nat.mul_le_mul_left 13 (Nat.mul_le_mul hn48 hw36)
    omega
  have h2a : 100 * (2 ^ w) ^ 4 ≤ 100 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by
    have hm := Nat.mul_le_mul_left 100 (Nat.mul_le_mul hn8 hw46)
    have hl' : 100 * (1 * (2 ^ w) ^ 4) = 100 * (2 ^ w) ^ 4 := by ring
    omega
  have h2b : 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6 = 500 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
  have h3' : 4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 1 ≤ 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by
    have hpos : 1 ≤ (n + 2) ^ 4 * (2 ^ w) ^ 2 := Nat.mul_pos hn4 hw2
    have ha : 4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 1 ≤ 5 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) := by
      have h4 : 4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 = 4 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) := by ring
      omega
    have hb : 5 * ((n + 2) ^ 4 * (2 ^ w) ^ 2) ≤ 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) :=
      Nat.mul_le_mul_left 5 (Nat.mul_le_mul hn48 hw26)
    omega
  have hcoeff : 13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 100 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) +
      500 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) ≤
      10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by
    have : 618 ≤ 10 ^ 4 := by decide
    have hm := Nat.mul_le_mul_right ((n + 2) ^ 8 * (2 ^ w) ^ 6) this
    have hring1 : 618 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) =
        13 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 100 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) +
        500 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) + 5 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
    have hring2 : 10 ^ 4 * ((n + 2) ^ 8 * (2 ^ w) ^ 6) = 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 := by ring
    omega
  omega

private theorem f2_branch1_sum_eq {n : Nat} (P0 P1 R Q S : MvPolynomial (Fin n) ℚ)
    (hid : P1 + R * Q = P0) :
    P1 * S + Q * (R * S) = P0 * S := by
  rw [← hid]; ring

private theorem f2_branch1_fin_sz_arith {n : Nat} (n' w S2 S3 : Nat) (P0 S0 Lsum : MvPolynomial (Fin n) ℚ)
    (ha : S3 ≤ S2 + (polyTermSize Lsum + 1))
    (hb : Lsum = P0 * S0)
    (hP0 : polyTermSize P0 ≤ 4 * (n' + 2) ^ 4)
    (hS0 : polyTermSize S0 ≤ (2 ^ w) ^ 2) :
    S3 ≤ S2 + (4 * (n' + 2) ^ 4 * (2 ^ w) ^ 2 + 1) := by
  have hm := polyTermSize_mul_le P0 S0
  have h2 := le_trans hm (Nat.mul_le_mul hP0 hS0)
  rw [hb] at ha
  omega

private noncomputable def buildF2PatternBranchFin {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (s : List (Fin n × Bool))
    (hpar : (countTrue s % 2 == 1) = b J[k])
    (eMul : SemiAlgExt S
      (ghpQuad (f2L A b J (k + 1)) (f2BranchDNext b J[k] c (countTrue s) : Int) * signedProd s)
      s.length
      (s.length * (3 ^ (s.length + 1) *
        polyTermSize (ghpQuad (f2L A b J (k + 1))
          (f2BranchDNext b J[k] c (countTrue s) : Int)) + 1)))
    (eMulQ : SemiAlgEqExt eMul.state
      (f2BranchQ A b J hk c (countTrue s) *
        ((f2RowSum (rowSupport A J[k]) - MvPolynomial.C (countTrue s : ℚ)) * signedProd s))
      (w * (2 * w + 4) + 4 + (20 * (n + 2) ^ 2 + 2))
      (100 * (2 ^ w) ^ 4 + 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6))
    (hs_len : s.length = (rowSupport A J[k]).length)
    (eFin : SemiAlgExt eMulQ.state
      (eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos)
      1
      (polyTermSize (eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos) + 1)) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int) * signedProd s)
      (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12)
      (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) := by
  have hj_w : (rowSupport A J[k]).length ≤ w := hwt J[k]
  have hQ_sz : polyTermSize (ghpQuad (f2L A b J k) (c : Int)) ≤ 4 * (n + 2) ^ 4 :=
    ghpQuad_f2L_termSize_le A b J k hJ (c : Int)
  have hs_3 : 3 ^ s.length ≤ (2 ^ w) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)) (pow3_le_pow2_sq w)
  have hsum_val : eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos =
      ghpQuad (f2L A b J k) (c : Int) * signedProd s := by
    rw [eMulQ.preserves eMul.idx eMul.idx_lt, eMul.line_eq, eMulQ.pos_eq]
    exact f2_branch1_sum_eq _ _ _ _ _ (f2Quad_shift_eq A b J hk c (countTrue s) hpar)
  have hQd_sz := ghpQuad_f2L_termSize_le A b J (k + 1) hJ
    (f2BranchDNext b J[k] c (countTrue s) : Int)
  have heMul_sz : eMul.state.totalSize ≤
      S.totalSize + s.length * (3 ^ (s.length + 1) * (4 * (n + 2) ^ 4) + 1) := by
    have h := eMul.size_le
    have hm := Nat.mul_le_mul_left (3 ^ (s.length + 1)) hQd_sz
    have hm2 := Nat.mul_le_mul_left s.length (Nat.add_le_add_right hm 1)
    exact le_trans h (Nat.add_le_add_left hm2 _)
  have hFin_step_sz : eFin.state.totalSize ≤
      eMulQ.state.totalSize + (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2 + 1) :=
    f2_branch1_fin_sz_arith n w eMulQ.state.totalSize eFin.state.totalSize
      (ghpQuad (f2L A b J k) (c : Int)) (signedProd s)
      (eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos)
      eFin.size_le hsum_val hQ_sz (le_trans (polyTermSize_signedProd_le s) hs_3)
  have heMul_st : eMul.state.steps.length ≤ S.steps.length + w :=
    le_trans eMul.steps_le (Nat.add_le_add_left (le_trans (le_of_eq hs_len) hj_w) _)
  exact
    { state := eFin.state
      idx := eFin.idx
      idx_lt := eFin.idx_lt
      line_eq := eFin.line_eq.trans hsum_val
      len_le := le_trans eMul.len_le (le_trans eMulQ.len_le eFin.len_le)
      steps_le := f2_branch1_outer_st_arith w n S.steps.length eMul.state.steps.length
        eMulQ.state.steps.length eFin.state.steps.length heMul_st eMulQ.steps_le eFin.steps_le
      size_le := f2_branch1_outer_sz_arith s.length w n S.totalSize eMul.state.totalSize
        eMulQ.state.totalSize eFin.state.totalSize (le_trans (le_of_eq hs_len) hj_w)
        heMul_sz eMulQ.size_le hFin_step_sz
      preserves := fun i hi => by
        have h1 := eMul.preserves i hi
        have h2 := eMulQ.preserves i (lt_of_lt_of_le hi eMul.len_le)
        have h3 := eFin.preserves i (lt_of_lt_of_le hi (le_trans eMul.len_le eMulQ.len_le))
        exact h3.trans (h2.trans h1) }

private noncomputable def buildF2PatternBranchStep2 {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (s : List (Fin n × Bool)) (_hs : s ∈ allSignedLists (rowSupport A J[k]))
    (hpar : (countTrue s % 2 == 1) = b J[k])
    (hs_len : s.length = (rowSupport A J[k]).length)
    (eMul : SemiAlgExt S
      (ghpQuad (f2L A b J (k + 1)) (f2BranchDNext b J[k] c (countTrue s) : Int) * signedProd s)
      s.length
      (s.length * (3 ^ (s.length + 1) *
        polyTermSize (ghpQuad (f2L A b J (k + 1))
          (f2BranchDNext b J[k] c (countTrue s) : Int)) + 1)))
    (eMulQ : SemiAlgEqExt eMul.state
      (f2BranchQ A b J hk c (countTrue s) *
        ((f2RowSum (rowSupport A J[k]) - MvPolynomial.C (countTrue s : ℚ)) * signedProd s))
      (w * (2 * w + 4) + 4 + (20 * (n + 2) ^ 2 + 2))
      (100 * (2 ^ w) ^ 4 + 500 * (n + 2) ^ 8 * (2 ^ w) ^ 6)) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int) * signedProd s)
      (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12)
      (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) :=
  buildF2PatternBranchFin A b J hwt hJ hk c S s hpar eMul eMulQ hs_len
    (eMulQ.state.extAdd (lt_of_lt_of_le eMul.idx_lt eMulQ.len_le) eMulQ.pos_lt)

private noncomputable def buildF2PatternBranchStep1 {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (s : List (Fin n × Bool)) (hs : s ∈ allSignedLists (rowSupport A J[k]))
    (hpar : (countTrue s % 2 == 1) = b J[k])
    (hs_len : s.length = (rowSupport A J[k]).length)
    (eMul : SemiAlgExt S
      (ghpQuad (f2L A b J (k + 1)) (f2BranchDNext b J[k] c (countTrue s) : Int) * signedProd s)
      s.length
      (s.length * (3 ^ (s.length + 1) *
        polyTermSize (ghpQuad (f2L A b J (k + 1))
          (f2BranchDNext b J[k] c (countTrue s) : Int)) + 1))) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int) * signedProd s)
      (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12)
      (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) :=
  buildF2PatternBranchStep2 A b J hwt hJ hk c S s hs hpar hs_len eMul
    (buildF2BranchMulQ A b J[k] (hwt J[k]) eMul.state s hs
      (f2BranchQ A b J hk c (countTrue s))
      (f2BranchQ_deg_le A b J hk c (countTrue s))
      (f2BranchQ_termSize_le A b J hk c (countTrue s) hJ))

private noncomputable def buildF2PatternBranchMatch {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (_hc : c ≤ (k + 1) * (n + 1))
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ (k + 2) * (n + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int))
    (s : List (Fin n × Bool)) (hs : s ∈ allSignedLists (rowSupport A J[k]))
    (hpar : (countTrue s % 2 == 1) = b J[k]) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int) * signedProd s)
      (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12)
      (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) := by
  have hs_len : s.length = (rowSupport A J[k]).length := allSignedLists_elem_length hs
  have hj_w : (rowSupport A J[k]).length ≤ w := hwt J[k]
  have hj_n : (rowSupport A J[k]).length ≤ n := by
    dsimp only [rowSupport]; exact le_trans (List.length_filter_le _ _) (by simp)
  have ht_le : countTrue s ≤ n := le_trans (countTrue_le_length s) (by omega)
  have hdNext_le : f2BranchDNext b J[k] c (countTrue s) ≤ (k + 2) * (n + 1) := by
    dsimp only [f2BranchDNext]
    have hdiv : (countTrue s - (if b J[k] then 1 else 0)) / 2 ≤ n :=
      le_trans (Nat.div_le_self _ 2) (by omega)
    rw [Nat.succ_mul]
    omega
  obtain ⟨hd_lt, hd_eq⟩ := hnext (f2BranchDNext b J[k] c (countTrue s)) hdNext_le
  have hdeg_s : polyDeg (ghpQuad (f2L A b J (k + 1)) (f2BranchDNext b J[k] c (countTrue s) : Int)) +
      s.length ≤ w + 2 := by
    dsimp only [ghpQuad]
    have h1 := f2L_deg_le A b J (k + 1)
    have h2 := polyDeg_sub_le (f2L A b J (k + 1))
      (MvPolynomial.C ((f2BranchDNext b J[k] c (countTrue s) : Int) : ℚ))
    have h3 := polyDeg_sub_le (f2L A b J (k + 1))
      (MvPolynomial.C (((f2BranchDNext b J[k] c (countTrue s) : Int) : ℚ) + 1))
    have h4 := polyDeg_mul_le
      (f2L A b J (k + 1) - MvPolynomial.C ((f2BranchDNext b J[k] c (countTrue s) : Int) : ℚ))
      (f2L A b J (k + 1) - MvPolynomial.C (((f2BranchDNext b J[k] c (countTrue s) : Int) : ℚ) + 1))
    simp only [polyDeg_C, Nat.max_zero] at h2 h3
    omega
  exact buildF2PatternBranchStep1 A b J hwt hJ hk c S s hs hpar hs_len
    (S.extMulSignedList hd_lt hd_eq s hdeg_s)

private noncomputable def buildF2PatternBranchMismatch {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (_hk : k < J.length) (c : Nat) (_hc : c ≤ (k + 1) * (n + 1))
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (s : List (Fin n × Bool)) (hs : s ∈ allSignedLists (rowSupport A J[k]))
    (hmis : (countTrue s % 2 == 1) ≠ b J[k]) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int) * signedProd s)
      (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12)
      (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) := by
  let j := J[k]
  have hs_len : s.length = (rowSupport A j).length := allSignedLists_elem_length hs
  have hj_w : (rowSupport A j).length ≤ w := hwt j
  have hdeg_lem : max 2 ((rowSupport A j).length + 1) ≤ w + 2 := by omega
  have hQ_sz : polyTermSize (ghpQuad (f2L A b J k) (c : Int)) ≤ 4 * (n + 2) ^ 4 :=
    ghpQuad_f2L_termSize_le A b J k hJ (c : Int)
  let eLem := atserias15_lemma_3 A b S j hs hmis hdeg_lem
  have hQ_deg : polyDeg (signedProd s) + polyDeg (ghpQuad (f2L A b J k) (c : Int)) ≤ w + 2 := by
    dsimp only [ghpQuad]
    have h1 := f2L_deg_le A b J k
    have h2 := polyDeg_sub_le (f2L A b J k) (MvPolynomial.C ((c : Int) : ℚ))
    have h3 := polyDeg_sub_le (f2L A b J k) (MvPolynomial.C (((c : Int) : ℚ) + 1))
    have h4 := polyDeg_mul_le (f2L A b J k - MvPolynomial.C ((c : Int) : ℚ))
      (f2L A b J k - MvPolynomial.C (((c : Int) : ℚ) + 1))
    have hs_d := polyDeg_signedProd_le s
    simp only [polyDeg_C, Nat.max_zero] at h2 h3
    omega
  let eMul := eLem.state.extMulEqByPoly eLem.pos_lt eLem.neg_lt eLem.pos_eq eLem.neg_eq
    (ghpQuad (f2L A b J k) (c : Int)) hQ_deg
  have hst_lem : eLem.state.steps.length ≤ S.steps.length + (w * (w + 1) + 3 * w + 6) := by
    have := eLem.steps_le
    have hm := Nat.mul_le_mul (by omega : s.length ≤ w) (by omega : s.length + 1 ≤ w + 1)
    omega
  have hst_mul : eMul.state.steps.length ≤ eLem.state.steps.length + (16 * (n + 2) ^ 4 + 2) := by
    have := eMul.steps_le; omega
  have hst_tot : eMul.state.steps.length ≤
      S.steps.length + (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) := by
    have hww : w * (w + 1) + 3 * w + 6 ≤ 2 * (w + 3) ^ 2 := by
      have ha : w * (w + 1) = w * w + w := by ring
      have hb : 2 * (w + 3) ^ 2 = 2 * (w * w) + 12 * w + 18 := by ring
      omega
    omega
  have heLem_sz : eLem.state.totalSize ≤ S.totalSize + 500 * (2 ^ w) ^ 6 :=
    le_trans eLem.size_le (Nat.add_le_add_left (f2_lem3_sz_pow2 s.length w (by omega)) _)
  have heMul_sz : eMul.state.totalSize ≤ eLem.state.totalSize +
      (4 * (4 * (n + 2) ^ 4) + 2) * (2 * (4 * (n + 2) ^ 4) * 3 ^ s.length + 2) := by
    have h := eMul.size_le
    have h1 : 4 * polyTermSize (ghpQuad (f2L A b J k) (c : Int)) + 2 ≤ 4 * (4 * (n + 2) ^ 4) + 2 := by
      omega
    have h2 : 2 * polyTermSize (ghpQuad (f2L A b J k) (c : Int)) * polyTermSize (signedProd s) + 2 ≤
        2 * (4 * (n + 2) ^ 4) * 3 ^ s.length + 2 := by
      have hm := Nat.mul_le_mul (by omega : 2 * polyTermSize (ghpQuad (f2L A b J k) (c : Int)) ≤
          2 * (4 * (n + 2) ^ 4)) (polyTermSize_signedProd_le s)
      omega
    have hmul := Nat.mul_le_mul h1 h2
    omega
  exact
    { state := eMul.state
      idx := eMul.idxPos
      idx_lt := eMul.pos_lt
      line_eq := eMul.pos_eq
      len_le := le_trans eLem.len_le eMul.len_le
      steps_le := hst_tot
      size_le := f2_branch2_sz_arith s.length w n S.totalSize eLem.state.totalSize
        eMul.state.totalSize (by omega) heLem_sz heMul_sz
      preserves := fun i hi =>
        (eMul.preserves i (lt_of_lt_of_le hi eLem.len_le)).trans (eLem.preserves i hi) }

private noncomputable def buildF2PatternBranch {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ (k + 1) * (n + 1))
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ (k + 2) * (n + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int))
    (s : List (Fin n × Bool)) (hs : s ∈ allSignedLists (rowSupport A J[k])) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int) * signedProd s)
      (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12)
      (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) :=
  if hpar : (countTrue s % 2 == 1) = b J[k] then
    buildF2PatternBranchMatch A b J hwt hJ hk c hc S idxsNext hnext s hs hpar
  else
    buildF2PatternBranchMismatch A b J hwt hJ hk c hc S s hs hpar

private theorem f2_cstep_arith (patsLen n w S0 S1 S2 : Nat)
    (hpat : patsLen ≤ 2 ^ w)
    (h1 : S1 ≤ S0 + patsLen * (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12))
    (h2 : S2 ≤ S1 + (patsLen + 2)) :
    S2 ≤ S0 + (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2) := by
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hm := Nat.mul_le_mul_right (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) hpat
  have hdist : 2 ^ w * (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) =
      16 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 12 * 2 ^ w := by ring
  have h1' : S1 ≤ S0 + (16 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 12 * 2 ^ w) := by
    omega
  have hn4 : 16 ≤ (n + 2) ^ 4 := by
    have : (2 : Nat) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    exact le_trans (by decide) this
  have h13 : 13 * 2 ^ w ≤ 2 * (n + 2) ^ 4 * (2 ^ w) := by nlinarith
  have heq : 16 * (n + 2) ^ 4 * (2 ^ w) + 2 * (n + 2) ^ 4 * (2 ^ w) =
      18 * (n + 2) ^ 4 * (2 ^ w) := by ring
  omega

private theorem f2_cstep_size_arith (patsLen n w S0 S1 S2 : Nat)
    (hpat : patsLen ≤ 2 ^ w)
    (h1 : S1 ≤ S0 + patsLen * (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6))
    (h2 : S2 ≤ S1 + ((patsLen + 2) * (patsLen * (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2) + 2))) :
    S2 ≤ S0 + 2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 := by
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hn1 : 1 ≤ n + 2 := by omega
  have hn4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos hn1
  have hn8 : 1 ≤ (n + 2) ^ 8 := Nat.pow_pos hn1
  have hw2 : 1 ≤ (2 ^ w) ^ 2 := Nat.pow_pos hp1
  have hw3 : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
  have hw7 : 1 ≤ (2 ^ w) ^ 7 := Nat.pow_pos hp1
  have hn48 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right hn1 (by decide)
  have hw47 : (2 ^ w) ^ 4 ≤ (2 ^ w) ^ 7 := Nat.pow_le_pow_right hp1 (by decide)
  have hB : patsLen * (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) ≤
      10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 := by
    have hm := Nat.mul_le_mul_right (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) hpat
    have h7 : 2 ^ w * (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) =
        10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 := by ring
    omega
  have hsum : (patsLen + 2) * (patsLen * (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2) + 2) ≤
      10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 := by
    have ha : patsLen + 2 ≤ 3 * 2 ^ w := by omega
    have hb : patsLen * (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2) + 2 ≤ 6 * (n + 2) ^ 4 * (2 ^ w) ^ 3 := by
      have hm := Nat.mul_le_mul_right (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2) hpat
      have h3 : 2 ^ w * (4 * (n + 2) ^ 4 * (2 ^ w) ^ 2) = 4 * (n + 2) ^ 4 * (2 ^ w) ^ 3 := by ring
      have hpos : 1 ≤ (n + 2) ^ 4 * (2 ^ w) ^ 3 := Nat.mul_pos hn4 hw3
      have h6 : 6 * (n + 2) ^ 4 * (2 ^ w) ^ 3 =
          4 * (n + 2) ^ 4 * (2 ^ w) ^ 3 + 2 * ((n + 2) ^ 4 * (2 ^ w) ^ 3) := by ring
      omega
    have hmul := Nat.mul_le_mul ha hb
    have h4 : 3 * 2 ^ w * (6 * (n + 2) ^ 4 * (2 ^ w) ^ 3) =
        18 * (n + 2) ^ 4 * (2 ^ w) ^ 4 := by ring
    have h47 : 18 * (n + 2) ^ 4 * (2 ^ w) ^ 4 ≤ 18 * (n + 2) ^ 8 * (2 ^ w) ^ 7 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 18 hn48) hw47
    have h18 : 18 * (n + 2) ^ 8 * (2 ^ w) ^ 7 ≤ 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 :=
      Nat.mul_le_mul_right ((2 ^ w) ^ 7) (Nat.mul_le_mul_right ((n + 2) ^ 8) (by decide : 18 ≤ 10 ^ 4))
    omega
  have heq : 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 + 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 =
      2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7 := by ring
  omega

private noncomputable def buildF2PatternList {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ (k + 1) * (n + 1))
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ (k + 2) * (n + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int))
    (pats : List (List (Fin n × Bool)))
    (hpats : ∀ s ∈ pats, s ∈ allSignedLists (rowSupport A J[k])) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2) × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + pats.length * (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) ∧
      out.1.totalSize ≤ S.totalSize + pats.length * (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = pats.length ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line = pats.map fun s => ghpQuad (f2L A b J k) (c : Int) * signedProd s) } := by
  induction pats generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, (fun _ h => nomatch h), rfl⟩
  | cons s rest ih =>
      have hs_mem := hpats s List.mem_cons_self
      let e1 := buildF2PatternBranch A b J hwt hJ hk c hc S idxsNext hnext s hs_mem
      have hnext1 : ∀ dNext ≤ (k + 2) * (n + 1),
          idxsNext.getD dNext 0 < e1.state.steps.length ∧
          e1.state.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int) :=
        fun dNext hd =>
          let h0 := hnext dNext hd
          ⟨lt_of_lt_of_le h0.1 e1.len_le, (e1.preserves _ h0.1).trans h0.2⟩
      let r2 := ih e1.state hnext1 (fun u hu => hpats u (List.mem_cons_of_mem s hu))
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hid2_lt, hmap2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idx :: r2.1.2), le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have hst1 := e1.steps_le
        have hsum : rest.length * (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) +
            (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) =
            (rest.length + 1) * (16 * (n + 2) ^ 4 + 2 * (w + 3) ^ 2 + 12) := by ring
        rw [List.length_cons]
        omega
      · dsimp only
        have hsz1 := e1.size_le
        have hsum : rest.length * (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) +
            10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6 =
            (rest.length + 1) * (10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 6) := by ring
        rw [List.length_cons]
        omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hlen2_eq]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.idx_lt hlen2
        · exact hid2_lt idx hm
      · simp only [List.map_cons, hpres2 e1.idx e1.idx_lt, e1.line_eq, hmap2]

private noncomputable def buildF2OneC {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ (k + 1) * (n + 1))
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ (k + 2) * (n + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int)) :
    SemiAlgExt S (ghpQuad (f2L A b J k) (c : Int))
      (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2)
      (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7) := by
  let pats := allSignedLists (rowSupport A J[k])
  have hpats_len : pats.length ≤ 2 ^ w := by
    dsimp only [pats]; rw [allSignedLists_length]; exact Nat.pow_le_pow_right (by decide) (hwt J[k])
  let r1 := buildF2PatternList A b J hwt hJ hk c hc S idxsNext hnext pats (fun _ hs => hs)
  obtain ⟨hlen1, hst1, hsz1, hpres1, hlen1_eq, hid1_lt, hmap1⟩ := r1.property
  let S1 := r1.1.1
  let idxs1 := r1.1.2
  let B := 4 * (n + 2) ^ 4 * (2 ^ w) ^ 2
  have hQ_sz : polyTermSize (ghpQuad (f2L A b J k) (c : Int)) ≤ 4 * (n + 2) ^ 4 :=
    ghpQuad_f2L_termSize_le A b J k hJ (c : Int)
  have hB : ∀ idx ∈ idxs1, polyTermSize (S1.line idx) ≤ B := fun idx hidx => by
    have hmem : S1.line idx ∈ idxs1.map S1.line := List.mem_map.mpr ⟨idx, hidx, rfl⟩
    rw [hmap1] at hmem
    obtain ⟨s, hs, hs_eq⟩ := List.mem_map.mp hmem
    rw [← hs_eq]
    have hs_len := allSignedLists_elem_length hs
    have h3s : 3 ^ s.length ≤ (2 ^ w) ^ 2 :=
      le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by rw [hs_len]; exact hwt J[k]))
        (pow3_le_pow2_sq w)
    exact le_trans (polyTermSize_mul_le _ _)
      (Nat.mul_le_mul hQ_sz (le_trans (polyTermSize_signedProd_le s) h3s))
  let eAdd := S1.extAddList idxs1 hid1_lt B hB
  have hsum_eq : (idxs1.map S1.line).sum = ghpQuad (f2L A b J k) (c : Int) := by
    rw [hmap1]
    have hmul_gen : ∀ ps : List (List (Fin n × Bool)),
        (ps.map fun s => ghpQuad (f2L A b J k) (c : Int) * signedProd s).sum =
          ghpQuad (f2L A b J k) (c : Int) * (ps.map signedProd).sum := by
      intro ps
      induction ps with
      | nil => simp
      | cons s ss ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hmul_gen pats, sum_signedProd_allSignedLists, mul_one]
  have heAdd_st : eAdd.state.steps.length ≤ S1.steps.length + (pats.length + 2) := by
    refine le_trans eAdd.steps_le ?_; rw [hlen1_eq]
  have heAdd_sz : eAdd.state.totalSize ≤
      S1.totalSize + ((pats.length + 2) * (pats.length * B + 2)) := by
    refine le_trans eAdd.size_le ?_; rw [hlen1_eq]
  exact
    { state := eAdd.state
      idx := eAdd.idx
      idx_lt := eAdd.idx_lt
      line_eq := eAdd.line_eq.trans hsum_eq
      len_le := le_trans hlen1 eAdd.len_le
      steps_le := f2_cstep_arith pats.length n w S.steps.length S1.steps.length eAdd.state.steps.length
        hpats_len hst1 heAdd_st
      size_le := f2_cstep_size_arith pats.length n w S.totalSize S1.totalSize eAdd.state.totalSize
        hpats_len hsz1 heAdd_sz
      preserves := fun i hi =>
        (eAdd.preserves i (lt_of_lt_of_le hi hlen1)).trans (hpres1 i hi) }

private noncomputable def buildF2CList {m n w : Nat}
    (A : F2Matrix m n) (b : Fin m → Bool) (J : List (Fin m))
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length)
    (S : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ (k + 2) * (n + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int))
    (off len : Nat) (hbound : off + len ≤ (k + 1) * (n + 1) + 1) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2) × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤
        S.steps.length + len * (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2) ∧
      out.1.totalSize ≤ S.totalSize + len * (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = len ∧
      (∀ j < len, out.2.getD j 0 < out.1.steps.length ∧
        out.1.line (out.2.getD j 0) = ghpQuad (f2L A b J k) ((off + j : Nat) : Int)) } := by
  induction len generalizing S off with
  | zero =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, ?_⟩
      intro _ hj; omega
  | succ m' ih =>
      have hc_le : off ≤ (k + 1) * (n + 1) := by omega
      let e1 := buildF2OneC A b J hwt hJ hk off hc_le S idxsNext hnext
      have hnext1 : ∀ dNext ≤ (k + 2) * (n + 1),
          idxsNext.getD dNext 0 < e1.state.steps.length ∧
          e1.state.line (idxsNext.getD dNext 0) = ghpQuad (f2L A b J (k + 1)) (dNext : Int) :=
        fun dNext hd =>
          let h0 := hnext dNext hd
          ⟨lt_of_lt_of_le h0.1 e1.len_le, (e1.preserves _ h0.1).trans h0.2⟩
      let r2 := ih e1.state hnext1 (off + 1) (by omega)
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hget2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idx :: r2.1.2), le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have h1 := e1.steps_le
        rw [Nat.succ_mul m']
        omega
      · dsimp only
        have h1 := e1.size_le
        rw [Nat.succ_mul m']
        omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hlen2_eq]
      · intro j hj
        cases j with
        | zero =>
            refine ⟨lt_of_lt_of_le e1.idx_lt hlen2, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              Nat.add_zero]
            exact (hpres2 e1.idx e1.idx_lt).trans e1.line_eq
        | succ t =>
            have ht := hget2 t (by omega)
            refine ⟨ht.1, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at ht ⊢
            rw [ht.2]
            congr 2
            omega

private theorem f2_base_steps_arith (tsLen len n st : Nat)
    (hts : tsLen ≤ (n + 1) ^ 2) (hlen : len ≤ (n + 2) ^ 2 + 1)
    (hst : st ≤ (4 * tsLen + 2) * (len + tsLen + 1)) :
    st ≤ 16 * (n + 2) ^ 4 := by
  have h1 : 4 * tsLen + 2 ≤ 5 * (n + 2) ^ 2 := by
    have : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hn : 4 ≤ (n + 2) ^ 2 := by
      have h2 : (2 : Nat) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact le_trans (by decide) h2
    nlinarith
  have h2 : len + tsLen + 1 ≤ 3 * (n + 2) ^ 2 := by
    have : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hn : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hm := Nat.mul_le_mul h1 h2
  have heq : 5 * (n + 2) ^ 2 * (3 * (n + 2) ^ 2) = 15 * (n + 2) ^ 4 := by ring
  omega

private theorem f2_base_size_arith (tsLen len n sz : Nat)
    (hts : tsLen ≤ (n + 1) ^ 2) (hlen : len ≤ (n + 2) ^ 2 + 1)
    (hsz : sz ≤ (4 * tsLen + 2) * (len + tsLen + 1) * (12 * (2 * tsLen + 2) ^ 2 + 1)) :
    sz ≤ 10 ^ 3 * (n + 2) ^ 8 := by
  have hn1 : 1 ≤ n + 2 := by omega
  have hst : (4 * tsLen + 2) * (len + tsLen + 1) ≤ 16 * (n + 2) ^ 4 :=
    f2_base_steps_arith tsLen len n _ hts hlen (le_refl _)
  have h2ts : 2 * tsLen + 2 ≤ 2 * (n + 2) ^ 2 := by
    have : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos hn1
    nlinarith
  have hsq : (2 * tsLen + 2) ^ 2 ≤ 4 * (n + 2) ^ 4 := by
    have hm := Nat.pow_le_pow_left h2ts 2
    have heq : (2 * (n + 2) ^ 2) ^ 2 = 4 * (n + 2) ^ 4 := by ring
    omega
  have h12 : 12 * (2 * tsLen + 2) ^ 2 + 1 ≤ 49 * (n + 2) ^ 4 := by
    have : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos hn1
    omega
  have hm := Nat.mul_le_mul hst h12
  have heq : 16 * (n + 2) ^ 4 * (49 * (n + 2) ^ 4) = 784 * (n + 2) ^ 8 := by ring
  omega

private theorem f2_final_steps_arith (rev n w st_base st : Nat)
    (hrev : rev ≤ n + 1)
    (h1 : st_base ≤ 16 * (n + 2) ^ 4)
    (h2 : st ≤ st_base + rev * ((n + 2) ^ 2 *
      (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2))) :
    st + 1 ≤ 10 ^ 3 * (n + 2) ^ 7 * (2 ^ w) ^ 3 := by
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hlt : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hw3 : w + 3 ≤ 4 * 2 ^ w := by omega
  have hww : (w + 3) ^ 2 ≤ 16 * (2 ^ w) ^ 2 := by
    have hm := Nat.pow_le_pow_left hw3 2
    have heq : (4 * 2 ^ w) ^ 2 = 16 * (2 ^ w) ^ 2 := by ring
    omega
  have hinner : 18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2 ≤
      52 * (n + 2) ^ 4 * (2 ^ w) ^ 3 := by
    have hn4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
    have hw13 : 2 ^ w ≤ (2 ^ w) ^ 3 := by simpa using Nat.pow_le_pow_right hp1 (by decide : 1 ≤ 3)
    have hw3eq : 2 * (16 * (2 ^ w) ^ 2) * (2 ^ w) = 32 * (2 ^ w) ^ 3 := by ring
    have hw_mul := Nat.mul_le_mul_right (2 ^ w) hww
    have hw_pos : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
    nlinarith
  have hm1 := Nat.mul_le_mul_left ((n + 2) ^ 2) hinner
  have hrev_le : rev ≤ n + 2 := by omega
  have hm2 := Nat.mul_le_mul hrev_le hm1
  have heq : (n + 2) * ((n + 2) ^ 2 * (52 * (n + 2) ^ 4 * (2 ^ w) ^ 3)) =
      52 * (n + 2) ^ 7 * (2 ^ w) ^ 3 := by ring
  have hn47 : (n + 2) ^ 4 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 7)
  have hw3pos : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos hp1
  have hn7pos : 1 ≤ (n + 2) ^ 7 := Nat.pow_pos (by omega)
  nlinarith

private theorem f2_final_size_arith (rev n w sz_base sz : Nat)
    (hrev : rev ≤ n + 1)
    (h1 : sz_base ≤ 10 ^ 3 * (n + 2) ^ 8)
    (h2 : sz ≤ sz_base + rev * ((n + 2) ^ 2 * (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7))) :
    sz + 2 ≤ 10 ^ 5 * (n + 2) ^ 11 * (2 ^ w) ^ 7 := by
  have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hw7 : 1 ≤ (2 ^ w) ^ 7 := Nat.pow_pos hp1
  have hn8 : (n + 2) ^ 8 ≤ (n + 2) ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn11 : 1 ≤ (n + 2) ^ 11 := Nat.pow_pos (by omega)
  have hrev_le : rev ≤ n + 2 := by omega
  have hm := Nat.mul_le_mul hrev_le
    (Nat.mul_le_mul_left ((n + 2) ^ 2) (le_refl (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7)))
  have heq : (n + 2) * ((n + 2) ^ 2 * (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7)) =
      2 * 10 ^ 4 * (n + 2) ^ 11 * (2 ^ w) ^ 7 := by ring
  nlinarith

/-- **Atserias15 Theorem 1 (`atserias15_theorem_1_f2`):**
Every unsatisfiable bounded-weight `𝔽₂` linear system `f2LinearSystemCNF A b` (max row weight `≤ w`)
admits a dynamic degree-`(w + 2)` semi-algebraic (`LS_{w+2}`) refutation of step length and size
polynomial in `n` and `2 ^ w` (`steps ≤ 10^3 * (n + 2)^7 * (2^w)^3`,
`size ≤ 10^5 * (n + 2)^11 * (2^w)^7`). -/
theorem atserias15_theorem_1_f2 {m n w : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w)
    (huns : (f2LinearSystemCNF A b).Unsatisfiable) :
    ∃ π : DynamicSemiAlgCNFProof (w + 2) (f2LinearSystemCNF A b),
      π.length ≤ 10 ^ 3 * (n + 2) ^ 7 * (2 ^ w) ^ 3 ∧
      π.size ≤ 10 ^ 5 * (n + 2) ^ 11 * (2 ^ w) ^ 7 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hfa : (f2LinearSystemCNF A b).eval Fin.elim0 = false := huns Fin.elim0
    have hneq : f2MatVec A Fin.elim0 ≠ b := by
      intro heq
      have ht := (f2LinearSystemCNF_eval_iff A b Fin.elim0).mpr heq
      rw [ht] at hfa
      cases hfa
    have hex : ∃ i : Fin m, f2MatVec A Fin.elim0 i ≠ b i := by
      by_contra hall; push Not at hall; exact hneq (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hrow_empty : rowSupport A i = [] := by
      dsimp only [rowSupport]; simp [List.finRange_zero]
    have hmat0 : f2MatVec A Fin.elim0 i = false := by
      dsimp only [f2MatVec, f2Dot]; simp [List.finRange_zero]
    have hbi : b i = true := by
      cases hb : b i <;> simp_all
    have hmem_empty : ([] : Clause 0) ∈ f2LinearSystemCNF A b := by
      dsimp only [f2LinearSystemCNF]
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      rw [hrow_empty, hbi]
      simp [parityClausesAux]
    let S0 : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2) :=
      SemiAlgState.empty _ _
    let eEnd := S0.extClauseAx (by omega) [] hmem_empty
    have hc_eq : clauseToSemiAlgPoly ([] : Clause 0) = -1 := by simp [clauseToSemiAlgPoly]
    have hval : eEnd.state.line eEnd.idx = -1 := eEnd.line_eq.trans hc_eq
    have hlast : eEnd.idx + 1 = eEnd.state.steps.length := by
      have hi_lt : eEnd.idx < eEnd.state.steps.length := eEnd.idx_lt
      have hst := eEnd.steps_le
      have hlen0 : S0.steps.length = 0 := rfl
      omega
    let π := eEnd.state.toProof eEnd.idx_lt hlast hval
    have hπ_len : π.length ≤ 1 := by
      have h0 : S0.steps.length = 0 := rfl
      have h1 := eEnd.steps_le
      dsimp only [π, DynamicSemiAlgProof.length, SemiAlgState.toProof]
      rw [h0, Nat.zero_add] at h1
      exact h1
    have hπ_sz : π.size ≤ 2 := by
      have h0 : S0.totalSize = 0 := rfl
      have h1 := eEnd.size_le
      change eEnd.state.totalSize ≤ 2
      rw [h0, Nat.zero_add] at h1
      exact h1
    have hn_pos : 1 ≤ (0 + 2) ^ 7 := Nat.pow_pos (by omega)
    have hn_pos2 : 1 ≤ (0 + 2) ^ 11 := Nat.pow_pos (by omega)
    have hw_pos : 1 ≤ (2 ^ w) ^ 3 := Nat.pow_pos Nat.one_le_two_pow
    have hw_pos2 : 1 ≤ (2 ^ w) ^ 7 := Nat.pow_pos Nat.one_le_two_pow
    refine ⟨π, ?_, ?_⟩
    · calc π.length ≤ 1 := hπ_len
        _ ≤ 10 ^ 3 * (0 + 2) ^ 7 * (2 ^ w) ^ 3 := by nlinarith
    · calc π.size ≤ 2 := hπ_sz
        _ ≤ 10 ^ 5 * (0 + 2) ^ 11 * (2 ^ w) ^ 7 := by nlinarith
  · let Amat : Fin m → Fin n → ZMod 2 := fun i v => if A i v then 1 else 0
    let bvec : Fin m → ZMod 2 := fun i => if b i then 1 else 0
    have hinc : ∀ x : Fin n → ZMod 2, ∃ i : Fin m, (∑ v : Fin n, Amat i v * x v) ≠ bvec i := by
      intro x
      let φ : Assignment n := fun v => decide (x v = 1)
      have hfa := huns φ
      have hneq : f2MatVec A φ ≠ b := by
        intro heq
        have ht := (f2LinearSystemCNF_eval_iff A b φ).mpr heq
        rw [ht] at hfa
        cases hfa
      have hex : ∃ i : Fin m, f2MatVec A φ i ≠ b i := by
        by_contra hall; push Not at hall; exact hneq (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, fun heq => hi ?_⟩
      have hsum_eq : (∑ v : Fin n, Amat i v * x v) = if f2MatVec A φ i then 1 else 0 := by
        have hx_bool : ∀ v, x v = if φ v then 1 else 0 := fun v => by
          dsimp only [φ]
          rcases zmod2_eq_zero_or_one_local (x v) with hv | hv <;> simp [hv]
        have hgen : ∀ l : List (Fin n),
            (l.map fun v => Amat i v * x v).sum =
              if l.foldl (fun acc v => xor acc (A i v && φ v)) false then 1 else 0 := by
          intro l
          suffices ∀ init : Bool,
              (if init then (1 : ZMod 2) else 0) + (l.map fun v => Amat i v * x v).sum =
                if l.foldl (fun acc v => xor acc (A i v && φ v)) init then 1 else 0 by
            simpa using this false
          induction l with
          | nil => intro init; cases init <;> rfl
          | cons v vs ih =>
              intro init
              rw [List.map_cons, List.sum_cons, List.foldl_cons, ← ih, ← add_assoc]
              congr 1
              dsimp only [Amat]
              rw [hx_bool v]
              cases init <;> cases A i v <;> cases φ v <;> rfl
        have hf : f2MatVec A φ i =
            (List.finRange n).foldl (fun acc v => xor acc (A i v && φ v)) false := rfl
        rw [hf, ← hgen (List.finRange n)]
        simp [Fin.sum_univ_def]
      rw [hsum_eq] at heq
      cases hb : b i <;> cases hm : f2MatVec A φ i <;> simp [bvec, hb, hm] at heq ⊢
    obtain ⟨u, huA, hub, hu_card⟩ := field_inconsistent_has_dual_sparse m n Amat bvec hinc
    let J : List (Fin m) := (List.finRange m).filter fun i => decide (u i ≠ 0)
    have hJ_nd : J.Nodup := (List.nodup_finRange m).filter _
    have hJ_len : J.length ≤ n + 1 := by
      have hmem : ∀ x ∈ J, x ∈ (Finset.univ.filter fun i : Fin m => u i ≠ 0) := fun x hx => by
        dsimp only [J] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      have hsub : J.toFinset ⊆ Finset.univ.filter fun i : Fin m => u i ≠ 0 :=
        fun x hx => hmem x (List.mem_toFinset.mp hx)
      rw [← List.toFinset_card_of_nodup hJ_nd]
      exact le_trans (Finset.card_le_card hsub) hu_card
    have hfilter_sum : ∀ f : Fin m → ZMod 2,
        (J.map f).sum = ∑ i : Fin m, u i * f i := fun f => by
      have h1 : (J.map f).sum = ((List.finRange m).map fun i => if decide (u i ≠ 0) then f i else 0).sum := by
        dsimp only [J]
        clear huA hub hu_card hJ_nd hJ_len
        induction (List.finRange m) with
        | nil => simp
        | cons i is ih =>
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hi : u i = 0
            · have hd : decide (u i ≠ 0) = false := decide_eq_false (not_not.mpr hi)
              simp only [hd, Bool.false_eq_true, ↓reduceIte, zero_add]
              exact ih
            · have hd : decide (u i ≠ 0) = true := decide_eq_true hi
              simp only [hd, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      rw [h1, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : u i = 0
      · simp [hi]
      · have h1u : u i = 1 := by
          rcases zmod2_eq_zero_or_one_local (u i) with hz | ho
          · exact absurd hz hi
          · exact ho
        simp [h1u]
    have heven : ∀ v : Fin n, 2 ∣ f2Occ A J v := fun v => by
      have h0 : ∑ i : Fin m, u i * Amat i v = 0 := huA v
      rw [← hfilter_sum] at h0
      have hz := zmod2_sum_map_eq_nat J (fun i => A i v)
      have hmap_eq : (J.map fun i => Amat i v) = J.map fun i => if A i v then (1 : ZMod 2) else 0 := rfl
      rw [hmap_eq, hz] at h0
      have hv0 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero] at hv0
      exact Nat.dvd_of_mod_eq_zero hv0
    have hodd : (J.map fun j => if b j then 1 else 0).sum % 2 = 1 := by
      have h1 : ∑ i : Fin m, u i * bvec i = 1 := hub
      rw [← hfilter_sum] at h1
      have hz := zmod2_sum_map_eq_nat J b
      have hmap_eq : (J.map bvec) = J.map fun i => if b i then (1 : ZMod 2) else 0 := rfl
      rw [hmap_eq, hz] at h1
      have hv1 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at hv1
      exact hv1
    let S0 : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2) :=
      SemiAlgState.empty _ _
    let terms := ((List.finRange n).map fun v => (v, ((f2Occ A J v / 2 : Nat) : Int))).filter
      fun t => decide (t.2 ≠ 0)
    let ts := unaryTermsOfIntVec terms
    have hdeg_ts : (if ts.isEmpty then 0 else 3) ≤ w + 2 := by
      by_cases hw0 : w = 0
      · have hwz : ∀ i : Fin m, (rowSupport A i).length ≤ 0 := fun i => hw0 ▸ hwt i
        have hts_nil := f2L_base_terms_empty_of_w0 A J hwz
        change ts = [] at hts_nil
        simp [hts_nil]
      · have : 1 ≤ w := Nat.pos_of_ne_zero hw0
        split_ifs <;> omega
    let lenBase := (J.length + 1) * (n + 1) + 1
    let rBase := ghp02IntervalDeriv S0 ts hdeg_ts 0 lenBase
    obtain ⟨_, hstBase, hszBase, _, hlenBase_eq, hgetBase⟩ := rBase.property
    let SBase := rBase.1.1
    let idxsBase := rBase.1.2
    have hS0_st : S0.steps.length = 0 := rfl
    have hS0_sz : S0.totalSize = 0 := rfl
    have hlen_base_le : lenBase ≤ (n + 2) ^ 2 + 1 := by
      dsimp only [lenBase]
      have hm := Nat.mul_le_mul_right (n + 1) (by omega : J.length + 1 ≤ n + 2)
      have hsq : (n + 2) * (n + 1) ≤ (n + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left (n + 2) (by omega)
      omega
    have hSBase_st : SBase.steps.length ≤ 16 * (n + 2) ^ 4 := by
      have hts_le : ts.length ≤ (n + 1) ^ 2 := f2L_base_terms_len_le A J hJ_len
      refine f2_base_steps_arith ts.length lenBase n SBase.steps.length hts_le hlen_base_le ?_
      refine le_trans hstBase ?_; rw [hS0_st, Nat.zero_add]
    have hSBase_sz : SBase.totalSize ≤ 10 ^ 3 * (n + 2) ^ 8 := by
      have hts_le : ts.length ≤ (n + 1) ^ 2 := f2L_base_terms_len_le A J hJ_len
      refine f2_base_size_arith ts.length lenBase n SBase.totalSize hts_le hlen_base_le ?_
      refine le_trans hszBase ?_; rw [hS0_sz, Nat.zero_add]
    have hbase_inv : ∀ c ≤ (J.length + 1) * (n + 1),
        idxsBase.getD c 0 < SBase.steps.length ∧
        SBase.line (idxsBase.getD c 0) = ghpQuad (f2L A b J J.length) (c : Int) := by
      intro c hc
      have hlt : c < lenBase := by dsimp only [lenBase]; omega
      have h0 := hgetBase c hlt
      refine ⟨h0.1, h0.2.trans ?_⟩
      congr 1
      · exact (f2L_base_eq_ghpLin A b J heven).symm
      · simp
    have hback : ∀ (rev k : Nat), rev + k = J.length →
        { out : SemiAlgState (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) (w + 2) × List Nat //
          SBase.steps.length ≤ out.1.steps.length ∧
          out.1.steps.length ≤ SBase.steps.length + rev * ((n + 2) ^ 2 *
            (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2)) ∧
          out.1.totalSize ≤ SBase.totalSize + rev * ((n + 2) ^ 2 *
            (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7)) ∧
          (∀ c ≤ (k + 1) * (n + 1), out.2.getD c 0 < out.1.steps.length ∧
            out.1.line (out.2.getD c 0) = ghpQuad (f2L A b J k) (c : Int)) } := by
      intro rev
      induction rev with
      | zero =>
          intro k hk
          have hkj : k = J.length := by omega
          subst hkj
          exact ⟨(SBase, idxsBase), le_refl _, by simp, by simp, hbase_inv⟩
      | succ r ih =>
          intro k hk
          have hkj : k < J.length := by omega
          obtain ⟨⟨S1, idxs1⟩, hlen1, hst1, hsz1, hinv1⟩ := ih (k + 1) (by omega)
          have hlen_bound : 0 + ((k + 1) * (n + 1) + 1) ≤ (k + 1) * (n + 1) + 1 := by simp
          let r2 := buildF2CList A b J hwt hJ_len hkj S1 idxs1 hinv1 0 ((k + 1) * (n + 1) + 1) hlen_bound
          obtain ⟨hlen2, hst2, hsz2, _, hlen2_eq, hget2⟩ := r2.property
          have hk1_le : (k + 1) * (n + 1) + 1 ≤ (n + 2) ^ 2 := by
            have hk_le : k + 1 ≤ n + 1 := by omega
            have hm := Nat.mul_le_mul_right (n + 1) hk_le
            have hsq : (n + 2) ^ 2 = (n + 1) * (n + 1) + 2 * n + 3 := by ring
            omega
          have hst2' : r2.1.1.steps.length ≤ S1.steps.length + (n + 2) ^ 2 *
              (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2) := by
            have hm := Nat.mul_le_mul_right
              (18 * (n + 2) ^ 4 * (2 ^ w) + 2 * (w + 3) ^ 2 * (2 ^ w) + 2) hk1_le
            exact le_trans hst2 (Nat.add_le_add_left hm _)
          have hsz2' : r2.1.1.totalSize ≤ S1.totalSize + (n + 2) ^ 2 *
              (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7) := by
            have hm := Nat.mul_le_mul_right (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7) hk1_le
            exact le_trans hsz2 (Nat.add_le_add_left hm _)
          refine ⟨r2.1, le_trans hlen1 hlen2, ?_, ?_, fun c hc => ?_⟩
          · dsimp only at hst1
            calc
              r2.1.1.steps.length
                  ≤ S1.steps.length + (n + 2) ^ 2 *
                      (18 * (n + 2) ^ 4 * 2 ^ w + 2 * (w + 3) ^ 2 * 2 ^ w + 2) := hst2'
              _ ≤ (SBase.steps.length + r * ((n + 2) ^ 2 *
                      (18 * (n + 2) ^ 4 * 2 ^ w + 2 * (w + 3) ^ 2 * 2 ^ w + 2))) +
                    (n + 2) ^ 2 *
                      (18 * (n + 2) ^ 4 * 2 ^ w + 2 * (w + 3) ^ 2 * 2 ^ w + 2) :=
                  Nat.add_le_add_right hst1 _
              _ = SBase.steps.length + (r + 1) * ((n + 2) ^ 2 *
                      (18 * (n + 2) ^ 4 * 2 ^ w + 2 * (w + 3) ^ 2 * 2 ^ w + 2)) := by ring
          · dsimp only at hsz1
            calc
              r2.1.1.totalSize
                  ≤ S1.totalSize + (n + 2) ^ 2 *
                      (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7) := hsz2'
              _ ≤ (SBase.totalSize + r * ((n + 2) ^ 2 *
                      (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7))) +
                    (n + 2) ^ 2 * (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7) :=
                  Nat.add_le_add_right hsz1 _
              _ = SBase.totalSize + (r + 1) * ((n + 2) ^ 2 *
                      (2 * 10 ^ 4 * (n + 2) ^ 8 * (2 ^ w) ^ 7)) := by ring
          · have h0 := hget2 c (by omega)
            rw [Nat.zero_add] at h0
            exact h0
    let rZero := hback J.length 0 (by simp)
    obtain ⟨_, hstZ, hszZ, hinvZ⟩ := rZero.property
    let SZero := rZero.1.1
    let idxsZero := rZero.1.2
    let Sb := (J.map fun j => if b j then (1 : Nat) else 0).sum
    let q := Sb / 2
    have hSb_eq : Sb = 2 * q + 1 := by
      have hdiv := Nat.div_add_mod Sb 2
      dsimp only [q]
      rw [hodd] at hdiv
      omega
    have hSb_le : Sb ≤ J.length := by
      dsimp only [Sb]
      clear hodd hSb_eq
      induction J with
      | nil => simp
      | cons j js ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases b j <;> simp <;> omega
    have hq_le : q ≤ (0 + 1) * (n + 1) := by omega
    obtain ⟨hq_lt, hq_eq⟩ := hinvZ q hq_le
    have hL0_eq : f2L A b J 0 = MvPolynomial.C ((q : ℚ) + 1 / 2) := by
      dsimp only [f2L]
      simp only [List.take_zero, List.drop_zero, List.map_nil, List.sum_nil, smul_zero, zero_add]
      congr 1
      have hcast : ((J.map fun j => if b j then (1 : ℚ) else 0).sum) = (Sb : ℚ) := by
        dsimp only [Sb]
        clear hodd hSb_eq hSb_le
        induction J with
        | nil => simp
        | cons j js ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            congr 1
            cases b j <;> simp
      rw [hcast, hSb_eq]
      push_cast
      ring
    have hq_val : SZero.line (idxsZero.getD q 0) = MvPolynomial.C (-1 / 4 : ℚ) := by
      rw [hq_eq, hL0_eq]
      dsimp only [ghpQuad]
      push_cast
      simp only [← map_sub, ← map_mul]
      congr 1
      ring
    let eFin := SZero.push (.linComb 4 0 (idxsZero.getD q 0) (idxsZero.getD q 0))
      (by
        simp only [SemiAlgStep.isWellFormed, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
        exact ⟨by decide, by decide, hq_lt, hq_lt⟩)
      (by
        have hev : SemiAlgStep.eval (cnfToSemiAlgAxioms (f2LinearSystemCNF A b))
            (semiAlgLines (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) SZero.steps)
            (.linComb 4 0 (idxsZero.getD q 0) (idxsZero.getD q 0)) = -1 := by
          dsimp only [SemiAlgStep.eval]
          change (4 : ℚ) • SZero.line (idxsZero.getD q 0) +
            (0 : ℚ) • SZero.line (idxsZero.getD q 0) = -1
          rw [hq_val, zero_smul, add_zero, MvPolynomial.smul_eq_C_mul, ← map_mul]
          norm_num
        rw [hev, polyDeg_neg, polyDeg_one]
        exact Nat.zero_le _)
    have hevFin : eFin.line SZero.steps.length = -1 := by
      rw [SemiAlgState.push_line_new]
      dsimp only [SemiAlgStep.eval]
      change (4 : ℚ) • SZero.line (idxsZero.getD q 0) +
        (0 : ℚ) • SZero.line (idxsZero.getD q 0) = -1
      rw [hq_val, zero_smul, add_zero, MvPolynomial.smul_eq_C_mul, ← map_mul]
      norm_num
    have hidx_lt : SZero.steps.length < eFin.steps.length := by
      rw [SemiAlgState.push_length]; omega
    have hlast : SZero.steps.length + 1 = eFin.steps.length := by
      rw [SemiAlgState.push_length]
    let π := eFin.toProof hidx_lt hlast hevFin
    have hπ_len : π.length = SZero.steps.length + 1 := by
      dsimp only [π, DynamicSemiAlgProof.length, SemiAlgState.toProof]
      exact SemiAlgState.push_length ..
    have hπ_sz : π.size = SZero.totalSize + 2 := by
      change eFin.totalSize = SZero.totalSize + 2
      rw [SemiAlgState.push_totalSize]
      have hev : SemiAlgStep.eval (cnfToSemiAlgAxioms (f2LinearSystemCNF A b))
          (semiAlgLines (cnfToSemiAlgAxioms (f2LinearSystemCNF A b)) SZero.steps)
          (.linComb 4 0 (idxsZero.getD q 0) (idxsZero.getD q 0)) = -1 := by
        dsimp only [SemiAlgStep.eval]
        change (4 : ℚ) • SZero.line (idxsZero.getD q 0) +
          (0 : ℚ) • SZero.line (idxsZero.getD q 0) = -1
        rw [hq_val, zero_smul, add_zero, MvPolynomial.smul_eq_C_mul, ← map_mul]
        norm_num
      rw [hev, polyTermSize_neg, polyTermSize_one]
    exact ⟨π, hπ_len ▸ f2_final_steps_arith J.length n w SBase.steps.length SZero.steps.length
        hJ_len hSBase_st hstZ,
      hπ_sz ▸ f2_final_size_arith J.length n w SBase.totalSize SZero.totalSize
        hJ_len hSBase_sz hszZ⟩

end PNP.AtseriasF2GaussianCore
