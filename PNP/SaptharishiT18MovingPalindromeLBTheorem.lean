/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.SaptharishiT18UPTDepthReductionCore

/-!
# Moving Palindrome Lower Bound Under Arbitrary Shufflings (`Theorem B.1`)

This module formalizes Appendix B (exponential lower bound for `UPT` circuits under arbitrary
shufflings) of Ramprasad Saptharishi and Anamay Tengse, *"Quasipolynomial Hitting Sets for
Circuits with Restricted Parse Trees"* (*FSTTCS 2018*, LIPIcs Vol. 122, pp. 6:1–6:19,
`doi:10.4230/LIPIcs.FSTTCS.2018.6`; full version `arXiv:1709.03068v2`):

1. **Moving Palindrome Polynomial and Skew Circuit Construction (`Section 1`):**
   - Defines `palInner` and the `(n + 1)`-variate degree-`4 * d` moving palindrome `palMov F d n`
     over data variables `0..n-1` (`Fin.castSucc`) and shift variable `z := Fin.last n`.
   - Constructs a skew `NCFieldCircuit F (n + 1)` `palMovCircuit F d n` of size
     `2 * d * n + 7 * d + n + 2` computing `palMov F d n` via Horner's rule.
2. **Cut Matrices and Parse-Tree Rank Upper Bound (`Section 2`):**
   - Defines the generalized cut matrix `cutMatSet g I` over any variable-position partition
     `(I, Iᶜ)` of `Fin D` and proves via `lemma28_parse_tree_to_p_product` that any `UPT` circuit
     of preimage-width `w` computing `Δ_σ(g)` induces an `i`-element subset `I` with
     `(cutMatSet g I).rank ≤ w`.
3. **Identity Submatrix Lower Bound (`Claim B.2`, `Section 3`):**
   - Shows that `t` crossing edges of shift `ℓ` yield an `n ^ t × n ^ t` identity submatrix of
     `cutMatSet (palMov F d n) I`, proving `n ^ t ≤ (cutMatSet (palMov F d n) I).rank`.
4. **Six-Bucket Cut Pigeonhole (`Claim B.3`, `Section 4`) & Window Descent (`Lemma B.4`, `Section 5`):**
   - Uses a balanced `(k/10, k/10, k/5, k/5, k/5, k/5)` threshold partition on
     `(S₁, M₁, T₁, T₂, M₂, S₂)` together with reversal symmetry `j ↦ 4 * d - 1 - j` to prove
     `600 * t ≥ d` for `d ≥ 24`.
   - Combines `Lemma B.4` (`d < 6 * i` and `3 * i ≤ d`), `Claim B.2`, `Claim B.3`, and the cut rank
     upper bound into `theoremB1_moving_palindrome_lb`: any `UPT` circuit computing any shuffling
     `Δ_σ(palMov F d n)` over any `[Field F]` has `n ^ (d / 600) ≤ uptPreimageWidth C T ≤ C.size`.
-/

set_option autoImplicit false

namespace PNP.SaptharishiT18MovingPalindromeLBTheorem

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.SaptharishiT18UPTFoundationsCore

/-! ## Section 1: Moving Palindrome Polynomial and Skew Circuit Construction -/

/-- Palindrome word `w · wᴿ` of length `2 * d` over data variables `Fin.castSucc`. -/
def palWord (d n : Nat) (w : Fin d → Fin n) : List (Fin (n + 1)) :=
  List.ofFn (fun i : Fin d => (w i).castSucc) ++
    List.ofFn (fun i : Fin d => (w ⟨d - 1 - i.val, by omega⟩).castSucc)

/-- Length of `palWord d n w` is `2 * d`. -/
@[simp]
theorem palWord_length (d n : Nat) (w : Fin d → Fin n) :
    (palWord d n w).length = 2 * d := by
  simp [palWord]; omega

/-- Wrapping `Fin.cons a w` prepends and appends `a.castSucc` to `palWord d n w`. -/
theorem palWord_cons (d n : Nat) (a : Fin n) (w : Fin d → Fin n) :
    palWord (d + 1) n (Fin.cons a w) = [a.castSucc] ++ palWord d n w ++ [a.castSucc] := by
  unfold palWord
  let cw : Fin (d + 1) → Fin n := Fin.cons a w
  have h1 : List.ofFn (fun i : Fin (d + 1) => Fin.castSucc (cw i)) =
      a.castSucc :: List.ofFn (fun i : Fin d => (w i).castSucc) := by
    rw [List.ofFn_succ]; rfl
  have h2 : List.ofFn (fun i : Fin (d + 1) => Fin.castSucc (cw ⟨d - i.val, by omega⟩)) =
      List.ofFn (fun i : Fin d => (w ⟨d - 1 - i.val, by omega⟩).castSucc) ++ [a.castSucc] := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_ofFn] at hk1
      by_cases hkd : k < d
      · have hk_sub : d - k = (d - 1 - k) + 1 := by omega
        rw [List.getElem_append_left (by simpa using hkd)]
        simp only [List.getElem_ofFn, cw]
        have hfin : (⟨d - k, by omega⟩ : Fin (d + 1)) = (⟨d - 1 - k, by omega⟩ : Fin d).succ :=
          Fin.ext hk_sub
        rw [hfin, Fin.cons_succ]
      · have hk_eq : k = d := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_singleton, cw]
        have h0 : (⟨d - k, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp; omega)
        rw [h0, Fin.cons_zero]
  change List.ofFn (fun i : Fin (d + 1) => Fin.castSucc (cw i)) ++
      List.ofFn (fun i : Fin (d + 1) => Fin.castSucc (cw ⟨d - i.val, by omega⟩)) = _
  rw [h1, h2]
  simp [List.cons_append, List.append_assoc]

/-- Shifted moving-palindrome word `z^ℓ · palWord d n w · z^(2*d - ℓ)` of length `4 * d`. -/
def palMovWord (d n : Nat) (ℓ : Fin (2 * d + 1)) (w : Fin d → Fin n) : List (Fin (n + 1)) :=
  List.replicate ℓ.val (Fin.last n) ++ palWord d n w ++
    List.replicate (2 * d - ℓ.val) (Fin.last n)

/-- Length of `palMovWord d n ℓ w` is `4 * d`. -/
@[simp]
theorem palMovWord_length (d n : Nat) (ℓ : Fin (2 * d + 1)) (w : Fin d → Fin n) :
    (palMovWord d n ℓ w).length = 4 * d := by
  have hℓ : ℓ.val ≤ 2 * d := Nat.lt_succ_iff.mp ℓ.isLt
  simp [palMovWord]; omega

/-- Characterizes every coordinate `j : Fin (4 * d)` of `palMovWord d n ℓ w`. -/
theorem palMovWord_getElem (d n : Nat) (ℓ : Fin (2 * d + 1)) (w : Fin d → Fin n)
    (j : Fin (4 * d)) :
    (palMovWord d n ℓ w)[j.val]'(by simp [j.isLt]) =
      if h1 : j.val < ℓ.val then Fin.last n
      else if h2 : j.val < ℓ.val + d then (w ⟨j.val - ℓ.val, by omega⟩).castSucc
      else if h3 : j.val < ℓ.val + 2 * d then
        (w ⟨2 * d + ℓ.val - 1 - j.val, by omega⟩).castSucc
      else Fin.last n := by
  have hℓ : ℓ.val ≤ 2 * d := Nat.lt_succ_iff.mp ℓ.isLt
  have hre : palMovWord d n ℓ w =
      List.replicate ℓ.val (Fin.last n) ++
        (palWord d n w ++ List.replicate (2 * d - ℓ.val) (Fin.last n)) := by
    simp [palMovWord, List.append_assoc]
  rw [List.getElem_of_eq hre]
  by_cases h1 : j.val < ℓ.val
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases h3 : j.val < ℓ.val + 2 * d
    · have hlt_pal : j.val - ℓ.val < (palWord d n w).length := by rw [palWord_length]; omega
      rw [List.getElem_append_left hlt_pal]
      by_cases h2 : j.val < ℓ.val + d
      · simp only [h2, ↓reduceDIte]
        have hlt_l : j.val - ℓ.val < (List.ofFn fun i : Fin d => (w i).castSucc).length := by
          simp; omega
        simp [palWord, List.getElem_append_left hlt_l]
      · simp only [h2, h3, ↓reduceDIte]
        have hle_l : (List.ofFn fun i : Fin d => (w i).castSucc).length ≤ j.val - ℓ.val := by
          simp; omega
        simp only [palWord, List.getElem_append_right hle_l, List.length_ofFn, List.getElem_ofFn]
        congr 2; apply Fin.ext; dsimp; omega
    · simp only [h3, ↓reduceDIte]
      have hnot : ¬ (j.val < ℓ.val + d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hle : (palWord d n w).length ≤ j.val - ℓ.val := by rw [palWord_length]; omega
      rw [List.getElem_append_right hle, List.getElem_replicate]

private theorem palMovWord_inj {d n : Nat} (_hd : 1 ≤ d) {ℓ₁ ℓ₂ : Fin (2 * d + 1)}
    {w₁ w₂ : Fin d → Fin n} (heq : palMovWord d n ℓ₁ w₁ = palMovWord d n ℓ₂ w₂) :
    ℓ₁ = ℓ₂ ∧ w₁ = w₂ := by
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    by_contra hne
    have hlt_or : ℓ₁.val < ℓ₂.val ∨ ℓ₂.val < ℓ₁.val :=
      lt_or_gt_of_ne (fun hv => hne (Fin.ext hv))
    rcases hlt_or with hlt | hgt
    · have hpos : ℓ₁.val < 4 * d := by have := Nat.lt_succ_iff.mp ℓ₁.isLt; omega
      have hget := congrArg (fun l : List (Fin (n + 1)) => l[ℓ₁.val]?) heq
      rw [List.getElem?_eq_getElem (by simp [hpos]),
        List.getElem?_eq_getElem (by simp [hpos])] at hget
      have hleft := palMovWord_getElem d n ℓ₁ w₁ ⟨ℓ₁.val, hpos⟩
      have hright := palMovWord_getElem d n ℓ₂ w₂ ⟨ℓ₁.val, hpos⟩
      have hnot1 : ¬ (ℓ₁.val < ℓ₁.val) := Nat.lt_irrefl _
      have hlt_d : ℓ₁.val < ℓ₁.val + d := by omega
      simp only [hnot1, ↓reduceDIte, hlt_d] at hleft
      simp only [hlt, ↓reduceDIte] at hright
      rw [hleft, hright, Option.some.injEq] at hget
      have hval := congrArg Fin.val hget
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      exact absurd hval (Fin.isLt _).ne
    · have hpos : ℓ₂.val < 4 * d := by have := Nat.lt_succ_iff.mp ℓ₂.isLt; omega
      have hget := congrArg (fun l : List (Fin (n + 1)) => l[ℓ₂.val]?) heq
      rw [List.getElem?_eq_getElem (by simp [hpos]),
        List.getElem?_eq_getElem (by simp [hpos])] at hget
      have hleft := palMovWord_getElem d n ℓ₁ w₁ ⟨ℓ₂.val, hpos⟩
      have hright := palMovWord_getElem d n ℓ₂ w₂ ⟨ℓ₂.val, hpos⟩
      have hnot2 : ¬ (ℓ₂.val < ℓ₂.val) := Nat.lt_irrefl _
      have hlt_d : ℓ₂.val < ℓ₂.val + d := by omega
      simp only [hnot2, ↓reduceDIte, hlt_d] at hright
      simp only [hgt, ↓reduceDIte] at hleft
      rw [hleft, hright, Option.some.injEq] at hget
      have hval := congrArg Fin.val hget
      simp only [Fin.val_last, Fin.val_castSucc] at hval
      exact absurd hval.symm (Fin.isLt _).ne
  subst hℓ_eq
  refine ⟨rfl, funext fun k => ?_⟩
  have hpos : ℓ₁.val + k.val < 4 * d := by
    have := Nat.lt_succ_iff.mp ℓ₁.isLt; have := k.isLt; omega
  have hget := congrArg (fun l : List (Fin (n + 1)) => l[ℓ₁.val + k.val]?) heq
  rw [List.getElem?_eq_getElem (by simp [hpos]),
    List.getElem?_eq_getElem (by simp [hpos])] at hget
  have hleft := palMovWord_getElem d n ℓ₁ w₁ ⟨ℓ₁.val + k.val, hpos⟩
  have hright := palMovWord_getElem d n ℓ₁ w₂ ⟨ℓ₁.val + k.val, hpos⟩
  have hnot : ¬ (ℓ₁.val + k.val < ℓ₁.val) := by omega
  have hlt_d : ℓ₁.val + k.val < ℓ₁.val + d := by have := k.isLt; omega
  simp only [hnot, ↓reduceDIte, hlt_d] at hleft hright
  rw [hleft, hright, Option.some.injEq] at hget
  have hcast := Fin.castSucc_inj.mp hget
  have hidx : (⟨ℓ₁.val + k.val - ℓ₁.val, by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
  simpa [hidx] using hcast

/-- Homogeneous palindrome polynomial `Pal_{2*d}(x₀, …, x_{n-1})` embedded in `NCPoly F (n + 1)`. -/
noncomputable def palInner (F : Type*) [Semiring F] (d n : Nat) : NCPoly F (n + 1) :=
  ∑ w : Fin d → Fin n, ncMonomial (palWord d n w) 1

/-- Base case `palInner F 0 n = ncConst 1`. -/
theorem palInner_zero (F : Type*) [Semiring F] (n : Nat) :
    palInner F 0 n = ncConst 1 := by
  unfold palInner
  have huniq : ∀ w : Fin 0 → Fin n, palWord 0 n w = [] := fun w => by
    apply List.eq_nil_of_length_eq_zero; simp
  simp only [huniq, Fintype.sum_unique, ncConst]

/-- Inductive recurrence `palInner F (d + 1) n = ∑ a : Fin n, x_a * palInner F d n * x_a`. -/
theorem palInner_succ (F : Type*) [Semiring F] (d n : Nat) :
    palInner F (d + 1) n =
      ∑ a : Fin n, ncVar F a.castSucc * palInner F d n * ncVar F a.castSucc := by
  unfold palInner
  let e : Fin n × (Fin d → Fin n) ≃ (Fin (d + 1) → Fin n) :=
    { toFun := fun aw => Fin.cons aw.1 aw.2
      invFun := fun w => (w 0, fun i => w i.succ)
      left_inv := fun ⟨a, w⟩ => Prod.ext rfl (funext fun i => rfl)
      right_inv := fun w => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  rw [← Fintype.sum_equiv e (fun aw => ncMonomial (palWord (d + 1) n (Fin.cons aw.1 aw.2)) 1)
    (fun w => ncMonomial (palWord (d + 1) n w) 1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ncVar, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, one_mul, mul_one, palWord_cons]

/-- Moving palindrome polynomial `Pal^{mov}_{4*d}(x₀, …, x_{n-1}, z)` of degree `4 * d`
over `Fin (n + 1)` with `z = Fin.last n`. -/
noncomputable def palMov (F : Type*) [Semiring F] (d n : Nat) : NCPoly F (n + 1) :=
  ∑ ℓ : Fin (2 * d + 1),
    ncMonomial (List.replicate ℓ.val (Fin.last n)) 1 * palInner F d n *
      ncMonomial (List.replicate (2 * d - ℓ.val) (Fin.last n)) 1

/-- Expansion of `palMov F d n` as the sum of all shifted palindrome words `palMovWord d n ℓ w`. -/
theorem palMov_eq_sum_words (F : Type*) [Semiring F] (d n : Nat) :
    palMov F d n = ∑ ℓ : Fin (2 * d + 1), ∑ w : Fin d → Fin n,
      ncMonomial (palMovWord d n ℓ w) 1 := by
  unfold palMov palInner
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, one_mul, mul_one, palMovWord]

/-- `palMov F d n` is homogeneous of degree `4 * d`. -/
theorem palMov_isHomog (F : Type*) [Semiring F] (d n : Nat) :
    IsHomogNCPoly (4 * d) (palMov F d n) := by
  rw [palMov_eq_sum_words]
  apply isHomogNCPoly_sum; intro ℓ _
  apply isHomogNCPoly_sum; intro w _
  simpa [palMovWord_length] using isHomogNCPoly_ncMonomial (palMovWord d n ℓ w) (1 : F)

/-- Exact word coefficients of `palMov F d n` for `1 ≤ d`: `1` on `palMovWord d n ℓ w` and `0`
elsewhere. -/
theorem ncCoeff_palMov_of_pos {F : Type*} [Semiring F] {d n : Nat} (hd : 1 ≤ d)
    (u : List (Fin (n + 1))) :
    ncCoeff u (palMov F d n) =
      if ∃ ℓ : Fin (2 * d + 1), ∃ w : Fin d → Fin n, palMovWord d n ℓ w = u then 1 else 0 := by
  classical
  rw [palMov_eq_sum_words, ncCoeff_sum]
  simp only [ncCoeff_sum, ncCoeff_ncMonomial]
  by_cases hex : ∃ ℓ : Fin (2 * d + 1), ∃ w : Fin d → Fin n, palMovWord d n ℓ w = u
  · rcases hex with ⟨ℓ₀, w₀, rfl⟩
    have hex' : ∃ ℓ : Fin (2 * d + 1), ∃ w : Fin d → Fin n,
        palMovWord d n ℓ w = palMovWord d n ℓ₀ w₀ := ⟨ℓ₀, w₀, rfl⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single ℓ₀]
    · rw [Finset.sum_eq_single w₀]
      · simp
      · intro w _ hne
        exact ite_eq_right (fun heq => hne (palMovWord_inj hd heq).2)
      · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
    · intro ℓ _ hne
      apply Finset.sum_eq_zero; intro w _
      exact ite_eq_right (fun heq => hne (palMovWord_inj hd heq).1)
    · intro hmem; exact absurd (Finset.mem_univ ℓ₀) hmem
  · rw [ite_eq_right hex]
    apply Finset.sum_eq_zero; intro ℓ _
    apply Finset.sum_eq_zero; intro w _
    exact ite_eq_right (fun heq => hex ⟨ℓ, w, heq⟩)

/-- `palMov F d n` is nonzero whenever `Nontrivial F`, `1 ≤ d`, and `1 ≤ n`. -/
theorem palMov_ne_zero {F : Type*} [Semiring F] [Nontrivial F] {d n : Nat}
    (hd : 1 ≤ d) (hn : 1 ≤ n) : palMov F d n ≠ 0 := by
  intro hz
  let w0 : Fin d → Fin n := fun _ => ⟨0, hn⟩
  have hc := congrArg (ncCoeff (palMovWord d n 0 w0)) hz
  have hex' : ∃ ℓ : Fin (2 * d + 1), ∃ w : Fin d → Fin n,
      palMovWord d n ℓ w = palMovWord d n 0 w0 := ⟨0, w0, rfl⟩
  rw [ncCoeff_palMov_of_pos hd, ncCoeff_zero] at hc
  simp only [hex', ↓reduceIte] at hc
  exact one_ne_zero hc

/-- Leaf gate predicate for `NCFieldCircuit`: gate `idx` is a `.const` or `.var` gate. -/
def IsLeafNCFieldGate {F : Type*} {m : Nat} (C : NCFieldCircuit F m) (idx : Nat) : Prop :=
  (∃ c, C.gates[idx]? = some (NCFieldGate.const c)) ∨
    ∃ v, C.gates[idx]? = some (NCFieldGate.var v)

/-- Skewness predicate for `NCFieldCircuit`: every `.mul l r` gate has at least one leaf child. -/
def IsSkewNCFieldCircuit {F : Type*} {m : Nat} (C : NCFieldCircuit F m) : Prop :=
  ∀ i l r : Nat, C.gates[i]? = some (NCFieldGate.mul l r) →
    IsLeafNCFieldGate C l ∨ IsLeafNCFieldGate C r

private def NCGatesWF {F : Type*} {m : Nat} (gates : List (NCFieldGate F m)) : Prop :=
  ∀ (i : Nat) (g : NCFieldGate F m), gates[i]? = some g → g.ValidBelow i

private def NCGatesSkew {F : Type*} {m : Nat} (gates : List (NCFieldGate F m)) : Prop :=
  ∀ i l r : Nat, gates[i]? = some (NCFieldGate.mul l r) →
    ((∃ c, gates[l]? = some (NCFieldGate.const c)) ∨
      ∃ v, gates[l]? = some (NCFieldGate.var v)) ∨
    ((∃ c, gates[r]? = some (NCFieldGate.const c)) ∨
      ∃ v, gates[r]? = some (NCFieldGate.var v))

private noncomputable def ncFieldEvalGate {F : Type*} [Semiring F] {m : Nat}
    (gates : List (NCFieldGate F m)) (i : Nat) : NCPoly F m :=
  ncFieldEvalPolyFuel gates (i + 1) i

private theorem ncFieldEvalGate_append {F : Type*} [Semiring F] {m : Nat}
    {gates ext : List (NCFieldGate F m)} (hwf : NCGatesWF gates) {i : Nat} (hi : i < gates.length) :
    ncFieldEvalGate (gates ++ ext) i = ncFieldEvalGate gates i :=
  (ncFieldFuel_stable (F := F) (S := F) id (fun _ => 0) gates ext (fun {k} {g} h => hwf k g h)
    i (i + 1) (i + 1) hi (Nat.lt_succ_self i) (Nat.lt_succ_self i)).1

private theorem ncFieldEvalGate_eq {F : Type*} [Semiring F] {m : Nat}
    {gates : List (NCFieldGate F m)} (hwf : NCGatesWF gates) {i : Nat} (hi : i < gates.length) :
    ncFieldEvalGate gates i =
      match gates[i]? with
      | some (.const c) => ncConst c
      | some (.var v) => ncVar F v
      | some (.sum cs) => (cs.map (ncFieldEvalGate gates)).sum
      | some (.mul l r) => ncFieldEvalGate gates l * ncFieldEvalGate gates r
      | none => 0 := by
  unfold ncFieldEvalGate; conv_lhs => unfold ncFieldEvalPolyFuel
  cases hg : gates[i]? with
  | none => rfl
  | some gate =>
      cases gate with
      | const _ | var _ => rfl
      | sum cs =>
          dsimp only; congr 1; refine List.map_congr_left fun c hc => ?_
          have hlt := hwf i (.sum cs) hg c hc
          have hst := (ncFieldFuel_stable (F := F) (S := F) id (fun _ => 0) gates []
            (fun {k} {g} h => hwf k g h) c i (c + 1) (by omega) hlt (by omega)).1
          simpa using hst
      | mul l r =>
          rcases hwf i (.mul l r) hg with ⟨hl, hr⟩
          have hsl := (ncFieldFuel_stable (F := F) (S := F) id (fun _ => 0) gates []
            (fun {k} {g} h => hwf k g h) l i (l + 1) (by omega) hl (by omega)).1
          have hsr := (ncFieldFuel_stable (F := F) (S := F) id (fun _ => 0) gates []
            (fun {k} {g} h => hwf k g h) r i (r + 1) (by omega) hr (by omega)).1
          simp only [List.append_nil] at hsl hsr
          dsimp only; rw [hsl, hsr]

private theorem ncGatesWF_snoc {F : Type*} {m : Nat} {gates : List (NCFieldGate F m)}
    (hwf : NCGatesWF gates) (g : NCFieldGate F m) (hg : g.ValidBelow gates.length) :
    NCGatesWF (gates ++ [g]) := by
  intro i g' hgi
  by_cases hi : i < gates.length
  · rw [List.getElem?_append_left hi] at hgi; exact hwf i g' hgi
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hgi
    cases hsub : i - gates.length with
    | zero =>
        rw [hsub] at hgi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
        have hieq : i = gates.length := by omega
        subst hieq; subst hgi; exact hg
    | succ k => rw [hsub] at hgi; simp at hgi

private theorem ncGatesSkew_snoc_nonmul {F : Type*} {m : Nat} {gates : List (NCFieldGate F m)}
    (hsk : NCGatesSkew gates) (g : NCFieldGate F m) (hnm : ∀ l r, g ≠ .mul l r) :
    NCGatesSkew (gates ++ [g]) := by
  intro i l r hgi
  by_cases hi : i < gates.length
  · rw [List.getElem?_append_left hi] at hgi
    rcases hsk i l r hgi with (⟨c, hc⟩ | ⟨v, hv⟩) | (⟨c, hc⟩ | ⟨v, hv⟩)
    · left; left; exact ⟨c, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hc).1)]; exact hc⟩
    · left; right; exact ⟨v, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hv).1)]; exact hv⟩
    · right; left; exact ⟨c, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hc).1)]; exact hc⟩
    · right; right; exact ⟨v, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hv).1)]; exact hv⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hgi
    cases hsub : i - gates.length with
    | zero =>
        rw [hsub] at hgi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
        exact absurd hgi (hnm l r)
    | succ k => rw [hsub] at hgi; simp at hgi

private theorem ncGatesSkew_snoc_mul {F : Type*} {m : Nat} {gates : List (NCFieldGate F m)}
    (hsk : NCGatesSkew gates) (l r : Nat)
    (hlr : ((∃ c, gates[l]? = some (NCFieldGate.const c)) ∨
        ∃ v, gates[l]? = some (NCFieldGate.var v)) ∨
      ((∃ c, gates[r]? = some (NCFieldGate.const c)) ∨
        ∃ v, gates[r]? = some (NCFieldGate.var v))) :
    NCGatesSkew (gates ++ [.mul l r]) := by
  intro i l' r' hgi
  by_cases hi : i < gates.length
  · rw [List.getElem?_append_left hi] at hgi
    rcases hsk i l' r' hgi with (⟨c, hc⟩ | ⟨v, hv⟩) | (⟨c, hc⟩ | ⟨v, hv⟩)
    · left; left; exact ⟨c, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hc).1)]; exact hc⟩
    · left; right; exact ⟨v, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hv).1)]; exact hv⟩
    · right; left; exact ⟨c, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hc).1)]; exact hc⟩
    · right; right; exact ⟨v, by rw [List.getElem?_append_left
        ((List.getElem?_eq_some_iff.mp hv).1)]; exact hv⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hgi
    cases hsub : i - gates.length with
    | zero =>
        rw [hsub] at hgi
        simp only [List.getElem?_cons_zero, Option.some.injEq, NCFieldGate.mul.injEq] at hgi
        rcases hgi with ⟨rfl, rfl⟩
        rcases hlr with (⟨c, hc⟩ | ⟨v, hv⟩) | (⟨c, hc⟩ | ⟨v, hv⟩)
        · left; left; exact ⟨c, by rw [List.getElem?_append_left
            ((List.getElem?_eq_some_iff.mp hc).1)]; exact hc⟩
        · left; right; exact ⟨v, by rw [List.getElem?_append_left
            ((List.getElem?_eq_some_iff.mp hv).1)]; exact hv⟩
        · right; left; exact ⟨c, by rw [List.getElem?_append_left
            ((List.getElem?_eq_some_iff.mp hc).1)]; exact hc⟩
        · right; right; exact ⟨v, by rw [List.getElem?_append_left
            ((List.getElem?_eq_some_iff.mp hv).1)]; exact hv⟩
    | succ k => rw [hsub] at hgi; simp at hgi

private def palTermsLoop {F : Type*} {n : Nat} (cur : Nat) :
    List (Fin n) → List (NCFieldGate F (n + 1)) → List (NCFieldGate F (n + 1)) × List Nat
  | [], gates => (gates, [])
  | a :: as, gates =>
      let g1 := gates ++ [NCFieldGate.mul a.val cur]
      let g2 := g1 ++ [NCFieldGate.mul gates.length a.val]
      let res := palTermsLoop cur as g2
      (res.1, (gates.length + 1) :: res.2)

private theorem palTermsLoop_spec {F : Type*} [Semiring F] {n : Nat} (cur : Nat) :
    ∀ (as : List (Fin n)) (gates : List (NCFieldGate F (n + 1))),
      NCGatesWF gates → NCGatesSkew gates → cur < gates.length →
      (∀ a : Fin n, gates[a.val]? = some (.var a.castSucc)) →
      let res := palTermsLoop cur as gates
      (∃ ext, res.1 = gates ++ ext ∧ ext.length = 2 * as.length) ∧
      NCGatesWF res.1 ∧ NCGatesSkew res.1 ∧
      (∀ c ∈ res.2, c < res.1.length) ∧
      (∀ a : Fin n, res.1[a.val]? = some (.var a.castSucc)) ∧
      (∀ idx < gates.length, res.1[idx]? = gates[idx]?) ∧
      (res.2.map (ncFieldEvalGate res.1)).sum =
        (as.map fun a => ncVar F a.castSucc * ncFieldEvalGate gates cur *
          ncVar F a.castSucc).sum := by
  intro as
  induction as with
  | nil =>
      intro gates hwf hsk _ hvars
      exact ⟨⟨[], by simp [palTermsLoop], rfl⟩, hwf, hsk,
        fun _ h => by simp [palTermsLoop] at h, hvars, fun _ _ => rfl, by simp [palTermsLoop]⟩
  | cons a rest ih =>
      intro gates hwf hsk hcur hvars
      let g1 := gates ++ [NCFieldGate.mul a.val cur]
      let g2 := g1 ++ [NCFieldGate.mul gates.length a.val]
      have ha_get : gates[a.val]? = some (.var a.castSucc) := hvars a
      have ha_lt : a.val < gates.length := (List.getElem?_eq_some_iff.mp ha_get).1
      have hg1_len : g1.length = gates.length + 1 := by simp [g1]
      have hg2_len : g2.length = gates.length + 2 := by simp [g2, g1]
      have hwf1 : NCGatesWF g1 := ncGatesWF_snoc hwf (.mul a.val cur) ⟨ha_lt, hcur⟩
      have hsk1 : NCGatesSkew g1 :=
        ncGatesSkew_snoc_mul hsk a.val cur (Or.inl (Or.inr ⟨a.castSucc, ha_get⟩))
      have ha_lt1 : a.val < g1.length := by omega
      have ha_get1 : g1[a.val]? = some (.var a.castSucc) := by
        rw [List.getElem?_append_left ha_lt]; exact ha_get
      have hwf2 : NCGatesWF g2 :=
        ncGatesWF_snoc hwf1 (.mul gates.length a.val) ⟨by omega, ha_lt1⟩
      have hsk2 : NCGatesSkew g2 :=
        ncGatesSkew_snoc_mul hsk1 gates.length a.val (Or.inr (Or.inr ⟨a.castSucc, ha_get1⟩))
      have hvars2 : ∀ b : Fin n, g2[b.val]? = some (.var b.castSucc) := fun b => by
        have hb_lt : b.val < gates.length := (List.getElem?_eq_some_iff.mp (hvars b)).1
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left hb_lt]
        exact hvars b
      have hcur2 : cur < g2.length := by omega
      rcases ih g2 hwf2 hsk2 hcur2 hvars2 with
        ⟨⟨ext', hext', hlen'⟩, hwf_r, hsk_r, hmem_r, hvars_r, hpres_r, hev_r⟩
      have hmid_lt : gates.length + 1 < g2.length := by omega
      have hmid_get : g2[gates.length + 1]? = some (.mul gates.length a.val) := by
        simp [g2, g1]
      have hfst_lt : gates.length < g1.length := by omega
      have hfst_get : g1[gates.length]? = some (.mul a.val cur) := by simp [g1]
      have hev_fst : ncFieldEvalGate g1 gates.length =
          ncVar F a.castSucc * ncFieldEvalGate gates cur := by
        rw [ncFieldEvalGate_eq hwf1 hfst_lt, hfst_get]
        dsimp only
        rw [ncFieldEvalGate_append hwf ha_lt, ncFieldEvalGate_append hwf hcur,
          ncFieldEvalGate_eq hwf ha_lt, ha_get]
      have hev_mid : ncFieldEvalGate g2 (gates.length + 1) =
          ncVar F a.castSucc * ncFieldEvalGate gates cur * ncVar F a.castSucc := by
        rw [ncFieldEvalGate_eq hwf2 hmid_lt, hmid_get]
        dsimp only
        rw [ncFieldEvalGate_append hwf1 hfst_lt, hev_fst,
          ncFieldEvalGate_append hwf1 ha_lt1, ncFieldEvalGate_append hwf ha_lt,
          ncFieldEvalGate_eq hwf ha_lt, ha_get]
      have hev_cur2 : ncFieldEvalGate g2 cur = ncFieldEvalGate gates cur := by
        rw [ncFieldEvalGate_append hwf1 (by omega), ncFieldEvalGate_append hwf hcur]
      refine ⟨⟨[NCFieldGate.mul a.val cur, NCFieldGate.mul gates.length a.val] ++ ext', ?_, ?_⟩,
        hwf_r, hsk_r, ?_, hvars_r, ?_, ?_⟩
      · dsimp only [palTermsLoop]; rw [hext']; simp [g2, g1, List.append_assoc]
      · simp [hlen']; omega
      · intro c hc
        simp only [palTermsLoop, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · dsimp only [palTermsLoop]; rw [hext']; simp [g2, g1]
        · exact hmem_r c hc'
      · intro idx hidx
        dsimp only [palTermsLoop]
        rw [hpres_r idx (by omega), List.getElem?_append_left (by omega),
          List.getElem?_append_left hidx]
      · simp only [palTermsLoop, List.map_cons, List.sum_cons]
        have hev_head : ncFieldEvalGate (palTermsLoop cur rest g2).1 (gates.length + 1) =
            ncFieldEvalGate g2 (gates.length + 1) := by
          rw [hext']; exact ncFieldEvalGate_append hwf2 hmid_lt
        show ncFieldEvalGate (palTermsLoop cur rest g2).1 (gates.length + 1) +
            ((palTermsLoop cur rest g2).2.map
              (ncFieldEvalGate (palTermsLoop cur rest g2).1)).sum = _
        rw [hev_head, hev_mid, hev_r, hev_cur2]

private def palInnerStep {F : Type*} {n : Nat}
    (gates : List (NCFieldGate F (n + 1))) (cur : Nat) :
    List (NCFieldGate F (n + 1)) × Nat :=
  let res := palTermsLoop cur (List.finRange n) gates
  (res.1 ++ [NCFieldGate.sum res.2], res.1.length)

private def buildPalGates {F : Type*} {n : Nat} (gates : List (NCFieldGate F (n + 1)))
    (cur : Nat) : Nat → List (NCFieldGate F (n + 1)) × Nat
  | 0 => (gates, cur)
  | k + 1 =>
      let prev := buildPalGates gates cur k
      palInnerStep prev.1 prev.2

private theorem buildPalGates_spec {F : Type*} [Semiring F] {n : Nat}
    (gates : List (NCFieldGate F (n + 1))) (cur : Nat)
    (hwf : NCGatesWF gates) (hsk : NCGatesSkew gates) (hcur : cur < gates.length)
    (hvars : ∀ a : Fin n, gates[a.val]? = some (.var a.castSucc))
    (hev0 : ncFieldEvalGate gates cur = ncConst 1) :
    ∀ d : Nat,
      let res := buildPalGates gates cur d
      res.1.length = gates.length + d * (2 * n + 1) ∧
      NCGatesWF res.1 ∧ NCGatesSkew res.1 ∧ res.2 < res.1.length ∧
      (∀ idx < gates.length, res.1[idx]? = gates[idx]?) ∧
      (∀ a : Fin n, res.1[a.val]? = some (.var a.castSucc)) ∧
      ncFieldEvalGate res.1 res.2 = palInner F d n := by
  intro d
  induction d with
  | zero =>
      refine ⟨by simp [buildPalGates], hwf, hsk, hcur, fun _ _ => rfl, hvars, ?_⟩
      simpa [buildPalGates, palInner_zero] using hev0
  | succ k ih =>
      rcases ih with ⟨hlen_k, hwf_k, hsk_k, hcur_k, hpres_k, hvars_k, hev_k⟩
      let prev := buildPalGates gates cur k
      rcases palTermsLoop_spec prev.2 (List.finRange n) prev.1 hwf_k hsk_k hcur_k hvars_k with
        ⟨⟨ext0, hext0, hlen0⟩, hwf0, hsk0, hmem0, hvars0, hpres0, hev0'⟩
      let res0 := palTermsLoop prev.2 (List.finRange n) prev.1
      let gNext := res0.1 ++ [NCFieldGate.sum res0.2]
      have hwf_next : NCGatesWF gNext := ncGatesWF_snoc hwf0 (.sum res0.2) hmem0
      have hsk_next : NCGatesSkew gNext :=
        ncGatesSkew_snoc_nonmul hsk0 (.sum res0.2) (fun _ _ h => by cases h)
      have hcur_next : res0.1.length < gNext.length := by simp [gNext]
      have hlen_res0 : res0.1.length = prev.1.length + 2 * n := by
        show (palTermsLoop prev.2 (List.finRange n) prev.1).1.length = _
        rw [hext0, List.length_append, hlen0, List.length_finRange]
      have hlen_prev : prev.1.length = gates.length + k * (2 * n + 1) := hlen_k
      have hlen_next : gNext.length = gates.length + (k + 1) * (2 * n + 1) := by
        simp only [gNext, List.length_append, List.length_singleton, hlen_res0, hlen_prev]
        ring
      have hpres_next : ∀ idx < gates.length, gNext[idx]? = gates[idx]? := fun idx hidx => by
        have hlt_k : idx < prev.1.length := by rw [hlen_prev]; omega
        have hlt_0 : idx < res0.1.length := by rw [hlen_res0]; omega
        rw [List.getElem?_append_left hlt_0, hpres0 idx hlt_k, hpres_k idx hidx]
      have hvars_next : ∀ a : Fin n, gNext[a.val]? = some (.var a.castSucc) := fun a => by
        have ha_lt : a.val < res0.1.length := (List.getElem?_eq_some_iff.mp (hvars0 a)).1
        rw [List.getElem?_append_left ha_lt]; exact hvars0 a
      have hev_next : ncFieldEvalGate gNext res0.1.length = palInner F (k + 1) n := by
        rw [ncFieldEvalGate_eq hwf_next hcur_next]
        have hget_sum : gNext[res0.1.length]? = some (.sum res0.2) := by simp [gNext]
        rw [hget_sum]; dsimp only
        have hmap : res0.2.map (ncFieldEvalGate gNext) = res0.2.map (ncFieldEvalGate res0.1) :=
          List.map_congr_left fun c hc => ncFieldEvalGate_append hwf0 (hmem0 c hc)
        rw [hmap, hev0', hev_k, palInner_succ, Fin.sum_univ_def]
      exact ⟨hlen_next, hwf_next, hsk_next, hcur_next, hpres_next, hvars_next, hev_next⟩

private def addRightZLoop {F : Type*} {n : Nat} (zIdx : Nat) :
    Nat → List (NCFieldGate F (n + 1)) → Nat → List (NCFieldGate F (n + 1)) × List Nat
  | 0, gates, rCur => (gates, [rCur])
  | k + 1, gates, rCur =>
      let gNext := gates ++ [NCFieldGate.mul rCur zIdx]
      let nextIdx := gates.length
      let res := addRightZLoop zIdx k gNext nextIdx
      (res.1, rCur :: res.2)

private theorem addRightZLoop_head {F : Type*} {n : Nat} (zIdx m : Nat)
    (gates : List (NCFieldGate F (n + 1))) (rCur : Nat) :
    (addRightZLoop zIdx m gates rCur).2.head? = some rCur := by
  cases m <;> rfl

private theorem addRightZLoop_spec {F : Type*} [Semiring F] {n : Nat} (zIdx : Nat)
    (P : NCPoly F (n + 1)) :
    ∀ (m : Nat) (gates : List (NCFieldGate F (n + 1))) (rCur k0 : Nat),
      NCGatesWF gates → NCGatesSkew gates → rCur < gates.length → zIdx < gates.length →
      gates[zIdx]? = some (.var (Fin.last n)) →
      ncFieldEvalGate gates rCur = P * ncMonomial (List.replicate k0 (Fin.last n)) 1 →
      let res := addRightZLoop zIdx m gates rCur
      res.1.length = gates.length + m ∧
      NCGatesWF res.1 ∧ NCGatesSkew res.1 ∧
      res.2.length = m + 1 ∧
      (∀ idx < gates.length, res.1[idx]? = gates[idx]?) ∧
      (∀ c ∈ res.2, c < res.1.length) ∧
      ∀ (j : Nat) (hj : j < res.2.length),
        ncFieldEvalGate res.1 (res.2[j]'hj) =
          P * ncMonomial (List.replicate (k0 + j) (Fin.last n)) 1 := by
  intro m
  induction m with
  | zero =>
      intro gates rCur k0 hwf hsk hr hz _ hev
      refine ⟨rfl, hwf, hsk, rfl, fun _ _ => rfl,
        fun c hc => by simp [addRightZLoop] at hc; subst hc; exact hr, fun j hj => ?_⟩
      have hj0 : j = 0 := by simp [addRightZLoop] at hj; omega
      subst hj0; simpa [addRightZLoop] using hev
  | succ m' ih =>
      intro gates rCur k0 hwf hsk hr hz hz_get hev
      let gNext := gates ++ [NCFieldGate.mul rCur zIdx]
      let nextIdx := gates.length
      have hgNext_len : gNext.length = gates.length + 1 := by simp [gNext]
      have hwf_n : NCGatesWF gNext := ncGatesWF_snoc hwf (.mul rCur zIdx) ⟨hr, hz⟩
      have hsk_n : NCGatesSkew gNext :=
        ncGatesSkew_snoc_mul hsk rCur zIdx (Or.inr (Or.inr ⟨Fin.last n, hz_get⟩))
      have hnext_lt : nextIdx < gNext.length := by simp [gNext, nextIdx]
      have hz_lt_n : zIdx < gNext.length := by omega
      have hz_get_n : gNext[zIdx]? = some (.var (Fin.last n)) := by
        rw [List.getElem?_append_left hz]; exact hz_get
      have hev_next : ncFieldEvalGate gNext nextIdx =
          P * ncMonomial (List.replicate (k0 + 1) (Fin.last n)) 1 := by
        rw [ncFieldEvalGate_eq hwf_n hnext_lt]
        have hg_next : gNext[nextIdx]? = some (.mul rCur zIdx) := by simp [gNext, nextIdx]
        rw [hg_next]; dsimp only
        rw [ncFieldEvalGate_append hwf hr, ncFieldEvalGate_append hwf hz,
          ncFieldEvalGate_eq hwf hz, hz_get, hev]
        simp only [ncVar, mul_assoc, ncMonomial_mul_ncMonomial, mul_one, List.replicate_succ']
      rcases ih gNext nextIdx (k0 + 1) hwf_n hsk_n hnext_lt hz_lt_n hz_get_n hev_next with
        ⟨hlen_r, hwf_r, hsk_r, hrlen_r, hpres_r, hmem_r, hev_r⟩
      have hres_len : (addRightZLoop zIdx (m' + 1) gates rCur).1.length = gates.length + (m' + 1) := by
        dsimp only [addRightZLoop]; rw [hlen_r, hgNext_len]; omega
      have hres_rlen : (addRightZLoop zIdx (m' + 1) gates rCur).2.length = m' + 1 + 1 := by
        dsimp only [addRightZLoop]; rw [List.length_cons, hrlen_r]
      refine ⟨hres_len, hwf_r, hsk_r, hres_rlen, ?_, ?_, ?_⟩
      · intro idx hidx
        dsimp only [addRightZLoop]
        rw [hpres_r idx (by omega), List.getElem?_append_left hidx]
      · intro c hc
        simp only [addRightZLoop, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hres_len ▸ Nat.lt_of_lt_of_le hr (by omega)
        · exact hmem_r c hc'
      · intro j hj
        cases j with
        | zero =>
            simp only [addRightZLoop, List.getElem_cons_zero]
            have hmem_res : (addRightZLoop zIdx m' gNext nextIdx).1 =
                gNext ++ (addRightZLoop zIdx m' gNext nextIdx).1.drop gNext.length := by
              have htake : (addRightZLoop zIdx m' gNext nextIdx).1.take gNext.length = gNext := by
                apply List.ext_getElem
                · simp [hlen_r]
                · intro i hi1 hi2
                  have hlt : i < gNext.length := by simpa using hi2
                  have hget := hpres_r i hlt
                  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt] at hget
                  simp only [Option.some.injEq] at hget
                  simpa [List.getElem_take] using hget
              conv_lhs => rw [← List.take_append_drop gNext.length
                (addRightZLoop zIdx m' gNext nextIdx).1, htake]
            change ncFieldEvalGate (addRightZLoop zIdx m' gNext nextIdx).1 rCur = _
            rw [hmem_res, ncFieldEvalGate_append hwf_n (by omega),
              ncFieldEvalGate_append hwf hr, hev]
            simp only [Nat.add_zero]
        | succ j' =>
            simp only [addRightZLoop, List.getElem_cons_succ]
            have hj_lt : j' < (addRightZLoop zIdx m' gNext nextIdx).2.length := by
              rw [hrlen_r]; rw [hres_rlen] at hj; omega
            have he := hev_r j' hj_lt
            change ncFieldEvalGate (addRightZLoop zIdx m' gNext nextIdx).1
              (addRightZLoop zIdx m' gNext nextIdx).2[j'] = _
            rw [he]; simp only [Nat.add_assoc, Nat.add_comm 1 j']

private def addHornerLoop {F : Type*} {n : Nat} (zIdx : Nat) :
    List Nat → List (NCFieldGate F (n + 1)) → Nat → List (NCFieldGate F (n + 1)) × Nat
  | [], gates, hCur => (gates, hCur)
  | rIdx :: rest, gates, hCur =>
      let zMulIdx := gates.length
      let g1 := gates ++ [NCFieldGate.mul zIdx hCur]
      let nextHIdx := g1.length
      let g2 := g1 ++ [NCFieldGate.sum [rIdx, zMulIdx]]
      addHornerLoop zIdx rest g2 nextHIdx

private theorem fin_sum_cast {M : Type*} [AddCommMonoid M] {a b : Nat} (h : a = b)
    (f : Fin a → M) (g : Fin b → M) (heq : ∀ j (hj : j < a), f ⟨j, hj⟩ = g ⟨j, h ▸ hj⟩) :
    ∑ j : Fin a, f j = ∑ j : Fin b, g j := by
  subst h
  exact Finset.sum_congr rfl fun j _ => heq j.val j.isLt

private theorem addHornerLoop_spec {F : Type*} [Semiring F] {n : Nat} (zIdx : Nat)
    (P : NCPoly F (n + 1)) :
    ∀ (rs : List Nat) (gates : List (NCFieldGate F (n + 1))) (hCur k0 : Nat),
      NCGatesWF gates → NCGatesSkew gates → hCur < gates.length → zIdx < gates.length →
      gates[zIdx]? = some (.var (Fin.last n)) →
      (∀ r ∈ rs, r < gates.length) →
      (∀ i (hi : i < rs.length),
        ncFieldEvalGate gates (rs[i]'hi) =
          P * ncMonomial (List.replicate (k0 + 1 + i) (Fin.last n)) 1) →
      ncFieldEvalGate gates hCur =
        ∑ j : Fin (k0 + 1),
          ncMonomial (List.replicate j.val (Fin.last n)) 1 * P *
            ncMonomial (List.replicate (k0 - j.val) (Fin.last n)) 1 →
      let res := addHornerLoop zIdx rs gates hCur
      res.1.length = gates.length + 2 * rs.length ∧
      NCGatesWF res.1 ∧ NCGatesSkew res.1 ∧ res.2 < res.1.length ∧
      ncFieldEvalGate res.1 res.2 =
        ∑ j : Fin (k0 + rs.length + 1),
          ncMonomial (List.replicate j.val (Fin.last n)) 1 * P *
            ncMonomial (List.replicate (k0 + rs.length - j.val) (Fin.last n)) 1 := by
  intro rs
  induction rs with
  | nil =>
      intro gates hCur k0 hwf hsk hh hz _ _ _ hev
      refine ⟨by simp [addHornerLoop], hwf, hsk, hh, ?_⟩
      simpa [addHornerLoop] using hev
  | cons rIdx rest ih =>
      intro gates hCur k0 hwf hsk hh hz hz_get hmem hrs hev
      have hr_lt : rIdx < gates.length := hmem rIdx List.mem_cons_self
      let g1 := gates ++ [NCFieldGate.mul zIdx hCur]
      let g2 := g1 ++ [NCFieldGate.sum [rIdx, gates.length]]
      have hg1_len : g1.length = gates.length + 1 := by simp [g1]
      have hg2_len : g2.length = gates.length + 2 := by simp [g2, g1]
      have hwf1 : NCGatesWF g1 := ncGatesWF_snoc hwf (.mul zIdx hCur) ⟨hz, hh⟩
      have hsk1 : NCGatesSkew g1 :=
        ncGatesSkew_snoc_mul hsk zIdx hCur (Or.inl (Or.inr ⟨Fin.last n, hz_get⟩))
      have hwf2 : NCGatesWF g2 := ncGatesWF_snoc hwf1 (.sum [rIdx, gates.length]) (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega)
      have hsk2 : NCGatesSkew g2 :=
        ncGatesSkew_snoc_nonmul hsk1 (.sum [rIdx, gates.length]) (fun _ _ h => by cases h)
      have hnext_lt : g1.length < g2.length := by omega
      have hz_lt2 : zIdx < g2.length := by omega
      have hz_get2 : g2[zIdx]? = some (.var (Fin.last n)) := by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left hz]; exact hz_get
      have hmem2 : ∀ r ∈ rest, r < g2.length := fun r hr => by
        have := hmem r (List.mem_cons_of_mem _ hr); omega
      have hrs2 : ∀ i (hi : i < rest.length),
          ncFieldEvalGate g2 (rest[i]'hi) =
            P * ncMonomial (List.replicate (k0 + 1 + 1 + i) (Fin.last n)) 1 := by
        intro i hi
        have hlt_g : rest[i] < gates.length := hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hi))
        rw [ncFieldEvalGate_append hwf1 (by omega), ncFieldEvalGate_append hwf hlt_g]
        have hi' : i + 1 < (rIdx :: rest).length := by simp; omega
        have h0 := hrs (i + 1) hi'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h0
      have hev_zmul : ncFieldEvalGate g1 gates.length =
          ncVar F (Fin.last n) * ncFieldEvalGate gates hCur := by
        have hl1 : gates.length < g1.length := by omega
        rw [ncFieldEvalGate_eq hwf1 hl1]
        have hg1 : g1[gates.length]? = some (.mul zIdx hCur) := by simp [g1]
        rw [hg1]; dsimp only
        rw [ncFieldEvalGate_append hwf hz, ncFieldEvalGate_append hwf hh,
          ncFieldEvalGate_eq hwf hz, hz_get]
      have hev_r0 : ncFieldEvalGate gates rIdx =
          P * ncMonomial (List.replicate (k0 + 1) (Fin.last n)) 1 := by
        have h0 := hrs 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        exact h0
      have hev_h2 : ncFieldEvalGate g2 g1.length =
          ∑ j : Fin (k0 + 1 + 1),
            ncMonomial (List.replicate j.val (Fin.last n)) 1 * P *
              ncMonomial (List.replicate (k0 + 1 - j.val) (Fin.last n)) 1 := by
        rw [ncFieldEvalGate_eq hwf2 hnext_lt]
        have hg2 : g2[g1.length]? = some (.sum [rIdx, gates.length]) := by simp [g2]
        rw [hg2]; dsimp only
        rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
          List.sum_nil, add_zero, ncFieldEvalGate_append hwf1 (by omega),
          ncFieldEvalGate_append hwf hr_lt, ncFieldEvalGate_append hwf1 (by omega),
          hev_r0, hev_zmul, hev]
        conv_rhs => rw [Fin.sum_univ_succ]
        congr 1
        · have h1 : (ncMonomial ([] : List (Fin (n + 1))) (1 : F)) = 1 := rfl
          simp only [Fin.val_zero, Nat.sub_zero, List.replicate_zero, h1, one_mul]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← mul_assoc, ncVar, ncMonomial_mul_ncMonomial, one_mul]
          simp only [Fin.val_succ, Nat.succ_sub_succ, List.replicate_succ, List.singleton_append]
      rcases ih g2 g1.length (k0 + 1) hwf2 hsk2 hnext_lt hz_lt2 hz_get2 hmem2 hrs2 hev_h2 with
        ⟨hlen_f, hwf_f, hsk_f, hf_lt, hev_f⟩
      refine ⟨?_, hwf_f, hsk_f, hf_lt, ?_⟩
      · dsimp only [addHornerLoop]; rw [hlen_f, hg2_len]; simp; omega
      · dsimp only [addHornerLoop]; rw [hev_f]
        refine fin_sum_cast (by simp; omega) _ _ fun j hj => ?_
        have hsub : k0 + 1 + rest.length - j = k0 + (rIdx :: rest).length - j := by
          simp; omega
        rw [hsub]

private def palMovRawGates (F : Type*) [Semiring F] (d n : Nat) :
    List (NCFieldGate F (n + 1)) × Nat :=
  let init := List.ofFn (fun a : Fin n => NCFieldGate.var a.castSucc) ++
    [NCFieldGate.var (Fin.last n), NCFieldGate.const 1]
  let zIdx := n
  let pal0 := n + 1
  let pRes := buildPalGates init pal0 d
  let rRes := addRightZLoop zIdx (2 * d) pRes.1 pRes.2
  addHornerLoop zIdx rRes.2.tail rRes.1 pRes.2

private theorem palMovRawGates_spec (F : Type*) [Semiring F] (d n : Nat) :
    let res := palMovRawGates F d n
    res.1.length = 2 * d * n + 7 * d + n + 2 ∧
    NCGatesWF res.1 ∧ NCGatesSkew res.1 ∧ res.2 < res.1.length ∧
    ncFieldEvalGate res.1 res.2 = palMov F d n := by
  let init : List (NCFieldGate F (n + 1)) :=
    List.ofFn (fun a : Fin n => NCFieldGate.var a.castSucc) ++
      [NCFieldGate.var (Fin.last n), NCFieldGate.const 1]
  have hinit_len : init.length = n + 2 := by simp [init]
  have hwf_init : NCGatesWF init := by
    intro i g hgi
    by_cases hi : i < n
    · rw [List.getElem?_append_left (by simp; exact hi)] at hgi
      simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hgi
      subst hgi; trivial
    · rw [List.getElem?_append_right (by simp; omega)] at hgi
      simp only [List.length_ofFn] at hgi
      have hsub : i - n = 0 ∨ i - n = 1 := by
        have hlt := (List.getElem?_eq_some_iff.mp hgi).1
        simp only [List.length_cons, List.length_nil] at hlt; omega
      rcases hsub with h0 | h1
      · rw [h0] at hgi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
        subst hgi; trivial
      · rw [h1] at hgi
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hgi
        subst hgi; trivial
  have hsk_init : NCGatesSkew init := by
    intro i l r hgi
    by_cases hi : i < n
    · rw [List.getElem?_append_left (by simp; exact hi)] at hgi
      simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hgi
      cases hgi
    · rw [List.getElem?_append_right (by simp; omega)] at hgi
      simp only [List.length_ofFn] at hgi
      have hsub : i - n = 0 ∨ i - n = 1 := by
        have hlt := (List.getElem?_eq_some_iff.mp hgi).1
        simp only [List.length_cons, List.length_nil] at hlt; omega
      rcases hsub with h0 | h1
      · rw [h0] at hgi; simp at hgi
      · rw [h1] at hgi; simp at hgi
  have hvars_init : ∀ a : Fin n, init[a.val]? = some (.var a.castSucc) := fun a => by
    rw [List.getElem?_append_left (by simp)]
    simp
  have hz_init : init[n]? = some (.var (Fin.last n)) := by
    rw [List.getElem?_append_right (by simp)]; simp
  have hpal0_lt : n + 1 < init.length := by omega
  have hev_pal0 : ncFieldEvalGate init (n + 1) = ncConst 1 := by
    rw [ncFieldEvalGate_eq hwf_init hpal0_lt]
    have hg : init[n + 1]? = some (.const (1 : F)) := by
      rw [List.getElem?_append_right (by simp)]; simp
    rw [hg]
  rcases buildPalGates_spec init (n + 1) hwf_init hsk_init hpal0_lt hvars_init hev_pal0 d with
    ⟨hlen_p, hwf_p, hsk_p, hp_lt, hpres_p, _, hev_p⟩
  let pRes := buildPalGates init (n + 1) d
  have hz_lt_p : n < pRes.1.length := by
    change n < (buildPalGates init (n + 1) d).1.length; omega
  have hz_p : pRes.1[n]? = some (.var (Fin.last n)) := by
    rw [hpres_p n (by omega)]; exact hz_init
  have hev_p0 : ncFieldEvalGate pRes.1 pRes.2 =
      palInner F d n * ncMonomial (List.replicate 0 (Fin.last n)) 1 := by
    have h1 : (ncMonomial ([] : List (Fin (n + 1))) (1 : F)) = 1 := rfl
    rw [hev_p]; simp only [List.replicate_zero, h1, mul_one]
  rcases addRightZLoop_spec n (palInner F d n) (2 * d) pRes.1 pRes.2 0
      hwf_p hsk_p hp_lt hz_lt_p hz_p hev_p0 with
    ⟨hlen_r, hwf_r, hsk_r, hrlen_r, hpres_r, hmem_r, hev_r⟩
  let rRes := addRightZLoop n (2 * d) pRes.1 pRes.2
  have hlen_r' : rRes.1.length = pRes.1.length + 2 * d := hlen_r
  have hlen_r2 : rRes.2.length = 2 * d + 1 := hrlen_r
  have hz_lt_r : n < rRes.1.length := by rw [hlen_r']; omega
  have hz_r : rRes.1[n]? = some (.var (Fin.last n)) := by
    rw [hpres_r n hz_lt_p]; exact hz_p
  have hp_lt_p : pRes.2 < pRes.1.length := hp_lt
  have hp_lt_r : pRes.2 < rRes.1.length := by rw [hlen_r']; omega
  have hmem_tail : ∀ r ∈ rRes.2.tail, r < rRes.1.length := fun r hr =>
    hmem_r r (List.mem_of_mem_tail hr)
  have htail_len : rRes.2.tail.length = 2 * d := by
    rw [List.length_tail, hlen_r2]; omega
  have htail_eval : ∀ i (hi : i < rRes.2.tail.length),
      ncFieldEvalGate rRes.1 (rRes.2.tail[i]'hi) =
        palInner F d n * ncMonomial (List.replicate (0 + 1 + i) (Fin.last n)) 1 := by
    intro i hi
    have hi1 : i + 1 < rRes.2.length := by rw [hlen_r2]; rw [htail_len] at hi; omega
    have hidx : rRes.2.tail[i]'hi = rRes.2[i + 1]'hi1 := List.getElem_tail hi
    rw [hidx, show 0 + 1 + i = 0 + (i + 1) by omega]
    exact hev_r (i + 1) hi1
  have hev_h0 : ncFieldEvalGate rRes.1 pRes.2 =
      ∑ j : Fin (0 + 1),
        ncMonomial (List.replicate j.val (Fin.last n)) 1 * palInner F d n *
          ncMonomial (List.replicate (0 - j.val) (Fin.last n)) 1 := by
    have hhead : rRes.2.head? = some pRes.2 := addRightZLoop_head n (2 * d) pRes.1 pRes.2
    have h0lt : 0 < rRes.2.length := by rw [hlen_r2]; omega
    have hmem_r0 : rRes.2[0]'h0lt = pRes.2 := by
      have h0 : rRes.2[0]? = some (rRes.2[0]'h0lt) := List.getElem?_eq_getElem h0lt
      rw [← List.head?_eq_getElem?] at h0
      rw [hhead, Option.some.injEq] at h0
      exact h0.symm
    have hev0' := hev_r 0 h0lt
    rw [hmem_r0] at hev0'
    rw [hev0']
    have h1 : (ncMonomial ([] : List (Fin (n + 1))) (1 : F)) = 1 := rfl
    simp [List.replicate_zero, h1]
  rcases addHornerLoop_spec n (palInner F d n) rRes.2.tail rRes.1 pRes.2 0
      hwf_r hsk_r hp_lt_r hz_lt_r hz_r hmem_tail htail_eval hev_h0 with
    ⟨hlen_f, hwf_f, hsk_f, hf_lt, hev_f⟩
  refine ⟨?_, hwf_f, hsk_f, hf_lt, ?_⟩
  · dsimp only [palMovRawGates]
    rw [hlen_f, htail_len, hlen_r', hlen_p, hinit_len]; ring
  · dsimp only [palMovRawGates]
    rw [hev_f]
    unfold palMov
    refine fin_sum_cast (by rw [htail_len]; omega) _ _ fun j hj => ?_
    have hsub : 0 + rRes.2.tail.length - j = 2 * d - j := by omega
    rw [hsub]

/-- Skew `NCFieldCircuit F (n + 1)` of size `2 * d * n + 7 * d + n + 2` computing
`palMov F d n` via Horner's rule. -/
def palMovCircuit (F : Type*) [Semiring F] (d n : Nat) : NCFieldCircuit F (n + 1) where
  gates := (palMovRawGates F d n).1
  out := (palMovRawGates F d n).2
  out_lt := (palMovRawGates_spec F d n).2.2.2.1
  wf := by
    intro i g hg
    exact (palMovRawGates_spec F d n).2.1 i g hg

/-- Specification of `palMovCircuit F d n`: computes `palMov F d n`, has size
`2 * d * n + 7 * d + n + 2`, and is a skew `NCFieldCircuit`. -/
theorem palMovCircuit_spec (F : Type*) [Semiring F] (d n : Nat) :
    (palMovCircuit F d n).evalPoly = palMov F d n ∧
    (palMovCircuit F d n).size = 2 * d * n + 7 * d + n + 2 ∧
    IsSkewNCFieldCircuit (palMovCircuit F d n) := by
  obtain ⟨hlen, _, hsk, _, hev⟩ := palMovRawGates_spec F d n
  refine ⟨hev, hlen, fun i l r h => ?_⟩
  rcases hsk i l r h with (h1 | h1) | (h2 | h2)
  · left; left; exact h1
  · left; right; exact h1
  · right; left; exact h2
  · right; right; exact h2

/-- For `1 ≤ d` and `1 ≤ n`, `(palMovCircuit F d n).size ≤ 10 * d * n + 2` (`O(d * n)`). -/
theorem palMovCircuit_size_le (F : Type*) [Semiring F] {d n : Nat} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (palMovCircuit F d n).size ≤ 10 * d * n + 2 := by
  rw [(palMovCircuit_spec F d n).2.1]
  have h1 : 7 * d ≤ 7 * d * n := Nat.le_mul_of_pos_right _ hn
  have h2 : n ≤ d * n := Nat.le_mul_of_pos_left _ hd
  have hring : 2 * d * n + 7 * d * n + d * n = 10 * d * n := by ring
  omega

/-! ## Section 2: Generalized Cut Matrices and Parse-Tree Rank Upper Bound -/

/-- Combines row assignment `r` on `I` and column assignment `c` on `Iᶜ` into a full
length-`D` variable assignment. -/
def mergeWord {m D : Nat} (I : Finset (Fin D))
    (r : { j : Fin D // j ∈ I } → Fin m) (c : { j : Fin D // j ∉ I } → Fin m) : Fin D → Fin m :=
  fun j => if hj : j ∈ I then r ⟨j, hj⟩ else c ⟨j, hj⟩

/-- Generalized cut matrix `cutMatSet g I` over bipartition `(I, Iᶜ)` of `Fin D`. -/
def cutMatSet {F : Type*} [Semiring F] {m D : Nat} (g : NCPoly F m) (I : Finset (Fin D)) :
    Matrix ({ j : Fin D // j ∈ I } → Fin m) ({ j : Fin D // j ∉ I } → Fin m) F :=
  fun r c => ncCoeff (List.ofFn (mergeWord I r c)) g

/-- `cutMatSet` of `0` is the zero matrix. -/
@[simp]
theorem cutMatSet_zero {F : Type*} [Semiring F] {m D : Nat} (I : Finset (Fin D)) :
    cutMatSet (0 : NCPoly F m) I = 0 := by
  ext r c; simp [cutMatSet]

/-- `cutMatSet` is additive in the polynomial. -/
theorem cutMatSet_add {F : Type*} [Semiring F] {m D : Nat}
    (g₁ g₂ : NCPoly F m) (I : Finset (Fin D)) :
    cutMatSet (g₁ + g₂) I = cutMatSet g₁ I + cutMatSet g₂ I := by
  ext r c; simp [cutMatSet]

/-- `cutMatSet` commutes with finite sums. -/
theorem cutMatSet_sum {F : Type*} [Semiring F] {m D : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → NCPoly F m) (I : Finset (Fin D)) :
    cutMatSet (∑ i ∈ s, g i) I = ∑ i ∈ s, cutMatSet (g i) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cutMatSet_add, ih]

private theorem matrix_rank_add_le {F : Type*} [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _))
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem matrix_rank_sum_le_card {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [Fintype β] {k : Nat} (M : Fin k → Matrix α β F)
    (hM : ∀ r, (M r).rank ≤ 1) : (∑ r : Fin k, M r).rank ≤ k := by
  induction k with
  | zero => simp [Matrix.rank_zero]
  | succ k' ih =>
      rw [Fin.sum_univ_succ]
      have h1 := matrix_rank_add_le (M 0) (∑ r : Fin k', M r.succ)
      have h2 := ih (fun r => M r.succ) (fun r => hM r.succ)
      have h0 := hM 0
      omega

private theorem cutMatSet_shuffle_xProd_rank_le_one {F : Type*} [Field F] {m D p i : Nat}
    (hpi : p + i ≤ D) (σ : Equiv.Perm (Fin D)) (g h : NCPoly F m)
    (hg : IsHomogNCPoly i g) (hh : IsHomogNCPoly (D - i) h) :
    let I := Finset.image (fun k : Fin i => σ ⟨p + k.val, by omega⟩) Finset.univ
    (cutMatSet (shufflePoly σ⁻¹ (xProd p g h)) I).rank ≤ 1 := by
  intro I
  have hinI : ∀ k : Fin i, σ ⟨p + k.val, by omega⟩ ∈ I := fun k =>
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have houtI : ∀ q : Fin (D - i),
      σ (if q.val < p then ⟨q.val, by omega⟩ else ⟨i + q.val, by omega⟩) ∉ I := by
    intro q hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨k, _, hkeq⟩
    have hinj := σ.injective hkeq
    split_ifs at hinj with hqp
    · have hk_val := congrArg Fin.val hinj; dsimp at hk_val; omega
    · have hk_val := congrArg Fin.val hinj; dsimp at hk_val; have := k.isLt; omega
  let rowVec : ({ j : Fin D // j ∈ I } → Fin m) → F := fun r =>
    ncCoeff (List.ofFn fun k : Fin i => r ⟨σ ⟨p + k.val, by omega⟩, hinI k⟩) g
  let colVec : ({ j : Fin D // j ∉ I } → Fin m) → F := fun c =>
    ncCoeff (List.ofFn fun q : Fin (D - i) =>
      c ⟨σ (if q.val < p then ⟨q.val, by omega⟩ else ⟨i + q.val, by omega⟩), houtI q⟩) h
  have hmat : cutMatSet (shufflePoly σ⁻¹ (xProd p g h)) I = Matrix.vecMulVec rowVec colVec := by
    ext r c
    rw [Matrix.vecMulVec_apply]
    dsimp only [cutMatSet, rowVec, colVec]
    rw [ncCoeff_shufflePoly, inv_inv, shuffleWord_ofFn]
    let rowW : List (Fin m) := List.ofFn fun k : Fin i => r ⟨σ ⟨p + k.val, by omega⟩, hinI k⟩
    let colW : List (Fin m) := List.ofFn fun q : Fin (D - i) =>
      c ⟨σ (if q.val < p then ⟨q.val, by omega⟩ else ⟨i + q.val, by omega⟩), houtI q⟩
    have htl : (colW.take p).length = p := by simp [colW]; omega
    have hul : rowW.length = i := List.length_ofFn
    have hword : List.ofFn (mergeWord I r c ∘ σ) = listInsertAt p rowW colW := by
      apply List.ext_getElem
      · simp [rowW, colW]; omega
      · intro idx h1 h2
        have hidx : idx < D := by simpa using h1
        simp only [List.getElem_ofFn, Function.comp_apply]
        simp only [listInsertAt] at h2 ⊢
        by_cases h1p : idx < p
        · have h1pi : idx < (colW.take p ++ rowW).length := by simp [htl]; omega
          rw [List.getElem_append_left h1pi, List.getElem_append_left (by rw [htl]; exact h1p),
            List.getElem_take]
          dsimp only [colW]; rw [List.getElem_ofFn]
          have hq : idx < D - i := by omega
          have hidx_eq : (⟨idx, hq⟩ : Fin (D - i)).val < p := h1p
          have hnin : σ ⟨idx, hidx⟩ ∉ I := by
            have := houtI ⟨idx, hq⟩
            simpa [hidx_eq] using this
          unfold mergeWord; rw [dite_eq_right hnin]
          congr 1; apply Subtype.ext; dsimp; congr 1; apply Fin.ext; simp [h1p]
        · by_cases h2p : idx < p + i
          · have h1pi : idx < (colW.take p ++ rowW).length := by simp [htl, hul]; exact h2p
            rw [List.getElem_append_left h1pi,
              List.getElem_append_right (by rw [htl]; exact Nat.le_of_not_lt h1p)]
            simp only [htl]
            dsimp only [rowW]; rw [List.getElem_ofFn]
            have hmem : σ ⟨idx, hidx⟩ ∈ I := by
              have hlt_k : idx - p < i := by omega
              have hfin : (⟨idx, hidx⟩ : Fin D) = ⟨p + (⟨idx - p, hlt_k⟩ : Fin i).val, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hfin]; exact hinI ⟨idx - p, hlt_k⟩
            unfold mergeWord; simp only [hmem, ↓reduceDIte]
            congr 1; apply Subtype.ext; dsimp; congr 1; apply Fin.ext; dsimp; omega
          · have hge : (colW.take p ++ rowW).length ≤ idx := by simp [htl, hul]; omega
            rw [List.getElem_append_right hge]
            simp only [List.length_append, htl, hul, List.getElem_drop]
            dsimp only [colW]; rw [List.getElem_ofFn]
            have hq : p + (idx - p - i) < D - i := by omega
            have hnot_q : ¬ ((⟨p + (idx - p - i), hq⟩ : Fin (D - i)).val < p) := by
              dsimp; omega
            have hidx_eq : (⟨i + (p + (idx - p - i)), by omega⟩ : Fin D) = ⟨idx, hidx⟩ :=
              Fin.ext (by dsimp; omega)
            have hnin : σ ⟨idx, hidx⟩ ∉ I := by
              have := houtI ⟨p + (idx - p - i), hq⟩
              simpa [hnot_q, hidx_eq] using this
            unfold mergeWord; rw [dite_eq_right hnin]
            have hq_ge : ¬ (p + (idx - (p + i)) < p) := by omega
            congr 1; apply Subtype.ext; dsimp; congr 1; apply Fin.ext
            simp only [Fin.val_mk, hq_ge, ↓reduceIte]; omega
    change List.ofFn (mergeWord I r c ∘ σ) = listInsertAt p rowW colW at hword
    rw [hword]
    exact ncCoeff_xProd_insertAt p (by omega) hg hh List.length_ofFn List.length_ofFn
  rw [hmat]
  exact Matrix.rank_vecMulVec_le rowVec colVec

/-- **Cut-matrix upper bound from `Lemma 2.8`:** any `UPT` circuit `C` of shape `T`,
preimage-width `w`, and valid parse tree computing `Δ_σ(g)` induces at any valid node `pos` a
position subset `I` of size `T.degAt pos` with `(cutMatSet g I).rank ≤ w`. -/
theorem cutMatSet_rank_le_of_isUPT {F : Type*} [Field F] {m : Nat}
    (C : UPTCircuit F m) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt)
    (σ : Equiv.Perm (Fin T.leafCount)) (g : NCPoly F m)
    (hev : C.evalPoly = shufflePoly σ g) (pos : TreePos) (hvp : T.ValidPos pos) :
    ∃ I : Finset (Fin T.leafCount),
      I.card = T.degAt pos ∧ (cutMatSet g I).rank ≤ w := by
  rcases lemma27_canonical_wlog C T w hUPT hout with ⟨C_can, typeOf, hT, hev_can⟩
  rcases lemma28_parse_tree_to_p_product hT pos hvp with ⟨k, hkw, g_r, h_r, hhom, heq⟩
  have hpi : T.leftLeaves pos + T.degAt pos ≤ T.leafCount :=
    T.leftLeaves_add_degAt_le pos hvp
  let I : Finset (Fin T.leafCount) :=
    Finset.image (fun j : Fin (T.degAt pos) => σ ⟨T.leftLeaves pos + j.val, by omega⟩) Finset.univ
  have hcard : I.card = T.degAt pos := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin _
    · intro a b hab
      have := congrArg Fin.val (σ.injective hab)
      dsimp at this; exact Fin.ext (by omega)
  have hg_eq : g = ∑ r : Fin k, shufflePoly σ⁻¹ (xProd (T.leftLeaves pos) (g_r r) (h_r r)) := by
    have h1 := congrArg (shufflePoly σ⁻¹) hev
    rw [shufflePoly_comp, mul_inv_cancel, shufflePoly_one] at h1
    rw [← h1, ← hev_can, heq, shufflePoly_sum]
  refine ⟨I, hcard, ?_⟩
  rw [hg_eq, cutMatSet_sum]
  refine le_trans (matrix_rank_sum_le_card _ fun r => ?_) hkw
  exact cutMatSet_shuffle_xProd_rank_le_one hpi σ (g_r r) (h_r r) (hhom r).1 (hhom r).2

/-! ## Section 3: Crossing Palindrome Edges and `Claim B.2` -/

/-- Left endpoint `ℓ + m` of the `m`-th palindrome edge in shift `ℓ`. -/
def leftEnd (d : Nat) (ℓ : Fin (2 * d + 1)) (m : Fin d) : Fin (4 * d) :=
  ⟨ℓ.val + m.val, by have := Nat.lt_succ_iff.mp ℓ.isLt; have := m.isLt; omega⟩

/-- Right endpoint `ℓ + 2 * d - 1 - m` of the `m`-th palindrome edge in shift `ℓ`. -/
def rightEnd (d : Nat) (ℓ : Fin (2 * d + 1)) (m : Fin d) : Fin (4 * d) :=
  ⟨ℓ.val + 2 * d - 1 - m.val, by have := Nat.lt_succ_iff.mp ℓ.isLt; have := m.isLt; omega⟩

/-- Dependency relation of `E_ℓ`: positions `j₁ < j₂` in `[ℓ, ℓ + 2 * d)` satisfy
`j₁ + j₂ + 1 = 2 * (d + ℓ)`. -/
def palEdgeGraph (d : Nat) (ℓ : Fin (2 * d + 1)) (j₁ j₂ : Fin (4 * d)) : Prop :=
  ℓ.val ≤ j₁.val ∧ j₁.val < j₂.val ∧ j₂.val < ℓ.val + 2 * d ∧
    j₁.val + j₂.val + 1 = 2 * (d + ℓ.val)

/-- `palEdgeGraph d ℓ j₁ j₂` holds iff `(j₁, j₂) = (leftEnd d ℓ m, rightEnd d ℓ m)` for some `m`. -/
theorem palEdgeGraph_iff_exists (d : Nat) (ℓ : Fin (2 * d + 1)) (j₁ j₂ : Fin (4 * d)) :
    palEdgeGraph d ℓ j₁ j₂ ↔ ∃ m : Fin d, j₁ = leftEnd d ℓ m ∧ j₂ = rightEnd d ℓ m := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hm_lt : j₁.val - ℓ.val < d := by omega
    refine ⟨⟨j₁.val - ℓ.val, hm_lt⟩, Fin.ext (by dsimp [leftEnd]; omega),
      Fin.ext (by dsimp [rightEnd]; omega)⟩
  · rintro ⟨m, rfl, rfl⟩
    have := m.isLt
    refine ⟨by dsimp [leftEnd]; omega, by dsimp [leftEnd, rightEnd]; omega,
      by dsimp [rightEnd]; omega, by dsimp [leftEnd, rightEnd]; omega⟩

/-- Edge `m` in shift `ℓ` crosses `(I, Iᶜ)` when one endpoint lies in `I` and the other in `Iᶜ`. -/
def crossesCut (d : Nat) (I : Finset (Fin (4 * d))) (ℓ : Fin (2 * d + 1)) (m : Fin d) : Prop :=
  (leftEnd d ℓ m ∈ I ∧ rightEnd d ℓ m ∉ I) ∨ (leftEnd d ℓ m ∉ I ∧ rightEnd d ℓ m ∈ I)

/-- Decidable instance for `crossesCut`. -/
instance (d : Nat) (I : Finset (Fin (4 * d))) (ℓ : Fin (2 * d + 1)) :
    DecidablePred (crossesCut d I ℓ) :=
  fun m => inferInstanceAs (Decidable ((leftEnd d ℓ m ∈ I ∧ rightEnd d ℓ m ∉ I) ∨
    (leftEnd d ℓ m ∉ I ∧ rightEnd d ℓ m ∈ I)))

/-- Finset of palindrome edges in shift `ℓ` crossing `(I, Iᶜ)`. -/
def crossSet (d : Nat) (I : Finset (Fin (4 * d))) (ℓ : Fin (2 * d + 1)) : Finset (Fin d) :=
  Finset.univ.filter (crossesCut d I ℓ)

private def activeCoordEdge (d : Nat) (ℓ : Fin (2 * d + 1)) (j : Fin (4 * d)) : Option (Fin d) :=
  if h1 : ℓ.val ≤ j.val ∧ j.val < ℓ.val + 2 * d then
    if h2 : j.val < ℓ.val + d then some ⟨j.val - ℓ.val, by omega⟩
    else some ⟨ℓ.val + 2 * d - 1 - j.val, by omega⟩
  else none

private theorem activeCoordEdge_leftEnd (d : Nat) (ℓ : Fin (2 * d + 1)) (m : Fin d) :
    activeCoordEdge d ℓ (leftEnd d ℓ m) = some m := by
  have hm := m.isLt
  have h1 : ℓ.val ≤ (leftEnd d ℓ m).val ∧ (leftEnd d ℓ m).val < ℓ.val + 2 * d := by
    dsimp [leftEnd]; omega
  have h2 : (leftEnd d ℓ m).val < ℓ.val + d := by dsimp [leftEnd]; omega
  unfold activeCoordEdge
  simp [h1, h2]
  apply Fin.ext; dsimp [leftEnd]; omega

private theorem activeCoordEdge_rightEnd (d : Nat) (ℓ : Fin (2 * d + 1)) (m : Fin d) :
    activeCoordEdge d ℓ (rightEnd d ℓ m) = some m := by
  have hm := m.isLt
  have h1 : ℓ.val ≤ (rightEnd d ℓ m).val ∧ (rightEnd d ℓ m).val < ℓ.val + 2 * d := by
    dsimp [rightEnd]; omega
  have h2 : ¬ ((rightEnd d ℓ m).val < ℓ.val + d) := by dsimp [rightEnd]; omega
  unfold activeCoordEdge
  simp [h1, h2]
  apply Fin.ext; dsimp [rightEnd]; omega

/-- **`Claim B.2` (`claim:cutGivesLB`):**
If `t = (crossSet d I ℓ).card` palindrome edges in shift `ℓ` cross `(I, Iᶜ)`, then
`n ^ t ≤ (cutMatSet (palMov F d n) I).rank` over any `[Field F]` (for `1 ≤ d`, `1 ≤ n`). -/
theorem claimB2_cut_rank_ge {F : Type*} [Field F] {d n : Nat} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (I : Finset (Fin (4 * d))) (ℓ : Fin (2 * d + 1)) :
    n ^ (crossSet d I ℓ).card ≤ (cutMatSet (palMov F d n) I).rank := by
  let S := crossSet d I ℓ
  let pick (vec : S → Fin n) (j : Fin (4 * d)) : Fin (n + 1) :=
    match activeCoordEdge d ℓ j with
    | none => Fin.last n
    | some m => if hm : m ∈ S then (vec ⟨m, hm⟩).castSucc else (⟨0, hn⟩ : Fin n).castSucc
  let rowSub (α : S → Fin n) : { j : Fin (4 * d) // j ∈ I } → Fin (n + 1) := fun j => pick α j.1
  let colSub (β : S → Fin n) : { j : Fin (4 * d) // j ∉ I } → Fin (n + 1) := fun j => pick β j.1
  have hsub : (cutMatSet (palMov F d n) I).submatrix rowSub colSub =
      (1 : Matrix (S → Fin n) (S → Fin n) F) := by
    ext α β
    simp only [Matrix.submatrix_apply, cutMatSet, Matrix.one_apply]
    let u := mergeWord I (rowSub α) (colSub β)
    have hu_out : ∀ j : Fin (4 * d), j.val < ℓ.val ∨ ℓ.val + 2 * d ≤ j.val →
        u j = Fin.last n := by
      intro j hj
      have hnone : activeCoordEdge d ℓ j = none := by
        unfold activeCoordEdge; rw [dite_eq_right (by omega)]
      dsimp only [u, mergeWord, rowSub, colSub, pick]
      split_ifs <;> simp [hnone]
    have hu_left : ∀ m : Fin d, u (leftEnd d ℓ m) =
        if hm : m ∈ S then (if leftEnd d ℓ m ∈ I then (α ⟨m, hm⟩).castSucc
          else (β ⟨m, hm⟩).castSucc)
        else (⟨0, hn⟩ : Fin n).castSucc := by
      intro m
      dsimp only [u, mergeWord, rowSub, colSub, pick]
      by_cases hI : leftEnd d ℓ m ∈ I <;>
        simp [hI, activeCoordEdge_leftEnd d ℓ m]
    have hu_right : ∀ m : Fin d, u (rightEnd d ℓ m) =
        if hm : m ∈ S then (if rightEnd d ℓ m ∈ I then (α ⟨m, hm⟩).castSucc
          else (β ⟨m, hm⟩).castSucc)
        else (⟨0, hn⟩ : Fin n).castSucc := by
      intro m
      dsimp only [u, mergeWord, rowSub, colSub, pick]
      by_cases hI : rightEnd d ℓ m ∈ I <;>
        simp [hI, activeCoordEdge_rightEnd d ℓ m]
    have hlt_n : ∀ m : Fin d, (u (leftEnd d ℓ m)).val < n := fun m => by
      rw [hu_left m]
      split_ifs
      · simp only [Fin.val_castSucc]; exact Fin.isLt _
      · simp only [Fin.val_castSucc]; exact Fin.isLt _
      · simp only [Fin.val_castSucc]; exact hn
    rw [ncCoeff_palMov_of_pos hd]
    by_cases heq : α = β
    · subst heq
      simp only [↓reduceIte]
      let w0 : Fin d → Fin n := fun m => if hm : m ∈ S then α ⟨m, hm⟩ else ⟨0, hn⟩
      have hmatch : palMovWord d n ℓ w0 = List.ofFn u := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
          have hk : k < 4 * d := by simpa using hk1
          rw [List.getElem_ofFn, palMovWord_getElem d n ℓ w0 ⟨k, hk⟩]
          by_cases h1 : k < ℓ.val
          · simp only [h1, ↓reduceDIte]; exact (hu_out ⟨k, hk⟩ (Or.inl h1)).symm
          · by_cases h2 : k < ℓ.val + d
            · simp only [h1, h2, ↓reduceDIte]
              let m : Fin d := ⟨k - ℓ.val, by omega⟩
              have hleft_eq : leftEnd d ℓ m = ⟨k, hk⟩ := Fin.ext (by dsimp [leftEnd, m]; omega)
              trans u (leftEnd d ℓ m)
              · rw [hu_left m]; dsimp only [w0, m]; split_ifs <;> rfl
              · exact congrArg u hleft_eq
            · by_cases h3 : k < ℓ.val + 2 * d
              · simp only [h1, h2, h3, ↓reduceDIte]
                let m : Fin d := ⟨2 * d + ℓ.val - 1 - k, by omega⟩
                have hright_eq : rightEnd d ℓ m = ⟨k, hk⟩ :=
                  Fin.ext (by dsimp [rightEnd, m]; omega)
                trans u (rightEnd d ℓ m)
                · rw [hu_right m]; dsimp only [w0, m]; split_ifs <;> rfl
                · exact congrArg u hright_eq
              · simp only [h1, h2, h3, ↓reduceDIte]
                exact (hu_out ⟨k, hk⟩ (Or.inr (show ℓ.val + 2 * d ≤ k by omega))).symm
      dsimp only [u] at hmatch
      have hex' : ∃ ℓ : Fin (2 * d + 1), ∃ w : Fin d → Fin n,
          palMovWord d n ℓ w = List.ofFn (mergeWord I (rowSub α) (colSub α)) := ⟨ℓ, w0, hmatch⟩
      simp only [hex', ↓reduceIte]
    · rw [ite_eq_right heq, ite_eq_right]
      rintro ⟨ℓ', w', hword⟩
      change palMovWord d n ℓ' w' = List.ofFn u at hword
      have hℓ_eq : ℓ' = ℓ := by
        by_contra hne
        have hlt_or : ℓ'.val < ℓ.val ∨ ℓ.val < ℓ'.val :=
          lt_or_gt_of_ne (fun hv => hne (Fin.ext hv))
        rcases hlt_or with hlt | hgt
        · have hpos : ℓ'.val < 4 * d := by have := Nat.lt_succ_iff.mp ℓ'.isLt; omega
          have hget := congrArg (fun l : List (Fin (n + 1)) => l[ℓ'.val]?) hword
          rw [List.getElem?_eq_getElem (by simp [hpos]),
            List.getElem?_eq_getElem (by simp [hpos])] at hget
          rw [palMovWord_getElem d n ℓ' w' ⟨ℓ'.val, hpos⟩, List.getElem_ofFn,
            hu_out ⟨ℓ'.val, hpos⟩ (Or.inl hlt), Option.some.injEq] at hget
          have hnot : ¬ (ℓ'.val < ℓ'.val) := Nat.lt_irrefl _
          have hlt_d : ℓ'.val < ℓ'.val + d := by omega
          simp only [hnot, ↓reduceDIte, hlt_d] at hget
          have hval := congrArg Fin.val hget
          simp only [Fin.val_castSucc, Fin.val_last] at hval
          exact absurd hval (Fin.isLt _).ne
        · have hpos : ℓ.val < 4 * d := by have := Nat.lt_succ_iff.mp ℓ.isLt; omega
          have hget := congrArg (fun l : List (Fin (n + 1)) => l[ℓ.val]?) hword
          rw [List.getElem?_eq_getElem (by simp [hpos]),
            List.getElem?_eq_getElem (by simp [hpos])] at hget
          rw [palMovWord_getElem d n ℓ' w' ⟨ℓ.val, hpos⟩, List.getElem_ofFn,
            Option.some.injEq] at hget
          simp only [hgt, ↓reduceDIte] at hget
          have hleft_eq : leftEnd d ℓ ⟨0, hd⟩ = ⟨ℓ.val, hpos⟩ := Fin.ext rfl
          have hval := congrArg Fin.val hget
          rw [Fin.val_last, ← hleft_eq] at hval
          exact absurd hval.symm (hlt_n ⟨0, hd⟩).ne
      rw [hℓ_eq] at hword
      apply heq; funext ⟨m, hm⟩
      have hcross : crossesCut d I ℓ m := (Finset.mem_filter.mp hm).2
      have hpos1 : (leftEnd d ℓ m).val < 4 * d := (leftEnd d ℓ m).isLt
      have hpos2 : (rightEnd d ℓ m).val < 4 * d := (rightEnd d ℓ m).isLt
      have hget1 := congrArg (fun l : List (Fin (n + 1)) => l[(leftEnd d ℓ m).val]?) hword
      have hget2 := congrArg (fun l : List (Fin (n + 1)) => l[(rightEnd d ℓ m).val]?) hword
      rw [List.getElem?_eq_getElem (by simp [hpos1]),
        List.getElem?_eq_getElem (by simp [hpos1])] at hget1
      rw [List.getElem?_eq_getElem (by simp [hpos2]),
        List.getElem?_eq_getElem (by simp [hpos2])] at hget2
      rw [palMovWord_getElem d n ℓ w' (leftEnd d ℓ m), List.getElem_ofFn,
        Option.some.injEq] at hget1
      rw [palMovWord_getElem d n ℓ w' (rightEnd d ℓ m), List.getElem_ofFn,
        Option.some.injEq] at hget2
      have h1a : ¬ ((leftEnd d ℓ m).val < ℓ.val) := by dsimp [leftEnd]; omega
      have h1b : (leftEnd d ℓ m).val < ℓ.val + d := by
        dsimp [leftEnd]; exact Nat.add_lt_add_left m.isLt _
      have h2a : ¬ ((rightEnd d ℓ m).val < ℓ.val) := by
        dsimp [rightEnd]; have := m.isLt; omega
      have h2b : ¬ ((rightEnd d ℓ m).val < ℓ.val + d) := by
        dsimp [rightEnd]; have := m.isLt; omega
      have h2c : (rightEnd d ℓ m).val < ℓ.val + 2 * d := by
        dsimp [rightEnd]; have := m.isLt; omega
      simp only [h1a, h1b, ↓reduceDIte] at hget1
      simp only [h2a, h2b, h2c, ↓reduceDIte] at hget2
      have hm1 : (⟨(leftEnd d ℓ m).val - ℓ.val, by omega⟩ : Fin d) = m :=
        Fin.ext (by dsimp [leftEnd]; omega)
      have hm2 : (⟨2 * d + ℓ.val - 1 - (rightEnd d ℓ m).val, by omega⟩ : Fin d) = m :=
        Fin.ext (by dsimp [rightEnd]; have := m.isLt; omega)
      rw [hm1] at hget1; rw [hm2] at hget2
      have heq_u : u (leftEnd d ℓ m) = u (rightEnd d ℓ m) := hget1.symm.trans hget2
      rw [hu_left m, hu_right m] at heq_u
      simp only [hm, ↓reduceDIte] at heq_u
      rcases hcross with ⟨hlin, hrout⟩ | ⟨hlout, hrin⟩
      · simp only [hlin, hrout, ↓reduceIte] at heq_u
        exact Fin.castSucc_inj.mp heq_u
      · simp only [hlout, hrin, ↓reduceIte] at heq_u
        exact (Fin.castSucc_inj.mp heq_u).symm
  have hrk_sub : ((cutMatSet (palMov F d n) I).submatrix rowSub colSub).rank ≤
      (cutMatSet (palMov F d n) I).rank :=
    Matrix.rank_submatrix_le _ rowSub colSub
  rw [hsub, Matrix.rank_one, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hrk_sub
  exact hrk_sub

/-! ## Section 4: Repaired Six-Bucket Cut Pigeonhole (`Claim B.3`) -/

private def revFin (d : Nat) : Equiv.Perm (Fin (4 * d)) where
  toFun j := ⟨4 * d - 1 - j.val, by omega⟩
  invFun j := ⟨4 * d - 1 - j.val, by omega⟩
  left_inv j := Fin.ext (by dsimp; have := j.isLt; omega)
  right_inv j := Fin.ext (by dsimp; have := j.isLt; omega)

private def revShift (d : Nat) : Equiv.Perm (Fin (2 * d + 1)) where
  toFun ℓ := ⟨2 * d - ℓ.val, by omega⟩
  invFun ℓ := ⟨2 * d - ℓ.val, by omega⟩
  left_inv ℓ := Fin.ext (by dsimp; have := Nat.lt_succ_iff.mp ℓ.isLt; omega)
  right_inv ℓ := Fin.ext (by dsimp; have := Nat.lt_succ_iff.mp ℓ.isLt; omega)

private theorem crossSet_image_revFin (d : Nat) (I : Finset (Fin (4 * d)))
    (ℓ : Fin (2 * d + 1)) :
    crossSet d (I.image (revFin d)) (revShift d ℓ) = crossSet d I ℓ := by
  ext m
  have hℓ : ℓ.val ≤ 2 * d := Nat.lt_succ_iff.mp ℓ.isLt
  have hm := m.isLt
  have hL : leftEnd d (revShift d ℓ) m = revFin d (rightEnd d ℓ m) := by
    apply Fin.ext; dsimp [leftEnd, rightEnd, revShift, revFin]; omega
  have hR : rightEnd d (revShift d ℓ) m = revFin d (leftEnd d ℓ m) := by
    apply Fin.ext; dsimp [leftEnd, rightEnd, revShift, revFin]; omega
  have hmem : ∀ x : Fin (4 * d), revFin d x ∈ I.image (revFin d) ↔ x ∈ I := fun x => by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨y, hy, heq⟩ => (revFin d).injective heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and, crossesCut,
    hL, hR, hmem]
  tauto

private def bucketS1 (d k : Nat) : Finset (Fin (4 * d)) :=
  Finset.univ.filter fun j : Fin (4 * d) => j.val < k

private def bucketM1 (d k : Nat) : Finset (Fin (4 * d)) :=
  Finset.univ.filter fun j : Fin (4 * d) => k ≤ j.val ∧ j.val < 2 * d - k

private def bucketT1 (d k : Nat) : Finset (Fin (4 * d)) :=
  Finset.univ.filter fun j : Fin (4 * d) => 2 * d - k ≤ j.val ∧ j.val < 2 * d

private theorem half_filter_card_eq {d k : Nat} (I : Finset (Fin (4 * d))) (hk : 3 * k ≤ d) :
    (I.filter (fun j : Fin (4 * d) => j.val < 2 * d)).card =
      (I ∩ bucketS1 d k).card + (I ∩ bucketM1 d k).card + (I ∩ bucketT1 d k).card := by
  have hd1 : Disjoint (I ∩ bucketS1 d k) (I ∩ bucketM1 d k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_inter, bucketS1, bucketM1, Finset.mem_filter] at hx1 hx2; omega
  have hd2 : Disjoint ((I ∩ bucketS1 d k) ∪ (I ∩ bucketM1 d k)) (I ∩ bucketT1 d k) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_inter, bucketS1, bucketM1, bucketT1,
      Finset.mem_filter] at hx1 hx2
    rcases hx1 with h1 | h2 <;> omega
  have hsub : (I ∩ bucketS1 d k) ∪ (I ∩ bucketM1 d k) ∪ (I ∩ bucketT1 d k) =
      I.filter (fun j : Fin (4 * d) => j.val < 2 * d) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, bucketS1, bucketM1, bucketT1,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxI : x ∈ I <;> (simp [hxI]; try omega)
  rw [← hsub, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

private theorem six_bucket_pigeonhole {d : Nat} (I : Finset (Fin (4 * d)))
    (_hk_pos : 1 ≤ I.card) (h3k : 3 * I.card ≤ d) :
    let k := I.card
    let I' := I.image (revFin d)
    (10 * (I ∩ bucketT1 d k).card ≥ k ∨ 5 * (I ∩ bucketS1 d k).card ≥ k ∨
      5 * (I ∩ bucketM1 d k).card ≥ k) ∨
    (10 * (I' ∩ bucketT1 d k).card ≥ k ∨ 5 * (I' ∩ bucketS1 d k).card ≥ k ∨
      5 * (I' ∩ bucketM1 d k).card ≥ k) := by
  intro k I'
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨⟨hT1, hS1, hM1⟩, ⟨hT2, hS2, hM2⟩⟩
  have h3k' : 3 * k ≤ d := h3k
  have hleft_card := half_filter_card_eq I (k := k) h3k'
  have hright_card := half_filter_card_eq I' (k := k) h3k'
  have hrev_compl : (I'.filter (fun j : Fin (4 * d) => j.val < 2 * d)).card =
      (I.filter (fun j : Fin (4 * d) => 2 * d ≤ j.val)).card := by
    apply Finset.card_bij (fun x _ => revFin d x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_image, I'] at hx ⊢
      rcases hx with ⟨⟨y, hy, rfl⟩, hlt⟩
      have hinvol : revFin d (revFin d y) = y := (revFin d).left_inv y
      refine ⟨?_, ?_⟩
      · rw [hinvol]; exact hy
      · dsimp [revFin] at hlt ⊢; have := y.isLt; omega
    · intro a _ b _ hab; exact (revFin d).injective hab
    · intro y hy
      simp only [Finset.mem_filter] at hy
      have hinvol : revFin d (revFin d y) = y := (revFin d).left_inv y
      refine ⟨revFin d y, ?_, hinvol⟩
      simp only [Finset.mem_filter, Finset.mem_image, I']
      exact ⟨⟨y, hy.1, rfl⟩, by dsimp [revFin]; have := y.isLt; omega⟩
  have hsum_I : (I.filter (fun j : Fin (4 * d) => j.val < 2 * d)).card +
      (I.filter (fun j : Fin (4 * d) => 2 * d ≤ j.val)).card = k := by
    have h := Finset.card_filter_add_card_filter_not (s := I)
      (p := fun j : Fin (4 * d) => j.val < 2 * d)
    have hnot : I.filter (fun j : Fin (4 * d) => ¬ (j.val < 2 * d)) =
        I.filter (fun j : Fin (4 * d) => 2 * d ≤ j.val) := by
      ext x
      by_cases hxI : x ∈ I <;> simp [hxI]
    rw [hnot] at h; exact h
  rw [hleft_card, ← hrev_compl, hright_card] at hsum_I
  omega

private theorem interval_even_odd_card {d a b : Nat} (hab : a ≤ b) (hb : b ≤ 4 * d) :
    let S := Finset.univ.filter fun j : Fin (4 * d) => a ≤ j.val ∧ j.val < b
    (b - a) / 2 ≤ (S.filter fun j => j.val % 2 = 0).card ∧
    (b - a) / 2 ≤ (S.filter fun j => j.val % 2 = 1).card := by
  intro S
  refine ⟨?_, ?_⟩
  · let f : Fin ((b - a) / 2) → Fin (4 * d) := fun i =>
      have hi := i.isLt
      if h : (a + 2 * i.val) % 2 = 0 then ⟨a + 2 * i.val, by omega⟩
      else ⟨a + 2 * i.val + 1, by omega⟩
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 := i₁.isLt; have h2 := i₂.isLt
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
    rw [← Finset.card_fin ((b - a) / 2)]
    refine Finset.card_le_card_of_injOn f ?_ (fun i₁ _ i₂ _ h => hinj h)
    intro i _
    have hi := i.isLt
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
    dsimp only [f]
    split_ifs with hp
    · dsimp only; exact ⟨⟨by omega, by omega⟩, hp⟩
    · dsimp only; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · let f : Fin ((b - a) / 2) → Fin (4 * d) := fun i =>
      have hi := i.isLt
      if h : (a + 2 * i.val) % 2 = 1 then ⟨a + 2 * i.val, by omega⟩
      else ⟨a + 2 * i.val + 1, by omega⟩
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 := i₁.isLt; have h2 := i₂.isLt
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
    rw [← Finset.card_fin ((b - a) / 2)]
    refine Finset.card_le_card_of_injOn f ?_ (fun i₁ _ i₂ _ h => hinj h)
    intro i _
    have hi := i.isLt
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
    dsimp only [f]
    split_ifs with hp
    · dsimp only; exact ⟨⟨by omega, by omega⟩, hp⟩
    · dsimp only; exact ⟨⟨by omega, by omega⟩, by omega⟩

private theorem opp_pairs_lower_bound {d : Nat} (A B : Finset (Fin (4 * d))) (M : Nat)
    (hB0 : M ≤ (B.filter fun j => j.val % 2 = 0).card)
    (hB1 : M ≤ (B.filter fun j => j.val % 2 = 1).card) :
    A.card * M ≤ ((A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card := by
  let A0 := A.filter fun j => j.val % 2 = 0
  let A1 := A.filter fun j => j.val % 2 = 1
  let B0 := B.filter fun j => j.val % 2 = 0
  let B1 := B.filter fun j => j.val % 2 = 1
  have hdisj : Disjoint (A0 ×ˢ B1) (A1 ×ˢ B0) := by
    rw [Finset.disjoint_left]; intro ab h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, A0, A1, B0, B1] at h1 h2
    omega
  have hsub : (A0 ×ˢ B1) ∪ (A1 ×ˢ B0) ⊆
      (A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1 := by
    intro ab hab
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, A0, A1, B0, B1] at hab ⊢
    rcases hab with ⟨⟨ha, ha0⟩, ⟨hb, hb1⟩⟩ | ⟨⟨ha, ha1⟩, ⟨hb, hb0⟩⟩
    · exact ⟨⟨ha, hb⟩, by omega⟩
    · exact ⟨⟨ha, hb⟩, by omega⟩
  have hA : A0.card + A1.card = A.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun j => j.val % 2 = 0)
    have hA1 : A1 = A.filter (fun j => ¬ (j.val % 2 = 0)) := by
      ext x; simp only [A1, Finset.mem_filter]; constructor <;> rintro ⟨hx, hp⟩ <;>
        exact ⟨hx, by omega⟩
    rw [← hA1] at h; exact h
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product] at hle
  calc A.card * M = (A0.card + A1.card) * M := by rw [hA]
    _ = A0.card * M + A1.card * M := Nat.add_mul _ _ _
    _ ≤ A0.card * B1.card + A1.card * B0.card :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hB1) (Nat.mul_le_mul_left _ hB0)
    _ ≤ _ := hle

private theorem exists_shift_of_opp_pairs {d : Nat} (hd : 1 ≤ d)
    (I A B : Finset (Fin (4 * d)))
    (hcut : (∀ a ∈ A, a ∈ I) ∧ (∀ b ∈ B, b ∉ I) ∨
      (∀ a ∈ A, a ∉ I) ∧ (∀ b ∈ B, b ∈ I))
    (hgeo : ∀ a ∈ A, ∀ b ∈ B,
      a.val < b.val ∧ 2 * d ≤ a.val + b.val + 1 ∧
      a.val + b.val + 1 ≤ 4 * d - 1 ∧ b.val - a.val < 2 * d) :
    ∃ ℓ : Fin (2 * d + 1),
      ((A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card ≤
        d * (crossSet d I ℓ).card := by
  let opp := (A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1
  let shifts : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun ℓ => ℓ.val < d
  let target : Finset ((ℓ : Fin (2 * d + 1)) × Fin d) :=
    shifts.sigma (fun ℓ => crossSet d I ℓ)
  let toEdge (ab : Fin (4 * d) × Fin (4 * d)) : (ℓ : Fin (2 * d + 1)) × Fin d :=
    let ℓval := min ((ab.1.val + ab.2.val + 1) / 2 - d) (2 * d)
    ⟨⟨ℓval, by omega⟩, ⟨min (ab.1.val - ℓval) (d - 1), by omega⟩⟩
  have htoEdge : ∀ ab ∈ opp,
      (toEdge ab).1.val = (ab.1.val + ab.2.val + 1) / 2 - d ∧
      leftEnd d (toEdge ab).1 (toEdge ab).2 = ab.1 ∧
      rightEnd d (toEdge ab).1 (toEdge ab).2 = ab.2 ∧
      (toEdge ab).1.val < d := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, opp] at hab
    rcases hab with ⟨⟨ha, hb⟩, hodd⟩
    rcases hgeo ab.1 ha ab.2 hb with ⟨hab_lt, hsum_lo, hsum_hi, hdiff⟩
    have h2_sum : 2 * ((ab.1.val + ab.2.val + 1) / 2) = ab.1.val + ab.2.val + 1 := by omega
    have hℓ_lt : (ab.1.val + ab.2.val + 1) / 2 - d < d := by omega
    have hℓ_le_a : (ab.1.val + ab.2.val + 1) / 2 - d ≤ ab.1.val := by omega
    have hm_lt : ab.1.val - ((ab.1.val + ab.2.val + 1) / 2 - d) < d := by omega
    have hmin1 : min ((ab.1.val + ab.2.val + 1) / 2 - d) (2 * d) =
        (ab.1.val + ab.2.val + 1) / 2 - d := by omega
    have hmin2 : min (ab.1.val - ((ab.1.val + ab.2.val + 1) / 2 - d)) (d - 1) =
        ab.1.val - ((ab.1.val + ab.2.val + 1) / 2 - d) := by omega
    refine ⟨by dsimp [toEdge]; omega, Fin.ext (by dsimp [leftEnd, toEdge]; omega),
      Fin.ext (by dsimp [rightEnd, toEdge]; omega), by dsimp [toEdge]; omega⟩
  have hle : opp.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn toEdge
    · intro ab hab
      rcases htoEdge ab (Finset.mem_coe.mp hab) with ⟨_, hL, hR, hℓ_lt⟩
      have hab' := Finset.mem_coe.mp hab
      simp only [Finset.mem_filter, Finset.mem_product, opp] at hab'
      rcases hab' with ⟨⟨ha, hb⟩, _⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, target, shifts, crossSet, crossesCut, hL, hR]
      refine ⟨hℓ_lt, ?_⟩
      rcases hcut with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · left; exact ⟨hA ab.1 ha, hB ab.2 hb⟩
      · right; exact ⟨hA ab.1 ha, hB ab.2 hb⟩
    · intro ab1 hab1 ab2 hab2 heq
      rcases htoEdge ab1 (Finset.mem_coe.mp hab1) with ⟨_, hL1, hR1, _⟩
      rcases htoEdge ab2 (Finset.mem_coe.mp hab2) with ⟨_, hL2, hR2, _⟩
      have hL_eq : leftEnd d (toEdge ab1).1 (toEdge ab1).2 =
          leftEnd d (toEdge ab2).1 (toEdge ab2).2 := by rw [heq]
      have hR_eq : rightEnd d (toEdge ab1).1 (toEdge ab1).2 =
          rightEnd d (toEdge ab2).1 (toEdge ab2).2 := by rw [heq]
      rw [hL1, hL2] at hL_eq; rw [hR1, hR2] at hR_eq
      exact Prod.ext hL_eq hR_eq
  have htarget : target.card = ∑ ℓ ∈ shifts, (crossSet d I ℓ).card := by
    dsimp only [target]; exact Finset.card_sigma _ _
  have hshifts_card : shifts.card = d := by
    have hbij : shifts = Finset.image (fun j : Fin d => (⟨j.val, by omega⟩ : Fin (2 * d + 1)))
        Finset.univ := by
      ext ℓ
      simp only [shifts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨ℓ.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective]
    · exact Finset.card_fin d
    · intro a b hab; exact Fin.ext (by simpa using hab)
  by_contra hnone
  push Not at hnone
  have hsum : ∑ ℓ ∈ shifts, (crossSet d I ℓ).card < opp.card := by
    have hlt_all : ∀ ℓ ∈ shifts, d * (crossSet d I ℓ).card < opp.card := fun ℓ _ => hnone ℓ
    have hmul : d * ∑ ℓ ∈ shifts, (crossSet d I ℓ).card < d * opp.card := by
      rw [Finset.mul_sum]
      have hnonempty : shifts.Nonempty := ⟨⟨0, by omega⟩, by simp [shifts]; omega⟩
      calc ∑ ℓ ∈ shifts, d * (crossSet d I ℓ).card
          < ∑ _ ∈ shifts, opp.card := Finset.sum_lt_sum_of_nonempty hnonempty hlt_all
        _ = d * opp.card := by rw [Finset.sum_const, smul_eq_mul, hshifts_card]
    exact Nat.lt_of_mul_lt_mul_left hmul
  omega

private theorem claimB3_one_side {d : Nat} (hd : 24 ≤ d) (I : Finset (Fin (4 * d)))
    (hk_lo : d ≤ 6 * I.card) (hk_hi : 3 * I.card ≤ d)
    (hside : 10 * (I ∩ bucketT1 d I.card).card ≥ I.card ∨
      5 * (I ∩ bucketS1 d I.card).card ≥ I.card ∨
      5 * (I ∩ bucketM1 d I.card).card ≥ I.card) :
    ∃ ℓ : Fin (2 * d + 1), d ≤ 600 * (crossSet d I ℓ).card := by
  let k := I.card
  have hk_ge4 : 4 ≤ k := by omega
  by_cases hT1 : 10 * (I ∩ bucketT1 d k).card ≥ k
  · let A := bucketM1 d k \ I
    let B := I ∩ bucketT1 d k
    have hM1_inter : (I ∩ bucketM1 d k).card ≤ k :=
      Finset.card_le_card Finset.inter_subset_left
    have hM1_eo := interval_even_odd_card (d := d) (a := k) (b := 2 * d - k)
      (by omega) (by omega)
    have hM1_eq : (Finset.univ.filter fun j : Fin (4 * d) => k ≤ j.val ∧ j.val < 2 * d - k) =
        bucketM1 d k := rfl
    rw [hM1_eq] at hM1_eo
    have hA_even : d - 2 * k ≤ (A.filter fun j => j.val % 2 = 0).card := by
      have h1 : (bucketM1 d k).filter (fun j => j.val % 2 = 0) ⊆
          (A.filter fun j => j.val % 2 = 0) ∪ (I ∩ bucketM1 d k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
          A] at hj ⊢
        by_cases hjI : j ∈ I
        · right; exact ⟨hjI, hj.1⟩
        · left; exact ⟨⟨hj.1, hjI⟩, hj.2⟩
      have hle2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hlen : (2 * d - k - k) / 2 = d - k := by omega
      rw [hlen] at hM1_eo
      omega
    have hA_odd : d - 2 * k ≤ (A.filter fun j => j.val % 2 = 1).card := by
      have h1 : (bucketM1 d k).filter (fun j => j.val % 2 = 1) ⊆
          (A.filter fun j => j.val % 2 = 1) ∪ (I ∩ bucketM1 d k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
          A] at hj ⊢
        by_cases hjI : j ∈ I
        · right; exact ⟨hjI, hj.1⟩
        · left; exact ⟨⟨hj.1, hjI⟩, hj.2⟩
      have hle2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hlen : (2 * d - k - k) / 2 = d - k := by omega
      rw [hlen] at hM1_eo
      omega
    have hopp_lo : B.card * (d - 2 * k) ≤
        ((B ×ˢ A).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card :=
      opp_pairs_lower_bound B A (d - 2 * k) hA_even hA_odd
    have hswap : ((B ×ˢ A).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card =
        ((A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card := by
      apply Finset.card_bij (fun ab _ => (ab.2, ab.1))
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨hab.1.2, hab.1.1⟩, by omega⟩
      · intro x _ y _ hxy
        exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        refine ⟨(ab.2, ab.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hab.1.2, hab.1.1⟩, by omega⟩
    have hcut : (∀ a ∈ A, a ∉ I) ∧ (∀ b ∈ B, b ∈ I) :=
      ⟨fun a ha => (Finset.mem_sdiff.mp ha).2, fun b hb => (Finset.mem_inter.mp hb).1⟩
    have hgeo : ∀ a ∈ A, ∀ b ∈ B,
        a.val < b.val ∧ 2 * d ≤ a.val + b.val + 1 ∧
        a.val + b.val + 1 ≤ 4 * d - 1 ∧ b.val - a.val < 2 * d := by
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
      omega
    rcases exists_shift_of_opp_pairs (by omega) I A B (Or.inr hcut) hgeo with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have hd_pos : 0 < d := by omega
    have h_mul : d * d ≤ (60 * B.card) * (3 * (d - 2 * k)) := by
      have hk_lo' : d ≤ 6 * k := hk_lo
      have hB60 : d ≤ 60 * B.card := by dsimp only [B]; omega
      have h3d : d ≤ 3 * (d - 2 * k) := by omega
      exact Nat.mul_le_mul hB60 h3d
    have h_step : (60 * B.card) * (3 * (d - 2 * k)) ≤ 180 * (d * (crossSet d I ℓ).card) := by
      calc (60 * B.card) * (3 * (d - 2 * k))
          = 180 * (B.card * (d - 2 * k)) := by ring
        _ ≤ 180 * ((A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card :=
            Nat.mul_le_mul_left 180 (by rw [← hswap]; exact hopp_lo)
        _ ≤ 180 * (d * (crossSet d I ℓ).card) := Nat.mul_le_mul_left 180 hℓ
    have h600 : d * d ≤ d * (600 * (crossSet d I ℓ).card) := by
      calc d * d ≤ 180 * (d * (crossSet d I ℓ).card) := le_trans h_mul h_step
        _ = d * (180 * (crossSet d I ℓ).card) := by ring
        _ ≤ d * (600 * (crossSet d I ℓ).card) :=
            Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_of_mul_le_mul_left h600 hd_pos
  · rcases hside with hT1' | hS1 | hM1
    · exact absurd hT1' hT1
    · let badS := (I ∩ bucketT1 d k).image (fun b : Fin (4 * d) =>
        (⟨2 * d - 1 - b.val, by omega⟩ : Fin (4 * d)))
      have hbad_card : badS.card ≤ (I ∩ bucketT1 d k).card := Finset.card_image_le
      have hsub_cross : (I ∩ bucketS1 d k) \ badS ⊆
          (crossSet d I 0).image (fun m : Fin d => leftEnd d 0 m) := by
        intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_inter, bucketS1, Finset.mem_filter] at ha
        rcases ha with ⟨⟨haI, _, ha_lt⟩, ha_nbad⟩
        have hm_lt : a.val < d := by omega
        let m : Fin d := ⟨a.val, hm_lt⟩
        have hL : leftEnd d 0 m = a := Fin.ext (by dsimp [leftEnd, m]; simp)
        have hR_out : rightEnd d 0 m ∉ I := by
          intro hR_in
          apply ha_nbad
          simp only [badS, Finset.mem_image]
          refine ⟨rightEnd d 0 m, Finset.mem_inter.mpr ⟨hR_in, ?_⟩, ?_⟩
          · simp only [bucketT1, Finset.mem_filter, Finset.mem_univ, true_and, rightEnd,
              Fin.val_zero, Nat.zero_add]
            dsimp [m]; omega
          · apply Fin.ext; dsimp [rightEnd, m]; omega
        rw [Finset.mem_image]
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, Or.inl ⟨hL ▸ haI, hR_out⟩⟩, hL⟩
      have hcard_cross : ((I ∩ bucketS1 d k) \ badS).card ≤ (crossSet d I 0).card :=
        le_trans (Finset.card_le_card hsub_cross) Finset.card_image_le
      have hc1 : (I ∩ bucketS1 d k).card ≤ ((I ∩ bucketS1 d k) \ badS).card + badS.card := by
        calc (I ∩ bucketS1 d k).card
            ≤ ((I ∩ bucketS1 d k) \ badS ∪ badS).card := Finset.card_le_card fun x hx =>
                if hx' : x ∈ badS then Finset.mem_union_right _ hx'
                else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
          _ ≤ ((I ∩ bucketS1 d k) \ badS).card + badS.card := Finset.card_union_le _ _
      have hS1' : k ≤ 5 * (I ∩ bucketS1 d k).card := hS1
      have hk_lo' : d ≤ 6 * k := hk_lo
      exact ⟨0, by omega⟩
    · let B := bucketT1 d k \ I
      let A := I ∩ bucketM1 d k
      have hT1_eo := interval_even_odd_card (d := d) (a := 2 * d - k) (b := 2 * d)
        (by omega) (by omega)
      have hT1_eq : (Finset.univ.filter fun j : Fin (4 * d) =>
          2 * d - k ≤ j.val ∧ j.val < 2 * d) = bucketT1 d k := rfl
      rw [hT1_eq] at hT1_eo
      have hB_even : 3 * k ≤ 10 * (B.filter fun j => j.val % 2 = 0).card := by
        have h1 : (bucketT1 d k).filter (fun j => j.val % 2 = 0) ⊆
            (B.filter fun j => j.val % 2 = 0) ∪ (I ∩ bucketT1 d k) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
            B] at hj ⊢
          by_cases hjI : j ∈ I
          · right; exact ⟨hjI, hj.1⟩
          · left; exact ⟨⟨hj.1, hjI⟩, hj.2⟩
        have hle := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
        have hlen : (2 * d - (2 * d - k)) / 2 = k / 2 := by omega
        rw [hlen] at hT1_eo
        omega
      have hB_odd : 3 * k ≤ 10 * (B.filter fun j => j.val % 2 = 1).card := by
        have h1 : (bucketT1 d k).filter (fun j => j.val % 2 = 1) ⊆
            (B.filter fun j => j.val % 2 = 1) ∪ (I ∩ bucketT1 d k) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
            B] at hj ⊢
          by_cases hjI : j ∈ I
          · right; exact ⟨hjI, hj.1⟩
          · left; exact ⟨⟨hj.1, hjI⟩, hj.2⟩
        have hle := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
        have hlen : (2 * d - (2 * d - k)) / 2 = k / 2 := by omega
        rw [hlen] at hT1_eo
        omega
      let M0 := min (B.filter fun j => j.val % 2 = 0).card (B.filter fun j => j.val % 2 = 1).card
      have hopp_lo := opp_pairs_lower_bound A B M0 (min_le_left _ _) (min_le_right _ _)
      have h10M0 : 3 * k ≤ 10 * M0 := by dsimp only [M0]; omega
      have hcut : (∀ a ∈ A, a ∈ I) ∧ (∀ b ∈ B, b ∉ I) :=
        ⟨fun a ha => (Finset.mem_inter.mp ha).1, fun b hb => (Finset.mem_sdiff.mp hb).2⟩
      have hgeo : ∀ a ∈ A, ∀ b ∈ B,
          a.val < b.val ∧ 2 * d ≤ a.val + b.val + 1 ∧
          a.val + b.val + 1 ≤ 4 * d - 1 ∧ b.val - a.val < 2 * d := by
        intro a ha b hb
        have ha' := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
        omega
      rcases exists_shift_of_opp_pairs (by omega) I A B (Or.inl hcut) hgeo with ⟨ℓ, hℓ⟩
      refine ⟨ℓ, ?_⟩
      have hd_pos : 0 < d := by omega
      have hk5A : k ≤ 5 * A.card := hM1
      have h600_step : 3 * k * k ≤ 50 * (A.card * M0) := by
        calc 3 * k * k = k * (3 * k) := by ring
          _ ≤ (5 * A.card) * (10 * M0) := Nat.mul_le_mul hk5A h10M0
          _ = 50 * (A.card * M0) := by ring
      have h600_d : d * d ≤ d * (600 * (crossSet d I ℓ).card) := by
        calc d * d ≤ (6 * k) * (6 * k) := Nat.mul_le_mul hk_lo hk_lo
          _ = 12 * (3 * k * k) := by ring
          _ ≤ 12 * (50 * (A.card * M0)) := Nat.mul_le_mul_left 12 h600_step
          _ = 600 * (A.card * M0) := by ring
          _ ≤ 600 * ((A ×ˢ B).filter fun ab => (ab.1.val + ab.2.val) % 2 = 1).card :=
              Nat.mul_le_mul_left 600 hopp_lo
          _ ≤ 600 * (d * (crossSet d I ℓ).card) := Nat.mul_le_mul_left 600 hℓ
          _ = d * (600 * (crossSet d I ℓ).card) := by ring
      exact Nat.le_of_mul_le_mul_left h600_d hd_pos

/-- **`Claim B.3` (`claim:cutExists`):**
For `24 ≤ d` and any `I : Finset (Fin (4 * d))` with `d ≤ 6 * I.card` and `3 * I.card ≤ d`,
there exists a shift `ℓ : Fin (2 * d + 1)` with `d ≤ 600 * (crossSet d I ℓ).card`. -/
theorem claimB3_cut_exists {d : Nat} (hd : 24 ≤ d) (I : Finset (Fin (4 * d)))
    (hk_lo : d ≤ 6 * I.card) (hk_hi : 3 * I.card ≤ d) :
    ∃ ℓ : Fin (2 * d + 1), d ≤ 600 * (crossSet d I ℓ).card := by
  have hk_pos : 1 ≤ I.card := by omega
  rcases six_bucket_pigeonhole I hk_pos hk_hi with hleft | hright
  · exact claimB3_one_side hd I hk_lo hk_hi hleft
  · let I' := I.image (revFin d)
    have hcard_eq : I'.card = I.card :=
      Finset.card_image_of_injective I (revFin d).injective
    have hk_lo' : d ≤ 6 * I'.card := hcard_eq.symm ▸ hk_lo
    have hk_hi' : 3 * I'.card ≤ d := hcard_eq.symm ▸ hk_hi
    rcases claimB3_one_side hd I' hk_lo' hk_hi' (by simpa [I', hcard_eq] using hright) with
      ⟨ℓ', hℓ'⟩
    refine ⟨revShift d ℓ', ?_⟩
    have hcr := crossSet_image_revFin d I (revShift d ℓ')
    have hinv : revShift d (revShift d ℓ') = ℓ' := (revShift d).left_inv ℓ'
    rw [hinv] at hcr
    rw [← hcr]; exact hℓ'

/-! ## Section 5: Window-Degree Tree Descent (`Lemma B.4`) and `Theorem B.1` -/

/-- Heavier-child descent locating a `ParseShape` node of degree `i` satisfying
`U < 2 * i ∧ i ≤ U` whenever `1 ≤ U < T.leafCount`. -/
def findWindowPos : ParseShape → Nat → TreePos
  | .leaf, _ => []
  | .sum c, U => .sumChild :: findWindowPos c U
  | .mul l r, U =>
      if r.leafCount ≤ l.leafCount then
        if l.leafCount ≤ U then [.mulLeft] else .mulLeft :: findWindowPos l U
      else
        if r.leafCount ≤ U then [.mulRight] else .mulRight :: findWindowPos r U

/-- **`Lemma B.4` (`lem:kto2kGateExists`, general threshold form):**
For any `T : ParseShape` and threshold `1 ≤ U < T.leafCount`, `findWindowPos T U` is a valid
position in `T` with `U < 2 * T.degAt pos` and `T.degAt pos ≤ U`. -/
theorem findWindowPos_spec : ∀ (T : ParseShape) (U : Nat),
    1 ≤ U → U < T.leafCount →
    let pos := findWindowPos T U
    T.ValidPos pos ∧ U < 2 * T.degAt pos ∧ T.degAt pos ≤ U := by
  intro T
  induction T with
  | leaf =>
      intro U hU hlt; simp [ParseShape.leafCount] at hlt; omega
  | sum c ih =>
      intro U hU hlt
      have hlt' : U < c.leafCount := by simpa [ParseShape.leafCount] using hlt
      rcases ih U hU hlt' with ⟨hv, h2, hle⟩
      exact ⟨by simpa [findWindowPos, ParseShape.ValidPos, ParseShape.subtree?] using hv,
        by simpa [findWindowPos, ParseShape.degAt, ParseShape.subtree?] using h2,
        by simpa [findWindowPos, ParseShape.degAt, ParseShape.subtree?] using hle⟩
  | mul l r ihl ihr =>
      intro U hU hlt
      have hsum : U < l.leafCount + r.leafCount := by simpa [ParseShape.leafCount] using hlt
      by_cases hrl : r.leafCount ≤ l.leafCount
      · by_cases hlu : l.leafCount ≤ U
        · refine ⟨?_, ?_, ?_⟩
          · simp [findWindowPos, hrl, hlu, ParseShape.ValidPos, ParseShape.subtree?]
          · simp only [findWindowPos, hrl, hlu, ↓reduceIte, ParseShape.degAt,
              ParseShape.subtree?]; omega
          · simp only [findWindowPos, hrl, hlu, ↓reduceIte, ParseShape.degAt,
              ParseShape.subtree?]
        · have hlt' : U < l.leafCount := Nat.lt_of_not_ge hlu
          rcases ihl U hU hlt' with ⟨hv, h2, hle⟩
          refine ⟨?_, ?_, ?_⟩
          · simpa [findWindowPos, hrl, hlu, ParseShape.ValidPos, ParseShape.subtree?] using hv
          · simpa [findWindowPos, hrl, hlu, ParseShape.degAt, ParseShape.subtree?] using h2
          · simpa [findWindowPos, hrl, hlu, ParseShape.degAt, ParseShape.subtree?] using hle
      · by_cases hru : r.leafCount ≤ U
        · refine ⟨?_, ?_, ?_⟩
          · simp [findWindowPos, hrl, hru, ParseShape.ValidPos, ParseShape.subtree?]
          · simp only [findWindowPos, hrl, hru, ↓reduceIte, ParseShape.degAt,
              ParseShape.subtree?]; omega
          · simp only [findWindowPos, hrl, hru, ↓reduceIte, ParseShape.degAt,
              ParseShape.subtree?]
        · have hlt' : U < r.leafCount := Nat.lt_of_not_ge hru
          rcases ihr U hU hlt' with ⟨hv, h2, hle⟩
          refine ⟨?_, ?_, ?_⟩
          · simpa [findWindowPos, hrl, hru, ParseShape.ValidPos, ParseShape.subtree?] using hv
          · simpa [findWindowPos, hrl, hru, ParseShape.degAt, ParseShape.subtree?] using h2
          · simpa [findWindowPos, hrl, hru, ParseShape.degAt, ParseShape.subtree?] using hle

/-- **`Lemma B.4` (`lem:kto2kGateExists`, `(d/6, d/3)` specialization for `T.leafCount = 4 * d`):**
When `T.leafCount = 4 * d` and `24 ≤ d`, there exists `pos` with `T.ValidPos pos`,
`d ≤ 6 * T.degAt pos`, and `3 * T.degAt pos ≤ d`. -/
theorem lemmaB4_window_pos_exists (T : ParseShape) {d : Nat} (hd : 24 ≤ d)
    (hT : T.leafCount = 4 * d) :
    ∃ pos : TreePos, T.ValidPos pos ∧ d ≤ 6 * T.degAt pos ∧ 3 * T.degAt pos ≤ d := by
  have hU1 : 1 ≤ d / 3 := by omega
  have hU2 : d / 3 < T.leafCount := by rw [hT]; omega
  rcases findWindowPos_spec T (d / 3) hU1 hU2 with ⟨hv, h2, hle⟩
  exact ⟨findWindowPos T (d / 3), hv, by omega, by omega⟩

private def shapePositions : ParseShape → List TreePos
  | .leaf => [[]]
  | .sum c => [] :: (shapePositions c).map (.sumChild :: ·)
  | .mul l r => [] :: ((shapePositions l).map (.mulLeft :: ·) ++
      (shapePositions r).map (.mulRight :: ·))

private theorem atPos?_shape_mem {F : Type*} :
    ∀ (pt : UPTParseTree F) (pos : TreePos) (g : Nat),
      pt.atPos? pos = some g → pos ∈ shapePositions pt.shape
  | .leaf _, [], _, _ => by simp [shapePositions, UPTParseTree.shape]
  | .leaf _, _ :: _, _, h => by simp [UPTParseTree.atPos?] at h
  | .sum _ _ _, [], _, _ => by simp [shapePositions, UPTParseTree.shape]
  | .sum _ _ ch, .sumChild :: rest, g, h => by
      simp only [UPTParseTree.atPos?] at h
      simp only [shapePositions, UPTParseTree.shape, List.mem_cons, List.mem_map]
      right; exact ⟨rest, atPos?_shape_mem ch rest g h, rfl⟩
  | .sum _ _ _, .mulLeft :: _, _, h => by simp [UPTParseTree.atPos?] at h
  | .sum _ _ _, .mulRight :: _, _, h => by simp [UPTParseTree.atPos?] at h
  | .mul _ _ _, [], _, _ => by simp [shapePositions, UPTParseTree.shape]
  | .mul _ l _, .mulLeft :: rest, g, h => by
      simp only [UPTParseTree.atPos?] at h
      simp only [shapePositions, UPTParseTree.shape, List.mem_cons, List.mem_append, List.mem_map]
      right; left; exact ⟨rest, atPos?_shape_mem l rest g h, rfl⟩
  | .mul _ _ r, .mulRight :: rest, g, h => by
      simp only [UPTParseTree.atPos?] at h
      simp only [shapePositions, UPTParseTree.shape, List.mem_cons, List.mem_append, List.mem_map]
      right; right; exact ⟨rest, atPos?_shape_mem r rest g h, rfl⟩
  | .mul _ _ _, .sumChild :: _, _, h => by simp [UPTParseTree.atPos?] at h

section

open Classical

/-- Exact preimage-width of a `UPT` circuit `C` of shape `T`: the maximum over all node
positions of `T` of the number of gates of `C` appearing at that position. -/
noncomputable def uptPreimageWidth {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) : Nat :=
  (shapePositions T).foldr
    (fun pos m => max ((Finset.range C.gates.length).filter (fun g => PreimageAt C g pos)).card m)
    0

/-- `uptPreimageWidth C T ≤ C.size` always holds. -/
theorem uptPreimageWidth_le_size {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) : uptPreimageWidth C T ≤ C.size := by
  classical
  unfold uptPreimageWidth UPTCircuit.size
  suffices h : ∀ (ps : List TreePos),
      ps.foldr (fun pos m =>
        max ((Finset.range C.gates.length).filter (fun g => PreimageAt C g pos)).card m) 0 ≤
        C.gates.length from h (shapePositions T)
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldr_cons]
      refine max_le ?_ ih
      exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Any circuit whose parse trees all have shape `T` satisfies `IsUPT C T (uptPreimageWidth C T)`. -/
theorem isUPT_uptPreimageWidth {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape)
    (hshape : ∀ pt, ValidPT C C.out pt → pt.shape = T) :
    IsUPT C T (uptPreimageWidth C T) := by
  classical
  refine ⟨hshape, fun pos => ?_⟩
  by_cases hmem : pos ∈ shapePositions T
  · unfold uptPreimageWidth
    have haux : ∀ (ps : List TreePos), pos ∈ ps →
        ((Finset.range C.gates.length).filter (fun g => PreimageAt C g pos)).card ≤
          ps.foldr (fun p m =>
            max ((Finset.range C.gates.length).filter (fun g => PreimageAt C g p)).card m) 0 := by
      intro ps hps
      induction ps with
      | nil => simp at hps
      | cons p ps ih =>
          simp only [List.mem_cons] at hps
          simp only [List.foldr_cons]
          rcases hps with rfl | hps'
          · exact le_max_left _ _
          · exact le_trans (ih hps') (le_max_right _ _)
    exact haux (shapePositions T) hmem
  · have hempty : (Finset.range C.gates.length).filter (fun g => PreimageAt C g pos) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro g _ ⟨pt, hpt, hat⟩
      exact hmem (hshape pt hpt ▸ atPos?_shape_mem pt pos g hat)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **`Theorem B.1` (`thm:expLowerBound`, arbitrary preimage-width upper bound):**
Over ANY `[Field F]`, for `1 ≤ n` and `1 ≤ d`, any `UPT` circuit `C : UPTCircuit F (n + 1)`
satisfying `IsUPT C T w` (`T.leafCount = 4 * d`) and computing `Δ_σ(palMov F d n)` for any
permutation `σ : Equiv.Perm (Fin (4 * d))` satisfies `n ^ (d / 600) ≤ w`. -/
theorem theoremB1_moving_palindrome_width_lb {F : Type*} [Field F] {n d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (4 * d)))
    (C : UPTCircuit F (n + 1)) (T : ParseShape) (w : Nat)
    (hT : T.leafCount = 4 * d) (hUPT : IsUPT C T w)
    (hev : C.evalPoly = shufflePoly σ (palMov F d n)) :
    n ^ (d / 600) ≤ w := by
  have hnz_pal : palMov F d n ≠ 0 := palMov_ne_zero hd hn
  have hnz_C : C.evalPoly ≠ 0 := by
    rw [hev]; intro hz; exact hnz_pal ((shufflePoly_eq_zero_iff σ (palMov F d n)).mp hz)
  have hout : ∃ pt, ValidPT C C.out pt := by
    by_contra hno
    exact hnz_C (C.evalGate_eq_zero_of_no_pt C.out C.out_lt hno)
  by_cases hd24 : d < 24
  · have hdiv : d / 600 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv, Nat.pow_zero]
    rcases hout with ⟨pt, hpt⟩
    have hpre : PreimageAt C C.out [] := ⟨pt, hpt, hpt.atPos?_nil⟩
    have hmem : C.out ∈ (Finset.range C.gates.length).filter (fun g => PreimageAt C g []) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr C.out_lt, hpre⟩
    exact le_trans (Finset.card_pos.mpr ⟨C.out, hmem⟩) (hUPT.2 [])
  · have hd_ge : 24 ≤ d := Nat.le_of_not_lt hd24
    rcases lemmaB4_window_pos_exists T hd_ge hT with ⟨pos, hvp, h6, h3⟩
    let e : Fin T.leafCount ≃ Fin (4 * d) := finCongr hT
    let σ' : Equiv.Perm (Fin T.leafCount) := e.trans (σ.trans e.symm)
    have hev' : C.evalPoly = shufflePoly σ' (palMov F d n) := by
      rw [hev]
      apply ncCoeff_ext; intro wd
      rw [ncCoeff_shufflePoly, ncCoeff_shufflePoly]
      congr 1
      by_cases hwd : wd.length = 4 * d
      · have hwd' : wd.length = T.leafCount := hwd.trans hT.symm
        unfold shuffleWord
        conv_lhs => simp only [hwd, ↓reduceDIte]
        conv_rhs => simp only [hwd', ↓reduceDIte]
        refine List.ext_getElem (by simp [hT]) fun idx hi1 hi2 => ?_
        have hi_lt : idx < T.leafCount := by simpa using hi2
        have hinv : σ'⁻¹ ⟨idx, hi_lt⟩ = e.symm (σ⁻¹ (e ⟨idx, hi_lt⟩)) := by
          rw [Equiv.Perm.inv_eq_iff_eq]; dsimp [σ']; simp
        have hval : (σ'⁻¹ ⟨idx, hi_lt⟩).val = (σ⁻¹ ⟨idx, hT ▸ hi_lt⟩).val := by
          rw [hinv]; exact congrArg (fun x : Fin (4 * d) => (σ⁻¹ x).val) (Fin.ext rfl)
        simp only [List.getElem_ofFn, hval]
      · have hwd' : ¬ (wd.length = T.leafCount) := fun h => hwd (h.trans hT)
        unfold shuffleWord
        rw [dite_eq_right hwd', dite_eq_right hwd]
    rcases cutMatSet_rank_le_of_isUPT C T w hUPT hout σ' (palMov F d n) hev' pos hvp with
      ⟨I, hIcard, hIrank⟩
    let I0 : Finset (Fin (4 * d)) := I.image e
    have hI0card : I0.card = T.degAt pos := by
      rw [← hIcard]; exact Finset.card_image_of_injective I e.injective
    have hrk_eq : (cutMatSet (palMov F d n) I0).rank = (cutMatSet (palMov F d n) I).rank := by
      let eI : { j : Fin T.leafCount // j ∈ I } ≃ { j : Fin (4 * d) // j ∈ I0 } :=
        { toFun := fun x => ⟨e x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨e.symm y.1, by
            have hy := y.2; simp only [I0, Finset.mem_image] at hy
            rcases hy with ⟨z, hz, hz_eq⟩
            simpa [← hz_eq] using hz⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      let eIc : { j : Fin T.leafCount // j ∉ I } ≃ { j : Fin (4 * d) // j ∉ I0 } :=
        { toFun := fun x => ⟨e x.1, fun hm => by
            simp only [I0, Finset.mem_image] at hm
            rcases hm with ⟨z, hz, hze⟩
            exact x.2 (e.injective hze ▸ hz)⟩
          invFun := fun y => ⟨e.symm y.1, fun hm =>
            y.2 (Finset.mem_image.mpr ⟨e.symm y.1, hm, e.apply_symm_apply y.1⟩)⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      let er : ({ j : Fin T.leafCount // j ∈ I } → Fin (n + 1)) ≃
          ({ j : Fin (4 * d) // j ∈ I0 } → Fin (n + 1)) :=
        Equiv.piCongrLeft' (fun _ => Fin (n + 1)) eI
      let ec : ({ j : Fin T.leafCount // j ∉ I } → Fin (n + 1)) ≃
          ({ j : Fin (4 * d) // j ∉ I0 } → Fin (n + 1)) :=
        Equiv.piCongrLeft' (fun _ => Fin (n + 1)) eIc
      have hsub : cutMatSet (palMov F d n) I =
          (cutMatSet (palMov F d n) I0).submatrix er ec := by
        ext r c
        simp only [Matrix.submatrix_apply, cutMatSet]
        congr 1
        apply List.ext_getElem
        · simp [hT]
        · intro idx hi1 hi2
          have h1 : idx < T.leafCount := by simpa using hi1
          have h2 : idx < 4 * d := hT ▸ h1
          simp only [List.getElem_ofFn, mergeWord]
          have hfin : e ⟨idx, h1⟩ = ⟨idx, h2⟩ := Fin.ext rfl
          by_cases hj : (⟨idx, h1⟩ : Fin T.leafCount) ∈ I
          · have hj0 : (⟨idx, h2⟩ : Fin (4 * d)) ∈ I0 :=
              hfin ▸ Finset.mem_image.mpr ⟨⟨idx, h1⟩, hj, rfl⟩
            simp only [hj, hj0, ↓reduceDIte]
            dsimp only [er, eI, Equiv.piCongrLeft', Equiv.coe_fn_mk]
            rfl
          · have hj0 : (⟨idx, h2⟩ : Fin (4 * d)) ∉ I0 := by
              intro hm; apply hj; simp only [I0, Finset.mem_image] at hm
              rcases hm with ⟨z, hz, hze⟩
              have hze' : z = ⟨idx, h1⟩ := e.injective (hze.trans hfin.symm)
              exact hze' ▸ hz
            rw [dite_eq_right hj, dite_eq_right hj0]
            dsimp only [ec, eIc, Equiv.piCongrLeft', Equiv.coe_fn_mk]
            rfl
      rw [hsub, Matrix.rank_submatrix]
    rcases claimB3_cut_exists hd_ge I0 (by rw [hI0card]; exact h6) (by rw [hI0card]; exact h3) with
      ⟨ℓ, hℓ⟩
    have hb2 := claimB2_cut_rank_ge (F := F) hd hn I0 ℓ
    have hpow : d / 600 ≤ (crossSet d I0 ℓ).card := by omega
    calc n ^ (d / 600) ≤ n ^ (crossSet d I0 ℓ).card := Nat.pow_le_pow_right hn hpow
      _ ≤ (cutMatSet (palMov F d n) I0).rank := hb2
      _ = (cutMatSet (palMov F d n) I).rank := hrk_eq
      _ ≤ w := hIrank

end

/-- **`Theorem B.1` (`thm:expLowerBound`, exact preimage-width `n ^ (d / 600) ≤ w ≤ C.size`):**
Over ANY `[Field F]`, for `1 ≤ n` and `1 ≤ d`, any `UPT` circuit `C : UPTCircuit F (n + 1)`
whose parse trees have shape `T` (`T.leafCount = 4 * d`) computing `Δ_σ(palMov F d n)` for any
permutation `σ : Equiv.Perm (Fin (4 * d))` has `n ^ (d / 600) ≤ uptPreimageWidth C T ≤ C.size`. -/
theorem theoremB1_moving_palindrome_lb {F : Type*} [Field F] {n d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (4 * d)))
    (C : UPTCircuit F (n + 1)) (T : ParseShape)
    (hT : T.leafCount = 4 * d)
    (hshape : ∀ pt, ValidPT C C.out pt → pt.shape = T)
    (hev : C.evalPoly = shufflePoly σ (palMov F d n)) :
    n ^ (d / 600) ≤ uptPreimageWidth C T ∧ uptPreimageWidth C T ≤ C.size :=
  ⟨theoremB1_moving_palindrome_width_lb hn hd σ C T (uptPreimageWidth C T) hT
      (isUPT_uptPreimageWidth C T hshape) hev,
    uptPreimageWidth_le_size C T⟩

/-- Circuit-size lower bound form of `Theorem B.1`: `n ^ (d / 600) ≤ C.size`. -/
theorem theoremB1_moving_palindrome_size_lb {F : Type*} [Field F] {n d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (4 * d)))
    (C : UPTCircuit F (n + 1)) (T : ParseShape)
    (hT : T.leafCount = 4 * d)
    (hshape : ∀ pt, ValidPT C C.out pt → pt.shape = T)
    (hev : C.evalPoly = shufflePoly σ (palMov F d n)) :
    n ^ (d / 600) ≤ C.size :=
  have h := theoremB1_moving_palindrome_lb hn hd σ C T hT hshape hev
  le_trans h.1 h.2

end PNP.SaptharishiT18MovingPalindromeLBTheorem
