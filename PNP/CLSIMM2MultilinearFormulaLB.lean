/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CELS18SeriesParallelMultilinearCore
import PNP.CELS18BaseCase
import PNP.IteratedMatrixMultCore
import Mathlib.Analysis.MeanInequalities

/-!
# Multilinear Formula Size, `IMM_{2,d}` Upper Bounds, & Decomposition (`CLS '19` Sections 2–3)

This module formalizes the syntactic multilinear formula-size model, divide-and-conquer upper bound,
and structural decomposition of Suryajith Chillara, Nutan Limaye, and Srikanth Srinivasan (*Small-Depth
Multilinear Formula Lower Bounds for Iterated Matrix Multiplication with Applications*, *SIAM J.
Comput.* **48**(4):1284–1302, 2019, `doi:10.1137/18m1191567`; conf. *STACS '18*,
`arXiv:1710.05481`):

1. **Section 1 (`SumMLTree` Formula Size, Product-Gate Count, & `CLS '19` Lemma 7):**
   - Defines tree/formula size (`linFormSize`, `prodFormSize`, `treeFormSize`) and total product-gate
     count (`prodGateCount`, `treeProdCount`) with `treeProdCount Φ ≤ treeFormSize Φ`.
   - Proves that unwinding any `MultilinAC0Circuit F n` of size `S` and product depth `≤ d + 1`
     yields a `SumMLTree F n d` with `treeProdCount Φ ≤ (1 + max 1 S * max 1 n) ^ (d + 1)`.
   - Constructs the explicit divide-and-conquer syntactic multilinear `(ΣΠ)^Δ` formula
     (`cls_lemma7_formula_ub`) of size `≤ (8 * b * 2 ^ b) ^ Δ` for `immPoly F 2 (b ^ Δ)`.
2. **Section 2 (`CLS '19` Structural Decomposition — Lemmas 6, 15, & 16):**
   - Defines `IsTProdOn` / `IsTProd` (`t`-product polynomials) and `IsRSimple` (`r`-simple polynomials
     with explicit ascribed variable sets matching `CLS '19` Footnote 8).
   - Proves zero-factor pruning (`pruneZeroList`), one-hole layer-2 product extraction
     (`cls_lemma6_extract_list`), the discrete AM–GM product decomposition (`cls_lemma16_amgm`), and
     the full formula decomposition (`cls_lemma15_decomp`) into `≤ treeProdCount Φ` polynomials each
     `IsTProd (min r T) ∨ IsRSimple r`.
-/

set_option autoImplicit false

namespace PNP.CLSIMM2MultilinearFormulaLB

open scoped BigOperators
open Matrix
open PNP.MultilinearFormulaAndLogProdCore
open PNP.ConstDepthMultilinearCircuitCore
open PNP.CELS18SeriesParallelMultilinearCore
open PNP.CELS18BaseCase
open PNP.IteratedMatrixMultCore

/-!
## Section 1. `SumMLTree` Formula Size, Product-Gate Count, & `CLS '19` Lemma 7
-/

/-- Formula size of a raw linear form `RawLinForm F n`: `1` for the sum node plus its term count. -/
def linFormSize {F : Type} {n : Nat} (L : RawLinForm F n) : Nat :=
  1 + L.2.1.length

/-- Formula size of a `RawProdML F n d` tree: counts every product node, internal sum node,
and bottom-layer linear form. -/
def prodFormSize {F : Type} {n : Nat} : ∀ {d : Nat}, RawProdML F n d → Nat
  | 0, (_, ls) => 1 + (ls.map linFormSize).sum
  | _ + 1, (_, fs) => 1 + (fs.map fun p => 1 + (p.1.map prodFormSize).sum).sum

/-- Total formula size of a `SumMLTree F n d`. -/
def treeFormSize {F : Type} [CommSemiring F] {n d : Nat} (Φ : SumMLTree F n d) : Nat :=
  1 + (Φ.terms.map prodFormSize).sum

/-- Total number of product gates (at all layers `0, …, d`) in a `RawProdML F n d`. Always `≥ 1`. -/
def prodGateCount {F : Type} {n : Nat} : ∀ {d : Nat}, RawProdML F n d → Nat
  | 0, _ => 1
  | _ + 1, (_, fs) => 1 + (fs.map fun p => (p.1.map prodGateCount).sum).sum

/-- Total product-gate count of a `SumMLTree F n d`. -/
def treeProdCount {F : Type} [CommSemiring F] {n d : Nat} (Φ : SumMLTree F n d) : Nat :=
  (Φ.terms.map prodGateCount).sum

/-- Every `RawProdML F n d` satisfies `1 ≤ prodGateCount t`. -/
theorem prodGateCount_pos {F : Type} {n : Nat} :
    ∀ {d : Nat} (t : RawProdML F n d), 1 ≤ prodGateCount t
  | 0, _ => by simp [prodGateCount]
  | _ + 1, (_, _) => by simp [prodGateCount]

/-- Every `RawProdML F n d` satisfies `prodGateCount t ≤ prodFormSize t`. -/
theorem prodGateCount_le_prodFormSize {F : Type} {n : Nat} :
    ∀ {d : Nat} (t : RawProdML F n d), prodGateCount t ≤ prodFormSize t
  | 0, (_, _) => by simp [prodGateCount, prodFormSize]
  | d + 1, (_, fs) => by
      simp only [prodGateCount, prodFormSize]
      have haux : ∀ ls : List (List (RawProdML F n d) × Finset (Fin n)),
          (ls.map fun p => (p.1.map prodGateCount).sum).sum ≤
            (ls.map fun p => 1 + (p.1.map prodFormSize).sum).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons p tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 : (p.1.map prodGateCount).sum ≤ (p.1.map prodFormSize).sum := by
              clear ih tl
              induction p.1 with
              | nil => simp
              | cons a r iha =>
                  simp only [List.map_cons, List.sum_cons]
                  exact Nat.add_le_add (prodGateCount_le_prodFormSize a) iha
            omega
      have := haux fs; omega

/-- Every `SumMLTree F n d` satisfies `treeProdCount Φ ≤ treeFormSize Φ`. -/
theorem treeProdCount_le_treeFormSize {F : Type} [CommSemiring F] {n d : Nat}
    (Φ : SumMLTree F n d) : treeProdCount Φ ≤ treeFormSize Φ := by
  unfold treeProdCount treeFormSize
  have haux : ∀ ls : List (RawProdML F n d),
      (ls.map prodGateCount).sum ≤ (ls.map prodFormSize).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (prodGateCount_le_prodFormSize a) ih
  have := haux Φ.terms; omega

/-- Helper: membership in `l.foldr (fun a acc => f a ∪ acc) ∅`. -/
private theorem mem_foldr_union_iff' {α β : Type} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih, exists_eq_or_imp]

-- Evaluate a polynomial at the all-zeros point to recover its constant term.
private noncomputable def evalZeroScalar {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Fin n) F) : F :=
  MvPolynomial.eval (fun _ : Fin n => (0 : F)) P

private theorem eq_C_evalZeroScalar_of_dependsOnlyOn_empty {F : Type} [CommSemiring F] {n : Nat}
    {P : MvPolynomial (Fin n) F} (h : DependsOnlyOn P ∅) :
    P = MvPolynomial.C (evalZeroScalar P) := by
  classical
  have hsupp : ∀ μ ∈ P.support, μ = 0 := by
    intro μ hμ; ext v
    by_contra hne; exact Finset.notMem_empty v (h μ hμ v hne)
  have hP : P = MvPolynomial.C (P.coeff 0) := by
    ext μ; by_cases hμ : μ = 0
    · subst hμ; simp
    · rw [MvPolynomial.coeff_C]; simp only [Ne.symm hμ, ↓reduceIte]
      by_contra hne; exact hμ (hsupp μ (MvPolynomial.mem_support_iff.mpr hne))
  have hev : evalZeroScalar P = P.coeff 0 := by
    conv_lhs => rw [hP]; simp [evalZeroScalar]
  rw [hev]; exact hP

/-- Pairwise disjoint nonempty subsets of `Fin n` have list length `≤ n`. -/
theorem pairwise_disjoint_nonempty_length_le {n : Nat} :
    ∀ (vs : List (Finset (Fin n))), vs.Pairwise Disjoint → (∀ V ∈ vs, V.Nonempty) →
      vs.length ≤ n := by
  intro vs hpw hne
  have hsum : (vs.map Finset.card).sum ≤ (vs.foldr (· ∪ ·) ∅).card := by
    clear hne
    induction vs with
    | nil => simp
    | cons V tl ih =>
        obtain ⟨hV, htl⟩ := List.pairwise_cons.mp hpw
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        have hdisj : Disjoint V (tl.foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]; intro x hxV hxtl
          obtain ⟨W, hW, hxW⟩ := (mem_foldr_union_iff' id tl x).mp hxtl
          exact Finset.disjoint_left.mp (hV W hW) hxV hxW
        rw [Finset.card_union_of_disjoint hdisj]
        exact Nat.add_le_add_left (ih htl) V.card
  have hge : vs.length ≤ (vs.map Finset.card).sum := by
    clear hpw hsum
    induction vs with
    | nil => simp
    | cons V tl ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 : 1 ≤ V.card := Finset.card_pos.mpr (hne V List.mem_cons_self)
        have h2 := ih fun W hW => hne W (List.mem_cons_of_mem V hW)
        omega
  have hle_n : (vs.foldr (· ∪ ·) ∅).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (vs.foldr (· ∪ ·) ∅)
  omega

/-- For any valid `RawProdML F n d` with internal sum fan-in `≤ S`,
`prodGateCount t ≤ (1 + max 1 S * max 1 n) ^ d`. -/
theorem prodGateCount_le_of_valid {F : Type} {n S : Nat} :
    ∀ {d : Nat} (t : RawProdML F n d),
      RawProdML.IsValid t → RawProdML.InternalSumFanInLe S t →
      prodGateCount t ≤ (1 + max 1 S * max 1 n) ^ d
  | 0, _, _, _ => by simp [prodGateCount]
  | d + 1, (_, fs), ht, hfan => by
      simp only [prodGateCount]
      have hlen : fs.length ≤ max 1 n := by
        have h1 := pairwise_disjoint_nonempty_length_le (fs.map Prod.snd) ht.1 fun V hV => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hV; exact (ht.2 p hp).1
        simp only [List.length_map] at h1
        exact le_trans h1 (le_max_right _ _)
      let B := (1 + max 1 S * max 1 n) ^ d
      have hB1 : 1 ≤ B := Nat.one_le_pow d _ (by omega)
      have heach : ∀ p ∈ fs, (p.1.map prodGateCount).sum ≤ max 1 S * B := by
        intro p hp
        have h1 : ∀ t ∈ p.1, prodGateCount t ≤ B := fun t ht' =>
          prodGateCount_le_of_valid t ((ht.2 p hp).2 t ht').1 ((hfan p hp).2 t ht')
        have hsum_le : ∀ (ls : List (RawProdML F n d)),
            (∀ t ∈ ls, prodGateCount t ≤ B) → (ls.map prodGateCount).sum ≤ ls.length * B := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons a tl ih =>
              intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have := h a List.mem_cons_self
              have := ih fun b hb => h b (List.mem_cons_of_mem a hb)
              omega
        exact le_trans (hsum_le p.1 h1)
          (Nat.mul_le_mul_right _ (le_trans (hfan p hp).1 (le_max_right _ _)))
      have houter : ∀ (ls : List (List (RawProdML F n d) × Finset (Fin n))) (M : Nat),
          (∀ p ∈ ls, (p.1.map prodGateCount).sum ≤ M) →
          (ls.map fun p => (p.1.map prodGateCount).sum).sum ≤ ls.length * M := by
        intro ls M; induction ls with
        | nil => intro _; simp
        | cons a tl ih =>
            intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := h a List.mem_cons_self
            have := ih fun b hb => h b (List.mem_cons_of_mem a hb)
            omega
      calc 1 + (fs.map fun p => (p.1.map prodGateCount).sum).sum
          ≤ 1 + fs.length * (max 1 S * B) := Nat.add_le_add_left (houter fs _ heach) 1
        _ ≤ B + max 1 n * (max 1 S * B) := Nat.add_le_add hB1 (Nat.mul_le_mul_right _ hlen)
        _ = (1 + max 1 S * max 1 n) * B := by ring
        _ = (1 + max 1 S * max 1 n) ^ (d + 1) := by dsimp only [B]; rw [pow_succ']

/-- Unwinding a `MultilinAC0Circuit F n` of product depth `≤ d + 1` and size `S = C.size` into a
`SumMLTree F n d` with `treeProdCount Φ ≤ (1 + max 1 C.size * max 1 n) ^ (d + 1)`. -/
theorem MultilinAC0Circuit.exists_sumMLTree_prodCount {F : Type} [CommSemiring F] {n d : Nat}
    (C : MultilinAC0Circuit F n) (hpd : C.prodDepth C.output ≤ d + 1) :
    ∃ Φ : SumMLTree F n d,
      Φ.eval = C.eval ∧ treeProdCount Φ ≤ (1 + max 1 C.size * max 1 n) ^ (d + 1) := by
  obtain ⟨Φ, hlen, hfan, heval⟩ := C.exists_sumMLTree hpd
  refine ⟨Φ, heval, ?_⟩
  unfold treeProdCount
  let B := (1 + max 1 C.size * max 1 n) ^ d
  have heach : ∀ t ∈ Φ.terms, prodGateCount t ≤ B := fun t ht =>
    prodGateCount_le_of_valid t (Φ.valid t ht) (hfan t ht)
  have hsum : ∀ (ls : List (RawProdML F n d)),
      (∀ t ∈ ls, prodGateCount t ≤ B) → (ls.map prodGateCount).sum ≤ ls.length * B := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons a tl ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := h a List.mem_cons_self; have := ih fun b hb => h b (List.mem_cons_of_mem a hb); omega
  calc (Φ.terms.map prodGateCount).sum
      ≤ Φ.terms.length * B := hsum _ heach
    _ ≤ max 1 C.size * B := Nat.mul_le_mul_right _ (le_trans hlen (le_max_right _ _))
    _ ≤ (1 + max 1 C.size * max 1 n) * B :=
        Nat.mul_le_mul_right _ (by
          have : max 1 C.size ≤ max 1 C.size * max 1 n := Nat.le_mul_of_pos_right _ (by omega)
          omega)
    _ = (1 + max 1 C.size * max 1 n) ^ (d + 1) := by dsimp only [B]; rw [pow_succ']

/-! ### Divide-and-Conquer Multilinear `(ΣΠ)^Δ` Formula Upper Bound (`CLS '19` Lemma 7) -/

/-- Variable set of layers `[off, off + len)` inside `Fin (d * (2 * 2))`. -/
def immLayerBlock (d off len : Nat) : Finset (Fin (d * (2 * 2))) :=
  Finset.univ.filter fun v =>
    let p := (finProdFinEquiv.symm v).1.val
    off ≤ p ∧ p < off + len

/-- Ordered product of `len` consecutive `2 × 2` generic matrices starting at layer `off`. -/
noncomputable def immBlockMat (F : Type) [CommSemiring F] (d off len : Nat)
    (hlen : off + len ≤ d) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (d * (2 * 2))) F) :=
  (List.ofFn fun k : Fin len => genMat F 2 d ⟨off + k.val, by have := k.isLt; omega⟩).prod

/-- Block-factorization of `immBlockMat`: a block of `b * step` consecutive generic `2 × 2`
matrices factors as the ordered product of `b` sub-blocks of `step` layers each. -/
theorem immBlockMat_eq_prod_subblocks {F : Type} [CommSemiring F] {d off b step : Nat}
    (hbound : off + b * step ≤ d) :
    immBlockMat F d off (b * step) hbound =
      (List.ofFn fun r : Fin b =>
        immBlockMat F d (off + r.val * step) step (by
          have hr : r.val + 1 ≤ b := r.isLt
          have : (r.val + 1) * step ≤ b * step := Nat.mul_le_mul_right step hr
          linarith)).prod := by
  induction b generalizing off with
  | zero => simp [immBlockMat]
  | succ b ih =>
      have hsplit : List.ofFn (fun k : Fin ((b + 1) * step) =>
          genMat F 2 d ⟨off + k.val, by have := k.isLt; omega⟩) =
        List.ofFn (fun k : Fin step =>
          genMat F 2 d ⟨off + k.val, by
            have := k.isLt; have : step ≤ (b + 1) * step := by nlinarith
            omega⟩) ++
        List.ofFn (fun k : Fin (b * step) =>
          genMat F 2 d ⟨off + step + k.val, by
            have := k.isLt; have : step + b * step = (b + 1) * step := by ring
            omega⟩) := by
        apply List.ext_getElem
        · simp [Nat.succ_mul, Nat.add_comm]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
      conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      have hfst : immBlockMat F d (off + (0 : Fin (b + 1)).val * step) step (by
          have : ((0 : Fin (b + 1)).val + 1) * step ≤ (b + 1) * step :=
            Nat.mul_le_mul_right step (Nat.succ_pos b)
          linarith) =
          (List.ofFn fun k : Fin step =>
            genMat F 2 d ⟨off + k.val, by
              have := k.isLt; have : step ≤ (b + 1) * step := by nlinarith
              omega⟩).prod := by
        unfold immBlockMat; congr 1; apply List.ext_getElem
        · simp
        · intro i h1 h2; simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; simp
      have hsnd : (List.ofFn fun r : Fin b =>
          immBlockMat F d (off + r.succ.val * step) step (by
            have hr : r.succ.val + 1 ≤ b + 1 := r.succ.isLt
            have : (r.succ.val + 1) * step ≤ (b + 1) * step := Nat.mul_le_mul_right step hr
            linarith)).prod =
          (List.ofFn fun k : Fin (b * step) =>
            genMat F 2 d ⟨off + step + k.val, by
              have := k.isLt; have : step + b * step = (b + 1) * step := by ring
              omega⟩).prod := by
        have hstep_off : (List.ofFn fun r : Fin b =>
            immBlockMat F d (off + r.succ.val * step) step (by
              have hr : r.succ.val + 1 ≤ b + 1 := r.succ.isLt
              have : (r.succ.val + 1) * step ≤ (b + 1) * step := Nat.mul_le_mul_right step hr
              linarith)) =
            (List.ofFn fun r : Fin b =>
              immBlockMat F d (off + step + r.val * step) step (by
                have hr : r.val + 1 ≤ b := r.isLt
                have : (r.val + 1) * step ≤ b * step := Nat.mul_le_mul_right step hr
                linarith)) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_ofFn, immBlockMat]
            congr 1; apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.getElem_ofFn]
              congr 1; apply Fin.ext; simp only [Fin.val_succ]; ring
        rw [hstep_off, ← ih (off := off + step) (by nlinarith)]
        rfl
      rw [hfst, hsnd]
      unfold immBlockMat
      rw [hsplit, List.prod_append]

/-- **Divide-and-Conquer Multilinear `(ΣΠ)^Δ` Formula Upper Bound (`CLS '19` Lemma 7):**
for any commutative semiring `F`, branching factor `b ≥ 1`, and `Δ ≥ 1`, every `(i, j)` entry of a
`b^Δ`-layer block of `2 × 2` generic matrices is computed by a `SumMLTree F (d * 4) (Δ - 1)` using
only variables in `immLayerBlock d off (b^Δ)` with `treeProdCount ≤ (2 * b * 2^b) ^ Δ` and
`treeFormSize ≤ (8 * b * 2^b) ^ Δ`. -/
theorem cls_lemma7_block_formula_ub (F : Type) [CommSemiring F] (d b : Nat) (hb : 1 ≤ b) :
    ∀ (k : Nat) (off : Nat) (hbound : off + b ^ (k + 1) ≤ d) (i j : Fin 2),
      ∃ Φ : SumMLTree F (d * (2 * 2)) k,
        Φ.eval = immBlockMat F d off (b ^ (k + 1)) hbound i j ∧
        (∀ t ∈ Φ.terms, RawProdML.vars t ⊆ immLayerBlock d off (b ^ (k + 1))) ∧
        treeProdCount Φ ≤ (2 * b * 2 ^ b) ^ (k + 1) ∧
        treeFormSize Φ ≤ (8 * b * 2 ^ b) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
      intro off hbound i j
      let paths : List (Fin (b + 1) → Fin 2) :=
        ((Finset.univ : Finset (Fin (b + 1) → Fin 2)).filter fun π =>
          π 0 = i ∧ π (Fin.last b) = j).toList
      let mkLin : (Fin (b + 1) → Fin 2) → Fin b → RawLinForm F (d * (2 * 2)) := fun π r =>
        let v := immVar ⟨off + r.val, by have := r.isLt; simp only [zero_add, pow_one] at hbound; omega⟩
          (π r.castSucc) (π r.succ)
        (0, [(1, v)], {v})
      let mkTerm : (Fin (b + 1) → Fin 2) → RawProdML F (d * (2 * 2)) 0 := fun π =>
        (1, List.ofFn (mkLin π))
      have hvalid : ∀ π, RawProdML.IsValid (d := 0) (mkTerm π) := by
        intro π
        refine ⟨?_, fun L hL => ?_⟩
        · rw [List.map_ofFn, List.pairwise_ofFn]
          intro r₁ r₂ hlt
          simp only [Function.comp_apply, mkLin, RawLinForm.vars, Finset.disjoint_singleton]
          intro heq
          have h1 := (immVar_inj.mp heq).1
          exact (ne_of_lt hlt) (Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega))
        · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hL
          refine ⟨fun p hp => ?_, Finset.singleton_nonempty _⟩
          dsimp only [mkLin] at hp
          simp only [List.mem_singleton] at hp; subst hp; simp [mkLin]
      let Φ : SumMLTree F (d * (2 * 2)) 0 :=
        { terms := paths.map mkTerm
          valid := fun t ht => by obtain ⟨π, _, rfl⟩ := List.mem_map.mp ht; exact hvalid π }
      have hpaths_len : paths.length ≤ 2 ^ b := by
        let S : Finset (Fin (b + 1) → Fin 2) :=
          Finset.univ.filter fun π => π 0 = i ∧ π (Fin.last b) = j
        have hcard : S.card ≤ 2 ^ b := by
          let f : (Fin (b + 1) → Fin 2) → (Fin b → Fin 2) := fun π r => π r.succ
          have hinj : Set.InjOn f (S : Set _) := by
            intro p₁ h₁ p₂ h₂ heq
            funext r
            refine Fin.cases ?_ (fun r' => congrFun heq r') r
            exact (Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm
          have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
          simpa [Fintype.card_pi, Fintype.card_fin] using h1
        rw [Finset.length_toList]; exact hcard
      refine ⟨Φ, ?_, ?_, ?_, ?_⟩
      · have hmat : immBlockMat F d off (b ^ (0 + 1)) hbound =
            immBlockMat F d off b (by simpa using hbound) := by congr 1; simp
        rw [hmat]
        unfold SumMLTree.eval immBlockMat
        rw [list_ofFn_prod_apply]
        dsimp only [Φ]; rw [List.map_map]
        let S : Finset (Fin (b + 1) → Fin 2) :=
          Finset.univ.filter fun π => π 0 = i ∧ π (Fin.last b) = j
        have hsum_toList : (paths.map (RawProdML.eval ∘ mkTerm)).sum =
            ∑ π ∈ S, RawProdML.eval (mkTerm π) := by
          rw [← Multiset.sum_coe (l := paths.map (RawProdML.eval ∘ mkTerm))]
          have hcoe : ((paths.map (RawProdML.eval ∘ mkTerm) :
              List (MvPolynomial (Fin (d * (2 * 2))) F)) :
              Multiset (MvPolynomial (Fin (d * (2 * 2))) F)) =
              S.val.map (RawProdML.eval ∘ mkTerm) := by
            rw [← Multiset.map_coe]; congr 1; exact Finset.coe_toList S
          rw [hcoe]; rfl
        rw [hsum_toList]; dsimp only [S]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun π _ => ?_
        split_ifs with hπ
        · simp only [mkTerm, RawProdML.eval, map_one, one_mul, List.map_ofFn, List.prod_ofFn]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp [mkLin, RawLinForm.eval, genMat]
        · rfl
      · intro t ht
        obtain ⟨π, _, rfl⟩ := List.mem_map.mp ht
        intro v hv
        simp only [mkTerm, RawProdML.vars] at hv
        obtain ⟨L, hL, hvL⟩ := (mem_foldr_union_iff' RawLinForm.vars (List.ofFn (mkLin π)) v).mp hv
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hL
        simp only [mkLin, RawLinForm.vars, Finset.mem_singleton] at hvL
        subst hvL
        simp only [immLayerBlock, Finset.mem_filter, Finset.mem_univ, true_and, immVar,
          Equiv.symm_apply_apply, zero_add, pow_one]
        have := r.isLt; omega
      · unfold treeProdCount; dsimp only [Φ]; rw [List.map_map]
        have hconst : (paths.map (prodGateCount ∘ mkTerm)).sum = paths.length := by
          clear hpaths_len
          induction paths with
          | nil => simp
          | cons a tl ih =>
              change 1 + (tl.map (prodGateCount ∘ mkTerm)).sum = tl.length + 1
              omega
        rw [hconst, zero_add, pow_one]
        exact le_trans hpaths_len (Nat.le_mul_of_pos_left _ (by omega))
      · unfold treeFormSize; dsimp only [Φ]; rw [List.map_map]
        have hterm_sz : ∀ π, prodFormSize (mkTerm π) = 1 + 2 * b := by
          intro π; simp only [mkTerm, prodFormSize, List.map_ofFn, List.sum_ofFn]
          have h2 : ∀ r : Fin b, linFormSize (mkLin π r) = 2 := fun _ => rfl
          simp [h2]; ring
        have hsum_sz : (paths.map (prodFormSize ∘ mkTerm)).sum = paths.length * (1 + 2 * b) := by
          clear hpaths_len
          induction paths with
          | nil => simp
          | cons a tl ih => simp [hterm_sz, ih, Nat.succ_mul]; omega
        rw [hsum_sz, zero_add, pow_one]
        have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
        calc 1 + paths.length * (1 + 2 * b)
            ≤ 1 + 2 ^ b * (1 + 2 * b) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hpaths_len) 1
          _ ≤ 2 ^ b + 2 ^ b * (3 * b) := by nlinarith
          _ ≤ 8 * b * 2 ^ b := by nlinarith
  | succ k ih =>
      intro off hbound i j
      let step := b ^ (k + 1)
      have hstep_eq : b ^ (k + 2) = b * step := by dsimp only [step]; rw [pow_succ']
      have hbound' : off + b * step ≤ d := hstep_eq ▸ hbound
      have hsub : ∀ (r : Fin b) (u w : Fin 2),
          ∃ Φ : SumMLTree F (d * (2 * 2)) k,
            Φ.eval = immBlockMat F d (off + r.val * step) step (by
              have hr : r.val + 1 ≤ b := r.isLt
              have h1 : (r.val + 1) * step ≤ b * step := Nat.mul_le_mul_right step hr
              have h2 : (r.val + 1) * step = r.val * step + step := by ring
              omega) u w ∧
            (∀ t ∈ Φ.terms, RawProdML.vars t ⊆ immLayerBlock d (off + r.val * step) step) ∧
            treeProdCount Φ ≤ (2 * b * 2 ^ b) ^ (k + 1) ∧
            treeFormSize Φ ≤ (8 * b * 2 ^ b) ^ (k + 1) :=
        fun r u w => ih (off + r.val * step) (by
          have hr : r.val + 1 ≤ b := r.isLt
          have h1 : (r.val + 1) * step ≤ b * step := Nat.mul_le_mul_right step hr
          have h2 : (r.val + 1) * step = r.val * step + step := by ring
          change off + r.val * step + step ≤ d; omega) u w
      choose subT hsub_eval hsub_vars hsub_l2 hsub_sz using hsub
      let paths : List (Fin (b + 1) → Fin 2) :=
        ((Finset.univ : Finset (Fin (b + 1) → Fin 2)).filter fun π =>
          π 0 = i ∧ π (Fin.last b) = j).toList
      let mkTerm : (Fin (b + 1) → Fin 2) → RawProdML F (d * (2 * 2)) (k + 1) := fun π =>
        (1, List.ofFn fun r : Fin b =>
          ((subT r (π r.castSucc) (π r.succ)).terms, immLayerBlock d (off + r.val * step) step))
      have hstep_pos : 0 < step := Nat.pow_pos (by omega)
      have hvalid : ∀ π, RawProdML.IsValid (d := k + 1) (mkTerm π) := by
        intro π
        refine ⟨?_, fun p hp => ?_⟩
        · rw [List.map_ofFn, List.pairwise_ofFn]
          intro r₁ r₂ hlt
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Function.comp_apply, immLayerBlock, Finset.mem_filter, Finset.mem_univ,
            true_and] at hv1 hv2
          have hle : r₁.val + 1 ≤ r₂.val := hlt
          have hmul : (r₁.val + 1) * step ≤ r₂.val * step := Nat.mul_le_mul_right step hle
          have hadd : (r₁.val + 1) * step = r₁.val * step + step := by ring
          omega
        · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
          have hne_blk : (immLayerBlock d (off + r.val * step) step).Nonempty := by
            have hlt_d : off + r.val * step < d := by
              have hr : (r.val + 1) * step ≤ b * step := Nat.mul_le_mul_right step r.isLt
              have hadd : (r.val + 1) * step = r.val * step + step := by ring
              omega
            refine ⟨immVar ⟨off + r.val * step, hlt_d⟩ 0 0, ?_⟩
            simp only [immLayerBlock, Finset.mem_filter, Finset.mem_univ, true_and, immVar,
              Equiv.symm_apply_apply]
            omega
          exact ⟨hne_blk, fun t ht => ⟨(subT r (π r.castSucc) (π r.succ)).valid t ht,
            hsub_vars r (π r.castSucc) (π r.succ) t ht⟩⟩
      let Φ : SumMLTree F (d * (2 * 2)) (k + 1) :=
        { terms := paths.map mkTerm
          valid := fun t ht => by obtain ⟨π, _, rfl⟩ := List.mem_map.mp ht; exact hvalid π }
      have hpaths_len : paths.length ≤ 2 ^ b := by
        let S : Finset (Fin (b + 1) → Fin 2) :=
          Finset.univ.filter fun π => π 0 = i ∧ π (Fin.last b) = j
        have hcard : S.card ≤ 2 ^ b := by
          let f : (Fin (b + 1) → Fin 2) → (Fin b → Fin 2) := fun π r => π r.succ
          have hinj : Set.InjOn f (S : Set _) := by
            intro p₁ h₁ p₂ h₂ heq
            funext r
            refine Fin.cases ?_ (fun r' => congrFun heq r') r
            exact (Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm
          have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
          simpa [Fintype.card_pi, Fintype.card_fin] using h1
        rw [Finset.length_toList]; exact hcard
      refine ⟨Φ, ?_, ?_, ?_, ?_⟩
      · have hmat_eq : immBlockMat F d off (b ^ (k + 2)) hbound =
            immBlockMat F d off (b * step) hbound' := by congr 1
        rw [hmat_eq, immBlockMat_eq_prod_subblocks hbound', list_ofFn_prod_apply]
        unfold SumMLTree.eval; dsimp only [Φ]; rw [List.map_map]
        let S : Finset (Fin (b + 1) → Fin 2) :=
          Finset.univ.filter fun π => π 0 = i ∧ π (Fin.last b) = j
        have hsum_toList : (paths.map (RawProdML.eval ∘ mkTerm)).sum =
            ∑ π ∈ S, RawProdML.eval (mkTerm π) := by
          rw [← Multiset.sum_coe (l := paths.map (RawProdML.eval ∘ mkTerm))]
          have hcoe : ((paths.map (RawProdML.eval ∘ mkTerm) :
              List (MvPolynomial (Fin (d * (2 * 2))) F)) :
              Multiset (MvPolynomial (Fin (d * (2 * 2))) F)) =
              S.val.map (RawProdML.eval ∘ mkTerm) := by
            rw [← Multiset.map_coe]; congr 1; exact Finset.coe_toList S
          rw [hcoe]; rfl
        rw [hsum_toList]; dsimp only [S]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun π _ => ?_
        split_ifs with hπ
        · simp only [mkTerm, RawProdML.eval, map_one, one_mul, List.map_ofFn, List.prod_ofFn]
          refine Finset.prod_congr rfl fun r _ => ?_
          exact hsub_eval r (π r.castSucc) (π r.succ)
        · rfl
      · intro t ht
        obtain ⟨π, _, rfl⟩ := List.mem_map.mp ht
        intro v hv
        simp only [mkTerm, RawProdML.vars] at hv
        obtain ⟨p, hp, hvp⟩ := (mem_foldr_union_iff' Prod.snd _ v).mp hv
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
        simp only [immLayerBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
        have hmul : (r.val + 1) * step ≤ b * step := Nat.mul_le_mul_right step r.isLt
        have hadd : (r.val + 1) * step = r.val * step + step := by ring
        rw [hstep_eq]; constructor <;> omega
      · unfold treeProdCount; dsimp only [Φ]; rw [List.map_map]
        have hpow1 : 1 ≤ (2 * b * 2 ^ b) ^ (k + 1) :=
          Nat.one_le_pow _ _ (by have := Nat.one_le_pow b 2 (by omega); nlinarith)
        have heach : ∀ π, prodGateCount (mkTerm π) ≤ 2 * b * (2 * b * 2 ^ b) ^ (k + 1) := by
          intro π
          simp only [mkTerm, prodGateCount, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
          have hsum_r : ∑ r : Fin b,
              ((subT r (π r.castSucc) (π r.succ)).terms.map prodGateCount).sum ≤
              b * (2 * b * 2 ^ b) ^ (k + 1) := by
            calc ∑ r : Fin b, ((subT r (π r.castSucc) (π r.succ)).terms.map prodGateCount).sum
                ≤ ∑ _r : Fin b, (2 * b * 2 ^ b) ^ (k + 1) :=
                  Finset.sum_le_sum fun r _ => hsub_l2 r _ _
              _ = b * (2 * b * 2 ^ b) ^ (k + 1) := by simp
          nlinarith
        have hsum_le : ∀ (ls : List (Fin (b + 1) → Fin 2)),
            (ls.map (prodGateCount ∘ mkTerm)).sum ≤
              ls.length * (2 * b * (2 * b * 2 ^ b) ^ (k + 1)) := by
          intro ls; induction ls with
          | nil => simp
          | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
              rw [Nat.succ_mul tl.length]
              have h1 := heach a
              omega
        calc (paths.map (prodGateCount ∘ mkTerm)).sum
            ≤ paths.length * (2 * b * (2 * b * 2 ^ b) ^ (k + 1)) := hsum_le paths
          _ ≤ 2 ^ b * (2 * b * (2 * b * 2 ^ b) ^ (k + 1)) := Nat.mul_le_mul_right _ hpaths_len
          _ = (2 * b * 2 ^ b) ^ (k + 2) := by rw [pow_succ']; ring
      · unfold treeFormSize; dsimp only [Φ]; rw [List.map_map]
        have hpow1 : 1 ≤ (8 * b * 2 ^ b) ^ (k + 1) :=
          Nat.one_le_pow _ _ (by have := Nat.one_le_pow b 2 (by omega); nlinarith)
        have heach : ∀ π, prodFormSize (mkTerm π) ≤ 2 * b * (8 * b * 2 ^ b) ^ (k + 1) := by
          intro π
          simp only [mkTerm, prodFormSize, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
          have hsum_r : ∑ r : Fin b,
              (1 + ((subT r (π r.castSucc) (π r.succ)).terms.map prodFormSize).sum) ≤
              b * (8 * b * 2 ^ b) ^ (k + 1) := by
            calc ∑ r : Fin b, (1 + ((subT r (π r.castSucc) (π r.succ)).terms.map prodFormSize).sum)
                ≤ ∑ _r : Fin b, (8 * b * 2 ^ b) ^ (k + 1) :=
                  Finset.sum_le_sum fun r _ => hsub_sz r _ _
              _ = b * (8 * b * 2 ^ b) ^ (k + 1) := by simp
          nlinarith
        have hsum_le : ∀ (ls : List (Fin (b + 1) → Fin 2)),
            (ls.map (prodFormSize ∘ mkTerm)).sum ≤
              ls.length * (2 * b * (8 * b * 2 ^ b) ^ (k + 1)) := by
          intro ls; induction ls with
          | nil => simp
          | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
              rw [Nat.succ_mul tl.length]
              have h1 := heach a
              omega
        have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
        have hprod_pos : 1 ≤ 2 ^ b * (8 * b * 2 ^ b) ^ (k + 1) := Nat.mul_pos h2b hpow1
        have hstep_sz : 1 + 2 ^ b * (2 * b * (8 * b * 2 ^ b) ^ (k + 1)) ≤
            (8 * b * 2 ^ b) * (8 * b * 2 ^ b) ^ (k + 1) := by
          have h1 : 2 ^ b * (2 * b * (8 * b * 2 ^ b) ^ (k + 1)) =
              2 * b * (2 ^ b * (8 * b * 2 ^ b) ^ (k + 1)) := by ring
          have h2 : (8 * b * 2 ^ b) * (8 * b * 2 ^ b) ^ (k + 1) =
              8 * b * (2 ^ b * (8 * b * 2 ^ b) ^ (k + 1)) := by ring
          rw [h1, h2]; nlinarith
        calc 1 + (paths.map (prodFormSize ∘ mkTerm)).sum
            ≤ 1 + paths.length * (2 * b * (8 * b * 2 ^ b) ^ (k + 1)) :=
              Nat.add_le_add_left (hsum_le paths) 1
          _ ≤ 1 + 2 ^ b * (2 * b * (8 * b * 2 ^ b) ^ (k + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hpaths_len) 1
          _ ≤ (8 * b * 2 ^ b) * (8 * b * 2 ^ b) ^ (k + 1) := hstep_sz
          _ = (8 * b * 2 ^ b) ^ (k + 2) := by ring

/-- **Global `CLS '19` Lemma 7 Formula Upper Bound (`cls_lemma7_formula_ub`):**
for any commutative semiring `F`, `b ≥ 1`, and `Δ ≥ 1`, `immPoly F 2 (b ^ Δ)` is computed by a
syntactic multilinear `(ΣΠ)^Δ Σ` formula `Φ : SumMLTree F ((b ^ Δ) * 4) (Δ - 1)` of formula size
`≤ (8 * b * 2 ^ b) ^ Δ`. -/
theorem cls_lemma7_formula_ub (F : Type) [CommSemiring F] {b Δ : Nat} (hb : 1 ≤ b) (hΔ : 1 ≤ Δ) :
    ∃ Φ : SumMLTree F (b ^ Δ * (2 * 2)) (Δ - 1),
      Φ.eval = immPoly F 2 (b ^ Δ) ∧
      treeProdCount Φ ≤ (2 * b * 2 ^ b) ^ Δ ∧
      treeFormSize Φ ≤ (8 * b * 2 ^ b) ^ Δ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Δ ≠ 0)
  obtain ⟨Φ, heval, _, hl2, hsz⟩ :=
    cls_lemma7_block_formula_ub F (b ^ (k + 1)) b hb k 0 (by simp) 0 0
  refine ⟨Φ, ?_, hl2, hsz⟩
  rw [heval]; unfold immBlockMat immPoly
  have hlist : (List.ofFn fun r : Fin (b ^ (k + 1)) =>
      genMat F 2 (b ^ (k + 1)) ⟨0 + r.val, by have := r.isLt; omega⟩) =
      List.ofFn (genMat F 2 (b ^ (k + 1))) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; simp
  rw [hlist]

/-!
## Section 2. Structural Decomposition of Multilinear Formulas (`CLS '19` Lemmas 6, 15, & 16)
-/

/-- A **`t`-product polynomial** supported inside `V` (`CLS '19` Definition 2):
`P = c · ∏_{i=1}^k g_i` with `k ≥ t`, pairwise disjoint nonempty variable sets `X_i ⊆ V`, and
`DependsOnlyOn g_i X_i`. -/
def IsTProdOn {F : Type} [CommSemiring F] {n : Nat} (V : Finset (Fin n)) (t : Nat)
    (P : MvPolynomial (Fin n) F) : Prop :=
  ∃ (c : F) (ps : List (Finset (Fin n) × MvPolynomial (Fin n) F)),
    t ≤ ps.length ∧
    (ps.map Prod.fst).Pairwise Disjoint ∧
    (∀ q ∈ ps, q.1 ⊆ V ∧ q.1.Nonempty ∧ DependsOnlyOn q.2 q.1) ∧
    P = MvPolynomial.C c * (ps.map Prod.snd).prod

/-- Global `t`-product predicate (`V = Finset.univ`). -/
abbrev IsTProd {F : Type} [CommSemiring F] {n : Nat} (t : Nat)
    (P : MvPolynomial (Fin n) F) : Prop :=
  IsTProdOn Finset.univ t P

/-- An **`r`-simple polynomial** (`CLS '19` Definition 2 & Footnote 8):
`P = c · (∏_{i=1}^{r'} L_i) · G` with `r' ≤ r`, pairwise disjoint ascribed variable sets
`V_G, X_1, ..., X_{r'}`, `L_i.IsValid`, `L_i.vars ⊆ X_i`, `|⋃ X_i| ≥ 800 * r`, and
`DependsOnlyOn G V_G`. -/
def IsRSimple {F : Type} [CommSemiring F] {n : Nat} (r : Nat)
    (P : MvPolynomial (Fin n) F) : Prop :=
  ∃ (c : F) (ls : List (Finset (Fin n) × RawLinForm F n))
    (V_G : Finset (Fin n)) (G : MvPolynomial (Fin n) F),
    ls.length ≤ r ∧
    (V_G :: ls.map Prod.fst).Pairwise Disjoint ∧
    (∀ q ∈ ls, q.2.IsValid ∧ q.2.vars ⊆ q.1) ∧
    800 * r ≤ (ls.foldr (fun (q : Finset (Fin n) × RawLinForm F n) acc => q.1 ∪ acc) ∅).card ∧
    DependsOnlyOn G V_G ∧
    P = MvPolynomial.C c * (ls.map fun q => q.2.eval).prod * G

/-- Monotonicity of `IsTProdOn` in `t` and `V`. -/
theorem IsTProdOn.mono {F : Type} [CommSemiring F] {n : Nat} {V V' : Finset (Fin n)} {t t' : Nat}
    {P : MvPolynomial (Fin n) F} (h : IsTProdOn V t P) (hV : V ⊆ V') (ht : t' ≤ t) :
    IsTProdOn V' t' P := by
  obtain ⟨c, ps, hlen, hpw, hmem, heq⟩ := h
  exact ⟨c, ps, le_trans ht hlen, hpw, fun q hq =>
    ⟨(hmem q hq).1.trans hV, (hmem q hq).2.1, (hmem q hq).2.2⟩, heq⟩

/-- Padding a `t₀`-product on `V₀ ⊆ V` with `|V \ V₀|` singleton constant factors `({v}, 1)`
boosts the factor count to `t₀ + |V \ V₀|` on `V`. -/
theorem IsTProdOn.boost_sdiff {F : Type} [CommSemiring F] {n : Nat} {V₀ V : Finset (Fin n)}
    {t₀ : Nat} {P : MvPolynomial (Fin n) F} (hV₀ : V₀ ⊆ V) (hP : IsTProdOn V₀ t₀ P) :
    IsTProdOn V (t₀ + (V \ V₀).card) P := by
  obtain ⟨c₁, ps₁, hlen₁, hpw₁, hmem₁, heq₁⟩ := hP
  let extra : List (Finset (Fin n) × MvPolynomial (Fin n) F) :=
    (V \ V₀).toList.map fun v => ({v}, 1)
  refine ⟨c₁, ps₁ ++ extra, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, extra, List.length_map, Finset.length_toList]; omega
  · rw [List.map_append, List.pairwise_append]
    refine ⟨hpw₁, ?_, ?_⟩
    · have hnd : (V \ V₀).toList.Nodup := Finset.nodup_toList _
      have hmap_ex : extra.map Prod.fst = (V \ V₀).toList.map fun v => ({v} : Finset (Fin n)) := by
        simp [extra, List.map_map]
      rw [hmap_ex, List.pairwise_map]
      exact hnd.imp fun {a b} hab => Finset.disjoint_singleton.mpr hab
    · intro X hX Y hY
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hX
      obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hY
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq₂
      rw [Finset.mem_toList] at hv
      exact Finset.disjoint_singleton_right.mpr fun hv1 =>
        (Finset.mem_sdiff.mp hv).2 ((hmem₁ q₁ hq₁).1 hv1)
  · intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact ⟨(hmem₁ q h1).1.trans hV₀, (hmem₁ q h1).2.1, (hmem₁ q h1).2.2⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
      rw [Finset.mem_toList] at hv
      exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hv).1,
        Finset.singleton_nonempty v, by simpa using dependsOnlyOn_C (1 : F) ({v} : Finset (Fin n))⟩
  · rw [List.map_append, List.prod_append, ← mul_assoc, ← heq₁]
    have hex1 : (extra.map Prod.snd).prod = 1 := by
      simp only [extra, List.map_map]; exact List.prod_eq_one fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    rw [hex1, mul_one]

/-- Every polynomial depending on `V₀` is trivially a `0`-product on `V₀`. -/
theorem isTProdOn_zero_of_dependsOnlyOn {F : Type} [CommSemiring F] {n : Nat}
    {V₀ : Finset (Fin n)} {P : MvPolynomial (Fin n) F} (hdep : DependsOnlyOn P V₀) :
    IsTProdOn V₀ 0 P := by
  by_cases hne : V₀.Nonempty
  · exact ⟨1, [(V₀, P)], by simp, by simp, fun q hq => by
      simp at hq; subst hq; exact ⟨Finset.Subset.refl _, hne, hdep⟩, by simp⟩
  · have hemp : V₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hc := eq_C_evalZeroScalar_of_dependsOnlyOn_empty (hemp ▸ hdep)
    exact ⟨evalZeroScalar P, [], by simp, by simp, (fun _ h => by cases h), by simpa using hc⟩

/-- Every valid `SumMLTree` term list evaluates inside its ambient variable set `V`. -/
private theorem list_rawProdML_eval_dependsOnlyOn {F : Type} [CommSemiring F] {n d : Nat}
    (ls : List (RawProdML F n d)) (V : Finset (Fin n))
    (h : ∀ t ∈ ls, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ V) :
    DependsOnlyOn (ls.map RawProdML.eval).sum V := by
  induction ls with
  | nil => simpa using dependsOnlyOn_zero (R := F) V
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h a List.mem_cons_self
      exact dependsOnlyOn_add (dependsOnlyOn_mono ha.2 (RawProdML.eval_dependsOnlyOn a ha.1))
        (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Predicate: every internal sum node inside a `RawProdML F n d` is nonempty (`p.1 ≠ []`). -/
def NonemptyInternalSums {F : Type} {n : Nat} : ∀ {d : Nat}, RawProdML F n d → Prop
  | 0, _ => True
  | _ + 1, (_, fs) => ∀ p ∈ fs, p.1 ≠ [] ∧ ∀ u ∈ p.1, NonemptyInternalSums u

/-- Remove any sub-product containing an empty internal sum (which evaluates to `0`). -/
def pruneZeroList {F : Type} {n : Nat} :
    ∀ {d : Nat}, List (RawProdML F n d) → List (RawProdML F n d)
  | 0, ts => ts
  | _ + 1, ts =>
      ts.filterMap fun (c, fs) =>
        let fs' := fs.map fun p => (pruneZeroList p.1, p.2)
        if fs'.any fun p => p.1.isEmpty then none else some (c, fs')

/-- `pruneZeroList` preserves validity, variable containment, `eval`, does not increase
`prodGateCount`, and ensures `NonemptyInternalSums`. -/
theorem pruneZeroList_spec {F : Type} [CommSemiring F] {n : Nat} :
    ∀ {d : Nat} (ts : List (RawProdML F n d)) (V : Finset (Fin n)),
      (∀ t ∈ ts, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ V) →
      (∀ t ∈ pruneZeroList ts, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ V ∧ NonemptyInternalSums t) ∧
      ((pruneZeroList ts).map prodGateCount).sum ≤ (ts.map prodGateCount).sum ∧
      ((pruneZeroList ts).map RawProdML.eval).sum = (ts.map RawProdML.eval).sum
  | 0, ts, V, hval => ⟨fun t ht => ⟨(hval t ht).1, (hval t ht).2, trivial⟩, le_rfl, rfl⟩
  | d + 1, ts, V, hval => by
      induction ts with
      | nil => exact ⟨(fun _ h => by cases h), by simp [pruneZeroList], by simp [pruneZeroList]⟩
      | cons a tl ih =>
          rcases a with ⟨c, fs⟩
          have ha := hval (c, fs) List.mem_cons_self
          have ihtl := ih fun t ht => hval t (List.mem_cons_of_mem _ ht)
          let fs' := fs.map fun p => (pruneZeroList p.1, p.2)
          have hfs'_snd : fs'.map Prod.snd = fs.map Prod.snd := by
            simp [fs', List.map_map]
          have hfs'_vars : RawProdML.vars (d := d + 1) (c, fs') = RawProdML.vars (d := d + 1) (c, fs) := by
            unfold RawProdML.vars
            clear * -
            induction fs with
            | nil => rfl
            | cons p r ihr => simp [fs', ihr]
          have hfs'_each : ∀ p ∈ fs,
              (∀ u ∈ pruneZeroList p.1, RawProdML.IsValid u ∧ RawProdML.vars u ⊆ p.2 ∧ NonemptyInternalSums u) ∧
              ((pruneZeroList p.1).map prodGateCount).sum ≤ (p.1.map prodGateCount).sum ∧
              ((pruneZeroList p.1).map RawProdML.eval).sum = (p.1.map RawProdML.eval).sum :=
            fun p hp => pruneZeroList_spec p.1 p.2 (ha.1.2 p hp).2
          have hfs'_eval : (fs'.map fun p => (p.1.map RawProdML.eval).sum).prod =
              (fs.map fun p => (p.1.map RawProdML.eval).sum).prod := by
            simp only [fs', List.map_map]
            refine congrArg List.prod (List.map_congr_left fun p hp => (hfs'_each p hp).2.2)
          have hfs'_cnt : (fs'.map fun p => (p.1.map prodGateCount).sum).sum ≤
              (fs.map fun p => (p.1.map prodGateCount).sum).sum := by
            simp only [fs', List.map_map]
            have haux : ∀ ls : List (List (RawProdML F n d) × Finset (Fin n)),
                (∀ p ∈ ls, ((pruneZeroList p.1).map prodGateCount).sum ≤ (p.1.map prodGateCount).sum) →
                (ls.map fun p => ((pruneZeroList p.1).map prodGateCount).sum).sum ≤
                  (ls.map fun p => (p.1.map prodGateCount).sum).sum := by
              intro ls; induction ls with
              | nil => intro _; simp
              | cons p r ihr =>
                  intro h; simp only [List.map_cons, List.sum_cons]
                  have := h p List.mem_cons_self; have := ihr fun q hq => h q (List.mem_cons_of_mem p hq); omega
            exact haux fs fun p hp => (hfs'_each p hp).2.1
          let head : RawProdML F n (d + 1) := (c, fs)
          let head' : RawProdML F n (d + 1) := (c, fs')
          have hcons_cnt : ∀ (x : RawProdML F n (d + 1)) (l : List (RawProdML F n (d + 1))),
              ((x :: l).map prodGateCount).sum = prodGateCount x + (l.map prodGateCount).sum :=
            fun _ _ => rfl
          have hcons_ev : ∀ (x : RawProdML F n (d + 1)) (l : List (RawProdML F n (d + 1))),
              ((x :: l).map RawProdML.eval).sum = RawProdML.eval x + (l.map RawProdML.eval).sum :=
            fun _ _ => rfl
          have hstep : pruneZeroList (head :: tl) =
              if (fs'.any fun p => p.1.isEmpty) = true then pruneZeroList tl
              else head' :: pruneZeroList tl := by
            unfold pruneZeroList
            simp only [List.filterMap_cons, head, head', fs']
            cases (fs'.any fun p => p.1.isEmpty) <;> rfl
          change (∀ t ∈ pruneZeroList (head :: tl), _) ∧
            ((pruneZeroList (head :: tl)).map prodGateCount).sum ≤ ((head :: tl).map prodGateCount).sum ∧
            ((pruneZeroList (head :: tl)).map RawProdML.eval).sum = ((head :: tl).map RawProdML.eval).sum
          rw [hstep]
          by_cases hemp : (fs'.any fun p => p.1.isEmpty) = true
          · simp only [hemp, ↓reduceIte]
            refine ⟨ihtl.1, ?_, ?_⟩
            · rw [hcons_cnt]; omega
            · rw [ihtl.2.2, hcons_ev]
              have hzero : RawProdML.eval head = 0 := by
                change MvPolynomial.C c * (fs.map fun p => (p.1.map RawProdML.eval).sum).prod = 0
                rw [← hfs'_eval]
                obtain ⟨p, hp, hp_emp⟩ := List.any_eq_true.mp hemp
                have hp_nil : p.1 = [] := List.isEmpty_iff.mp hp_emp
                have hmem0 : (0 : MvPolynomial (Fin n) F) ∈
                    fs'.map fun q => (q.1.map RawProdML.eval).sum :=
                  List.mem_map.mpr ⟨p, hp, by simp [hp_nil]⟩
                rw [List.prod_eq_zero hmem0, mul_zero]
              rw [hzero, zero_add]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | hmem
              · refine ⟨⟨?_, ?_⟩, hfs'_vars ▸ ha.2, ?_⟩
                · exact hfs'_snd ▸ ha.1.1
                · intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
                  exact ⟨(ha.1.2 p₀ hp₀).1, fun u hu =>
                    let h := (hfs'_each p₀ hp₀).1 u hu; ⟨h.1, h.2.1⟩⟩
                · intro p hp
                  have hne_p : p.1 ≠ [] := by
                    intro hnil
                    have htrue : (fs'.any fun q => q.1.isEmpty) = true :=
                      List.any_eq_true.mpr ⟨p, hp, by simp [hnil]⟩
                    exact hemp htrue
                  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
                  exact ⟨hne_p, fun u hu => ((hfs'_each p₀ hp₀).1 u hu).2.2⟩
              · exact ihtl.1 t hmem
            · rw [hcons_cnt head', hcons_cnt head]
              have hhead_cnt : prodGateCount head' ≤ prodGateCount head := by
                change 1 + (fs'.map fun p => (p.1.map prodGateCount).sum).sum ≤
                  1 + (fs.map fun p => (p.1.map prodGateCount).sum).sum
                omega
              omega
            · rw [hcons_ev head', hcons_ev head, ihtl.2.2]
              congr 1
              change MvPolynomial.C c * (fs'.map fun p => (p.1.map RawProdML.eval).sum).prod =
                MvPolynomial.C c * (fs.map fun p => (p.1.map RawProdML.eval).sum).prod
              rw [hfs'_eval]

/-- Predicate on a `SumMLTree` term list: some layer-2 (`d = 0`) node satisfies `Pred`. -/
def HasBadLayer2 {F : Type} {n : Nat} (Pred : RawProdML F n 0 → Finset (Fin n) → Prop) :
    ∀ {d : Nat}, RawProdML F n d → Finset (Fin n) → Prop
  | 0, b, V_par => Pred b V_par
  | _ + 1, (_, fs), _ => ∃ p ∈ fs, ∃ t ∈ p.1, HasBadLayer2 Pred t p.2

/-- **One-Hole Layer-2 Extraction (`CLS '19` Lemma 6):**
if a valid `SumMLTree` term list `ts` (contained in `V`) contains a layer-2 node `b` with parent
variable set `V_par` satisfying `Pred b V_par`, then `ts.eval = A * b.eval + ts'.eval` where
`DependsOnlyOn A V_A`, `Disjoint V_A V_par`, `V_A ⊆ V`, `V_par ⊆ V`, `ts'` stays valid inside `V`,
and `(ts'.map prodGateCount).sum < (ts.map prodGateCount).sum`. -/
theorem cls_lemma6_extract_list {F : Type} [CommSemiring F] {n : Nat}
    (Pred : RawProdML F n 0 → Finset (Fin n) → Prop) :
    ∀ {d : Nat} (ts : List (RawProdML F n d)) (V : Finset (Fin n)),
      (∀ t ∈ ts, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ V) →
      (∃ t ∈ ts, HasBadLayer2 Pred t V) →
      ∃ (b : RawProdML F n 0) (V_par V_A : Finset (Fin n)) (A : MvPolynomial (Fin n) F)
        (ts' : List (RawProdML F n d)),
        RawProdML.IsValid b ∧
        Pred b V_par ∧ RawProdML.vars b ⊆ V_par ∧ V_par ⊆ V ∧
        V_A ⊆ V ∧ Disjoint V_A V_par ∧ DependsOnlyOn A V_A ∧
        (∀ t ∈ ts', RawProdML.IsValid t ∧ RawProdML.vars t ⊆ V) ∧
        (ts'.map prodGateCount).sum < (ts.map prodGateCount).sum ∧
        (ts.map RawProdML.eval).sum = A * b.eval + (ts'.map RawProdML.eval).sum
  | 0, ts, V, hval, hex => by
      induction ts with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons a tl ih =>
          by_cases ha : Pred a V
          · have hav := hval a List.mem_cons_self
            refine ⟨a, V, ∅, 1, tl, hav.1, ha, hav.2, Finset.Subset.refl V,
              Finset.empty_subset V, Finset.disjoint_empty_left V,
              by simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n)),
              fun t ht => hval t (List.mem_cons_of_mem a ht), ?_, ?_⟩
            · simp [prodGateCount]
            · simp
          · have hex_tl : ∃ t ∈ tl, HasBadLayer2 Pred t V := by
              obtain ⟨t, ht, hbad⟩ := hex
              rcases List.mem_cons.mp ht with hEq | hmem
              · exact absurd (hEq ▸ hbad) ha
              · exact ⟨t, hmem, hbad⟩
            obtain ⟨b, V_par, V_A, A, tl', hb1, hP, hbsub, hVp, hVA, hdisj, hdepA,
              hval', hlt, heval⟩ :=
              ih (fun t ht => hval t (List.mem_cons_of_mem a ht)) hex_tl
            refine ⟨b, V_par, V_A, A, a :: tl', hb1, hP, hbsub, hVp, hVA, hdisj, hdepA, ?_, ?_, ?_⟩
            · intro t ht; rcases List.mem_cons.mp ht with hEq | hmem
              · exact hEq ▸ hval a List.mem_cons_self
              · exact hval' t hmem
            · simp only [List.map_cons, List.sum_cons]; omega
            · simp only [List.map_cons, List.sum_cons, heval]; ring
  | d + 1, ts, V, hval, hex => by
      induction ts with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons a tl ih =>
          by_cases ha : HasBadLayer2 Pred a V
          · rcases a with ⟨c, fs⟩
            have hav := hval (c, fs) List.mem_cons_self
            have hsplit_fs : ∀ (gs : List (List (RawProdML F n d) × Finset (Fin n))),
                (gs.map Prod.snd).Pairwise Disjoint →
                (∀ p ∈ gs, p.2.Nonempty ∧
                  ∀ t ∈ p.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ p.2) →
                (∃ p ∈ gs, ∃ t ∈ p.1, HasBadLayer2 Pred t p.2) →
                ∃ (b : RawProdML F n 0) (V_par V_A : Finset (Fin n)) (A : MvPolynomial (Fin n) F)
                  (gs' : List (List (RawProdML F n d) × Finset (Fin n))),
                  RawProdML.IsValid b ∧
                  Pred b V_par ∧ RawProdML.vars b ⊆ V_par ∧
                  V_par ⊆ gs.foldr (fun p acc => p.2 ∪ acc) ∅ ∧
                  V_A ⊆ gs.foldr (fun p acc => p.2 ∪ acc) ∅ ∧
                  Disjoint V_A V_par ∧ DependsOnlyOn A V_A ∧
                  gs'.map Prod.snd = gs.map Prod.snd ∧
                  (∀ p ∈ gs', p.2.Nonempty ∧ ∀ t ∈ p.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ p.2) ∧
                  (gs'.map fun p => (p.1.map prodGateCount).sum).sum <
                    (gs.map fun p => (p.1.map prodGateCount).sum).sum ∧
                  (gs.map fun p => (p.1.map RawProdML.eval).sum).prod =
                    A * b.eval + (gs'.map fun p => (p.1.map RawProdML.eval).sum).prod := by
              intro gs; induction gs with
              | nil => intro _ _ h; obtain ⟨_, hp, _⟩ := h; cases hp
              | cons p rest ihg =>
                  intro hpw hgood hex_g
                  obtain ⟨hp_disj, hrest_pw⟩ := List.pairwise_cons.mp hpw
                  have hpg := hgood p List.mem_cons_self
                  let Urest := rest.foldr (fun q acc => q.2 ∪ acc) ∅
                  have hdisj_p_rest : Disjoint p.2 Urest := by
                    rw [Finset.disjoint_left]; intro v hvp hvu
                    obtain ⟨q, hq, hvq⟩ := (mem_foldr_union_iff' Prod.snd rest v).mp hvu
                    exact Finset.disjoint_left.mp (hp_disj q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)) hvp hvq
                  have hdep_rest : DependsOnlyOn (rest.map fun q => (q.1.map RawProdML.eval).sum).prod Urest := by
                    have haux : ∀ ls : List (List (RawProdML F n d) × Finset (Fin n)),
                        (∀ q ∈ ls, ∀ t ∈ q.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ q.2) →
                        DependsOnlyOn (ls.map fun q => (q.1.map RawProdML.eval).sum).prod
                          (ls.foldr (fun q acc => q.2 ∪ acc) ∅) := by
                      intro ls; induction ls with
                      | nil => intro _; simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n))
                      | cons q r ihr =>
                          intro hg; simp only [List.map_cons, List.prod_cons, List.foldr_cons]
                          exact dependsOnlyOn_mul (list_rawProdML_eval_dependsOnlyOn q.1 q.2 (hg q List.mem_cons_self))
                            (ihr fun w hw => hg w (List.mem_cons_of_mem q hw))
                    exact haux rest fun q hq => (hgood q (List.mem_cons_of_mem p hq)).2
                  by_cases hp_bad : ∃ t ∈ p.1, HasBadLayer2 Pred t p.2
                  · obtain ⟨b, V_par, V_A0, A0, ls', hb1, hP, hbsub, hVp, hVA0, hdisj0, hdepA0,
                      hval', hlt', heval'⟩ := cls_lemma6_extract_list Pred p.1 p.2 hpg.2 hp_bad
                    refine ⟨b, V_par, V_A0 ∪ Urest,
                      A0 * (rest.map fun q => (q.1.map RawProdML.eval).sum).prod,
                      (ls', p.2) :: rest, hb1, hP, hbsub,
                      hVp.trans Finset.subset_union_left,
                      Finset.union_subset (hVA0.trans Finset.subset_union_left) Finset.subset_union_right,
                      Finset.disjoint_union_left.mpr ⟨hdisj0, hdisj_p_rest.symm.mono_right hVp⟩,
                      dependsOnlyOn_mul hdepA0 hdep_rest, by simp, ?_, ?_, ?_⟩
                    · intro q hq
                      rcases List.mem_cons.mp hq with rfl | hmem
                      · exact ⟨hpg.1, hval'⟩
                      · exact hgood q (List.mem_cons_of_mem p hmem)
                    · simp only [List.map_cons, List.sum_cons]; omega
                    · simp only [List.map_cons, List.prod_cons, heval']; ring
                  · have hex_rest : ∃ q ∈ rest, ∃ t ∈ q.1, HasBadLayer2 Pred t q.2 := by
                      obtain ⟨q, hq, ht⟩ := hex_g
                      rcases List.mem_cons.mp hq with rfl | hmem
                      · exact absurd ht hp_bad
                      · exact ⟨q, hmem, ht⟩
                    obtain ⟨b, V_par, V_A1, A1, rest', hb1, hP, hbsub, hVp, hVA1, hdisj1, hdepA1,
                      hsnd', hgood', hlt', heval'⟩ :=
                      ihg hrest_pw (fun q hq => hgood q (List.mem_cons_of_mem p hq)) hex_rest
                    have hdep_p : DependsOnlyOn (p.1.map RawProdML.eval).sum p.2 :=
                      list_rawProdML_eval_dependsOnlyOn p.1 p.2 hpg.2
                    refine ⟨b, V_par, p.2 ∪ V_A1, (p.1.map RawProdML.eval).sum * A1,
                      p :: rest', hb1, hP, hbsub,
                      hVp.trans Finset.subset_union_right,
                      Finset.union_subset Finset.subset_union_left (hVA1.trans Finset.subset_union_right),
                      Finset.disjoint_union_left.mpr ⟨hdisj_p_rest.mono_right hVp, hdisj1⟩,
                      dependsOnlyOn_mul hdep_p hdepA1, by simp [hsnd'], ?_, ?_, ?_⟩
                    · intro q hq
                      rcases List.mem_cons.mp hq with rfl | hmem
                      · exact hpg
                      · exact hgood' q hmem
                    · simp only [List.map_cons, List.sum_cons]; omega
                    · simp only [List.map_cons, List.prod_cons, heval']; ring
            obtain ⟨b, V_par, V_A, A, fs', hb1, hP, hbsub, hVp, hVA, hdisj, hdepA,
              hsnd', hgood', hlt', heval'⟩ := hsplit_fs fs hav.1.1 hav.1.2 ha
            have hvars_eq : RawProdML.vars (d := d + 1) (c, fs') = RawProdML.vars (d := d + 1) (c, fs) := by
              unfold RawProdML.vars
              have hfold : ∀ (l₁ l₂ : List (List (RawProdML F n d) × Finset (Fin n))),
                  l₁.map Prod.snd = l₂.map Prod.snd →
                  l₁.foldr (fun p acc => p.2 ∪ acc) ∅ = l₂.foldr (fun p acc => p.2 ∪ acc) ∅ := by
                intro l₁; induction l₁ with
                | nil => intro l₂ h; cases l₂ <;> simp at h ⊢
                | cons x r₁ ihr =>
                    intro l₂ h; cases l₂ with
                    | nil => simp at h
                    | cons y r₂ =>
                        simp only [List.map_cons, List.cons.injEq] at h
                        simp only [List.foldr_cons, h.1, ihr r₂ h.2]
              exact hfold fs' fs hsnd'
            have hfs'_val : RawProdML.IsValid (d := d + 1) (c, fs') := ⟨hsnd' ▸ hav.1.1, hgood'⟩
            have hfs_sub : fs.foldr (fun p acc => p.2 ∪ acc) ∅ ⊆ V := hav.2
            refine ⟨b, V_par, V_A, MvPolynomial.C c * A, (c, fs') :: tl, hb1, hP, hbsub,
              hVp.trans hfs_sub, hVA.trans hfs_sub, hdisj,
              (by simpa [Finset.union_idempotent] using dependsOnlyOn_mul (dependsOnlyOn_C c V_A) hdepA),
              ?_, ?_, ?_⟩
            · intro t ht; rcases List.mem_cons.mp ht with rfl | hm
              · exact ⟨hfs'_val, hvars_eq ▸ hav.2⟩
              · exact hval t (List.mem_cons_of_mem _ hm)
            · change prodGateCount (d := d + 1) (c, fs') + (tl.map prodGateCount).sum <
                prodGateCount (d := d + 1) (c, fs) + (tl.map prodGateCount).sum
              have hlt_head : prodGateCount (d := d + 1) (c, fs') < prodGateCount (d := d + 1) (c, fs) := by
                change 1 + (fs'.map fun p => (p.1.map prodGateCount).sum).sum <
                  1 + (fs.map fun p => (p.1.map prodGateCount).sum).sum
                omega
              omega
            · change RawProdML.eval (d := d + 1) (c, fs) + (tl.map RawProdML.eval).sum =
                MvPolynomial.C c * A * b.eval +
                  (RawProdML.eval (d := d + 1) (c, fs') + (tl.map RawProdML.eval).sum)
              have hev_head : RawProdML.eval (d := d + 1) (c, fs) =
                  MvPolynomial.C c * A * b.eval + RawProdML.eval (d := d + 1) (c, fs') := by
                change MvPolynomial.C c * (fs.map fun p => (p.1.map RawProdML.eval).sum).prod =
                  MvPolynomial.C c * A * b.eval +
                    MvPolynomial.C c * (fs'.map fun p => (p.1.map RawProdML.eval).sum).prod
                rw [heval']; ring
              rw [hev_head]; ring
          · have hex_tl : ∃ t ∈ tl, HasBadLayer2 Pred t V := by
              obtain ⟨t, ht, hbad⟩ := hex
              rcases List.mem_cons.mp ht with hEq | hmem
              · exact absurd (hEq ▸ hbad) ha
              · exact ⟨t, hmem, hbad⟩
            obtain ⟨b, V_par, V_A, A, tl', hb1, hP, hbsub, hVp, hVA, hdisj, hdepA,
              hval', hlt, heval⟩ :=
              ih (fun t ht => hval t (List.mem_cons_of_mem a ht)) hex_tl
            refine ⟨b, V_par, V_A, A, a :: tl', hb1, hP, hbsub, hVp, hVA, hdisj, hdepA, ?_, ?_, ?_⟩
            · intro t ht; rcases List.mem_cons.mp ht with hEq | hm
              · exact hEq ▸ hval a List.mem_cons_self
              · exact hval' t hm
            · simp only [List.map_cons, List.sum_cons]; omega
            · simp only [List.map_cons, List.sum_cons, heval]; ring

/-- Discrete AM–GM key step for `CLS '19` Lemma 16: for real `x ≥ 1`, `k ≥ 1`, `m ≥ 1`,
`(m + 1) * (x ^ (1 / (m + 1)) - 1) ≤ m * ((x / k) ^ (1 / m) - 1) + (k - 1)` when `k ≤ x`,
and `(m + 1) * (x ^ (1 / (m + 1)) - 1) ≤ k - 1` when `x ≤ k`. -/
theorem cls_amgm_step {m : Nat} (hm : 1 ≤ m) {x k : ℝ} (hx : 1 ≤ x) (hk : 1 ≤ k) :
    (k ≤ x → ((m + 1 : Nat) : ℝ) * (x ^ (1 / ((m + 1 : Nat) : ℝ)) - 1) ≤
      (m : ℝ) * ((x / k) ^ (1 / (m : ℝ)) - 1) + (k - 1)) ∧
    (x ≤ k → ((m + 1 : Nat) : ℝ) * (x ^ (1 / ((m + 1 : Nat) : ℝ)) - 1) ≤ k - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_eq : ((m + 1 : Nat) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  constructor
  · intro hkx
    let a : ℝ := (x / k) ^ (1 / (m : ℝ))
    have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
    have hk_nn : 0 ≤ k := by linarith
    have hw1 : 0 ≤ (m : ℝ) / ((m + 1 : Nat) : ℝ) := by positivity
    have hw2 : 0 ≤ 1 / ((m + 1 : Nat) : ℝ) := by positivity
    have hsum : (m : ℝ) / ((m + 1 : Nat) : ℝ) + 1 / ((m + 1 : Nat) : ℝ) = 1 := by
      rw [← add_div, hm1_eq, div_self (by positivity)]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha_nn hk_nn hsum
    have hgeom : a ^ ((m : ℝ) / ((m + 1 : Nat) : ℝ)) * k ^ (1 / ((m + 1 : Nat) : ℝ)) =
        x ^ (1 / ((m + 1 : Nat) : ℝ)) := by
      dsimp only [a]
      rw [← Real.rpow_mul (by positivity : 0 ≤ x / k)]
      have hexp : 1 / (m : ℝ) * ((m : ℝ) / ((m + 1 : Nat) : ℝ)) = 1 / ((m + 1 : Nat) : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      rw [hexp, ← Real.mul_rpow (by positivity) hk_nn, div_mul_cancel₀ x (by linarith)]
    rw [hgeom] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (le_of_lt hm1_pos)
    have hrhs : ((m + 1 : Nat) : ℝ) *
        ((m : ℝ) / ((m + 1 : Nat) : ℝ) * a + 1 / ((m + 1 : Nat) : ℝ) * k) = (m : ℝ) * a + k := by
      field_simp [ne_of_gt hm1_pos]
    rw [hrhs] at hmul
    linarith [hm1_eq]
  · intro hxk
    let u : ℝ := x ^ (1 / ((m + 1 : Nat) : ℝ))
    have hu1 : 1 ≤ u := Real.one_le_rpow hx (by positivity)
    have hupow : u ^ (m + 1) = x := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x)]
      have h1 : 1 / ((m + 1 : Nat) : ℝ) * ((m + 1 : Nat) : ℝ) = 1 :=
        one_div_mul_cancel (ne_of_gt hm1_pos)
      rw [h1, Real.rpow_one]
    have hbern : 1 + ((m + 1 : Nat) : ℝ) * (u - 1) ≤ u ^ (m + 1) := by
      have := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ u by linarith) (m + 1)
      simpa using this
    rw [hupow] at hbern
    linarith

/-- Elementary 1-Lipschitz bound for the AM–GM target function: for `m ≥ 1`, `p ≥ 1`, `a ≤ b`,
`p ≤ b`, increasing `|V|` from `a` to `b` increases `m * ((|V| / p)^(1/m) - 1)` by at most `b - a`. -/
private theorem cls_amgm_lip {m p a b : Nat} (hm : 1 ≤ m) (hp : 1 ≤ p) (hab : a ≤ b) (hpb : p ≤ b) :
    (m : ℝ) * (((b : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ)) - 1) ≤
      (if p ≤ a then (m : ℝ) * (((a : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ)) - 1) else 0) +
        ((b - a : Nat) : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsub_r : ((b - a : Nat) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hsub_r]
  split_ifs with hpa
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_ge_p : (1 : ℝ) ≤ (a : ℝ) / (p : ℝ) := by
      rw [one_le_div (by linarith)]; exact_mod_cast hpa
    let r := ((b : ℝ) / (a : ℝ)) ^ (1 / (m : ℝ))
    have hr1 : 1 ≤ r :=
      Real.one_le_rpow (by rw [one_le_div ha_pos]; exact_mod_cast hab) (by positivity)
    have hrpow : r ^ m = (b : ℝ) / (a : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (b : ℝ) / (a : ℝ))]
      have h1 : 1 / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (by positivity)
      rw [h1, Real.rpow_one]
    have hbern : 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
      have := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ r by linarith) m
      simpa using this
    have hr_le : (m : ℝ) * (r - 1) ≤ ((b : ℝ) - (a : ℝ)) / (a : ℝ) := by
      rw [hrpow] at hbern
      have : (b : ℝ) / (a : ℝ) - 1 = ((b : ℝ) - (a : ℝ)) / (a : ℝ) := by
        field_simp [ne_of_gt ha_pos]
      linarith
    have hfac : ((b : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ)) =
        ((a : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ)) * r := by
      dsimp only [r]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [ne_of_gt ha_pos]
    have ha_rpow_le : ((a : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ)) ≤ (a : ℝ) / (p : ℝ) := by
      calc ((a : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ))
          ≤ ((a : ℝ) / (p : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ha_ge_p (div_le_one_of_le₀ hm1 (by positivity))
        _ = (a : ℝ) / (p : ℝ) := Real.rpow_one _
    have hmul_le : ((a : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ)) * ((m : ℝ) * (r - 1)) ≤
        ((a : ℝ) / (p : ℝ)) * (((b : ℝ) - (a : ℝ)) / (a : ℝ)) :=
      mul_le_mul ha_rpow_le hr_le (by nlinarith) (by positivity)
    have hsimp1 : ((a : ℝ) / (p : ℝ)) * (((b : ℝ) - (a : ℝ)) / (a : ℝ)) =
        ((b : ℝ) - (a : ℝ)) / (p : ℝ) := by field_simp [ne_of_gt ha_pos]
    have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hdiv_le : ((b : ℝ) - (a : ℝ)) / (p : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
      div_le_self (by linarith) hp1
    rw [hfac]; nlinarith
  · let r := ((b : ℝ) / (p : ℝ)) ^ (1 / (m : ℝ))
    have hr1 : 1 ≤ r :=
      Real.one_le_rpow (by rw [one_le_div (by linarith)]; exact_mod_cast hpb) (by positivity)
    have hrpow : r ^ m = (b : ℝ) / (p : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (b : ℝ) / (p : ℝ))]
      have h1 : 1 / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (by positivity)
      rw [h1, Real.rpow_one]
    have hbern : 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
      have := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ r by linarith) m
      simpa using this
    have hbp_le : (b : ℝ) / (p : ℝ) - 1 ≤ (b : ℝ) - (p : ℝ) := by
      have hpne : (p : ℝ) ≠ 0 := by linarith
      have h1 : (b : ℝ) / (p : ℝ) - 1 = ((b : ℝ) - (p : ℝ)) / (p : ℝ) := by field_simp [hpne]
      have hpb_r : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast hpb
      rw [h1]
      exact div_le_self (by linarith) hp1
    have hap : (a : ℝ) < (p : ℝ) := by exact_mod_cast (not_le.mp hpa)
    linarith

/-- Predicate: every layer-3 sum node in a `RawProdML F n d` (`d ≥ 1`) has variable set size `≤ p`. -/
def Layer3CardLe {F : Type} {n : Nat} (p : Nat) : ∀ {d : Nat}, RawProdML F n d → Prop
  | 0, _ => True
  | 1, (_, fs) => ∀ q ∈ fs, q.2.card ≤ p
  | _ + 2, (_, fs) => ∀ q ∈ fs, ∀ t ∈ q.1, Layer3CardLe p t

/-- **Discrete AM–GM Product Decomposition (`CLS '19` Lemma 16):**
for every `d ≥ 1` (`Δ = d + 1 ≥ 2`), `p ≥ 1`, and every valid `t : RawProdML F n d` whose layer-3
sum nodes all satisfy `|V_q| ≤ p` and whose variable set satisfies `|t.vars| ≥ p`, `t.eval`
decomposes as the sum of `≤ prodGateCount t` polynomials each `IsTProdOn t.vars T` with
`T = Nat.floor ((d : ℝ) * (((t.vars.card : ℝ) / (p : ℝ)) ^ (1 / (d : ℝ)) - 1))`. -/
theorem cls_lemma16_amgm {F : Type} [CommSemiring F] {n p : Nat} (hp : 1 ≤ p) :
    ∀ {d : Nat}, 1 ≤ d →
      ∀ (t : RawProdML F n d),
        RawProdML.IsValid t → Layer3CardLe p t → p ≤ t.vars.card →
        ∃ gs : List (MvPolynomial (Fin n) F),
          gs.length ≤ prodGateCount t ∧
          t.eval = gs.sum ∧
          ∀ g ∈ gs, IsTProdOn t.vars
            (Nat.floor ((d : ℝ) * (((t.vars.card : ℝ) / (p : ℝ)) ^ (1 / (d : ℝ)) - 1))) g := by
  intro d hd
  induction d with
  | zero => omega
  | succ m ih =>
      intro t ht hl3 hcard
      rcases t with ⟨c, fs⟩
      have hcard_sum : (RawProdML.vars (d := m + 1) (c, fs)).card = (fs.map fun q => q.2.card).sum := by
        unfold RawProdML.vars
        have haux : ∀ ls : List (List (RawProdML F n m) × Finset (Fin n)),
            (ls.map Prod.snd).Pairwise Disjoint →
            (ls.foldr (fun (q : List (RawProdML F n m) × Finset (Fin n)) acc => q.2 ∪ acc) ∅).card =
              (ls.map fun q => q.2.card).sum := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons q r ihr =>
              intro hpw; obtain ⟨hq, hr⟩ := List.pairwise_cons.mp hpw
              simp only [List.map_cons, List.foldr_cons, List.sum_cons]
              have hdisj : Disjoint q.2 (r.foldr (fun w acc => w.2 ∪ acc) ∅) := by
                rw [Finset.disjoint_left]; intro v hvq hvr
                obtain ⟨w, hw, hvw⟩ := (mem_foldr_union_iff' Prod.snd r v).mp hvr
                exact Finset.disjoint_left.mp (hq w.2 (List.mem_map.mpr ⟨w, hw, rfl⟩)) hvq hvw
              rw [Finset.card_union_of_disjoint hdisj, ihr hr]
        exact haux fs ht.1
      cases m with
      | zero =>
          have hsum_le : (fs.map fun q => q.2.card).sum ≤ fs.length * p := by
            have haux : ∀ ls : List (List (RawProdML F n 0) × Finset (Fin n)),
                (∀ q ∈ ls, q.2.card ≤ p) → (ls.map fun q => q.2.card).sum ≤ ls.length * p := by
              intro ls; induction ls with
              | nil => intro _; simp
              | cons q r ihr =>
                  intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  have := h q List.mem_cons_self; have := ihr fun w hw => h w (List.mem_cons_of_mem q hw); omega
            exact haux fs hl3
          have hT_le : Nat.floor (((1 : Nat) : ℝ) *
              ((((RawProdML.vars (d := 1) (c, fs)).card : ℝ) / (p : ℝ)) ^ (1 / ((1 : Nat) : ℝ)) - 1)) ≤
              fs.length := by
            have hreal : ((RawProdML.vars (d := 1) (c, fs)).card : ℝ) / (p : ℝ) ≤ (fs.length : ℝ) := by
              rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
              exact_mod_cast (hcard_sum ▸ hsum_le)
            refine Nat.floor_le_of_le ?_
            simp only [Nat.cast_one, div_one, Real.rpow_one, one_mul]; linarith
          refine ⟨[RawProdML.eval (d := 1) (c, fs)], by simp [prodGateCount], by simp, fun g hg => ?_⟩
          simp only [List.mem_singleton] at hg; subst hg
          refine ⟨c, fs.map fun q => (q.2, (q.1.map RawProdML.eval).sum), ?_, ?_, ?_, ?_⟩
          · simp only [List.length_map]; exact hT_le
          · have : (fs.map fun q => (q.2, (q.1.map RawProdML.eval).sum)).map Prod.fst = fs.map Prod.snd := by
              rw [List.map_map]; rfl
            rw [this]; exact ht.1
          · intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            have hsub : q₀.2 ⊆ RawProdML.vars (d := 1) (c, fs) := fun v hv =>
              (mem_foldr_union_iff' Prod.snd fs v).mpr ⟨q₀, hq₀, hv⟩
            exact ⟨hsub, (ht.2 q₀ hq₀).1, list_rawProdML_eval_dependsOnlyOn q₀.1 q₀.2 (ht.2 q₀ hq₀).2⟩
          · simp [RawProdML.eval, List.map_map]; rfl
      | succ m' =>
          have hm_pos : 1 ≤ m' + 1 := by omega
          have hfs_pos : 0 < fs.length := by
            by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
            have hnil : fs = [] := List.eq_nil_of_length_eq_zero h0
            rw [hnil] at hcard_sum
            simp only [RawProdML.vars, List.foldr_nil, Finset.card_empty, List.map_nil, List.sum_nil] at hcard_sum
            have h0c : (RawProdML.vars (d := m' + 2) (c, fs)).card = 0 := by rw [hnil]; simp [RawProdML.vars]
            omega
          have hex_max : ∃ idx : Fin fs.length,
              (RawProdML.vars (d := m' + 2) (c, fs)).card ≤ fs.length * (fs[idx].2.card) := by
            by_contra hnone; push Not at hnone
            have hsum_eq : (fs.map fun q => q.2.card).sum = ∑ i : Fin fs.length, fs[i].2.card := by
              have haux : ∀ (ls : List (List (RawProdML F n (m' + 1)) × Finset (Fin n))),
                  (ls.map fun q => q.2.card).sum = ∑ i : Fin ls.length, ls[i].2.card := by
                intro ls; induction ls with
                | nil => simp
                | cons a r ihr => simp [Fin.sum_univ_succ, ihr]
              exact haux fs
            have hmul_sum : fs.length * (fs.map fun q => q.2.card).sum <
                fs.length * (RawProdML.vars (d := m' + 2) (c, fs)).card := by
              rw [hsum_eq, Finset.mul_sum]
              have hne_u : (Finset.univ : Finset (Fin fs.length)).Nonempty :=
                Finset.univ_nonempty_iff.mpr ⟨⟨0, hfs_pos⟩⟩
              calc ∑ i : Fin fs.length, fs.length * fs[i].2.card
                  < ∑ _i : Fin fs.length, (RawProdML.vars (d := m' + 2) (c, fs)).card :=
                    Finset.sum_lt_sum_of_nonempty hne_u fun i _ => hnone i
                _ = fs.length * (RawProdML.vars (d := m' + 2) (c, fs)).card := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [hcard_sum] at hmul_sum; omega
          obtain ⟨idx, hidx_ge⟩ := hex_max
          let q₀ := fs[idx]
          let rest := fs.eraseIdx idx.val
          have hfs_perm : fs.Perm (q₀ :: rest) := by
            have haux : ∀ (ls : List (List (RawProdML F n (m' + 1)) × Finset (Fin n)))
                (k : Nat) (hk : k < ls.length), ls.Perm (ls[k] :: ls.eraseIdx k) := by
              intro ls; induction ls with
              | nil => intro k hk; simp at hk
              | cons a r ihr =>
                  intro k hk; cases k with
                  | zero => simp
                  | succ k' =>
                      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
                      exact ((ihr k' (by simpa using hk)).cons a).trans (List.Perm.swap _ _ _)
            exact haux fs idx.val idx.isLt
          have hq₀_mem : q₀ ∈ fs := List.getElem_mem idx.isLt
          have hrest_sub : ∀ q ∈ rest, q ∈ fs := fun q hq => List.mem_of_mem_eraseIdx hq
          have hrest_len : rest.length = fs.length - 1 := by simp [rest, List.length_eraseIdx, idx.isLt]
          have hrest_pw : (rest.map Prod.snd).Pairwise Disjoint := by
            have hpw' := ht.1
            rw [List.pairwise_iff_getElem] at hpw' ⊢
            simp only [List.length_map, List.getElem_map] at hpw'
            intro i j hi hj hij
            simp only [List.length_map, rest, List.length_eraseIdx, idx.isLt, ↓reduceIte] at hi hj
            simp only [List.getElem_map, rest, List.getElem_eraseIdx]
            split_ifs with h1 h2
            · exact hpw' i j (by omega) (by omega) hij
            · exact hpw' i (j + 1) (by omega) (by omega) (by omega)
            · omega
            · exact hpw' (i + 1) (j + 1) (by omega) (by omega) (by omega)
          have hdisj_q₀_rest : ∀ q ∈ rest, Disjoint q₀.2 q.2 := by
            intro q hq
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
            have hpw' := ht.1
            rw [List.pairwise_iff_getElem] at hpw'
            simp only [List.length_map, List.getElem_map] at hpw'
            simp only [rest, List.length_eraseIdx, idx.isLt, ↓reduceIte] at hj
            simp only [rest, List.getElem_eraseIdx]
            split_ifs with hlt
            · exact (hpw' j idx.val (by omega) idx.isLt hlt).symm
            · exact hpw' idx.val (j + 1) idx.isLt (by omega) (by omega)
          let restPs : List (Finset (Fin n) × MvPolynomial (Fin n) F) :=
            rest.map fun q => (q.2, (q.1.map RawProdML.eval).sum)
          have hrestPs_good : ∀ r ∈ restPs, r.1 ⊆ RawProdML.vars (d := m' + 2) (c, fs) ∧
              r.1.Nonempty ∧ DependsOnlyOn r.2 r.1 ∧ Disjoint q₀.2 r.1 := by
            intro r hr
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            have hqfs := hrest_sub q hq
            have hqsub : q.2 ⊆ RawProdML.vars (d := m' + 2) (c, fs) := fun v hv =>
              (mem_foldr_union_iff' Prod.snd fs v).mpr ⟨q, hqfs, hv⟩
            exact ⟨hqsub, (ht.2 q hqfs).1, list_rawProdML_eval_dependsOnlyOn q.1 q.2 (ht.2 q hqfs).2,
              hdisj_q₀_rest q hq⟩
          have hrest_prod : RawProdML.eval (d := m' + 2) (c, fs) =
              MvPolynomial.C c * (q₀.1.map RawProdML.eval).sum * (restPs.map Prod.snd).prod := by
            change MvPolynomial.C c * (fs.map fun q => (q.1.map RawProdML.eval).sum).prod = _
            have hpm := (hfs_perm.map fun q => (q.1.map RawProdML.eval).sum).prod_eq
            rw [hpm]; simp only [List.map_cons, List.prod_cons, restPs, List.map_map]
            simp only [Function.comp_def]; ring
          let T_target := Nat.floor (((m' + 2 : Nat) : ℝ) *
            ((((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) / (p : ℝ)) ^
              (1 / ((m' + 2 : Nat) : ℝ)) - 1))
          have hN_ge_p : (1 : ℝ) ≤ ((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) / (p : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hcard
          have hk_ge1 : (1 : ℝ) ≤ (fs.length : ℝ) := by exact_mod_cast hfs_pos
          have hamgm := cls_amgm_step (m := m' + 1) hm_pos hN_ge_p hk_ge1
          by_cases hkx : (fs.length : ℝ) ≤ ((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) / (p : ℝ)
          · have hq0_ge_p : p ≤ q₀.2.card := by
              have h1 : (fs.length : ℝ) * (p : ℝ) ≤ ((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) :=
                (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp hkx
              have h2 : ((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) ≤ (fs.length : ℝ) * (q₀.2.card : ℝ) := by
                exact_mod_cast hidx_ge
              have h3 : (p : ℝ) ≤ (q₀.2.card : ℝ) := by nlinarith
              exact_mod_cast h3
            let T' := Nat.floor (((m' + 1 : Nat) : ℝ) *
              (((q₀.2.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) - 1))
            have hT_le_add : T_target ≤ T' + rest.length := by
              have hstep := hamgm.1 hkx
              have hratio : ((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) / (p : ℝ) / (fs.length : ℝ) ≤
                  (q₀.2.card : ℝ) / (p : ℝ) := by
                rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                have hidx_r : ((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) ≤
                    (fs.length : ℝ) * (q₀.2.card : ℝ) := by exact_mod_cast hidx_ge
                nlinarith
              have hrpow_le : (((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) / (p : ℝ) / (fs.length : ℝ)) ^
                  (1 / ((m' + 1 : Nat) : ℝ)) ≤
                  ((q₀.2.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hratio (by positivity)
              have hinner_nn : 0 ≤ ((m' + 1 : Nat) : ℝ) *
                  (((q₀.2.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) - 1) := by
                have h1 : (1 : ℝ) ≤ (q₀.2.card : ℝ) / (p : ℝ) := by
                  rw [one_le_div (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hq0_ge_p
                have h2 : (1 : ℝ) ≤ ((q₀.2.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) :=
                  Real.one_le_rpow h1 (by positivity)
                nlinarith
              have hrest_r : (rest.length : ℝ) = (fs.length : ℝ) - 1 := by
                rw [hrest_len]; simpa using (Nat.cast_sub (R := ℝ) hfs_pos)
              have hfl_add : T' + rest.length =
                  Nat.floor (((m' + 1 : Nat) : ℝ) *
                    (((q₀.2.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) - 1) + (rest.length : ℝ)) :=
                (Nat.floor_add_natCast hinner_nn rest.length).symm
              rw [hfl_add]
              refine Nat.floor_mono ?_
              have : ((m' + 1 : Nat) : ℝ) * ((((RawProdML.vars (d := m' + 2) (c, fs)).card : ℝ) / (p : ℝ) /
                  (fs.length : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) - 1) ≤
                  ((m' + 1 : Nat) : ℝ) * (((q₀.2.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) - 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
            have hdecomp_u : ∀ u ∈ q₀.1, ∃ gs : List (MvPolynomial (Fin n) F),
                gs.length ≤ prodGateCount u ∧ u.eval = gs.sum ∧
                ∀ g ∈ gs, IsTProdOn q₀.2 T' g := by
              intro u hu
              have hu_val := ((ht.2 q₀ hq₀_mem).2 u hu).1
              have hu_sub := ((ht.2 q₀ hq₀_mem).2 u hu).2
              have hu_l3 := hl3 q₀ hq₀_mem u hu
              have hsdiff_card : (q₀.2 \ u.vars).card = q₀.2.card - u.vars.card :=
                Finset.card_sdiff_of_subset hu_sub
              have hlip_u := cls_amgm_lip hm_pos hp (Finset.card_le_card hu_sub) hq0_ge_p
              by_cases hu_big : p ≤ u.vars.card
              · obtain ⟨gs, hlen_gs, hev_gs, hprod_gs⟩ := ih hm_pos u hu_val hu_l3 hu_big
                refine ⟨gs, hlen_gs, hev_gs, fun g hg => ?_⟩
                have hboosted := (hprod_gs g hg).boost_sdiff hu_sub
                refine hboosted.mono (Finset.Subset.refl _) ?_
                rw [hsdiff_card]
                have hinner_nn : 0 ≤ ((m' + 1 : Nat) : ℝ) *
                    (((u.vars.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) - 1) := by
                  have h1 : (1 : ℝ) ≤ (u.vars.card : ℝ) / (p : ℝ) := by
                    rw [one_le_div (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hu_big
                  have h2 : (1 : ℝ) ≤ ((u.vars.card : ℝ) / (p : ℝ)) ^ (1 / ((m' + 1 : Nat) : ℝ)) :=
                    Real.one_le_rpow h1 (by positivity)
                  nlinarith
                rw [← Nat.floor_add_natCast hinner_nn (q₀.2.card - u.vars.card)]
                simp only [hu_big, ↓reduceIte] at hlip_u
                exact Nat.floor_mono hlip_u
              · refine ⟨[u.eval], by simpa using prodGateCount_pos u, by simp, fun g hg => ?_⟩
                simp only [List.mem_singleton] at hg; subst hg
                have h0prod := isTProdOn_zero_of_dependsOnlyOn (RawProdML.eval_dependsOnlyOn u hu_val)
                have hboosted := h0prod.boost_sdiff hu_sub
                refine hboosted.mono (Finset.Subset.refl _) ?_
                rw [zero_add, hsdiff_card]
                simp only [hu_big, ↓reduceIte, zero_add] at hlip_u
                exact Nat.floor_le_of_le hlip_u
            have hlist_q0 : ∃ gs : List (MvPolynomial (Fin n) F),
                gs.length ≤ (q₀.1.map prodGateCount).sum ∧
                (q₀.1.map RawProdML.eval).sum = gs.sum ∧
                ∀ g ∈ gs, IsTProdOn q₀.2 T' g := by
              have haux : ∀ (ls : List (RawProdML F n (m' + 1))),
                  (∀ u ∈ ls, ∃ gs : List (MvPolynomial (Fin n) F),
                    gs.length ≤ prodGateCount u ∧ u.eval = gs.sum ∧
                    ∀ g ∈ gs, IsTProdOn q₀.2 T' g) →
                  ∃ gs : List (MvPolynomial (Fin n) F),
                    gs.length ≤ (ls.map prodGateCount).sum ∧
                    (ls.map RawProdML.eval).sum = gs.sum ∧
                    ∀ g ∈ gs, IsTProdOn q₀.2 T' g := by
                intro ls; induction ls with
                | nil => intro _; exact ⟨[], by simp, by simp, fun _ h => by cases h⟩
                | cons u tl ihq =>
                    intro h
                    obtain ⟨g1, hl1, he1, hp1⟩ := h u List.mem_cons_self
                    obtain ⟨g2, hl2, he2, hp2⟩ := ihq fun w hw => h w (List.mem_cons_of_mem u hw)
                    refine ⟨g1 ++ g2, by simp; omega, by simp [he1, he2], fun g hg => ?_⟩
                    rcases List.mem_append.mp hg with h1 | h2
                    · exact hp1 g h1
                    · exact hp2 g h2
              exact haux q₀.1 hdecomp_u
            obtain ⟨gs0, hlen0, hev0, hprod0⟩ := hlist_q0
            have hq0_l2_le : (q₀.1.map prodGateCount).sum ≤ prodGateCount (d := m' + 2) (c, fs) := by
              change (q₀.1.map prodGateCount).sum ≤ 1 + (fs.map fun q => (q.1.map prodGateCount).sum).sum
              have haux : ∀ ls : List (List (RawProdML F n (m' + 1)) × Finset (Fin n)), q₀ ∈ ls →
                  (q₀.1.map prodGateCount).sum ≤ (ls.map fun q => (q.1.map prodGateCount).sum).sum := by
                intro ls; induction ls with
                | nil => intro h; cases h
                | cons a r ihr =>
                    intro h; simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp h with hEq | hm
                    · subst hEq; omega
                    · have := ihr hm; omega
              have := haux fs hq₀_mem; omega
            refine ⟨gs0.map fun g => MvPolynomial.C c * g * (restPs.map Prod.snd).prod,
              by rw [List.length_map]; exact le_trans hlen0 hq0_l2_le, ?_, ?_⟩
            · rw [hrest_prod, hev0]
              clear * -
              induction gs0 with
              | nil => simp
              | cons a tl iha => simp only [List.map_cons, List.sum_cons]; rw [mul_add, add_mul, iha]
            · intro g hg
              obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
              obtain ⟨c0, ps0, hlen_ps0, hpw_ps0, hmem_ps0, heq_g0⟩ := hprod0 g0 hg0
              have hq0_sub : q₀.2 ⊆ RawProdML.vars (d := m' + 2) (c, fs) := fun v hv =>
                (mem_foldr_union_iff' Prod.snd fs v).mpr ⟨q₀, hq₀_mem, hv⟩
              refine ⟨c * c0, ps0 ++ restPs, ?_, ?_, ?_, ?_⟩
              · simp only [List.length_append, restPs, List.length_map]
                exact le_trans hT_le_add (Nat.add_le_add_right hlen_ps0 _)
              · rw [List.map_append, List.pairwise_append]
                refine ⟨hpw_ps0, ?_, ?_⟩
                · have : restPs.map Prod.fst = rest.map Prod.snd := by simp [restPs, List.map_map]
                  rw [this]; exact hrest_pw
                · intro X hX Y hY
                  obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hX
                  obtain ⟨q2, hq2, rfl⟩ := List.mem_map.mp hY
                  exact (hrestPs_good q2 hq2).2.2.2.mono_left (hmem_ps0 q1 hq1).1
              · intro q hq
                rcases List.mem_append.mp hq with h1 | h2
                · exact ⟨(hmem_ps0 q h1).1.trans hq0_sub, (hmem_ps0 q h1).2.1, (hmem_ps0 q h1).2.2⟩
                · exact ⟨(hrestPs_good q h2).1, (hrestPs_good q h2).2.1, (hrestPs_good q h2).2.2.1⟩
              · rw [List.map_append, List.prod_append, heq_g0, map_mul]; ring
          · have hT_le_fs : T_target ≤ fs.length := by
              have hstep := hamgm.2 (le_of_lt (not_le.mp hkx))
              refine Nat.floor_le_of_le ?_; linarith
            refine ⟨[RawProdML.eval (d := m' + 2) (c, fs)], by simp [prodGateCount], by simp, fun g hg => ?_⟩
            simp only [List.mem_singleton] at hg; subst hg
            refine ⟨c, fs.map fun q => (q.2, (q.1.map RawProdML.eval).sum), ?_, ?_, ?_, ?_⟩
            · simp only [List.length_map]; exact hT_le_fs
            · have : (fs.map fun q => (q.2, (q.1.map RawProdML.eval).sum)).map Prod.fst = fs.map Prod.snd := by
                rw [List.map_map]; rfl
              rw [this]; exact ht.1
            · intro q hq
              obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hq
              have hsub : q₁.2 ⊆ RawProdML.vars (d := m' + 2) (c, fs) := fun v hv =>
                (mem_foldr_union_iff' Prod.snd fs v).mpr ⟨q₁, hq₁, hv⟩
              exact ⟨hsub, (ht.2 q₁ hq₁).1, list_rawProdML_eval_dependsOnlyOn q₁.1 q₁.2 (ht.2 q₁ hq₁).2⟩
            · simp [RawProdML.eval, List.map_map]; rfl

/-- Helper: classifying a single extracted layer-2 term `A * b.eval` with `800 * r ≤ V_par.card`
as either `IsTProd r` or `IsRSimple r` (using `CLS '19` Footnote 8 variable ascription). -/
private theorem classify_extracted_layer2 {F : Type} [CommSemiring F] {n r : Nat}
    {b : RawProdML F n 0} {V_par V_A : Finset (Fin n)} {A : MvPolynomial (Fin n) F}
    (hb_val : RawProdML.IsValid b) (hb_sub : RawProdML.vars b ⊆ V_par)
    (hVpar : 800 * r ≤ V_par.card) (hdisj : Disjoint V_A V_par) (hdepA : DependsOnlyOn A V_A) :
    IsTProd r (A * b.eval) ∨ IsRSimple r (A * b.eval) := by
  rcases b with ⟨cb, ls⟩
  by_cases hlen : r ≤ ls.length
  · left
    have hps_base : IsTProdOn V_par r (RawProdML.eval (d := 0) (cb, ls)) := by
      refine ⟨cb, ls.map fun L => (L.vars, L.eval), by simpa using hlen, ?_, ?_, ?_⟩
      · have : (ls.map fun L => (L.vars, L.eval)).map Prod.fst = ls.map RawLinForm.vars := by
          rw [List.map_map]; rfl
        rw [this]; exact hb_val.1
      · intro q hq; obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
        have hLsub : L.vars ⊆ V_par :=
          (show L.vars ⊆ RawProdML.vars (d := 0) (cb, ls) from fun v hv =>
            (mem_foldr_union_iff' RawLinForm.vars ls v).mpr ⟨L, hL, hv⟩).trans hb_sub
        exact ⟨hLsub, (hb_val.2 L hL).2, RawLinForm.eval_dependsOnlyOn (hb_val.2 L hL).1⟩
      · simp [RawProdML.eval, List.map_map]; rfl
    obtain ⟨c₀, ps₀, hlen₀, hpw₀, hmem₀, heq₀⟩ := hps_base
    by_cases hneA : V_A.Nonempty
    · refine ⟨c₀, (V_A, A) :: ps₀, by simp; omega, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun X hX => ?_, hpw₀⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
        exact hdisj.mono_right (hmem₀ q hq).1
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨Finset.subset_univ _, hneA, hdepA⟩
        · exact ⟨Finset.subset_univ _, (hmem₀ q hm).2.1, (hmem₀ q hm).2.2⟩
      · simp only [List.map_cons, List.prod_cons, heq₀]; ring
    · have hempA : V_A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneA
      have hAeq := eq_C_evalZeroScalar_of_dependsOnlyOn_empty (hempA ▸ hdepA)
      refine ⟨evalZeroScalar A * c₀, ps₀, hlen₀, hpw₀,
        (fun q hq => ⟨Finset.subset_univ _, (hmem₀ q hq).2.1, (hmem₀ q hq).2.2⟩), ?_⟩
      conv_lhs => rw [hAeq, heq₀]
      rw [map_mul]; ring
  · cases ls with
    | nil =>
        -- `b = (cb, [])` is constant `C cb`, so `A * b.eval` depends on `V_A`, disjoint from `V_par` (`|V_par| ≥ 800r`)
        left
        have hdep : DependsOnlyOn (A * RawProdML.eval (d := 0) (cb, [])) V_A := by
          simpa [RawProdML.eval] using dependsOnlyOn_mul hdepA (dependsOnlyOn_C cb V_A)
        have h0 := isTProdOn_zero_of_dependsOnlyOn hdep
        have hboost := h0.boost_sdiff (Finset.subset_univ V_A)
        refine hboost.mono (Finset.Subset.refl _) ?_
        have hsub : V_par ⊆ Finset.univ \ V_A := fun v hv =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvA => Finset.disjoint_left.mp hdisj hvA hv⟩
        have hcard_le : V_par.card ≤ (Finset.univ \ V_A).card := Finset.card_le_card hsub
        omega
    | cons L0 rest =>
        -- Ascribe missing variables `V_par \ b.vars` to the first linear form `L0` (`CLS '19` Footnote 8)!
        right
        let pad : Finset (Fin n) := V_par \ RawProdML.vars (d := 0) (cb, L0 :: rest)
        let lsAscr : List (Finset (Fin n) × RawLinForm F n) :=
          (L0.vars ∪ pad, L0) :: rest.map fun L => (L.vars, L)
        have hdisj_pad : ∀ L ∈ L0 :: rest, Disjoint pad L.vars := by
          intro L hL; rw [Finset.disjoint_left]; intro v hvp hvL
          exact (Finset.mem_sdiff.mp hvp).2
            ((mem_foldr_union_iff' RawLinForm.vars (L0 :: rest) v).mpr ⟨L, hL, hvL⟩)
        have hpw_raw := hb_val.1
        simp only [List.map_cons, List.pairwise_cons] at hpw_raw
        have hunion_eq : lsAscr.foldr (fun q acc => q.1 ∪ acc) ∅ = V_par := by
          ext v; constructor
          · intro hv
            obtain ⟨q, hq, hvq⟩ := (mem_foldr_union_iff' Prod.fst lsAscr v).mp hv
            rcases List.mem_cons.mp hq with rfl | hm
            · rcases Finset.mem_union.mp hvq with h1 | h2
              · exact hb_sub ((mem_foldr_union_iff' RawLinForm.vars (L0 :: rest) v).mpr
                  ⟨L0, List.mem_cons_self, h1⟩)
              · exact (Finset.mem_sdiff.mp h2).1
            · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hm
              exact hb_sub ((mem_foldr_union_iff' RawLinForm.vars (L0 :: rest) v).mpr
                ⟨L, List.mem_cons_of_mem L0 hL, hvq⟩)
          · intro hv
            by_cases hvb : v ∈ RawProdML.vars (d := 0) (cb, L0 :: rest)
            · obtain ⟨L, hL, hvL⟩ := (mem_foldr_union_iff' RawLinForm.vars (L0 :: rest) v).mp hvb
              rcases List.mem_cons.mp hL with hEq | hm
              · exact (mem_foldr_union_iff' Prod.fst lsAscr v).mpr
                  ⟨(L0.vars ∪ pad, L0), List.mem_cons_self, Finset.mem_union_left _ (hEq ▸ hvL)⟩
              · exact (mem_foldr_union_iff' Prod.fst lsAscr v).mpr
                  ⟨(L.vars, L), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨L, hm, rfl⟩), hvL⟩
            · exact (mem_foldr_union_iff' Prod.fst lsAscr v).mpr
                ⟨(L0.vars ∪ pad, L0), List.mem_cons_self,
                  Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvb⟩)⟩
        refine ⟨cb, lsAscr, V_A, A, ?_, ?_, ?_, ?_, hdepA, ?_⟩
        · simp only [lsAscr, List.length_cons, List.length_map] at hlen ⊢; omega
        · simp only [lsAscr, List.map_cons, List.pairwise_cons]
          refine ⟨?_, ?_, ?_⟩
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hm
            · refine Finset.disjoint_union_right.mpr ⟨?_, hdisj.mono_right Finset.sdiff_subset⟩
              have hL0sub : L0.vars ⊆ V_par :=
                (show L0.vars ⊆ RawProdML.vars (d := 0) (cb, L0 :: rest) from fun v hv =>
                  (mem_foldr_union_iff' RawLinForm.vars (L0 :: rest) v).mpr
                    ⟨L0, List.mem_cons_self, hv⟩).trans hb_sub
              exact hdisj.mono_right hL0sub
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
              obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
              have hLsub : L.vars ⊆ V_par :=
                (show L.vars ⊆ RawProdML.vars (d := 0) (cb, L0 :: rest) from fun v hv =>
                  (mem_foldr_union_iff' RawLinForm.vars (L0 :: rest) v).mpr
                    ⟨L, List.mem_cons_of_mem L0 hL, hv⟩).trans hb_sub
              exact hdisj.mono_right hLsub
          · intro X hX
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
            obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
            exact Finset.disjoint_union_left.mpr
              ⟨hpw_raw.1 L.vars (List.mem_map.mpr ⟨L, hL, rfl⟩),
                hdisj_pad L (List.mem_cons_of_mem L0 hL)⟩
          · have : (rest.map fun L => (L.vars, L)).map Prod.fst = rest.map RawLinForm.vars := by
              rw [List.map_map]; rfl
            rw [this]; exact hpw_raw.2
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hm
          · exact ⟨(hb_val.2 L0 List.mem_cons_self).1, Finset.subset_union_left⟩
          · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hm
            exact ⟨(hb_val.2 L (List.mem_cons_of_mem L0 hL)).1, Finset.Subset.refl _⟩
        · rw [hunion_eq]; exact hVpar
        · simp only [lsAscr, RawProdML.eval, List.map_cons, List.prod_cons, List.map_map]
          simp only [Function.comp_def]; ring

/-- Helper: if a `NonemptyInternalSums` tree `t : RawProdML F n d` (`d ≥ 1`) has no layer-2 node
with parent variable set size `≥ p`, then `Layer3CardLe p t`. -/
private theorem layer3CardLe_of_not_hasBadLayer2 {F : Type} {n p : Nat} :
    ∀ {d : Nat} (t : RawProdML F n d) (V : Finset (Fin n)),
      1 ≤ d → NonemptyInternalSums t →
      ¬ HasBadLayer2 (fun _ V_par => p ≤ V_par.card) t V →
      Layer3CardLe p t
  | 0, _, _, hd, _, _ => by omega
  | 1, (_, fs), _, _, hne, hnb => by
      intro q hq
      obtain ⟨hne_q, _⟩ := hne q hq
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil q.1 hne_q
      by_contra hgt
      exact hnb ⟨q, hq, b, hb, show p ≤ q.2.card by omega⟩
  | d + 2, (_, fs), _, _, hne, hnb => by
      intro q hq t ht
      have hnb_t : ¬ HasBadLayer2 (fun _ V_par => p ≤ V_par.card) t q.2 := fun h =>
        hnb ⟨q, hq, t, ht, h⟩
      exact layer3CardLe_of_not_hasBadLayer2 t q.2 (by omega) ((hne q hq).2 t ht) hnb_t

/-- **Full Structural Decomposition of Multilinear Formulas (`CLS '19` Lemma 15):**
for every `d : Nat` (product depth `Δ = d + 1`), `r ≥ 1` with `800 * r ≤ n`, and every
`Φ : SumMLTree F n d`, `Φ.eval` decomposes as a sum of `≤ treeProdCount Φ` polynomials each
satisfying `IsTProd t_eff ∨ IsRSimple r`, where:
- for `d = 0`: `t_eff = min r (n - 800 * r)`,
- for `d ≥ 1`: `t_eff = min r (Nat.floor ((d : ℝ) * (((n : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d : ℝ)) - 1)))`. -/
theorem cls_lemma15_decomp {F : Type} [CommSemiring F] {n d r : Nat}
    (hr : 1 ≤ r) (hn : 800 * r ≤ n) (Φ : SumMLTree F n d) :
    let T := if d = 0 then n - 800 * r
      else Nat.floor ((d : ℝ) * (((n : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d : ℝ)) - 1))
    ∃ gs : List (MvPolynomial (Fin n) F),
      gs.length ≤ treeProdCount Φ ∧
      Φ.eval = gs.sum ∧
      ∀ g ∈ gs, IsTProd (min r T) g ∨ IsRSimple r g := by
  intro T
  cases d with
  | zero =>
      -- Base `d = 0` (`ΣΠΣ` formula): classify each top-level term `t = (c, ls)` directly!
      have hterm : ∀ t ∈ Φ.terms, IsTProd (min r T) t.eval ∨ IsRSimple r t.eval := by
        intro t ht
        rcases t with ⟨c, ls⟩
        have htval := Φ.valid (c, ls) ht
        by_cases hlen : r ≤ ls.length
        · left
          refine ⟨c, ls.map fun L => (L.vars, L.eval), by simp; omega, ?_, ?_, ?_⟩
          · have : (ls.map fun L => (L.vars, L.eval)).map Prod.fst = ls.map RawLinForm.vars := by
              rw [List.map_map]; rfl
            rw [this]; exact htval.1
          · intro q hq; obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
            exact ⟨Finset.subset_univ _, (htval.2 L hL).2, RawLinForm.eval_dependsOnlyOn (htval.2 L hL).1⟩
          · simp [RawProdML.eval, List.map_map]; rfl
        · by_cases hcard : 800 * r ≤ (RawProdML.vars (d := 0) (c, ls)).card
          · right
            refine ⟨c, ls.map fun L => (L.vars, L), ∅, 1, by simp; omega, ?_, ?_, ?_,
              by simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n)), ?_⟩
            · simp only [List.pairwise_cons]
              refine ⟨fun _ _ => Finset.disjoint_empty_left _, ?_⟩
              have : (ls.map fun L => (L.vars, L)).map Prod.fst = ls.map RawLinForm.vars := by
                rw [List.map_map]; rfl
              rw [this]; exact htval.1
            · intro q hq; obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
              exact ⟨(htval.2 L hL).1, Finset.Subset.refl _⟩
            · have heq : (ls.map fun L => (L.vars, L)).foldr (fun q acc => q.1 ∪ acc) ∅ =
                  RawProdML.vars (d := 0) (c, ls) := by
                unfold RawProdML.vars
                clear * -; induction ls with | nil => rfl | cons L r ihr => simp [ihr]
              rw [heq]; exact hcard
            · simp [RawProdML.eval, List.map_map]; rfl
          · left
            have h0 := isTProdOn_zero_of_dependsOnlyOn (RawProdML.eval_dependsOnlyOn (d := 0) (c, ls) htval)
            have hboost := h0.boost_sdiff (Finset.subset_univ _)
            refine hboost.mono (Finset.Subset.refl _) ?_
            have hsd : (Finset.univ \ RawProdML.vars (d := 0) (c, ls)).card =
                n - (RawProdML.vars (d := 0) (c, ls)).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have hTeq : T = n - 800 * r := by simp [T]
            omega
      refine ⟨Φ.terms.map RawProdML.eval, ?_, by simp [SumMLTree.eval], fun g hg => ?_⟩
      · rw [List.length_map]; unfold treeProdCount
        have hlen_le : ∀ ls : List (RawProdML F n 0), ls.length ≤ (ls.map prodGateCount).sum := by
          intro ls; induction ls with | nil => simp | cons a tl ih => simp [prodGateCount]
        exact hlen_le Φ.terms
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg; exact hterm t ht
  | succ m =>
      -- `d = m + 1 ≥ 1`: strong induction on `(ts.map prodGateCount).sum`!
      have hd_pos : 1 ≤ m + 1 := by omega
      have hTeq : T = Nat.floor (((m + 1 : Nat) : ℝ) *
          (((n : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / ((m + 1 : Nat) : ℝ)) - 1)) := by
        simp [T]
      have hmain : ∀ (N : Nat) (ts : List (RawProdML F n (m + 1))),
          (ts.map prodGateCount).sum ≤ N →
          (∀ t ∈ ts, RawProdML.IsValid t ∧ NonemptyInternalSums t) →
          ∃ gs : List (MvPolynomial (Fin n) F),
            gs.length ≤ (ts.map prodGateCount).sum ∧
            (ts.map RawProdML.eval).sum = gs.sum ∧
            ∀ g ∈ gs, IsTProd (min r T) g ∨ IsRSimple r g := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ihN =>
            intro ts hN hgood
            let Pred : RawProdML F n 0 → Finset (Fin n) → Prop := fun _ V_par => 800 * r ≤ V_par.card
            by_cases hex : ∃ t ∈ ts, HasBadLayer2 Pred t Finset.univ
            · obtain ⟨b, V_par, V_A, A, ts', hb_val, hVpar, hb_sub, _, _, hdisj, hdepA,
                hval', hlt', heval'⟩ :=
                cls_lemma6_extract_list Pred ts Finset.univ
                  (fun t ht => ⟨(hgood t ht).1, Finset.subset_univ _⟩) hex
              have hcl := classify_extracted_layer2 hb_val hb_sub hVpar hdisj hdepA
              have hcl' : IsTProd (min r T) (A * b.eval) ∨ IsRSimple r (A * b.eval) := by
                rcases hcl with h1 | h2
                · exact Or.inl (h1.mono (Finset.Subset.refl _) (Nat.min_le_left r T))
                · exact Or.inr h2
              have hpr := pruneZeroList_spec ts' Finset.univ hval'
              have hlt_pr : ((pruneZeroList ts').map prodGateCount).sum < N := by omega
              obtain ⟨gs_rest, hlen_r, hev_r, hgood_r⟩ :=
                ihN ((pruneZeroList ts').map prodGateCount).sum hlt_pr (pruneZeroList ts') le_rfl
                  (fun t ht => ⟨(hpr.1 t ht).1, (hpr.1 t ht).2.2⟩)
              refine ⟨(A * b.eval) :: gs_rest, ?_, ?_, ?_⟩
              · simp only [List.length_cons]; omega
              · rw [heval', ← hpr.2.2, hev_r]; simp
              · intro g hg; rcases List.mem_cons.mp hg with rfl | hm
                · exact hcl'
                · exact hgood_r g hm
            · -- No bad layer-2 nodes remain: every `t ∈ ts` satisfies `Layer3CardLe (800 * r) t`!
              have hterm : ∀ t ∈ ts, ∃ gs : List (MvPolynomial (Fin n) F),
                  gs.length ≤ prodGateCount t ∧ t.eval = gs.sum ∧
                  ∀ g ∈ gs, IsTProd (min r T) g := by
                intro t ht
                have ht_val := (hgood t ht).1
                have ht_ne := (hgood t ht).2
                have ht_nb : ¬ HasBadLayer2 Pred t Finset.univ := fun h => hex ⟨t, ht, h⟩
                have ht_l3 : Layer3CardLe (800 * r) t :=
                  layer3CardLe_of_not_hasBadLayer2 t Finset.univ hd_pos ht_ne ht_nb
                have hp_pos : 1 ≤ 800 * r := by omega
                have hsd : (Finset.univ \ t.vars).card = n - t.vars.card := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                have hlip := cls_amgm_lip hd_pos hp_pos
                  (show t.vars.card ≤ n by simpa [Fintype.card_fin] using Finset.card_le_univ t.vars) hn
                by_cases ht_big : 800 * r ≤ t.vars.card
                · obtain ⟨gs, hlen_g, hev_g, hprod_g⟩ :=
                    cls_lemma16_amgm hp_pos hd_pos t ht_val ht_l3 ht_big
                  refine ⟨gs, hlen_g, hev_g, fun g hg => ?_⟩
                  have hboost := (hprod_g g hg).boost_sdiff (Finset.subset_univ t.vars)
                  refine hboost.mono (Finset.Subset.refl _) ?_
                  refine le_trans (Nat.min_le_right r T) ?_
                  rw [hTeq, hsd]
                  have hinner_nn : 0 ≤ ((m + 1 : Nat) : ℝ) *
                      (((t.vars.card : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / ((m + 1 : Nat) : ℝ)) - 1) := by
                    have h1 : (1 : ℝ) ≤ (t.vars.card : ℝ) / ((800 * r : Nat) : ℝ) := by
                      rw [one_le_div (Nat.cast_pos.mpr (by omega))]; exact_mod_cast ht_big
                    have h2 : (1 : ℝ) ≤ ((t.vars.card : ℝ) / ((800 * r : Nat) : ℝ)) ^
                        (1 / ((m + 1 : Nat) : ℝ)) := Real.one_le_rpow h1 (by positivity)
                    nlinarith
                  rw [← Nat.floor_add_natCast hinner_nn (n - t.vars.card)]
                  simp only [ht_big, ↓reduceIte] at hlip
                  exact Nat.floor_mono hlip
                · refine ⟨[t.eval], by simpa using prodGateCount_pos t, by simp, fun g hg => ?_⟩
                  simp only [List.mem_singleton] at hg; subst hg
                  have h0 := isTProdOn_zero_of_dependsOnlyOn (RawProdML.eval_dependsOnlyOn t ht_val)
                  have hboost := h0.boost_sdiff (Finset.subset_univ t.vars)
                  refine hboost.mono (Finset.Subset.refl _) ?_
                  refine le_trans (Nat.min_le_right r T) ?_
                  rw [hTeq, zero_add, hsd]
                  simp only [ht_big, ↓reduceIte, zero_add] at hlip
                  exact Nat.floor_le_of_le hlip
              -- Combine `hterm` over `ts`
              clear hex hN ihN hgood
              induction ts with
              | nil => exact ⟨[], by simp, by simp, fun _ h => by cases h⟩
              | cons t tl iht =>
                  obtain ⟨g1, hl1, he1, hp1⟩ := hterm t List.mem_cons_self
                  obtain ⟨g2, hl2, he2, hp2⟩ := iht fun u hu => hterm u (List.mem_cons_of_mem t hu)
                  refine ⟨g1 ++ g2, by simp; omega, by simp [he1, he2], fun g hg => ?_⟩
                  rcases List.mem_append.mp hg with h1 | h2
                  · exact Or.inl (hp1 g h1)
                  · exact hp2 g h2
      have hpr := pruneZeroList_spec Φ.terms Finset.univ
        (fun t ht => ⟨Φ.valid t ht, Finset.subset_univ _⟩)
      obtain ⟨gs, hlen_g, hev_g, hgood_g⟩ :=
        hmain ((pruneZeroList Φ.terms).map prodGateCount).sum (pruneZeroList Φ.terms) le_rfl
          (fun t ht => ⟨(hpr.1 t ht).1, (hpr.1 t ht).2.2⟩)
      refine ⟨gs, le_trans hlen_g hpr.2.1, ?_, hgood_g⟩
      unfold SumMLTree.eval; rw [← hpr.2.2, hev_g]

end PNP.CLSIMM2MultilinearFormulaLB
