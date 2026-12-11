/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HR23SymFormulaCore
import PNP.HR23ComplexityGameCore
import PNP.HR23NonAbelianSimpleCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# He–Rossman (2023) `𝔽_p^k` Annihilator Witness, Orbit-Collapse Bridge, & Prime Cyclic `C_p` Lower Bounds

This module formalizes the prime-cyclic (`C_p`) half of Section 6.2 of William He and Benjamin
Rossman, *Symmetric Formulas for Products of Permutations*, ITCS 2023 (LIPIcs vol. 251,
pp. 68:1–68:23, `https://doi.org/10.4230/LIPIcs.ITCS.2023.68`; full version arXiv:2211.15520,
`https://doi.org/10.48550/arXiv.2211.15520`):

1. **Section 1 (`𝔽_p^k` Annihilator Witness `μ`, Inlined `Lemma 27`, Repaired `Lemma 28`):**
   - Standard dot product `dotProd`, orthogonal complement `ann`, dimension complementarity
     `finrank (ann V) + finrank V = k`, double annihilator `ann (ann V) = V`, and `ann (V ⊓ W) =
     ann V ⊔ ann W`;
   - Hamming weight `hw`, pair witness `muPair V W`, and subspace witness `muSub V` (`Def 24`,
     `Def 31`);
   - Self-contained greedy-basis proof of `Lemma 27` (Rossman LMCS 2019 Lemma 3.5 inlined with
     zero external black boxes);
   - Repaired `Lemma 28` dropping the published paper's false `|y_2| ≤ |y|` / `y_2 = argmin`
     intermediate claim, accompanied by the verified `𝔽_2^3` counterexample
     `hr23_lemma28_f2_3_counterexample`.
2. **Section 2 (Shifted-Diagonal to Left-Only Orbit-Collapse Bridge `collapseOrbitLit`):**
   - Uniform literal-substitution bridge converting any shifted-diagonal `ψ(C_q)^{k-1}`-invariant
     `TCFormula` or `ACFormula` into a left-only zero-sum-invariant formula on `QLeft ψ k` with
     non-increasing `leafSize` and `depth` and identical evaluation on `ψ(C_q)^k`.
3. **Section 3 (Prime Cyclic `C_p` Lower Bounds — `Lemmas 25–26` & `Theorem 29`):**
   - Instantiates `HR23Witness` on `QLeft ψ k` (`c = p`) and proves `p^{d(k^{1/d} - 1)}` and
     `p^{log_2 k}` lower bounds for `C_p^{k-1}`-invariant `TC_d` and unbounded `TC` formulas.

## References

- William He and Benjamin Rossman (2023), *Symmetric Formulas for Products of Permutations*,
  ITCS 2023, LIPIcs vol. 251, pp. 68:1–68:23, `https://doi.org/10.4230/LIPIcs.ITCS.2023.68`.
- William He and Benjamin Rossman (2022), *Symmetric Formulas for Products of Permutations*
  (full version), arXiv:2211.15520, `https://doi.org/10.48550/arXiv.2211.15520`.
-/

set_option autoImplicit false

namespace PNP.HR23CyclicPrimeCore

open PNP.HR23SymFormulaCore
open PNP.HR23ComplexityGameCore
open PNP.HR23NonAbelianSimpleCore

/-! ## Section 1: `𝔽_p^k` Annihilator Witness `μ`, Inlined `Lemma 27`, & Repaired `Lemma 28` -/

section FpAnnihilatorWitness

/-- Standard bilinear dot product on `Fin k → ZMod p`. -/
def dotProd {p k : Nat} (v w : Fin k → ZMod p) : ZMod p :=
  ∑ i : Fin k, v i * w i

/-- Symmetry of `dotProd`. -/
theorem dotProd_comm {p k : Nat} (v w : Fin k → ZMod p) : dotProd v w = dotProd w v := by
  simp only [dotProd]
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (w i)

/-- Left additivity of `dotProd`. -/
theorem dotProd_add_left {p k : Nat} (u v w : Fin k → ZMod p) :
    dotProd (u + v) w = dotProd u w + dotProd v w := by
  simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `dotProd`. -/
theorem dotProd_add_right {p k : Nat} (u v w : Fin k → ZMod p) :
    dotProd u (v + w) = dotProd u v + dotProd u w := by
  simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `dotProd`. -/
theorem dotProd_smul_left {p k : Nat} (a : ZMod p) (v w : Fin k → ZMod p) :
    dotProd (a • v) w = a * dotProd v w := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `dotProd`. -/
theorem dotProd_smul_right {p k : Nat} (a : ZMod p) (v w : Fin k → ZMod p) :
    dotProd v (a • w) = a * dotProd v w := by
  rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

/-- Dot product with a standard basis vector `Pi.single i 1` extracts coordinate `i`. -/
@[simp] theorem dotProd_single_right {p k : Nat} (x : Fin k → ZMod p) (i : Fin k) :
    dotProd x (Pi.single i (1 : ZMod p)) = x i := by
  simp only [dotProd]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Dot product on the left with `Pi.single i 1` extracts coordinate `i`. -/
@[simp] theorem dotProd_single_left {p k : Nat} (i : Fin k) (x : Fin k → ZMod p) :
    dotProd (Pi.single i (1 : ZMod p)) x = x i := by
  rw [dotProd_comm, dotProd_single_right]

/-- Orthogonal complement (`V^⊥`) of a subspace `V ≤ Fin k → ZMod p` with respect to `dotProd`. -/
def ann {p k : Nat} [Fact (Nat.Prime p)] (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    Submodule (ZMod p) (Fin k → ZMod p) where
  carrier := {x | ∀ v ∈ V, dotProd x v = 0}
  add_mem' {x y} hx hy v hv := by rw [dotProd_add_left, hx v hv, hy v hv, add_zero]
  zero_mem' v _ := by simp [dotProd]
  smul_mem' a x hx v hv := by rw [dotProd_smul_left, hx v hv, mul_zero]

/-- Membership characterization for `ann V`. -/
@[simp] theorem mem_ann {p k : Nat} [Fact (Nat.Prime p)]
    {V : Submodule (ZMod p) (Fin k → ZMod p)} {x : Fin k → ZMod p} :
    x ∈ ann V ↔ ∀ v ∈ V, dotProd x v = 0 :=
  Iff.rfl

/-- `ann` is order-reversing (`V ≤ W → ann W ≤ ann V`). -/
theorem ann_antitone {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} (h : V ≤ W) : ann W ≤ ann V :=
  fun _ hx v hv => hx v (h hv)

/-- `ann (V ⊔ W) = ann V ⊓ ann W`. -/
theorem ann_sup {p k : Nat} [Fact (Nat.Prime p)]
    (V W : Submodule (ZMod p) (Fin k → ZMod p)) : ann (V ⊔ W) = ann V ⊓ ann W := by
  ext x
  simp only [mem_ann, Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun v hv => hx v (Submodule.mem_sup_left hv),
      fun w hw => hx w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨hV, hW⟩ u hu
    rcases Submodule.mem_sup.mp hu with ⟨v, hv, w, hw, rfl⟩
    rw [dotProd_add_right, hV v hv, hW w hw, add_zero]

/-- Double inclusion `V ≤ ann (ann V)`. -/
theorem le_ann_ann {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) : V ≤ ann (ann V) :=
  fun v hv x hx => by rw [dotProd_comm]; exact hx v hv

/-- Explicit linear equivalence between `Fin k → ZMod p` and its dual `(Fin k → ZMod p) →ₗ ZMod p`. -/
private def dotDualEquiv (p k : Nat) [Fact (Nat.Prime p)] :
    (Fin k → ZMod p) ≃ₗ[ZMod p] ((Fin k → ZMod p) →ₗ[ZMod p] ZMod p) where
  toFun x :=
    { toFun := fun y => dotProd x y
      map_add' := fun y z => dotProd_add_right x y z
      map_smul' := fun a y => by simp [dotProd_smul_right] }
  invFun f := fun i => f (Pi.single i 1)
  map_add' x y := LinearMap.ext fun z => dotProd_add_left x y z
  map_smul' a x := LinearMap.ext fun z => by simp [dotProd_smul_left]
  left_inv x := funext fun i => by simp
  right_inv f := LinearMap.ext fun y => by
    have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ZMod p) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_rhs => rw [hy]
    rw [map_sum]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProd, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Exact dimension complementarity `finrank (ann V) + finrank V = k`. -/
theorem finrank_ann_add_finrank {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    Module.finrank (ZMod p) (ann V) + Module.finrank (ZMod p) V = k := by
  let ev : (Fin k → ZMod p) →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p) :=
    { toFun := fun x =>
        { toFun := fun v => dotProd x v.1
          map_add' := fun v w => dotProd_add_right x v.1 w.1
          map_smul' := fun a v => by simp [dotProd_smul_right] }
      map_add' := fun x y => LinearMap.ext fun v => dotProd_add_left x y v.1
      map_smul' := fun a x => LinearMap.ext fun v => by simp [dotProd_smul_left] }
  have hker : LinearMap.ker ev = ann V := by
    ext x
    simp only [LinearMap.mem_ker, mem_ann]
    constructor
    · intro hx v hv
      have := congrArg (fun f : V →ₗ[ZMod p] ZMod p => f ⟨v, hv⟩) hx
      simpa [ev] using this
    · intro hx
      exact LinearMap.ext fun v => hx v.1 v.2
  have hsurj : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let e := Submodule.prodEquivOfIsCompl V W hVW
    let F : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p :=
      (f.comp (LinearMap.fst (ZMod p) V W)).comp e.symm.toLinearMap
    refine ⟨(dotDualEquiv p k).symm F, LinearMap.ext fun v => ?_⟩
    have happly : dotProd ((dotDualEquiv p k).symm F) v.1 = F v.1 := by
      have h := (dotDualEquiv p k).apply_symm_apply F
      exact congrArg (fun g : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p => g v.1) h
    have hev : e.symm v.1 = (v, 0) := by
      apply e.injective
      simp [e]
    change dotProd ((dotDualEquiv p k).symm F) v.1 = f v
    rw [happly]
    simp [F, hev]
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hker, hsurj, finrank_top, Module.finrank_pi] at hrn
  have hdual : Module.finrank (ZMod p) (V →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) V := by
    let b := Module.finBasis (ZMod p) V
    have heq := (b.constr (ZMod p) (M' := ZMod p)).finrank_eq
    rw [Module.finrank_pi] at heq
    simpa using heq.symm
  rw [hdual, add_comm] at hrn
  simpa using hrn

/-- Double annihilator identity `ann (ann V) = V`. -/
@[simp] theorem ann_ann {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) : ann (ann V) = V := by
  have h1 := finrank_ann_add_finrank V
  have h2 := finrank_ann_add_finrank (ann V)
  have hfr : Module.finrank (ZMod p) V = Module.finrank (ZMod p) (ann (ann V)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq (le_ann_ann V) hfr).symm

/-- `ann (V ⊓ W) = ann V ⊔ ann W`. -/
theorem ann_inf {p k : Nat} [Fact (Nat.Prime p)]
    (V W : Submodule (ZMod p) (Fin k → ZMod p)) : ann (V ⊓ W) = ann V ⊔ ann W := by
  have h : ann (ann V ⊔ ann W) = V ⊓ W := by rw [ann_sup, ann_ann, ann_ann]
  rw [← h, ann_ann]

/-- `ann ⊤ = ⊥`. -/
@[simp] theorem ann_top {p k : Nat} [Fact (Nat.Prime p)] :
    ann (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) = ⊥ := by
  ext x
  simp only [mem_ann, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun hx => funext fun i => by simpa using hx (Pi.single i 1),
    fun hx v => by rw [hx]; simp [dotProd]⟩

/-- `ann ⊥ = ⊤`. -/
@[simp] theorem ann_bot {p k : Nat} [Fact (Nat.Prime p)] :
    ann (⊥ : Submodule (ZMod p) (Fin k → ZMod p)) = ⊤ := by
  rw [← ann_top, ann_ann]

/-- Strict order-reversing characterization `V < W ↔ ann W < ann V`. -/
theorem ann_lt_ann_iff {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} : ann W < ann V ↔ V < W := by
  constructor
  · intro h
    refine lt_of_le_of_ne (by simpa using ann_antitone h.le) fun heq => ?_
    rw [heq] at h; exact lt_irrefl _ h
  · intro h
    refine lt_of_le_of_ne (ann_antitone h.le) fun heq => ?_
    have := congrArg ann heq
    simp only [ann_ann] at this
    exact ne_of_lt h this.symm

/-- Adjoining one vector `w ∉ V` increases `finrank` by `1`. -/
theorem finrank_sup_span_singleton {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) {w : Fin k → ZMod p} (hw : w ∉ V) :
    Module.finrank (ZMod p) ↥(V ⊔ Submodule.span (ZMod p) {w}) = Module.finrank (ZMod p) V + 1 := by
  have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ V.zero_mem)
  have hinf : V ⊓ Submodule.span (ZMod p) {w} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxV, hxS⟩
    rcases Submodule.mem_span_singleton.mp hxS with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      have hwV : w ∈ V := by
        have hsm := V.smul_mem a⁻¹ hxV
        simpa [smul_smul, inv_mul_cancel₀ ha] using hsm
      exact hw hwV
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span (ZMod p) {w})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at hmod
  exact hmod

/-- Hamming weight `|x|` of a vector `x : Fin k → ZMod p`. -/
def hw {p k : Nat} (x : Fin k → ZMod p) : Nat :=
  (Finset.univ.filter fun i : Fin k => x i ≠ 0).card

/-- `hw 0 = 0`. -/
@[simp] theorem hw_zero {p k : Nat} : hw (0 : Fin k → ZMod p) = 0 := by
  simp [hw]

/-- `hw x = 0 ↔ x = 0`. -/
theorem hw_eq_zero_iff {p k : Nat} {x : Fin k → ZMod p} : hw x = 0 ↔ x = 0 := by
  simp only [hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- `0 < hw x ↔ x ≠ 0`. -/
theorem hw_pos_iff {p k : Nat} {x : Fin k → ZMod p} : 0 < hw x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hw_eq_zero_iff]

/-- Hamming weight of `x` is at most `k`. -/
theorem hw_le_k {p k : Nat} (x : Fin k → ZMod p) : hw x ≤ k := by
  unfold hw
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => x i ≠ 0)

/-- Triangle inequality for Hamming weight: `hw (x + y) ≤ hw x + hw y`. -/
theorem hw_add_le {p k : Nat} (x y : Fin k → ZMod p) : hw (x + y) ≤ hw x + hw y := by
  have hsub : (Finset.univ.filter fun i : Fin k => (x + y) i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin k => x i ≠ 0) ∪
      (Finset.univ.filter fun i : Fin k => y i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Negation preserves Hamming weight. -/
@[simp] theorem hw_neg {p k : Nat} (x : Fin k → ZMod p) : hw (-x) = hw x := by
  simp [hw]

/-- Subtraction satisfies `hw (x - y) ≤ hw x + hw y`. -/
theorem hw_sub_le {p k : Nat} (x y : Fin k → ZMod p) : hw (x - y) ≤ hw x + hw y := by
  rw [sub_eq_add_neg]; simpa using hw_add_le x (-y)

/-- Scalar multiplication never increases Hamming weight. -/
theorem hw_smul_le {p k : Nat} (a : ZMod p) (x : Fin k → ZMod p) : hw (a • x) ≤ hw x := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact fun hx0 => hi (by rw [hx0, mul_zero])

/-- Finite-sum triangle inequality for Hamming weight. -/
theorem hw_sum_le {ι : Type*} {p k : Nat} (s : Finset ι) (f : ι → Fin k → ZMod p) :
    hw (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hw (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (hw_add_le _ _) (Nat.add_le_add_left ih _)

/-- Hamming weight of a standard basis vector `Pi.single i 1` over `ZMod p` (prime `p`) is `1`. -/
@[simp] theorem hw_single {p k : Nat} [Fact (Nat.Prime p)] (i : Fin k) :
    hw (Pi.single (M := fun _ => ZMod p) i (1 : ZMod p)) = 1 := by
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have heq : (Finset.univ.filter fun j : Fin k =>
      Pi.single (M := fun _ => ZMod p) i (1 : ZMod p) j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [h10]
    · simp [hji]
  simp [hw, heq]

/-- Finite set of vectors in `ann V \ ann W` (using classical decidability consistently). -/
noncomputable def muPairSet {p k : Nat} [Fact (Nat.Prime p)]
    (V W : Submodule (ZMod p) (Fin k → ZMod p)) : Finset (Fin k → ZMod p) := by
  classical
  exact Finset.univ.filter (fun x : Fin k → ZMod p => x ∈ ann V ∧ x ∉ ann W)

/-- Membership characterization for `muPairSet`. -/
@[simp] theorem mem_muPairSet {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} {x : Fin k → ZMod p} :
    x ∈ muPairSet V W ↔ x ∈ ann V ∧ x ∉ ann W := by
  classical
  simp [muPairSet]

/-- **He–Rossman (2023) Definition 31 (`muPair`):**
Minimum Hamming weight of a vector in `V^⊥ \ W^⊥` (or `0` when `V^⊥ ⊆ W^⊥`). -/
noncomputable def muPair {p k : Nat} [Fact (Nat.Prime p)]
    (V W : Submodule (ZMod p) (Fin k → ZMod p)) : Nat :=
  if h : (muPairSet V W).Nonempty then ((muPairSet V W).image hw).min' (h.image hw) else 0

/-- Any vector `x ∈ ann V \ ann W` upper-bounds `muPair V W`. -/
theorem muPair_le_hw {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} {x : Fin k → ZMod p}
    (hxV : x ∈ ann V) (hxW : x ∉ ann W) : muPair V W ≤ hw x := by
  have hmem : x ∈ muPairSet V W := mem_muPairSet.mpr ⟨hxV, hxW⟩
  have hne : (muPairSet V W).Nonempty := ⟨x, hmem⟩
  unfold muPair
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ (hw x) (Finset.mem_image_of_mem hw hmem)

/-- If `V < W`, there exists a witness `x ∈ ann V \ ann W` achieving `hw x = muPair V W`. -/
theorem exists_eq_muPair {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) :
    ∃ x : Fin k → ZMod p, x ∈ ann V ∧ x ∉ ann W ∧ hw x = muPair V W := by
  have hlt : ann W < ann V := ann_lt_ann_iff.mpr hVW
  have hex : ∃ x, x ∈ ann V ∧ x ∉ ann W := by
    by_contra h
    push Not at h
    exact ne_of_lt hlt (le_antisymm hlt.le h)
  rcases hex with ⟨x₀, hx₀V, hx₀W⟩
  have hne : (muPairSet V W).Nonempty := ⟨x₀, mem_muPairSet.mpr ⟨hx₀V, hx₀W⟩⟩
  have hmin_mem : ((muPairSet V W).image hw).min' (hne.image hw) ∈ (muPairSet V W).image hw :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmin_mem with ⟨x, hxS, hwx⟩
  have hx' : x ∈ ann V ∧ x ∉ ann W := mem_muPairSet.mp hxS
  refine ⟨x, hx'.1, hx'.2, ?_⟩
  unfold muPair
  simp only [hne, ↓reduceDIte]
  exact hwx

/-- Universal lower bound on `muPair V W` when `V < W`. -/
theorem le_muPair {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) {m : Nat}
    (h : ∀ x : Fin k → ZMod p, x ∈ ann V → x ∉ ann W → m ≤ hw x) : m ≤ muPair V W := by
  obtain ⟨x, hxV, hxW, hwx⟩ := exists_eq_muPair hVW
  rw [← hwx]; exact h x hxV hxW

/-- Whenever `V < W`, `1 ≤ muPair V W`. -/
theorem one_le_muPair {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) : 1 ≤ muPair V W := by
  refine le_muPair hVW fun x _ hxW => ?_
  have hx0 : x ≠ 0 := fun h0 => hxW (h0 ▸ (ann W).zero_mem)
  exact hw_pos_iff.mpr hx0

/-- Finite set of vectors outside `V` (using classical decidability consistently). -/
noncomputable def muSubSet {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) : Finset (Fin k → ZMod p) := by
  classical
  exact Finset.univ.filter (fun w : Fin k → ZMod p => w ∉ V)

/-- Membership characterization for `muSubSet`. -/
@[simp] theorem mem_muSubSet {p k : Nat} [Fact (Nat.Prime p)]
    {V : Submodule (ZMod p) (Fin k → ZMod p)} {w : Fin k → ZMod p} :
    w ∈ muSubSet V ↔ w ∉ V := by
  classical
  simp [muSubSet]

/-- **He–Rossman (2023) Definition 24 (`muSub`):**
Maximum of `muPair V W` over all codimension-1 super-subspaces `W = V ⊔ span {w}` (`w ∉ V`),
or `0` when `V = ⊤`. -/
noncomputable def muSub {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) : Nat :=
  if h : (muSubSet V).Nonempty then
    ((muSubSet V).image fun w => muPair V (V ⊔ Submodule.span (ZMod p) {w})).max' (h.image _)
  else 0

/-- `muSub ⊤ = 0`. -/
@[simp] theorem muSub_top {p k : Nat} [Fact (Nat.Prime p)] :
    muSub (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) = 0 := by
  unfold muSub
  have hempty : ¬ (muSubSet (⊤ : Submodule (ZMod p) (Fin k → ZMod p))).Nonempty := by
    rintro ⟨w, hw⟩
    exact (mem_muSubSet.mp hw) (Submodule.mem_top)
  simp only [hempty, ↓reduceDIte]

/-- For every `W > V` with `finrank W = finrank V + 1`, `muPair V W ≤ muSub V`. -/
theorem muPair_le_muSub {p k : Nat} [Fact (Nat.Prime p)]
    {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W)
    (hdim : Module.finrank (ZMod p) W = Module.finrank (ZMod p) V + 1) :
    muPair V W ≤ muSub V := by
  have hex : ∃ w ∈ W, w ∉ V := by
    by_contra h
    push Not at h
    exact ne_of_lt hVW (le_antisymm hVW.le h)
  rcases hex with ⟨w, hwW, hwV⟩
  have hWeq : V ⊔ Submodule.span (ZMod p) {w} = W := by
    have hle : V ⊔ Submodule.span (ZMod p) {w} ≤ W :=
      sup_le hVW.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW))
    have hfr := finrank_sup_span_singleton V hwV
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← hWeq]
  have hmem : w ∈ muSubSet V := mem_muSubSet.mpr hwV
  have hne : (muSubSet V).Nonempty := ⟨w, hmem⟩
  unfold muSub
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max'
    ((muSubSet V).image fun w => muPair V (V ⊔ Submodule.span (ZMod p) {w}))
    _ (Finset.mem_image_of_mem _ hmem)

/-- Whenever `V < ⊤`, there exists `W > V` with `finrank W = finrank V + 1` and
`muPair V W = muSub V`. -/
theorem exists_cov_eq_muSub {p k : Nat} [Fact (Nat.Prime p)]
    {V : Submodule (ZMod p) (Fin k → ZMod p)} (hV : V < ⊤) :
    ∃ W : Submodule (ZMod p) (Fin k → ZMod p),
      V < W ∧ Module.finrank (ZMod p) W = Module.finrank (ZMod p) V + 1 ∧
      muPair V W = muSub V := by
  have hex : ∃ w : Fin k → ZMod p, w ∉ V := by
    by_contra h
    push Not at h
    exact ne_of_lt hV (eq_top_iff.mpr fun w _ => h w)
  rcases hex with ⟨w₀, hw₀⟩
  have hne : (muSubSet V).Nonempty := ⟨w₀, mem_muSubSet.mpr hw₀⟩
  have hmax_mem := Finset.max'_mem
    ((muSubSet V).image fun w => muPair V (V ⊔ Submodule.span (ZMod p) {w})) (hne.image _)
  rcases Finset.mem_image.mp hmax_mem with ⟨w, hwC, hmu⟩
  have hwV : w ∉ V := mem_muSubSet.mp hwC
  refine ⟨V ⊔ Submodule.span (ZMod p) {w}, ?_, finrank_sup_span_singleton V hwV, ?_⟩
  · refine lt_of_le_of_ne le_sup_left fun heq => hwV ?_
    rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  · unfold muSub
    simp only [hne, ↓reduceDIte]
    exact hmu

/-- **Self-Contained Greedy-Basis Proof of He–Rossman Lemma 27 (Rossman LMCS 2019 Lemma 3.5):**
Given `U ≤ H < W ≤ 𝔽_p^k` with `dim W = dim H + 1`, constructs `T > U` with `dim T = dim U + 1`,
`H ⊔ T = W`, and `muPair H W ≤ (dim H - dim U + 1) * muPair U T`. -/
theorem hr23_lemma27_greedy_basis {p k : Nat} [Fact (Nat.Prime p)]
    {U H W : Submodule (ZMod p) (Fin k → ZMod p)} (hUH : U ≤ H) (hHW : H < W)
    (hdim : Module.finrank (ZMod p) W = Module.finrank (ZMod p) H + 1) :
    ∃ T : Submodule (ZMod p) (Fin k → ZMod p),
      U < T ∧ Module.finrank (ZMod p) T = Module.finrank (ZMod p) U + 1 ∧
      H ⊔ T = W ∧
      muPair H W ≤ (Module.finrank (ZMod p) H - Module.finrank (ZMod p) U + 1) * muPair U T := by
  let r : Nat := Module.finrank (ZMod p) H - Module.finrank (ZMod p) U
  have hfr_le : Module.finrank (ZMod p) U ≤ Module.finrank (ZMod p) H := Submodule.finrank_mono hUH
  have hfr_annU := finrank_ann_add_finrank U
  have hfr_annH := finrank_ann_add_finrank H
  have hfr_annW := finrank_ann_add_finrank W
  have hannW_le_H : ann W ≤ ann H := ann_antitone hHW.le
  have hannH_le_U : ann H ≤ ann U := ann_antitone hUH
  -- Build a greedy chain `S_0 = ann W < S_1 < ... < S_m ≤ ann U` by induction on `m ≤ r`.
  have hchain : ∀ m : Nat, m ≤ r →
      ∃ (S : Fin (m + 1) → Submodule (ZMod p) (Fin k → ZMod p))
        (u : Fin m → Fin k → ZMod p),
        S 0 = ann W ∧
        (∀ i : Fin m, S i.succ = S i.castSucc ⊔ Submodule.span (ZMod p) {u i}) ∧
        (∀ i : Fin (m + 1), S i ≤ ann U) ∧
        (∀ i : Fin (m + 1), S i ⊓ ann H = ann W) ∧
        (∀ i : Fin (m + 1), Module.finrank (ZMod p) (S i) =
          Module.finrank (ZMod p) (ann W) + i.1) ∧
        (∀ i : Fin m, u i ∈ ann U ∧ u i ∉ S i.castSucc ⊔ ann H ∧
          ∀ v : Fin k → ZMod p, v ∈ ann U → v ∉ S i.castSucc ⊔ ann H → hw (u i) ≤ hw v) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ann W, Fin.elim0, rfl, fun i => i.elim0,
        fun _ => le_trans hannW_le_H hannH_le_U,
        fun _ => inf_eq_left.mpr hannW_le_H,
        fun i => by simp [Fin.eq_zero i],
        fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨S, u, hS0, hSstep, hSU, hSinf, hSdim, hu⟩ := ih (by omega)
      let Sm := S (Fin.last m)
      have hsup_le : Sm ⊔ ann H ≤ ann U := sup_le (hSU (Fin.last m)) hannH_le_U
      have hsup_dim : Module.finrank (ZMod p) ↥(Sm ⊔ ann H) =
          Module.finrank (ZMod p) (ann H) + m := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq Sm (ann H)
        rw [hSinf (Fin.last m), hSdim (Fin.last m)] at hmod
        simp only [Fin.val_last] at hmod
        omega
      have hlt_annU : Sm ⊔ ann H < ann U := by
        refine lt_of_le_of_ne hsup_le fun heq => ?_
        have hfr := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) =>
          Module.finrank (ZMod p) M) heq
        rw [hsup_dim] at hfr
        omega
      have hex_cand : ∃ v : Fin k → ZMod p, v ∈ ann U ∧ v ∉ Sm ⊔ ann H := by
        by_contra h
        push Not at h
        exact ne_of_lt hlt_annU (le_antisymm hsup_le h)
      classical
      let Cand := Finset.univ.filter (fun v : Fin k → ZMod p => v ∈ ann U ∧ v ∉ Sm ⊔ ann H)
      have hCand_ne : Cand.Nonempty := by
        rcases hex_cand with ⟨v, hv1, hv2⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1, hv2⟩⟩
      obtain ⟨u_new, hu_new_mem, hu_new_min⟩ := Finset.exists_min_image Cand hw hCand_ne
      have hu_new_prop : u_new ∈ ann U ∧ u_new ∉ Sm ⊔ ann H := (Finset.mem_filter.mp hu_new_mem).2
      have hu_new_not_Sm : u_new ∉ Sm := fun h => hu_new_prop.2 (Submodule.mem_sup_left h)
      let S_next := Sm ⊔ Submodule.span (ZMod p) {u_new}
      have hS_next_le : S_next ≤ ann U :=
        sup_le (hSU (Fin.last m)) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_new_prop.1))
      have hS_next_inf : S_next ⊓ ann H = ann W := by
        apply le_antisymm
        · rintro x ⟨hxS, hxH⟩
          rcases Submodule.mem_sup.mp hxS with ⟨s, hs, t, ht, rfl⟩
          rcases Submodule.mem_span_singleton.mp ht with ⟨a, rfl⟩
          by_cases ha : a = 0
          · have : s ∈ Sm ⊓ ann H := ⟨hs, by simpa [ha] using hxH⟩
            rw [hSinf (Fin.last m)] at this
            simpa [ha] using this
          · exfalso
            have hmem : a • u_new ∈ Sm ⊔ ann H := by
              have h1 : s + a • u_new ∈ Sm ⊔ ann H := Submodule.mem_sup_right hxH
              have h2 : s ∈ Sm ⊔ ann H := Submodule.mem_sup_left hs
              have hsub := (Sm ⊔ ann H).sub_mem h1 h2
              simpa using hsub
            have hu_in : u_new ∈ Sm ⊔ ann H := by
              have hsm := (Sm ⊔ ann H).smul_mem a⁻¹ hmem
              simpa [smul_smul, inv_mul_cancel₀ ha] using hsm
            exact hu_new_prop.2 hu_in
        · exact le_inf (le_trans (by rw [← hSinf (Fin.last m)]; exact inf_le_left) le_sup_left)
            hannW_le_H
      have hS_next_dim : Module.finrank (ZMod p) S_next =
          Module.finrank (ZMod p) (ann W) + (m + 1) := by
        rw [finrank_sup_span_singleton Sm hu_new_not_Sm, hSdim (Fin.last m)]
        simp only [Fin.val_last]; omega
      refine ⟨Fin.snoc S S_next, Fin.snoc u u_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (Fin.snoc (α := fun _ => Submodule (ZMod p) (Fin k → ZMod p)) S S_next)
          (0 : Fin (m + 1)).castSucc = ann W
        rw [Fin.snoc_castSucc]; exact hS0
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hlast_s : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [hlast_s, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
        · have hsuc : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hsuc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hSstep j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hS_next_le
        · rw [Fin.snoc_castSucc]; exact hSU j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hS_next_inf
        · rw [Fin.snoc_castSucc]; exact hSinf j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hS_next_dim
        · rw [Fin.snoc_castSucc]; exact hSdim j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          refine ⟨hu_new_prop.1, hu_new_prop.2, fun v hv1 hv2 => ?_⟩
          exact hu_new_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1, hv2⟩)
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hu j
  obtain ⟨S, u, hS0, hSstep, hSU, hSinf, hSdim, hu⟩ := hchain r le_rfl
  -- Monotonicity of the chain `S`.
  have hSmono : ∀ {a b : Fin (r + 1)}, a ≤ b → S a ≤ S b := by
    intro a b hab
    have hstep_le : ∀ j : Fin r, S j.castSucc ≤ S j.succ := fun j => by
      rw [hSstep j]; exact le_sup_left
    have hnat : ∀ (d : Nat) (hbd : a.1 + d ≤ r), S a ≤ S ⟨a.1 + d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro hbd
        exact le_trans (ihd (by omega)) (hstep_le ⟨a.1 + d, by omega⟩)
    have h := hnat (b.1 - a.1) (by omega)
    have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (r + 1)) = b := Fin.ext (by simp; omega)
    rwa [heq] at h
  -- Every `u i` lies in `S i.succ`.
  have hu_mem_S : ∀ i : Fin r, u i ∈ S i.succ := fun i => by
    rw [hSstep i]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (u i))
  -- Exact decomposition: every vector in `S m` is `w + ∑_{i < m} c_i • u_i` with `w ∈ ann W`.
  have hS_decomp : ∀ (m : Nat) (hm : m ≤ r) (x : Fin k → ZMod p), x ∈ S ⟨m, by omega⟩ →
      ∃ (w : Fin k → ZMod p) (c : Fin r → ZMod p),
        w ∈ ann W ∧ (∀ i : Fin r, m ≤ i.1 → c i = 0) ∧
        x = w + ∑ i : Fin r, c i • u i := by
    intro m
    induction m with
    | zero =>
      intro _ x hx
      refine ⟨x, 0, by rwa [← hS0], fun _ _ => rfl, by simp⟩
    | succ m ihm =>
      intro hm x hx
      have hx' : x ∈ S ⟨m, by omega⟩ ⊔ Submodule.span (ZMod p) {u ⟨m, by omega⟩} := by
        simpa using (hSstep ⟨m, by omega⟩) ▸ hx
      rcases Submodule.mem_sup.mp hx' with ⟨s, hs, t, ht, rfl⟩
      rcases Submodule.mem_span_singleton.mp ht with ⟨a, rfl⟩
      obtain ⟨w, c, hwW, hc0, rfl⟩ := ihm (by omega) s hs
      let mFin : Fin r := ⟨m, by omega⟩
      let c' : Fin r → ZMod p := Function.update c mFin a
      refine ⟨w, c', hwW, fun i hi => ?_, ?_⟩
      · have hne : i ≠ mFin := fun h => by subst h; simp [mFin] at hi
        simp [c', hne, hc0 i (by omega)]
      · have hsum : ∑ i : Fin r, c' i • u i =
            (∑ i : Fin r, c i • u i) + a • u mFin := by
          have hcm : c mFin = 0 := hc0 mFin le_rfl
          have h1 : ∑ i : Fin r, c' i • u i =
              c' mFin • u mFin + ∑ i ∈ Finset.univ.erase mFin, c' i • u i :=
            (Finset.add_sum_erase Finset.univ (fun i => c' i • u i) (Finset.mem_univ mFin)).symm
          have h2 : ∑ i : Fin r, c i • u i =
              c mFin • u mFin + ∑ i ∈ Finset.univ.erase mFin, c i • u i :=
            (Finset.add_sum_erase Finset.univ (fun i => c i • u i) (Finset.mem_univ mFin)).symm
          have herase : ∑ i ∈ Finset.univ.erase mFin, c' i • u i =
              ∑ i ∈ Finset.univ.erase mFin, c i • u i :=
            Finset.sum_congr rfl fun i hi => by
              have hne : i ≠ mFin := (Finset.mem_erase.mp hi).1
              simp [c', hne]
          rw [h1, h2, hcm, zero_smul, zero_add, herase, add_comm]
          simp [c']
        rw [hsum, add_assoc]
  -- Define `T := ann (S (Fin.last r))`.
  let Sr := S (Fin.last r)
  let T : Submodule (ZMod p) (Fin k → ZMod p) := ann Sr
  have hUT : U ≤ T := by
    rw [← ann_ann U]
    exact ann_antitone (hSU (Fin.last r))
  have hTdim : Module.finrank (ZMod p) T = Module.finrank (ZMod p) U + 1 := by
    have hfrT : Module.finrank (ZMod p) T + Module.finrank (ZMod p) Sr = k :=
      finrank_ann_add_finrank Sr
    have hSr : Module.finrank (ZMod p) Sr = Module.finrank (ZMod p) (ann W) + r := by
      simpa [Sr] using hSdim (Fin.last r)
    omega
  have hU_lt_T : U < T := lt_of_le_of_ne hUT fun heq => by
    have hfr := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) =>
      Module.finrank (ZMod p) M) heq
    omega
  have hHT_eq_W : H ⊔ T = W := by
    have hann_eq : ann (H ⊔ T) = ann W := by
      rw [ann_sup, ann_ann, inf_comm]
      exact hSinf (Fin.last r)
    have := congrArg ann hann_eq
    simpa [ann_ann] using this
  have hSr_sup_annH : Sr ⊔ ann H = ann U := by
    have hle : Sr ⊔ ann H ≤ ann U := sup_le (hSU (Fin.last r)) hannH_le_U
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Sr (ann H)
    have hSr : Module.finrank (ZMod p) Sr = Module.finrank (ZMod p) (ann W) + r := by
      simpa [Sr] using hSdim (Fin.last r)
    have hinfS : Sr ⊓ ann H = ann W := hSinf (Fin.last r)
    rw [hinfS, hSr] at hmod
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨T, hU_lt_T, hTdim, hHT_eq_W, ?_⟩
  obtain ⟨v, hvU, hvT, hwv⟩ := exists_eq_muPair hU_lt_T
  rw [← hwv]
  have hv_not_Sr : v ∉ Sr := by simpa [T, ann_ann] using hvT
  have hv_mem : v ∈ Sr ⊔ ann H := hSr_sup_annH ▸ hvU
  rcases Submodule.mem_sup.mp hv_mem with ⟨s, hsSr, h, hhH, rfl⟩
  obtain ⟨w, c, hwW, _, rfl⟩ := hS_decomp r le_rfl s hsSr
  let h' : Fin k → ZMod p := w + h
  have hh'_annH : h' ∈ ann H := (ann H).add_mem (hannW_le_H hwW) hhH
  have hh'_not_annW : h' ∉ ann W := by
    intro hh'W
    apply hv_not_Sr
    have hw_Sr : h' ∈ Sr := hSmono (Fin.zero_le _) (hS0.symm ▸ hh'W)
    have hsum_Sr : ∑ i : Fin r, c i • u i ∈ Sr :=
      Sr.sum_mem fun i _ => Sr.smul_mem (c i) (hSmono (Fin.le_last i.succ) (hu_mem_S i))
    have heq : w + (∑ i : Fin r, c i • u i) + h = h' + ∑ i : Fin r, c i • u i := by
      simp only [h']; abel
    rw [heq]
    exact Sr.add_mem hw_Sr hsum_Sr
  have hmu_le_h' : muPair H W ≤ hw h' := muPair_le_hw hh'_annH hh'_not_annW
  let nz := Finset.univ.filter (fun i : Fin r => c i ≠ 0)
  by_cases hnz : nz.Nonempty
  · let j := nz.max' hnz
    have hj_mem : j ∈ nz := Finset.max'_mem nz hnz
    have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hci_zero : ∀ i : Fin r, j < i → c i = 0 := fun i hi => by
      by_contra hne
      have him : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_le_of_gt hi (Finset.le_max' nz i him)
    -- Show `v ∉ S j.castSucc ⊔ ann H`.
    have hv_not_Sj : (w + ∑ i : Fin r, c i • u i) + h ∉ S j.castSucc ⊔ ann H := by
      intro hvSj
      have hlt_mem : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i < j), c i • u i ∈
          S j.castSucc ⊔ ann H :=
        Submodule.mem_sup_left <| (S j.castSucc).sum_mem fun i hi => by
          have hij : i < j := (Finset.mem_filter.mp hi).2
          have hle : i.succ ≤ j.castSucc := by show i.1 + 1 ≤ j.1; exact hij
          exact (S j.castSucc).smul_mem (c i) (hSmono hle (hu_mem_S i))
      have hsplit_sum : ∑ i : Fin r, c i • u i =
          c j • u j + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i < j), c i • u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (fun i => i < j)]
        have hzero : ∑ i ∈ (Finset.univ.erase j).filter (fun i => ¬ i < j), c i • u i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have h1 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
            have h2 : ¬ i < j := (Finset.mem_filter.mp hi).2
            have hgt : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
            rw [hci_zero i hgt, zero_smul]
        rw [hzero, add_zero]
        refine Finset.sum_congr (by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩) fun _ _ => rfl
      have hcj_mem : c j • u j ∈ S j.castSucc ⊔ ann H := by
        have hsub1 := (S j.castSucc ⊔ ann H).sub_mem hvSj (Submodule.mem_sup_right hh'_annH)
        have hsub2 := (S j.castSucc ⊔ ann H).sub_mem hsub1 hlt_mem
        have heq : (w + ∑ i : Fin r, c i • u i) + h - h' -
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i < j), c i • u i = c j • u j := by
          rw [hsplit_sum]; simp only [h']; abel
        rwa [heq] at hsub2
      have huj_mem : u j ∈ S j.castSucc ⊔ ann H := by
        have hsm := (S j.castSucc ⊔ ann H).smul_mem (c j)⁻¹ hcj_mem
        simpa [smul_smul, inv_mul_cancel₀ hcj] using hsm
      exact (hu j).2.1 huj_mem
    -- Every `i ≤ j` satisfies `hw (u i) ≤ hw v`.
    have hu_le_v : ∀ i : Fin r, i ≤ j → hw (u i) ≤ hw ((w + ∑ l : Fin r, c l • u l) + h) := by
      intro i hij
      have hnot_Si : (w + ∑ l : Fin r, c l • u l) + h ∉ S i.castSucc ⊔ ann H := fun hmem =>
        hv_not_Sj (sup_le_sup_right (hSmono (show i.castSucc ≤ j.castSucc from hij)) (ann H) hmem)
      exact (hu i).2.2 _ hvU hnot_Si
    -- Triangle inequality for `h' = v - ∑_{i ≤ j} c i • u i`.
    have hh'_eq : h' = ((w + ∑ i : Fin r, c i • u i) + h) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j), c i • u i := by
      have hsum_le : ∑ i : Fin r, c i • u i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j), c i • u i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i ≤ j)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i ≤ j), c i • u i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [hci_zero i (not_le.mp (Finset.mem_filter.mp hi).2), zero_smul]
        rw [hzero, add_zero]
      rw [← hsum_le]; simp only [h']; abel
    have hhw_h' : hw h' ≤ hw ((w + ∑ i : Fin r, c i • u i) + h) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j), hw (c i • u i) := by
      rw [hh'_eq]
      exact le_trans (hw_sub_le _ _) (Nat.add_le_add_left (hw_sum_le _ _) _)
    have hsum_bd : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j), hw (c i • u i) ≤
        r * hw ((w + ∑ i : Fin r, c i • u i) + h) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j), hw (c i • u i)
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j),
              hw ((w + ∑ l : Fin r, c l • u l) + h) :=
            Finset.sum_le_sum fun i hi =>
              le_trans (hw_smul_le (c i) (u i)) (hu_le_v i (Finset.mem_filter.mp hi).2)
        _ = (Finset.univ.filter (fun i : Fin r => i ≤ j)).card *
              hw ((w + ∑ l : Fin r, c l • u l) + h) := by simp
        _ ≤ r * hw ((w + ∑ l : Fin r, c l • u l) + h) :=
            Nat.mul_le_mul_right _ (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin r)) _)
    calc muPair H W ≤ hw h' := hmu_le_h'
      _ ≤ hw ((w + ∑ i : Fin r, c i • u i) + h) + r * hw ((w + ∑ i : Fin r, c i • u i) + h) :=
        le_trans hhw_h' (Nat.add_le_add_left hsum_bd _)
      _ = (r + 1) * hw ((w + ∑ i : Fin r, c i • u i) + h) := by ring
  · have hc_all0 : ∀ i : Fin r, c i = 0 := fun i => by
      by_contra hne
      exact hnz ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    have hv_eq_h' : (w + ∑ i : Fin r, c i • u i) + h = h' := by
      have hsum0 : ∑ i : Fin r, c i • u i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc_all0 i, zero_smul]
      rw [hsum0, add_zero]
    rw [hv_eq_h']
    exact le_trans hmu_le_h' (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))

/-- **Repaired He–Rossman (2023) Lemma 28 (Binary Intersection):**
For any `H₁, H₂ ≤ 𝔽_p^k`, `muSub (H₁ ⊓ H₂) ≤ muSub H₁` or `muSub (H₁ ⊓ H₂) ≤ muSub H₂`.
Directly repairs the published proof by observing `ann H_i \ ann (W ⊔ H_i) ⊆ ann H \ ann W`,
dropping the false intermediate claims `|y_2| ≤ |y|` and `y_2 = argmin`. -/
theorem hr23_lemma28_inf_repaired {p k : Nat} [Fact (Nat.Prime p)]
    (H₁ H₂ : Submodule (ZMod p) (Fin k → ZMod p)) :
    muSub (H₁ ⊓ H₂) ≤ muSub H₁ ∨ muSub (H₁ ⊓ H₂) ≤ muSub H₂ := by
  by_cases htop : H₁ ⊓ H₂ = ⊤
  · left; rw [htop, muSub_top]; exact Nat.zero_le _
  have hlt : H₁ ⊓ H₂ < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨W, hHW, hWdim, hmuW⟩ := exists_cov_eq_muSub hlt
  have hann_lt : ann W < ann (H₁ ⊓ H₂) := ann_lt_ann_iff.mpr hHW
  rw [ann_inf] at hann_lt
  have hnot_both : ¬ (ann H₁ ≤ ann W ∧ ann H₂ ≤ ann W) := fun ⟨h1, h2⟩ =>
    not_le_of_gt hann_lt (sup_le h1 h2)
  have step : ∀ A B : Submodule (ZMod p) (Fin k → ZMod p),
      H₁ ⊓ H₂ = A ⊓ B → ¬ (ann B ≤ ann W) → muSub (H₁ ⊓ H₂) ≤ muSub B := by
    intro A B hEq hnotB
    let W' : Submodule (ZMod p) (Fin k → ZMod p) := W ⊔ B
    have hB_lt_W' : B < W' := by
      rw [← ann_lt_ann_iff]
      simp only [W', ann_sup]
      exact lt_of_le_of_ne inf_le_right fun heq =>
        hnotB (heq ▸ inf_le_left)
    have hW'_dim : Module.finrank (ZMod p) W' = Module.finrank (ZMod p) B + 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq W B
      have hle_inf : H₁ ⊓ H₂ ≤ W ⊓ B := le_inf hHW.le (hEq ▸ inf_le_right)
      have hfr_inf : Module.finrank (ZMod p) ↥(H₁ ⊓ H₂) ≤ Module.finrank (ZMod p) ↥(W ⊓ B) :=
        Submodule.finrank_mono hle_inf
      have hfr_lt : Module.finrank (ZMod p) B < Module.finrank (ZMod p) ↥(W ⊔ B) :=
        Submodule.finrank_lt_finrank_of_lt hB_lt_W'
      change Module.finrank (ZMod p) ↥(W ⊔ B) = Module.finrank (ZMod p) B + 1
      omega
    have hpair_le : muPair (H₁ ⊓ H₂) W ≤ muPair B W' := by
      refine le_muPair hB_lt_W' fun x hxB hxW' => ?_
      have hxH : x ∈ ann (H₁ ⊓ H₂) := ann_antitone (hEq ▸ inf_le_right) hxB
      have hxW : x ∉ ann W := fun hxW => hxW' (by rw [ann_sup]; exact ⟨hxW, hxB⟩)
      exact muPair_le_hw hxH hxW
    exact le_trans (hmuW.symm.le.trans hpair_le) (muPair_le_muSub hB_lt_W' hW'_dim)
  by_cases h2 : ann H₂ ≤ ann W
  · left
    have h1 : ¬ (ann H₁ ≤ ann W) := fun h1 => hnot_both ⟨h1, h2⟩
    exact step H₂ H₁ (inf_comm H₁ H₂) h1
  · right
    exact step H₁ H₂ rfl h2

/-- Repaired `Lemma 28` for arbitrary finite intersections (`Fin r`, `1 ≤ r`). -/
theorem hr23_lemma28_iInf {p k : Nat} [Fact (Nat.Prime p)] :
    ∀ {r : Nat}, 1 ≤ r → ∀ (Hs : Fin r → Submodule (ZMod p) (Fin k → ZMod p)),
      ∃ i : Fin r, muSub (⨅ j : Fin r, Hs j) ≤ muSub (Hs i)
  | 0, hr, _ => absurd hr (by omega)
  | 1, _, Hs => ⟨0, by
      have hEq : (⨅ j : Fin 1, Hs j) = Hs 0 := by
        apply le_antisymm (iInf_le Hs 0) (le_iInf fun j => by rw [Fin.eq_zero j])
      rw [hEq]⟩
  | r + 2, _, Hs => by
    let Htail := ⨅ j : Fin (r + 1), Hs j.succ
    have hEq : (⨅ j : Fin (r + 2), Hs j) = Hs 0 ⊓ Htail := by
      apply le_antisymm
      · exact le_inf (iInf_le Hs 0) (le_iInf fun j => iInf_le Hs j.succ)
      · exact le_iInf fun j => Fin.cases inf_le_left (fun j' => le_trans inf_le_right (iInf_le _ j')) j
    rw [hEq]
    rcases hr23_lemma28_inf_repaired (Hs 0) Htail with h0 | hrest
    · exact ⟨0, h0⟩
    · obtain ⟨j, hj⟩ := hr23_lemma28_iInf (Nat.succ_pos r) (fun j : Fin (r + 1) => Hs j.succ)
      exact ⟨j.succ, le_trans hrest hj⟩

/-- **Explicit `𝔽_2^3` Counterexample to the Published `Lemma 28` Intermediate Claims:**
With `H₁^⊥ = ⟨(1,1,0)⟩`, `H₂^⊥ = ⟨(0,1,1), (1,1,1)⟩`, `W^⊥ = ⟨(1,0,0), (1,1,0)⟩`, and
`H = H₁ ⊓ H₂ = ⊥`, the vector `y = (0,0,1) = y₁ + y₂` (`y₁ = (1,1,0) ∈ H₁^⊥ ∩ W^⊥`,
`y₂ = (1,1,1) ∈ H₂^⊥ \ W^⊥`) achieves `|y| = 1 = muPair H W`, yet `|y₂| = 3 > 1 = |y|` and
`v = (0,1,1) ∈ H₂^⊥ \ (W + H₂)^⊥` satisfies `|v| = 2 < 3 = |y₂|`, refuting both `|y₂| ≤ |y|` and
`y₂ = argmin_{x ∈ H₂^⊥ \ (W + H₂)^⊥} |x|` in He–Rossman (2023) pp. 20–21. -/
theorem hr23_lemma28_f2_3_counterexample :
    let y₁ : Fin 3 → ZMod 2 := ![1, 1, 0]
    let y₂ : Fin 3 → ZMod 2 := ![1, 1, 1]
    let v : Fin 3 → ZMod 2 := ![0, 1, 1]
    let y : Fin 3 → ZMod 2 := ![0, 0, 1]
    let H₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := ann (Submodule.span (ZMod 2) {y₁})
    let H₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := ann (Submodule.span (ZMod 2) {v, y₂})
    let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      ann (Submodule.span (ZMod 2) {![(1 : ZMod 2), 0, 0], y₁})
    let H := H₁ ⊓ H₂
    y = y₁ + y₂ ∧
    y₁ ∈ ann H₁ ∧ y₂ ∈ ann H₂ ∧ y₁ ∈ ann W ∧ y₂ ∉ ann W ∧
    y ∈ ann H ∧ y ∉ ann W ∧
    H < W ∧ Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) H + 1 ∧
    hw y = 1 ∧ muPair H W = 1 ∧
    hw y < hw y₂ ∧
    v ∈ ann H₂ ∧ v ∉ ann (W ⊔ H₂) ∧ hw v < hw y₂ := by
  have hadd2 : ∀ a b : ZMod 2, a = (a + b) + b := by decide
  have hy_eq_c : (![(0 : ZMod 2), 0, 1] : Fin 3 → ZMod 2) = ![1, 1, 0] + ![1, 1, 1] := by decide
  have he0_c : (![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) = ![1, 1, 0] + ![0, 1, 1] + ![0, 0, 1] := by
    decide
  have he1_c : (![(0 : ZMod 2), 1, 0] : Fin 3 → ZMod 2) = ![0, 1, 1] + ![0, 0, 1] := by decide
  have hy₂2 : (![(1 : ZMod 2), 1, 1] : Fin 3 → ZMod 2) 2 ≠ 0 := by decide
  have hy2 : (![(0 : ZMod 2), 0, 1] : Fin 3 → ZMod 2) 2 ≠ 0 := by decide
  have hv2 : (![(0 : ZMod 2), 1, 1] : Fin 3 → ZMod 2) 2 ≠ 0 := by decide
  have hwy_c : hw (![(0 : ZMod 2), 0, 1] : Fin 3 → ZMod 2) = 1 := by decide
  have hwy₂_c : hw (![(1 : ZMod 2), 1, 1] : Fin 3 → ZMod 2) = 3 := by decide
  have hwv_c : hw (![(0 : ZMod 2), 1, 1] : Fin 3 → ZMod 2) = 2 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro y₁ y₂ v y H₁ H₂ W H
  have hy_eq : y = y₁ + y₂ := hy_eq_c
  have hy₁_in : y₁ ∈ ann H₁ := by
    rw [ann_ann]; exact Submodule.subset_span (Set.mem_singleton y₁)
  have hy₂_in : y₂ ∈ ann H₂ := by
    rw [ann_ann]; exact Submodule.subset_span (by simp)
  have hv_in : v ∈ ann H₂ := by
    rw [ann_ann]; exact Submodule.subset_span (by simp)
  have hy₁_W : y₁ ∈ ann W := by
    rw [ann_ann]; exact Submodule.subset_span (by simp)
  have hdot_y : ∀ z : Fin 3 → ZMod 2, dotProd z y = z 2 := fun z => by
    simp [dotProd, Fin.sum_univ_three, y]
  have hmem_W_iff : ∀ z : Fin 3 → ZMod 2, z ∈ ann W ↔ z 2 = 0 := by
    intro z
    rw [ann_ann]
    constructor
    · intro hz
      have hle : Submodule.span (ZMod 2) {![(1 : ZMod 2), 0, 0], y₁} ≤
          ann (Submodule.span (ZMod 2) {y}) := by
        rw [Submodule.span_le]
        rintro u (rfl | rfl)
        · change ∀ w ∈ Submodule.span (ZMod 2) {y}, dotProd ![(1 : ZMod 2), 0, 0] w = 0
          intro w hw
          rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
          rw [dotProd_smul_right, hdot_y]; simp
        · change ∀ w ∈ Submodule.span (ZMod 2) {y}, dotProd y₁ w = 0
          intro w hw
          rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
          rw [dotProd_smul_right, hdot_y]; simp [y₁]
      have hzy := hle hz y (Submodule.subset_span (Set.mem_singleton y))
      rwa [hdot_y z] at hzy
    · intro hz2
      have hdecomp : z = (z 0 + z 1) • ![(1 : ZMod 2), 0, 0] + z 1 • y₁ := by
        funext i; fin_cases i
        · simpa [y₁] using hadd2 (z 0) (z 1)
        · simp [y₁]
        · simp [y₁, hz2]
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hy₂_notW : y₂ ∉ ann W := by rw [hmem_W_iff]; exact hy₂2
  have hy_notW : y ∉ ann W := by rw [hmem_W_iff]; exact hy2
  have hv_notW : v ∉ ann W := by rw [hmem_W_iff]; exact hv2
  have hv_notWH₂ : v ∉ ann (W ⊔ H₂) := by rw [ann_sup]; exact fun h => hv_notW h.1
  have hy_inH : y ∈ ann H := by
    rw [ann_inf, hy_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hy₁_in) (Submodule.mem_sup_right hy₂_in)
  have hannH_top : ann H = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have he0 : ![(1 : ZMod 2), 0, 0] = y₁ + v + y := he0_c
    have he1 : ![(0 : ZMod 2), 1, 0] = v + y := he1_c
    have hz_dec : z = z 0 • ![(1 : ZMod 2), 0, 0] + z 1 • ![(0 : ZMod 2), 1, 0] + z 2 • y := by
      funext i; fin_cases i <;> simp [y]
    have hv_H : v ∈ ann H := by rw [ann_inf]; exact Submodule.mem_sup_right hv_in
    have hy₁_H : y₁ ∈ ann H := by rw [ann_inf]; exact Submodule.mem_sup_left hy₁_in
    rw [hz_dec, he0, he1]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ hy₁_H hv_H) hy_inH))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ hv_H hy_inH)))
      (Submodule.smul_mem _ _ hy_inH)
  have hH_bot : H = ⊥ := by
    have := congrArg ann hannH_top
    simpa [ann_ann] using this
  have hW_eq_span_y : W = Submodule.span (ZMod 2) {y} := by
    have hann_span : ann (Submodule.span (ZMod 2) {y}) = ann W := by
      ext z
      rw [hmem_W_iff, mem_ann]
      constructor
      · intro hz
        have hdot := hz y (Submodule.subset_span (Set.mem_singleton y))
        rwa [hdot_y z] at hdot
      · intro hz2 w hw
        rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
        rw [dotProd_smul_right, hdot_y z, hz2, mul_zero]
    have := congrArg ann hann_span
    simpa [ann_ann] using this.symm
  have hy_ne0 : y ≠ 0 := fun h0 => hy2 (congrFun h0 2)
  have hH_lt_W : H < W := by
    rw [hH_bot, hW_eq_span_y]
    refine bot_lt_iff_ne_bot.mpr fun h0 => hy_ne0 ?_
    exact (Submodule.mem_bot (R := ZMod 2)).mp (h0 ▸ Submodule.subset_span (Set.mem_singleton y))
  have hW_dim : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) H + 1 := by
    rw [hH_bot, hW_eq_span_y, finrank_bot, finrank_span_singleton hy_ne0]
  have hwy : hw y = 1 := hwy_c
  have hwy₂ : hw y₂ = 3 := hwy₂_c
  have hwv : hw v = 2 := hwv_c
  have hmu1 : muPair H W = 1 := le_antisymm
    (hwy ▸ muPair_le_hw hy_inH hy_notW) (one_le_muPair hH_lt_W)
  exact ⟨hy_eq, hy₁_in, hy₂_in, hy₁_W, hy₂_notW, hy_inH, hy_notW,
    hH_lt_W, hW_dim, hwy, hmu1, by omega, hv_in, hv_notWH₂, by omega⟩

/-- The zero-sum hyperplane `{x : Fin k → ZMod p | ∑ i, x i = 0}`. -/
def zeroSumSub (p k : Nat) [Fact (Nat.Prime p)] : Submodule (ZMod p) (Fin k → ZMod p) where
  carrier := {x | ∑ i : Fin k, x i = 0}
  add_mem' {x y} hx hy := by
    show ∑ i : Fin k, (x i + y i) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' a x hx := by
    show ∑ i : Fin k, a * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- The annihilator of `zeroSumSub p k` is the diagonal line `span {fun _ => 1}`. -/
theorem ann_zeroSumSub (p k : Nat) [Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    ann (zeroSumSub p k) = Submodule.span (ZMod p) {fun _ : Fin k => (1 : ZMod p)} := by
  have hle : Submodule.span (ZMod p) {fun _ : Fin k => (1 : ZMod p)} ≤ ann (zeroSumSub p k) := by
    rw [Submodule.span_le]
    rintro _ rfl
    change ∀ v ∈ zeroSumSub p k, dotProd (fun _ => (1 : ZMod p)) v = 0
    intro v hv
    have hv' : ∑ i : Fin k, v i = 0 := hv
    simpa [dotProd] using hv'
  have hge : ann (zeroSumSub p k) ≤
      Submodule.span (ZMod p) {fun _ : Fin k => (1 : ZMod p)} := by
    intro x hx
    let j0 : Fin k := ⟨0, by omega⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨x j0, funext fun i => ?_⟩
    by_cases hij : i = j0
    · subst hij; simp
    · let d : Fin k → ZMod p :=
        Pi.single (M := fun _ => ZMod p) j0 1 - Pi.single (M := fun _ => ZMod p) i 1
      have hd : d ∈ zeroSumSub p k := by
        show ∑ l : Fin k, (Pi.single (M := fun _ => ZMod p) j0 (1 : ZMod p) l -
          Pi.single (M := fun _ => ZMod p) i (1 : ZMod p) l) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.sum_pi_single']
        simp
      have hdot := hx d hd
      have hcalc : dotProd x d = x j0 - x i := by
        have hneg : dotProd x (-Pi.single (M := fun _ => ZMod p) i (1 : ZMod p)) = -x i := by
          have := dotProd_smul_right (-1 : ZMod p) x (Pi.single (M := fun _ => ZMod p) i 1)
          simpa using this
        calc dotProd x d
            = dotProd x (Pi.single (M := fun _ => ZMod p) j0 1 +
                -Pi.single (M := fun _ => ZMod p) i 1) := by simp only [d, sub_eq_add_neg]
          _ = dotProd x (Pi.single (M := fun _ => ZMod p) j0 1) +
                dotProd x (-Pi.single (M := fun _ => ZMod p) i 1) := dotProd_add_right _ _ _
          _ = x j0 + -x i := by rw [dotProd_single_right, hneg]
          _ = x j0 - x i := (sub_eq_add_neg _ _).symm
      rw [hcalc] at hdot
      simp [sub_eq_zero.mp hdot]
  exact le_antisymm hge hle

/-- Dimension of `zeroSumSub p k` is `k - 1` for `k ≥ 1`. -/
theorem finrank_zeroSumSub (p k : Nat) [Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    Module.finrank (ZMod p) (zeroSumSub p k) = k - 1 := by
  have h1 := finrank_ann_add_finrank (zeroSumSub p k)
  rw [ann_zeroSumSub p k hk] at h1
  have hne : (fun _ : Fin k => (1 : ZMod p)) ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    exact one_ne_zero this
  rw [finrank_span_singleton hne] at h1
  omega

/-- `muPair (zeroSumSub p k) ⊤ = k` for `k ≥ 1`. -/
theorem muPair_zeroSumSub_top (p k : Nat) [Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    muPair (zeroSumSub p k) ⊤ = k := by
  have hlt : zeroSumSub p k < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hfr := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) =>
      Module.finrank (ZMod p) M) htop
    rw [finrank_zeroSumSub p k hk, finrank_top, Module.finrank_pi] at hfr
    simp at hfr; omega
  apply le_antisymm
  · obtain ⟨x, _, _, hwx⟩ := exists_eq_muPair hlt
    rw [← hwx]; exact hw_le_k x
  · refine le_muPair hlt fun x hx hxTop => ?_
    rw [ann_zeroSumSub p k hk, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h0 => hxTop (by rw [h0, zero_smul]; exact (ann ⊤).zero_mem)
    have hfilt : (Finset.univ.filter fun i : Fin k => (a • fun _ : Fin k => (1 : ZMod p)) i ≠ 0) =
        Finset.univ := by
      ext i; simp [ha0]
    unfold hw
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- `muSub (zeroSumSub p k) = k` for `k ≥ 1`. -/
theorem muSub_zeroSumSub (p k : Nat) [Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    muSub (zeroSumSub p k) = k := by
  have hlt : zeroSumSub p k < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hfr := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) =>
      Module.finrank (ZMod p) M) htop
    rw [finrank_zeroSumSub p k hk, finrank_top, Module.finrank_pi] at hfr
    simp at hfr; omega
  have hdim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) =
      Module.finrank (ZMod p) (zeroSumSub p k) + 1 := by
    rw [finrank_top, Module.finrank_pi, finrank_zeroSumSub p k hk]
    simp; omega
  apply le_antisymm
  · obtain ⟨W, hW, _, hmu⟩ := exists_cov_eq_muSub hlt
    obtain ⟨x, _, _, hwx⟩ := exists_eq_muPair hW
    rw [← hmu, ← hwx]; exact hw_le_k x
  · calc k = muPair (zeroSumSub p k) ⊤ := (muPair_zeroSumSub_top p k hk).symm
      _ ≤ muSub (zeroSumSub p k) := muPair_le_muSub hlt hdim

end FpAnnihilatorWitness

/-! ## Section 2: Shifted-Diagonal to Left-Only Orbit-Collapse Bridge (`collapseOrbitLit`) -/

section LeftOnlyOrbitBridge

/-- Permutation `ψ (ofAdd z)` induced by `ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)`. -/
def cycAct {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (z : ZMod q) :
    Equiv.Perm (Fin n) :=
  ψ (Multiplicative.ofAdd z)

/-- `cycAct ψ 0 = 1`. -/
@[simp] theorem cycAct_zero {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) :
    cycAct ψ 0 = 1 :=
  map_one ψ

/-- `cycAct ψ (a + b) = cycAct ψ a * cycAct ψ b`. -/
@[simp] theorem cycAct_add {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (a b : ZMod q) : cycAct ψ (a + b) = cycAct ψ a * cycAct ψ b :=
  map_mul ψ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

/-- `cycAct ψ (-a) = (cycAct ψ a)⁻¹`. -/
@[simp] theorem cycAct_neg {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (a : ZMod q) : cycAct ψ (-a) = (cycAct ψ a)⁻¹ :=
  map_inv ψ (Multiplicative.ofAdd a)

/-- Commutativity of `cycAct ψ`. -/
theorem cycAct_comm {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (a b : ZMod q) : cycAct ψ a * cycAct ψ b = cycAct ψ b * cycAct ψ a := by
  rw [← cycAct_add, add_comm, cycAct_add]

/-- Product of `cycAct ψ (x j)` over `j : Fin k` equals `cycAct ψ (∑ j, x j)`. -/
theorem wordPermProd_cycAct {q n k : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (x : Fin k → ZMod q) :
    wordPermProd (fun j => cycAct ψ (x j)) = cycAct ψ (∑ j : Fin k, x j) := by
  induction k with
  | zero => simp [wordPermProd]
  | succ k ih =>
    simp only [wordPermProd, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, cycAct_add]
    exact congrArg (cycAct ψ (x 0) * ·) (ih (fun j => x j.succ))

/-- Left-only permutation of `Fin (k * n * n)` induced by `g : Fin k → ZMod q`. -/
def leftOnlyPerm {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat)
    (g : Fin k → ZMod q) : Equiv.Perm (Fin (k * n * n)) :=
  let mid : Equiv.Perm (Fin k × Fin n × Fin n) :=
    { toFun := fun ⟨j, a, b⟩ => (j, cycAct ψ (g j) a, b)
      invFun := fun ⟨j, a, b⟩ => (j, cycAct ψ (-g j) a, b)
      left_inv := fun ⟨j, a, b⟩ => by
        dsimp only
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        rw [← Equiv.Perm.mul_apply, ← cycAct_add, neg_add_cancel, cycAct_zero]; rfl
      right_inv := fun ⟨j, a, b⟩ => by
        dsimp only
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        rw [← Equiv.Perm.mul_apply, ← cycAct_add, add_neg_cancel, cycAct_zero]; rfl }
  ((wordVarEquiv k n).symm.trans mid).trans (wordVarEquiv k n)

/-- Action of `leftOnlyPerm ψ k g` on `wordVarEquiv k n (j, a, b)`. -/
@[simp] theorem leftOnlyPerm_apply {q n k : Nat}
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (g : Fin k → ZMod q)
    (j : Fin k) (a b : Fin n) :
    leftOnlyPerm ψ k g (wordVarEquiv k n (j, a, b)) =
      wordVarEquiv k n (j, cycAct ψ (g j) a, b) := by
  simp [leftOnlyPerm]

/-- Group homomorphism `leftOnlyHom ψ k : Multiplicative (Fin k → ZMod q) →* Equiv.Perm (Fin (k*n*n))`. -/
def leftOnlyHom {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat) :
    Multiplicative (Fin k → ZMod q) →* Equiv.Perm (Fin (k * n * n)) where
  toFun g := leftOnlyPerm ψ k (Multiplicative.toAdd g)
  map_one' := by
    refine Equiv.ext fun idx => ?_
    obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
    simp
  map_mul' g₁ g₂ := by
    refine Equiv.ext fun idx => ?_
    obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
    simp only [Equiv.Perm.mul_apply, leftOnlyPerm_apply, toAdd_mul, Pi.add_apply, cycAct_add]

/-- `leftOnlyHom ψ k` is injective whenever `ψ` is injective and `n ≥ 1`. -/
theorem leftOnlyHom_injective {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) (k : Nat) :
    Function.Injective (leftOnlyHom ψ k) := by
  intro g₁ g₂ heq
  apply Multiplicative.toAdd.injective
  funext j
  have hact : cycAct ψ (Multiplicative.toAdd g₁ j) = cycAct ψ (Multiplicative.toAdd g₂ j) := by
    refine Equiv.ext fun a => ?_
    have h := congrArg (fun π => π (wordVarEquiv k n (j, a, 0))) heq
    simp only [leftOnlyHom, MonoidHom.coe_mk, OneHom.coe_mk, leftOnlyPerm_apply] at h
    exact (Prod.mk.inj (Prod.mk.inj ((wordVarEquiv k n).injective h)).2).1
  exact Multiplicative.ofAdd.injective (hψ hact)

/-- Left-only supergroup `QLeft ψ k ≤ Equiv.Perm (Fin (k * n * n))`. -/
def QLeft {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat) :
    Subgroup (Equiv.Perm (Fin (k * n * n))) :=
  (leftOnlyHom ψ k).range

/-- Group isomorphism `Multiplicative (Fin k → ZMod q) ≃* QLeft ψ k` when `ψ` is injective. -/
noncomputable def leftEquiv {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) (k : Nat) :
    Multiplicative (Fin k → ZMod q) ≃* QLeft ψ k :=
  MulEquiv.ofBijective ((leftOnlyHom ψ k).rangeRestrict)
    ⟨fun _ _ h => leftOnlyHom_injective ψ hψ k (congrArg Subtype.val h),
     (leftOnlyHom ψ k).rangeRestrict_surjective⟩

/-- Underlying permutation of `leftEquiv ψ hψ k (Multiplicative.ofAdd g)` is `leftOnlyPerm ψ k g`. -/
@[simp] theorem leftEquiv_val {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) (k : Nat)
    (g : Fin k → ZMod q) :
    (leftEquiv ψ hψ k (Multiplicative.ofAdd g)).1 = leftOnlyPerm ψ k g :=
  rfl

/-- Action of `leftOnlyPerm ψ k g` on `wordInput (fun j => cycAct ψ (x j))` adds `g` to `x`. -/
theorem permActInput_leftOnlyPerm {q n k : Nat}
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (g x : Fin k → ZMod q) :
    permActInput (leftOnlyPerm ψ k g) (wordInput (fun j => cycAct ψ (x j))) =
      wordInput (fun j => cycAct ψ ((g + x) j)) := by
  funext idx
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  have hinv : (leftOnlyPerm ψ k g)⁻¹ (wordVarEquiv k n (j, a, b)) =
      wordVarEquiv k n (j, cycAct ψ (-g j) a, b) := by
    apply (leftOnlyPerm ψ k g).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq, leftOnlyPerm_apply]
    refine congrArg (wordVarEquiv k n) (Prod.ext rfl (Prod.ext ?_ rfl))
    rw [← Equiv.Perm.mul_apply, ← cycAct_add, add_neg_cancel, cycAct_zero]; rfl
  simp only [permActInput, hinv, wordInput_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Pi.add_apply, cycAct_add, Equiv.Perm.mul_apply]
  constructor
  · intro h
    have h1 := congrArg (cycAct ψ (g j)) h
    rw [← Equiv.Perm.mul_apply, ← cycAct_add, add_neg_cancel, cycAct_zero] at h1
    simpa using h1
  · intro h
    have h1 := congrArg (cycAct ψ (-g j)) h
    rw [← Equiv.Perm.mul_apply, ← cycAct_add, neg_add_cancel, cycAct_zero] at h1
    simpa using h1

/-- Left-only input domain `Ω_ψ = {wordInput (cycAct ψ ∘ x) | x : Fin k → ZMod q}`. -/
def leftOnlyDomain {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat) :
    Set (Fin (k * n * n) → Bool) :=
  {v | ∃ x : Fin k → ZMod q, v = wordInput (fun j => cycAct ψ (x j))}

/-- `leftOnlyDomain ψ k` is invariant under `QLeft ψ k`. -/
theorem leftOnlyDomain_invariant {q n : Nat} (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (k : Nat) : IsDomainInvariant (QLeft ψ k) (leftOnlyDomain ψ k) := by
  rintro ⟨_, ⟨g, rfl⟩⟩ _ ⟨x, rfl⟩
  exact ⟨Multiplicative.toAdd g + x, permActInput_leftOnlyPerm ψ (Multiplicative.toAdd g) x⟩

/-- Canonical orbit of `b : Fin n` under `ψ`. -/
def cycOrbit {q n : Nat} [NeZero q] (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (b : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun z : ZMod q => cycAct ψ z b

/-- Every element belongs to its own orbit. -/
theorem mem_cycOrbit_self {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (b : Fin n) :
    b ∈ cycOrbit ψ b :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩

/-- Orbits are invariant under `cycAct ψ z`. -/
theorem cycOrbit_act {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (z : ZMod q) (b : Fin n) :
    cycOrbit ψ (cycAct ψ z b) = cycOrbit ψ b := by
  ext c
  simp only [cycOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w + z, by simp [cycAct_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨w, rfl⟩
    refine ⟨w - z, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← cycAct_add, sub_add_cancel]

/-- Canonical minimum representative of the `ψ`-orbit of `b`. -/
def repOrb {q n : Nat} [NeZero q] (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (b : Fin n) : Fin n :=
  (cycOrbit ψ b).min' ⟨b, mem_cycOrbit_self ψ b⟩

/-- `repOrb ψ (cycAct ψ z b) = repOrb ψ b`. -/
@[simp] theorem repOrb_act {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (z : ZMod q) (b : Fin n) :
    repOrb ψ (cycAct ψ z b) = repOrb ψ b := by
  simp only [repOrb, cycOrbit_act]

/-- `repOrb ψ b` lies in `cycOrbit ψ b`. -/
theorem repOrb_mem_cycOrbit {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (b : Fin n) :
    repOrb ψ b ∈ cycOrbit ψ b :=
  Finset.min'_mem _ _

/-- Chosen shift `orbShift ψ b : ZMod q` satisfying `cycAct ψ (orbShift ψ b) (repOrb ψ b) = b`. -/
noncomputable def orbShift {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (b : Fin n) : ZMod q :=
  have hex : ∃ z : ZMod q, cycAct ψ z (repOrb ψ b) = b := by
    rcases Finset.mem_image.mp (repOrb_mem_cycOrbit ψ b) with ⟨w, _, hw⟩
    exact ⟨-w, by rw [← hw, ← Equiv.Perm.mul_apply, ← cycAct_add, neg_add_cancel, cycAct_zero]; rfl⟩
  hex.choose

/-- Defining property `cycAct ψ (orbShift ψ b) (repOrb ψ b) = b`. -/
theorem cycAct_orbShift {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (b : Fin n) :
    cycAct ψ (orbShift ψ b) (repOrb ψ b) = b :=
  (show ∃ z : ZMod q, cycAct ψ z (repOrb ψ b) = b from by
    rcases Finset.mem_image.mp (repOrb_mem_cycOrbit ψ b) with ⟨w, _, hw⟩
    exact ⟨-w, by
      rw [← hw, ← Equiv.Perm.mul_apply, ← cycAct_add, neg_add_cancel, cycAct_zero]; rfl⟩).choose_spec

/-- Because `ZMod q` is abelian, any `cycAct ψ d` fixing `repOrb ψ a` also fixes `a`. -/
theorem cycAct_fix_of_fix_repOrb {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) {a : Fin n} {d : ZMod q}
    (hd : cycAct ψ d (repOrb ψ a) = repOrb ψ a) : cycAct ψ d a = a := by
  conv_lhs => rw [← cycAct_orbShift ψ a]
  rw [← Equiv.Perm.mul_apply, cycAct_comm, Equiv.Perm.mul_apply, hd, cycAct_orbShift ψ a]

/-- Leaf size bound for `RawSymFormula.substLit` when each literal maps to size `≤ 1`. -/
theorem rawSymFormula_leafSize_substLit_le {Op : Type} {m m' : Nat}
    (f : Fin m → Bool → RawSymFormula Op m') (hf : ∀ i b, (f i b).leafSize ≤ 1)
    (φ : RawSymFormula Op m) : (φ.substLit f).leafSize ≤ φ.leafSize := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit i b => simp only [RawSymFormula.substLit, RawSymFormula.leafSize]; exact hf i b
  | gate _ cs ih =>
    simp only [RawSymFormula.substLit, RawSymFormula.leafSize, List.map_map]
    exact List.sum_le_sum fun c hc => ih c hc

/-- Leaf size bound for `SymFormula.substLit` when each literal maps to size `≤ 1`. -/
theorem symFormula_leafSize_substLit_le {Op : Type} {m m' : Nat}
    (Φ : SymFormula Op m) (f : Fin m → Bool → RawSymFormula Op m')
    (hf : ∀ i b, (f i b).leafSize ≤ 1) : (Φ.substLit f).leafSize ≤ Φ.leafSize :=
  Quotient.inductionOn Φ fun φ => rawSymFormula_leafSize_substLit_le f hf φ

/-- Depth bound for `RawSymFormula.substLit` when each literal maps to depth `0`. -/
theorem rawSymFormula_depth_substLit_le {Op : Type} {m m' : Nat}
    (f : Fin m → Bool → RawSymFormula Op m') (hf : ∀ i b, (f i b).depth = 0)
    (φ : RawSymFormula Op m) : (φ.substLit f).depth ≤ φ.depth := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit i b => simp [hf i b]
  | gate _ cs ih =>
    simp only [RawSymFormula.substLit, RawSymFormula.depth, List.map_map]
    refine Nat.add_le_add_left ?_ 1
    induction cs with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
      exact max_le_max (ih a (by simp)) (iht fun c hc => ih c (by simp [hc]))

/-- Depth bound for `SymFormula.substLit` when each literal maps to depth `0`. -/
theorem symFormula_depth_substLit_le {Op : Type} {m m' : Nat}
    (Φ : SymFormula Op m) (f : Fin m → Bool → RawSymFormula Op m')
    (hf : ∀ i b, (f i b).depth = 0) : (Φ.substLit f).depth ≤ Φ.depth :=
  Quotient.inductionOn Φ fun φ => rawSymFormula_depth_substLit_le f hf φ

/-- Evaluation equivalence for `SymFormula.substLit` when `f` preserves literal evaluation on `x`. -/
theorem symFormula_evalWith_substLit_eq {Op : Type} {m m' : Nat}
    (gateEval : Op → List Bool → Bool)
    (hperm : ∀ op {bs₁ bs₂ : List Bool}, bs₁.Perm bs₂ → gateEval op bs₁ = gateEval op bs₂)
    (Φ : SymFormula Op m) (f : Fin m → Bool → RawSymFormula Op m')
    (x : Fin m → Bool) (y : Fin m' → Bool)
    (hf : ∀ i b, (f i b).eval gateEval y = (if b then x i else !x i)) :
    (Φ.substLit f).evalWith gateEval hperm y = Φ.evalWith gateEval hperm x := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit f).eval gateEval y = φ.eval gateEval x
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit i b => simp only [RawSymFormula.substLit, RawSymFormula.eval]; exact hf i b
    | gate op cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.eval, List.map_map]
      congr 1; exact List.map_congr_left fun c hc => ih c hc

/-- Equivariance law for `SymFormula.substLit` under literal relabeling. -/
theorem symFormula_smul_substLit {Op : Type} {m m' : Nat}
    (π' : Equiv.Perm (Fin m')) (π : Equiv.Perm (Fin m))
    (f : Fin m → Bool → RawSymFormula Op m')
    (hf : ∀ i b, (f i b).relab π' = f (π i) b) (Φ : SymFormula Op m) :
    π' • Φ.substLit f = (π • Φ).substLit f := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change Quotient.mk _ ((φ.substLit f).relab π') = Quotient.mk _ ((φ.relab π).substLit f)
    congr 1
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit i b => simp only [RawSymFormula.substLit, RawSymFormula.relab]; exact hf i b
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.relab, List.map_map,
        RawSymFormula.gate.injEq, true_and]
      exact List.map_congr_left fun c hc => ih c hc

/-- Orbit-collapse literal substitution converting shifted-diagonal symmetry into left-only symmetry. -/
noncomputable def collapseOrbitLit {Op : Type} {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat)
    (idx : Fin (k * n * n)) (pol : Bool) : RawSymFormula Op (k * n * n) :=
  let ⟨j, a, b⟩ := (wordVarEquiv k n).symm idx
  if repOrb ψ a = repOrb ψ b then
    RawSymFormula.lit (wordVarEquiv k n (j, cycAct ψ (-orbShift ψ b) a, repOrb ψ b)) pol
  else
    RawSymFormula.const (!pol)

/-- Every image of `collapseOrbitLit` has `leafSize ≤ 1` and `depth = 0`. -/
theorem collapseOrbitLit_size_depth {Op : Type} {q n : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat)
    (idx : Fin (k * n * n)) (pol : Bool) :
    (collapseOrbitLit (Op := Op) ψ k idx pol).leafSize ≤ 1 ∧
    (collapseOrbitLit (Op := Op) ψ k idx pol).depth = 0 := by
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  unfold collapseOrbitLit
  simp only [Equiv.symm_apply_apply]
  split_ifs <;> simp

/-- Semantics preservation of `collapseOrbitLit` on every `wordInput (fun j => cycAct ψ (x j))`. -/
theorem collapseOrbitLit_eval {Op : Type} {q n k : Nat} [NeZero q]
    (gateEval : Op → List Bool → Bool)
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (x : Fin k → ZMod q) (idx : Fin (k * n * n)) (pol : Bool) :
    (collapseOrbitLit (Op := Op) ψ k idx pol).eval gateEval
        (wordInput (fun j => cycAct ψ (x j))) =
      (if pol then wordInput (fun j => cycAct ψ (x j)) idx
       else !wordInput (fun j => cycAct ψ (x j)) idx) := by
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  unfold collapseOrbitLit
  simp only [Equiv.symm_apply_apply]
  by_cases horb : repOrb ψ a = repOrb ψ b
  · simp only [horb, ↓reduceIte, RawSymFormula.eval, wordInput_apply]
    have heq_dec : decide (cycAct ψ (-orbShift ψ b) a = cycAct ψ (x j) (repOrb ψ b)) =
        decide (a = cycAct ψ (x j) b) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · intro h
        have h1 := congrArg (cycAct ψ (orbShift ψ b)) h
        rw [← Equiv.Perm.mul_apply, ← cycAct_add, add_neg_cancel, cycAct_zero] at h1
        rw [← Equiv.Perm.mul_apply, cycAct_comm, Equiv.Perm.mul_apply, cycAct_orbShift ψ b] at h1
        simpa using h1
      · intro h
        have h1 := congrArg (cycAct ψ (-orbShift ψ b)) h
        have hrhs : cycAct ψ (-orbShift ψ b) (cycAct ψ (x j) b) = cycAct ψ (x j) (repOrb ψ b) := by
          calc cycAct ψ (-orbShift ψ b) (cycAct ψ (x j) b)
              = (cycAct ψ (-orbShift ψ b) * cycAct ψ (x j)) b := rfl
            _ = (cycAct ψ (x j) * cycAct ψ (-orbShift ψ b)) b := by rw [cycAct_comm]
            _ = cycAct ψ (x j) (cycAct ψ (-orbShift ψ b) (cycAct ψ (orbShift ψ b) (repOrb ψ b))) := by
                rw [Equiv.Perm.mul_apply, cycAct_orbShift ψ b]
            _ = cycAct ψ (x j) (repOrb ψ b) := by
                rw [← Equiv.Perm.mul_apply, ← cycAct_add, ← Equiv.Perm.mul_apply, ← cycAct_add,
                  neg_add_cancel_right]
        exact h1.trans hrhs
    rw [heq_dec]
  · simp only [horb, ↓reduceIte, RawSymFormula.eval, wordInput_apply]
    have hfalse : decide (a = cycAct ψ (x j) b) = false := by
      rw [decide_eq_false_iff_not]
      intro hab
      apply horb
      rw [hab, repOrb_act]
    rw [hfalse]
    cases pol <;> rfl

/-- Prefix-sum lifting of any zero-sum `g : Fin k → ZMod q` to shifted-diagonal parameters
`h : Fin (k - 1) → ZMod q` with `h_{j-1} - h_j = g_j`. -/
def zeroSumPrefix {q k : Nat} (g : Fin k → ZMod q) : Fin (k - 1) → ZMod q :=
  fun r => -∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 ≤ r.1), g i

/-- Boundary difference of `zeroSumPrefix g` recovers `g j` when `∑ i, g i = 0`. -/
theorem zeroSumPrefix_diff {q k : Nat} {g : Fin k → ZMod q} (hg : ∑ i : Fin k, g i = 0)
    (j : Fin k) :
    (if hj0 : j.1 = 0 then (0 : ZMod q) else zeroSumPrefix g ⟨j.1 - 1, by omega⟩) -
    (if hjk : j.1 + 1 < k then zeroSumPrefix g ⟨j.1, by omega⟩ else 0) = g j := by
  have hsum_step : ∀ (t : Nat) (ht : t < k),
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 ≤ t), g i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < t), g i) = g ⟨t, ht⟩ := by
    intro t ht
    have hpart : Finset.univ.filter (fun i : Fin k => i.1 ≤ t) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin k => i.1 < t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨t, ht⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.1 < t) := by
      simp
    rw [hpart, Finset.sum_insert hnot, add_sub_cancel_right]
  split_ifs with hj0 hjk hjk
  · simp only [zero_sub, zeroSumPrefix, neg_neg]
    have hfilt : Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1) = {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_singleton]
  · simp only [sub_self]
    have huniv : (Finset.univ : Finset (Fin k)) = {j} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
    rw [huniv, Finset.sum_singleton] at hg
    exact hg.symm
  · simp only [zeroSumPrefix, sub_neg_eq_add]
    have heq_lt : Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1 - 1) =
        Finset.univ.filter (fun i : Fin k => i.1 < j.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq_lt, neg_add_eq_sub]
    simpa using hsum_step j.1 j.is_lt
  · simp only [sub_zero, zeroSumPrefix]
    have hlt_eq : Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1 - 1) =
        Finset.univ.erase j := by
      ext i
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff]
      have hi : i.1 < k := i.is_lt
      have hj : j.1 < k := j.is_lt
      omega
    rw [hlt_eq]
    have hsum_er : (∑ i ∈ Finset.univ.erase j, g i) + g j = 0 := by
      rw [add_comm, Finset.add_sum_erase Finset.univ g (Finset.mem_univ j), hg]
    exact (eq_neg_of_add_eq_zero_right hsum_er).symm

/-- Equivariance of `collapseOrbitLit` between `leftOnlyPerm ψ k g` and the lifted
`shiftedDiagPerm` for any zero-sum `g : Fin k → ZMod q`. -/
theorem collapseOrbitLit_equivariant {Op : Type} {q n k : Nat} [NeZero q]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    {g : Fin k → ZMod q} (hg : ∑ j : Fin k, g j = 0)
    (idx : Fin (k * n * n)) (pol : Bool) :
    (collapseOrbitLit (Op := Op) ψ k idx pol).relab (leftOnlyPerm ψ k g) =
      collapseOrbitLit (Op := Op) ψ k
        (shiftedDiagPerm (fun r => cycAct ψ (zeroSumPrefix g r)) idx) pol := by
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  let L : ZMod q := if hj0 : j.1 = 0 then 0 else zeroSumPrefix g ⟨j.1 - 1, by omega⟩
  let R : ZMod q := if hjk : j.1 + 1 < k then zeroSumPrefix g ⟨j.1, by omega⟩ else 0
  have hL : extendBoundaryOnes (fun r => cycAct ψ (zeroSumPrefix g r)) j.castSucc = cycAct ψ L := by
    simp only [extendBoundaryOnes, Fin.val_castSucc, j.is_lt, ↓reduceDIte, L]
    split_ifs <;> simp
  have hR : extendBoundaryOnes (fun r => cycAct ψ (zeroSumPrefix g r)) j.succ = cycAct ψ R := by
    simp only [extendBoundaryOnes, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, R]
    split_ifs <;> simp
  have hdiff : L - R = g j := zeroSumPrefix_diff hg j
  simp only [shiftedDiagPerm, fullShiftPerm_apply, hL, hR]
  unfold collapseOrbitLit
  simp only [Equiv.symm_apply_apply, repOrb_act]
  split_ifs with horb
  · simp only [RawSymFormula.relab, leftOnlyPerm_apply]
    congr 1; congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hfix_rep : cycAct ψ (orbShift ψ (cycAct ψ R b) - R - orbShift ψ b) (repOrb ψ a) =
        repOrb ψ a := by
      rw [horb]
      have h1 : cycAct ψ (orbShift ψ (cycAct ψ R b)) (repOrb ψ b) =
          cycAct ψ (R + orbShift ψ b) (repOrb ψ b) := by
        have hrep : repOrb ψ (cycAct ψ R b) = repOrb ψ b := repOrb_act ψ R b
        conv_lhs => rw [← hrep]
        rw [cycAct_orbShift ψ (cycAct ψ R b), cycAct_add, Equiv.Perm.mul_apply,
          cycAct_orbShift ψ b]
      have h2 := congrArg (cycAct ψ (-(R + orbShift ψ b))) h1
      rw [← Equiv.Perm.mul_apply, ← cycAct_add, ← Equiv.Perm.mul_apply, ← cycAct_add,
        neg_add_cancel, cycAct_zero] at h2
      have harg : -(R + orbShift ψ b) + orbShift ψ (cycAct ψ R b) =
          orbShift ψ (cycAct ψ R b) - R - orbShift ψ b := by ring
      rw [harg] at h2
      simpa using h2
    have hfix_a := cycAct_fix_of_fix_repOrb ψ hfix_rep
    have hmul := congrArg (cycAct ψ (-(orbShift ψ (cycAct ψ R b) - R - orbShift ψ b))) hfix_a
    rw [← Equiv.Perm.mul_apply, ← cycAct_add, neg_add_cancel, cycAct_zero] at hmul
    have hkey : cycAct ψ (-orbShift ψ (cycAct ψ R b) + L) a =
        cycAct ψ (g j + -orbShift ψ b) a := by
      have hexp : -orbShift ψ (cycAct ψ R b) + L =
          (g j + -orbShift ψ b) + -(orbShift ψ (cycAct ψ R b) - R - orbShift ψ b) := by
        rw [← hdiff]; ring
      rw [hexp, cycAct_add, Equiv.Perm.mul_apply]
      have hfix_neg : cycAct ψ (-(orbShift ψ (cycAct ψ R b) - R - orbShift ψ b)) a = a := by
        simpa using hmul.symm
      rw [hfix_neg]
    rw [← Equiv.Perm.mul_apply, ← cycAct_add, ← Equiv.Perm.mul_apply, ← cycAct_add]
    exact hkey.symm
  · simp [RawSymFormula.relab]

/-- **Shifted-Diagonal to Left-Only Bridge Theorem (`collapseOrbit_bridge`):**
For any `shiftedDiagGroup ψ.range k`-invariant `SymFormula Op (k * n * n)`, `Φ.substLit
(collapseOrbitLit ψ k)` has `leafSize ≤ Φ.leafSize`, `depth ≤ Φ.depth`, identical evaluation on
`ψ.range^k`, and is invariant under `leftOnlyPerm ψ k g` for every zero-sum `g : Fin k → ZMod q`. -/
theorem collapseOrbit_bridge {Op : Type} {q n k : Nat} [NeZero q]
    (gateEval : Op → List Bool → Bool)
    (hperm : ∀ op {bs₁ bs₂ : List Bool}, bs₁.Perm bs₂ → gateEval op bs₁ = gateEval op bs₂)
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n))
    (Φ : SymFormula Op (k * n * n))
    (hinv : Φ.IsInvariant (shiftedDiagGroup ψ.range k)) :
    let Φ' := Φ.substLit (collapseOrbitLit ψ k)
    Φ'.leafSize ≤ Φ.leafSize ∧
    Φ'.depth ≤ Φ.depth ∧
    (∀ x : Fin k → ZMod q,
      Φ'.evalWith gateEval hperm (wordInput (fun j => cycAct ψ (x j))) =
      Φ.evalWith gateEval hperm (wordInput (fun j => cycAct ψ (x j)))) ∧
    (∀ g : Fin k → ZMod q, (∑ j : Fin k, g j = 0) → leftOnlyPerm ψ k g • Φ' = Φ') := by
  intro Φ'
  refine ⟨symFormula_leafSize_substLit_le Φ (collapseOrbitLit ψ k)
      (fun i b => (collapseOrbitLit_size_depth ψ k i b).1),
    symFormula_depth_substLit_le Φ (collapseOrbitLit ψ k)
      (fun i b => (collapseOrbitLit_size_depth ψ k i b).2),
    fun x => symFormula_evalWith_substLit_eq gateEval hperm Φ (collapseOrbitLit ψ k)
      (wordInput (fun j => cycAct ψ (x j))) (wordInput (fun j => cycAct ψ (x j)))
      (fun i b => collapseOrbitLit_eval gateEval ψ x i b),
    fun g hg => ?_⟩
  let hParam : Fin (k - 1) → ψ.range := fun r => ⟨cycAct ψ (zeroSumPrefix g r), ⟨_, rfl⟩⟩
  have hmem : shiftedDiagPerm (fun r => (hParam r).1) ∈ shiftedDiagGroup ψ.range k :=
    ⟨hParam, rfl⟩
  have hfix : shiftedDiagPerm (fun r => (hParam r).1) • Φ = Φ := hinv _ hmem
  calc leftOnlyPerm ψ k g • Φ'
      = (shiftedDiagPerm (fun r => (hParam r).1) • Φ).substLit (collapseOrbitLit ψ k) := by
        simpa [Φ', hParam] using
          (symFormula_smul_substLit (leftOnlyPerm ψ k g)
            (shiftedDiagPerm (fun r => cycAct ψ (zeroSumPrefix g r)))
            (collapseOrbitLit ψ k)
            (fun idx pol => collapseOrbitLit_equivariant ψ hg idx pol) Φ)
    _ = Φ' := by rw [hfix]

end LeftOnlyOrbitBridge

/-! ## Section 3: Prime Cyclic `C_p` Lower Bounds (`Lemmas 25–26` & `Theorem 29`) -/

section PrimeCyclicCp

/-- Every `AddSubgroup (Fin k → ZMod p)` over prime `p` is a `ZMod p`-subspace. -/
def addSubgroupToFpSubmodule {p k : Nat} [Fact (Nat.Prime p)]
    (A : AddSubgroup (Fin k → ZMod p)) : Submodule (ZMod p) (Fin k → ZMod p) where
  carrier := A
  add_mem' := A.add_mem
  zero_mem' := A.zero_mem
  smul_mem' a x hx := by
    have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
    have hsm : a • x = a.val • x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ha]
    rw [hsm]
    exact A.nsmul_mem hx a.val

/-- Map a subgroup `H ≤ QLeft ψ k` to its underlying `ZMod p`-subspace of `Fin k → ZMod p`. -/
noncomputable def subgroupToFpSubmodule {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (H : Subgroup (QLeft ψ k)) : Submodule (ZMod p) (Fin k → ZMod p) :=
  addSubgroupToFpSubmodule
    ((H.comap (leftEquiv ψ hψ k).toMonoidHom).toAddSubgroup)

/-- Membership in `subgroupToFpSubmodule ψ hψ H`. -/
@[simp] theorem mem_subgroupToFpSubmodule {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (H : Subgroup (QLeft ψ k)) (x : Fin k → ZMod p) :
    x ∈ subgroupToFpSubmodule ψ hψ H ↔ leftEquiv ψ hψ k (Multiplicative.ofAdd x) ∈ H :=
  Iff.rfl

/-- `subgroupToFpSubmodule` preserves `⊤`. -/
@[simp] theorem subgroupToFpSubmodule_top {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) :
    subgroupToFpSubmodule ψ hψ (⊤ : Subgroup (QLeft ψ k)) = ⊤ := by
  ext x; simp

/-- `subgroupToFpSubmodule` is monotone. -/
theorem subgroupToFpSubmodule_mono {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    {U H : Subgroup (QLeft ψ k)} (hUH : U ≤ H) :
    subgroupToFpSubmodule ψ hψ U ≤ subgroupToFpSubmodule ψ hψ H :=
  fun _ hx => hUH hx

/-- `subgroupToFpSubmodule` preserves `iInf`. -/
theorem subgroupToFpSubmodule_iInf {p n k r : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (Hs : Fin r → Subgroup (QLeft ψ k)) :
    subgroupToFpSubmodule ψ hψ (⨅ i, Hs i) = ⨅ i, subgroupToFpSubmodule ψ hψ (Hs i) := by
  ext x
  simp only [mem_subgroupToFpSubmodule, Subgroup.mem_iInf, Submodule.mem_iInf]

/-- Cardinality of a `ZMod p`-subspace `V` equals `p ^ finrank V`. -/
theorem natCard_fpSubmodule {p k : Nat} [Fact (Nat.Prime p)]
    (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  let b := Module.finBasis (ZMod p) V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Cardinality of `H ≤ QLeft ψ k` equals `p ^ finrank (subgroupToFpSubmodule ψ hψ H)`. -/
theorem natCard_subgroup_eq_pow_finrank {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (H : Subgroup (QLeft ψ k)) :
    Nat.card H = p ^ Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ H) := by
  let e : subgroupToFpSubmodule ψ hψ H ≃ H :=
    { toFun := fun x => ⟨leftEquiv ψ hψ k (Multiplicative.ofAdd x.1), x.2⟩
      invFun := fun h => ⟨Multiplicative.toAdd ((leftEquiv ψ hψ k).symm h.1), by
        show leftEquiv ψ hψ k (Multiplicative.ofAdd (Multiplicative.toAdd
          ((leftEquiv ψ hψ k).symm h.1))) ∈ H
        simp [h.2]⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨h, _⟩ => by ext; simp }
  rw [← Nat.card_congr e, natCard_fpSubmodule]

/-- Exact relative index `[H : U] = p ^ (finrank H - finrank U)` for `U ≤ H ≤ QLeft ψ k`. -/
theorem relIndex_eq_pow_sub_finrank {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    {U H : Subgroup (QLeft ψ k)} (hUH : U ≤ H) :
    U.relIndex H = p ^ (Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ H) -
      Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ U)) := by
  have hmul := Subgroup.card_mul_index (U.subgroupOf H)
  have hcard_sub : Nat.card (U.subgroupOf H) = Nat.card U := by
    let e : U ≃ U.subgroupOf H :=
      { toFun := fun u => ⟨⟨u.1, hUH u.2⟩, u.2⟩
        invFun := fun u => ⟨u.1.1, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).symm
  rw [hcard_sub, natCard_subgroup_eq_pow_finrank ψ hψ U,
    natCard_subgroup_eq_pow_finrank ψ hψ H] at hmul
  have hfr_le : Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ U) ≤
      Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ H) :=
    Submodule.finrank_mono (subgroupToFpSubmodule_mono ψ hψ hUH)
  have hpow : p ^ Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ U) *
      p ^ (Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ H) -
        Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ U)) =
      p ^ Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ H) := by
    rw [← pow_add, Nat.add_sub_of_le hfr_le]
  have hpos : 0 < p ^ Module.finrank (ZMod p) (subgroupToFpSubmodule ψ hψ U) :=
    pow_pos (Fact.out : Nat.Prime p).pos _
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hpow.symm)

/-- **He–Rossman (2023) Lemma 25 (`hr23_lemma25_cp_coordStab`):**
For every coordinate `idx : Fin (k * n * n)`, `muSub (subgroupToFpSubmodule ψ hψ (coordStab
(QLeft ψ k) idx)) ≤ 1`. -/
theorem hr23_lemma25_cp_coordStab {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (idx : Fin (k * n * n)) :
    muSub (subgroupToFpSubmodule ψ hψ (coordStab (QLeft ψ k) idx)) ≤ 1 := by
  obtain ⟨⟨j₀, a₀, b₀⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  let V := subgroupToFpSubmodule ψ hψ (coordStab (QLeft ψ k) (wordVarEquiv k n (j₀, a₀, b₀)))
  change muSub V ≤ 1
  by_cases htop : V = ⊤
  · rw [htop, muSub_top]; exact Nat.zero_le 1
  have hlt : V < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨W, hVW, _, hmu⟩ := exists_cov_eq_muSub hlt
  obtain ⟨x, hxV, hxW, hwx⟩ := exists_eq_muPair hVW
  -- Every `v` with `v j₀ = 0` lies in `V`.
  have hzero_in : ∀ v : Fin k → ZMod p, v j₀ = 0 → v ∈ V := by
    intro v hv0
    show (leftEquiv ψ hψ k (Multiplicative.ofAdd v)).1 (wordVarEquiv k n (j₀, a₀, b₀)) =
      wordVarEquiv k n (j₀, a₀, b₀)
    simp [hv0]
  -- Hence `x i = 0` for every `i ≠ j₀`.
  have hx_supp : ∀ i : Fin k, i ≠ j₀ → x i = 0 := by
    intro i hij
    have hsi : Pi.single (M := fun _ => ZMod p) i (1 : ZMod p) ∈ V :=
      hzero_in _ (Pi.single_eq_of_ne (M := fun _ => ZMod p) (Ne.symm hij) 1)
    simpa using hxV _ hsi
  have hsub : (Finset.univ.filter fun i : Fin k => x i ≠ 0) ⊆ {j₀} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hne
    exact hi (hx_supp i hne)
  rw [← hmu, ← hwx]
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- **He–Rossman (2023) Lemma 26 (`hr23_lemma26_cp_normalCore_eq`):**
Because `QLeft ψ k` is abelian, `normalCoreIn H U = U` for all `U, H ≤ QLeft ψ k`. -/
theorem hr23_lemma26_cp_normalCore_eq {q n k : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (H U : Subgroup (QLeft ψ k)) : normalCoreIn H U = U := by
  have hcomm : ∀ a b : QLeft ψ k, a * b = b * a := fun a b => by
    obtain ⟨ga, rfl⟩ := (leftEquiv ψ hψ k).surjective a
    obtain ⟨gb, rfl⟩ := (leftEquiv ψ hψ k).surjective b
    rw [← map_mul, ← map_mul]
    exact congrArg (leftEquiv ψ hψ k) (mul_comm ga gb)
  ext x
  change (∀ h ∈ H, h⁻¹ * x * h ∈ U) ↔ x ∈ U
  constructor
  · intro hx
    simpa using hx 1 H.one_mem
  · intro hx h _
    have heq : h⁻¹ * x * h = x :=
      calc h⁻¹ * x * h = x * h⁻¹ * h := by rw [hcomm h⁻¹ x]
        _ = x * (h⁻¹ * h) := mul_assoc x h⁻¹ h
        _ = x := by rw [inv_mul_cancel, mul_one]
    rwa [heq]

/-- Complete `HR23Witness` for `QLeft ψ k` (`c = p`) satisfying all four axioms of `Lemma 11`. -/
noncomputable def cpWitness {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) :
    HR23Witness (QLeft ψ k) (leftOnlyDomain ψ k) (leftOnlyDomain_invariant ψ k) p where
  mu H _ := muSub (subgroupToFpSubmodule ψ hψ H)
  item_i {H _} _ _ hmu t := by
    by_cases hr0 : t.r = 0
    · exfalso
      have htop : H = ⊤ := by
        rw [← t.hH_inf, eq_top_iff]
        intro g _
        rw [Subgroup.mem_iInf]
        intro i; exact absurd i.is_lt (by omega)
      rw [htop, subgroupToFpSubmodule_top, muSub_top] at hmu
      omega
    · have hr1 : 1 ≤ t.r := by omega
      have heq := subgroupToFpSubmodule_iInf ψ hψ t.Hs
      rw [t.hH_inf] at heq
      rw [heq]
      exact hr23_lemma28_iInf hr1 (fun i => subgroupToFpSubmodule ψ hψ (t.Hs i))
  item_ii {H _ U _} _ _ _ _ hU_core _ := by
    have hUH : U ≤ H := by rwa [hr23_lemma26_cp_normalCore_eq ψ hψ H U] at hU_core
    let VH := subgroupToFpSubmodule ψ hψ H
    let VU := subgroupToFpSubmodule ψ hψ U
    have hVU_le : VU ≤ VH := subgroupToFpSubmodule_mono ψ hψ hUH
    let m : Nat := Module.finrank (ZMod p) VH - Module.finrank (ZMod p) VU + 1
    refine ⟨m, Nat.succ_pos _, ?_, ?_⟩
    · rw [relIndex_eq_pow_sub_finrank ψ hψ hUH]; exact le_rfl
    · by_cases htop : VH = ⊤
      · simp only [VH] at htop; rw [htop, muSub_top]; exact Nat.zero_le _
      · obtain ⟨W, hVW, hWdim, hmuW⟩ := exists_cov_eq_muSub (lt_top_iff_ne_top.mpr htop)
        obtain ⟨T, hUT, hTdim, _, hbd⟩ := hr23_lemma27_greedy_basis hVU_le hVW hWdim
        rw [← hmuW]
        exact le_trans hbd (Nat.mul_le_mul_left m (muPair_le_muSub hUT hTdim))
  item_iii i _ _ _ := hr23_lemma25_cp_coordStab ψ hψ i
  item_iv := by simp

/-- Zero-sum subgroup inside `QLeft ψ k`. -/
noncomputable def zeroSumInQ {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) (k : Nat) :
    Subgroup (QLeft ψ k) :=
  ({ carrier := {g : Multiplicative (Fin k → ZMod q) | ∑ j : Fin k, Multiplicative.toAdd g j = 0}
     mul_mem' := fun {a b} ha hb => by
       show ∑ j : Fin k, (Multiplicative.toAdd a j + Multiplicative.toAdd b j) = 0
       rw [Finset.sum_add_distrib, ha, hb, add_zero]
     one_mem' := by simp
     inv_mem' := fun {a} ha => by
       show ∑ j : Fin k, (-Multiplicative.toAdd a j) = 0
       rw [Finset.sum_neg_distrib, ha, neg_zero] } : Subgroup (Multiplicative (Fin k → ZMod q))).map
    (leftEquiv ψ hψ k).toMonoidHom

/-- Membership characterization for `zeroSumInQ`. -/
theorem mem_zeroSumInQ {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) (k : Nat)
    (g : Fin k → ZMod q) :
    leftEquiv ψ hψ k (Multiplicative.ofAdd g) ∈ zeroSumInQ ψ hψ k ↔ ∑ j : Fin k, g j = 0 := by
  simp only [zeroSumInQ, Subgroup.mem_map]
  constructor
  · rintro ⟨g', hg', heq⟩
    have h1 : g' = Multiplicative.ofAdd g := (leftEquiv ψ hψ k).injective heq
    have hg'' : ∑ j : Fin k, Multiplicative.toAdd g' j = 0 := hg'
    simpa [h1] using hg''
  · intro hg
    exact ⟨Multiplicative.ofAdd g, hg, rfl⟩

/-- For prime `p`, `subgroupToFpSubmodule ψ hψ (zeroSumInQ ψ hψ k) = zeroSumSub p k`. -/
theorem subgroupToFpSubmodule_zeroSumInQ {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) :
    subgroupToFpSubmodule ψ hψ (zeroSumInQ ψ hψ k) = zeroSumSub p k := by
  ext x
  exact mem_zeroSumInQ ψ hψ k x

/-- For prime `p`, if `cycAct ψ 1 0 ≠ 0`, then `cycAct ψ z 0 = 0 ↔ z = 0`. -/
theorem cycAct_prime_free_zero {p n : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hmove : cycAct ψ 1 0 ≠ 0)
    (z : ZMod p) : cycAct ψ z 0 = 0 ↔ z = 0 := by
  constructor
  · intro hz
    by_contra hz0
    have hmul : cycAct ψ (z⁻¹ * z) 0 = 0 := by
      have hpow : ∀ m : Nat, cycAct ψ ((m : ZMod p) * z) 0 = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.cast_succ, add_mul, one_mul, cycAct_add, Equiv.Perm.mul_apply, hz, ih]
      have hinv := hpow (z⁻¹).val
      rwa [ZMod.natCast_zmod_val] at hinv
    rw [inv_mul_cancel₀ hz0] at hmul
    exact hmove hmul
  · rintro rfl; simp

/-- Extended `Word_{C_q, k}` indicator function on `{0, 1}^{k n^2}` agreeing with `wordFn` on
`leftOnlyDomain ψ k`. -/
noncomputable def wordFnLeftExt {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat) :
    (Fin (k * n * n) → Bool) → Bool := fun v =>
  letI := Classical.propDecidable
  if h : ∃ x : Fin k → ZMod q, v = wordInput (fun j => cycAct ψ (x j)) then
    wordFn (fun j => cycAct ψ (h.choose j))
  else false

/-- `wordFnLeftExt` agrees with `wordFn` on `wordInput (cycAct ψ ∘ x)`. -/
theorem wordFnLeftExt_apply {q n : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (k : Nat) (x : Fin k → ZMod q) :
    wordFnLeftExt ψ k (wordInput (fun j => cycAct ψ (x j))) =
      wordFn (fun j => cycAct ψ (x j)) := by
  unfold wordFnLeftExt
  have hex : ∃ y : Fin k → ZMod q,
      wordInput (fun j => cycAct ψ (x j)) = wordInput (fun j => cycAct ψ (y j)) := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg wordFn (wordInput_injective hex.choose_spec).symm

/-- Exact left-only stabilizer `funcStab (QLeft ψ k) (leftOnlyDomain ψ k) wordFnLeftExt = zeroSumInQ`
whenever `cycAct ψ z 0 = 0 ↔ z = 0`. -/
theorem funcStab_wordFnLeftExt_eq_zeroSum {q n k : Nat} [NeZero n]
    (ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (hfree : ∀ z : ZMod q, cycAct ψ z 0 = 0 ↔ z = 0) :
    funcStab (QLeft ψ k) (leftOnlyDomain ψ k) (leftOnlyDomain_invariant ψ k) (wordFnLeftExt ψ k) =
      zeroSumInQ ψ hψ k := by
  have heval : ∀ x : Fin k → ZMod q,
      wordFn (fun j => cycAct ψ (x j)) = decide (∑ j : Fin k, x j = 0) := fun x => by
    simp only [wordFn, wordFnEntry, wordPermProd_cycAct]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, eq_comm]
    exact hfree _
  ext qel
  obtain ⟨g', rfl⟩ := (leftEquiv ψ hψ k).surjective qel
  let g : Fin k → ZMod q := Multiplicative.toAdd g'
  have hg' : g' = Multiplicative.ofAdd g := rfl
  rw [hg', mem_zeroSumInQ]
  change (∀ v ∈ leftOnlyDomain ψ k,
      wordFnLeftExt ψ k (permActInput (leftOnlyPerm ψ k g) v) = wordFnLeftExt ψ k v) ↔
    ∑ j : Fin k, g j = 0
  constructor
  · intro h
    have h0 := h (wordInput (fun j => cycAct ψ ((0 : Fin k → ZMod q) j))) ⟨0, rfl⟩
    rw [permActInput_leftOnlyPerm, wordFnLeftExt_apply, wordFnLeftExt_apply, heval, heval] at h0
    simp only [add_zero, Pi.zero_apply, Finset.sum_const_zero, decide_true,
      decide_eq_true_eq] at h0
    exact h0
  · rintro hg _ ⟨x, rfl⟩
    rw [permActInput_leftOnlyPerm, wordFnLeftExt_apply, wordFnLeftExt_apply, heval, heval]
    have hsum : ∑ j : Fin k, (g + x) j = ∑ j : Fin k, x j := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hg, zero_add]
    rw [hsum]

/-- **He–Rossman (2023) Theorem 29 (`β` Bounds for Prime Cyclic `C_p`):**
For prime `p` and `k ≥ 1`, `p^{d(k^{1/d} - 1)} ≤ β_{Q, C_p^k, d}(C_p^{k-1}, C_p^{k-1})` (`d ≥ 1`)
and `p^{log_2 k} ≤ β_{Q, C_p^k}(C_p^{k-1}, C_p^{k-1})`. -/
theorem hr23_theorem29_cp_beta_lb {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (hmove : cycAct ψ 1 0 ≠ 0) (hk : 1 ≤ k) :
    (∀ d : Nat, 1 ≤ d →
      realLeENat ((p : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)))
        (beta (QLeft ψ k) (leftOnlyDomain ψ k) (leftOnlyDomain_invariant ψ k) d
          (zeroSumInQ ψ hψ k) (zeroSumInQ ψ hψ k))) ∧
    realLeENat ((p : ℝ) ^ Real.logb 2 (k : ℝ))
      (betaInf (QLeft ψ k) (leftOnlyDomain ψ k) (leftOnlyDomain_invariant ψ k)
        (zeroSumInQ ψ hψ k) (zeroSumInQ ψ hψ k)) := by
  let W := cpWitness (k := k) ψ hψ
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hmu : W.mu (zeroSumInQ ψ hψ k) (zeroSumInQ ψ hψ k) = k := by
    show muSub (subgroupToFpSubmodule ψ hψ (zeroSumInQ ψ hψ k)) = k
    rw [subgroupToFpSubmodule_zeroSumInQ, muSub_zeroSumSub p k hk]
  have hmem : zeroSumInQ ψ hψ k ∈
      BoolStabs (QLeft ψ k) (leftOnlyDomain ψ k) (leftOnlyDomain_invariant ψ k) :=
    ⟨wordFnLeftExt ψ k,
      (funcStab_wordFnLeftExt_eq_zeroSum ψ hψ (cycAct_prime_free_zero ψ hmove)).symm⟩
  refine ⟨fun d hd => ?_, ?_⟩
  · have hb := hr23_lemma11_depth_bound hp2 W d hd le_rfl hmem (by omega)
    rwa [hmu] at hb
  · have hb := hr23_lemma11_unbounded_bound hp2 W le_rfl hmem (by omega)
    rwa [hmu] at hb

/-- **He–Rossman (2023) Theorem 29 (Direct `TCFormula` Lower Bounds for `C_p`, All `k ≥ 1`, `d ≥ 1`):**
Every `C_p^{k-1}`-invariant `TCFormula` computing `Word_{C_p, k}` on `ψ(C_p)^k` obeys:
1. If `Φ.depth ≤ d` (`d ≥ 1`), then `p ^ (d * (k^{1/d} - 1)) ≤ Φ.leafSize`;
2. At any depth, `p ^ (log_2 k) ≤ Φ.leafSize`. -/
theorem hr23_theorem29_cp_tc_lb {p n k : Nat} [Fact (Nat.Prime p)] [NeZero n]
    (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ)
    (hmove : cycAct ψ 1 0 ≠ 0) (hk : 1 ≤ k)
    (Φ : TCFormula (k * n * n)) (hinv : Φ.IsInvariant (shiftedDiagGroup ψ.range k))
    (hcomp : ∀ x : Fin k → ZMod p,
      Φ.evalTC (wordInput (fun j => cycAct ψ (x j))) = wordFn (fun j => cycAct ψ (x j))) :
    (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
      (p : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
    ((p : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  have hbr := collapseOrbit_bridge tcGateEval tcGateEval_perm ψ Φ hinv
  let Φ' : TCFormula (k * n * n) := Φ.substLit (collapseOrbitLit ψ k)
  have hleaf_le : Φ'.leafSize ≤ Φ.leafSize := hbr.1
  have hdep_le : Φ'.depth ≤ Φ.depth := hbr.2.1
  have heval' : ∀ x : Fin k → ZMod p,
      Φ'.evalTC (wordInput (fun j => cycAct ψ (x j))) = wordFn (fun j => cycAct ψ (x j)) :=
    fun x => (hbr.2.2.1 x).trans (hcomp x)
  have hfunc_eq : funcStab (QLeft ψ k) (leftOnlyDomain ψ k) (leftOnlyDomain_invariant ψ k) Φ'.evalTC =
      zeroSumInQ ψ hψ k := by
    rw [← funcStab_wordFnLeftExt_eq_zeroSum ψ hψ (cycAct_prime_free_zero ψ hmove)]
    ext qel
    change (∀ v ∈ leftOnlyDomain ψ k, Φ'.evalTC (permActInput qel.1 v) = Φ'.evalTC v) ↔
      (∀ v ∈ leftOnlyDomain ψ k,
        wordFnLeftExt ψ k (permActInput qel.1 v) = wordFnLeftExt ψ k v)
    have hagree : ∀ v ∈ leftOnlyDomain ψ k, Φ'.evalTC v = wordFnLeftExt ψ k v := by
      rintro _ ⟨x, rfl⟩; rw [heval' x, wordFnLeftExt_apply]
    exact ⟨fun h v hv => by
        rw [← hagree _ (leftOnlyDomain_invariant ψ k qel v hv), ← hagree v hv]; exact h v hv,
      fun h v hv => by
        rw [hagree _ (leftOnlyDomain_invariant ψ k qel v hv), hagree v hv]; exact h v hv⟩
  have hform_eq : formulaStab (QLeft ψ k) Φ' = zeroSumInQ ψ hψ k := by
    apply le_antisymm
    · rw [← hfunc_eq]
      exact formulaStab_le_funcStab (QLeft ψ k) (leftOnlyDomain ψ k)
        (leftOnlyDomain_invariant ψ k) Φ'
    · intro qel hqel
      obtain ⟨g, rfl⟩ := (leftEquiv ψ hψ k).surjective qel
      obtain ⟨g, rfl⟩ : ∃ x : Fin k → ZMod p, g = Multiplicative.ofAdd x :=
        ⟨Multiplicative.toAdd g, rfl⟩
      have hsum0 : ∑ j : Fin k, g j = 0 := (mem_zeroSumInQ ψ hψ k g).mp hqel
      exact hbr.2.2.2 g hsum0
  have hbeta := hr23_theorem29_cp_beta_lb ψ hψ hmove hk
  have hcast : (Φ'.leafSize : ℝ) ≤ (Φ.leafSize : ℝ) := by exact_mod_cast hleaf_le
  refine ⟨fun d hd hdep => ?_, ?_⟩
  · have h1 := hr23_lemma10_beta_le_leafSize (QLeft ψ k) (leftOnlyDomain ψ k)
      (leftOnlyDomain_invariant ψ k) d Φ' (le_trans hdep_le hdep)
    rw [hform_eq, hfunc_eq] at h1
    exact le_trans (hbeta.1 d hd Φ'.leafSize h1) hcast
  · have h1 := hr23_lemma10_betaInf_le_leafSize (QLeft ψ k) (leftOnlyDomain ψ k)
      (leftOnlyDomain_invariant ψ k) Φ'
    rw [hform_eq, hfunc_eq] at h1
    exact le_trans (hbeta.2 Φ'.leafSize h1) hcast

end PrimeCyclicCp


end PNP.HR23CyclicPrimeCore
