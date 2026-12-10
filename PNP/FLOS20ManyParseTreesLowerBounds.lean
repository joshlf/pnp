/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLOS20ParseTreeHankelDecompCore
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FLOS '20 Many-Parse-Tree & Structured Arithmetic Circuit Lower Bounds (Sections 4–5)

This module proves the explicit full-rank polynomial construction and all main circuit lower bounds
of Sections 4–5 and Appendices J–N of:

- Nathanaël Fijalkow, Guillaume Lagarde, Pierre Ohlmann, and Olivier Serre,
  *Lower Bounds for Arithmetic Circuits via the Hankel Matrix*,
  *STACS 2020* (LIPIcs Vol. 154, pp. 24:1–24:16, `https://doi.org/10.4230/LIPIcs.STACS.2020.24`),
  full version HAL `hal-02440692` (`https://hal.science/hal-02440692`),
  journal version *Comput. Complex.* 30(1) (2021) (`https://doi.org/10.1007/s00037-021-00214-1`).

## Main Results

1. **Section 1 — Explicit `NW_{p,d}` Polynomial (`deg < d/2`) over Every Field:**
   - `nwPoly F p h d` and homogeneous `NCPoly` lift `nwNCPoly F p h d`: for prime `p ≥ d = 2h`
     and **every** `[Field F]` and **every** subset `A : Finset (Fin d)` of size `h` (not only
     intervals!), `partDerivMat (nwPoly F p h (2 * h)) A` is a permutation matrix of exact full
     rank `p ^ h` (`partDerivMat_nwPoly_rank_eq`), proved via Lagrange uniqueness
     (`Polynomial.card_roots'`).
2. **Section 2 — Structured Parse-Tree Families (Theorems 17–20):**
   - Prefix-free Dyck-bitstring encoding bounds `card_parseShapeDeg_le_four_pow` (`≤ 4^d`) and
     `card_skewShapeDeg_le_two_pow` (`≤ 2^d`).
   - **Theorem 17 (`flos20_thm17_skew_lb`):** Skew circuits require size `≥ 2^{-d} n^{d/4}`
     (Theorem 12) and `≥ d^{-2} n^{d/4}` (Theorem 13, Remark 30).
   - **Theorem 18 (`flos20_thm18_unbalanced_lb` + `flos20_thm18_tightness_witness`):**
     Repaired `(1/2 - ε)`-unbalanced lower bound `≥ 4^{-d} n^{ε d / 2}` (and `≥ d^{-2} n^{ε d / 2}`)
     with exact tightness witness on `[0, 2q + δ)` proving distance `d/2 - ε d / 2` is tight.
   - **Theorem 19 (`flos20_thm19_balanced_lb`):** `ε`-balanced lower bound `≥ 4^{-d} n^{ε d}`
     (and `≥ d^{-2} n^{ε d}`).
   - **Theorem 20 (`flos20_thm20_nonskew_depth_lb`):** Repaired non-skew depth-`k` lower bound
     at `d = 12kp` using `i = 0 .. 3k - 1`, Fact 2 mod-`3p` imbalance, block-avoidance across
     `2k < 3k` blocks, and decreasing path intervals `I_u ⊇ ... ⊇ I_v` (`≥ 4^{-d} n^{p/3}` and
     `≥ d^{-2} n^{p/3}`).
3. **Section 3 — Inline Lemma 31 & Pure-`ℕ` Lemma 21:**
   - Unified 10-line greedy minimal-subtree isolation `flos20_lemma31_tree_isolation` covering both
     non-commutative `ParseShapeDeg d` and commutative `CommSMShape d`.
   - Pure-`ℕ` central binomial bound `(m + 1) * Nat.choose m (m / 2) ^ 2 ≤ 4 ^ m` and
     pure-`ℕ` anti-concentration `flos20_lemma21_bad_subsets_le` (`t_sz = 4 (δ + 1)^2`, `β = 1/2`),
     yielding `flos20_exists_close_subset_noncomm` and `flos20_exists_close_subset_comm`.
4. **Section 4 — Headline Theorems 22–25 (`k = 2^{d^{1-ε}}` Parse Trees):**
   - Exact finite-`ℕ` and asymptotic `∀ ε > 0, ∃ d₀, ∀ d ≥ d₀` theorems for non-commutative
     (`flos20_thm22_noncomm_asymptotic`, `flos20_thm23_noncomm_asymptotic`) and commutative
     set-multilinear (`flos20_thm24_comm_asymptotic`, `flos20_thm25_comm_asymptotic`) circuits,
     plus unconditional `nwPoly` / `ParseNCCircuit` instantiations over every `[Field F]`.
-/

set_option autoImplicit false

namespace PNP.FLOS20ManyParseTreesLowerBounds

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.FLOS20NonAssocHankelRankCore
open PNP.FLOS20ParseTreeHankelDecompCore

/-! ## Section 1: Explicit `NW_{p,d}` Polynomial (`deg < d/2`) & Universal Full Rank -/

/-- Evaluation of the degree-`< h` polynomial `∑_{j < h} c_j X^j` over `ZMod p` at point `i : Fin d`. -/
def nwEval {p h d : Nat} (c : Fin h → ZMod p) (i : Fin d) : ZMod p :=
  ∑ j : Fin h, c j * (i.val : ZMod p) ^ j.val

/-- Word `(nwEval c 0, ..., nwEval c (d - 1)) : Fin d → Fin p` of the Nisan–Wigderson polynomial. -/
def nwWord {p h d : Nat} [NeZero p] (c : Fin h → ZMod p) : Fin d → Fin p :=
  fun i => ⟨(nwEval c i).val, ZMod.val_lt _⟩

/-- Explicit Nisan–Wigderson polynomial `NW_{p,h,d}` over ANY semiring/field `F`: indicator of
degree-`< h` univariate polynomial evaluation tuples over `ZMod p` at points `0, 1, ..., d - 1`. -/
noncomputable def nwPoly (F : Type*) [Zero F] [One F] (p h d : Nat) [NeZero p] :
    (Fin d → Fin p) → F := by
  classical
  exact fun w => if ∃ c : Fin h → ZMod p, nwWord c = w then 1 else 0

/-- Homogeneous `NCPoly F p` lift of `NW_{p,h,d}` summing `ncMonomial (List.ofFn (nwWord c))`. -/
noncomputable def nwNCPoly (F : Type*) [CommSemiring F] (p h d : Nat) [NeZero p] : NCPoly F p :=
  ∑ c : Fin h → ZMod p, ncMonomial (List.ofFn (nwWord (d := d) c)) (1 : F)

/-- Every monomial in `nwNCPoly F p h d` has length `d`. -/
theorem nwNCPoly_isHomog (F : Type*) [CommSemiring F] (p h d : Nat) [NeZero p] :
    IsHomogNCPoly d (nwNCPoly F p h d) := by
  intro w hw
  unfold nwNCPoly at hw
  rw [ncCoeff_sum] at hw
  by_contra hne
  apply hw
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [ncCoeff_ncMonomial]
  have hneq : List.ofFn (nwWord (d := d) c) ≠ w := fun heq => hne (by rw [← heq, List.length_ofFn])
  simp [hneq]

-- Helper: distinct elements of `Fin d` cast injectively into `ZMod p` when `d ≤ p`.
private theorem fin_natCast_zmod_inj {p d : Nat} [NeZero p] (hd : d ≤ p) :
    Function.Injective (fun i : Fin d => (i.val : ZMod p)) := by
  intro i j hij
  have hmod := (ZMod.natCast_eq_natCast_iff' i.val j.val p).mp hij
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt hd),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le j.isLt hd)] at hmod
  exact Fin.ext hmod

/-- Lagrange uniqueness over `ZMod p`: restricting `nwEval c` to ANY subset `A : Finset (Fin d)`
of size `h` is injective (hence bijective!) whenever `p` is prime and `d ≤ p`. -/
theorem nwEval_restrict_bijective {p h d : Nat} [Fact p.Prime] (hd : d ≤ p)
    (A : Finset (Fin d)) (hA : A.card = h) :
    Function.Bijective (fun (c : Fin h → ZMod p) (i : { i : Fin d // i ∈ A }) => nwEval c i.1) := by
  have hinj : Function.Injective
      (fun (c : Fin h → ZMod p) (i : { i : Fin d // i ∈ A }) => nwEval c i.1) := by
    intro c₁ c₂ hEq
    by_cases hh : h = 0
    · subst hh; funext j; exact Fin.elim0 j
    let P : Polynomial (ZMod p) :=
      ∑ j : Fin h, Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ j.val
    have hcoeff : ∀ j : Fin h, P.coeff j.val = c₁ j - c₂ j := by
      intro j
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro k _ hk
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : j.val ≠ k.val := fun h' => hk (Fin.ext h'.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have heval : ∀ i : Fin d, P.eval (i.val : ZMod p) = nwEval c₁ i - nwEval c₂ i := by
      intro i
      dsimp only [P, nwEval]
      rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_mul]
    have hP0 : P = 0 := by
      by_contra hPne
      let S : Finset (ZMod p) := A.image (fun i : Fin d => (i.val : ZMod p))
      have hScard : S.card = h := by
        rw [Finset.card_image_of_injective _ (fin_natCast_zmod_inj hd), hA]
      have hSsub : S ⊆ P.roots.toFinset := by
        intro x hx
        obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, heval i]
        have hval := congrFun hEq ⟨i, hiA⟩
        dsimp only at hval
        rw [hval, sub_self]
      have hle1 : h ≤ P.roots.card := by
        calc h = S.card := hScard.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
      have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      have hdeg_lt : P.natDegree < h := by
        have hsum_le : P.natDegree ≤
            Finset.univ.sup (fun j : Fin h => (Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ j.val).natDegree) :=
          Polynomial.natDegree_sum_le Finset.univ _
        have hsup_lt : Finset.univ.sup
            (fun j : Fin h => (Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ j.val).natDegree) ≤ h - 1 := by
          refine Finset.sup_le fun j _ => ?_
          have h1 := Polynomial.natDegree_C_mul_X_pow_le (c₁ j - c₂ j) j.val
          omega
        omega
      omega
    funext j
    have hj := hcoeff j
    rw [hP0, Polynomial.coeff_zero] at hj
    exact sub_eq_zero.mp hj.symm
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe, hA]

/-- Bijection between degree-`< h` coefficient vectors and evaluation tuples on ANY `A` of size `h`. -/
noncomputable def nwWordRestrictEquiv {p h d : Nat} [Fact p.Prime] (hd : d ≤ p)
    (A : Finset (Fin d)) (hA : A.card = h) :
    (Fin h → ZMod p) ≃ ({ i : Fin d // i ∈ A } → Fin p) :=
  (Equiv.ofBijective _ (nwEval_restrict_bijective hd A hA)).trans
    (Equiv.arrowCongr (Equiv.refl _)
      { toFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        invFun := fun x => (x.val : ZMod p)
        left_inv := fun z => ZMod.natCast_zmod_val z
        right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) })

/-- On `d ≥ h`, `nwWord` is injective on coefficient vectors `Fin h → ZMod p`. -/
theorem nwWord_injective {p h d : Nat} [Fact p.Prime] (hhd : h ≤ d) (hdp : d ≤ p) :
    Function.Injective (nwWord (p := p) (h := h) (d := d)) := by
  let A : Finset (Fin d) := Finset.univ.filter fun i : Fin d => i.val < h
  have hA : A.card = h := by
    let g : Fin h → Fin d := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hhd⟩
    have hg : Finset.univ.image g = A := by
      ext i; simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g)
      (fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; exact hv)),
      Finset.card_univ, Fintype.card_fin]
  intro c₁ c₂ hEq
  apply (nwWordRestrictEquiv hdp A hA).injective
  funext i
  exact congrFun hEq i.1

/-- Exact bridge: `ofNCPoly d (nwNCPoly F p h d) = nwPoly F p h d` whenever `h ≤ d ≤ p`. -/
theorem ofNCPoly_nwNCPoly {F : Type*} [CommSemiring F] {p h d : Nat} [Fact p.Prime]
    (hhd : h ≤ d) (hdp : d ≤ p) :
    ofNCPoly d (nwNCPoly F p h d) = nwPoly F p h d := by
  classical
  funext w
  simp only [ofNCPoly, nwNCPoly, nwPoly, ncCoeff_sum]
  by_cases hex : ∃ c : Fin h → ZMod p, nwWord c = w
  · obtain ⟨c₀, hc₀⟩ := hex
    simp only [show ∃ c : Fin h → ZMod p, nwWord c = w from ⟨c₀, hc₀⟩, ↓reduceIte]
    rw [Finset.sum_eq_single c₀]
    · rw [hc₀, ncCoeff_ncMonomial]; simp
    · intro c _ hc
      rw [ncCoeff_ncMonomial]
      have hne : List.ofFn (nwWord (d := d) c) ≠ List.ofFn w := fun heq => by
        have hfun : nwWord (d := d) c = w := by
          funext i
          have hget := congrArg (fun l : List (Fin p) => l[i.val]?) heq
          simpa [List.getElem?_ofFn] using hget
        exact hc (nwWord_injective hhd hdp (hfun.trans hc₀.symm))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ncCoeff_ncMonomial]
    have hne : List.ofFn (nwWord (d := d) c) ≠ List.ofFn w := fun heq => by
      apply hex; refine ⟨c, ?_⟩
      funext i
      have hget := congrArg (fun l : List (Fin p) => l[i.val]?) heq
      simpa [List.getElem?_ofFn] using hget
    simp [hne]

/-- **Universal Full Rank of `NW_{p, h, 2h}` over Every Field (`[FLOS20-E6]`):**
For ANY prime `p ≥ 2 * h`, ANY field `F` (any characteristic!), and ANY subset
`A : Finset (Fin (2 * h))` of cardinality `h` (interval or non-interval!), the partial-derivative
matrix `partDerivMat (nwPoly F p h (2 * h)) A` is a permutation matrix of exact rank `p ^ h`. -/
theorem partDerivMat_nwPoly_rank_eq (F : Type*) [Field F] {p h : Nat} [Fact p.Prime]
    (hdp : 2 * h ≤ p) (A : Finset (Fin (2 * h))) (hA : A.card = h) :
    (partDerivMat (nwPoly F p h (2 * h)) A).rank = p ^ h := by
  classical
  have hAc : Aᶜ.card = h := by
    rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  let eA : (Fin h → ZMod p) ≃ ({ i : Fin (2 * h) // i ∈ A } → Fin p) :=
    nwWordRestrictEquiv hdp A hA
  let eAc : (Fin h → ZMod p) ≃ ({ i : Fin (2 * h) // i ∉ A } → Fin p) :=
    (nwWordRestrictEquiv hdp Aᶜ hAc).trans
      (Equiv.arrowCongr
        { toFun := fun i => ⟨i.1, Finset.mem_compl.mp i.2⟩
          invFun := fun i => ⟨i.1, Finset.mem_compl.mpr i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        (Equiv.refl _))
  let e : ({ i : Fin (2 * h) // i ∈ A } → Fin p) ≃ ({ i : Fin (2 * h) // i ∉ A } → Fin p) :=
    eA.symm.trans eAc
  have hmat : partDerivMat (nwPoly F p h (2 * h)) A =
      Matrix.of (fun u v => if u = e v then (1 : F) else 0) := by
    ext u v
    simp only [partDerivMat, Matrix.of_apply, nwPoly]
    have hiff : (∃ c : Fin h → ZMod p, nwWord c = interleave A u v) ↔ u = e v := by
      constructor
      · rintro ⟨c, hc⟩
        have hu : eAc c = u := by
          funext i
          have hi := congrFun hc i.1
          simpa [eAc, nwWordRestrictEquiv, nwWord, interleave, i.2] using hi
        have hv : eA c = v := by
          funext i
          have hi := congrFun hc i.1
          simpa [eA, nwWordRestrictEquiv, nwWord, interleave, i.2] using hi
        dsimp only [e, Equiv.trans_apply]
        rw [← hv, Equiv.symm_apply_apply, hu]
      · intro heq
        refine ⟨eA.symm v, ?_⟩
        funext i
        by_cases hi : i ∈ A
        · have hv : eA (eA.symm v) ⟨i, hi⟩ = v ⟨i, hi⟩ := congrFun (eA.apply_symm_apply v) ⟨i, hi⟩
          change nwWord (eA.symm v) i = v ⟨i, hi⟩ at hv
          simp only [interleave, hi, ↓reduceDIte]; exact hv
        · have hu : eAc (eA.symm v) ⟨i, hi⟩ = u ⟨i, hi⟩ := (congrFun heq ⟨i, hi⟩).symm
          change nwWord (eA.symm v) i = u ⟨i, hi⟩ at hu
          simp only [interleave, hi, ↓reduceDIte]; exact hu
    simp only [hiff]
  rw [hmat, matrix_rank_perm_eq]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hA]

/-! ## Section 2: Structured Parse-Tree Families (Theorems 17, 18 `[FLOS20-E3]`, 19, 20 `[P2-FLOS20-E8]`) -/

/-- Prefix-free binary preorder encoding of a `ParseShape`. -/
def encodeShape : ParseShape → List Bool
  | .leaf => [false]
  | .node l r => true :: (encodeShape l ++ encodeShape r)

/-- Length identity: `(encodeShape s).length = 2 * s.deg - 1`. -/
theorem encodeShape_length (s : ParseShape) : (encodeShape s).length = 2 * s.deg - 1 := by
  induction s with
  | leaf => rfl
  | node l r ihl ihr =>
      have hl := l.one_le_deg; have hr := r.one_le_deg
      simp only [encodeShape, ParseShape.deg, List.length_cons, List.length_append, ihl, ihr]
      omega

/-- Prefix-freeness of `encodeShape`. -/
theorem encodeShape_prefix_free :
    ∀ {s₁ s₂ : ParseShape} {rest₁ rest₂ : List Bool},
      encodeShape s₁ ++ rest₁ = encodeShape s₂ ++ rest₂ → s₁ = s₂ ∧ rest₁ = rest₂
  | .leaf, .leaf, _, _, h => by simpa [encodeShape] using h
  | .leaf, .node _ _, _, _, h => by simp [encodeShape] at h
  | .node _ _, .leaf, _, _, h => by simp [encodeShape] at h
  | .node l₁ r₁, .node l₂ r₂, rest₁, rest₂, h => by
      simp only [encodeShape, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hl, hrrest⟩ := encodeShape_prefix_free h
      obtain ⟨hr, hrest⟩ := encodeShape_prefix_free hrrest
      exact ⟨by rw [hl, hr], hrest⟩

/-- Catalan upper bound: `Fintype.card (ParseShapeDeg d) ≤ 4 ^ d`. -/
theorem card_parseShapeDeg_le_four_pow (d : Nat) : Fintype.card (ParseShapeDeg d) ≤ 4 ^ d := by
  let g : ParseShapeDeg d → (Fin (2 * d - 1) → Bool) := fun s i =>
    (encodeShape s.1).get ⟨i.val, by rw [encodeShape_length, s.2]; exact i.isLt⟩
  have hinj : Function.Injective g := by
    intro s₁ s₂ hEq
    have hlist : encodeShape s₁.1 = encodeShape s₂.1 := by
      apply List.ext_getElem
      · rw [encodeShape_length, encodeShape_length, s₁.2, s₂.2]
      · intro i hi1 hi2
        have hlt : i < 2 * d - 1 := by rw [encodeShape_length, s₁.2] at hi1; exact hi1
        simpa [g, List.get_eq_getElem] using congrFun hEq ⟨i, hlt⟩
    have hpre := encodeShape_prefix_free (rest₁ := []) (rest₂ := []) (by simpa using hlist)
    exact Subtype.ext hpre.1
  calc Fintype.card (ParseShapeDeg d)
      ≤ Fintype.card (Fin (2 * d - 1) → Bool) := Fintype.card_le_of_injective g hinj
    _ = 2 ^ (2 * d - 1) := by simp
    _ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    _ = 4 ^ d := by rw [pow_mul]; norm_num

/-- A `ParseShape` is skew iff every internal node has at least one leaf child (FLOS '20 §4.1). -/
def IsSkewShape : ParseShape → Prop
  | .leaf => True
  | .node l r => (l = .leaf ∧ IsSkewShape r) ∨ (r = .leaf ∧ IsSkewShape l)

-- Decidability instance for `IsSkewShape`.
instance decidableIsSkewShape : DecidablePred IsSkewShape
  | .leaf => isTrue trivial
  | .node l r => by
      haveI := decidableIsSkewShape l
      haveI := decidableIsSkewShape r
      unfold IsSkewShape; exact inferInstance

/-- Binary encoding of a skew shape of degree `d` into `d - 1` bits. -/
def encodeSkew : ParseShape → List Bool
  | .leaf => []
  | .node .leaf r => false :: encodeSkew r
  | .node l .leaf => true :: encodeSkew l
  | .node _ _ => []

/-- Length identity for `encodeSkew` on skew shapes: `(encodeSkew s).length = s.deg - 1`. -/
theorem encodeSkew_length {s : ParseShape} (hs : IsSkewShape s) :
    (encodeSkew s).length = s.deg - 1 := by
  induction s with
  | leaf => rfl
  | node l r ihl ihr =>
      rcases hs with ⟨rfl, hr⟩ | ⟨rfl, hl⟩
      · have hr1 := r.one_le_deg
        simp only [encodeSkew, List.length_cons, ihr hr, ParseShape.deg]; omega
      · cases l with
        | leaf => simp [encodeSkew, ParseShape.deg]
        | node l₁ l₂ =>
            have hl1 := l₁.one_le_deg; have hl2 := l₂.one_le_deg
            simp only [encodeSkew, List.length_cons, ihl hl, ParseShape.deg]; omega

/-- Injectivity of `encodeSkew` on skew shapes. -/
theorem encodeSkew_inj :
    ∀ {s₁ s₂ : ParseShape}, IsSkewShape s₁ → IsSkewShape s₂ → encodeSkew s₁ = encodeSkew s₂ → s₁ = s₂
  | .leaf, .leaf, _, _, _ => rfl
  | .leaf, .node l₂ r₂, _, hs₂, h => by
      rcases hs₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp [encodeSkew] at h
      · cases l₂ <;> simp [encodeSkew] at h
  | .node l₁ r₁, .leaf, hs₁, _, h => by
      rcases hs₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp [encodeSkew] at h
      · cases l₁ <;> simp [encodeSkew] at h
  | .node l₁ r₁, .node l₂ r₂, hs₁, hs₂, h => by
      rcases hs₁ with ⟨rfl, hr₁⟩ | ⟨rfl, hl₁⟩
      · rcases hs₂ with ⟨rfl, hr₂⟩ | ⟨rfl, hl₂⟩
        · simp only [encodeSkew, List.cons.injEq, true_and] at h
          rw [encodeSkew_inj hr₁ hr₂ h]
        · cases l₂ with
          | leaf =>
              simp only [encodeSkew, List.cons.injEq, true_and] at h
              rw [encodeSkew_inj hr₁ (show IsSkewShape .leaf from trivial) h]
          | node _ _ => simp [encodeSkew] at h
      · cases l₁ with
        | leaf =>
            rcases hs₂ with ⟨rfl, hr₂⟩ | ⟨rfl, hl₂⟩
            · simp only [encodeSkew, List.cons.injEq, true_and] at h
              rw [encodeSkew_inj (show IsSkewShape .leaf from trivial) hr₂ h]
            · cases l₂ with
              | leaf => rfl
              | node _ _ => simp [encodeSkew] at h
        | node a₁ b₁ =>
            rcases hs₂ with ⟨rfl, _⟩ | ⟨rfl, hl₂⟩
            · simp [encodeSkew] at h
            · cases l₂ with
              | leaf => simp [encodeSkew] at h
              | node a₂ b₂ =>
                  simp only [encodeSkew, List.cons.injEq, true_and] at h
                  rw [encodeSkew_inj hl₁ hl₂ h]

/-- At most `2 ^ d` skew shapes of degree `d` exist. -/
theorem card_skewShapeDeg_le_two_pow (d : Nat) :
    (Finset.univ.filter fun s : ParseShapeDeg d => IsSkewShape s.1).card ≤ 2 ^ d := by
  classical
  let S := Finset.univ.filter fun s : ParseShapeDeg d => IsSkewShape s.1
  let g : { s : ParseShapeDeg d // s ∈ S } → (Fin (d - 1) → Bool) := fun s i =>
    (encodeSkew s.1.1).get ⟨i.val, by
      have hs : IsSkewShape s.1.1 := (Finset.mem_filter.mp s.2).2
      rw [encodeSkew_length hs, s.1.2]; exact i.isLt⟩
  have hinj : Function.Injective g := by
    intro s₁ s₂ hEq
    have hs₁ : IsSkewShape s₁.1.1 := (Finset.mem_filter.mp s₁.2).2
    have hs₂ : IsSkewShape s₂.1.1 := (Finset.mem_filter.mp s₂.2).2
    have hlist : encodeSkew s₁.1.1 = encodeSkew s₂.1.1 := by
      apply List.ext_getElem
      · rw [encodeSkew_length hs₁, encodeSkew_length hs₂, s₁.1.2, s₂.1.2]
      · intro i hi1 hi2
        have hlt : i < d - 1 := by rw [encodeSkew_length hs₁, s₁.1.2] at hi1; exact hi1
        simpa [g, List.get_eq_getElem] using congrFun hEq ⟨i, hlt⟩
    exact Subtype.ext (Subtype.ext (encodeSkew_inj hs₁ hs₂ hlist))
  calc S.card = Fintype.card { s : ParseShapeDeg d // s ∈ S } := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (d - 1) → Bool) := Fintype.card_le_of_injective g hinj
    _ = 2 ^ (d - 1) := by simp
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1)

-- Helper: `|A Δ B| + 2 |A ∩ B| = |A| + |B|` for any two finsets.
private theorem card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)]
  omega

/-- Middle half-interval `I_mid = [q, 3q)` inside `Fin (4 * q)` (FLOS '20 Theorems 17–18). -/
def midInterval (q : Nat) : Finset (Fin (4 * q)) :=
  intervalFinset (4 * q) q (2 * q)

/-- Exact distance bound between `midInterval q` and ANY interval `I` of length `m ∈ [2q + δ, 4q - δ]`:
`setDist (midInterval q) I.toFinset ≤ 2 * q - δ` (covers both Theorem 17 at `δ = q` and
repaired Theorem 18 `[FLOS20-E3]`). -/
theorem setDist_midInterval_of_band {q δ : Nat} (I : Interval (4 * q))
    (hlo : 2 * q + δ ≤ I.len) (hhi : I.len ≤ 4 * q - δ) :
    setDist (midInterval q) I.toFinset ≤ 2 * q - δ := by
  have hle : setDist (midInterval q) I.toFinset ≤ (symmDiff (midInterval q) I.toFinset).card :=
    Nat.min_le_left _ _
  refine hle.trans ?_
  have hlen : I.1.2 - I.1.1 = I.len := rfl
  have h12 : I.1.1 < I.1.2 := I.2.1
  have h2d : I.1.2 ≤ 4 * q := I.2.2
  have hcard_I : I.toFinset.card = I.len := by
    let g : Fin I.len → Fin (4 * q) := fun j => ⟨I.1.1 + j.val, by omega⟩
    have hg : Finset.univ.image g = I.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_interval_toFinset]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨h1, h2⟩ => ⟨⟨x.val - I.1.1, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hcard_M : (midInterval q).card = 2 * q := by
    let g : Fin (2 * q) → Fin (4 * q) := fun j => ⟨q + j.val, by omega⟩
    have hg : Finset.univ.image g = midInterval q := by
      ext x
      simp only [midInterval, intervalFinset, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨h1, h2⟩ => ⟨⟨x.val - q, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  let lo := max I.1.1 q
  let hi := min I.1.2 (3 * q)
  have hlo_le_hi : lo ≤ hi := by dsimp only [lo, hi]; omega
  have hcard_inter : (midInterval q ∩ I.toFinset).card = hi - lo := by
    let g : Fin (hi - lo) → Fin (4 * q) := fun j => ⟨lo + j.val, by dsimp only [lo, hi]; omega⟩
    have hg : Finset.univ.image g = midInterval q ∩ I.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_inter, midInterval,
        intervalFinset, Finset.mem_filter, mem_interval_toFinset]
      constructor
      · rintro ⟨j, rfl⟩; dsimp only [g, lo, hi] at *; omega
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        refine ⟨⟨x.val - lo, by dsimp only [lo, hi]; omega⟩, Fin.ext (by dsimp only [g, lo]; omega)⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hsd := card_symmDiff_add_two_mul_inter (midInterval q) I.toFinset
  rw [hcard_M, hcard_I, hcard_inter] at hsd
  dsimp only [lo, hi] at hsd
  omega

/-- Exact tightness witness for `[FLOS20-E3]` (Theorem 18): the band-boundary interval
`[0, 2q + δ)` has exact `setDist (midInterval q) = 2q - δ` (for `δ ≤ q`), refuting the
published `d/2 - ε d` exponent in favor of the sharp `d/2 - ε d / 2` bound. -/
theorem flos20_thm18_tightness_witness {q δ : Nat} (hq : 1 ≤ q) (hδ : δ ≤ q) :
    setDist (midInterval q) (intervalFinset (4 * q) 0 (2 * q + δ)) = 2 * q - δ := by
  let I : Finset (Fin (4 * q)) := intervalFinset (4 * q) 0 (2 * q + δ)
  have hcard_M : (midInterval q).card = 2 * q := by
    let g : Fin (2 * q) → Fin (4 * q) := fun j => ⟨q + j.val, by omega⟩
    have hg : Finset.univ.image g = midInterval q := by
      ext x; simp only [midInterval, intervalFinset, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨h1, h2⟩ => ⟨⟨x.val - q, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hcard_I : I.card = 2 * q + δ := by
    let g : Fin (2 * q + δ) → Fin (4 * q) := fun j => ⟨j.val, by omega⟩
    have hg : Finset.univ.image g = I := by
      ext x; simp only [I, intervalFinset, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨_, h2⟩ => ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g)
      (fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; exact hv)),
      Finset.card_univ, Fintype.card_fin]
  have hcard_inter : (midInterval q ∩ I).card = q + δ := by
    let g : Fin (q + δ) → Fin (4 * q) := fun j => ⟨q + j.val, by omega⟩
    have hg : Finset.univ.image g = midInterval q ∩ I := by
      ext x; simp only [midInterval, I, intervalFinset, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ => ⟨⟨x.val - q, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hsd1 : (symmDiff (midInterval q) I).card = 2 * q - δ := by
    have hsum := card_symmDiff_add_two_mul_inter (midInterval q) I
    rw [hcard_M, hcard_I, hcard_inter] at hsum; omega
  have hsd2 : (symmDiff (midInterval q)ᶜ I).card = 2 * q + δ := by
    rw [symmDiff_compl_left, Finset.card_compl, Fintype.card_fin, hsd1]; omega
  unfold setDist
  rw [hsd1, hsd2]; omega

/-- Every skew shape spans intervals of every length `1 ≤ m ≤ s.deg`. -/
theorem skew_spans_every_size {s : ParseShape} (hs : IsSkewShape s) (off : Nat) :
    ∀ m, 1 ≤ m → m ≤ s.deg → ∃ a b, (a, b) ∈ shapeIntervalsAt s off ∧ b - a = m := by
  induction s generalizing off with
  | leaf =>
      intro m hm1 hm2
      refine ⟨off, off + 1, by simp [shapeIntervalsAt], by simp [ParseShape.deg] at hm2; omega⟩
  | node l r ihl ihr =>
      intro m hm1 hm2
      by_cases htop : m = l.deg + r.deg
      · exact ⟨off, off + l.deg + r.deg, by simp [shapeIntervalsAt], by omega⟩
      · rcases hs with ⟨rfl, hr⟩ | ⟨rfl, hl⟩
        · have hm' : m ≤ r.deg := by simp [ParseShape.deg] at hm2 htop ⊢; omega
          obtain ⟨a, b, hab, hlen⟩ := ihr hr (off + 1) m hm1 hm'
          exact ⟨a, b, by simp [shapeIntervalsAt, ParseShape.deg, hab], hlen⟩
        · have hm' : m ≤ l.deg := by simp [ParseShape.deg] at hm2 htop ⊢; omega
          obtain ⟨a, b, hab, hlen⟩ := ihl hl off m hm1 hm'
          exact ⟨a, b, by simp [shapeIntervalsAt, hab], hlen⟩

/-- **FLOS '20 Theorem 17 & Remark 30 (`flos20_thm17_skew_lb`):**
Over every field `F`, for `q ≥ 1`, `d = 4 * q`, if `partDerivMat (assocProj d C.evalOut) (midInterval q)`
has full rank `(Fintype.card X) ^ (2 * q)` and every parse tree of `C` is skew, then
`(Fintype.card X) ^ q ≤ 2 ^ d * C.size` (Theorem 12) and `(Fintype.card X) ^ q ≤ d ^ 2 * C.size`
(Theorem 13 / Remark 30). -/
theorem flos20_thm17_skew_lb {F : Type*} [Field F] {X : Type} [Fintype X] {q : Nat} (hq : 1 ≤ q)
    (C : NonAssocCircuit F X)
    (hrank : (partDerivMat (assocProj (4 * q) C.evalOut) (midInterval q)).rank =
      (Fintype.card X) ^ (2 * q))
    (hskew : ∀ s ∈ parseTrees (4 * q) C.evalOut, IsSkewShape s.1) :
    (Fintype.card X) ^ q ≤ 2 ^ (4 * q) * C.size ∧
    (Fintype.card X) ^ q ≤ (4 * q) ^ 2 * C.size := by
  have hd : 1 ≤ 4 * q := by omega
  have hdist : ∀ s ∈ parseTrees (4 * q) C.evalOut, shapeDist (midInterval q) s ≤ q := by
    intro s hs
    obtain ⟨a, b, hab, hlen⟩ := skew_spans_every_size (hskew s hs) 0 (3 * q) (by omega)
      (by rw [s.2]; omega)
    have hbounds := mem_shapeIntervalsAt_iff.mp hab
    obtain ⟨r, s₀, hplug, ha, hb⟩ := hbounds
    have hle_d : b ≤ 4 * q := by
      have := r.plug_deg s₀; rw [hplug, s.2] at this; omega
    let I : Interval (4 * q) := ⟨(a, b), by omega, hle_d⟩
    refine (shapeDist_le_iff hd (midInterval q) s q).mpr ⟨I, ?_, ?_⟩
    · simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
    · have hbd := setDist_midInterval_of_band (q := q) (δ := q) I
        (by dsimp only [Interval.len, I]; omega) (by dsimp only [Interval.len, I]; omega)
      omega
  have hcard : (parseTrees (4 * q) C.evalOut).card ≤ 2 ^ (4 * q) := by
    calc (parseTrees (4 * q) C.evalOut).card
        ≤ (Finset.univ.filter fun s : ParseShapeDeg (4 * q) => IsSkewShape s.1).card :=
          Finset.card_le_card fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hskew s hs⟩
      _ ≤ 2 ^ (4 * q) := card_skewShapeDeg_le_two_pow (4 * q)
  have h12 := flos20_thm12_noncomm_parse_tree_rank_le hd C (midInterval q) q hdist
  have h13 := flos20_thm13_noncomm_global_rank_le hd C (midInterval q) q hdist
  rw [hrank] at h12 h13
  by_cases hX0 : Fintype.card X = 0
  · rw [hX0, zero_pow (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hXp : 0 < (Fintype.card X) ^ q := Nat.pow_pos (Nat.pos_of_ne_zero hX0)
  have hmul : (Fintype.card X) ^ (2 * q) = (Fintype.card X) ^ q * (Fintype.card X) ^ q := by
    rw [← pow_add, two_mul]
  constructor
  · have h12' : (Fintype.card X) ^ q * (Fintype.card X) ^ q ≤
        (Fintype.card X) ^ q * (2 ^ (4 * q) * C.size) := by
      calc (Fintype.card X) ^ q * (Fintype.card X) ^ q = (Fintype.card X) ^ (2 * q) := hmul.symm
        _ ≤ (parseTrees (4 * q) C.evalOut).card * (Fintype.card X) ^ q * C.size := h12
        _ ≤ 2 ^ (4 * q) * (Fintype.card X) ^ q * C.size :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
        _ = (Fintype.card X) ^ q * (2 ^ (4 * q) * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h12' hXp
  · have h13' : (Fintype.card X) ^ q * (Fintype.card X) ^ q ≤
        (Fintype.card X) ^ q * ((4 * q) ^ 2 * C.size) := by
      calc (Fintype.card X) ^ q * (Fintype.card X) ^ q = (Fintype.card X) ^ (2 * q) := hmul.symm
        _ ≤ (4 * q) ^ 2 * (Fintype.card X) ^ q * C.size := h13
        _ = (Fintype.card X) ^ q * ((4 * q) ^ 2 * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h13' hXp

/-- A `ParseShape` is `K`-unbalanced iff every internal node has at least one child of degree `≤ K`. -/
def IsUnbalancedShape (K : Nat) : ParseShape → Prop
  | .leaf => True
  | .node l r => min l.deg r.deg ≤ K ∧ IsUnbalancedShape K l ∧ IsUnbalancedShape K r

-- Helper: every `ParseShape` spans its root interval `(off, off + s.deg)`.
private theorem shapeIntervalsAt_root (s : ParseShape) (off : Nat) :
    (off, off + s.deg) ∈ shapeIntervalsAt s off := by
  cases s with
  | leaf => simp [shapeIntervalsAt, ParseShape.deg]
  | node l r => simp [shapeIntervalsAt, ParseShape.deg, Nat.add_assoc]

/-- Heavy-child descent: every `K`-unbalanced shape with `m_hi ≤ s.deg` and `K < m_hi` spans an
interval of length `∈ [m_hi - K, m_hi]`. -/
theorem unbalanced_hits_band {K m_hi : Nat} (hK : K < m_hi) :
    ∀ {s : ParseShape} (off : Nat), IsUnbalancedShape K s → m_hi ≤ s.deg →
      ∃ a b, (a, b) ∈ shapeIntervalsAt s off ∧ m_hi - K ≤ b - a ∧ b - a ≤ m_hi := by
  intro s; induction s with
  | leaf =>
      intro off _ hle
      simp only [ParseShape.deg] at hle
      exact ⟨off, off + 1, by simp [shapeIntervalsAt], by omega, by omega⟩
  | node l r ihl ihr =>
      intro off ⟨hmin, hl, hr⟩ hdeg
      simp only [ParseShape.deg] at hdeg
      by_cases hself : l.deg + r.deg ≤ m_hi
      · exact ⟨off, off + l.deg + r.deg, by simp [shapeIntervalsAt], by omega, by omega⟩
      · by_cases hlr : l.deg ≤ r.deg
        · have hlK : l.deg ≤ K := by rw [min_eq_left hlr] at hmin; exact hmin
          by_cases hr_hi : m_hi ≤ r.deg
          · obtain ⟨a, b, hab, h1, h2⟩ := ihr (off + l.deg) hr hr_hi
            exact ⟨a, b, by simp [shapeIntervalsAt, hab], h1, h2⟩
          · exact ⟨off + l.deg, off + l.deg + r.deg, by
              simp only [shapeIntervalsAt, Finset.mem_insert, Finset.mem_union]
              exact Or.inr (Or.inr (shapeIntervalsAt_root r (off + l.deg))), by omega, by omega⟩
        · have hrK : r.deg ≤ K := by rw [min_eq_right (Nat.le_of_not_le hlr)] at hmin; exact hmin
          by_cases hl_hi : m_hi ≤ l.deg
          · obtain ⟨a, b, hab, h1, h2⟩ := ihl off hl hl_hi
            exact ⟨a, b, by simp [shapeIntervalsAt, hab], h1, h2⟩
          · exact ⟨off, off + l.deg, by
              simp only [shapeIntervalsAt, Finset.mem_insert, Finset.mem_union]
              exact Or.inr (Or.inl (shapeIntervalsAt_root l off)), by omega, by omega⟩

/-- **FLOS '20 Theorem 18 (Repaired `[FLOS20-E3]`, `flos20_thm18_unbalanced_lb`):**
Over every field `F`, for `q ≥ 1`, `d = 4 * q`, `K + 2 * δ ≤ 2 * q` (i.e., `K ≤ (1/2 - ε) d`
with `δ = ε d / 2`), if `partDerivMat (assocProj d C.evalOut) (midInterval q)` has full rank
`(Fintype.card X) ^ (2 * q)` and every parse tree of `C` is `K`-unbalanced, then
`(Fintype.card X) ^ δ ≤ 4 ^ d * C.size` (Theorem 12) and `(Fintype.card X) ^ δ ≤ d ^ 2 * C.size`
(Theorem 13). -/
theorem flos20_thm18_unbalanced_lb {F : Type*} [Field F] {X : Type} [Fintype X] {q K δ : Nat}
    (hq : 1 ≤ q) (hKδ : K + 2 * δ ≤ 2 * q) (hX : 1 ≤ Fintype.card X) (C : NonAssocCircuit F X)
    (hrank : (partDerivMat (assocProj (4 * q) C.evalOut) (midInterval q)).rank =
      (Fintype.card X) ^ (2 * q))
    (hunbal : ∀ s ∈ parseTrees (4 * q) C.evalOut, IsUnbalancedShape K s.1) :
    (Fintype.card X) ^ δ ≤ 4 ^ (4 * q) * C.size ∧
    (Fintype.card X) ^ δ ≤ (4 * q) ^ 2 * C.size := by
  have hd : 1 ≤ 4 * q := by omega
  have hdist : ∀ s ∈ parseTrees (4 * q) C.evalOut, shapeDist (midInterval q) s ≤ 2 * q - δ := by
    intro s hs
    obtain ⟨a, b, hab, hlo, hhi⟩ := unbalanced_hits_band (K := K) (m_hi := 4 * q - δ)
      (by omega) 0 (hunbal s hs) (by rw [s.2]; omega)
    obtain ⟨r, s₀, hplug, ha, hb⟩ := mem_shapeIntervalsAt_iff.mp hab
    have hle_d : b ≤ 4 * q := by have := r.plug_deg s₀; rw [hplug, s.2] at this; omega
    let I : Interval (4 * q) := ⟨(a, b), by omega, hle_d⟩
    refine (shapeDist_le_iff hd (midInterval q) s (2 * q - δ)).mpr ⟨I, ?_, ?_⟩
    · simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
    · exact setDist_midInterval_of_band I (by dsimp only [Interval.len, I]; omega)
        (by dsimp only [Interval.len, I]; omega)
  have hcard : (parseTrees (4 * q) C.evalOut).card ≤ 4 ^ (4 * q) :=
    (Finset.card_le_univ _).trans (card_parseShapeDeg_le_four_pow (4 * q))
  have h12 := flos20_thm12_noncomm_parse_tree_rank_le hd C (midInterval q) (2 * q - δ) hdist
  have h13 := flos20_thm13_noncomm_global_rank_le hd C (midInterval q) (2 * q - δ) hdist
  rw [hrank] at h12 h13
  have hXp : 0 < (Fintype.card X) ^ (2 * q - δ) := Nat.pow_pos hX
  have hsplit : (Fintype.card X) ^ (2 * q) =
      (Fintype.card X) ^ (2 * q - δ) * (Fintype.card X) ^ δ := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  constructor
  · have h12' : (Fintype.card X) ^ (2 * q - δ) * (Fintype.card X) ^ δ ≤
        (Fintype.card X) ^ (2 * q - δ) * (4 ^ (4 * q) * C.size) := by
      calc (Fintype.card X) ^ (2 * q - δ) * (Fintype.card X) ^ δ
          = (Fintype.card X) ^ (2 * q) := hsplit.symm
        _ ≤ (parseTrees (4 * q) C.evalOut).card * (Fintype.card X) ^ (2 * q - δ) * C.size := h12
        _ ≤ 4 ^ (4 * q) * (Fintype.card X) ^ (2 * q - δ) * C.size :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
        _ = (Fintype.card X) ^ (2 * q - δ) * (4 ^ (4 * q) * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h12' hXp
  · have h13' : (Fintype.card X) ^ (2 * q - δ) * (Fintype.card X) ^ δ ≤
        (Fintype.card X) ^ (2 * q - δ) * ((4 * q) ^ 2 * C.size) := by
      calc (Fintype.card X) ^ (2 * q - δ) * (Fintype.card X) ^ δ
          = (Fintype.card X) ^ (2 * q) := hsplit.symm
        _ ≤ (4 * q) ^ 2 * (Fintype.card X) ^ (2 * q - δ) * C.size := h13
        _ = (Fintype.card X) ^ (2 * q - δ) * ((4 * q) ^ 2 * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h13' hXp

/-- Left half-interval `[0, h)` inside `Fin (2 * h)` (FLOS '20 Theorem 19). -/
def leftHalfInterval (h : Nat) : Finset (Fin (2 * h)) :=
  intervalFinset (2 * h) 0 h

/-- A `ParseShape` is root-`δ`-balanced iff it is `.node l r` with `δ ≤ l.deg` and `δ ≤ r.deg`. -/
def IsRootBalancedShape (δ : Nat) : ParseShape → Prop
  | .leaf => False
  | .node l r => δ ≤ l.deg ∧ δ ≤ r.deg

/-- **FLOS '20 Theorem 19 (`flos20_thm19_balanced_lb`):**
Over every field `F`, for `h ≥ 1`, `δ ≤ h`, `1 ≤ Fintype.card X`, if
`partDerivMat (assocProj (2 * h) C.evalOut) (leftHalfInterval h)` has full rank
`(Fintype.card X) ^ h` and every parse tree of `C` is root-`δ`-balanced (in particular, any
`ε`-balanced circuit with `δ = ⌊ε d⌋`), then `(Fintype.card X) ^ δ ≤ 4 ^ (2 * h) * C.size`
(Theorem 12) and `(Fintype.card X) ^ δ ≤ (2 * h) ^ 2 * C.size` (Theorem 13). -/
theorem flos20_thm19_balanced_lb {F : Type*} [Field F] {X : Type} [Fintype X] {h δ : Nat}
    (hh : 1 ≤ h) (hδ : δ ≤ h) (hX : 1 ≤ Fintype.card X) (C : NonAssocCircuit F X)
    (hrank : (partDerivMat (assocProj (2 * h) C.evalOut) (leftHalfInterval h)).rank =
      (Fintype.card X) ^ h)
    (hbal : ∀ s ∈ parseTrees (2 * h) C.evalOut, IsRootBalancedShape δ s.1) :
    (Fintype.card X) ^ δ ≤ 4 ^ (2 * h) * C.size ∧
    (Fintype.card X) ^ δ ≤ (2 * h) ^ 2 * C.size := by
  have hd : 1 ≤ 2 * h := by omega
  have hdist : ∀ s ∈ parseTrees (2 * h) C.evalOut, shapeDist (leftHalfInterval h) s ≤ h - δ := by
    intro s hs
    have hb := hbal s hs
    cases hseq : s.1 with
    | leaf => rw [hseq] at hb; exact False.elim hb
    | node l r =>
        rw [hseq] at hb
        have hdeg : l.deg + r.deg = 2 * h := by simpa [hseq, ParseShape.deg] using s.2
        let I : Interval (2 * h) := ⟨(0, l.deg), l.one_le_deg, by omega⟩
        have hIin : I ∈ shapeIntervals s := by
          simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, hseq,
            shapeIntervalsAt, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl (by simpa [I] using shapeIntervalsAt_root l 0))
        refine (shapeDist_le_iff hd (leftHalfInterval h) s (h - δ)).mpr ⟨I, hIin, ?_⟩
        refine (Nat.min_le_left _ _).trans ?_
        have hcard_L : (leftHalfInterval h).card = h := by
          let g : Fin h → Fin (2 * h) := fun j => ⟨j.val, by omega⟩
          have hg : Finset.univ.image g = leftHalfInterval h := by
            ext x; simp only [leftHalfInterval, intervalFinset, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_filter]
            exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
              fun ⟨_, h2⟩ => ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩⟩
          rw [← hg, Finset.card_image_of_injective Finset.univ (f := g)
      (fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; exact hv)),
            Finset.card_univ, Fintype.card_fin]
        have hcard_I : I.toFinset.card = l.deg := by
          let g : Fin l.deg → Fin (2 * h) := fun j => ⟨j.val, by omega⟩
          have hg : Finset.univ.image g = I.toFinset := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_interval_toFinset]
            exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g, I]; omega,
              fun ⟨_, h2⟩ => ⟨⟨x.val, by dsimp only [I] at h2; omega⟩, Fin.ext rfl⟩⟩
          rw [← hg, Finset.card_image_of_injective Finset.univ (f := g)
      (fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; exact hv)),
            Finset.card_univ, Fintype.card_fin]
        have hcard_inter : (leftHalfInterval h ∩ I.toFinset).card = min h l.deg := by
          let g : Fin (min h l.deg) → Fin (2 * h) := fun j => ⟨j.val, by omega⟩
          have hg : Finset.univ.image g = leftHalfInterval h ∩ I.toFinset := by
            ext x; simp only [leftHalfInterval, intervalFinset, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_inter, Finset.mem_filter, mem_interval_toFinset]
            exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g, I]; omega,
              fun ⟨⟨_, h2⟩, ⟨_, h4⟩⟩ => ⟨⟨x.val, by dsimp only [I] at h4; omega⟩, Fin.ext rfl⟩⟩
          rw [← hg, Finset.card_image_of_injective Finset.univ (f := g)
      (fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; exact hv)),
            Finset.card_univ, Fintype.card_fin]
        have hsum := card_symmDiff_add_two_mul_inter (leftHalfInterval h) I.toFinset
        rw [hcard_L, hcard_I, hcard_inter] at hsum
        have hbl := hb.1; have hbr := hb.2; omega
  have hcard : (parseTrees (2 * h) C.evalOut).card ≤ 4 ^ (2 * h) :=
    (Finset.card_le_univ _).trans (card_parseShapeDeg_le_four_pow (2 * h))
  have h12 := flos20_thm12_noncomm_parse_tree_rank_le hd C (leftHalfInterval h) (h - δ) hdist
  have h13 := flos20_thm13_noncomm_global_rank_le hd C (leftHalfInterval h) (h - δ) hdist
  rw [hrank] at h12 h13
  have hXp : 0 < (Fintype.card X) ^ (h - δ) := Nat.pow_pos hX
  have hsplit : (Fintype.card X) ^ h = (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ := by
    rw [← pow_add, Nat.sub_add_cancel hδ]
  constructor
  · have h12' : (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ ≤
        (Fintype.card X) ^ (h - δ) * (4 ^ (2 * h) * C.size) := by
      calc (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ = (Fintype.card X) ^ h := hsplit.symm
        _ ≤ (parseTrees (2 * h) C.evalOut).card * (Fintype.card X) ^ (h - δ) * C.size := h12
        _ ≤ 4 ^ (2 * h) * (Fintype.card X) ^ (h - δ) * C.size :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
        _ = (Fintype.card X) ^ (h - δ) * (4 ^ (2 * h) * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h12' hXp
  · have h13' : (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ ≤
        (Fintype.card X) ^ (h - δ) * ((2 * h) ^ 2 * C.size) := by
      calc (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ = (Fintype.card X) ^ h := hsplit.symm
        _ ≤ (2 * h) ^ 2 * (Fintype.card X) ^ (h - δ) * C.size := h13
        _ = (Fintype.card X) ^ (h - δ) * ((2 * h) ^ 2 * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h13' hXp

/-! ### Theorem 20: Non-Skew Depth-`k` Circuits (`[P2-FLOS20-E8]` + Block-Avoidance Repair) -/

/-- Exact `setDist` identity when `A : Finset (Fin d)` (`d = 2 * h`) has size `h`:
`setDist A B + Int.natAbs ((A ∩ B).card - (Aᶜ ∩ B).card) = h`. -/
theorem setDist_add_imbalance_eq {d h : Nat} (hd : d = 2 * h) {A B : Finset (Fin d)}
    (hA : A.card = h) :
    setDist A B + Int.natAbs (((A ∩ B).card : Int) - ((Aᶜ ∩ B).card : Int)) = h := by
  have hpart : (A ∩ B).card + (Aᶜ ∩ B).card = B.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hsd1 := card_symmDiff_add_two_mul_inter A B
  have hsd2 : (symmDiff Aᶜ B).card + (symmDiff A B).card = 2 * h := by
    rw [symmDiff_compl_left, Finset.card_compl, Fintype.card_fin]
    have hle : (symmDiff A B).card ≤ d := by
      calc (symmDiff A B).card ≤ Fintype.card (Fin d) := Finset.card_le_univ _
        _ = d := Fintype.card_fin _
    omega
  rw [hA] at hsd1
  unfold setDist
  omega

/-- Non-skew depth of a `ParseShape`: maximum number of internal nodes with BOTH children non-leaf
along any root-to-leaf path (FLOS '20 §4.1). -/
def nonSkewDepth : ParseShape → Nat
  | .leaf => 0
  | .node l r =>
      max (nonSkewDepth l) (nonSkewDepth r) + (if l ≠ .leaf ∧ r ≠ .leaf then 1 else 0)

/-- Repaired Theorem 20 target subset `A ⊆ Fin (12 * k * p)` (`i = 0 .. 3k - 1`, `[P2-FLOS20-E8]`):
`[0, 3kp) ∪ ⋃_{i=0}^{3k-1} [3(k+i)p + 2p, 3(k+i+1)p)` of exact cardinality `6 * k * p = d / 2`. -/
def thm20Set (k p : Nat) : Finset (Fin (12 * k * p)) :=
  Finset.univ.filter fun i : Fin (12 * k * p) =>
    i.val < 3 * k * p ∨ 2 * p ≤ (i.val - 3 * k * p) % (3 * p)

-- Helper: count of elements in `[a, b)` inside `thm20Set k p` when `3kp ≤ a ≤ b ≤ 12kp` and `b - a ≤ 3p`.
private theorem thm20Set_inter_le_p_of_short {k p a b : Nat} (hp : 1 ≤ p)
    (ha : 3 * k * p ≤ a) (hab : a ≤ b) (_hb : b ≤ 12 * k * p) (hshort : b - a ≤ 3 * p) :
    ((Finset.univ.filter fun i : Fin (12 * k * p) => a ≤ i.val ∧ i.val < b) ∩ thm20Set k p).card ≤ p := by
  let S := (Finset.univ.filter fun i : Fin (12 * k * p) => a ≤ i.val ∧ i.val < b) ∩ thm20Set k p
  let f : Fin (12 * k * p) → Fin p := fun i =>
    ⟨(i.val - 3 * k * p) % (3 * p) - 2 * p, by
      have hlt : (i.val - 3 * k * p) % (3 * p) < 3 * p := Nat.mod_lt _ (by omega)
      omega⟩
  have hinj : Set.InjOn f S := by
    intro x hx y hy hEq
    simp only [S, thm20Set, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    have hxge : 2 * p ≤ (x.val - 3 * k * p) % (3 * p) := hx.2.resolve_left (by omega)
    have hyge : 2 * p ≤ (y.val - 3 * k * p) % (3 * p) := hy.2.resolve_left (by omega)
    have hmod_eq : (x.val - 3 * k * p) % (3 * p) = (y.val - 3 * k * p) % (3 * p) := by
      have hv := congrArg Fin.val hEq; dsimp only [f] at hv; omega
    have hdiff : x.val = y.val := by
      have hqx := Nat.div_add_mod (x.val - 3 * k * p) (3 * p)
      have hqy := Nat.div_add_mod (y.val - 3 * k * p) (3 * p)
      have hq_eq : (x.val - 3 * k * p) / (3 * p) = (y.val - 3 * k * p) / (3 * p) := by
        have hx1 := hx.1.1; have hx2 := hx.1.2; have hy1 := hy.1.1; have hy2 := hy.1.2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : 3 * p * ((x.val - 3 * k * p) / (3 * p) + 1) ≤ 3 * p * ((y.val - 3 * k * p) / (3 * p)) :=
            Nat.mul_le_mul_left _ hlt
          have h2 : 3 * p * ((x.val - 3 * k * p) / (3 * p) + 1) =
              3 * p * ((x.val - 3 * k * p) / (3 * p)) + 3 * p := by ring
          omega
        · have h1 : 3 * p * ((y.val - 3 * k * p) / (3 * p) + 1) ≤ 3 * p * ((x.val - 3 * k * p) / (3 * p)) :=
            Nat.mul_le_mul_left _ hgt
          have h2 : 3 * p * ((y.val - 3 * k * p) / (3 * p) + 1) =
              3 * p * ((y.val - 3 * k * p) / (3 * p)) + 3 * p := by ring
          omega
      rw [hq_eq, hmod_eq] at hqx; omega
    exact Fin.ext hdiff
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin p) := Finset.card_le_univ _
    _ = p := Fintype.card_fin p

-- Helper: exact count on any full `3p`-length block `[a, a + 3p) ⊆ [3kp, 12kp)`.
private theorem thm20Set_inter_block_eq {k p a : Nat} (hp : 1 ≤ p)
    (ha : 3 * k * p ≤ a) (hb : a + 3 * p ≤ 12 * k * p) :
    ((Finset.univ.filter fun i : Fin (12 * k * p) => a ≤ i.val ∧ i.val < a + 3 * p) ∩
      thm20Set k p).card = p := by
  let B := Finset.univ.filter fun i : Fin (12 * k * p) => a ≤ i.val ∧ i.val < a + 3 * p
  let f : Fin (12 * k * p) → Fin p := fun i =>
    ⟨(i.val - 3 * k * p) % (3 * p) - 2 * p, by
      have hlt := Nat.mod_lt (i.val - 3 * k * p) (show 0 < 3 * p by omega); omega⟩
  have hle : (B ∩ thm20Set k p).card ≤ p := thm20Set_inter_le_p_of_short hp ha (by omega) hb (by omega)
  have hge : p ≤ (B ∩ thm20Set k p).card := by
    have hsurj : Finset.univ ⊆ (B ∩ thm20Set k p).image f := by
      intro r _
      let rem := (2 * p + r.val + 3 * p - (a - 3 * k * p) % (3 * p)) % (3 * p)
      have hrem_lt : rem < 3 * p := Nat.mod_lt _ (by omega)
      let x : Fin (12 * k * p) := ⟨a + rem, by omega⟩
      have hxmod : (x.val - 3 * k * p) % (3 * p) = 2 * p + r.val := by
        have h1 : x.val - 3 * k * p = (a - 3 * k * p) + rem := by dsimp only [x]; omega
        rw [h1, Nat.add_mod]
        have h2 : (a - 3 * k * p) % (3 * p) < 3 * p := Nat.mod_lt _ (by omega)
        have h3 : ((a - 3 * k * p) % (3 * p) + rem) % (3 * p) = 2 * p + r.val := by
          dsimp only [rem]
          rw [Nat.add_mod_mod]
          have h4 : (a - 3 * k * p) % (3 * p) + (2 * p + r.val + 3 * p - (a - 3 * k * p) % (3 * p)) =
              (2 * p + r.val) + 3 * p := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simpa [Nat.mod_mod] using h3
      refine Finset.mem_image.mpr ⟨x, ?_, Fin.ext (by dsimp only [f]; rw [hxmod]; omega)⟩
      simp only [B, thm20Set, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨by dsimp only [x]; omega, by dsimp only [x]; omega⟩, Or.inr (by rw [hxmod]; omega)⟩
    calc p = (Finset.univ : Finset (Fin p)).card := (Finset.card_fin p).symm
      _ ≤ ((B ∩ thm20Set k p).image f).card := Finset.card_le_card hsurj
      _ ≤ (B ∩ thm20Set k p).card := Finset.card_image_le
  exact le_antisymm hle hge

/-- Exact cardinality of `thm20Set k p`: `(thm20Set k p).card = 6 * k * p` (`d / 2`). -/
theorem thm20Set_card (k p : Nat) : (thm20Set k p).card = 6 * k * p := by
  by_cases hp0 : p = 0
  · subst hp0; simp [thm20Set]
  have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
  have hsplit : thm20Set k p =
      (Finset.univ.filter fun i : Fin (12 * k * p) => i.val < 3 * k * p) ∪
      Finset.biUnion (Finset.range (3 * k)) fun q =>
        (Finset.univ.filter fun i : Fin (12 * k * p) =>
          3 * k * p + 3 * p * q ≤ i.val ∧ i.val < 3 * k * p + 3 * p * q + 3 * p) ∩
        thm20Set k p := by
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases hlt : i.val < 3 * k * p
      · exact Or.inl hlt
      · refine Or.inr ⟨(i.val - 3 * k * p) / (3 * p), ?_, ⟨?_, ?_⟩, hi⟩
        · have h1 : i.val < 12 * k * p := i.isLt
          have hmul : 3 * p * (3 * k) = 9 * k * p := by ring
          have h12 : 12 * k * p = 3 * k * p + 9 * k * p := by ring
          exact Nat.div_lt_of_lt_mul (by omega)
        · have h1 := Nat.div_mul_le_self (i.val - 3 * k * p) (3 * p)
          rw [Nat.mul_comm ((i.val - 3 * k * p) / (3 * p)) (3 * p)] at h1; omega
        · have h1 := Nat.lt_div_mul_add (a := i.val - 3 * k * p) (b := 3 * p) (by omega)
          rw [Nat.mul_comm ((i.val - 3 * k * p) / (3 * p)) (3 * p)] at h1; omega
    · rintro (hlt | ⟨_, _, _, hi⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩
      · exact hi
  have hdisj1 : Disjoint
      (Finset.univ.filter fun i : Fin (12 * k * p) => i.val < 3 * k * p)
      (Finset.biUnion (Finset.range (3 * k)) fun q =>
        (Finset.univ.filter fun i : Fin (12 * k * p) =>
          3 * k * p + 3 * p * q ≤ i.val ∧ i.val < 3 * k * p + 3 * p * q + 3 * p) ∩
        thm20Set k p) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi2
    obtain ⟨_, _, ⟨hge, _⟩, _⟩ := hi2; omega
  have hdisj2 : (Finset.range (3 * k) : Set Nat).PairwiseDisjoint fun q =>
      (Finset.univ.filter fun i : Fin (12 * k * p) =>
        3 * k * p + 3 * p * q ≤ i.val ∧ i.val < 3 * k * p + 3 * p * q + 3 * p) ∩
      thm20Set k p := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hlt1 : q₁ < q₂ ∨ q₂ < q₁ := lt_or_gt_of_ne hne
    rcases hlt1 with h | h
    · have hmul : 3 * p * (q₁ + 1) ≤ 3 * p * q₂ := Nat.mul_le_mul_left _ h
      have hadd : 3 * p * (q₁ + 1) = 3 * p * q₁ + 3 * p := by ring
      omega
    · have hmul : 3 * p * (q₂ + 1) ≤ 3 * p * q₁ := Nat.mul_le_mul_left _ h
      have hadd : 3 * p * (q₂ + 1) = 3 * p * q₂ + 3 * p := by ring
      omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]
  have hleft : (Finset.univ.filter fun i : Fin (12 * k * p) => i.val < 3 * k * p).card = 3 * k * p := by
    have hle12 : 3 * k * p ≤ 12 * k * p := by nlinarith
    let g : Fin (3 * k * p) → Fin (12 * k * p) := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle12⟩
    have hg : Finset.univ.image g = Finset.univ.filter (fun i : Fin (12 * k * p) => i.val < 3 * k * p) := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g)
      (fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; exact hv)),
      Finset.card_univ, Fintype.card_fin]
  have hright : (∑ q ∈ Finset.range (3 * k),
      ((Finset.univ.filter fun i : Fin (12 * k * p) =>
          3 * k * p + 3 * p * q ≤ i.val ∧ i.val < 3 * k * p + 3 * p * q + 3 * p) ∩
        thm20Set k p).card) = 3 * k * p := by
    have hcongr : ∀ q ∈ Finset.range (3 * k),
        ((Finset.univ.filter fun i : Fin (12 * k * p) =>
            3 * k * p + 3 * p * q ≤ i.val ∧ i.val < 3 * k * p + 3 * p * q + 3 * p) ∩
          thm20Set k p).card = p := by
      intro q hq
      rw [Finset.mem_range] at hq
      have hle : 3 * k * p + 3 * p * q + 3 * p ≤ 12 * k * p := by
        have h1 : 3 * p * (q + 1) ≤ 3 * p * (3 * k) := Nat.mul_le_mul_left _ hq
        have h2 : 3 * p * (3 * k) = 9 * k * p := by ring
        have h3 : 3 * p * (q + 1) = 3 * p * q + 3 * p := by ring
        have h12 : 12 * k * p = 3 * k * p + 9 * k * p := by ring
        omega
      exact thm20Set_inter_block_eq hp (by omega) hle
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hleft, hright]; ring

-- Helper: Fact 2 (mod-`3p` imbalance) for ANY interval `[a, b) ⊆ [3kp, 12kp)` of length `≥ 5p`.
private theorem thm20_fact2_imbalance {k p a b : Nat} (hp : 1 ≤ p)
    (ha : 3 * k * p ≤ a) (hb : b ≤ 12 * k * p) (hlen : 5 * p ≤ b - a) :
    let I := Finset.univ.filter fun i : Fin (12 * k * p) => a ≤ i.val ∧ i.val < b
    p + (I ∩ thm20Set k p).card ≤ (I ∩ (thm20Set k p)ᶜ).card := by
  intro I
  have hcard_I : I.card = b - a := by
    let g : Fin (b - a) → Fin (12 * k * p) := fun j => ⟨a + j.val, by omega⟩
    have hg : Finset.univ.image g = I := by
      ext i; simp only [I, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨h1, h2⟩ => ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hpart : (I ∩ thm20Set k p).card + (I ∩ (thm20Set k p)ᶜ).card = I.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  -- Prove by bounding `2 * (I ∩ A).card + p ≤ b - a`.
  suffices hbound : 2 * (I ∩ thm20Set k p).card + p ≤ b - a by omega
  let q := (b - a) / (3 * p)
  let r := (b - a) % (3 * p)
  have hqr : 3 * p * q + r = b - a := Nat.div_add_mod (b - a) (3 * p)
  have hrlt : r < 3 * p := Nat.mod_lt _ (by omega)
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hsplit : I ∩ thm20Set k p =
      (Finset.biUnion (Finset.range q) fun j =>
        (Finset.univ.filter fun i : Fin (12 * k * p) =>
          a + 3 * p * j ≤ i.val ∧ i.val < a + 3 * p * j + 3 * p) ∩ thm20Set k p) ∪
      ((Finset.univ.filter fun i : Fin (12 * k * p) =>
        a + 3 * p * q ≤ i.val ∧ i.val < b) ∩ thm20Set k p) := by
    ext i; simp only [I, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hi⟩
      by_cases hlt : i.val < a + 3 * p * q
      · refine Or.inl ⟨(i.val - a) / (3 * p), ?_, ⟨?_, ?_⟩, hi⟩
        · exact Nat.div_lt_of_lt_mul (by omega)
        · have h1 := Nat.div_mul_le_self (i.val - a) (3 * p)
          rw [Nat.mul_comm ((i.val - a) / (3 * p)) (3 * p)] at h1; omega
        · have h1 := Nat.lt_div_mul_add (a := i.val - a) (b := 3 * p) (by omega)
          rw [Nat.mul_comm ((i.val - a) / (3 * p)) (3 * p)] at h1; omega
      · exact Or.inr ⟨⟨by omega, h2⟩, hi⟩
    · rintro (⟨j, hj, ⟨h1, h2⟩, hi⟩ | ⟨⟨h1, h2⟩, hi⟩)
      · have hmul : 3 * p * (j + 1) ≤ 3 * p * q := Nat.mul_le_mul_left _ hj
        have hadd : 3 * p * (j + 1) = 3 * p * j + 3 * p := by ring
        exact ⟨⟨by omega, by omega⟩, hi⟩
      · exact ⟨⟨by omega, h2⟩, hi⟩
  let Rem := (Finset.univ.filter fun i : Fin (12 * k * p) =>
    a + 3 * p * q ≤ i.val ∧ i.val < b) ∩ thm20Set k p
  have hRem_le_p : Rem.card ≤ p :=
    thm20Set_inter_le_p_of_short hp (by omega) (by omega) hb (by omega)
  have hRem_le_r : Rem.card ≤ r := by
    let g : Fin r → Fin (12 * k * p) := fun j => ⟨a + 3 * p * q + j.val, by omega⟩
    have hg : Finset.univ.image g =
        Finset.univ.filter (fun i : Fin (12 * k * p) => a + 3 * p * q ≤ i.val ∧ i.val < b) := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨h1, h2⟩ => ⟨⟨i.val - (a + 3 * p * q), by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    calc Rem.card ≤ (Finset.univ.filter fun i : Fin (12 * k * p) =>
            a + 3 * p * q ≤ i.val ∧ i.val < b).card := Finset.card_le_card Finset.inter_subset_left
      _ = (Finset.univ.image g).card := by rw [hg]
      _ = r := by
          rw [Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp only [g] at this; omega)),
            Finset.card_univ, Fintype.card_fin]
  have hA_le : (I ∩ thm20Set k p).card ≤ q * p + Rem.card := by
    rw [hsplit]
    calc _ ≤ (Finset.biUnion (Finset.range q) fun j =>
              (Finset.univ.filter fun i : Fin (12 * k * p) =>
                a + 3 * p * j ≤ i.val ∧ i.val < a + 3 * p * j + 3 * p) ∩ thm20Set k p).card +
            Rem.card := Finset.card_union_le _ _
      _ ≤ (∑ j ∈ Finset.range q,
            ((Finset.univ.filter fun i : Fin (12 * k * p) =>
              a + 3 * p * j ≤ i.val ∧ i.val < a + 3 * p * j + 3 * p) ∩ thm20Set k p).card) + Rem.card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _j ∈ Finset.range q, p) + Rem.card := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun j hj => ?_) _
          rw [Finset.mem_range] at hj
          have hmul : 3 * p * (j + 1) ≤ 3 * p * q := Nat.mul_le_mul_left _ hj
          have hadd : 3 * p * (j + 1) = 3 * p * j + 3 * p := by ring
          exact thm20Set_inter_le_p_of_short hp (by omega) (by omega) (by omega) (by omega)
      _ = q * p + Rem.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  by_cases hq3 : 3 ≤ q
  · have : 2 * (q * p + p) + p ≤ 3 * p * q := by nlinarith
    omega
  · by_cases hq2 : q = 2
    · rw [hq2] at hA_le hqr; omega
    · have hqeq : q = 1 := by omega
      rw [hqeq] at hA_le hqr; omega

-- Helper: imbalance for any interval starting right at `3kp` of length `≥ p`.
private theorem thm20_start_imbalance {k p b : Nat} (hp : 1 ≤ p)
    (hb : b ≤ 12 * k * p) (hlen : p ≤ b - 3 * k * p) :
    let I := Finset.univ.filter fun i : Fin (12 * k * p) => 3 * k * p ≤ i.val ∧ i.val < b
    p + (I ∩ thm20Set k p).card ≤ (I ∩ (thm20Set k p)ᶜ).card := by
  intro I
  by_cases h5 : 5 * p ≤ b - 3 * k * p
  · exact thm20_fact2_imbalance hp (le_refl _) hb h5
  have hcard_I : I.card = b - 3 * k * p := by
    let g : Fin (b - 3 * k * p) → Fin (12 * k * p) := fun j => ⟨3 * k * p + j.val, by omega⟩
    have hg : Finset.univ.image g = I := by
      ext i; simp only [I, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
        fun ⟨h1, h2⟩ => ⟨⟨i.val - 3 * k * p, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
    rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hpart : (I ∩ thm20Set k p).card + (I ∩ (thm20Set k p)ᶜ).card = I.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  suffices hbound : 2 * (I ∩ thm20Set k p).card + p ≤ b - 3 * k * p by omega
  by_cases h2p : b - 3 * k * p ≤ 2 * p
  · have hzero : (I ∩ thm20Set k p).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [I, thm20Set, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hge := hi.2.resolve_left (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at hge; omega
    omega
  · by_cases h3p : b - 3 * k * p ≤ 3 * p
    · have hle : (I ∩ thm20Set k p).card ≤ b - 3 * k * p - 2 * p := by
        let J := Finset.univ.filter fun i : Fin (12 * k * p) => 3 * k * p + 2 * p ≤ i.val ∧ i.val < b
        have hsub : I ∩ thm20Set k p ⊆ J := by
          intro i hi
          simp only [I, J, thm20Set, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and] at hi ⊢
          have hge := hi.2.resolve_left (by omega)
          rw [Nat.mod_eq_of_lt (by omega)] at hge; exact ⟨by omega, hi.1.2⟩
        have hcardJ : J.card = b - 3 * k * p - 2 * p := by
          let g : Fin (b - 3 * k * p - 2 * p) → Fin (12 * k * p) :=
            fun j => ⟨3 * k * p + 2 * p + j.val, by omega⟩
          have hg : Finset.univ.image g = J := by
            ext i; simp only [J, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
              fun ⟨h1, h2⟩ => ⟨⟨i.val - (3 * k * p + 2 * p), by omega⟩,
                Fin.ext (by dsimp only [g]; omega)⟩⟩
          rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp only [g] at this; omega)),
            Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_card hsub).trans hcardJ.le
      omega
    · -- `3p < b - 3kp < 5p`: every element in `[3kp + 3p, b)` lies in `Aᶜ`, so `I ∩ A ⊆ [3kp, 3kp+3p) ∩ A`.
      have hsub : I ∩ thm20Set k p ⊆
          (Finset.univ.filter fun i : Fin (12 * k * p) =>
            3 * k * p ≤ i.val ∧ i.val < 3 * k * p + 3 * p) ∩ thm20Set k p := by
        intro i hi
        simp only [I, thm20Set, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        refine ⟨⟨hi.1.1, ?_⟩, hi.2⟩
        by_contra hge3
        have hge := hi.2.resolve_left (by omega)
        have hmod : (i.val - 3 * k * p) % (3 * p) = i.val - 3 * k * p - 3 * p := by
          have hsplit' : i.val - 3 * k * p = (i.val - 3 * k * p - 3 * p) + 3 * p := by omega
          calc (i.val - 3 * k * p) % (3 * p)
              = ((i.val - 3 * k * p - 3 * p) + 3 * p) % (3 * p) := congrArg (· % (3 * p)) hsplit'
            _ = (i.val - 3 * k * p - 3 * p) % (3 * p) := Nat.add_mod_right _ _
            _ = i.val - 3 * k * p - 3 * p := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hge; omega
      have hle := (Finset.card_le_card hsub).trans
        (thm20Set_inter_le_p_of_short hp (le_refl _) (by omega) (by omega) (by omega))
      omega

-- Helper: root-to-target path data recording the decreasing interval chain and non-skew right siblings.
private def pathTrace (s : ParseShape) (off target : Nat) :
    List (Nat × Nat) × List (Nat × Nat) × Option (Nat × Nat) :=
  match s with
  | .leaf => ([(off, off + 1)], [], none)
  | .node l r =>
      if target < off + l.deg then
        let (ps, ns, sk) := pathTrace l off target
        if l = .leaf then
          ((off, off + l.deg + r.deg) :: ps, ns, if r = .leaf then none else some (off + l.deg, off + l.deg + r.deg))
        else
          ((off, off + l.deg + r.deg) :: ps,
           (if r = .leaf then ns else (off + l.deg, off + l.deg + r.deg) :: ns),
           sk)
      else
        let (ps, ns, sk) := pathTrace r (off + l.deg) target
        ((off, off + l.deg + r.deg) :: ps, ns, sk)

-- Helper predicate for `pathTrace_spec` (prevents dependent-index motive errors under `rw`).
private def PathTraceOK (s : ParseShape) (off target : Nat)
    (tr : List (Nat × Nat) × List (Nat × Nat) × Option (Nat × Nat)) : Prop :=
  (∀ iv ∈ tr.1, iv ∈ shapeIntervalsAt s off) ∧
  (tr.1.head? = some (off, off + s.deg) ∧ tr.1.getLast? = some (target, target + 1)) ∧
  (∀ iv ∈ tr.2.1, iv ∈ shapeIntervalsAt s off ∧ target < iv.1 ∧ iv.1 < iv.2) ∧
  tr.2.1.length ≤ nonSkewDepth s ∧
  (∀ iv, tr.2.2 = some iv → iv ∈ shapeIntervalsAt s off ∧ iv.1 = target + 1 ∧ iv.1 < iv.2) ∧
  (∀ j (hj : j + 1 < tr.1.length),
    let p₁ := tr.1[j]'(by omega)
    let p₂ := tr.1[j + 1]'hj
    p₁.1 ≤ p₂.1 ∧ p₂.1 ≤ target ∧ target < p₂.2 ∧ p₂.2 ≤ p₁.2 ∧
    ((p₁.2 = p₂.2) ∨
     (p₁.1 = p₂.1 ∧ p₂.2 + 1 = p₁.2) ∨
     (p₁.1 = p₂.1 ∧ (p₂.2, p₁.2) ∈ tr.2.1) ∨
     (p₁.1 = p₂.1 ∧ tr.2.2 = some (p₂.2, p₁.2))))

-- Helper: specification of `pathTrace` on the root-to-target walk.
private theorem pathTrace_spec :
    ∀ (s : ParseShape) (off target : Nat), off ≤ target → target < off + s.deg →
      PathTraceOK s off target (pathTrace s off target)
  | .leaf, off, target, h1, h2 => by
      simp only [ParseShape.deg] at h2
      obtain rfl : target = off := by omega
      unfold PathTraceOK
      refine ⟨fun iv hiv => by simpa [pathTrace, shapeIntervalsAt] using hiv,
        ⟨by simp [pathTrace, ParseShape.deg], by simp [pathTrace]⟩,
        fun _ h => by simp [pathTrace] at h,
        by simp [pathTrace, nonSkewDepth],
        fun _ h => by simp [pathTrace] at h,
        fun j hj => by simp [pathTrace] at hj⟩
  | .node l r, off, target, h1, h2 => by
      simp only [ParseShape.deg] at h2
      have hroot_in : (off, off + l.deg + r.deg) ∈ shapeIntervalsAt (.node l r) off := by
        simp [shapeIntervalsAt]
      have hsubL : ∀ iv ∈ shapeIntervalsAt l off, iv ∈ shapeIntervalsAt (.node l r) off := fun iv h => by
        simp [shapeIntervalsAt, h]
      have hsubR : ∀ iv ∈ shapeIntervalsAt r (off + l.deg), iv ∈ shapeIntervalsAt (.node l r) off :=
        fun iv h => by simp [shapeIntervalsAt, h]
      have hR_in : (off + l.deg, off + l.deg + r.deg) ∈ shapeIntervalsAt (.node l r) off :=
        hsubR _ (shapeIntervalsAt_root r (off + l.deg))
      by_cases hlt : target < off + l.deg
      · have ih := pathTrace_spec l off target h1 hlt
        obtain ⟨h1L, ⟨hheadL, hlastL⟩, h3L, h4L, h5L, h6L⟩ := ih
        have hneL : (pathTrace l off target).1 ≠ [] := by intro he; rw [he] at hheadL; simp at hheadL
        by_cases hlLeaf : l = .leaf
        · subst hlLeaf
          obtain rfl : off = target := by simp [ParseShape.deg] at hlt; omega
          have htr : pathTrace (.node .leaf r) off off =
              ([(off, off + 1 + r.deg), (off, off + 1)], [],
               if r = .leaf then none else some (off + 1, off + 1 + r.deg)) := by
            simp [pathTrace, ParseShape.deg]
          rw [htr]; unfold PathTraceOK; dsimp only
          refine ⟨fun iv hiv => ?_, ⟨by simp [ParseShape.deg, Nat.add_assoc], rfl⟩,
            fun _ h => by simp at h, Nat.zero_le _,
            fun iv hiv => ?_, fun j hj => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
            rcases hiv with rfl | rfl
            · simpa [ParseShape.deg] using hroot_in
            · exact hsubL _ (by simp [shapeIntervalsAt])
          · by_cases hrLeaf : r = .leaf
            · simp [hrLeaf] at hiv
            · simp only [hrLeaf, ↓reduceIte, Option.some.injEq] at hiv; subst hiv
              exact ⟨by simpa [ParseShape.deg] using hR_in, rfl, by have := r.one_le_deg; omega⟩
          · simp only [List.length_cons, List.length_nil] at hj
            have hj0 : j = 0 := by omega
            subst hj0; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hr1 := r.one_le_deg
            refine ⟨le_refl _, le_refl _, by omega, by omega, ?_⟩
            by_cases hrLeaf : r = .leaf
            · subst hrLeaf; right; left; simp [ParseShape.deg]
            · right; right; right; exact ⟨rfl, by simp [hrLeaf]⟩
        · have htr : pathTrace (.node l r) off target =
              ((off, off + l.deg + r.deg) :: (pathTrace l off target).1,
               (if r = .leaf then (pathTrace l off target).2.1
                else (off + l.deg, off + l.deg + r.deg) :: (pathTrace l off target).2.1),
               (pathTrace l off target).2.2) := by
            simp [pathTrace, hlt, hlLeaf]
          rw [htr]; unfold PathTraceOK; dsimp only
          refine ⟨fun iv hiv => ?_, ⟨by simp [ParseShape.deg, Nat.add_assoc], ?_⟩,
            fun iv hiv => ?_, ?_, fun iv hiv => ?_, fun j hj => ?_⟩
          · rcases List.mem_cons.mp hiv with rfl | hmem
            · exact hroot_in
            · exact hsubL _ (h1L _ hmem)
          · rw [List.getLast?_cons_of_ne_nil hneL]; exact hlastL
          · split_ifs at hiv with hrLeaf
            · have ⟨ha, hb, hc⟩ := h3L iv hiv; exact ⟨hsubL _ ha, hb, hc⟩
            · rcases List.mem_cons.mp hiv with rfl | hmem
              · exact ⟨hR_in, hlt, by have := r.one_le_deg; omega⟩
              · have ⟨ha, hb, hc⟩ := h3L iv hmem; exact ⟨hsubL _ ha, hb, hc⟩
          · simp only [nonSkewDepth]
            by_cases hrLeaf : r = .leaf
            · simp only [hrLeaf, ↓reduceIte, ne_eq, not_true_eq_false, and_false, Nat.add_zero]
              exact h4L.trans (le_max_left _ _)
            · simp only [hrLeaf, hlLeaf, ↓reduceIte, ne_eq, not_false_eq_true, and_self, List.length_cons]
              have := le_max_left (nonSkewDepth l) (nonSkewDepth r); omega
          · have ⟨ha, hb, hc⟩ := h5L iv hiv; exact ⟨hsubL _ ha, hb, hc⟩
          · cases j with
            | zero =>
                dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
                have hhd : (pathTrace l off target).1[0]'(List.length_pos_of_ne_nil hneL) =
                    (off, off + l.deg) := by
                  have := List.head?_eq_getElem? (l := (pathTrace l off target).1)
                  rw [hheadL, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hneL)] at this
                  exact (Option.some.inj this).symm
                rw [hhd]; have hr1 := r.one_le_deg
                refine ⟨le_refl _, h1, hlt, by omega, ?_⟩
                by_cases hrLeaf : r = .leaf
                · subst hrLeaf; right; left; exact ⟨rfl, by simp [ParseShape.deg]⟩
                · right; right; left; exact ⟨rfl, by simp [hrLeaf]⟩
            | succ j' =>
                simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
                dsimp only [List.getElem_cons_succ]
                have hstep := h6L j' hj
                refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, ?_⟩
                rcases hstep.2.2.2.2 with h | h | ⟨ha, hmem⟩ | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · right; right; left; refine ⟨ha, ?_⟩; split_ifs <;> simp [hmem]
                · exact Or.inr (Or.inr (Or.inr h))
      · have ih := pathTrace_spec r (off + l.deg) target (by omega) (by omega)
        obtain ⟨h1R, ⟨hheadR, hlastR⟩, h3R, h4R, h5R, h6R⟩ := ih
        have hneR : (pathTrace r (off + l.deg) target).1 ≠ [] := by
          intro he; rw [he] at hheadR; simp at hheadR
        have htr : pathTrace (.node l r) off target =
            ((off, off + l.deg + r.deg) :: (pathTrace r (off + l.deg) target).1,
             (pathTrace r (off + l.deg) target).2.1,
             (pathTrace r (off + l.deg) target).2.2) := by
          simp [pathTrace, hlt]
        rw [htr]; unfold PathTraceOK; dsimp only
        refine ⟨fun iv hiv => ?_, ⟨by simp [ParseShape.deg, Nat.add_assoc], ?_⟩,
          fun iv hiv => ?_, ?_, fun iv hiv => ?_, fun j hj => ?_⟩
        · rcases List.mem_cons.mp hiv with rfl | hmem
          · exact hroot_in
          · exact hsubR _ (h1R _ hmem)
        · rw [List.getLast?_cons_of_ne_nil hneR]; exact hlastR
        · have ⟨ha, hb, hc⟩ := h3R iv hiv; exact ⟨hsubR _ ha, hb, hc⟩
        · simp only [nonSkewDepth]
          exact h4R.trans (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
        · have ⟨ha, hb, hc⟩ := h5R iv hiv; exact ⟨hsubR _ ha, hb, hc⟩
        · cases j with
          | zero =>
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hhd : (pathTrace r (off + l.deg) target).1[0]'(List.length_pos_of_ne_nil hneR) =
                  (off + l.deg, off + l.deg + r.deg) := by
                have := List.head?_eq_getElem? (l := (pathTrace r (off + l.deg) target).1)
                rw [hheadR, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hneR)] at this
                exact (Option.some.inj this).symm
              rw [hhd]
              exact ⟨by omega, by omega, by omega, le_refl _, Or.inl rfl⟩
          | succ j' =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
              dsimp only [List.getElem_cons_succ]
              exact h6R j' hj

/-- **Theorem 20 Combinatorial Core (Repaired `[P2-FLOS20-E8]` + Block-Avoidance):**
Every shape `s` of degree `d = 12 * k * p` (`k, p ≥ 1`) with `nonSkewDepth s ≤ k` spans an
interval `I` at distance `setDist (thm20Set k p) I.toFinset ≤ 6 * k * p - p / 3`
(in fact `≤ 6 * k * p - (p + 1) / 2`). -/
theorem thm20_nonskew_depth_shapeDist_le {k p : Nat} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (s : ParseShapeDeg (12 * k * p)) (hns : nonSkewDepth s.1 ≤ k) :
    shapeDist (thm20Set k p) s ≤ 6 * k * p - p / 3 := by
  classical
  have hd : 1 ≤ 12 * k * p := by nlinarith
  by_contra hgt
  push Not at hgt
  -- Every interval `I ∈ shapeIntervals s` has imbalance `< (p + 1) / 2 ≤ p`.
  have himb_lt : ∀ a b, (a, b) ∈ shapeIntervalsAt s.1 0 → a < b → b ≤ 12 * k * p →
      let I := Finset.univ.filter fun i : Fin (12 * k * p) => a ≤ i.val ∧ i.val < b
      Int.natAbs (((I ∩ thm20Set k p).card : Int) - ((I ∩ (thm20Set k p)ᶜ).card : Int)) < (p + 1) / 2 := by
    intro a b hab hlt hle I
    let Iv : Interval (12 * k * p) := ⟨(a, b), hlt, hle⟩
    have hIvin : Iv ∈ shapeIntervals s := by
      simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
    have hgtI : 6 * k * p - p / 3 < setDist (thm20Set k p) Iv.toFinset := by
      by_contra hleI; push Not at hleI
      exact (not_le_of_gt hgt) ((shapeDist_le_iff hd (thm20Set k p) s _).mpr ⟨Iv, hIvin, hleI⟩)
    have hIeq : Iv.toFinset = I := by
      ext x; simp only [I, mem_interval_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have heq := setDist_add_imbalance_eq (d := 12 * k * p) (h := 6 * k * p) (by ring)
      (A := thm20Set k p) (B := Iv.toFinset) (thm20Set_card k p)
    rw [hIeq] at hgtI
    rw [hIeq, Finset.inter_comm (thm20Set k p) I, Finset.inter_comm (thm20Set k p)ᶜ I] at heq
    have hp3 : p / 3 ≤ 6 * k * p := by nlinarith [Nat.div_le_self p 3]
    have hdiv : p / 3 ≤ (p + 1) / 2 := by omega
    omega
  have hlt_tgt : 3 * k * p - 1 < 0 + s.1.deg := by
    rw [s.2]
    have h1 : 1 ≤ 3 * k * p := by nlinarith
    have h2 : 3 * k * p ≤ 12 * k * p := by nlinarith
    omega
  have htr := pathTrace_spec s.1 0 (3 * k * p - 1) (Nat.zero_le _) hlt_tgt
  have hmain : ∀ (ps ns : List (Nat × Nat)) (sk : Option (Nat × Nat)),
      (∀ iv ∈ ps, iv ∈ shapeIntervalsAt s.1 0) →
      (ps.head? = some (0, 0 + s.1.deg) ∧ ps.getLast? = some (3 * k * p - 1, 3 * k * p - 1 + 1)) →
      (∀ iv ∈ ns, iv ∈ shapeIntervalsAt s.1 0 ∧ 3 * k * p - 1 < iv.1 ∧ iv.1 < iv.2) →
      ns.length ≤ nonSkewDepth s.1 →
      (∀ iv, sk = some iv → iv ∈ shapeIntervalsAt s.1 0 ∧ iv.1 = 3 * k * p - 1 + 1 ∧ iv.1 < iv.2) →
      (∀ j (hj : j + 1 < ps.length),
        let p₁ := ps[j]'(by omega)
        let p₂ := ps[j + 1]'hj
        p₁.1 ≤ p₂.1 ∧ p₂.1 ≤ 3 * k * p - 1 ∧ 3 * k * p - 1 < p₂.2 ∧ p₂.2 ≤ p₁.2 ∧
        ((p₁.2 = p₂.2) ∨
         (p₁.1 = p₂.1 ∧ p₂.2 + 1 = p₁.2) ∨
         (p₁.1 = p₂.1 ∧ (p₂.2, p₁.2) ∈ ns) ∨
         (p₁.1 = p₂.1 ∧ sk = some (p₂.2, p₁.2)))) → False := by
    intro ps ns sk h1 ⟨hhead, hlast⟩ h3 h4 h5 h6
    have hbound_iv : ∀ iv, iv ∈ shapeIntervalsAt s.1 0 → iv.2 ≤ 12 * k * p := fun iv hiv => by
      obtain ⟨r, s₀, hplug, _, hb⟩ := mem_shapeIntervalsAt_iff.mp hiv
      have := r.plug_deg s₀; rw [hplug, s.2] at this; omega
    have hns_short : ∀ iv ∈ ns, iv.2 - iv.1 < 5 * p := by
      intro iv hiv
      have ⟨hin, hgtT, hlt⟩ := h3 iv hiv
      have hle := hbound_iv iv hin
      by_contra hge; push Not at hge
      have hf2 := thm20_fact2_imbalance hp (by omega) hle hge
      have hi := himb_lt iv.1 iv.2 hin hlt hle
      omega
    have hsk_short : ∀ iv, sk = some iv → iv.1 = 3 * k * p ∧ iv.2 - iv.1 < p := by
      intro iv hiv
      have ⟨hin, hst, hlt⟩ := h5 iv hiv
      have hst' : iv.1 = 3 * k * p := by
        have h3pos : 1 ≤ 3 * k * p := by nlinarith
        omega
      refine ⟨hst', ?_⟩
      have hle := hbound_iv iv hin
      by_contra hge; push Not at hge
      have hsi := thm20_start_imbalance hp hle (by omega)
      have hi := himb_lt iv.1 iv.2 hin hlt hle
      rw [hst'] at hi; omega
    let touches (iv : Nat × Nat) : Finset (Fin (3 * k)) :=
      Finset.univ.filter fun i : Fin (3 * k) =>
        iv.1 < 3 * (k + i.val + 1) * p ∧ 3 * (k + i.val) * p + 2 * p < iv.2
    have htouch_le2 : ∀ iv ∈ ns, (touches iv).card ≤ 2 := by
      intro iv hiv
      have hsh := hns_short iv hiv
      by_cases hne : (touches iv).Nonempty
      · let m := (touches iv).min' hne
        have hm : m ∈ touches iv := Finset.min'_mem _ hne
        have hm_le : ∀ i ∈ touches iv, m.val ≤ i.val := fun i hi => Finset.min'_le _ i hi
        have hsub : touches iv ⊆ Finset.univ.filter fun i : Fin (3 * k) => i.val = m.val ∨ i.val = m.val + 1 := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := (Finset.mem_filter.mp hm).2
          have h2 := (Finset.mem_filter.mp hi).2
          have hle := hm_le i hi
          by_contra hnot
          have hge2 : m.val + 2 ≤ i.val := by omega
          have hmul : 3 * (k + m.val + 2) * p ≤ 3 * (k + i.val) * p :=
            Nat.mul_le_mul_right p (Nat.mul_le_mul_left 3 (by omega))
          have hmul2 : 3 * (k + m.val + 2) * p = 3 * (k + m.val + 1) * p + 3 * p := by ring
          omega
        calc (touches iv).card
            ≤ (Finset.univ.filter fun i : Fin (3 * k) => i.val = m.val ∨ i.val = m.val + 1).card :=
              Finset.card_le_card hsub
          _ ≤ ({m.val, m.val + 1} : Finset Nat).card := by
              let f : Fin (3 * k) → Nat := Fin.val
              rw [← Finset.card_image_of_injective
                (Finset.univ.filter fun i : Fin (3 * k) => i.val = m.val ∨ i.val = m.val + 1)
                (f := f) (fun _ _ h => Fin.ext h)]
              exact Finset.card_le_card fun x hx => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp [f, hi]
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le 2
    let allTouched : Finset (Fin (3 * k)) := ns.toFinset.biUnion touches
    have hall_lt : allTouched.card < 3 * k := by
      calc allTouched.card ≤ ∑ iv ∈ ns.toFinset, (touches iv).card := Finset.card_biUnion_le
        _ ≤ ∑ _iv ∈ ns.toFinset, 2 := Finset.sum_le_sum fun iv hiv =>
            htouch_le2 iv (List.mem_toFinset.mp hiv)
        _ = ns.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ns.length * 2 := Nat.mul_le_mul_right 2 (List.toFinset_card_le ns)
        _ ≤ k * 2 := Nat.mul_le_mul_right 2 (h4.trans hns)
        _ < 3 * k := by omega
    have hex_untouched : ∃ i₀ : Fin (3 * k), i₀ ∉ allTouched := by
      by_contra hall; push Not at hall
      have huniv : Finset.univ ⊆ allTouched := fun i _ => hall i
      have hcard := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at hcard; omega
    obtain ⟨i₀, hi₀⟩ := hex_untouched
    let L₀ := 3 * (k + i₀.val) * p + 2 * p
    let R₀ := 3 * (k + i₀.val + 1) * p
    have hLR : L₀ + p = R₀ := by dsimp only [L₀, R₀]; ring
    have hR_le : R₀ ≤ 12 * k * p := by
      have h1 : k + i₀.val + 1 ≤ 4 * k := by have := i₀.isLt; omega
      calc R₀ = 3 * (k + i₀.val + 1) * p := rfl
        _ ≤ 3 * (4 * k) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 3 h1)
        _ = 12 * k * p := by ring
    have hL_ge : 3 * k * p + 2 * p ≤ L₀ := by
      have : 3 * k * p ≤ 3 * (k + i₀.val) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 3 (by omega))
      dsimp only [L₀]; omega
    have hns_disj : ∀ iv ∈ ns, ¬ (iv.1 < R₀ ∧ L₀ < iv.2) := by
      intro iv hiv htouch
      apply hi₀
      exact Finset.mem_biUnion.mpr ⟨iv, List.mem_toFinset.mpr hiv,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch⟩⟩
    have hsk_disj : ∀ iv, sk = some iv → ¬ (iv.1 < R₀ ∧ L₀ < iv.2) := by
      intro iv hiv htouch
      have ⟨hst, hsh⟩ := hsk_short iv hiv; omega
    have hps_ne : ps ≠ [] := by intro he; rw [he] at hhead; simp at hhead
    have hps0 : ps[0]'(List.length_pos_of_ne_nil hps_ne) = (0, 12 * k * p) := by
      have := List.head?_eq_getElem? (l := ps)
      rw [hhead, s.2, Nat.zero_add, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hps_ne)] at this
      exact (Option.some.inj this).symm
    have hpsL : ps[ps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hps_ne) Nat.one_pos) =
        (3 * k * p - 1, 3 * k * p) := by
      have := List.getLast?_eq_getElem? (l := ps)
      rw [hlast, List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hps_ne) Nat.one_pos)] at this
      have h1 : 1 ≤ 3 * k * p := by nlinarith
      have h2 : (3 * k * p - 1) + 1 = 3 * k * p := by omega
      rw [h2] at this; exact (Option.some.inj this).symm
    have hmono : ∀ a b (ha : a < ps.length) (hb : b < ps.length), a ≤ b →
        (ps[a]'ha).1 ≤ (ps[b]'hb).1 ∧ (ps[b]'hb).2 ≤ (ps[a]'ha).2 := by
      intro a b ha hb hab
      induction b with
      | zero => cases a with | zero => exact ⟨le_refl _, le_refl _⟩ | succ _ => omega
      | succ b' ih =>
          by_cases heq : a = b' + 1
          · subst heq; exact ⟨le_refl _, le_refl _⟩
          · have h1 := ih (by omega) (by omega)
            have h2 := h6 b' hb
            exact ⟨h1.1.trans h2.1, h2.2.2.2.1.trans h1.2⟩
    have hhit_R : ∃ u : Fin ps.length, (ps[u.val]'u.isLt).2 = R₀ := by
      let S := Finset.univ.filter fun j : Fin ps.length => R₀ ≤ (ps[j.val]'j.isLt).2
      have h0S : (⟨0, List.length_pos_of_ne_nil hps_ne⟩ : Fin ps.length) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hps0]; exact hR_le
      let u := S.max' ⟨_, h0S⟩
      have huS : u ∈ S := Finset.max'_mem S _
      have huR : R₀ ≤ (ps[u.val]'u.isLt).2 := (Finset.mem_filter.mp huS).2
      have hult : u.val + 1 < ps.length := by
        by_contra hge
        have heq : u.val = ps.length - 1 := by omega
        have hlast2 : (ps[u.val]'u.isLt).2 = 3 * k * p := by
          have := congrArg Prod.snd hpsL; simpa [heq] using this
        omega
      have hnext_lt : (ps[u.val + 1]'hult).2 < R₀ := by
        by_contra hge; push Not at hge
        have hmem : (⟨u.val + 1, hult⟩ : Fin ps.length) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have := Finset.le_max' S _ hmem
        exact Nat.not_lt.mpr this (Nat.lt_succ_self u.val)
      have hst := h6 u.val hult
      rcases hst.2.2.2.2 with h | ⟨_, h1⟩ | ⟨_, hmem⟩ | ⟨_, hsk⟩
      · omega
      · exact ⟨u, by omega⟩
      · exfalso; exact hns_disj _ hmem ⟨hnext_lt, by omega⟩
      · exfalso; exact hsk_disj _ hsk ⟨hnext_lt, by omega⟩
    obtain ⟨u, hu⟩ := hhit_R
    have hhit_L : ∃ v : Fin ps.length, u.val ≤ v.val ∧ (ps[v.val]'v.isLt).2 = L₀ := by
      let S := Finset.univ.filter fun j : Fin ps.length => u.val ≤ j.val ∧ L₀ < (ps[j.val]'j.isLt).2
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, by omega⟩
      let w := S.max' ⟨u, huS⟩
      have hwS : w ∈ S := Finset.max'_mem S _
      have ⟨huw, hwL⟩ := (Finset.mem_filter.mp hwS).2
      have hwlt : w.val + 1 < ps.length := by
        by_contra hge
        have heq : w.val = ps.length - 1 := by omega
        have hlast2 : (ps[w.val]'w.isLt).2 = 3 * k * p := by
          have := congrArg Prod.snd hpsL; simpa [heq] using this
        omega
      have hnext_le : (ps[w.val + 1]'hwlt).2 ≤ L₀ := by
        by_contra hgt'; push Not at hgt'
        have hmem : (⟨w.val + 1, hwlt⟩ : Fin ps.length) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hgt'⟩
        have := Finset.le_max' S _ hmem
        exact Nat.not_lt.mpr this (Nat.lt_succ_self w.val)
      have hw_le_R : (ps[w.val]'w.isLt).2 ≤ R₀ := by
        rw [← hu]; exact (hmono u.val w.val u.isLt w.isLt huw).2
      have hst := h6 w.val hwlt
      rcases hst.2.2.2.2 with h | ⟨_, h1⟩ | ⟨_, hmem⟩ | ⟨_, hsk⟩
      · omega
      · exact ⟨⟨w.val + 1, hwlt⟩, by dsimp only; omega, by dsimp only; omega⟩
      · exfalso; exact hns_disj _ hmem ⟨by omega, hwL⟩
      · exfalso; exact hsk_disj _ hsk ⟨by omega, hwL⟩
    obtain ⟨v, huv, hv⟩ := hhit_L
    have hsub_end := hmono u.val v.val u.isLt v.isLt huv
    have hv_le_last := hmono v.val (ps.length - 1) v.isLt
      (Nat.sub_lt (List.length_pos_of_ne_nil hps_ne) Nat.one_pos) (by omega)
    have hav_le : (ps[v.val]'v.isLt).1 ≤ 3 * k * p - 1 := by
      have := hv_le_last.1; rw [hpsL] at this; exact this
    let Iu := Finset.univ.filter fun i : Fin (12 * k * p) =>
      (ps[u.val]'u.isLt).1 ≤ i.val ∧ i.val < (ps[u.val]'u.isLt).2
    let Iv := Finset.univ.filter fun i : Fin (12 * k * p) =>
      (ps[v.val]'v.isLt).1 ≤ i.val ∧ i.val < (ps[v.val]'v.isLt).2
    let Bi0 := Finset.univ.filter fun i : Fin (12 * k * p) => L₀ ≤ i.val ∧ i.val < R₀
    have hIv_sub_Iu : Iv ⊆ Iu := by
      intro i hi; simp only [Iu, Iv, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hdiff_sub_A : Iu \ Iv ⊆ thm20Set k p := by
      intro i hi
      simp only [Iu, Iv, thm20Set, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢
      by_cases hlt : i.val < 3 * k * p
      · exact Or.inl hlt
      · right
        have hgeL : L₀ ≤ i.val := by rw [hv] at hi; omega
        have hltR : i.val < R₀ := by rw [hu] at hi; exact hi.1.2
        have hmod : (i.val - 3 * k * p) % (3 * p) = i.val - 3 * (k + i₀.val) * p := by
          have hmul_eq : 3 * (k + i₀.val) * p = 3 * k * p + 3 * p * i₀.val := by ring
          have h1 : i.val - 3 * k * p = (i.val - 3 * (k + i₀.val) * p) + 3 * p * i₀.val := by
            dsimp only [L₀, R₀] at hgeL hltR; omega
          have hlt3p : i.val - 3 * (k + i₀.val) * p < 3 * p := by
            have hR : R₀ = 3 * (k + i₀.val) * p + 3 * p := by dsimp only [R₀]; ring
            omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3p]
        rw [hmod]; dsimp only [L₀] at hgeL; omega
    have hBi0_sub : Bi0 ⊆ Iu \ Iv := by
      intro i hi
      simp only [Bi0, Iu, Iv, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢
      rw [hu, hv]; omega
    have hBi0_card : Bi0.card = p := by
      let g : Fin p → Fin (12 * k * p) := fun j => ⟨L₀ + j.val, by omega⟩
      have hg : Finset.univ.image g = Bi0 := by
        ext i; simp only [Bi0, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; omega,
          fun ⟨h1, h2⟩ => ⟨⟨i.val - L₀, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
      rw [← hg, Finset.card_image_of_injective Finset.univ (f := g) (fun _ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only [g] at this; omega)), Finset.card_univ, Fintype.card_fin]
    have hAc_eq : Iu ∩ (thm20Set k p)ᶜ = Iv ∩ (thm20Set k p)ᶜ := by
      ext i; simp only [Finset.mem_inter, Finset.mem_compl]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by
          by_contra hnv
          exact h2 (hdiff_sub_A (Finset.mem_sdiff.mpr ⟨h1, hnv⟩)), h2⟩,
        fun ⟨h1, h2⟩ => ⟨hIv_sub_Iu h1, h2⟩⟩
    have hA_diff : p + (Iv ∩ thm20Set k p).card ≤ (Iu ∩ thm20Set k p).card := by
      have hdisj : Disjoint Bi0 (Iv ∩ thm20Set k p) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp (hBi0_sub h1)).2 (Finset.mem_inter.mp h2).1
      have hsub : Bi0 ∪ (Iv ∩ thm20Set k p) ⊆ Iu ∩ thm20Set k p := by
        intro i hi; rcases Finset.mem_union.mp hi with h1 | h2
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hBi0_sub h1)).1,
            hdiff_sub_A (hBi0_sub h1)⟩
        · exact Finset.mem_inter.mpr ⟨hIv_sub_Iu (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h2).2⟩
      calc p + (Iv ∩ thm20Set k p).card = Bi0.card + (Iv ∩ thm20Set k p).card := by rw [hBi0_card]
        _ = (Bi0 ∪ (Iv ∩ thm20Set k p)).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Iu ∩ thm20Set k p).card := Finset.card_le_card hsub
    have hu_in := h1 _ (List.getElem_mem u.isLt)
    have hv_in := h1 _ (List.getElem_mem v.isLt)
    have himb_u := himb_lt (ps[u.val]'u.isLt).1 (ps[u.val]'u.isLt).2 hu_in
      (by rw [hu]; omega) (hbound_iv _ hu_in)
    have himb_v := himb_lt (ps[v.val]'v.isLt).1 (ps[v.val]'v.isLt).2 hv_in
      (by rw [hv]; omega) (hbound_iv _ hv_in)
    change Int.natAbs (((Iu ∩ thm20Set k p).card : Int) - ((Iu ∩ (thm20Set k p)ᶜ).card : Int)) <
      (p + 1) / 2 at himb_u
    change Int.natAbs (((Iv ∩ thm20Set k p).card : Int) - ((Iv ∩ (thm20Set k p)ᶜ).card : Int)) <
      (p + 1) / 2 at himb_v
    rw [hAc_eq] at himb_u
    omega
  exact hmain _ _ _ htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 htr.2.2.2.2.1 htr.2.2.2.2.2

/-- **FLOS '20 Theorem 20 (Repaired `[P2-FLOS20-E8]`, `flos20_thm20_nonskew_depth_lb`):**
Over every field `F`, for `k, p ≥ 1`, `d = 12 * k * p`, `1 ≤ Fintype.card X`, if
`partDerivMat (assocProj d C.evalOut) (thm20Set k p)` has full rank `(Fintype.card X) ^ (6 * k * p)`
and every parse tree of `C` has `nonSkewDepth ≤ k`, then
`(Fintype.card X) ^ (p / 3) ≤ 4 ^ d * C.size` (Theorem 12) and
`(Fintype.card X) ^ (p / 3) ≤ d ^ 2 * C.size` (Theorem 13). -/
theorem flos20_thm20_nonskew_depth_lb {F : Type*} [Field F] {X : Type} [Fintype X]
    {k p : Nat} (hk : 1 ≤ k) (hp : 1 ≤ p) (hX : 1 ≤ Fintype.card X) (C : NonAssocCircuit F X)
    (hrank : (partDerivMat (assocProj (12 * k * p) C.evalOut) (thm20Set k p)).rank =
      (Fintype.card X) ^ (6 * k * p))
    (hns : ∀ s ∈ parseTrees (12 * k * p) C.evalOut, nonSkewDepth s.1 ≤ k) :
    (Fintype.card X) ^ (p / 3) ≤ 4 ^ (12 * k * p) * C.size ∧
    (Fintype.card X) ^ (p / 3) ≤ (12 * k * p) ^ 2 * C.size := by
  have hd : 1 ≤ 12 * k * p := by nlinarith
  have hdist : ∀ s ∈ parseTrees (12 * k * p) C.evalOut,
      shapeDist (thm20Set k p) s ≤ 6 * k * p - p / 3 :=
    fun s hs => thm20_nonskew_depth_shapeDist_le hk hp s (hns s hs)
  have hcard : (parseTrees (12 * k * p) C.evalOut).card ≤ 4 ^ (12 * k * p) :=
    (Finset.card_le_univ _).trans (card_parseShapeDeg_le_four_pow (12 * k * p))
  have h12 := flos20_thm12_noncomm_parse_tree_rank_le hd C (thm20Set k p) (6 * k * p - p / 3) hdist
  have h13 := flos20_thm13_noncomm_global_rank_le hd C (thm20Set k p) (6 * k * p - p / 3) hdist
  rw [hrank] at h12 h13
  have hp3_le : p / 3 ≤ 6 * k * p := by nlinarith [Nat.div_le_self p 3]
  have hXp : 0 < (Fintype.card X) ^ (6 * k * p - p / 3) := Nat.pow_pos hX
  have hsplit : (Fintype.card X) ^ (6 * k * p) =
      (Fintype.card X) ^ (6 * k * p - p / 3) * (Fintype.card X) ^ (p / 3) := by
    rw [← pow_add, Nat.sub_add_cancel hp3_le]
  constructor
  · have h12' : (Fintype.card X) ^ (6 * k * p - p / 3) * (Fintype.card X) ^ (p / 3) ≤
        (Fintype.card X) ^ (6 * k * p - p / 3) * (4 ^ (12 * k * p) * C.size) := by
      calc (Fintype.card X) ^ (6 * k * p - p / 3) * (Fintype.card X) ^ (p / 3)
          = (Fintype.card X) ^ (6 * k * p) := hsplit.symm
        _ ≤ (parseTrees (12 * k * p) C.evalOut).card * (Fintype.card X) ^ (6 * k * p - p / 3) * C.size := h12
        _ ≤ 4 ^ (12 * k * p) * (Fintype.card X) ^ (6 * k * p - p / 3) * C.size :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
        _ = (Fintype.card X) ^ (6 * k * p - p / 3) * (4 ^ (12 * k * p) * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h12' hXp
  · have h13' : (Fintype.card X) ^ (6 * k * p - p / 3) * (Fintype.card X) ^ (p / 3) ≤
        (Fintype.card X) ^ (6 * k * p - p / 3) * ((12 * k * p) ^ 2 * C.size) := by
      calc (Fintype.card X) ^ (6 * k * p - p / 3) * (Fintype.card X) ^ (p / 3)
          = (Fintype.card X) ^ (6 * k * p) := hsplit.symm
        _ ≤ (12 * k * p) ^ 2 * (Fintype.card X) ^ (6 * k * p - p / 3) * C.size := h13
        _ = (Fintype.card X) ^ (6 * k * p - p / 3) * ((12 * k * p) ^ 2 * C.size) := by ring
    exact Nat.le_of_mul_le_mul_left h13' hXp

/-! ## Section 3: Inline Greedy Lemma 31 & Pure-`ℕ` Central-Binomial Lemma 21 (`[FLOS20-E6]`) -/

/-- Greedy minimal-subtree selection (step of Lemma 31): if `t_sz ≥ 1` and
`t_sz ≤ (treeLabelSet t \ U).card`, then some subtree `B ∈ treeSubLabelSets t` satisfies
`t_sz ≤ (B \ U).card < 2 * t_sz`. -/
theorem exists_minimal_fresh_subtree {d : Nat} {t_sz : Nat} (ht : 1 ≤ t_sz)
    (U : Finset (Fin d)) :
    ∀ (t : LabelTree (Fin d)), t_sz ≤ (treeLabelSet t \ U).card →
      ∃ B ∈ treeSubLabelSets t, t_sz ≤ (B \ U).card ∧ (B \ U).card < 2 * t_sz := by
  intro t; induction t with
  | leaf x =>
      intro hge
      refine ⟨{x}, by simp [treeSubLabelSets], hge, ?_⟩
      have hle : ({x} \ U : Finset (Fin d)).card ≤ 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      omega
  | node l r ihl ihr =>
      intro hge
      by_cases hl : t_sz ≤ (treeLabelSet l \ U).card
      · obtain ⟨B, hB, h1, h2⟩ := ihl hl
        exact ⟨B, by simp [treeSubLabelSets, hB], h1, h2⟩
      · by_cases hr : t_sz ≤ (treeLabelSet r \ U).card
        · obtain ⟨B, hB, h1, h2⟩ := ihr hr
          exact ⟨B, by simp [treeSubLabelSets, hB], h1, h2⟩
        · refine ⟨treeLabelSet (.node l r), by simp [treeSubLabelSets, treeLabelSet], hge, ?_⟩
          have hunion : treeLabelSet (.node l r) \ U = (treeLabelSet l \ U) ∪ (treeLabelSet r \ U) := by
            simp [treeLabelSet, Finset.union_sdiff_distrib]
          have hcard := Finset.card_union_le (treeLabelSet l \ U) (treeLabelSet r \ U)
          rw [hunion]; omega

/-- **FLOS '20 Lemma 31 (Inline Self-Contained Greedy Isolation, `[FLOS20-E6]`):**
For ANY `t : LabelTree (Fin d)` and `r, t_sz : Nat` with `1 ≤ t_sz` and
`2 * r * t_sz ≤ (treeLabelSet t).card`, there exist `r` subtree label-sets
`S : Fin r → Finset (Fin d)` (all in `treeSubLabelSets t`) whose fresh parts
`S j \ ⋃_{i < j} S i` each have size in `[t_sz, 2 * t_sz)`. -/
theorem flos20_lemma31_tree_isolation {d : Nat} (t : LabelTree (Fin d)) {r t_sz : Nat}
    (ht : 1 ≤ t_sz) (hrt : 2 * r * t_sz ≤ (treeLabelSet t).card) :
    ∃ S : Fin r → Finset (Fin d),
      (∀ j : Fin r, S j ∈ treeSubLabelSets t) ∧
      (∀ j : Fin r,
        let U := (Finset.univ.filter fun i : Fin r => i.val < j.val).biUnion S
        t_sz ≤ (S j \ U).card ∧ (S j \ U).card < 2 * t_sz) := by
  have haux : ∀ k ≤ r,
      ∃ (S : Fin k → Finset (Fin d)),
        (∀ j : Fin k, S j ∈ treeSubLabelSets t) ∧
        (∀ j : Fin k,
          let U := (Finset.univ.filter fun i : Fin k => i.val < j.val).biUnion S
          t_sz ≤ (S j \ U).card ∧ (S j \ U).card < 2 * t_sz) ∧
        (Finset.univ.biUnion S).card ≤ 2 * k * t_sz := by
    intro k; induction k with
    | zero =>
        intro _
        exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp⟩
    | succ k ih =>
        intro hk
        obtain ⟨S, hSin, hSfresh, hUcard⟩ := ih (Nat.le_of_succ_le hk)
        let Uall := Finset.univ.biUnion S
        have hrem : t_sz ≤ (treeLabelSet t \ Uall).card := by
          have h1 : (treeLabelSet t).card ≤ (treeLabelSet t \ Uall).card + Uall.card := by
            have := Finset.card_sdiff_add_card_inter (treeLabelSet t) Uall
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := treeLabelSet t) (s₂ := Uall))
            omega
          have hUc : Uall.card ≤ 2 * k * t_sz := hUcard
          have h2 : 2 * (k + 1) * t_sz ≤ 2 * r * t_sz :=
            Nat.mul_le_mul_right t_sz (Nat.mul_le_mul_left 2 hk)
          have h3 : 2 * (k + 1) * t_sz = 2 * k * t_sz + 2 * t_sz := by ring
          omega
        obtain ⟨B, hBin, hB1, hB2⟩ := exists_minimal_fresh_subtree ht Uall t hrem
        let S' : Fin (k + 1) → Finset (Fin d) := fun j =>
          if hj : j.val < k then S ⟨j.val, hj⟩ else B
        refine ⟨S', fun j => by dsimp only [S']; split_ifs; exact hSin _; exact hBin, ?_, ?_⟩
        · intro j
          by_cases hj : j.val < k
          · have hUeq : (Finset.univ.filter fun i : Fin (k + 1) => i.val < j.val).biUnion S' =
                (Finset.univ.filter fun i : Fin k => i.val < j.val).biUnion S := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, hx⟩
                have hik : i.val < k := by omega
                simp only [S', hik, ↓reduceDIte] at hx
                exact ⟨⟨i.val, hik⟩, hi, hx⟩
              · rintro ⟨i, hi, hx⟩
                refine ⟨⟨i.val, by omega⟩, hi, ?_⟩
                simp only [S', i.isLt, ↓reduceDIte]; exact hx
            have hSj : S' j = S ⟨j.val, hj⟩ := by simp only [S', hj, ↓reduceDIte]
            rw [hUeq, hSj]; exact hSfresh ⟨j.val, hj⟩
          · have hUeq : (Finset.univ.filter fun i : Fin (k + 1) => i.val < j.val).biUnion S' = Uall := by
              ext x; simp only [Uall, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, hx⟩
                have hik : i.val < k := by omega
                simp only [S', hik, ↓reduceDIte] at hx
                exact ⟨⟨i.val, hik⟩, hx⟩
              · rintro ⟨i, hx⟩
                refine ⟨⟨i.val, by omega⟩, by dsimp only; omega, ?_⟩
                simp only [S', i.isLt, ↓reduceDIte]; exact hx
            have hSj : S' j = B := by simp only [S', hj, ↓reduceDIte]
            rw [hUeq, hSj]; exact ⟨hB1, hB2⟩
        · have hunion : Finset.univ.biUnion S' = Uall ∪ (B \ Uall) := by
            ext x; simp only [Uall, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hx⟩
              by_cases hj : j.val < k
              · simp only [S', hj, ↓reduceDIte] at hx; exact Or.inl ⟨⟨j.val, hj⟩, hx⟩
              · simp only [S', hj, ↓reduceDIte] at hx
                by_cases hU : ∃ i : Fin k, x ∈ S i
                · exact Or.inl hU
                · exact Or.inr ⟨hx, hU⟩
            · rintro (⟨i, hx⟩ | ⟨hx, _⟩)
              · refine ⟨⟨i.val, by omega⟩, ?_⟩; simp only [S', i.isLt, ↓reduceDIte]; exact hx
              · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
                simp only [S', lt_irrefl k, ↓reduceDIte]; exact hx
          have hUc : Uall.card ≤ 2 * k * t_sz := hUcard
          rw [hunion]
          calc (Uall ∪ (B \ Uall)).card ≤ Uall.card + (B \ Uall).card := Finset.card_union_le _ _
            _ ≤ 2 * k * t_sz + 2 * t_sz := by omega
            _ = 2 * (k + 1) * t_sz := by ring
  obtain ⟨S, h1, h2, _⟩ := haux r (le_refl r)
  exact ⟨S, h1, h2⟩

/-- Pure-`ℕ` even central binomial inequality: `(2k + 1) * C(2k, k)^2 ≤ 4^{2k}` (`[FLOS20-E6]`). -/
theorem even_central_choose_sq_le (k : Nat) :
    (2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hrec : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
          2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        have h1 : Nat.choose (2 * k + 2) (k + 1) =
            Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
          rw [Nat.choose_succ_succ]
        have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          rw [← Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)]
          congr 1; omega
        have h2 : Nat.choose (2 * k + 1) k * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
          have := Nat.add_one_mul_choose_eq (2 * k) k
          have hsym2 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := hsym
          rw [hsym2] at this; linarith
        have h3 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h3, h1, hsym]; linarith
      have hmul_sq : (2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (k + 1) ^ 2 ≤
          4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by
        have hEq : (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (k + 1) ^ 2 =
            4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by
          calc (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (k + 1) ^ 2
              = (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) ^ 2 := (mul_pow _ _ 2).symm
            _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := by rw [hrec]
            _ = 4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by ring
        have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
        rw [mul_assoc, hEq, hpow]
        have hquad : (2 * (k + 1) + 1) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
        calc (2 * (k + 1) + 1) * (4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2)
            = 4 * ((2 * (k + 1) + 1) * (2 * k + 1)) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by ring
          _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hquad) ih
          _ = 16 * 4 ^ (2 * k) * (k + 1) ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right hmul_sq (by positivity)

/-- Pure-`ℕ` central binomial inequality for ALL `m : Nat`:
`(m + 1) * (Nat.choose m (m / 2)) ^ 2 ≤ 4 ^ m` (`[FLOS20-E6]`). -/
theorem central_choose_sq_le (m : Nat) :
    (m + 1) * (Nat.choose m (m / 2)) ^ 2 ≤ 4 ^ m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, Nat.mul_div_cancel_left k (by decide)]
    exact even_central_choose_sq_le k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hrec : Nat.choose (2 * k + 1) k * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        rw [← Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)]; congr 1; omega
      have := Nat.add_one_mul_choose_eq (2 * k) k
      rw [hsym] at this; linarith
    have hmul : (2 * k + 1 + 1) * (Nat.choose (2 * k + 1) k) ^ 2 * (k + 1) ^ 2 ≤
        4 ^ (2 * k + 1) * (k + 1) ^ 2 := by
      have hEq : (Nat.choose (2 * k + 1) k) ^ 2 * (k + 1) ^ 2 =
          (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by
        calc (Nat.choose (2 * k + 1) k) ^ 2 * (k + 1) ^ 2
            = (Nat.choose (2 * k + 1) k * (k + 1)) ^ 2 := (mul_pow _ _ 2).symm
          _ = ((2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := by rw [hrec]
          _ = (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by ring
      rw [mul_assoc, hEq, pow_succ]
      have hquad : (2 * k + 1 + 1) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
      calc (2 * k + 1 + 1) * ((2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2)
          = ((2 * k + 1 + 1) * (2 * k + 1)) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by ring
        _ ≤ (4 * (k + 1) ^ 2) * 4 ^ (2 * k) := Nat.mul_le_mul hquad (even_central_choose_sq_le k)
        _ = 4 ^ (2 * k) * 4 * (k + 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

-- Helper: single-block anti-concentration with `β = 1/2` when `4 * (δ + 1)^2 ≤ E.card`.
private theorem powerset_window_card_le {α : Type*} [DecidableEq α] (E : Finset α)
    (c : Int) (δ : Nat) (hE : 4 * (δ + 1) ^ 2 ≤ E.card) :
    2 * (E.powerset.filter fun B => Int.natAbs (2 * (B.card : Int) - c) ≤ δ).card ≤ 2 ^ E.card := by
  let W := E.powerset.filter fun B => Int.natAbs (2 * (B.card : Int) - c) ≤ δ
  let Ks := W.image Finset.card
  have hKs_le : Ks.card ≤ δ + 1 := by
    by_cases hne : Ks.Nonempty
    · let k₀ := Ks.min' hne
      have hk₀ : k₀ ∈ Ks := Finset.min'_mem Ks hne
      obtain ⟨B₀, hB₀, hk₀eq⟩ := Finset.mem_image.mp hk₀
      have hB₀w := (Finset.mem_filter.mp hB₀).2
      have hsub : Ks ⊆ Finset.Icc k₀ (k₀ + δ) := by
        intro k hk
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hk
        have hBw := (Finset.mem_filter.mp hB).2
        have hge : k₀ ≤ B.card := Finset.min'_le Ks _ hk
        rw [Finset.mem_Icc]
        exact ⟨hge, by omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hW_le : W.card ≤ (δ + 1) * Nat.choose E.card (E.card / 2) := by
    have hsub : W ⊆ Ks.biUnion (fun k => E.powersetCard k) := by
      intro B hB
      exact Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_image_of_mem _ hB,
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1, rfl⟩⟩
    calc W.card ≤ (Ks.biUnion fun k => E.powersetCard k).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Ks, (E.powersetCard k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Ks, Nat.choose E.card (E.card / 2) := Finset.sum_le_sum fun k _ => by
          rw [Finset.card_powersetCard]; exact Nat.choose_le_middle k E.card
      _ = Ks.card * Nat.choose E.card (E.card / 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (δ + 1) * Nat.choose E.card (E.card / 2) := Nat.mul_le_mul_right _ hKs_le
  have hsq : (2 * W.card) ^ 2 ≤ (2 ^ E.card) ^ 2 := by
    calc (2 * W.card) ^ 2 = 4 * W.card ^ 2 := by ring
      _ ≤ 4 * ((δ + 1) * Nat.choose E.card (E.card / 2)) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hW_le 2)
      _ = (4 * (δ + 1) ^ 2) * (Nat.choose E.card (E.card / 2)) ^ 2 := by ring
      _ ≤ (E.card + 1) * (Nat.choose E.card (E.card / 2)) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 ^ E.card := central_choose_sq_le E.card
      _ = (2 ^ E.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  change 2 * W.card ≤ 2 ^ E.card
  by_contra hlt; push Not at hlt
  have hsq_lt : (2 ^ E.card) ^ 2 < (2 * W.card) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

/-- **Pure-`ℕ` Sequential Conditioning Core (`FLOS '20 Lemma 21`, `[FLOS20-E6]`):**
Given `r` subsets `S : Fin r → Finset (Fin d)` whose fresh parts `E_j = S j \ ⋃_{i < j} S i`
each have size `≥ 4 * (δ + 1)^2`, the number of subsets `A : Finset (Fin d)` satisfying
`∀ j, |2 |A ∩ S j| - |S j|| ≤ δ` is at most `2 ^ d / 2 ^ r` (written multiplicatively in `ℕ`). -/
theorem flos20_lemma21_seq_conditioning {d r δ : Nat} (S : Fin r → Finset (Fin d))
    (hfresh : ∀ j : Fin r,
      let U := (Finset.univ.filter fun i : Fin r => i.val < j.val).biUnion S
      4 * (δ + 1) ^ 2 ≤ (S j \ U).card) :
    2 ^ r * (Finset.univ.filter fun A : Finset (Fin d) =>
      ∀ j : Fin r, Int.natAbs (2 * ((A ∩ S j).card : Int) - ((S j).card : Int)) ≤ δ).card ≤
      2 ^ d := by
  let Uof (m : Nat) : Finset (Fin d) :=
    (Finset.univ.filter fun i : Fin r => i.val < m).biUnion S
  let Bad (m : Nat) : Finset (Finset (Fin d)) :=
    (Uof m).powerset.filter fun A =>
      ∀ (j : Fin r), j.val < m → Int.natAbs (2 * ((A ∩ S j).card : Int) - ((S j).card : Int)) ≤ δ
  have hstep : ∀ m ≤ r, 2 ^ m * (Bad m).card ≤ 2 ^ (Uof m).card := by
    intro m; induction m with
    | zero =>
        intro _
        have hU0 : Uof 0 = ∅ := by simp [Uof]
        have hle : (Bad 0).card ≤ (Uof 0).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [hU0] at hle ⊢; simpa using hle
    | succ m ih =>
        intro hm
        have hm' : m < r := hm
        let j₀ : Fin r := ⟨m, hm'⟩
        let E := S j₀ \ Uof m
        have hdisj : Disjoint (Uof m) E := disjoint_sdiff_self_right
        have hUsucc : Uof (m + 1) = Uof m ∪ E := by
          ext x; simp only [Uof, E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, hx⟩
            by_cases him : i.val < m
            · exact Or.inl ⟨i, him, hx⟩
            · have hieq : i = j₀ := Fin.ext (by dsimp only [j₀]; omega)
              rw [hieq] at hx
              by_cases hprev : ∃ i' : Fin r, i'.val < m ∧ x ∈ S i'
              · exact Or.inl hprev
              · exact Or.inr ⟨hx, hprev⟩
          · rintro (⟨i, hi, hx⟩ | ⟨hx, _⟩)
            · exact ⟨i, by omega, hx⟩
            · exact ⟨j₀, Nat.lt_succ_self m, hx⟩
        have hE_ge : 4 * (δ + 1) ^ 2 ≤ E.card := hfresh j₀
        let goodB (A₀ : Finset (Fin d)) : Finset (Finset (Fin d)) :=
          E.powerset.filter fun B =>
            Int.natAbs (2 * (B.card : Int) -
              (((S j₀).card : Int) - 2 * ((A₀ ∩ (S j₀ ∩ Uof m)).card : Int))) ≤ δ
        have hBad_sub : Bad (m + 1) ⊆
            (Bad m).biUnion (fun A₀ => (goodB A₀).image (fun B => A₀ ∪ B)) := by
          intro A hA
          simp only [Bad, Finset.mem_filter, Finset.mem_powerset] at hA
          let A₀ := A ∩ Uof m
          let B := A ∩ E
          have hAeq : A₀ ∪ B = A := by
            ext x; simp only [A₀, B, Finset.mem_union, Finset.mem_inter]
            exact ⟨fun h => h.elim And.left And.left, fun hx => by
              have hmem := hA.1 hx; rw [hUsucc, Finset.mem_union] at hmem
              exact hmem.elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩)⟩
          have hA₀_bad : A₀ ∈ Bad m := by
            simp only [Bad, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.inter_subset_right, fun j hj => ?_⟩
            have hSj_sub : S j ⊆ Uof m := fun x hx =>
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hx⟩
            have hinter : A₀ ∩ S j = A ∩ S j := by
              ext x; simp only [A₀, Finset.mem_inter]
              exact ⟨fun ⟨⟨hxA, _⟩, hxS⟩ => ⟨hxA, hxS⟩, fun ⟨hxA, hxS⟩ => ⟨⟨hxA, hSj_sub hxS⟩, hxS⟩⟩
            rw [hinter]; exact hA.2 j (Nat.lt_succ_of_lt hj)
          have hB_good : B ∈ goodB A₀ := by
            simp only [goodB, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.inter_subset_right, ?_⟩
            have hpart : A ∩ S j₀ = (A₀ ∩ (S j₀ ∩ Uof m)) ∪ B := by
              ext x; simp only [A₀, B, E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              tauto
            have hdisj_AB : Disjoint (A₀ ∩ (S j₀ ∩ Uof m)) B := by
              rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
                (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
            have hcard_eq : (A ∩ S j₀).card = (A₀ ∩ (S j₀ ∩ Uof m)).card + B.card := by
              rw [hpart, Finset.card_union_of_disjoint hdisj_AB]
            have hj₀ := hA.2 j₀ (Nat.lt_succ_self m)
            rw [hcard_eq] at hj₀
            have heq_int : 2 * (B.card : Int) -
                (((S j₀).card : Int) - 2 * ((A₀ ∩ (S j₀ ∩ Uof m)).card : Int)) =
                2 * (((A₀ ∩ (S j₀ ∩ Uof m)).card + B.card : Nat) : Int) - ((S j₀).card : Int) := by
              push_cast; ring
            rw [heq_int]; exact hj₀
          exact Finset.mem_biUnion.mpr ⟨A₀, hA₀_bad, Finset.mem_image.mpr ⟨B, hB_good, hAeq⟩⟩
        have hBad_card : 2 * (Bad (m + 1)).card ≤ (Bad m).card * 2 ^ E.card := by
          calc 2 * (Bad (m + 1)).card
              ≤ 2 * ((Bad m).biUnion fun A₀ => (goodB A₀).image (fun B => A₀ ∪ B)).card :=
                Nat.mul_le_mul_left 2 (Finset.card_le_card hBad_sub)
            _ ≤ 2 * ∑ A₀ ∈ Bad m, ((goodB A₀).image (fun B => A₀ ∪ B)).card :=
                Nat.mul_le_mul_left 2 Finset.card_biUnion_le
            _ = ∑ A₀ ∈ Bad m, 2 * ((goodB A₀).image (fun B => A₀ ∪ B)).card := by
                rw [Finset.mul_sum]
            _ ≤ ∑ _A₀ ∈ Bad m, 2 ^ E.card := Finset.sum_le_sum fun A₀ _ =>
                (Nat.mul_le_mul_left 2 Finset.card_image_le).trans
                  (powerset_window_card_le E _ δ hE_ge)
            _ = (Bad m).card * 2 ^ E.card := by rw [Finset.sum_const, smul_eq_mul]
        calc 2 ^ (m + 1) * (Bad (m + 1)).card
            = 2 ^ m * (2 * (Bad (m + 1)).card) := by rw [pow_succ]; ring
          _ ≤ 2 ^ m * ((Bad m).card * 2 ^ E.card) := Nat.mul_le_mul_left _ hBad_card
          _ = (2 ^ m * (Bad m).card) * 2 ^ E.card := by ring
          _ ≤ 2 ^ (Uof m).card * 2 ^ E.card := Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hm))
          _ = 2 ^ ((Uof m).card + E.card) := (pow_add 2 _ _).symm
          _ = 2 ^ (Uof (m + 1)).card := by rw [hUsucc, Finset.card_union_of_disjoint hdisj]
  -- Extend from subsets of `Uof r` to all subsets of `Fin d` (factor `2 ^ (Uof r)ᶜ.card`).
  let AllBad := Finset.univ.filter fun A : Finset (Fin d) =>
    ∀ j : Fin r, Int.natAbs (2 * ((A ∩ S j).card : Int) - ((S j).card : Int)) ≤ δ
  have hAll_sub : AllBad ⊆
      (Bad r).biUnion (fun A₀ => (Uof r)ᶜ.powerset.image (fun C => A₀ ∪ C)) := by
    intro A hA
    simp only [AllBad, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    let A₀ := A ∩ Uof r
    let C := A ∩ (Uof r)ᶜ
    have hAeq : A₀ ∪ C = A := by
      ext x; simp only [A₀, C, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hA₀_bad : A₀ ∈ Bad r := by
      simp only [Bad, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.inter_subset_right, fun j hj => ?_⟩
      have hSj_sub : S j ⊆ Uof r := fun x hx =>
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hx⟩
      have hinter : A₀ ∩ S j = A ∩ S j := by
        ext x; simp only [A₀, Finset.mem_inter]
        exact ⟨fun ⟨⟨hxA, _⟩, hxS⟩ => ⟨hxA, hxS⟩, fun ⟨hxA, hxS⟩ => ⟨⟨hxA, hSj_sub hxS⟩, hxS⟩⟩
      rw [hinter]; exact hA j
    exact Finset.mem_biUnion.mpr ⟨A₀, hA₀_bad,
      Finset.mem_image.mpr ⟨C, Finset.mem_powerset.mpr Finset.inter_subset_right, hAeq⟩⟩
  have hAll_card : AllBad.card ≤ (Bad r).card * 2 ^ (Uof r)ᶜ.card := by
    calc AllBad.card
        ≤ ((Bad r).biUnion fun A₀ => (Uof r)ᶜ.powerset.image (fun C => A₀ ∪ C)).card :=
          Finset.card_le_card hAll_sub
      _ ≤ ∑ A₀ ∈ Bad r, ((Uof r)ᶜ.powerset.image (fun C => A₀ ∪ C)).card := Finset.card_biUnion_le
      _ ≤ ∑ _A₀ ∈ Bad r, 2 ^ (Uof r)ᶜ.card := Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans (by rw [Finset.card_powerset])
      _ = (Bad r).card * 2 ^ (Uof r)ᶜ.card := by rw [Finset.sum_const, smul_eq_mul]
  have hUsum : (Uof r).card + (Uof r)ᶜ.card = d := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ (Uof r); rw [Fintype.card_fin] at this; omega
  calc 2 ^ r * AllBad.card ≤ 2 ^ r * ((Bad r).card * 2 ^ (Uof r)ᶜ.card) :=
        Nat.mul_le_mul_left _ hAll_card
    _ = (2 ^ r * (Bad r).card) * 2 ^ (Uof r)ᶜ.card := by ring
    _ ≤ 2 ^ (Uof r).card * 2 ^ (Uof r)ᶜ.card := Nat.mul_le_mul_right _ (hstep r (le_refl r))
    _ = 2 ^ ((Uof r).card + (Uof r)ᶜ.card) := (pow_add 2 _ _).symm
    _ = 2 ^ d := by rw [hUsum]

/-- Pure-`ℕ` binomial total bound: `2 ^ (2 * h) ≤ (2 * h + 1) * Nat.choose (2 * h) h`. -/
theorem two_pow_le_succ_mul_central_choose (h : Nat) :
    2 ^ (2 * h) ≤ (2 * h + 1) * Nat.choose (2 * h) h := by
  have hsum : ∑ k ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) k = 2 ^ (2 * h) :=
    Nat.sum_range_choose (2 * h)
  rw [← hsum]
  calc ∑ k ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) k
      ≤ ∑ _k ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) h :=
        Finset.sum_le_sum fun k _ => by
          have := Nat.choose_le_middle k (2 * h)
          rwa [Nat.mul_div_cancel_left h (by decide)] at this
    _ = (2 * h + 1) * Nat.choose (2 * h) h := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **FLOS '20 Lemma 21 (Pure-`ℕ` Half-Size Count, `[FLOS20-E6]`):**
For ANY `t : LabelTree (Fin (2 * h))` with `treeLabelSet t = Finset.univ` and any `δ : Nat`,
letting `r := (2 * h) / (8 * (δ + 1) ^ 2)`, the number of half-size subsets
`A ∈ Finset.univ.powersetCard h` having `∀ B ∈ treeSubLabelSets t, h - δ < setDist A B` satisfies
`2 ^ r * |Bad_h(t)| ≤ (2 * h + 1) * Nat.choose (2 * h) h`. -/
theorem flos20_lemma21_bad_subsets_le {h δ : Nat} (t : LabelTree (Fin (2 * h)))
    (hlab : treeLabelSet t = Finset.univ) :
    let r := (2 * h) / (8 * (δ + 1) ^ 2)
    2 ^ r * ((Finset.univ : Finset (Fin (2 * h))).powersetCard h |>.filter
      fun A => ∀ B ∈ treeSubLabelSets t, h - δ < setDist A B).card ≤
      (2 * h + 1) * Nat.choose (2 * h) h := by
  intro r
  let t_sz := 4 * (δ + 1) ^ 2
  have ht_pos : 1 ≤ t_sz := by
    have hsq : 1 ≤ (δ + 1) * (δ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [t_sz]; rw [sq]; omega
  have hrt : 2 * r * t_sz ≤ (treeLabelSet t).card := by
    rw [hlab, Finset.card_univ, Fintype.card_fin]
    have h1 : 8 * (δ + 1) ^ 2 * r ≤ 2 * h := Nat.mul_div_le (2 * h) (8 * (δ + 1) ^ 2)
    dsimp only [t_sz]; linarith
  obtain ⟨S, hSin, hSfresh⟩ := flos20_lemma31_tree_isolation t ht_pos hrt
  have hsub : ((Finset.univ : Finset (Fin (2 * h))).powersetCard h |>.filter
      fun A => ∀ B ∈ treeSubLabelSets t, h - δ < setDist A B) ⊆
      (Finset.univ.filter fun A : Finset (Fin (2 * h)) =>
        ∀ j : Fin r, Int.natAbs (2 * ((A ∩ S j).card : Int) - ((S j).card : Int)) ≤ δ) := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and] at hA ⊢
    intro j
    have hdist_gt := hA.2 (S j) (hSin j)
    have himb := setDist_add_imbalance_eq (d := 2 * h) (h := h) rfl (A := A) (B := S j) hA.1.2
    have hpart : (A ∩ S j).card + (Aᶜ ∩ S j).card = (S j).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have heq_int : ((A ∩ S j).card : Int) - ((Aᶜ ∩ S j).card : Int) =
        2 * ((A ∩ S j).card : Int) - ((S j).card : Int) := by omega
    rw [heq_int] at himb; omega
  calc 2 ^ r * ((Finset.univ : Finset (Fin (2 * h))).powersetCard h |>.filter
          fun A => ∀ B ∈ treeSubLabelSets t, h - δ < setDist A B).card
      ≤ 2 ^ r * (Finset.univ.filter fun A : Finset (Fin (2 * h)) =>
          ∀ j : Fin r, Int.natAbs (2 * ((A ∩ S j).card : Int) - ((S j).card : Int)) ≤ δ).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ 2 ^ (2 * h) := flos20_lemma21_seq_conditioning S fun j => (hSfresh j).1
    _ ≤ (2 * h + 1) * Nat.choose (2 * h) h := two_pow_le_succ_mul_central_choose h

-- Helper: every label set of `fillShape s.1 id` equals `I.toFinset` for some `I ∈ shapeIntervals s`.
private theorem fillShape_id_subLabelSets_to_shapeIntervals {d : Nat} (s : ParseShapeDeg d) :
    let t := fillShape s.1 (fun i : Fin s.1.deg => (⟨i.val, by have := s.2; have := i.isLt; omega⟩ : Fin d))
    treeLabelSet t = Finset.univ ∧
    ∀ B ∈ treeSubLabelSets t, ∃ I ∈ shapeIntervals s, I.toFinset = B := by
  intro t
  have hlab_gen : ∀ (s₀ : ParseShape) (f : Fin s₀.deg → Fin d),
      treeLabelSet (fillShape s₀ f) = Finset.univ.image f := by
    intro s₀; induction s₀ with
    | leaf =>
        intro f; ext x; simp [fillShape, treeLabelSet]
        exact ⟨fun h => ⟨⟨0, by decide⟩, h.symm⟩, fun ⟨i, hi⟩ => by
          have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by
            have hlt := i.isLt; simp only [ParseShape.deg] at hlt; change i.val = 0; omega)
          rw [← hi, hi0]⟩
    | node l r ihl ihr =>
        intro f; simp only [fillShape, treeLabelSet, ihl, ihr]
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨⟨i.val, by simp only [ParseShape.deg]; omega⟩, rfl⟩
          · exact ⟨⟨l.deg + j.val, by simp only [ParseShape.deg]; omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          by_cases hi : i.val < l.deg
          · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
          · exact Or.inr ⟨⟨i.val - l.deg, by have hlt := i.isLt; simp only [ParseShape.deg] at hlt; omega⟩,
              congrArg f (Fin.ext (by dsimp only; omega))⟩
  have hlab : treeLabelSet t = Finset.univ := by
    dsimp only [t]; rw [hlab_gen]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨x.val, by rw [s.2]; exact x.isLt⟩, Fin.ext rfl⟩
  have hsub_gen : ∀ (s₀ : ParseShape) (off : Nat) (hbound : off + s₀.deg ≤ d)
      (B : Finset (Fin d)),
      B ∈ treeSubLabelSets (fillShape s₀ fun i => ⟨off + i.val, by omega⟩) →
      ∃ I : Interval d, I.1 ∈ shapeIntervalsAt s₀ off ∧ I.toFinset = B := by
    intro s₀; induction s₀ with
    | leaf =>
        intro off hbound B hB
        simp only [fillShape, treeSubLabelSets, Finset.mem_singleton] at hB
        refine ⟨⟨(off, off + 1), Nat.lt_succ_self off, by simp [ParseShape.deg] at hbound; omega⟩,
          by simp [shapeIntervalsAt], ?_⟩
        rw [hB]; ext x; simp only [mem_interval_toFinset, Finset.mem_singleton, Fin.ext_iff]; omega
    | node l r ihl ihr =>
        intro off hbound B hB
        simp only [fillShape, treeSubLabelSets, Finset.mem_insert, Finset.mem_union] at hB
        rcases hB with rfl | hL | hR
        · refine ⟨⟨(off, off + l.deg + r.deg),
            by have := l.one_le_deg; have := r.one_le_deg; omega,
            by simp [ParseShape.deg] at hbound; omega⟩, by simp [shapeIntervalsAt], ?_⟩
          have h1 : treeLabelSet (fillShape (.node l r) fun i => ⟨off + i.val, by omega⟩) =
              Finset.univ.image (fun i : Fin (l.deg + r.deg) =>
                (⟨off + i.val, by simp [ParseShape.deg] at hbound; omega⟩ : Fin d)) :=
            hlab_gen (.node l r) _
          change _ = treeLabelSet (fillShape (.node l r) fun i => ⟨off + i.val, by omega⟩)
          rw [h1]; ext x
          simp only [mem_interval_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨x.val - off, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
            fun ⟨i, hi⟩ => by rw [← hi]; dsimp only; omega⟩
        · obtain ⟨I, hI, heq⟩ := ihl off (by simp [ParseShape.deg] at hbound; omega) B hL
          exact ⟨I, by simp [shapeIntervalsAt, hI], heq⟩
        · have hR' : B ∈ treeSubLabelSets (fillShape r fun i => ⟨off + l.deg + i.val, by
              simp [ParseShape.deg] at hbound; omega⟩) := by
            convert hR using 2
            apply congrArg (fillShape r); funext i; exact Fin.ext (by dsimp only; omega)
          obtain ⟨I, hI, heq⟩ := ihr (off + l.deg) (by simp [ParseShape.deg] at hbound; omega) B hR'
          exact ⟨I, by simp [shapeIntervalsAt, hI], heq⟩
  refine ⟨hlab, fun B hB => ?_⟩
  have hB' : B ∈ treeSubLabelSets (fillShape s.1 fun i => ⟨0 + i.val, by
      have := s.2; have := i.isLt; omega⟩) := by
    convert hB using 2
    apply congrArg (fillShape s.1); funext i; exact Fin.ext (by simp)
  obtain ⟨I, hI, heq⟩ := hsub_gen s.1 0 (by rw [s.2]; omega) B hB'
  exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, heq⟩

/-- **FLOS '20 Union Bound (Non-Commutative):**
For any set `T : Finset (ParseShapeDeg (2 * h))` (`h ≥ 1`) and `δ : Nat`, if
`T.card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))`, then there exists a half-size subset
`A : Finset (Fin (2 * h))` (`A.card = h`) with `∀ s ∈ T, shapeDist A s ≤ h - δ`. -/
theorem flos20_exists_close_subset_noncomm {h δ : Nat} (hh : 1 ≤ h)
    (T : Finset (ParseShapeDeg (2 * h)))
    (hcard : T.card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    ∃ A : Finset (Fin (2 * h)), A.card = h ∧ ∀ s ∈ T, shapeDist A s ≤ h - δ := by
  classical
  have hd : 1 ≤ 2 * h := by omega
  let r := (2 * h) / (8 * (δ + 1) ^ 2)
  let H := (Finset.univ : Finset (Fin (2 * h))).powersetCard h
  let BadS (s : ParseShapeDeg (2 * h)) : Finset (Finset (Fin (2 * h))) :=
    H.filter fun A => h - δ < shapeDist A s
  have hBad_le : ∀ s : ParseShapeDeg (2 * h),
      2 ^ r * (BadS s).card ≤ (2 * h + 1) * Nat.choose (2 * h) h := by
    intro s
    let t := fillShape s.1 (fun i : Fin s.1.deg => (⟨i.val, by have := s.2; have := i.isLt; omega⟩ : Fin (2 * h)))
    have ⟨hlab, htoInt⟩ := fillShape_id_subLabelSets_to_shapeIntervals s
    have hsub : BadS s ⊆ H.filter fun A => ∀ B ∈ treeSubLabelSets t, h - δ < setDist A B := by
      intro A hA
      simp only [BadS, Finset.mem_filter] at hA ⊢
      refine ⟨hA.1, fun B hB => ?_⟩
      obtain ⟨I, hI, rfl⟩ := htoInt B hB
      by_contra hle; push Not at hle
      exact (not_le_of_gt hA.2) ((shapeDist_le_iff hd A s (h - δ)).mpr ⟨I, hI, hle⟩)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
      (flos20_lemma21_bad_subsets_le (h := h) (δ := δ) t hlab)
  have hunion_lt : (T.biUnion BadS).card < H.card := by
    have hHcard : H.card = Nat.choose (2 * h) h := by simp [H]
    have hmul : 2 ^ r * (T.biUnion BadS).card < 2 ^ r * H.card := by
      calc 2 ^ r * (T.biUnion BadS).card
          ≤ 2 ^ r * ∑ s ∈ T, (BadS s).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ s ∈ T, 2 ^ r * (BadS s).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _s ∈ T, (2 * h + 1) * Nat.choose (2 * h) h :=
            Finset.sum_le_sum fun s _ => hBad_le s
        _ = T.card * (2 * h + 1) * Nat.choose (2 * h) h := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
        _ < 2 ^ r * Nat.choose (2 * h) h :=
            Nat.mul_lt_mul_of_pos_right hcard (Nat.choose_pos (by omega))
        _ = 2 ^ r * H.card := by rw [hHcard]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hex : ∃ A ∈ H, A ∉ T.biUnion BadS := by
    by_contra hall; push Not at hall
    exact (not_le_of_gt hunion_lt) (Finset.card_le_card hall)
  obtain ⟨A, hAH, hAnot⟩ := hex
  refine ⟨A, (Finset.mem_powersetCard.mp hAH).2, fun s hs => ?_⟩
  by_contra hgt; push Not at hgt
  exact hAnot (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hAH, hgt⟩⟩)

/-- **FLOS '20 Union Bound (Commutative Set-Multilinear):**
For any set `T : Finset (CommSMShape (2 * h))` and `δ : Nat`, if
`T.card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))`, then there exists a half-size subset
`A : Finset (Fin (2 * h))` (`A.card = h`) with `∀ σ ∈ T, commShapeDist A σ ≤ h - δ`. -/
theorem flos20_exists_close_subset_comm {h δ : Nat}
    (T : Finset (CommSMShape (2 * h)))
    (hcard : T.card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    ∃ A : Finset (Fin (2 * h)), A.card = h ∧ ∀ σ ∈ T, commShapeDist A σ ≤ h - δ := by
  classical
  let r := (2 * h) / (8 * (δ + 1) ^ 2)
  let H := (Finset.univ : Finset (Fin (2 * h))).powersetCard h
  let BadS (σ : CommSMShape (2 * h)) : Finset (Finset (Fin (2 * h))) :=
    H.filter fun A => h - δ < commShapeDist A σ
  have hBad_le : ∀ σ : CommSMShape (2 * h),
      2 ^ r * (BadS σ).card ≤ (2 * h + 1) * Nat.choose (2 * h) h := by
    intro σ
    obtain ⟨t, ht⟩ := Quotient.exists_rep σ.1.1
    have hlab : treeLabelSet t = Finset.univ := by
      have := σ.2.2; rw [← ht] at this; exact this
    have hsub : BadS σ ⊆ H.filter fun A => ∀ B ∈ treeSubLabelSets t, h - δ < setDist A B := by
      intro A hA
      simp only [BadS, Finset.mem_filter] at hA ⊢
      refine ⟨hA.1, fun B hB => ?_⟩
      have hB' : B ∈ commSubLabelSets σ.1.1 := by rw [← ht]; exact hB
      by_contra hle; push Not at hle
      exact (not_le_of_gt hA.2) ((commShapeDist_le_iff A σ (h - δ)).mpr ⟨B, hB', hle⟩)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
      (flos20_lemma21_bad_subsets_le (h := h) (δ := δ) t hlab)
  have hunion_lt : (T.biUnion BadS).card < H.card := by
    have hHcard : H.card = Nat.choose (2 * h) h := by simp [H]
    have hmul : 2 ^ r * (T.biUnion BadS).card < 2 ^ r * H.card := by
      calc 2 ^ r * (T.biUnion BadS).card
          ≤ 2 ^ r * ∑ σ ∈ T, (BadS σ).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ σ ∈ T, 2 ^ r * (BadS σ).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _σ ∈ T, (2 * h + 1) * Nat.choose (2 * h) h :=
            Finset.sum_le_sum fun σ _ => hBad_le σ
        _ = T.card * (2 * h + 1) * Nat.choose (2 * h) h := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
        _ < 2 ^ r * Nat.choose (2 * h) h :=
            Nat.mul_lt_mul_of_pos_right hcard (Nat.choose_pos (by omega))
        _ = 2 ^ r * H.card := by rw [hHcard]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hex : ∃ A ∈ H, A ∉ T.biUnion BadS := by
    by_contra hall; push Not at hall
    exact (not_le_of_gt hunion_lt) (Finset.card_le_card hall)
  obtain ⟨A, hAH, hAnot⟩ := hex
  refine ⟨A, (Finset.mem_powersetCard.mp hAH).2, fun σ hσ => ?_⟩
  by_contra hgt; push Not at hgt
  exact hAnot (Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_filter.mpr ⟨hAH, hgt⟩⟩)

/-! ## Section 4: Headline Theorems 22–25 (Finite-`ℕ`, Asymptotic `2^{d^{1-ε}}`, `NW_{p,d}`, & `LLS '19`) -/

/-- **FLOS '20 Theorem 22 (Exact Finite-`ℕ` Non-Commutative `k`-PT Lower Bound):**
Whenever `(parseTrees (2 * h) C.evalOut).card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1)^2))`
and `assocProj (2 * h) C.evalOut` has full rank `(Fintype.card X) ^ h` on every half-size subset `A`,
we have `(Fintype.card X) ^ δ ≤ (parseTrees (2 * h) C.evalOut).card * C.size`. -/
theorem flos20_thm22_noncomm_kpt_finite {F : Type*} [Field F] {X : Type} [Fintype X]
    {h δ : Nat} (hh : 1 ≤ h) (hδ : δ ≤ h) (hX : 1 ≤ Fintype.card X)
    (C : NonAssocCircuit F X)
    (hrank : ∀ A : Finset (Fin (2 * h)), A.card = h →
      (partDerivMat (assocProj (2 * h) C.evalOut) A).rank = (Fintype.card X) ^ h)
    (hk : (parseTrees (2 * h) C.evalOut).card * (2 * h + 1) <
      2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    (Fintype.card X) ^ δ ≤ (parseTrees (2 * h) C.evalOut).card * C.size := by
  obtain ⟨A, hA, hdist⟩ := flos20_exists_close_subset_noncomm hh (parseTrees (2 * h) C.evalOut) hk
  have h12 := flos20_thm12_noncomm_parse_tree_rank_le (by omega) C A (h - δ) hdist
  rw [hrank A hA] at h12
  have hXp : 0 < (Fintype.card X) ^ (h - δ) := Nat.pow_pos hX
  have hsplit : (Fintype.card X) ^ h = (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ := by
    rw [← pow_add, Nat.sub_add_cancel hδ]
  have h12' : (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ ≤
      (Fintype.card X) ^ (h - δ) * ((parseTrees (2 * h) C.evalOut).card * C.size) := by
    calc _ = (Fintype.card X) ^ h := hsplit.symm
      _ ≤ (parseTrees (2 * h) C.evalOut).card * (Fintype.card X) ^ (h - δ) * C.size := h12
      _ = (Fintype.card X) ^ (h - δ) * ((parseTrees (2 * h) C.evalOut).card * C.size) := by ring
  exact Nat.le_of_mul_le_mul_left h12' hXp

/-- **FLOS '20 Theorem 23 (Exact Finite-`ℕ` Non-Commutative `k`-PT Breakthrough):**
Under the same `k`-PT hypothesis, Theorem 13 eliminates `|PT(C)|` completely:
`(Fintype.card X) ^ δ ≤ (2 * h) ^ 2 * C.size`. -/
theorem flos20_thm23_noncomm_kpt_finite {F : Type*} [Field F] {X : Type} [Fintype X]
    {h δ : Nat} (hh : 1 ≤ h) (hδ : δ ≤ h) (hX : 1 ≤ Fintype.card X)
    (C : NonAssocCircuit F X)
    (hrank : ∀ A : Finset (Fin (2 * h)), A.card = h →
      (partDerivMat (assocProj (2 * h) C.evalOut) A).rank = (Fintype.card X) ^ h)
    (hk : (parseTrees (2 * h) C.evalOut).card * (2 * h + 1) <
      2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    (Fintype.card X) ^ δ ≤ (2 * h) ^ 2 * C.size := by
  obtain ⟨A, hA, hdist⟩ := flos20_exists_close_subset_noncomm hh (parseTrees (2 * h) C.evalOut) hk
  have h13 := flos20_thm13_noncomm_global_rank_le (by omega) C A (h - δ) hdist
  rw [hrank A hA] at h13
  have hXp : 0 < (Fintype.card X) ^ (h - δ) := Nat.pow_pos hX
  have hsplit : (Fintype.card X) ^ h = (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ := by
    rw [← pow_add, Nat.sub_add_cancel hδ]
  have h13' : (Fintype.card X) ^ (h - δ) * (Fintype.card X) ^ δ ≤
      (Fintype.card X) ^ (h - δ) * ((2 * h) ^ 2 * C.size) := by
    calc _ = (Fintype.card X) ^ h := hsplit.symm
      _ ≤ (2 * h) ^ 2 * (Fintype.card X) ^ (h - δ) * C.size := h13
      _ = (Fintype.card X) ^ (h - δ) * ((2 * h) ^ 2 * C.size) := by ring
  exact Nat.le_of_mul_le_mul_left h13' hXp

/-- **FLOS '20 Theorem 24 (Exact Finite-`ℕ` Commutative Set-Multilinear `k`-PT Lower Bound):**
Over every field `F`, for ANY circuit `C : NonAssocCircuit F (Fin (2 * h) × Fin n)` (even with
squaring gates `v₁ × v₁`), if `(commParseTrees C.evalCommOut).card * (2 * h + 1) < 2^r` and
`smAssocProj C.evalCommOut` has full rank `n ^ h` on every half-size subset `A`, then
`n ^ δ ≤ (commParseTrees C.evalCommOut).card * C.size`. -/
theorem flos20_thm24_comm_kpt_finite {F : Type*} [Field F] {h n δ : Nat}
    (hδ : δ ≤ h) (hn : 1 ≤ n) (C : NonAssocCircuit F (Fin (2 * h) × Fin n))
    (hrank : ∀ A : Finset (Fin (2 * h)), A.card = h →
      (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h)
    (hk : (commParseTrees C.evalCommOut).card * (2 * h + 1) <
      2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    n ^ δ ≤ (commParseTrees C.evalCommOut).card * C.size := by
  obtain ⟨A, hA, hdist⟩ := flos20_exists_close_subset_comm (commParseTrees C.evalCommOut) hk
  have h15 := flos20_thm15_comm_parse_tree_rank_le C A (h - δ) hdist
  rw [hrank A hA] at h15
  have hnp : 0 < n ^ (h - δ) := Nat.pow_pos hn
  have hsplit : n ^ h = n ^ (h - δ) * n ^ δ := by rw [← pow_add, Nat.sub_add_cancel hδ]
  have h15' : n ^ (h - δ) * n ^ δ ≤ n ^ (h - δ) * ((commParseTrees C.evalCommOut).card * C.size) := by
    calc _ = n ^ h := hsplit.symm
      _ ≤ (commParseTrees C.evalCommOut).card * n ^ (h - δ) * C.size := h15
      _ = n ^ (h - δ) * ((commParseTrees C.evalCommOut).card * C.size) := by ring
  exact Nat.le_of_mul_le_mul_left h15' hnp

/-- **FLOS '20 Theorem 25 (Exact Finite-`ℕ` Commutative Set-Multilinear `k`-PT Breakthrough):**
Under the same `k`-PT hypothesis, Theorem 16 eliminates `|PT(C)|` completely (cost `2^d`):
`n ^ δ ≤ 2 ^ (2 * h) * C.size`. -/
theorem flos20_thm25_comm_kpt_finite {F : Type*} [Field F] {h n δ : Nat}
    (hδ : δ ≤ h) (hn : 1 ≤ n) (C : NonAssocCircuit F (Fin (2 * h) × Fin n))
    (hrank : ∀ A : Finset (Fin (2 * h)), A.card = h →
      (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h)
    (hk : (commParseTrees C.evalCommOut).card * (2 * h + 1) <
      2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    n ^ δ ≤ 2 ^ (2 * h) * C.size := by
  obtain ⟨A, hA, hdist⟩ := flos20_exists_close_subset_comm (commParseTrees C.evalCommOut) hk
  have h16 := flos20_thm16_comm_global_rank_le C A (h - δ) hdist
  rw [hrank A hA] at h16
  have hnp : 0 < n ^ (h - δ) := Nat.pow_pos hn
  have hsplit : n ^ h = n ^ (h - δ) * n ^ δ := by rw [← pow_add, Nat.sub_add_cancel hδ]
  have h16' : n ^ (h - δ) * n ^ δ ≤ n ^ (h - δ) * (2 ^ (2 * h) * C.size) := by
    calc _ = n ^ h := hsplit.symm
      _ ≤ 2 ^ (2 * h) * n ^ (h - δ) * C.size := h16
      _ = n ^ (h - δ) * (2 ^ (2 * h) * C.size) := by ring
  exact Nat.le_of_mul_le_mul_left h16' hnp

/-- **Direct Live `ParseNCCircuit` Instantiation on Explicit `nwNCPoly` (Shattering `LLS '19`):**
Over EVERY field `F`, for EVERY prime `p ≥ 2 * h` (`h ≥ 1`) and ANY `ParseNCCircuit F p` computing
`nwNCPoly F p h (2 * h)` with `(C.parseSet C.out).card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1)^2))`:
`p ^ δ ≤ (2 * h) ^ 2 * C.size`! -/
theorem flos20_parseNCCircuit_nwNCPoly_shatters_lls19 {F : Type*} [Field F] {p h δ : Nat}
    [Fact p.Prime] (hh : 1 ≤ h) (hδ : δ ≤ h) (hdp : 2 * h ≤ p)
    (C : ParseNCCircuit F p) (heval : C.evalOut = nwNCPoly F p h (2 * h))
    (hk : (C.parseSet C.out).card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    p ^ δ ≤ (2 * h) ^ 2 * C.size := by
  have ⟨hproj, hcard⟩ := compileParseNCCircuit_assocProj C (2 * h)
  have hrank : ∀ A : Finset (Fin (2 * h)), A.card = h →
      (partDerivMat (assocProj (2 * h) (compileParseNCCircuit C).evalOut) A).rank =
        (Fintype.card (Fin p)) ^ h := by
    intro A hA
    rw [hproj, heval, ofNCPoly_nwNCPoly (by omega) hdp, Fintype.card_fin]
    exact partDerivMat_nwPoly_rank_eq F hdp A hA
  have hk' : (parseTrees (2 * h) (compileParseNCCircuit C).evalOut).card * (2 * h + 1) <
      2 ^ ((2 * h) / (8 * (δ + 1) ^ 2)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard) hk
  have hres := flos20_thm23_noncomm_kpt_finite hh hδ (by rw [Fintype.card_fin]; exact (Fact.out : p.Prime).pos)
    (compileParseNCCircuit C) hrank hk'
  simpa only [Fintype.card_fin, compileParseNCCircuit] using hres

/-- **Unconditional Commutative Set-Multilinear `nwPoly` Instantiation over Every Field:**
Over EVERY field `F`, for EVERY prime `p ≥ 2 * h` and ANY commutative circuit
`C : NonAssocCircuit F (Fin (2 * h) × Fin p)` computing `nwPoly F p h (2 * h)` via `smAssocProj`:
both Theorem 24 (`p ^ δ ≤ |PT| * C.size`) and Theorem 25 (`p ^ δ ≤ 2 ^ (2 * h) * C.size`) hold! -/
theorem flos20_comm_nwPoly_kpt_lb {F : Type*} [Field F] {p h δ : Nat} [Fact p.Prime]
    (hδ : δ ≤ h) (hdp : 2 * h ≤ p)
    (C : NonAssocCircuit F (Fin (2 * h) × Fin p))
    (heval : smAssocProj C.evalCommOut = nwPoly F p h (2 * h))
    (hk : (commParseTrees C.evalCommOut).card * (2 * h + 1) <
      2 ^ ((2 * h) / (8 * (δ + 1) ^ 2))) :
    p ^ δ ≤ (commParseTrees C.evalCommOut).card * C.size ∧
    p ^ δ ≤ 2 ^ (2 * h) * C.size := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have hrank : ∀ A : Finset (Fin (2 * h)), A.card = h →
      (partDerivMat (smAssocProj C.evalCommOut) A).rank = p ^ h := fun A hA => by
    rw [heval]; exact partDerivMat_nwPoly_rank_eq F hdp A hA
  exact ⟨flos20_thm24_comm_kpt_finite hδ hp C hrank hk,
    flos20_thm25_comm_kpt_finite hδ hp C hrank hk⟩

/-! ### Elementary Real-Power Asymptotic Bridges (Theorems 22–25 at `2^{d^{1/3-ε}}` and `2^{d^{1-ε}}`) -/

-- Helper: for any `c > 0` and `a > 0`, `c < (d : ℝ) ^ a` for all sufficiently large `d : Nat`.
private theorem exists_nat_rpow_gt (c a : ℝ) (ha : 0 < a) :
    ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d → c < (d : ℝ) ^ a := by
  let M : ℝ := max c 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  refine ⟨⌈M ^ (1 / a)⌉₊ + 1, fun d hd => ?_⟩
  have hd_gt : M ^ (1 / a) < (d : ℝ) := by
    have h1 : M ^ (1 / a) ≤ (⌈M ^ (1 / a)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈M ^ (1 / a)⌉₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpow : (M ^ (1 / a)) ^ a < (d : ℝ) ^ a :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hM.le _) hd_gt ha
  rw [← Real.rpow_mul hM.le, one_div_mul_cancel ha.ne', Real.rpow_one] at hpow
  exact lt_of_le_of_lt (le_max_left c 1) hpow

-- Helper: `a ^ q < 2 ^ (a * q)` for `q ≥ 1`.
private theorem nat_pow_lt_two_pow_mul {a q : Nat} (hq : 1 ≤ q) : a ^ q < 2 ^ (a * q) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left a.lt_two_pow_self (by omega)

-- Helper: for any `0 < γ < β` and `c > 0`, eventually `2 ^ (d ^ γ) * (d + 1) < 2 ^ (⌊c * d ^ β⌋₊)`.
private theorem exists_asymp_union_bound {β γ c : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hc : 0 < c) :
    ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d →
      (2 : ℝ) ^ ((d : ℝ) ^ γ) * ((d : ℝ) + 1) < (2 : ℝ) ^ (⌊c * (d : ℝ) ^ β⌋₊ : Nat) := by
  have hβ : 0 < β := lt_trans hγ hγβ
  let q : Nat := ⌈4 / β⌉₊ + 1
  have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hq_ge : 4 / β ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  -- Pick `d₁` so `(c / 4) * d ^ β > d ^ γ + 2` (i.e. `d ^ (β - γ) > 12 / c`).
  obtain ⟨d₁, hd₁⟩ := exists_nat_rpow_gt (12 / c) (β - γ) (sub_pos.mpr hγβ)
  -- Pick `d₂` so `c * d ^ β ≥ 4 * (q : ℝ) * d ^ (β / 2) + 8 * q`.
  obtain ⟨d₂, hd₂⟩ := exists_nat_rpow_gt ((8 * (q : ℝ) + 4) / c) (β / 2) (by linarith)
  refine ⟨max (max d₁ d₂) 4, fun d hd => ?_⟩
  have hd1 : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd4 : 4 ≤ d := le_trans (le_max_right _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  let r : Nat := ⌊c * (d : ℝ) ^ β⌋₊
  let m : Nat := r / 2
  have hgap1 := hd₁ d hd1
  have hgap2 := hd₂ d hd2
  -- Show `c * d ^ β ≥ 4 * d ^ γ + 4`, so `r - m ≥ d ^ γ`!
  have hd_β_split : (d : ℝ) ^ β = (d : ℝ) ^ γ * (d : ℝ) ^ (β - γ) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hdg_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ γ := Real.one_le_rpow hd_ge1 hγ.le
  have hcd_ge : 4 * (d : ℝ) ^ γ + 4 ≤ c * (d : ℝ) ^ β := by
    have h1 : 12 < c * (d : ℝ) ^ (β - γ) := by
      have := mul_lt_mul_of_pos_left hgap1 hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have h2 : 12 * (d : ℝ) ^ γ ≤ c * (d : ℝ) ^ β := by
      rw [hd_β_split]; nlinarith
    linarith
  have hr_ge : 2 * (d : ℝ) ^ γ + 1 ≤ (r : ℝ) := by
    have hfl : c * (d : ℝ) ^ β - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hrm_ge : (d : ℝ) ^ γ ≤ ((r - m : Nat) : ℝ) := by
    have h1 : (r : ℝ) ≤ 2 * ((r - m : Nat) : ℝ) := by
      have : r ≤ 2 * (r - m) := by dsimp only [m]; omega
      exact_mod_cast this
    linarith
  -- Show `d + 1 < 2 ^ m` via `(m / q) ^ q < 2 ^ m`.
  have hd_β_half : (d : ℝ) ^ β = (d : ℝ) ^ (β / 2) * (d : ℝ) ^ (β / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hdb2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (β / 2) := Real.one_le_rpow hd_ge1 (by linarith)
  have hcd_ge2 : (8 * (q : ℝ) + 4) * (d : ℝ) ^ (β / 2) ≤ c * (d : ℝ) ^ β := by
    have h1 : 8 * (q : ℝ) + 4 < c * (d : ℝ) ^ (β / 2) := by
      have := mul_lt_mul_of_pos_left hgap2 hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [hd_β_half]; nlinarith
  have hm_div_ge : (d : ℝ) ^ (β / 2) ≤ ((m / q : Nat) : ℝ) := by
    have hfl : c * (d : ℝ) ^ β - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    have hr2 : (r : ℝ) - 1 ≤ 2 * (m : ℝ) := by
      have h1 : (r : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (show r ≤ 2 * m + 1 by dsimp only [m]; omega)
      linarith
    have hm_ge : (2 * (q : ℝ)) * (d : ℝ) ^ (β / 2) ≤ (m : ℝ) := by nlinarith
    have hmq : (m : ℝ) < ((m / q + 1 : Nat) : ℝ) * (q : ℝ) := by
      have : m < (m / q + 1) * q := by
        have h1 := Nat.lt_div_mul_add (a := m) (b := q) (by omega)
        linarith
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    push_cast at hmq
    nlinarith
  have hd1_lt_2m : ((d : ℝ) + 1) < (2 : ℝ) ^ m := by
    have hpow_d : (d : ℝ) + 1 ≤ (d : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hd4r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      nlinarith
    have h2_le : (2 : ℝ) ≤ (β / 2) * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_ge (show (0 : ℝ) ≤ β / 2 by linarith)
      have hsimp : β / 2 * (4 / β) = 2 := by field_simp; ring
      linarith
    have hpow_le : (d : ℝ) ^ (2 : ℝ) ≤ ((m / q : Nat) : ℝ) ^ q := by
      calc (d : ℝ) ^ (2 : ℝ) ≤ (d : ℝ) ^ ((β / 2) * (q : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hd_ge1 h2_le
        _ = ((d : ℝ) ^ (β / 2)) ^ (q : ℝ) := Real.rpow_mul hd_pos.le _ _
        _ = ((d : ℝ) ^ (β / 2)) ^ q := Real.rpow_natCast _ q
        _ ≤ ((m / q : Nat) : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hm_div_ge q
    have hnat_lt : (m / q) ^ q < 2 ^ m :=
      (nat_pow_lt_two_pow_mul hq1).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self m q))
    have hreal_lt : ((m / q : Nat) : ℝ) ^ q < (2 : ℝ) ^ m := by exact_mod_cast hnat_lt
    linarith
  have h1_le : (2 : ℝ) ^ ((d : ℝ) ^ γ) ≤ (2 : ℝ) ^ (r - m : Nat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrm_ge
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) ^ γ) := Real.rpow_pos_of_pos (by norm_num) _
  calc (2 : ℝ) ^ ((d : ℝ) ^ γ) * ((d : ℝ) + 1)
      < (2 : ℝ) ^ ((d : ℝ) ^ γ) * (2 : ℝ) ^ m := mul_lt_mul_of_pos_left hd1_lt_2m h2_pos
    _ ≤ (2 : ℝ) ^ (r - m : Nat) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right h1_le (by positivity)
    _ = (2 : ℝ) ^ ((r - m) + m) := (pow_add (2 : ℝ) _ _).symm
    _ = (2 : ℝ) ^ r := by rw [Nat.sub_add_cancel (Nat.div_le_self r 2)]

-- Clean version with `1 / 128`: works for EVERY `d ≥ 1` and `α > 0` without any lower bound on `d^α`!
private theorem r_ge_floor_rpow_128 {α : ℝ} (hα : 0 < α) (hα2 : 2 * α < 1) {d : Nat} (hd : 1 ≤ d) :
    let δ := ⌈(d : ℝ) ^ α⌉₊
    ⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - 2 * α)⌋₊ ≤ d / (8 * (δ + 1) ^ 2) := by
  intro δ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hda_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ α := Real.one_le_rpow hd_ge1 hα.le
  have hδ_lt : (δ : ℝ) < (d : ℝ) ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1_le : ((δ + 1 : Nat) : ℝ) ≤ 3 * (d : ℝ) ^ α := by push_cast; linarith
  have hden_le : ((8 * (δ + 1) ^ 2 : Nat) : ℝ) ≤ 128 * (d : ℝ) ^ (2 * α) := by
    have hsq : ((δ + 1 : Nat) : ℝ) ^ 2 ≤ (3 * (d : ℝ) ^ α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hδ1_le 2
    have hrpow : ((d : ℝ) ^ α) ^ 2 = (d : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; ring
    push_cast
    nlinarith [Real.rpow_pos_of_pos hd_pos (2 * α)]
  refine Nat.le_div_iff_mul_le (by positivity) |>.mpr ?_
  have hreal : (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - 2 * α)⌋₊ : ℝ) * ((8 * (δ + 1) ^ 2 : Nat) : ℝ) ≤ (d : ℝ) := by
    have hfl : (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - 2 * α)⌋₊ : ℝ) ≤ (1 / 128 : ℝ) * (d : ℝ) ^ (1 - 2 * α) :=
      Nat.floor_le (by positivity)
    calc (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - 2 * α)⌋₊ : ℝ) * ((8 * (δ + 1) ^ 2 : Nat) : ℝ)
        ≤ ((1 / 128 : ℝ) * (d : ℝ) ^ (1 - 2 * α)) * (128 * (d : ℝ) ^ (2 * α)) :=
          mul_le_mul hfl hden_le (by positivity) (by positivity)
      _ = (d : ℝ) ^ (1 - 2 * α) * (d : ℝ) ^ (2 * α) := by ring
      _ = (d : ℝ) ^ ((1 - 2 * α) + 2 * α) := (Real.rpow_add hd_pos _ _).symm
      _ = (d : ℝ) := by rw [sub_add_cancel, Real.rpow_one]
  exact_mod_cast hreal

/-- **FLOS '20 Theorem 22 (Asymptotic `k = 2^{d^{1/3 - ε}}`, Non-Commutative):**
For every `0 < ε < 1/3`, there exists `d₀` such that for every `h` with `d₀ ≤ 2 * h`, every field
`F`, every finite alphabet `X` (`1 ≤ |X|`), and every circuit `C : NonAssocCircuit F X` with
`|(parseTrees (2*h) C.evalOut)| ≤ 2^{d^{1/3 - ε}}` computing a full-rank polynomial:
`(Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 : ℝ)) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 - ε)) * C.size`. -/
theorem flos20_thm22_noncomm_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ d₀ : Nat, ∀ {F : Type*} [Field F] {X : Type} [Fintype X] {h : Nat},
      d₀ ≤ 2 * h → 1 ≤ Fintype.card X →
      ∀ (C : NonAssocCircuit F X),
        (∀ A : Finset (Fin (2 * h)), A.card = h →
          (partDerivMat (assocProj (2 * h) C.evalOut) A).rank = (Fintype.card X) ^ h) →
        ((parseTrees (2 * h) C.evalOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 - ε)) →
        (Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 : ℝ)) ≤
          (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 - ε)) * (C.size : ℝ) := by
  obtain ⟨d₁, hd₁⟩ := exists_asymp_union_bound (β := 1 / 3) (γ := 1 / 3 - ε) (c := 1 / 128)
    (by linarith) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂⟩ := exists_nat_rpow_gt (4 : ℝ) (2 / 3 : ℝ) (by norm_num)
  refine ⟨max (max d₁ d₂) 8, fun {F} _ {X} _ {h} hd hX C hrank hk_real => ?_⟩
  have hd1 : d₁ ≤ 2 * h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d₂ ≤ 2 * h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd8 : 8 ≤ 2 * h := le_trans (le_max_right _ _) hd
  let d := 2 * h
  have hd_cast : (d : ℝ) = (2 * h : ℝ) := by dsimp only [d]; push_cast; ring
  rw [← hd_cast] at hk_real ⊢
  let δ := ⌈(d : ℝ) ^ (1 / 3 : ℝ)⌉₊
  have hδ_le_h : δ ≤ h := by
    have h1 : (δ : ℝ) < (d : ℝ) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 : ℝ) < (d : ℝ) ^ (2 / 3 : ℝ) := hd₂ d hd2
    have h3 : (d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) = (d : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h4 : (d : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ (h : ℝ) := by
      have hd_eq : (d : ℝ) = 2 * (h : ℝ) := by dsimp only [d]; push_cast; ring
      have hda : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by norm_num)
      nlinarith
    exact_mod_cast h1.le.trans h4
  have hr_le : ⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ d / (8 * (δ + 1) ^ 2) := by
    have htmp := r_ge_floor_rpow_128 (α := 1 / 3) (by norm_num) (by norm_num) (show 1 ≤ d by omega)
    rw [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num] at htmp; exact htmp
  have hk_nat : (parseTrees d C.evalOut).card * (d + 1) < 2 ^ (d / (8 * (δ + 1) ^ 2)) := by
    have hlt : ((parseTrees d C.evalOut).card : ℝ) * ((d : ℝ) + 1) <
        (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := by
      calc ((parseTrees d C.evalOut).card : ℝ) * ((d : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((d : ℝ) ^ (1 / 3 - ε)) * ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hk_real (by positivity)
        _ < (2 : ℝ) ^ (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ)⌋₊ : Nat) := hd₁ d hd1
        _ ≤ (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := pow_le_pow_right₀ (by norm_num) hr_le
    exact_mod_cast hlt
  have hfin := flos20_thm22_noncomm_kpt_finite (show 1 ≤ h by omega) hδ_le_h hX C hrank hk_nat
  have hfin_r : (Fintype.card X : ℝ) ^ δ ≤ ((parseTrees d C.evalOut).card : ℝ) * (C.size : ℝ) := by
    exact_mod_cast hfin
  calc (Fintype.card X : ℝ) ^ ((d : ℝ) ^ (1 / 3 : ℝ))
      ≤ (Fintype.card X : ℝ) ^ (δ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (Nat.le_ceil _)
    _ = (Fintype.card X : ℝ) ^ δ := Real.rpow_natCast _ δ
    _ ≤ ((parseTrees d C.evalOut).card : ℝ) * (C.size : ℝ) := hfin_r
    _ ≤ (2 : ℝ) ^ ((d : ℝ) ^ (1 / 3 - ε)) * (C.size : ℝ) :=
        mul_le_mul_of_nonneg_right hk_real (Nat.cast_nonneg _)

/-- **FLOS '20 Theorem 23 (Asymptotic `k = 2^{d^{1 - ε}}` Breakthrough, Non-Commutative):**
For every `0 < ε < 1`, there exists `d₀` such that for every `h` with `d₀ ≤ 2 * h`, every field `F`,
every finite alphabet `X` (`1 ≤ |X|`), and every circuit `C : NonAssocCircuit F X` with
`|(parseTrees (2*h) C.evalOut)| ≤ 2^{d^{1 - ε}}` computing a full-rank polynomial:
`(Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 * h : ℝ) ^ 2 * C.size`. -/
theorem flos20_thm23_noncomm_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ d₀ : Nat, ∀ {F : Type*} [Field F] {X : Type} [Fintype X] {h : Nat},
      d₀ ≤ 2 * h → 1 ≤ Fintype.card X →
      ∀ (C : NonAssocCircuit F X),
        (∀ A : Finset (Fin (2 * h)), A.card = h →
          (partDerivMat (assocProj (2 * h) C.evalOut) A).rank = (Fintype.card X) ^ h) →
        ((parseTrees (2 * h) C.evalOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
        (Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 * h : ℝ) ^ 2 * (C.size : ℝ) := by
  obtain ⟨d₁, hd₁⟩ := exists_asymp_union_bound (β := 1 - ε / 2) (γ := 1 - ε) (c := 1 / 128)
    (by linarith) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂⟩ := exists_nat_rpow_gt (4 : ℝ) (1 - ε / 4) (by linarith)
  refine ⟨max (max d₁ d₂) 8, fun {F} _ {X} _ {h} hd hX C hrank hk_real => ?_⟩
  have hd1 : d₁ ≤ 2 * h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d₂ ≤ 2 * h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd8 : 8 ≤ 2 * h := le_trans (le_max_right _ _) hd
  let d := 2 * h
  have hd_cast : (d : ℝ) = (2 * h : ℝ) := by dsimp only [d]; push_cast; ring
  rw [← hd_cast] at hk_real ⊢
  let δ := ⌈(d : ℝ) ^ (ε / 4)⌉₊
  have hδ_le_h : δ ≤ h := by
    have h1 : (δ : ℝ) < (d : ℝ) ^ (ε / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 : ℝ) < (d : ℝ) ^ (1 - ε / 4) := hd₂ d hd2
    have h3 : (d : ℝ) ^ (ε / 4) * (d : ℝ) ^ (1 - ε / 4) = (d : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_one _
    have h4 : (d : ℝ) ^ (ε / 4) + 1 ≤ (h : ℝ) := by
      have hd_eq : (d : ℝ) = 2 * (h : ℝ) := by dsimp only [d]; push_cast; ring
      have hda : (1 : ℝ) ≤ (d : ℝ) ^ (ε / 4) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by linarith)
      nlinarith
    exact_mod_cast h1.le.trans h4
  have hr_le : ⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - ε / 2)⌋₊ ≤ d / (8 * (δ + 1) ^ 2) := by
    have htmp := r_ge_floor_rpow_128 (α := ε / 4) (by linarith) (by linarith) (show 1 ≤ d by omega)
    rw [show (1 : ℝ) - 2 * (ε / 4) = 1 - ε / 2 by ring] at htmp; exact htmp
  have hk_nat : (parseTrees d C.evalOut).card * (d + 1) < 2 ^ (d / (8 * (δ + 1) ^ 2)) := by
    have hlt : ((parseTrees d C.evalOut).card : ℝ) * ((d : ℝ) + 1) <
        (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := by
      calc ((parseTrees d C.evalOut).card : ℝ) * ((d : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((d : ℝ) ^ (1 - ε)) * ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hk_real (by positivity)
        _ < (2 : ℝ) ^ (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - ε / 2)⌋₊ : Nat) := hd₁ d hd1
        _ ≤ (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := pow_le_pow_right₀ (by norm_num) hr_le
    exact_mod_cast hlt
  have hfin := flos20_thm23_noncomm_kpt_finite (show 1 ≤ h by omega) hδ_le_h hX C hrank hk_nat
  have hfin_r : (Fintype.card X : ℝ) ^ δ ≤ (d : ℝ) ^ 2 * (C.size : ℝ) := by exact_mod_cast hfin
  calc (Fintype.card X : ℝ) ^ ((d : ℝ) ^ (ε / 4))
      ≤ (Fintype.card X : ℝ) ^ (δ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (Nat.le_ceil _)
    _ = (Fintype.card X : ℝ) ^ δ := Real.rpow_natCast _ δ
    _ ≤ (d : ℝ) ^ 2 * (C.size : ℝ) := hfin_r

/-- **FLOS '20 Theorem 24 (Asymptotic `k = 2^{d^{1/3 - ε}}`, Commutative Set-Multilinear):**
For every `0 < ε < 1/3`, there exists `d₀` such that for every `h` with `d₀ ≤ 2 * h`, every field
`F`, every `n ≥ 1`, and every commutative circuit `C : NonAssocCircuit F (Fin (2 * h) × Fin n)`
with `|(commParseTrees C.evalCommOut)| ≤ 2^{d^{1/3 - ε}}` computing a full-rank polynomial:
`(n : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 : ℝ)) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 - ε)) * C.size`. -/
theorem flos20_thm24_comm_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ d₀ : Nat, ∀ {F : Type*} [Field F] {h n : Nat},
      d₀ ≤ 2 * h → 1 ≤ n →
      ∀ (C : NonAssocCircuit F (Fin (2 * h) × Fin n)),
        (∀ A : Finset (Fin (2 * h)), A.card = h →
          (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h) →
        ((commParseTrees C.evalCommOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 - ε)) →
        (n : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 : ℝ)) ≤
          (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 / 3 - ε)) * (C.size : ℝ) := by
  obtain ⟨d₁, hd₁⟩ := exists_asymp_union_bound (β := 1 / 3) (γ := 1 / 3 - ε) (c := 1 / 128)
    (by linarith) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂⟩ := exists_nat_rpow_gt (4 : ℝ) (2 / 3 : ℝ) (by norm_num)
  refine ⟨max (max d₁ d₂) 8, fun {F} _ {h n} hd hn C hrank hk_real => ?_⟩
  have hd1 : d₁ ≤ 2 * h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d₂ ≤ 2 * h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd8 : 8 ≤ 2 * h := le_trans (le_max_right _ _) hd
  let d := 2 * h
  have hd_cast : (d : ℝ) = (2 * h : ℝ) := by dsimp only [d]; push_cast; ring
  rw [← hd_cast] at hk_real ⊢
  let δ := ⌈(d : ℝ) ^ (1 / 3 : ℝ)⌉₊
  have hδ_le_h : δ ≤ h := by
    have h1 : (δ : ℝ) < (d : ℝ) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 : ℝ) < (d : ℝ) ^ (2 / 3 : ℝ) := hd₂ d hd2
    have h3 : (d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) = (d : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h4 : (d : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ (h : ℝ) := by
      have hd_eq : (d : ℝ) = 2 * (h : ℝ) := by dsimp only [d]; push_cast; ring
      have hda : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by norm_num)
      nlinarith
    exact_mod_cast h1.le.trans h4
  have hr_le : ⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ d / (8 * (δ + 1) ^ 2) := by
    have htmp := r_ge_floor_rpow_128 (α := 1 / 3) (by norm_num) (by norm_num) (show 1 ≤ d by omega)
    rw [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num] at htmp; exact htmp
  have hk_nat : (commParseTrees C.evalCommOut).card * (d + 1) < 2 ^ (d / (8 * (δ + 1) ^ 2)) := by
    have hlt : ((commParseTrees C.evalCommOut).card : ℝ) * ((d : ℝ) + 1) <
        (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := by
      calc ((commParseTrees C.evalCommOut).card : ℝ) * ((d : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((d : ℝ) ^ (1 / 3 - ε)) * ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hk_real (by positivity)
        _ < (2 : ℝ) ^ (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ)⌋₊ : Nat) := hd₁ d hd1
        _ ≤ (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := pow_le_pow_right₀ (by norm_num) hr_le
    exact_mod_cast hlt
  have hfin := flos20_thm24_comm_kpt_finite hδ_le_h hn C hrank hk_nat
  have hfin_r : (n : ℝ) ^ δ ≤ ((commParseTrees C.evalCommOut).card : ℝ) * (C.size : ℝ) := by
    exact_mod_cast hfin
  calc (n : ℝ) ^ ((d : ℝ) ^ (1 / 3 : ℝ))
      ≤ (n : ℝ) ^ (δ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil _)
    _ = (n : ℝ) ^ δ := Real.rpow_natCast _ δ
    _ ≤ ((commParseTrees C.evalCommOut).card : ℝ) * (C.size : ℝ) := hfin_r
    _ ≤ (2 : ℝ) ^ ((d : ℝ) ^ (1 / 3 - ε)) * (C.size : ℝ) :=
        mul_le_mul_of_nonneg_right hk_real (Nat.cast_nonneg _)

/-- **FLOS '20 Theorem 25 (Asymptotic `k = 2^{d^{1 - ε}}` Breakthrough, Commutative Set-Multilinear):**
For every `0 < ε < 1`, there exists `d₀` such that for every `h` with `d₀ ≤ 2 * h`, every field `F`,
every `n ≥ 1`, and every commutative circuit `C : NonAssocCircuit F (Fin (2 * h) × Fin n)` with
`|(commParseTrees C.evalCommOut)| ≤ 2^{d^{1 - ε}}` computing a full-rank polynomial:
`(n : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 : ℝ) ^ (2 * h) * C.size`. -/
theorem flos20_thm25_comm_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ d₀ : Nat, ∀ {F : Type*} [Field F] {h n : Nat},
      d₀ ≤ 2 * h → 1 ≤ n →
      ∀ (C : NonAssocCircuit F (Fin (2 * h) × Fin n)),
        (∀ A : Finset (Fin (2 * h)), A.card = h →
          (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h) →
        ((commParseTrees C.evalCommOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
        (n : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 : ℝ) ^ (2 * h) * (C.size : ℝ) := by
  obtain ⟨d₁, hd₁⟩ := exists_asymp_union_bound (β := 1 - ε / 2) (γ := 1 - ε) (c := 1 / 128)
    (by linarith) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂⟩ := exists_nat_rpow_gt (4 : ℝ) (1 - ε / 4) (by linarith)
  refine ⟨max (max d₁ d₂) 8, fun {F} _ {h n} hd hn C hrank hk_real => ?_⟩
  have hd1 : d₁ ≤ 2 * h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d₂ ≤ 2 * h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd8 : 8 ≤ 2 * h := le_trans (le_max_right _ _) hd
  let d := 2 * h
  have hd_cast : (d : ℝ) = (2 * h : ℝ) := by dsimp only [d]; push_cast; ring
  rw [← hd_cast] at hk_real ⊢
  let δ := ⌈(d : ℝ) ^ (ε / 4)⌉₊
  have hδ_le_h : δ ≤ h := by
    have h1 : (δ : ℝ) < (d : ℝ) ^ (ε / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 : ℝ) < (d : ℝ) ^ (1 - ε / 4) := hd₂ d hd2
    have h3 : (d : ℝ) ^ (ε / 4) * (d : ℝ) ^ (1 - ε / 4) = (d : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_one _
    have h4 : (d : ℝ) ^ (ε / 4) + 1 ≤ (h : ℝ) := by
      have hd_eq : (d : ℝ) = 2 * (h : ℝ) := by dsimp only [d]; push_cast; ring
      have hda : (1 : ℝ) ≤ (d : ℝ) ^ (ε / 4) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by linarith)
      nlinarith
    exact_mod_cast h1.le.trans h4
  have hr_le : ⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - ε / 2)⌋₊ ≤ d / (8 * (δ + 1) ^ 2) := by
    have htmp := r_ge_floor_rpow_128 (α := ε / 4) (by linarith) (by linarith) (show 1 ≤ d by omega)
    rw [show (1 : ℝ) - 2 * (ε / 4) = 1 - ε / 2 by ring] at htmp; exact htmp
  have hk_nat : (commParseTrees C.evalCommOut).card * (d + 1) < 2 ^ (d / (8 * (δ + 1) ^ 2)) := by
    have hlt : ((commParseTrees C.evalCommOut).card : ℝ) * ((d : ℝ) + 1) <
        (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := by
      calc ((commParseTrees C.evalCommOut).card : ℝ) * ((d : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((d : ℝ) ^ (1 - ε)) * ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hk_real (by positivity)
        _ < (2 : ℝ) ^ (⌊(1 / 128 : ℝ) * (d : ℝ) ^ (1 - ε / 2)⌋₊ : Nat) := hd₁ d hd1
        _ ≤ (2 : ℝ) ^ (d / (8 * (δ + 1) ^ 2)) := pow_le_pow_right₀ (by norm_num) hr_le
    exact_mod_cast hlt
  have hfin := flos20_thm25_comm_kpt_finite hδ_le_h hn C hrank hk_nat
  have hfin_r : (n : ℝ) ^ δ ≤ (2 : ℝ) ^ d * (C.size : ℝ) := by exact_mod_cast hfin
  calc (n : ℝ) ^ ((d : ℝ) ^ (ε / 4))
      ≤ (n : ℝ) ^ (δ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil _)
    _ = (n : ℝ) ^ δ := Real.rpow_natCast _ δ
    _ ≤ (2 : ℝ) ^ d * (C.size : ℝ) := hfin_r

end PNP.FLOS20ManyParseTreesLowerBounds
