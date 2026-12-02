/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KumarSarafSupportRestrictionCore
import PNP.KayalShiftedPDDetPermLB

/-!
# Unrestricted Homogeneous Depth-4 Lower Bound for an Explicit Read-Once Polynomial

This module proves an unconditional super-polynomial lower bound, over **every** field, for
**unrestricted** homogeneous depth-4 (`ΣΠΣΠ`) circuits: there is no bound on the degree or support
of the bottom polynomials or on product fan-in. It follows the strategy of Mrinal Kumar and
Shubhangi Saraf (*On the Power of Homogeneous Depth 4 Arithmetic Circuits*, *SIAM J. Comput.*
**46**(1):336–391, 2017, `doi:10.1137/140999335`; conf. *FOCS* 2014): restrict the circuit so that
all bottom monomials have small support, then compare projected shifted partial derivatives
(`PNP.ProjectedShiftedPartialDerivsCore`). The hard polynomial and the restriction are a
self-contained variant built for this formalization (see the scope note below).

1. **The block polynomial (Sections 1–3).** `ksCore F m c h = ∏_{β < m} ∑_{x < c} ∏_{t ≤ h}
   x_{β,x,t}` expands as `∑_σ x^{pathSet σ}` over `c^m` choice functions `σ` (`ksCore_eq_sum`).
   Differentiating by the `m` selector variables `x_{β,σβ,0}` leaves exactly the trail monomial
   `x^{trail σ}` (`ldv_selW_ksCore`). Trails have `m h` variables, and the trails of `σ` and `τ`
   differ in `h · ham σ τ` variables (`card_trail`, `card_trail_sdiff`).
2. **Lower bound on the measure (Sections 4–5).** Shadows `shadow Z ℓ` (all `U ∪ Z` with
   `#U = ℓ`) of the trails lie in `pspdSpace` (`mlMono_mem_pspdSpace_of_mem_shadow`), and distinct
   multilinear monomials are independent (`card_le_pspdDim_of_mlMono_mem`). Bounding pairwise
   shadow intersections (`card_shadow_inter_mul_le`), summing with the Hamming generating identity
   `sum_pow_ham`, and applying the discrete Cauchy–Schwarz inequality of
   `PNP.KayalShiftedPDDetPermLB` gives, with `a = m c (h + 1) - m h` and `ℓ ≤ a`,
   `c^m · C(a, ℓ) · a^{h m} ≤ PSPD_{m,ℓ}(ksCore) · (a^h + (c - 1) ℓ^h)^m`
   (`ksCore_pspdDim_lb`).
3. **The hard polynomial (Section 6).** `ksHard F m c h b = copySum F b (ksCore F m c h)` equals the
   read-once formula `∏_β ∑_x ∏_t ∑_{e < b} x_{(β,x,t),e}` (`ksHard_eq_formula`): a `ΠΣΠΣ` formula
   with one leaf per variable, so `ksHard ∈ VP`. It is homogeneous of degree `m (h + 1)` and
   nonzero, so every homogeneous circuit computing it has that degree
   (`degree_eq_of_eval_ksHard`).
4. **Parametric bound (Section 7).** Combining with `PNP.KumarSarafSupportRestrictionCore`:
   every homogeneous depth-4 circuit `Φ` for `ksHard` has `size Φ ≥ b^{τ+1}` or
   `c^m · C(a, ℓ) · a^{h m} ≤ size Φ · nSmall (m (h+1)) m · nShift (m c (h+1)) ℓ (m τ) ·
   (a^h + (c - 1) ℓ^h)^m` (`ksHard_size_dichotomy`).
5. **Explicit bound (Sections 8–9).** With `h = 2 τ`, `c = (4 τ)^{2 τ}`, and `ℓ = ⌊a / (2 h)⌋`,
   elementary binomial estimates give `size Φ ≥ b^{τ+1}` or
   `τ^{m τ} ≤ size Φ · (4 (m (2 τ + 1) + 1))^m · (m τ + 1)` (`ksHard_explicit_lb`).
6. **Super-polynomial separation (Section 10).** For `P_τ = ksHard F τ ((4τ)^{2τ}) (2τ) (τ^τ)`
   with `N = ksN τ ≤ τ^{5 τ + 3}` variables and degree `d = τ (2 τ + 1)`, every homogeneous
   depth-4 circuit has size `> N^k` once `τ ≥ 8 k + 16` (`ksHard_superpoly`). Since `P_τ` has a
   read-once formula with `N` leaves, homogeneous depth-4 circuits cannot efficiently simulate
   read-once `ΠΣΠΣ` formulas, over every field. Informally, in terms of `N` the bound is
   `N^{Ω(log N / log log N)}`, i.e. `N^{Ω(√d)}` in the regime `d = Θ((log N / log log N)²)`.

Scope relative to the paper. The paper proves `n^{Ω(√d)}` bounds for a wider range of `d`, using
independent random zeroing restrictions and a more refined analysis, and its explicit hard
polynomials differ from `ksHard`: the module does **not** treat Iterated Matrix Multiplication
`IMM_{n,d}` or the Nisan–Wigderson design polynomial. Here the target is the block polynomial
`ksCore` composed with `b` copies of each variable, the restriction keeps one copy of each
variable, and the counting is deterministic. The parameters are those above: `m` blocks, alphabet
`c = (4 τ)^{2 τ}`, trail length `h = 2 τ`, `b = τ^τ` copies, support threshold `τ`, `m` derivatives
and shift `ℓ = ⌊a / (4 τ)⌋`.
-/

namespace PNP.KumarSarafHomogDepth4IMMLowerBound

open scoped BigOperators
open MvPolynomial PNP.ProjectedShiftedPartialDerivsCore PNP.KumarSarafSupportRestrictionCore

/-! ## Section 1: The block polynomial and its path expansion -/

/-- Variables of the block polynomial: `x_{β, x, t}` for a block `β < m`, a choice `x < c`, and a
position `t ≤ h` (position `0` is the selector, positions `1, …, h` form the trail). -/
abbrev KSVar (m c h : ℕ) : Type := Fin m × Fin c × Fin (h + 1)

variable (F : Type) [Field F]

/-- The **block polynomial** `g_{m,c,h} = ∏_{β < m} ∑_{x < c} ∏_{t ≤ h} x_{β, x, t}`, of degree
`m (h + 1)`. -/
noncomputable def ksCore (m c h : ℕ) : MvPolynomial (KSVar m c h) F :=
  ∏ β : Fin m, ∑ x : Fin c, ∏ t : Fin (h + 1), X (β, x, t)

/-- The variables on the path of a choice function `σ : Fin m → Fin c`. -/
def pathSet {m c h : ℕ} (σ : Fin m → Fin c) : Finset (KSVar m c h) :=
  Finset.univ.filter fun v => v.2.1 = σ v.1

/-- `pathSet σ` as the image of `(β, t) ↦ (β, σ β, t)`. -/
theorem pathSet_eq_image {m c h : ℕ} (σ : Fin m → Fin c) :
    pathSet (h := h) σ =
      (Finset.univ : Finset (Fin m × Fin (h + 1))).image fun p => (p.1, σ p.1, p.2) := by
  ext v
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hv
    exact ⟨(v.1, v.2.2), by rw [← hv]⟩
  · rintro ⟨p, rfl⟩
    rfl

/-- The map `(β, t) ↦ (β, σ β, t)` is injective. -/
theorem path_injective {m c h : ℕ} (σ : Fin m → Fin c) :
    Function.Injective fun p : Fin m × Fin (h + 1) => ((p.1, σ p.1, p.2) : KSVar m c h) := by
  intro p q hpq
  simp only [Prod.mk.injEq] at hpq
  exact Prod.ext hpq.1 hpq.2.2

/-- **Path expansion:** `g_{m,c,h} = ∑_σ x^{pathSet σ}`, a sum of `c^m` distinct multilinear
monomials with coefficient `1`. -/
theorem ksCore_eq_sum (m c h : ℕ) :
    ksCore F m c h = ∑ σ : Fin m → Fin c, mlMono F (pathSet (h := h) σ) := by
  rw [ksCore, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mlMono_eq_prod, pathSet_eq_image, Finset.prod_image fun p _ q _ h => path_injective σ h,
    Fintype.prod_prod_type]

/-! ## Section 2: Monomial derivatives along selector variables -/

/-- The selector variables of `σ`: `β ↦ x_{β, σ β, 0}`. -/
def selW {m c h : ℕ} (σ : Fin m → Fin c) : Fin m → KSVar m c h :=
  fun β => (β, σ β, 0)

/-- Trail variables of `σ` restricted to the blocks in `S`. -/
def trailOn {m c h : ℕ} (σ : Fin m → Fin c) (S : Finset (Fin m)) : Finset (KSVar m c h) :=
  Finset.univ.filter fun v => v.1 ∈ S ∧ v.2.1 = σ v.1 ∧ v.2.2 ≠ 0

/-- All trail variables of `σ`. -/
def trail {m c h : ℕ} (σ : Fin m → Fin c) : Finset (KSVar m c h) :=
  trailOn σ Finset.univ

/-- `ldv` distributes over finite sums. -/
theorem ldv_finset_sum {ι κ : Type} (l : List ι) (s : Finset κ) (f : κ → MvPolynomial ι F) :
    ldv F l (∑ i ∈ s, f i) = ∑ i ∈ s, ldv F l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ldv_add, ih, Finset.sum_insert ha]

/-- The selectors of `σ` lie on the path of `τ` exactly when `τ = σ`. -/
theorem selW_mem_pathSet_iff {m c h : ℕ} (σ τ : Fin m → Fin c) :
    (∀ i ∈ List.ofFn (selW (h := h) σ), i ∈ pathSet τ) ↔ τ = σ := by
  constructor
  · intro hall
    funext β
    have hmem := hall (selW σ β) ((List.mem_ofFn' _ _).mpr ⟨β, rfl⟩)
    simp only [pathSet, selW, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.symm
  · rintro rfl i hi
    obtain ⟨β, rfl⟩ := (List.mem_ofFn' _ _).mp hi
    simp [pathSet, selW]

/-- Removing the selectors from the path of `σ` leaves the trail of `σ`. -/
theorem pathSet_sdiff_selW {m c h : ℕ} (σ : Fin m → Fin c) :
    pathSet σ \ (List.ofFn (selW (h := h) σ)).toFinset = trail σ := by
  ext v
  obtain ⟨β, x, t⟩ := v
  simp only [pathSet, trail, trailOn, selW, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, List.mem_toFinset, List.mem_ofFn', Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hsel⟩
    refine ⟨hx, fun ht => hsel ⟨β, rfl, hx.symm, ht.symm⟩⟩
  · rintro ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    rintro ⟨β', rfl, -, ht'⟩
    exact ht ht'.symm

/-- **Monomial derivatives:** differentiating `g_{m,c,h}` once by each selector of `σ` leaves the
single trail monomial `x^{trail σ}` (coefficient `1` in every characteristic). -/
theorem ldv_selW_ksCore {m c h : ℕ} (σ : Fin m → Fin c) :
    ldv F (List.ofFn (selW (h := h) σ)) (ksCore F m c h) = mlMono F (trail σ) := by
  rw [ksCore_eq_sum, ldv_finset_sum]
  simp_rw [ldv_mlMono]
  have hnodup : (List.ofFn (selW (h := h) σ)).Nodup := by
    rw [List.nodup_ofFn]
    intro β β' hβ
    exact (Prod.mk.injEq _ _ _ _).mp hβ |>.1
  rw [Finset.sum_eq_single σ]
  · split_ifs with hc
    · rw [pathSet_sdiff_selW]
    · exact absurd ⟨hnodup, (selW_mem_pathSet_iff σ σ).mpr rfl⟩ hc
  · intro τ _ hτ
    split_ifs with hc
    · exact absurd ((selW_mem_pathSet_iff σ τ).mp hc.2) hτ
    · rfl
  · intro h
    exact absurd (Finset.mem_univ σ) h

/-! ## Section 3: Trail combinatorics -/

/-- `#trailOn σ S = #S · h`. -/
theorem card_trailOn {m c h : ℕ} (σ : Fin m → Fin c) (S : Finset (Fin m)) :
    (trailOn (h := h) σ S).card = S.card * h := by
  have himg : trailOn (h := h) σ S =
      (S ×ˢ (Finset.univ.erase (0 : Fin (h + 1)))).image fun p => (p.1, σ p.1, p.2) := by
    ext v
    obtain ⟨β, x, t⟩ := v
    simp only [trailOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase, ne_eq, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hβ, hx, ht⟩
      exact ⟨β, t, ⟨hβ, ht, trivial⟩, rfl, hx.symm, rfl⟩
    · rintro ⟨β', t', ⟨hβ', ht', -⟩, rfl, rfl, rfl⟩
      exact ⟨hβ', rfl, ht'⟩
  rw [himg, Finset.card_image_of_injective _ (path_injective σ), Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- `#trail σ = m · h`. -/
theorem card_trail {m c h : ℕ} (σ : Fin m → Fin c) : (trail (h := h) σ).card = m * h := by
  rw [trail, card_trailOn, Finset.card_univ, Fintype.card_fin]

/-- Hamming distance between choice functions. -/
def ham {m c : ℕ} (σ τ : Fin m → Fin c) : ℕ :=
  (Finset.univ.filter fun β => σ β ≠ τ β).card

/-- `trail τ \ trail σ` consists of the trails of `τ` on the blocks where `σ` and `τ` differ. -/
theorem trail_sdiff {m c h : ℕ} (σ τ : Fin m → Fin c) :
    trail (h := h) τ \ trail σ = trailOn τ (Finset.univ.filter fun β => σ β ≠ τ β) := by
  ext v
  obtain ⟨β, x, t⟩ := v
  simp only [trail, trailOn, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq]
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    exact ⟨fun h => hn ⟨hx.trans h.symm, ht⟩, hx, ht⟩
  · rintro ⟨hne, hx, ht⟩
    exact ⟨⟨hx, ht⟩, fun h => hne (h.1.symm.trans hx)⟩

/-- `#(trail τ \ trail σ) = h · ham σ τ`. -/
theorem card_trail_sdiff {m c h : ℕ} (σ τ : Fin m → Fin c) :
    (trail (h := h) τ \ trail σ).card = h * ham σ τ := by
  rw [trail_sdiff, card_trailOn, ham, Nat.mul_comm]

/-- `ham σ τ ≤ m`. -/
theorem ham_le {m c : ℕ} (σ τ : Fin m → Fin c) : ham σ τ ≤ m := by
  rw [ham]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- **Two-variable Hamming generating identity:**
`∑_τ x^{ham σ τ} · y^{m - ham σ τ} = (y + (c - 1) x)^m`. -/
theorem sum_pow_ham {m c : ℕ} (x y : ℕ) (σ : Fin m → Fin c) :
    ∑ τ : Fin m → Fin c, x ^ ham σ τ * y ^ (m - ham σ τ) = (y + (c - 1) * x) ^ m := by
  have hterm : ∀ τ : Fin m → Fin c,
      x ^ ham σ τ * y ^ (m - ham σ τ) = ∏ β : Fin m, (if σ β ≠ τ β then x else y) := by
    intro τ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun β => σ β ≠ τ β)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    rw [ham]
    congr 2
    omega
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (β : Fin m) (z : Fin c) => if σ β ≠ z then x else y)]
  have hinner : ∀ β : Fin m, (∑ z : Fin c, if σ β ≠ z then x else y) = y + (c - 1) * x := by
    intro β
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : (Finset.univ.filter fun z : Fin c => ¬ σ β ≠ z) = {σ β} := by
      ext z
      simp [eq_comm]
    have h2 : (Finset.univ.filter fun z : Fin c => σ β ≠ z) = Finset.univ.erase (σ β) := by
      ext z
      simp [ne_comm]
    rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Section 4: Shadows and the distinct-monomial lower-bound engine -/

section Shadow

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The **multilinear shadow** of `Z` at shift `ℓ`: all sets `U ∪ Z` with `U` disjoint from `Z`
and `#U = ℓ`. These index the multilinear monomials `π_mult (x^U · x^Z)`. -/
def shadow (Z : Finset α) (ℓ : ℕ) : Finset (Finset α) :=
  ((Finset.univ \ Z).powersetCard ℓ).image (· ∪ Z)

/-- `#shadow Z ℓ = C(#α - #Z, ℓ)`. -/
theorem card_shadow (Z : Finset α) (ℓ : ℕ) :
    (shadow Z ℓ).card = (Fintype.card α - Z.card).choose ℓ := by
  rw [shadow, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_univ_sdiff]
  intro U hU W hW hUW
  have hU' := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1
  have hW' := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hW)).1
  have hdU : Disjoint U Z := Finset.disjoint_of_subset_left hU' Finset.sdiff_disjoint
  have hdW : Disjoint W Z := Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint
  simp only at hUW
  rw [← Finset.union_sdiff_cancel_right hdU, hUW, Finset.union_sdiff_cancel_right hdW]

/-- Binomial ratio bound: `C(a - r, ℓ - r) · a^r ≤ C(a, ℓ) · ℓ^r` for `r ≤ ℓ ≤ a`. -/
theorem choose_sub_mul_pow_le_choose_mul_pow (a ℓ : ℕ) (hℓ : ℓ ≤ a) :
    ∀ r : ℕ, r ≤ ℓ → (a - r).choose (ℓ - r) * a ^ r ≤ a.choose ℓ * ℓ ^ r
  | 0, _ => by simp
  | r + 1, hr => by
      have ih := choose_sub_mul_pow_le_choose_mul_pow a ℓ hℓ r (by omega)
      obtain ⟨x, hx⟩ : ∃ x, a - r = x + 1 := ⟨a - r - 1, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, ℓ - r = y + 1 := ⟨ℓ - r - 1, by omega⟩
      rw [show a - (r + 1) = x by omega, show ℓ - (r + 1) = y by omega]
      rw [hx, hy] at ih
      have hid := Nat.add_one_mul_choose_eq x y
      have hkey : (y + 1) * a ≤ ℓ * (x + 1) := by
        have ha : a = x + 1 + r := by omega
        have hl : ℓ = y + 1 + r := by omega
        have hyx : y ≤ x := by omega
        rw [ha, hl]
        nlinarith
      refine Nat.le_of_mul_le_mul_right (c := x + 1) ?_ (Nat.succ_pos x)
      calc x.choose y * a ^ (r + 1) * (x + 1) = ((x + 1) * x.choose y) * a ^ r * a := by ring
        _ = (x + 1).choose (y + 1) * (y + 1) * a ^ r * a := by rw [hid]
        _ = ((x + 1).choose (y + 1) * a ^ r) * ((y + 1) * a) := by ring
        _ ≤ (a.choose ℓ * ℓ ^ r) * (ℓ * (x + 1)) := Nat.mul_le_mul ih hkey
        _ = a.choose ℓ * ℓ ^ (r + 1) * (x + 1) := by ring

/-- **Shadow intersection bound:** with `a = #α - #Z₁` and `r = #(Z₂ \ Z₁)`,
`#(shadow Z₁ ℓ ∩ shadow Z₂ ℓ) · a^r ≤ C(a, ℓ) · ℓ^r`. -/
theorem card_shadow_inter_mul_le (Z₁ Z₂ : Finset α) (ℓ : ℕ)
    (hℓ : ℓ ≤ Fintype.card α - Z₁.card) :
    (shadow Z₁ ℓ ∩ shadow Z₂ ℓ).card * (Fintype.card α - Z₁.card) ^ (Z₂ \ Z₁).card ≤
      (Fintype.card α - Z₁.card).choose ℓ * ℓ ^ (Z₂ \ Z₁).card := by
  set a := Fintype.card α - Z₁.card with ha
  set r := (Z₂ \ Z₁).card with hr
  have hunion : (Z₁ ∪ Z₂).card = Z₁.card + r := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hZle : (Z₁ ∪ Z₂).card ≤ Fintype.card α := Finset.card_le_univ _
  have hmem : ∀ W ∈ shadow Z₁ ℓ ∩ shadow Z₂ ℓ, Z₁ ∪ Z₂ ⊆ W ∧ W.card = ℓ + Z₁.card := by
    intro W hW
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hW
    obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨U₂, _, hW2⟩ := Finset.mem_image.mp h2
    have hU₁' := Finset.mem_powersetCard.mp hU₁
    refine ⟨Finset.union_subset Finset.subset_union_right
      (hW2 ▸ Finset.subset_union_right), ?_⟩
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left hU₁'.1 Finset.sdiff_disjoint), hU₁'.2]
  by_cases hrl : r ≤ ℓ
  · have hsub : shadow Z₁ ℓ ∩ shadow Z₂ ℓ ⊆
        ((Finset.univ \ (Z₁ ∪ Z₂)).powersetCard (ℓ - r)).image (· ∪ (Z₁ ∪ Z₂)) := by
      intro W hW
      obtain ⟨hZW, hWc⟩ := hmem W hW
      refine Finset.mem_image.mpr ⟨W \ (Z₁ ∪ Z₂), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.sdiff_union_of_subset hZW⟩
      · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      · rw [Finset.card_sdiff_of_subset hZW, hWc, hunion]
        omega
    have hcard : (shadow Z₁ ℓ ∩ shadow Z₂ ℓ).card ≤ (a - r).choose (ℓ - r) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_powersetCard, Finset.card_univ_sdiff, hunion,
        show Fintype.card α - (Z₁.card + r) = a - r by omega]
    calc (shadow Z₁ ℓ ∩ shadow Z₂ ℓ).card * a ^ r ≤ (a - r).choose (ℓ - r) * a ^ r :=
          Nat.mul_le_mul_right _ hcard
      _ ≤ a.choose ℓ * ℓ ^ r := choose_sub_mul_pow_le_choose_mul_pow a ℓ hℓ r hrl
  · have hemp : shadow Z₁ ℓ ∩ shadow Z₂ ℓ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro W hW
      obtain ⟨hZW, hWc⟩ := hmem W hW
      have := Finset.card_le_card hZW
      omega
    rw [hemp, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

end Shadow

/-- **Distinct-monomial lower-bound engine:** if the multilinear monomials `x^W`, `W ∈ T`, all
lie in the projected shifted partial-derivative space of `f`, then `#T ≤ PSPD_{k,ℓ}(f)`. -/
theorem card_le_pspdDim_of_mlMono_mem {ι : Type} [Fintype ι] [DecidableEq ι] (k ℓ : ℕ)
    (f : MvPolynomial ι F) (T : Finset (Finset ι))
    (hT : ∀ W ∈ T, mlMono F W ∈ pspdSpace F k ℓ f) : T.card ≤ pspdDim F k ℓ f := by
  have hli : LinearIndependent F (fun W : T => mlMono F (W : Finset ι)) := by
    have h := (basisMonomials ι F).linearIndependent.comp (fun W : T => setExp (W : Finset ι))
      (fun a b hab => Subtype.ext (setExp_injective hab))
    convert h using 1
    funext W
    simp [mlMono, coe_basisMonomials]
  have hspan : Submodule.span F (Set.range fun W : T => mlMono F (W : Finset ι)) ≤
      pspdSpace F k ℓ f :=
    Submodule.span_le.mpr (by rintro _ ⟨W, rfl⟩; exact hT W.1 W.2)
  calc T.card = Fintype.card T := (Fintype.card_coe T).symm
    _ = Module.finrank F (Submodule.span F (Set.range fun W : T => mlMono F (W : Finset ι))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ pspdDim F k ℓ f := Submodule.finrank_mono hspan

/-! ## Section 5: The projected shifted partial-derivative lower bound for `g_{m,c,h}` -/

/-- Number of variables of `g_{m,c,h}`. -/
theorem card_KSVar (m c h : ℕ) : Fintype.card (KSVar m c h) = m * (c * (h + 1)) := by
  simp [KSVar, Fintype.card_prod, Fintype.card_fin]

/-- Every monomial of the shadow of a trail lies in the projected space of `g_{m,c,h}`. -/
theorem mlMono_mem_pspdSpace_of_mem_shadow {m c h ℓ : ℕ} (σ : Fin m → Fin c)
    {W : Finset (KSVar m c h)} (hW : W ∈ shadow (trail σ) ℓ) :
    mlMono F W ∈ pspdSpace F m ℓ (ksCore F m c h) := by
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hW
  have hU' := Finset.mem_powersetCard.mp hU
  have hdis : Disjoint U (trail σ) := Finset.disjoint_of_subset_left hU'.1 Finset.sdiff_disjoint
  have h := mlProj_mul_ldv_mem_pspdSpace F (selW (h := h) σ) hU'.2 (ksCore F m c h)
  rwa [ldv_selW_ksCore, mlMono_mul_of_disjoint F hdis, mlProj_mlMono] at h

/-- **Lower bound on `PSPD` of the block polynomial** (discrete Cauchy–Schwarz over the
`c^m` shadows). With `a = m c (h + 1) - m h` and `ℓ ≤ a`:
`c^m · C(a, ℓ) · a^{h m} ≤ PSPD_{m,ℓ}(g_{m,c,h}) · (a^h + (c - 1) ℓ^h)^m`. -/
theorem ksCore_pspdDim_lb (m c h ℓ : ℕ) (hℓ : ℓ ≤ m * (c * (h + 1)) - m * h) :
    c ^ m * (m * (c * (h + 1)) - m * h).choose ℓ * (m * (c * (h + 1)) - m * h) ^ (h * m) ≤
      pspdDim F m ℓ (ksCore F m c h) *
        ((m * (c * (h + 1)) - m * h) ^ h + (c - 1) * ℓ ^ h) ^ m := by
  set a := m * (c * (h + 1)) - m * h with ha
  set A : (Fin m → Fin c) → Finset (Finset (KSVar m c h)) := fun σ => shadow (trail σ) ℓ
    with hA
  have hcardA : ∀ σ, (A σ).card = a.choose ℓ := by
    intro σ
    rw [hA, card_shadow, card_KSVar, card_trail]
  set S := c ^ m * a.choose ℓ with hS
  have hsum : ∑ σ, (A σ).card = S := by
    simp_rw [hcardA]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
  set U := (Finset.univ.biUnion A).card with hU
  have hUle : U ≤ pspdDim F m ℓ (ksCore F m c h) := by
    refine card_le_pspdDim_of_mlMono_mem F m ℓ _ _ fun W hW => ?_
    obtain ⟨σ, -, hσ⟩ := Finset.mem_biUnion.mp hW
    exact mlMono_mem_pspdSpace_of_mem_shadow F σ hσ
  set T := ∑ σ, ∑ τ, (A σ ∩ A τ).card with hT
  have hCS : S ^ 2 ≤ U * T := by
    have h := PNP.KayalShiftedPDDetPermLB.finset_biUnion_card_cauchy_schwarz A
    rw [← hsum]
    exact_mod_cast h
  set E := (a ^ h + (c - 1) * ℓ ^ h) ^ m with hE
  have hrow : ∀ σ, (∑ τ, (A σ ∩ A τ).card) * a ^ (h * m) ≤ a.choose ℓ * E := by
    intro σ
    rw [Finset.sum_mul]
    calc ∑ τ, (A σ ∩ A τ).card * a ^ (h * m)
        ≤ ∑ τ, a.choose ℓ * ((ℓ ^ h) ^ ham σ τ * (a ^ h) ^ (m - ham σ τ)) := by
          refine Finset.sum_le_sum fun τ _ => ?_
          have hr := card_shadow_inter_mul_le (trail (h := h) σ) (trail τ) ℓ
            (by rwa [card_KSVar, card_trail])
          rw [card_KSVar, card_trail, card_trail_sdiff] at hr
          have hle := ham_le σ τ
          have hsplit : a ^ (h * m) = a ^ (h * ham σ τ) * (a ^ h) ^ (m - ham σ τ) := by
            rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hle]
          calc (A σ ∩ A τ).card * a ^ (h * m)
              = ((A σ ∩ A τ).card * a ^ (h * ham σ τ)) * (a ^ h) ^ (m - ham σ τ) := by
                rw [hsplit]; ring
            _ ≤ (a.choose ℓ * ℓ ^ (h * ham σ τ)) * (a ^ h) ^ (m - ham σ τ) :=
                Nat.mul_le_mul_right _ hr
            _ = a.choose ℓ * ((ℓ ^ h) ^ ham σ τ * (a ^ h) ^ (m - ham σ τ)) := by
                rw [← pow_mul]; ring
      _ = a.choose ℓ * E := by rw [← Finset.mul_sum, sum_pow_ham]
  have hTE : T * a ^ (h * m) ≤ S * E := by
    calc T * a ^ (h * m) = ∑ σ, (∑ τ, (A σ ∩ A τ).card) * a ^ (h * m) := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Fin m → Fin c, a.choose ℓ * E := Finset.sum_le_sum fun σ _ => hrow σ
      _ = S * E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
          ring
  rcases Nat.eq_zero_or_pos S with h0 | hpos
  · rw [h0, zero_mul]
    exact Nat.zero_le _
  · have hmul : S * (S * a ^ (h * m)) ≤ S * (U * E) := by
      calc S * (S * a ^ (h * m)) = S ^ 2 * a ^ (h * m) := by ring
        _ ≤ U * T * a ^ (h * m) := Nat.mul_le_mul_right _ hCS
        _ = U * (T * a ^ (h * m)) := by ring
        _ ≤ U * (S * E) := Nat.mul_le_mul_left _ hTE
        _ = S * (U * E) := by ring
    calc S * a ^ (h * m) ≤ U * E := Nat.le_of_mul_le_mul_left hmul hpos
      _ ≤ pspdDim F m ℓ (ksCore F m c h) * E := Nat.mul_le_mul_right _ hUle

/-! ## Section 6: The explicit hard polynomial and its read-once formula -/

/-- The **hard polynomial** `P_{m,c,h,b} = copySum_b (g_{m,c,h})`: every variable of the block
polynomial is replaced by the sum of `b` fresh copies. -/
noncomputable def ksHard (m c h b : ℕ) : MvPolynomial (KSVar m c h × Fin b) F :=
  copySum F b (ksCore F m c h)

/-- **Read-once depth-4 formula for `P`:**
`P = ∏_{β < m} ∑_{x < c} ∏_{t ≤ h} ∑_{e < b} x_{(β, x, t), e}`. Every one of the
`m c (h + 1) b` variables occurs exactly once, so `P` has a `ΠΣΠΣ` formula of size linear in the
number of variables; in particular `P ∈ VP`. -/
theorem ksHard_eq_formula (m c h b : ℕ) :
    ksHard F m c h b =
      ∏ β : Fin m, ∑ x : Fin c, ∏ t : Fin (h + 1), ∑ e : Fin b, X ((β, x, t), e) := by
  simp [ksHard, ksCore, copySum, map_prod, map_sum, aeval_X]

/-- Number of variables of `P_{m,c,h,b}`. -/
theorem card_ksHardVar (m c h b : ℕ) :
    Fintype.card (KSVar m c h × Fin b) = m * (c * (h + 1)) * b := by
  rw [Fintype.card_prod, card_KSVar, Fintype.card_fin]

/-- `P_{m,c,h,b}` is homogeneous of degree `m (h + 1)`. -/
theorem ksHard_isHomogeneous (m c h b : ℕ) :
    (ksHard F m c h b).IsHomogeneous (m * (h + 1)) := by
  rw [ksHard_eq_formula]
  have hlin : ∀ (β : Fin m) (x : Fin c) (t : Fin (h + 1)),
      (∑ e : Fin b, (X ((β, x, t), e) : MvPolynomial (KSVar m c h × Fin b) F)).IsHomogeneous 1 :=
    fun β x t => IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_X F _
  have hprod : ∀ (β : Fin m) (x : Fin c), (∏ t : Fin (h + 1), ∑ e : Fin b,
      (X ((β, x, t), e) : MvPolynomial (KSVar m c h × Fin b) F)).IsHomogeneous (h + 1) := by
    intro β x
    have := IsHomogeneous.prod Finset.univ
      (fun t : Fin (h + 1) => ∑ e : Fin b,
        (X ((β, x, t), e) : MvPolynomial (KSVar m c h × Fin b) F)) (fun _ => 1)
      fun t _ => hlin β x t
    simpa using this
  have hsum : ∀ β : Fin m, (∑ x : Fin c, ∏ t : Fin (h + 1), ∑ e : Fin b,
      (X ((β, x, t), e) : MvPolynomial (KSVar m c h × Fin b) F)).IsHomogeneous (h + 1) :=
    fun β => IsHomogeneous.sum _ _ _ fun x _ => hprod β x
  have := IsHomogeneous.prod Finset.univ
    (fun β : Fin m => ∑ x : Fin c, ∏ t : Fin (h + 1), ∑ e : Fin b,
      (X ((β, x, t), e) : MvPolynomial (KSVar m c h × Fin b) F)) (fun _ => h + 1)
    fun β _ => hsum β
  simpa [Nat.mul_comm] using this

/-- Distinct choice functions have distinct paths (when `h + 1 ≥ 1`). -/
theorem pathSet_injective {m c h : ℕ} :
    Function.Injective (pathSet (m := m) (c := c) (h := h)) := by
  intro σ τ hστ
  funext β
  have hmem : ((β, σ β, 0) : KSVar m c h) ∈ pathSet τ := by
    rw [← hστ]
    simp [pathSet]
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

/-- `g_{m,c,h} ≠ 0` when `c ≥ 1`. -/
theorem ksCore_ne_zero {m c h : ℕ} (hc : 1 ≤ c) : ksCore F m c h ≠ 0 := by
  intro h0
  set σ₀ : Fin m → Fin c := fun _ => ⟨0, hc⟩
  have hcoeff := congrArg (fun p : MvPolynomial (KSVar m c h) F =>
    p.coeff (setExp (pathSet (h := h) σ₀))) h0
  rw [ksCore_eq_sum, coeff_sum] at hcoeff
  simp only [mlMono, coeff_monomial] at hcoeff
  have hinj := setExp_injective.comp (pathSet_injective (m := m) (c := c) (h := h))
  simp_rw [show ∀ σ : Fin m → Fin c, (setExp (pathSet (h := h) σ) = setExp (pathSet σ₀)) ↔
    σ = σ₀ from fun σ => hinj.eq_iff] at hcoeff
  rw [Finset.sum_ite_eq'] at hcoeff
  simp at hcoeff

/-- `P_{m,c,h,b} ≠ 0` when `c ≥ 1` and `b ≥ 1`. -/
theorem ksHard_ne_zero {m c h b : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b) : ksHard F m c h b ≠ 0 := by
  intro h0
  apply ksCore_ne_zero F (m := m) (h := h) hc
  rw [← optSubst_collapse_copySum F b (fun _ => (⟨0, hb⟩ : Fin b)) (ksCore F m c h)]
  rw [ksHard] at h0
  rw [h0, map_zero]

/-- A circuit whose gates are all homogeneous of degree `d` computes a homogeneous polynomial
of degree `d`. -/
theorem D4Circuit.eval_isHomogeneous {ι : Type} (Φ : D4Circuit F ι) {d : ℕ} (hΦ : Φ.IsHomog d) :
    Φ.eval.IsHomogeneous d := by
  rw [D4Circuit.eval]
  have haux : ∀ gs : List (HGate F ι), (∀ G ∈ gs, G.eval.IsHomogeneous d) →
      (gs.map HGate.eval).sum.IsHomogeneous d := by
    intro gs
    induction gs with
    | nil => intro _; exact isHomogeneous_zero _ _ d
    | cons G gs ih =>
        intro h
        rw [List.map_cons, List.sum_cons]
        exact (h G List.mem_cons_self).add (ih fun G' hG' => h G' (List.mem_cons_of_mem G hG'))
  exact haux Φ.gates hΦ

/-- Every homogeneous depth-4 circuit for `P_{m,c,h,b}` has degree `m (h + 1)`. -/
theorem degree_eq_of_eval_ksHard {m c h b d : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b)
    (Φ : D4Circuit F (KSVar m c h × Fin b)) (hΦ : Φ.IsHomog d) (heval : Φ.eval = ksHard F m c h b) :
    d = m * (h + 1) := by
  have h1 := D4Circuit.eval_isHomogeneous F Φ hΦ
  rw [heval] at h1
  exact h1.inj_right (ksHard_isHomogeneous F m c h b) (ksHard_ne_zero F hc hb)

/-! ## Section 7: The parametric lower bound -/

/-- **Parametric unconditional lower bound for unrestricted homogeneous depth-4 circuits.** Let
`Φ` be any homogeneous depth-4 circuit computing `P_{m,c,h,b}` over any field, with no bound on
bottom degree, bottom support, or product fan-in. Put `V = m c (h + 1)`, `a = V - m h`, and let
`τ, ℓ` be any parameters with `ℓ ≤ a`. Then either `size Φ ≥ b^{τ+1}`, or
`c^m · C(a, ℓ) · a^{h m} ≤ size Φ · nSmall (m (h+1)) m · nShift V ℓ (m τ) · (a^h + (c-1) ℓ^h)^m`. -/
theorem ksHard_size_dichotomy {m c h b d : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b)
    (Φ : D4Circuit F (KSVar m c h × Fin b)) (hΦ : Φ.IsHomog d)
    (heval : Φ.eval = ksHard F m c h b) (τ ℓ : ℕ) (hℓ : ℓ ≤ m * (c * (h + 1)) - m * h) :
    b ^ (τ + 1) ≤ Φ.size ∨
      c ^ m * (m * (c * (h + 1)) - m * h).choose ℓ * (m * (c * (h + 1)) - m * h) ^ (h * m) ≤
        Φ.size * (nSmall (m * (h + 1)) m * nShift (m * (c * (h + 1))) ℓ (m * τ)) *
          ((m * (c * (h + 1)) - m * h) ^ h + (c - 1) * ℓ ^ h) ^ m := by
  have hd := degree_eq_of_eval_ksHard F hc hb Φ hΦ heval
  subst hd
  rcases size_dichotomy (τ := τ) hb Φ hΦ (ksCore F m c h) heval m ℓ with h1 | h2
  · exact Or.inl h1
  · refine Or.inr ((ksCore_pspdDim_lb F m c h ℓ hℓ).trans (Nat.mul_le_mul_right _ ?_))
    rw [card_KSVar] at h2
    exact h2

/-! ## Section 8: Elementary binomial estimates -/

/-- `C(V, ℓ + i) · ℓ^i ≤ C(V, ℓ) · V^i`. -/
theorem choose_add_mul_pow_le (V ℓ : ℕ) : ∀ i : ℕ, V.choose (ℓ + i) * ℓ ^ i ≤ V.choose ℓ * V ^ i
  | 0 => by simp
  | i + 1 => by
      have ih := choose_add_mul_pow_le V ℓ i
      have hstep : V.choose (ℓ + i + 1) * ℓ ≤ V.choose (ℓ + i) * V := by
        have h := Nat.choose_succ_right_eq V (ℓ + i)
        calc V.choose (ℓ + i + 1) * ℓ ≤ V.choose (ℓ + i + 1) * (ℓ + i + 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = V.choose (ℓ + i) * (V - (ℓ + i)) := h
          _ ≤ V.choose (ℓ + i) * V := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      calc V.choose (ℓ + (i + 1)) * ℓ ^ (i + 1) = (V.choose (ℓ + i + 1) * ℓ) * ℓ ^ i := by
            rw [← add_assoc]; ring
        _ ≤ (V.choose (ℓ + i) * V) * ℓ ^ i := Nat.mul_le_mul_right _ hstep
        _ = (V.choose (ℓ + i) * ℓ ^ i) * V := by ring
        _ ≤ (V.choose ℓ * V ^ i) * V := Nat.mul_le_mul_right _ ih
        _ = V.choose ℓ * V ^ (i + 1) := by ring

/-- `nShift V ℓ D · ℓ^D ≤ (D + 1) · C(V, ℓ) · V^D` for `ℓ ≤ V`. -/
theorem nShift_mul_pow_le (V ℓ D : ℕ) (hℓV : ℓ ≤ V) :
    nShift V ℓ D * ℓ ^ D ≤ (D + 1) * (V.choose ℓ * V ^ D) := by
  have hterm : ∀ j ∈ Finset.Icc ℓ (ℓ + D), V.choose j * ℓ ^ D ≤ V.choose ℓ * V ^ D := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    obtain ⟨i, rfl⟩ : ∃ i, j = ℓ + i := ⟨j - ℓ, by omega⟩
    have hiD : i ≤ D := by omega
    calc V.choose (ℓ + i) * ℓ ^ D = (V.choose (ℓ + i) * ℓ ^ i) * ℓ ^ (D - i) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hiD]
      _ ≤ (V.choose ℓ * V ^ i) * V ^ (D - i) :=
          Nat.mul_le_mul (choose_add_mul_pow_le V ℓ i) (Nat.pow_le_pow_left hℓV _)
      _ = V.choose ℓ * V ^ D := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hiD]
  have hcard : (Finset.Icc ℓ (ℓ + D)).card = D + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [nShift, Finset.sum_mul]
  calc ∑ j ∈ Finset.Icc ℓ (ℓ + D), V.choose j * ℓ ^ D
      ≤ ∑ _j ∈ Finset.Icc ℓ (ℓ + D), V.choose ℓ * V ^ D := Finset.sum_le_sum hterm
    _ = (D + 1) * (V.choose ℓ * V ^ D) := by rw [Finset.sum_const, hcard, smul_eq_mul]

/-- `C(a + E, ℓ) · (a - ℓ)^E ≤ C(a, ℓ) · a^E` for `ℓ ≤ a`. -/
theorem choose_add_mul_sub_pow_le (a ℓ : ℕ) (hℓ : ℓ ≤ a) :
    ∀ E : ℕ, (a + E).choose ℓ * (a - ℓ) ^ E ≤ a.choose ℓ * a ^ E
  | 0 => by simp
  | E + 1 => by
      have ih := choose_add_mul_sub_pow_le a ℓ hℓ E
      have hid := Nat.choose_mul_succ_eq (a + E) ℓ
      have hpos : 0 < a + E + 1 - ℓ := by omega
      refine Nat.le_of_mul_le_mul_right (c := a + E + 1 - ℓ) ?_ hpos
      have hkey : (a + E + 1) * (a - ℓ) ≤ a * (a + E + 1 - ℓ) := by
        obtain ⟨p, rfl⟩ : ∃ p, a = ℓ + p := ⟨a - ℓ, by omega⟩
        rw [show ℓ + p - ℓ = p by omega, show ℓ + p + E + 1 - ℓ = p + E + 1 by omega]
        nlinarith
      calc (a + (E + 1)).choose ℓ * (a - ℓ) ^ (E + 1) * (a + E + 1 - ℓ)
          = ((a + E + 1).choose ℓ * (a + E + 1 - ℓ)) * (a - ℓ) ^ E * (a - ℓ) := by
            rw [← add_assoc]; ring
        _ = ((a + E).choose ℓ * (a + E + 1)) * (a - ℓ) ^ E * (a - ℓ) := by rw [hid]
        _ = ((a + E).choose ℓ * (a - ℓ) ^ E) * ((a + E + 1) * (a - ℓ)) := by ring
        _ ≤ (a.choose ℓ * a ^ E) * (a * (a + E + 1 - ℓ)) := Nat.mul_le_mul ih hkey
        _ = a.choose ℓ * a ^ (E + 1) * (a + E + 1 - ℓ) := by ring

/-- Bernoulli-type estimate: `(ℓ + p)^h · (ℓ + p) ≤ p^h · (ℓ + p) + h ℓ (ℓ + p)^h`. -/
theorem pow_mul_le_bernoulli (ℓ p : ℕ) :
    ∀ h : ℕ, (ℓ + p) ^ h * (ℓ + p) ≤ p ^ h * (ℓ + p) + h * ℓ * (ℓ + p) ^ h
  | 0 => by simp
  | h + 1 => by
      have ih := pow_mul_le_bernoulli ℓ p h
      have hp : p ^ h ≤ (ℓ + p) ^ h := Nat.pow_le_pow_left (Nat.le_add_left _ _) _
      calc (ℓ + p) ^ (h + 1) * (ℓ + p) = (ℓ + p) * ((ℓ + p) ^ h * (ℓ + p)) := by ring
        _ ≤ (ℓ + p) * (p ^ h * (ℓ + p) + h * ℓ * (ℓ + p) ^ h) := Nat.mul_le_mul_left _ ih
        _ = p ^ (h + 1) * (ℓ + p) + ℓ * (p ^ h * (ℓ + p)) + h * ℓ * (ℓ + p) ^ (h + 1) := by
            ring
        _ ≤ p ^ (h + 1) * (ℓ + p) + ℓ * ((ℓ + p) ^ h * (ℓ + p)) +
              h * ℓ * (ℓ + p) ^ (h + 1) := by
            have := Nat.mul_le_mul_left ℓ (Nat.mul_le_mul_right (ℓ + p) hp)
            omega
        _ = p ^ (h + 1) * (ℓ + p) + (h + 1) * ℓ * (ℓ + p) ^ (h + 1) := by ring

/-- If `2 h ℓ ≤ a`, then `a^h ≤ 2 (a - ℓ)^h`. -/
theorem pow_le_two_mul_sub_pow (a ℓ h : ℕ) (h2 : 2 * h * ℓ ≤ a) : a ^ h ≤ 2 * (a - ℓ) ^ h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have hℓa : ℓ ≤ a := by nlinarith
  obtain ⟨p, rfl⟩ : ∃ p, a = ℓ + p := ⟨a - ℓ, by omega⟩
  rw [show ℓ + p - ℓ = p by omega]
  rcases Nat.eq_zero_or_pos (ℓ + p) with h0 | hpos
  · rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _
  have hb := pow_mul_le_bernoulli ℓ p h
  refine Nat.le_of_mul_le_mul_right (c := ℓ + p) ?_ hpos
  have h3 : 2 * (h * ℓ * (ℓ + p) ^ h) ≤ (ℓ + p) ^ h * (ℓ + p) := by
    calc 2 * (h * ℓ * (ℓ + p) ^ h) = (2 * h * ℓ) * (ℓ + p) ^ h := by ring
      _ ≤ (ℓ + p) * (ℓ + p) ^ h := Nat.mul_le_mul_right _ h2
      _ = (ℓ + p) ^ h * (ℓ + p) := by ring
  nlinarith

/-- `nSmall d k ≤ (d + 1)^k`. -/
theorem nSmall_le_pow (d : ℕ) : ∀ k : ℕ, nSmall d k ≤ (d + 1) ^ k
  | 0 => by simp [nSmall]
  | k + 1 => by
      have ih := nSmall_le_pow d k
      rw [nSmall, Finset.sum_range_succ]
      rw [nSmall] at ih
      calc ∑ r ∈ Finset.range (k + 1), d.choose r + d.choose (k + 1)
          ≤ (d + 1) ^ k + d ^ (k + 1) := Nat.add_le_add ih (Nat.choose_le_pow _ _)
        _ ≤ (d + 1) ^ k + d * (d + 1) ^ k := by
            rw [pow_succ']
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
        _ = (d + 1) ^ (k + 1) := by ring

/-! ## Section 9: Explicit parameters -/

/-- **Arithmetic core of the explicit bound.** With `h = 2 τ` and `c = (4 τ)^{2 τ}`, if the
right-hand alternative of `ksHard_size_dichotomy` holds for every admissible shift `ℓ`, then
`τ^{m τ} ≤ s · (4 (m (2 τ + 1) + 1))^m · (m τ + 1)`. -/
theorem ks_explicit_arith {τ m s h c : ℕ} (hτ : 1 ≤ τ) (hm : 1 ≤ m) (hh : h = 2 * τ)
    (hcdef : c = (4 * τ) ^ (2 * τ))
    (H : ∀ ℓ : ℕ, ℓ ≤ m * (c * (h + 1)) - m * h →
      c ^ m * (m * (c * (h + 1)) - m * h).choose ℓ * (m * (c * (h + 1)) - m * h) ^ (h * m) ≤
        s * (nSmall (m * (h + 1)) m * nShift (m * (c * (h + 1))) ℓ (m * τ)) *
          ((m * (c * (h + 1)) - m * h) ^ h + (c - 1) * ℓ ^ h) ^ m) :
    τ ^ (m * τ) ≤ s * (4 * (m * (2 * τ + 1) + 1)) ^ m * (m * τ + 1) := by
  obtain ⟨X, hX⟩ : ∃ X, X = c * (h + 1) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = m * X := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = V - m * h := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = a / (2 * h) := ⟨_, rfl⟩
  rw [← hX, ← hV, ← ha] at H
  have hhpos : 0 < h := by omega
  have hc1 : 1 ≤ c := by rw [hcdef]; exact Nat.one_le_pow _ _ (by omega)
  have hc2 : 2 * h ≤ c := by
    rw [hcdef, hh]
    calc 2 * (2 * τ) = 4 * τ := by ring
      _ ≤ (4 * τ) ^ (2 * τ) := Nat.le_self_pow (by omega) _
  have hXc : X = c * h + c := by rw [hX]; ring
  have hhc : h ≤ c * h := Nat.le_mul_of_pos_left _ hc1
  have haeq : a = m * (X - h) := by rw [ha, hV, mul_tsub]
  have hXh : c ≤ X - h := by omega
  have hca : c ≤ a := by
    rw [haeq]
    exact hXh.trans (Nat.le_mul_of_pos_left _ hm)
  have hmh : m * h ≤ V := by
    rw [hV]
    exact Nat.mul_le_mul_left _ (by omega)
  have haV : V = a + m * h := by omega
  have hV2a : V ≤ 2 * a := by
    rw [hV, haeq, show 2 * (m * (X - h)) = m * (2 * (X - h)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2ha : 2 * h ≤ a := hc2.trans hca
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; exact Nat.div_pos h2ha (by omega)
  have h2hℓ : 2 * h * ℓ ≤ a := by
    rw [show 2 * h * ℓ = a / (2 * h) * (2 * h) by rw [hℓdef]; ring]
    exact Nat.div_mul_le_self a (2 * h)
  have ha4 : a ≤ 4 * h * ℓ := by
    have hlt := Nat.lt_mul_div_succ a (show 0 < 2 * h by omega)
    rw [← hℓdef] at hlt
    have h1 : 2 * h ≤ 2 * h * ℓ := Nat.le_mul_of_pos_right _ hℓ1
    calc a ≤ 2 * h * (ℓ + 1) := hlt.le
      _ = 2 * h * ℓ + 2 * h := by ring
      _ ≤ 2 * h * ℓ + 2 * h * ℓ := Nat.add_le_add_left h1 _
      _ = 4 * h * ℓ := by ring
  have hℓlt : ℓ < a := by
    have h1 : ℓ * 1 < ℓ * (2 * h) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    calc ℓ = ℓ * 1 := (Nat.mul_one ℓ).symm
      _ < ℓ * (2 * h) := h1
      _ = 2 * h * ℓ := by ring
      _ ≤ a := h2hℓ
  have hℓa : ℓ ≤ a := hℓlt.le
  have hcℓ : (c - 1) * ℓ ^ h ≤ a ^ h := by
    calc (c - 1) * ℓ ^ h ≤ c * ℓ ^ h := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = (2 * h) ^ h * ℓ ^ h := by rw [hcdef, hh, show 2 * (2 * τ) = 4 * τ by ring]
      _ = (2 * h * ℓ) ^ h := (mul_pow _ _ _).symm
      _ ≤ a ^ h := Nat.pow_le_pow_left h2hℓ _
  have h2 := H ℓ hℓa
  obtain ⟨A, hA⟩ : ∃ A, A = a.choose ℓ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = nSmall (m * (h + 1)) m := ⟨_, rfl⟩
  obtain ⟨Sft, hSft⟩ : ∃ Sft, Sft = nShift V ℓ (m * τ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (a - ℓ) ^ (m * h) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ℓ ^ (m * τ) := ⟨_, rfl⟩
  rw [← hA, ← hn, ← hSft] at h2
  have hApos : 0 < A := by rw [hA]; exact Nat.choose_pos hℓa
  have hPpos : 0 < P := by rw [hP]; exact Nat.pow_pos (by omega)
  have hLpos : 0 < L := by rw [hL]; exact Nat.pow_pos (by omega)
  have hapos : 0 < a ^ (h * m) := Nat.pow_pos (by omega)
  -- Step 1: remove the Hamming factor.
  have hE : (a ^ h + (c - 1) * ℓ ^ h) ^ m ≤ 2 ^ m * a ^ (h * m) := by
    calc (a ^ h + (c - 1) * ℓ ^ h) ^ m ≤ (2 * a ^ h) ^ m := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ m * a ^ (h * m) := by rw [mul_pow, ← pow_mul]
  have hstep1 : c ^ m * A ≤ s * (n * Sft) * 2 ^ m := by
    refine Nat.le_of_mul_le_mul_right (c := a ^ (h * m)) ?_ hapos
    calc c ^ m * A * a ^ (h * m) ≤ s * (n * Sft) * (a ^ h + (c - 1) * ℓ ^ h) ^ m := h2
      _ ≤ s * (n * Sft) * (2 ^ m * a ^ (h * m)) := Nat.mul_le_mul_left _ hE
      _ = s * (n * Sft) * 2 ^ m * a ^ (h * m) := by ring
  -- Step 2: binomial estimates.
  have hSftb : Sft * L ≤ (m * τ + 1) * (V.choose ℓ * V ^ (m * τ)) := by
    rw [hSft, hL]
    exact nShift_mul_pow_le V ℓ (m * τ) (hℓa.trans (by omega))
  have hCV : V.choose ℓ * P ≤ A * a ^ (m * h) := by
    have := choose_add_mul_sub_pow_le a ℓ hℓa (m * h)
    rwa [← haV, ← hP, ← hA] at this
  have hbern : a ^ (m * h) ≤ 2 ^ m * P := by
    have hb1 := pow_le_two_mul_sub_pow a ℓ h h2hℓ
    calc a ^ (m * h) = (a ^ h) ^ m := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (2 * (a - ℓ) ^ h) ^ m := Nat.pow_le_pow_left hb1 _
      _ = 2 ^ m * P := by rw [mul_pow, ← pow_mul, Nat.mul_comm h m, hP]
  have hV8 : V ^ (m * τ) ≤ (8 * h) ^ (m * τ) * L := by
    rw [hL, ← mul_pow]
    refine Nat.pow_le_pow_left ?_ _
    calc V ≤ 2 * a := hV2a
      _ ≤ 2 * (4 * h * ℓ) := Nat.mul_le_mul_left 2 ha4
      _ = 8 * h * ℓ := by ring
  -- Step 3: chain and cancel.
  have hchain : c ^ m * L * (A * P) ≤
      (s * n * 4 ^ m * (m * τ + 1) * (8 * h) ^ (m * τ) * L) * (A * P) := by
    calc c ^ m * L * (A * P) = (c ^ m * A) * L * P := by ring
      _ ≤ (s * (n * Sft) * 2 ^ m) * L * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep1)
      _ = s * n * 2 ^ m * (Sft * L) * P := by ring
      _ ≤ s * n * 2 ^ m * ((m * τ + 1) * (V.choose ℓ * V ^ (m * τ))) * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSftb)
      _ = s * n * 2 ^ m * (m * τ + 1) * V ^ (m * τ) * (V.choose ℓ * P) := by ring
      _ ≤ s * n * 2 ^ m * (m * τ + 1) * V ^ (m * τ) * (A * a ^ (m * h)) :=
          Nat.mul_le_mul_left _ hCV
      _ ≤ s * n * 2 ^ m * (m * τ + 1) * V ^ (m * τ) * (A * (2 ^ m * P)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbern)
      _ = s * n * (2 ^ m * 2 ^ m) * (m * τ + 1) * V ^ (m * τ) * (A * P) := by ring
      _ ≤ s * n * (2 ^ m * 2 ^ m) * (m * τ + 1) * ((8 * h) ^ (m * τ) * L) * (A * P) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV8)
      _ = (s * n * 4 ^ m * (m * τ + 1) * (8 * h) ^ (m * τ) * L) * (A * P) := by
          rw [show (4 : ℕ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          ring
  have hcm : c ^ m ≤ s * n * 4 ^ m * (m * τ + 1) * (8 * h) ^ (m * τ) := by
    have h3 := Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos hApos hPpos)
    exact Nat.le_of_mul_le_mul_right h3 hLpos
  have hcpow : c ^ m = (16 * τ) ^ (m * τ) * τ ^ (m * τ) := by
    rw [hcdef, ← pow_mul, ← mul_pow, show 16 * τ * τ = (4 * τ) ^ 2 by ring, ← pow_mul]
    congr 1
    ring
  have h8h : 8 * h = 16 * τ := by omega
  rw [hcpow, h8h] at hcm
  have hQpos : 0 < (16 * τ) ^ (m * τ) := Nat.pow_pos (by omega)
  have hfin : τ ^ (m * τ) ≤ s * n * 4 ^ m * (m * τ + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := (16 * τ) ^ (m * τ)) ?_ hQpos
    calc (16 * τ) ^ (m * τ) * τ ^ (m * τ) ≤ s * n * 4 ^ m * (m * τ + 1) * (16 * τ) ^ (m * τ) :=
          hcm
      _ = (16 * τ) ^ (m * τ) * (s * n * 4 ^ m * (m * τ + 1)) := by ring
  have hnle : n ≤ (m * (2 * τ + 1) + 1) ^ m := by
    rw [hn, hh]
    exact nSmall_le_pow _ m
  calc τ ^ (m * τ) ≤ s * n * 4 ^ m * (m * τ + 1) := hfin
    _ ≤ s * (m * (2 * τ + 1) + 1) ^ m * 4 ^ m * (m * τ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnle))
    _ = s * (4 * (m * (2 * τ + 1) + 1)) ^ m * (m * τ + 1) := by rw [mul_pow]; ring

/-- **Explicit unconditional lower bound.** Fix `τ ≥ 1`, `m ≥ 1`, `b ≥ 1`, and take trail length
`h = 2 τ` and alphabet size `c = (4 τ)^{2 τ}`. Every homogeneous depth-4 circuit `Φ` computing
`P_{m,c,h,b}` over any field, with no restriction on bottom degree, bottom support, or product
fan-in, satisfies
`size Φ ≥ b^{τ+1}` or `τ^{m τ} ≤ size Φ · (4 (m (2 τ + 1) + 1))^m · (m τ + 1)`. -/
theorem ksHard_explicit_lb {τ m b d : ℕ} (hτ : 1 ≤ τ) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (Φ : D4Circuit F (KSVar m ((4 * τ) ^ (2 * τ)) (2 * τ) × Fin b)) (hΦ : Φ.IsHomog d)
    (heval : Φ.eval = ksHard F m ((4 * τ) ^ (2 * τ)) (2 * τ) b) :
    b ^ (τ + 1) ≤ Φ.size ∨
      τ ^ (m * τ) ≤ Φ.size * (4 * (m * (2 * τ + 1) + 1)) ^ m * (m * τ + 1) := by
  by_cases hsize : b ^ (τ + 1) ≤ Φ.size
  · exact Or.inl hsize
  · refine Or.inr (ks_explicit_arith hτ hm rfl rfl fun ℓ hℓ => ?_)
    exact (ksHard_size_dichotomy F (Nat.one_le_pow _ _ (by omega)) hb Φ hΦ heval τ ℓ hℓ).resolve_left
      hsize

/-! ## Section 10: Super-polynomial separation -/

/-- Number of variables of the `τ`-th hard polynomial
`P_τ = P_{τ, (4τ)^{2τ}, 2τ, τ^τ}`. -/
def ksN (τ : ℕ) : ℕ :=
  τ * ((4 * τ) ^ (2 * τ) * (2 * τ + 1)) * τ ^ τ

/-- `ksN τ` is the number of variables of `P_τ`. -/
theorem card_ksHardSeqVar (τ : ℕ) :
    Fintype.card (KSVar τ ((4 * τ) ^ (2 * τ)) (2 * τ) × Fin (τ ^ τ)) = ksN τ := by
  rw [card_ksHardVar, ksN]

/-- `ksN τ ≤ τ^{5 τ + 3}` for `τ ≥ 4`. -/
theorem ksN_le (τ : ℕ) (hτ : 4 ≤ τ) : ksN τ ≤ τ ^ (5 * τ + 3) := by
  have h1 : (4 * τ) ^ (2 * τ) ≤ τ ^ (4 * τ) := by
    calc (4 * τ) ^ (2 * τ) ≤ (τ ^ 2) ^ (2 * τ) := Nat.pow_le_pow_left (by nlinarith) _
      _ = τ ^ (4 * τ) := by rw [← pow_mul]; ring_nf
  have h2 : 2 * τ + 1 ≤ τ ^ 2 := by nlinarith
  calc ksN τ = τ * ((4 * τ) ^ (2 * τ) * (2 * τ + 1)) * τ ^ τ := rfl
    _ ≤ τ * (τ ^ (4 * τ) * τ ^ 2) * τ ^ τ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2))
    _ = τ ^ (5 * τ + 3) := by ring

/-- **Super-polynomial lower bound.** For every exponent `k` and every `τ ≥ 8 k + 16`, every
homogeneous depth-4 circuit computing `P_τ` (over any field, with no bottom-degree, bottom-support
or fan-in restriction) has size strictly greater than `N^k`, where `N = ksN τ` is the number of
variables of `P_τ`. Since `P_τ` has a read-once formula with `N` leaves, this separates
read-once `ΠΣΠΣ` formulas (hence `VP`) from homogeneous `ΣΠΣΠ` circuits of polynomial size. -/
theorem ksHard_superpoly (k τ : ℕ) (hτ : 8 * k + 16 ≤ τ)
    (Φ : D4Circuit F (KSVar τ ((4 * τ) ^ (2 * τ)) (2 * τ) × Fin (τ ^ τ))) {d : ℕ}
    (hΦ : Φ.IsHomog d) (heval : Φ.eval = ksHard F τ ((4 * τ) ^ (2 * τ)) (2 * τ) (τ ^ τ)) :
    ksN τ ^ k < Φ.size := by
  have hτ1 : 1 ≤ τ := by omega
  have hτ2 : 1 < τ := by omega
  have hNk : ksN τ ^ k ≤ τ ^ ((5 * τ + 3) * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (ksN_le τ (by omega)) _
  rcases ksHard_explicit_lb F hτ1 hτ1 (Nat.one_le_pow _ _ (by omega)) Φ hΦ heval with h1 | h2
  · have hexp : (5 * τ + 3) * k < τ * (τ + 1) := by nlinarith
    calc ksN τ ^ k ≤ τ ^ ((5 * τ + 3) * k) := hNk
      _ < τ ^ (τ * (τ + 1)) := Nat.pow_lt_pow_right hτ2 hexp
      _ = (τ ^ τ) ^ (τ + 1) := by rw [pow_mul]
      _ ≤ Φ.size := h1
  · by_contra hcon
    push Not at hcon
    have hM1 : 4 * (τ * (2 * τ + 1) + 1) ≤ τ ^ 3 := by nlinarith
    have hM2 : τ * τ + 1 ≤ τ ^ 3 := by nlinarith
    have hM : (4 * (τ * (2 * τ + 1) + 1)) ^ τ * (τ * τ + 1) ≤ τ ^ (3 * τ + 3) := by
      calc (4 * (τ * (2 * τ + 1) + 1)) ^ τ * (τ * τ + 1) ≤ (τ ^ 3) ^ τ * τ ^ 3 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hM1 _) hM2
        _ = τ ^ (3 * τ + 3) := by rw [← pow_mul, ← pow_add]
    have hexp : (5 * τ + 3) * k + (3 * τ + 3) < τ * τ := by nlinarith
    have : τ ^ (τ * τ) ≤ τ ^ ((5 * τ + 3) * k + (3 * τ + 3)) := by
      calc τ ^ (τ * τ) ≤ Φ.size * (4 * (τ * (2 * τ + 1) + 1)) ^ τ * (τ * τ + 1) := h2
        _ = Φ.size * ((4 * (τ * (2 * τ + 1) + 1)) ^ τ * (τ * τ + 1)) := by ring
        _ ≤ τ ^ ((5 * τ + 3) * k) * τ ^ (3 * τ + 3) := Nat.mul_le_mul (hcon.trans hNk) hM
        _ = τ ^ ((5 * τ + 3) * k + (3 * τ + 3)) := by rw [← pow_add]
    exact absurd this (not_le.mpr (Nat.pow_lt_pow_right hτ2 hexp))

end PNP.KumarSarafHomogDepth4IMMLowerBound
