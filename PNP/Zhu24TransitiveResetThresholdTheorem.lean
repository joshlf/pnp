/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Zhu24SyncLinearConeCore
import PNP.Zhu24RystsovDigraphGrowthCore

/-!
# Zhu (`2024`): The Quadratic Reset Threshold Bound `2n² - 7n + 7` for `ST` Automata

This module formalizes Section 3.2 and the main theorem of Yinfeng Zhu, *A Quadratic Upper Bound
on the Reset Thresholds of Synchronizing Automata Containing a Transitive Permutation Group*,
44th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer
Science (*FSTTCS 2024*), LIPIcs Vol. 323, Art. 34, pp. 34:1–34:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34`, `https://doi.org/10.48550/arXiv.2407.08135`):

1. **Defect, excluded and duplicate states (`Section 1`):** `defect δ w = |Q| - |Q.w|`; a letter
   `b` of defect `1` has a unique excluded state and a unique duplicate state, and
   `k_b = 1_{dupl(b)} - 1_{excl(b)}` (`exists_excl_dupl`).
2. **Rystsov digraphs of an automaton and Lemma 24 (`Section 2`):** `rystsovArc δ A i` is the
   arc set `E_i = {(excl(w), dupl(w)) : w ∈ Σ₁ A^{≤ i}}`, and `zhu24_lemma24` shows that
   `(Γ_0, Γ_1, …)` is the `A`-growth of `Γ_0`, uniformly for the same letter set `A ⊆ Σ₀` that
   generates the transitive group.
3. **Proposition 25 (`Section 3`):** when every letter has defect at most `1`,
   `T_i = {-χ_e : e ∈ E_i}`; directed cycles through every arc give `cone(T_m) = span(T_m)`,
   hence `K_m = K_∞` as soon as `sc(Γ_m) = sc(Γ_∞)`, and `dim K_∞ = n - d` with
   `d = |SCC(Γ_∞)|`. `zhu24_prop25` is the printed bound and `zhu24_prop25_sharp` the sharpened
   bound `len(K) ≤ n - 1` when `dim K_∞ = n/2`.
4. **Theorem 4 (`Section 4`):** `zhu24_theorem4`: every synchronizing `n`-state automaton
   containing a transitive permutation group and whose letters have defect at most `1` satisfies
   `rt ≤ 2n² - 7n + 7`. The proof is uniform in `n ≥ 1`: for `n ≥ 3` every nonempty proper subset
   is `(2n - 3)`-extensible (`zhu24_extensible_two_n_sub_three`, using the sharpened bound when
   `dim K_∞ = n/2`), and for `n ≤ 2` the extension method needs no extension step at all; no
   appeal to computer enumeration of small automata is made.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.Zhu24TransitiveResetThresholdTheorem

open PNP.Moore56SequentialMachineCore
open PNP.Zhu24SyncLinearConeCore
open PNP.Zhu24RystsovDigraphGrowthCore

/-! ## Section 1: Defect, Excluded States, and Duplicate States -/

section Defect

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- The defect `|Q| - |Q.w|` of a word `w`. -/
def defect (δ : Q → α → Q) (w : List α) : ℕ :=
  Fintype.card Q - (Finset.univ.image (fun q => runW δ q w)).card

/-- A letter of defect `1`: its image misses exactly one state. -/
def IsDefectOne (δ : Q → α → Q) (b : α) : Prop := defect δ [b] = 1

/-- Every letter has defect at most `1` (`Σ = Σ₀ ∪ Σ₁`): the image of each letter contains at
least `n - 1` states. -/
def DefectLeOne (δ : Q → α → Q) : Prop := ∀ a : α, defect δ [a] ≤ 1

/-- A letter acts as a permutation iff it has defect `0`. -/
theorem isPermLetter_iff_defect_zero (δ : Q → α → Q) (a : α) :
    IsPermLetter δ a ↔ defect δ [a] = 0 := by
  have hle : (Finset.univ.image (fun q => runW δ q [a])).card ≤ Fintype.card Q :=
    Finset.card_le_univ _
  constructor
  · intro h
    have hinj : Function.Injective (fun q => runW δ q [a]) := h
    unfold defect
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.sub_self]
  · intro h
    unfold defect at h
    have hcard : (Finset.univ.image (fun q => runW δ q [a])).card =
        (Finset.univ : Finset Q).card := by
      rw [Finset.card_univ]
      omega
    have hinj := Finset.card_image_iff.mp hcard
    intro p q hpq
    exact hinj (Finset.mem_coe.mpr (Finset.mem_univ p)) (Finset.mem_coe.mpr (Finset.mem_univ q))
      hpq

/-- Under `Σ = Σ₀ ∪ Σ₁`, a letter that is not a permutation has defect `1`. -/
theorem isDefectOne_of_not_perm (δ : Q → α → Q) (hdef : DefectLeOne δ) {b : α}
    (hb : ¬ IsPermLetter δ b) : IsDefectOne δ b := by
  have h0 : defect δ [b] ≠ 0 := fun h => hb ((isPermLetter_iff_defect_zero δ b).mpr h)
  have h1 := hdef b
  unfold IsDefectOne
  omega

/-- A letter of defect `1` is not a permutation. -/
theorem not_perm_of_isDefectOne (δ : Q → α → Q) {b : α} (hb : IsDefectOne δ b) :
    ¬ IsPermLetter δ b := by
  intro h
  have h0 := (isPermLetter_iff_defect_zero δ b).mp h
  unfold IsDefectOne at hb
  omega

/-- `IsExcl δ w p`: `p` is an excluded state of `w`, i.e. `p ∉ Q.w`. -/
def IsExcl (δ : Q → α → Q) (w : List α) (p : Q) : Prop := ∀ r, runW δ r w ≠ p

/-- `IsDupl δ w q`: `q` is a duplicate state of `w`, i.e. `|q.w⁻¹| > 1`. -/
def IsDupl (δ : Q → α → Q) (w : List α) (q : Q) : Prop := 1 < (preim δ w {q}).card

/-- **Structure of a letter of defect `1`.** There are distinct states `e = excl(b)` and
`d = dupl(b)` with `k_b = 1_d - 1_e`: exactly one state has no preimage, exactly one has two
preimages, and all others have exactly one. -/
theorem exists_excl_dupl (δ : Q → α → Q) {b : α} (hb : IsDefectOne δ b) :
    ∃ e d : Q, e ≠ d ∧ IsExcl δ [b] e ∧ IsDupl δ [b] d ∧ kvec δ [b] = ind {d} - ind {e} := by
  classical
  have hIle : (Finset.univ.image (fun q => runW δ q [b])).card ≤ Fintype.card Q :=
    Finset.card_le_univ _
  have hIcard : (Finset.univ.image (fun q => runW δ q [b])).card + 1 = Fintype.card Q := by
    have h1 : Fintype.card Q - (Finset.univ.image (fun q => runW δ q [b])).card = 1 := hb
    omega
  have hcompl : (Finset.univ \ Finset.univ.image (fun q => runW δ q [b])).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.image (fun q => runW δ q [b])))
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcompl
  have heI : e ∉ Finset.univ.image (fun q => runW δ q [b]) := by
    have h1 : e ∈ Finset.univ \ Finset.univ.image (fun q => runW δ q [b]) := by
      rw [he]
      exact Finset.mem_singleton_self e
    exact (Finset.mem_sdiff.mp h1).2
  have hI_of_ne : ∀ x, x ≠ e → x ∈ Finset.univ.image (fun q => runW δ q [b]) := by
    intro x hx
    by_contra hxI
    have h1 : x ∈ Finset.univ \ Finset.univ.image (fun q => runW δ q [b]) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩
    rw [he] at h1
    exact hx (Finset.mem_singleton.mp h1)
  have hninj : ¬ Function.Injective (fun q => runW δ q [b]) := by
    intro hinj
    have h1 : (Finset.univ.image (fun q => runW δ q [b])).card = Fintype.card Q := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    omega
  have hcol : ∃ r r', r ≠ r' ∧ runW δ r [b] = runW δ r' [b] := by
    by_contra hno
    exact hninj (fun r r' h => by
      by_contra hne
      exact hno ⟨r, r', hne, h⟩)
  obtain ⟨r, r', hrr', hcol⟩ := hcol
  have hdI : runW δ r [b] ∈ Finset.univ.image (fun q => runW δ q [b]) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have hed : e ≠ runW δ r [b] := fun h => heI (h ▸ hdI)
  have hg2 : 2 ≤ (preim δ [b] {runW δ r [b]}).card :=
    two_le_card_of_mem_ne (x := r) (y := r')
      (mem_preim.mpr (Finset.mem_singleton_self _))
      (mem_preim.mpr (Finset.mem_singleton.mpr hcol.symm)) hrr'
  have hg1 : ∀ i, i ≠ e → 1 ≤ (preim δ [b] {i}).card := by
    intro i hi
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hI_of_ne i hi)
    exact Finset.card_pos.mpr ⟨s, mem_preim.mpr (Finset.mem_singleton.mpr hs)⟩
  have hsum : ∑ i, ((preim δ [b] {i}).card : ℚ) = (Fintype.card Q : ℚ) := by
    have h := card_preim_eq_sum δ [b] Finset.univ
    rw [preim_univ, Finset.card_univ] at h
    rw [h, Nat.cast_sum]
  have hL : ∀ i ∈ (Finset.univ : Finset Q),
      (1 - ind {e} i + ind {runW δ r [b]} i : ℚ) ≤ ((preim δ [b] {i}).card : ℚ) := by
    intro i _
    by_cases hie : i = e
    · have hid : i ≠ runW δ r [b] := fun h => hed (hie.symm.trans h)
      have hnn : (0 : ℚ) ≤ ((preim δ [b] {i}).card : ℚ) := Nat.cast_nonneg _
      simp only [ind, Finset.mem_singleton, hie, hid, ↓reduceIte]
      rw [hie] at hid
      simp only [hid, ↓reduceIte]
      rw [hie] at hnn
      linarith
    · by_cases hid : i = runW δ r [b]
      · have h2 : (2 : ℚ) ≤ ((preim δ [b] {i}).card : ℚ) := by
          rw [hid]
          exact_mod_cast hg2
        simp only [ind, Finset.mem_singleton, hie, hid, ↓reduceIte]
        have hde : runW δ r [b] ≠ e := fun h => hed h.symm
        simp only [hde, ↓reduceIte]
        rw [hid] at h2
        linarith
      · have h1 : (1 : ℚ) ≤ ((preim δ [b] {i}).card : ℚ) := by
          exact_mod_cast hg1 i hie
        simp only [ind, Finset.mem_singleton, hie, hid, ↓reduceIte]
        linarith
  have hLsum : ∑ i, (1 - ind {e} i + ind {runW δ r [b]} i : ℚ) = (Fintype.card Q : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind, sum_ind, Finset.sum_const,
      Finset.card_univ, Finset.card_singleton, Finset.card_singleton, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have heq := (Finset.sum_eq_sum_iff_of_le hL).mp (hLsum.trans hsum.symm)
  refine ⟨e, runW δ r [b], hed, ?_, ?_, ?_⟩
  · intro s hs
    exact heI (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
  · exact hg2
  · funext i
    rw [kvec_apply, ← heq i (Finset.mem_univ i), Pi.sub_apply]
    ring

/-- The excluded state of a letter of defect `1` is unique. -/
theorem eq_excl_of_isExcl (δ : Q → α → Q) {b : α} {e d : Q}
    (hk : kvec δ [b] = ind {d} - ind {e}) {p : Q} (hp : IsExcl δ [b] p) : p = e := by
  by_contra hne
  have h0 : preim δ [b] {p} = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨r, hr⟩
    exact hp r (Finset.mem_singleton.mp (mem_preim.mp hr))
  have h1 := congrFun hk p
  rw [kvec_apply, h0, Finset.card_empty] at h1
  simp only [Pi.sub_apply, ind, Finset.mem_singleton, hne, ↓reduceIte] at h1
  split_ifs at h1 <;> norm_num at h1

/-- The duplicate state of a letter of defect `1` is unique. -/
theorem eq_dupl_of_isDupl (δ : Q → α → Q) {b : α} {e d : Q}
    (hk : kvec δ [b] = ind {d} - ind {e}) {q : Q} (hq : IsDupl δ [b] q) : q = d := by
  by_contra hne
  have h1 := congrFun hk q
  rw [kvec_apply] at h1
  have hq' : 2 ≤ (preim δ [b] {q}).card := hq
  have h2 : (2 : ℚ) ≤ ((preim δ [b] {q}).card : ℚ) := by exact_mod_cast hq'
  simp only [Pi.sub_apply, ind, Finset.mem_singleton, hne, ↓reduceIte] at h1
  split_ifs at h1 <;> linarith

/-- `excl(b u) = excl(b).u` for a word `u` over permutation letters. -/
theorem isExcl_cons_run (δ : Q → α → Q) {A : Set α} (hA : ∀ a ∈ A, IsPermLetter δ a) (b : α)
    {u : List α} (hu : WordIn A u) (p : Q) :
    IsExcl δ (b :: u) (runW δ p u) ↔ IsExcl δ [b] p := by
  have hinj := runW_injective δ hA hu
  constructor
  · intro h r hr
    apply h r
    change runW δ (δ r b) u = runW δ p u
    rw [show δ r b = p from hr]
  · intro h r hr
    exact h r (hinj hr)

/-- The preimage of `q.u` under `b u` is the preimage of `q` under `b`, for a word `u` over
permutation letters. -/
theorem preim_cons_run (δ : Q → α → Q) {A : Set α} (hA : ∀ a ∈ A, IsPermLetter δ a) (b : α)
    {u : List α} (hu : WordIn A u) (q : Q) :
    preim δ (b :: u) {runW δ q u} = preim δ [b] {q} := by
  have hinj := runW_injective δ hA hu
  ext r
  simp only [mem_preim, Finset.mem_singleton, runW_cons, runW_nil]
  exact ⟨fun h => hinj h, fun h => by rw [h]⟩

/-- `dupl(b u) = dupl(b).u` for a word `u` over permutation letters. -/
theorem isDupl_cons_run (δ : Q → α → Q) {A : Set α} (hA : ∀ a ∈ A, IsPermLetter δ a) (b : α)
    {u : List α} (hu : WordIn A u) (q : Q) :
    IsDupl δ (b :: u) (runW δ q u) ↔ IsDupl δ [b] q := by
  unfold IsDupl
  rw [preim_cons_run δ hA b hu q]

/-- `k_{b u} = 1_{dupl(b).u} - 1_{excl(b).u}` for a letter `b` of defect `1` and a word `u` over
permutation letters. -/
theorem kvec_cons_word (δ : Q → α → Q) {A : Set α} (hA : ∀ a ∈ A, IsPermLetter δ a) {b : α}
    {e d : Q} (hk : kvec δ [b] = ind {d} - ind {e}) {u : List α} (hu : WordIn A u) :
    kvec δ (b :: u) = ind {runW δ d u} - ind {runW δ e u} := by
  have hinj := runW_injective δ hA hu
  have hsurj : Function.Surjective (fun q => runW δ q u) :=
    Finite.injective_iff_surjective.mp hinj
  funext i
  obtain ⟨j, rfl⟩ := hsurj i
  have h1 := congrFun hk j
  rw [kvec_apply] at h1
  change kvec δ (b :: u) (runW δ j u) = _
  rw [kvec_apply, preim_cons_run δ hA b hu j, h1]
  simp only [Pi.sub_apply, ind, Finset.mem_singleton, hinj.eq_iff]

end Defect

/-! ## Section 2: Rystsov Digraphs of an Automaton and Lemma 24 -/

section Rystsov

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- The arc set `E_i = {(excl(w), dupl(w)) : w ∈ Σ₁ A^{≤ i}}` of the `i`-th Rystsov digraph
`Γ_i` of an automaton with respect to the letter set `A`. -/
def rystsovArc (δ : Q → α → Q) (A : Set α) (i : ℕ) (p q : Q) : Prop :=
  ∃ (b : α) (u : List α), IsDefectOne δ b ∧ WordIn A u ∧ u.length ≤ i ∧
    IsExcl δ (b :: u) p ∧ IsDupl δ (b :: u) q

/-- The arc set `E_0 = {(excl(b), dupl(b)) : b ∈ Σ₁}` of the base Rystsov digraph. -/
def rystsovBase (δ : Q → α → Q) (p q : Q) : Prop :=
  ∃ b : α, IsDefectOne δ b ∧ IsExcl δ [b] p ∧ IsDupl δ [b] q

/-- `E_0` is the base Rystsov digraph (it does not depend on `A`). -/
theorem rystsovArc_zero (δ : Q → α → Q) (A : Set α) (p q : Q) :
    rystsovArc δ A 0 p q ↔ rystsovBase δ p q := by
  constructor
  · rintro ⟨b, u, hb, _, hlen, he, hd⟩
    have hu : u = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    rw [hu] at he hd
    exact ⟨b, hb, he, hd⟩
  · rintro ⟨b, hb, he, hd⟩
    exact ⟨b, [], hb, wordIn_nil A, le_rfl, he, hd⟩

/-- **Lemma 24.** For a set `A` of permutation letters, the sequence `(Γ_0, Γ_1, …)` of Rystsov
digraphs is the `A`-growth of `Γ_0`: `excl(w a) = excl(w).a` and `dupl(w a) = dupl(w).a` for
every `a ∈ A`. -/
theorem zhu24_lemma24 (δ : Q → α → Q) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a) (i : ℕ)
    (p q : Q) : rystsovArc δ A i p q ↔ growth δ A (rystsovBase δ) i p q := by
  rw [growth_iff_word]
  constructor
  · rintro ⟨b, u, hb, hu, hlen, he, hd⟩
    have hsurj : Function.Surjective (fun q => runW δ q u) :=
      Finite.injective_iff_surjective.mp (runW_injective δ hA hu)
    obtain ⟨p₀, rfl⟩ := hsurj p
    obtain ⟨q₀, rfl⟩ := hsurj q
    exact ⟨u, hu, hlen, p₀, q₀,
      ⟨b, hb, (isExcl_cons_run δ hA b hu p₀).mp he, (isDupl_cons_run δ hA b hu q₀).mp hd⟩,
      rfl, rfl⟩
  · rintro ⟨u, hu, hlen, p₀, q₀, ⟨b, hb, he, hd⟩, rfl, rfl⟩
    exact ⟨b, u, hb, hu, hlen, (isExcl_cons_run δ hA b hu p₀).mpr he,
      (isDupl_cons_run δ hA b hu q₀).mpr hd⟩

/-- Lemma 24 in recursive form: `E_{i+1} = E_i ∪ E_i.A`. -/
theorem zhu24_lemma24_succ (δ : Q → α → Q) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (i : ℕ) (x y : Q) :
    rystsovArc δ A (i + 1) x y ↔ rystsovArc δ A i x y ∨
      ∃ a ∈ A, ∃ p q, rystsovArc δ A i p q ∧ x = δ p a ∧ y = δ q a := by
  rw [zhu24_lemma24 δ A hA (i + 1) x y, zhu24_lemma24 δ A hA i x y]
  constructor
  · rintro (h | ⟨a, ha, p, q, hpq, hx, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, p, q, (zhu24_lemma24 δ A hA i p q).mpr hpq, hx, hy⟩
  · rintro (h | ⟨a, ha, p, q, hpq, hx, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, p, q, (zhu24_lemma24 δ A hA i p q).mp hpq, hx, hy⟩

/-- The base Rystsov digraph is loop-free: `excl(b) ≠ dupl(b)`. -/
theorem rystsovBase_irrefl (δ : Q → α → Q) (v : Q) : ¬ rystsovBase δ v v := by
  rintro ⟨b, hb, he, hd⟩
  obtain ⟨e, d, hed, _, _, hk⟩ := exists_excl_dupl δ hb
  exact hed ((eq_excl_of_isExcl δ hk he).symm.trans (eq_dupl_of_isDupl δ hk hd))

/-- A synchronizing automaton with at least two states whose letters have defect at most `1`
has a letter of defect `1`, so its base Rystsov digraph has an arc. -/
theorem rystsovBase_nonempty (δ : Q → α → Q) (hsync : IsSynchronizing δ) (hdef : DefectLeOne δ)
    (hn : 2 ≤ Fintype.card Q) : ∃ p q, rystsovBase δ p q := by
  obtain ⟨a, p, p', hne, heq⟩ := exists_collision_of_synchronizing δ hsync hn
  have ha : ¬ IsPermLetter δ a := fun h => hne (h heq)
  have hb := isDefectOne_of_not_perm δ hdef ha
  obtain ⟨e, d, _, he, hd, _⟩ := exists_excl_dupl δ hb
  exact ⟨e, d, a, hb, he, hd⟩

end Rystsov

/-! ## Section 3: Proposition 25 — Linear Bounds on `len(K)` -/

section Prop25

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- The set `{-χ_e : e ∈ E}` of negated incidence vectors of the arcs of a digraph. -/
def negChiSet (E : Q → Q → Prop) : Set (Q → ℚ) := {x | ∃ p q, E p q ∧ x = -chi p q}

/-- The span of the negated incidence vectors is the arc space `L(Γ)`. -/
theorem span_negChiSet (E : Q → Q → Prop) : Submodule.span ℚ (negChiSet E) = arcSpace E := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, hpq, rfl⟩
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨p, q, hpq, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, hpq, rfl⟩
    have h1 : -chi p q ∈ Submodule.span ℚ (negChiSet E) :=
      Submodule.subset_span ⟨p, q, hpq, rfl⟩
    have h2 := Submodule.neg_mem _ h1
    rwa [neg_neg] at h2

/-- Along a directed path from `a` to `b`, the negated incidence vectors of the arcs sum to
`-χ_{(a,b)}`, which therefore lies in the cone they generate. -/
theorem neg_chi_mem_coneSet_of_reach {E : Q → Q → Prop} {a b : Q}
    (h : Relation.ReflTransGen E a b) : -chi a b ∈ coneSet (negChiSet E) := by
  induction h with
  | refl =>
    rw [chi_self, neg_zero]
    exact zero_mem_coneSet _
  | @tail b c _ hbc ih =>
    rw [← chi_trans a b c, neg_add]
    exact add_mem_coneSet ih (subset_coneSet _ ⟨b, c, hbc, rfl⟩)

/-- If every arc lies on a directed cycle, then `cone{-χ_e} = span{-χ_e} = L(Γ)`: the return
path of an arc `(p, q)` expresses `+χ_{(p,q)}` as a sum of negated incidence vectors. -/
theorem coneSet_negChiSet_eq (E : Q → Q → Prop)
    (hcyc : ∀ p q, E p q → Relation.ReflTransGen E q p) :
    coneSet (negChiSet E) = (arcSpace E : Set (Q → ℚ)) := by
  rw [← span_negChiSet]
  apply coneSet_eq_span_of_neg
  rintro x ⟨p, q, hpq, rfl⟩
  rw [neg_neg, chi_symm q p]
  exact neg_chi_mem_coneSet_of_reach (hcyc p q hpq)

variable (δ : Q → α → Q) (A : Set α)

/-- **`T_i = {-χ_e : e ∈ E_i}`.** When every letter has defect at most `1` and `A` consists of
permutation letters, the vectors of `T_i` are exactly the negated incidence vectors of the arcs
of the `i`-th Rystsov digraph. -/
theorem mem_Tseq_iff (hA : ∀ a ∈ A, IsPermLetter δ a) (hdef : DefectLeOne δ) (i : ℕ)
    (x : Q → ℚ) :
    x ∈ Tseq δ A i ↔ ∃ p q, growth δ A (rystsovBase δ) i p q ∧ x = -chi p q := by
  constructor
  · rintro ⟨b, u, hb, hu, hlen, rfl⟩
    have hb1 := isDefectOne_of_not_perm δ hdef hb
    obtain ⟨e, d, _, he, hd, hk⟩ := exists_excl_dupl δ hb1
    refine ⟨runW δ e u, runW δ d u,
      growth_iff_word.mpr ⟨u, hu, hlen, e, d, ⟨b, hb1, he, hd⟩, rfl, rfl⟩, ?_⟩
    rw [kvec_cons_word δ hA hk hu, chi, neg_sub]
  · rintro ⟨p, q, hpq, rfl⟩
    obtain ⟨u, hu, hlen, p₀, q₀, ⟨b, hb1, he, hd⟩, rfl, rfl⟩ := growth_iff_word.mp hpq
    obtain ⟨e, d, _, _, _, hk⟩ := exists_excl_dupl δ hb1
    have hp₀ := eq_excl_of_isExcl δ hk he
    have hq₀ := eq_dupl_of_isDupl δ hk hd
    refine ⟨b, u, not_perm_of_isDefectOne δ hb1, hu, hlen, ?_⟩
    rw [kvec_cons_word δ hA hk hu, hp₀, hq₀, chi, neg_sub]

/-- Set form of `T_i = {-χ_e : e ∈ E_i}`. -/
theorem Tseq_eq_negChiSet (hA : ∀ a ∈ A, IsPermLetter δ a) (hdef : DefectLeOne δ) (i : ℕ) :
    Tseq δ A i = negChiSet (growth δ A (rystsovBase δ) i) :=
  Set.ext (mem_Tseq_iff δ A hA hdef i)

/-- `T_∞ = {-χ_e : e ∈ E_∞}`. -/
theorem Tinf_eq_negChiSet (hA : ∀ a ∈ A, IsPermLetter δ a) (hdef : DefectLeOne δ) :
    Tinf δ A = negChiSet (growthInf δ A (rystsovBase δ)) := by
  ext x
  constructor
  · rintro ⟨b, u, hb, hu, rfl⟩
    obtain ⟨p, q, hpq, hx⟩ :=
      (mem_Tseq_iff δ A hA hdef u.length _).mp ⟨b, u, hb, hu, le_rfl, rfl⟩
    exact ⟨p, q, ⟨_, hpq⟩, hx⟩
  · rintro ⟨p, q, ⟨i, hpq⟩, rfl⟩
    exact Tseq_subset_Tinf δ A i ((mem_Tseq_iff δ A hA hdef i _).mpr ⟨p, q, hpq, rfl⟩)

/-- For a transitive group and letters of defect at most `1`, `K_∞ = L(Γ_∞)`. -/
theorem Kinf_eq_arcSpace (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A)
    (hdef : DefectLeOne δ) :
    Kinf δ A = (arcSpace (growthInf δ A (rystsovBase δ)) : Set (Q → ℚ)) := by
  rw [Kinf, Tinf_eq_negChiSet δ A hA hdef]
  exact coneSet_negChiSet_eq _ (fun p q hpq => zhu24_lemma15_arc δ A hA htrans _ hpq)

/-- `dim(K_∞) = dim L(Γ_∞)`. -/
theorem dimKinf_eq_finrank_arcSpace (hA : ∀ a ∈ A, IsPermLetter δ a) (hdef : DefectLeOne δ) :
    dimKinf δ A = Module.finrank ℚ (arcSpace (growthInf δ A (rystsovBase δ))) := by
  unfold dimKinf
  rw [Tinf_eq_negChiSet δ A hA hdef, span_negChiSet]

/-- **`dim(K_∞) = n - d`**, where `d = |SCC(Γ_∞)|` is the number of strongly connected components
of the limit Rystsov digraph. -/
theorem dimKinf_add_card_sccSet (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A)
    (hdef : DefectLeOne δ) :
    dimKinf δ A + (sccSet (growthInf δ A (rystsovBase δ))).card = Fintype.card Q := by
  rw [dimKinf_eq_finrank_arcSpace δ A hA hdef]
  have h := finrank_arcSpace (growthInf δ A (rystsovBase δ))
  have hw : wccSet (growthInf δ A (rystsovBase δ)) = sccSet (growthInf δ A (rystsovBase δ)) :=
    relClasses_congr (zhu24_lemma15 δ A hA htrans _)
  rw [hw] at h
  exact h

/-- **`K_m = K_∞` once `sc(Γ_m) = sc(Γ_∞)`.** Then every arc of `Γ_m` lies on a directed cycle of
`Γ_m`, so `cone(T_m) = span(T_m) = L(Γ_m) = L(Γ_∞) = K_∞`; hence `len(K) ≤ m`. -/
theorem lenK_le_of_SC (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A)
    (hdef : DefectLeOne δ) (m : ℕ)
    (hsc : ∀ u v, SC (growthInf δ A (rystsovBase δ)) u v →
      SC (growth δ A (rystsovBase δ) m) u v) : lenK δ A ≤ m := by
  have hcyc : ∀ p q, growth δ A (rystsovBase δ) m p q →
      Relation.ReflTransGen (growth δ A (rystsovBase δ) m) q p := fun p q hpq =>
    (hsc p q ⟨Relation.ReflTransGen.single ⟨m, hpq⟩,
      zhu24_lemma15_arc δ A hA htrans _ ⟨m, hpq⟩⟩).2
  have hWC : ∀ u v, WC (growth δ A (rystsovBase δ) m) u v ↔
      WC (growthInf δ A (rystsovBase δ)) u v := fun u v =>
    ⟨WC_mono (fun _ _ h => ⟨m, h⟩),
      fun h => SC_le_WC (hsc u v ((zhu24_lemma15 δ A hA htrans _ u v).mp h))⟩
  rw [lenK_le_iff, Kinf_eq_arcSpace δ A hA htrans hdef, Kseq, Tseq_eq_negChiSet δ A hA hdef m,
    coneSet_negChiSet_eq _ hcyc, arcSpace_congr hWC]

/-- With at most one state every letter is a permutation, so `len(K) = 0`. -/
theorem lenK_eq_zero_of_card_le_one (h : Fintype.card Q ≤ 1) : lenK δ A = 0 := by
  have hperm : ∀ b : α, IsPermLetter δ b := fun b p q _ => Fintype.card_le_one_iff.mp h p q
  have hT : Tseq δ A 0 = Tinf δ A := by
    apply Set.Subset.antisymm (Tseq_subset_Tinf δ A 0)
    rintro x ⟨b, u, hb, _, _⟩
    exact absurd (hperm b) hb
  exact Nat.le_zero.mp ((lenK_le_iff δ A 0).mpr (by rw [Kseq, hT, Kinf]))

/-- **Case analysis behind Proposition 25.** Let `d = |SCC(Γ_∞)|` for an `ST` automaton with at
least two states whose letters have defect at most `1`. Either `d ≤ n/3` and
`len(K) ≤ 2n - 3d - 1` (Lemma 22), or `n = 2d` and `len(K) ≤ n - 1` (sharpened Lemma 21). -/
theorem zhu24_lenK_cases (hST : IsST δ A) (hdef : DefectLeOne δ) (hn : 2 ≤ Fintype.card Q) :
    (3 * (sccSet (growthInf δ A (rystsovBase δ))).card ≤ Fintype.card Q ∧
      lenK δ A ≤ 2 * Fintype.card Q - 3 * (sccSet (growthInf δ A (rystsovBase δ))).card - 1) ∨
    (Fintype.card Q = 2 * (sccSet (growthInf δ A (rystsovBase δ))).card ∧
      lenK δ A ≤ Fintype.card Q - 1) := by
  have hA := hST.perm
  have htrans := hST.trans
  have hne := rystsovBase_nonempty δ hST.sync hdef hn
  have hirr := rystsovBase_irrefl δ
  by_cases h3 : 3 * (sccSet (growthInf δ A (rystsovBase δ))).card ≤ Fintype.card Q
  · exact Or.inl ⟨h3, lenK_le_of_SC δ A hA htrans hdef _
      (fun u v h => (zhu24_lemma22 δ A hA htrans _ hirr h3 u v).mpr h)⟩
  · right
    have h3' : Fintype.card Q < 3 * (sccSet (growthInf δ A (rystsovBase δ))).card := by omega
    refine ⟨?_, lenK_le_of_SC δ A hA htrans hdef _
      (fun u v h => (zhu24_lemma21_sharp δ A hA htrans _ hirr hne h3' u v).mpr h)⟩
    obtain ⟨p, q, hpq⟩ := hne
    have hn' := card_eq_sccSet_mul δ A hA htrans (rystsovBase δ) p
    have hpq' : growthInf δ A (rystsovBase δ) p q := ⟨0, hpq⟩
    have hpne : p ≠ q := fun e => hirr q (by rw [e] at hpq; exact hpq)
    have hq : q ∈ relClass (SC (growthInf δ A (rystsovBase δ))) p :=
      mem_relClass.mpr ⟨Relation.ReflTransGen.single hpq',
        zhu24_lemma15_arc δ A hA htrans _ hpq'⟩
    have h2 := two_le_card_of_mem_ne (self_mem_relClass (SC_equivalence _) p) hq hpne
    have hs : (relClass (SC (growthInf δ A (rystsovBase δ))) p).card ≤ 2 := by
      by_contra hgt
      have hgt' : 3 ≤ (relClass (SC (growthInf δ A (rystsovBase δ))) p).card := by omega
      have hmul := Nat.mul_le_mul_left (sccSet (growthInf δ A (rystsovBase δ))).card hgt'
      omega
    have hs2 : (relClass (SC (growthInf δ A (rystsovBase δ))) p).card = 2 := le_antisymm hs h2
    rw [hs2] at hn'
    omega

/-- **Proposition 25, sharpened.** For an `ST` automaton with at least two states whose letters
have defect at most `1`: if `dim(K_∞) = n/2` then `len(K) ≤ n - 1`, and otherwise
`len(K) ≤ 3 dim(K_∞) - n - 1` (stated additively). The bound `n - 1` (instead of the printed
`n`) uses that `E₀ ≠ ∅`. -/
theorem zhu24_prop25_sharp (hST : IsST δ A) (hdef : DefectLeOne δ)
    (hn : 2 ≤ Fintype.card Q) :
    (2 * dimKinf δ A = Fintype.card Q → lenK δ A ≤ Fintype.card Q - 1) ∧
    (2 * dimKinf δ A ≠ Fintype.card Q →
      lenK δ A + Fintype.card Q + 1 ≤ 3 * dimKinf δ A) := by
  have hdim := dimKinf_add_card_sccSet δ A hST.perm hST.trans hdef
  rcases zhu24_lenK_cases δ A hST hdef hn with ⟨h3, hlen⟩ | ⟨h2, hlen⟩
  · constructor
    · intro h
      omega
    · intro _
      omega
  · constructor
    · intro _
      exact hlen
    · intro h
      omega

/-- **Proposition 25.** For an `ST` automaton whose letters have defect at most `1`,
`len(K) ≤ n` if `dim(K_∞) = n/2`, and `len(K) ≤ 3 dim(K_∞) - n - 1` otherwise. -/
theorem zhu24_prop25 (hST : IsST δ A) (hdef : DefectLeOne δ) :
    lenK δ A ≤ if 2 * dimKinf δ A = Fintype.card Q then Fintype.card Q
      else 3 * dimKinf δ A - Fintype.card Q - 1 := by
  by_cases hn : 2 ≤ Fintype.card Q
  · obtain ⟨h1, h2⟩ := zhu24_prop25_sharp δ A hST hdef hn
    split_ifs with h
    · have h3 := h1 h
      omega
    · have h3 := h2 h
      omega
  · have hlen := lenK_eq_zero_of_card_le_one δ A (by omega)
    rw [hlen]
    exact Nat.zero_le _

end Prop25

/-! ## Section 4: Theorem 4 — The Quadratic Bound `2n² - 7n + 7` -/

section Theorem4

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (δ : Q → α → Q) (A : Set α)

/-- **Equations (5) and (6), uniformly for `n ≥ 3`.** In an `ST` automaton with `n ≥ 3` states
whose letters have defect at most `1`, every nonempty proper subset is `(2n - 3)`-extensible:
`len(K) + ℓ(S) + 1 ≤ 2n - 3`. With `d = n - dim(K_∞)`: if `d ≤ n/3` the bound is
`(2n - 3d - 1) + d = 2n - 2d - 1`, and if `n = 2d` it is `(n - 1) + d = 3n/2 - 1 ≤ 2n - 3`
since then `n ≥ 4`. -/
theorem zhu24_extensible_two_n_sub_three (hST : IsST δ A) (hdef : DefectLeOne δ)
    (hn : 3 ≤ Fintype.card Q) (S : Finset Q) (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    IsExtensible δ (2 * Fintype.card Q - 3) S := by
  have hsub := zhu24_lemma11_subspace δ A hST.perm hST.trans
  have hconn := hST.trans.stronglyConnected
  have h9 := zhu24_prop9 δ A hST.sync hconn hsub S hne hprop
  have h10 := zhu24_prop10 δ A hST.sync hconn hsub S hne hprop
  have hdim := dimKinf_add_card_sccSet δ A hST.perm hST.trans hdef
  refine h9.mono ?_
  rcases zhu24_lenK_cases δ A hST hdef (by omega) with ⟨h3, hlen⟩ | ⟨h2, hlen⟩
  · omega
  · omega

/-- The arithmetic identity `1 + (n - 2)(2n - 3) + 7n = 2n² + 7` for `n ≥ 2`. -/
theorem one_add_mul_add_eq (n : ℕ) (hn : 2 ≤ n) :
    1 + (n - 2) * (2 * n - 3) + 7 * n = 2 * n ^ 2 + 7 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : k + 2 - 2 = k := by omega
  have h2 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  rw [h1, h2]
  ring

/-- **Theorem 4 (reset word form).** Every synchronizing `n`-state automaton containing a
transitive permutation group generated by letters `A`, all of whose letters have defect at most
`1`, has a reset word `w` with `|w| ≤ 2n² - 7n + 7` (stated as `|w| + 7n ≤ 2n² + 7`), for every
`n ≥ 1`. -/
theorem zhu24_theorem4_word (hST : IsST δ A) (hdef : DefectLeOne δ) :
    ∃ w : List α, IsResetWord δ w ∧
      w.length + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7 := by
  by_cases hn : 3 ≤ Fintype.card Q
  · obtain ⟨w, hw, hlen⟩ := zhu24_prop5_strong δ hST.sync (2 * Fintype.card Q - 3)
      (fun S h2 hS => zhu24_extensible_two_n_sub_three δ A hST hdef hn S
        (Finset.card_pos.mp (by omega)) hS)
    have key := one_add_mul_add_eq (Fintype.card Q) (by omega)
    exact ⟨w, hw, by omega⟩
  · obtain ⟨w, hw, hlen⟩ := zhu24_prop5_strong δ hST.sync 0 (fun S h2 hS => by
      exfalso
      have hle := Finset.card_le_univ S
      exact hS (Finset.eq_univ_of_card S (by omega)))
    rw [Nat.mul_zero] at hlen
    have hsmall : ∀ n : ℕ, n ≤ 2 → 1 + 7 * n ≤ 2 * n ^ 2 + 7 := by decide
    have h2 := hsmall (Fintype.card Q) (by omega)
    exact ⟨w, hw, by omega⟩

/-- **Theorem 4.** Let the `n`-state automaton be in `ST` (synchronizing, with a transitive
permutation group generated by the permutation letters `A`). If `Σ = Σ₀ ∪ Σ₁` (every letter has
defect at most `1`), then `rt ≤ 2n² - 7n + 7`, stated over `ℕ` as `rt + 7n ≤ 2n² + 7`. -/
theorem zhu24_theorem4 (hST : IsST δ A) (hdef : DefectLeOne δ) :
    resetThreshold δ + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7 := by
  obtain ⟨w, hw, hlen⟩ := zhu24_theorem4_word δ A hST hdef
  have h := resetThreshold_le hw
  omega

/-- **Theorem 4 (integer form).** `rt ≤ 2n² - 7n + 7` as an inequality of integers. -/
theorem zhu24_st_defect1_quadratic_reset_threshold (hST : IsST δ A) (hdef : DefectLeOne δ) :
    (resetThreshold δ : ℤ) ≤ 2 * (Fintype.card Q : ℤ) ^ 2 - 7 * (Fintype.card Q : ℤ) + 7 := by
  have h := zhu24_theorem4 δ A hST hdef
  have h' : ((resetThreshold δ + 7 * Fintype.card Q : ℕ) : ℤ) ≤
      ((2 * Fintype.card Q ^ 2 + 7 : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- The printed bound `n² - 7n + 7` in the small-case remark of the proof of Theorem 4 is
negative for `n = 2, 3, 4, 5`, so it cannot bound a reset threshold; the correct bound is
`2n² - 7n + 7`, which equals `1, 4, 11, 22` there. -/
theorem zhu24_small_case_bound_values :
    (∀ n : ℤ, 2 ≤ n → n ≤ 5 → n ^ 2 - 7 * n + 7 < 0) ∧
    (2 * (2 : ℤ) ^ 2 - 7 * 2 + 7 = 1) ∧ (2 * (3 : ℤ) ^ 2 - 7 * 3 + 7 = 4) ∧
    (2 * (4 : ℤ) ^ 2 - 7 * 4 + 7 = 11) ∧ (2 * (5 : ℤ) ^ 2 - 7 * 5 + 7 = 22) := by
  refine ⟨fun n h2 h5 => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  interval_cases n <;> norm_num

end Theorem4

end PNP.Zhu24TransitiveResetThresholdTheorem
