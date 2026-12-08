/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Thathachar98AlmostUniversalHashMixing

/-!
# Exponential Lower Bounds for `HSP_3^{k+1}` (`NBP_k`) and `CHSP_3^{k+1}` (`BPBP_k^ε`)

Completes the exponential lower-bound proofs of Thathachar (1998, `doi:10.1145/276698.276881`)
from the pseudo-rectangle decompositions (`PNP.Thathachar98PseudoRectangleChebyshev`) and
exact `GF(3)` Fourier / identity-pair machinery (`PNP.Thathachar98AlmostUniversalHashMixing`):

1. **Monochromatic `HSP` Rectangle Bound & Theorem 2 (`Section 1`):**
   - Proves the slice-box decomposition (`rect_slice_is_box`), the monochromatic `HSP_3^{k+1}`
     pseudo-rectangle density bound (`hsp_mono_rect_bound`), the polynomial-vs-exponential cover
     budget (`size_budget_lt`), and `hsp_nbp_exp_lower_bound` (`2 ^ (s / hspExpDenom k) ≤ P.size`
     for every syntactic read-`k` `NBP` computing `HSP 3 k s hs` once `s ≥ th98MinS k`).
2. **Two-Block `CHSP` Group Discrepancy & Theorem 16 (`Section 2`):**
   - Proves the two-block substitution equivalence (`chspPairsEquiv`), the `CHSP_3^{k+1}` group
     discrepancy bound (`chsp_group_disc_bound`), and `chsp_bpbp_exp_lower_bound`
     (`2 ^ (s / chspExpDenom k) ≤ P.size` for every syntactic read-`k` `BPBP` computing
     `CHSP 3 k s hs` with error `ε < 1/2` once `s ≥ chspMinS k ε`, via Yao derandomization on
     the balanced `CHSP` distribution and `t = 4` `lemma5_family_bp_partition`).
-/

set_option autoImplicit false

namespace PNP.Thathachar98

open scoped BigOperators

private theorem card_filter_equiv_prod' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (P : γ → Bool) :
    (Finset.univ.filter fun x => P x = true).card =
      (Finset.univ : Finset α).sum (fun a =>
        (Finset.univ.filter fun b => P (e (a, b)) = true).card) := by
  have hBij : (Finset.univ.filter fun x => P x = true).card =
      ((Finset.univ : Finset (α × β)).filter fun p => P (e p) = true).card := by
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hx ⊢
      exact hx
    · intro x1 _ x2 _ hEq; exact e.symm.injective hEq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
      simpa [e.apply_symm_apply] using hp
  rw [hBij, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

/-! ## Section 1: Monochromatic `HSP` Rectangle Bound and Theorem 2 (`NBP_k`) -/

/-- `substPairs` at a coordinate outside every right endpoint does not depend on `β`. -/
theorem substPairs_indep_beta {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs)
    (z₀ : BoolInput (s ^ (k + 1))) (α β β' : Fin r → Bool) {v : Fin (s ^ (k + 1))}
    (hb : ∀ t, sys.b t ≠ v) : substPairs sys z₀ α β v = substPairs sys z₀ α β' v := by
  have hNb : ¬ ∃ t : Fin r, sys.b t = v := fun ⟨t, h⟩ => hb t h
  dsimp only [substPairs]
  by_cases hA : ∃ t : Fin r, sys.a t = v
  · simp only [hA, ↓reduceDIte]
  · simp only [hA, hNb, ↓reduceDIte]

/-- `substPairs` at a coordinate outside every left endpoint does not depend on `α`. -/
theorem substPairs_indep_alpha {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs)
    (z₀ : BoolInput (s ^ (k + 1))) (α α' β : Fin r → Bool) {v : Fin (s ^ (k + 1))}
    (ha : ∀ t, sys.a t ≠ v) : substPairs sys z₀ α β v = substPairs sys z₀ α' β v := by
  have hNa : ¬ ∃ t : Fin r, sys.a t = v := fun ⟨t, h⟩ => ha t h
  dsimp only [substPairs]
  simp only [hNa, ↓reduceDIte]

/-- **Slice-Box Lemma**: if the `U`-coordinates of `e z p q` ignore `q`, its `W`-coordinates
ignore `p`, and its `C`-coordinates ignore both, then every slice of `R` is a product box. -/
theorem rect_slice_is_box {n : Nat} {Z P Q : Type*} [Fintype P] [Fintype Q]
    (R : PseudoRectangle n) (e : Z → P → Q → BoolInput n)
    (hU : ∀ z p q q', ∀ u ∈ R.U, e z p q u = e z p q' u)
    (hW : ∀ z p p' q, ∀ w ∈ R.W, e z p q w = e z p' q w)
    (hC : ∀ z p p' q q', ∀ c ∈ R.C, e z p q c = e z p' q' c) (z : Z) :
    ∃ Az : Finset P, ∃ Bz : Finset Q, ∀ p q, R.contains (e z p q) ↔ p ∈ Az ∧ q ∈ Bz := by
  classical
  refine ⟨Finset.univ.filter (fun p => ∃ q, R.contains (e z p q)),
    Finset.univ.filter (fun q => ∃ p, R.contains (e z p q)), fun p q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨⟨q, h⟩, ⟨p, h⟩⟩, ?_⟩
  rintro ⟨⟨q', hq'⟩, ⟨p', hp'⟩⟩
  unfold PseudoRectangle.contains at hq' hp' ⊢
  refine ⟨fun i hi => (hC z p p q q' i hi).trans (hq'.1 i hi), ?_, ?_⟩
  · have hEq : (fun u : R.U => e z p q u.val) = (fun u : R.U => e z p q' u.val) :=
      funext fun u => hU z p q q' u.val u.property
    rw [hEq]; exact hq'.2.1
  · have hEq : (fun w : R.W => e z p q w.val) = (fun w : R.W => e z p' q w.val) :=
      funext fun w => hW z p p' q w.val w.property
    rw [hEq]; exact hp'.2.2

/-- Exactly `2 ^ (card α - |D|)` Boolean assignments agree with a fixed `g` on `D`, stated
multiplicatively as `#agree * 2 ^ |D| = 2 ^ card α`. -/
theorem card_agree_mul_two_pow {α : Type*} [Fintype α] [DecidableEq α] (D : Finset α)
    (g : α → Bool) :
    (Finset.univ.filter fun z : α → Bool => ∀ i ∈ D, z i = g i).card * 2 ^ D.card =
      2 ^ Fintype.card α := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
      rw [Finset.card_insert_of_notMem ha, ← ih, pow_succ]
      let S := Finset.univ.filter fun z : α → Bool => ∀ i ∈ D, z i = g i
      let flip : (α → Bool) → (α → Bool) := fun z => Function.update z a (!z a)
      have hFlipFlip : ∀ z, flip (flip z) = z := by
        intro z; funext i
        by_cases hi : i = a
        · subst hi; simp [flip]
        · simp [flip, Function.update_of_ne hi]
      have hFlipD : ∀ z, ∀ i ∈ D, flip z i = z i := fun z i hi =>
        Function.update_of_ne (by rintro rfl; exact ha hi) _ _
      have hIns : S.filter (fun z => z a = g a) =
          Finset.univ.filter fun z : α → Bool => ∀ i ∈ insert a D, z i = g i := by
        ext z; simp [S, and_comm]
      have hSwap : (S.filter fun z => ¬ z a = g a).card = (S.filter fun z => z a = g a).card := by
        refine Finset.card_bij' (fun z _ => flip z) (fun z _ => flip z) ?_ ?_
          (fun z _ => hFlipFlip z) (fun z _ => hFlipFlip z)
        · intro z hz
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          refine ⟨fun i hi => (hFlipD z i hi).trans (hz.1 i hi), ?_⟩
          simp only [flip, Function.update_self]
          cases hza : z a <;> cases hga : g a <;> simp_all
        · intro z hz
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          refine ⟨fun i hi => (hFlipD z i hi).trans (hz.1 i hi), ?_⟩
          simp only [flip, Function.update_self]
          cases hza : z a <;> cases hga : g a <;> simp_all
      have hSplit := Finset.card_filter_add_card_filter_not (s := S) (fun z => z a = g a)
      have hDouble : S.card = 2 * (S.filter fun z => z a = g a).card := by omega
      rw [← hIns]
      show (S.filter fun z => z a = g a).card * (2 ^ D.card * 2) = S.card * 2 ^ D.card
      rw [hDouble]; ring

/-- **Monochromatic `HSP` Pseudo-Rectangle Bound**: if an `IdentityPairSystem` has all left
endpoints in `R.U` and all right endpoints in `R.W`, and `HSP = 1` on all of `R`, then
`2 ^ |C| * |R| * 4 ^ r ≤ 2 ^ n * 3 ^ r`. -/
theorem hsp_mono_rect_bound {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sys : IdentityPairSystem k s r hs) (R : PseudoRectangle (s ^ (k + 1)))
    (haU : ∀ t, sys.a t ∈ R.U) (hbW : ∀ t, sys.b t ∈ R.W)
    (hMono : ∀ x, R.contains x → HSP 3 k s hs x = true) :
    2 ^ R.C.card * R.boxCard * 4 ^ r ≤ 2 ^ (s ^ (k + 1)) * 3 ^ r := by
  classical
  let Cp := Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)
  let e := substPairsEquiv hk sys
  let z0 : (↥Cp → Bool) → BoolInput (s ^ (k + 1)) := fun z v =>
    if h : v ∈ Cp then z ⟨v, h⟩ else false
  have he : ∀ z α β, e (z, (α, β)) = substPairs sys (z0 z) α β := fun _ _ _ => rfl
  have hbU : ∀ t, ∀ u ∈ R.U, sys.b t ≠ u := fun t u hu h =>
    Finset.disjoint_left.mp R.hDisjUW hu (h ▸ hbW t)
  have haW : ∀ t, ∀ w ∈ R.W, sys.a t ≠ w := fun t w hw h =>
    Finset.disjoint_left.mp R.hDisjUW (h ▸ haU t) hw
  have hCnot : ∀ c ∈ R.C, c ∉ R.U ∧ c ∉ R.W := by
    intro c hc; rw [R.hCEq] at hc; simpa using hc
  have haC : ∀ t, ∀ c ∈ R.C, sys.a t ≠ c := fun t c hc h => (hCnot c hc).1 (h ▸ haU t)
  have hbC : ∀ t, ∀ c ∈ R.C, sys.b t ≠ c := fun t c hc h => (hCnot c hc).2 (h ▸ hbW t)
  have hCCp : ∀ c ∈ R.C, c ∈ Cp := by
    intro c hc
    simp only [Cp, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, not_or, not_exists]
    exact ⟨fun t => haC t c hc, fun t => hbC t c hc⟩
  have hBoxEx := rect_slice_is_box R (fun z α β => e (z, (α, β)))
    (fun z α β β' u hu => (congrFun (he z α β) u).trans ((substPairs_indep_beta sys _ α β β'
      (fun t => hbU t u hu)).trans (congrFun (he z α β') u).symm))
    (fun z α α' β w hw => (congrFun (he z α β) w).trans ((substPairs_indep_alpha sys _ α α' β
      (fun t => haW t w hw)).trans (congrFun (he z α' β) w).symm))
    (fun z α α' β β' c hc => (congrFun (he z α β) c).trans (((substPairs_indep_alpha sys _ α α' β
      (fun t => haC t c hc)).trans (substPairs_indep_beta sys _ α' β β'
      (fun t => hbC t c hc))).trans (congrFun (he z α' β') c).symm))
  choose Az Bz hAB using hBoxEx
  have hCap : ∀ z, (Az z).card * (Bz z).card ≤ 3 ^ r := fun z => by
    obtain ⟨f, g, hfg⟩ := hspForm_substPairs_decomp (q := 3) hk sys (z0 z)
    refine zmod3_orthogonal_cap_bound (fun _ => 2) (fun _ => by decide) (Az z) (Bz z) f g ?_
    intro α hα β hβ
    have hH := hMono _ ((hAB z α β).mpr ⟨hα, hβ⟩)
    simp only [HSP, decide_eq_true_eq] at hH
    have h2 := hfg α β
    rw [← he, hH] at h2
    exact h2.symm
  let D : Finset ↥Cp := R.C.subtype (· ∈ Cp)
  let gC : ↥Cp → Bool := fun i => R.zC i.val
  let Zg := Finset.univ.filter fun z : ↥Cp → Bool => ∀ i ∈ D, z i = gC i
  have hZgCount := card_agree_mul_two_pow D gC
  have hDcard : D.card = R.C.card := by
    simp only [D]; rw [Finset.card_subtype, Finset.filter_true_of_mem hCCp]
  rw [hDcard, Fintype.card_coe] at hZgCount
  have hSliceZero : ∀ z ∈ Finset.univ, z ∉ Zg → (Az z).card * (Bz z).card = 0 := by
    intro z _ hz
    by_contra hne
    have h1 : (Az z).card ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have h2 : (Bz z).card ≠ 0 := fun h => hne (by rw [h, mul_zero])
    obtain ⟨α, hα⟩ := Finset.card_ne_zero.mp h1
    obtain ⟨β, hβ⟩ := Finset.card_ne_zero.mp h2
    have hc := (hAB z α β).mpr ⟨hα, hβ⟩
    unfold PseudoRectangle.contains at hc
    apply hz
    simp only [Zg, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have hiC : i.val ∈ R.C := by simpa [D] using hi
    show z i = R.zC i.val
    rw [← hc.1 i.val hiC, he, substPairs_other sys _ α β (fun t => haC t _ hiC)
      (fun t => hbC t _ hiC)]
    simp [z0, i.property]
  have hBoxCount : R.boxCard = (Finset.univ : Finset (↥Cp → Bool)).sum
      (fun z => (Az z).card * (Bz z).card) := by
    calc R.boxCard = (Finset.univ.filter R.contains).card := R.card_contains.symm
      _ = (Finset.univ.filter fun x => decide (R.contains x) = true).card := by
          congr 1; ext x; simp
      _ = _ := card_filter_equiv_prod' e _
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.card_product]
          congr 1
          ext ⟨α, β⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            decide_eq_true_eq]
          exact hAB z α β
  have hBoxLe : R.boxCard ≤ Zg.card * 3 ^ r := by
    rw [hBoxCount, ← Finset.sum_subset (Finset.subset_univ Zg) hSliceZero]
    calc Zg.sum (fun z => (Az z).card * (Bz z).card) ≤ Zg.sum (fun _ => 3 ^ r) :=
          Finset.sum_le_sum fun z _ => hCap z
      _ = Zg.card * 3 ^ r := by rw [Finset.sum_const, smul_eq_mul]
  have hCompl := sys.card_compl hk
  calc 2 ^ R.C.card * R.boxCard * 4 ^ r ≤ 2 ^ R.C.card * (Zg.card * 3 ^ r) * 4 ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBoxLe)
    _ = Zg.card * 2 ^ R.C.card * 2 ^ (2 * r) * 3 ^ r := by
        rw [show (4 : Nat) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]; ring
    _ = 2 ^ (s ^ (k + 1)) * 3 ^ r := by rw [hZgCount, ← pow_add, hCompl]

/-- Every box-balanced partition at `s ≥ hoeffdingMinS k` has `N ≥ 72 * 2 ^ k`. -/
theorem BoxBalancedPartition.N_ge {k s N : Nat} {hs : 0 < s} (bp : BoxBalancedPartition k s N hs)
    (hsMin : hoeffdingMinS k ≤ s) : 72 * 2 ^ k ≤ N := by
  refine le_trans ?_ bp.hNGe
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hP : 2 ^ (3 * k + 15) ≤ s := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsMin
  have h72 : 72 ≤ 2 ^ (k + 9) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 9 k))
  have hE : 2 ^ (3 * k + 15) = 2 ^ k * 2 ^ (k + 6) * 2 ^ (k + 9) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have h1 : 72 * 2 ^ k * 2 ^ (k + 6) ≤ 2 ^ (3 * k + 15) := by
    calc 72 * 2 ^ k * 2 ^ (k + 6) = 2 ^ k * 2 ^ (k + 6) * 72 := by ring
      _ ≤ 2 ^ k * 2 ^ (k + 6) * 2 ^ (k + 9) := Nat.mul_le_mul_left _ h72
      _ = 2 ^ (3 * k + 15) := hE.symm
  have h31 : 0 < 2 ^ (k + 5) - 1 := by
    have : 2 ≤ 2 ^ (k + 5) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_add_left 1 (k + 4)))
    omega
  have h2 : s ≤ (2 ^ (k + 5) - 1) * s ^ (k + 1) :=
    le_trans (Nat.le_self_pow (by omega) s) (Nat.le_mul_of_pos_left _ h31)
  exact le_trans h1 (le_trans hP h2)

/-- Size threshold of `size_budget_lt`. -/
def budgetMinS (q pd L0 a : Nat) : Nat :=
  pd * q * (8 * ((2 * pd * q) ^ (a * L0 + 1) + (a * L0 + 1) + 1) ^ 2 + 2)

private theorem pow_le_two_pow_of_le_mul (c m s A0 : Nat) (hsm : s ≤ c * m) (hm2 : 2 ≤ m)
    (h8 : 8 * (c ^ A0 + A0 + 1) ^ 2 ≤ m) : s ^ A0 ≤ 2 ^ (m / 2) := by
  have hB : c ^ A0 < 2 ^ (c ^ A0) := Nat.lt_two_pow_self
  calc s ^ A0 ≤ (c * m) ^ A0 := Nat.pow_le_pow_left hsm _
    _ = c ^ A0 * m ^ A0 := mul_pow _ _ _
    _ ≤ m ^ (c ^ A0) * m ^ A0 :=
        Nat.mul_le_mul_right _ (le_trans hB.le (Nat.pow_le_pow_left hm2 _))
    _ = m ^ (c ^ A0 + A0) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (m / 2) := nat_pow_le_two_pow_half (c ^ A0 + A0) m h8

/-- **Polynomial-vs-Exponential Size Budget**: if `S ≤ 2 ^ (s / (4 * q * L0 * pd))`, then the
Lemma 5 cover count `M * (1 + (S + S * (2 * n + 1))) ^ L` (`L ≤ L0`, `n` polynomial in `s`)
stays strictly below `2 ^ (s / pd / q)` once `s ≥ budgetMinS q pd L0 a`. -/
theorem size_budget_lt {q pd L0 a M s n S L : Nat} (hq : 1 ≤ q) (hpd : 1 ≤ pd) (hL : L ≤ L0)
    (hn : 2 * n + 3 ≤ s ^ a) (hM : M ≤ s) (hsMin : budgetMinS q pd L0 a ≤ s)
    (hS : S ≤ 2 ^ (s / (4 * q * L0 * pd))) :
    M * (1 + (S + S * (2 * n + 1))) ^ L < 2 ^ (s / pd / q) := by
  have hmBig : 8 * ((2 * pd * q) ^ (a * L0 + 1) + (a * L0 + 1) + 1) ^ 2 + 2 ≤ s / pd / q := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega)]
    unfold budgetMinS at hsMin
    exact Eq.trans_le (by ring) hsMin
  have h1 : s < s / pd * pd + pd := Nat.lt_div_mul_add (by omega)
  have h2 : s / pd < s / pd / q * q + q := Nat.lt_div_mul_add (by omega)
  have hExpEq : s / (4 * q * L0 * pd) = s / pd / q / 4 / L0 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1; ring
  rw [hExpEq] at hS
  generalize hmDef : s / pd / q = m at hmBig h2 hS ⊢
  have hm2 : 2 ≤ m := le_trans (Nat.le_add_left 2 _) hmBig
  have hsm : s ≤ 2 * pd * q * m := by
    have h3 : s / pd + 1 ≤ 2 * m * q := by
      nlinarith [Nat.mul_le_mul_right q (show 1 ≤ m by omega)]
    calc s ≤ (s / pd + 1) * pd := by nlinarith
      _ ≤ 2 * m * q * pd := Nat.mul_le_mul_right pd h3
      _ = 2 * pd * q * m := by ring
  have hY : 1 + (S + S * (2 * n + 1)) ≤ 2 ^ (m / 4 / L0) * (2 * n + 3) := by
    have hE1 : 1 ≤ 2 ^ (m / 4 / L0) := Nat.one_le_two_pow
    nlinarith [Nat.mul_le_mul_right (2 * n + 2) hS]
  have hYpos : 1 ≤ 1 + (S + S * (2 * n + 1)) := Nat.le_add_right 1 _
  calc M * (1 + (S + S * (2 * n + 1))) ^ L
      ≤ s * (2 ^ (m / 4 / L0) * (2 * n + 3)) ^ L0 := by
        apply Nat.mul_le_mul hM
        exact le_trans (Nat.pow_le_pow_right hYpos hL) (Nat.pow_le_pow_left hY L0)
    _ = s * (2 * n + 3) ^ L0 * 2 ^ (m / 4 / L0 * L0) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ s * (s ^ a) ^ L0 * 2 ^ (m / 4) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hn L0))
        exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)
    _ = s ^ (a * L0 + 1) * 2 ^ (m / 4) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ 2 ^ (m / 2) * 2 ^ (m / 4) :=
        Nat.mul_le_mul_right _ (pow_le_two_pow_of_le_mul _ m s _ hsm hm2
          (le_trans (Nat.le_add_right _ 2) hmBig))
    _ = 2 ^ (m / 2 + m / 4) := (pow_add _ _ _).symm
    _ < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- Positivity of `pairDivisor k`. -/
theorem pairDivisor_pos (k : Nat) : 0 < pairDivisor k := by
  unfold pairDivisor; positivity

private theorem large_side_facts {k s : Nat} (h : hoeffdingMinS k + 48 * pairDivisor k ≤ s) :
    hoeffdingMinS k ≤ s ∧ 48 ≤ s / pairDivisor k ∧ 7 ≤ s := by
  have hpd := pairDivisor_pos k
  refine ⟨by omega, (Nat.le_div_iff_mul_le hpd).mpr (by omega), by omega⟩

private theorem two_pow_div3_mul_three_pow_le (r : Nat) : 2 ^ (r / 3) * 3 ^ r ≤ 4 ^ r := by
  have h := two_pow_div3_le_four_thirds_pow r
  have hQ : (2 : ℚ) ^ (r / 3) * 3 ^ r ≤ 4 ^ r :=
    calc (2 : ℚ) ^ (r / 3) * 3 ^ r ≤ (4 / 3 : ℚ) ^ r * 3 ^ r :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 4 ^ r := by rw [← mul_pow]; norm_num
  exact_mod_cast hQ

private theorem hsp_key_ineq {n r Acc K Cc box : Nat} (hAccLB : 2 ^ n ≤ 6 * Acc)
    (hCount : Acc ≤ K * 2 ^ Cc * box) (hRect : 2 ^ Cc * box * 4 ^ r ≤ 2 ^ n * 3 ^ r) :
    2 ^ (r / 3) ≤ 6 * K := by
  have hpos : 0 < 2 ^ n * 3 ^ r := by positivity
  have h1 : 2 ^ n * 4 ^ r ≤ 6 * K * (2 ^ n * 3 ^ r) :=
    calc 2 ^ n * 4 ^ r ≤ 6 * Acc * 4 ^ r := Nat.mul_le_mul_right _ hAccLB
      _ ≤ 6 * (K * 2 ^ Cc * box) * 4 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hCount)
      _ = 6 * K * (2 ^ Cc * box * 4 ^ r) := by ring
      _ ≤ 6 * K * (2 ^ n * 3 ^ r) := Nat.mul_le_mul_left _ hRect
  have h2 : 2 ^ (r / 3) * (2 ^ n * 3 ^ r) ≤ 6 * K * (2 ^ n * 3 ^ r) := by
    refine le_trans ?_ h1
    calc 2 ^ (r / 3) * (2 ^ n * 3 ^ r) = 2 ^ n * (2 ^ (r / 3) * 3 ^ r) := by ring
      _ ≤ 2 ^ n * 4 ^ r := Nat.mul_le_mul_left _ (two_pow_div3_mul_three_pow_le r)
  exact Nat.le_of_mul_le_mul_right h2 hpos

/-- Ceiling `2 * k * pParam k + 1` on the exponent `L` of the `NBP` cover (`Lemma 5`). -/
def hspL0 (k : Nat) : Nat := 2 * k * pParam k + 1

/-- Exponent denominator `12 * hspL0 k * pairDivisor k` of the `HSP` lower bound. -/
def hspExpDenom (k : Nat) : Nat := 4 * 3 * hspL0 k * pairDivisor k

/-- Minimum grid side length for `hsp_nbp_exp_lower_bound`. -/
def th98MinS (k : Nat) : Nat :=
  hoeffdingMinS k + 48 * pairDivisor k + budgetMinS 3 (pairDivisor k) (hspL0 k) (k + 2)

private theorem two_n_add_three_le {k s : Nat} (hs7 : 7 ≤ s) (c : Nat) (hc : c ≤ 2) :
    2 * (c * s ^ (k + 1)) + 3 ≤ s ^ (k + 2) := by
  have hX : 1 ≤ s ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  rw [show s ^ (k + 2) = s ^ (k + 1) * s from pow_succ s (k + 1)]
  nlinarith [Nat.mul_le_mul_left (s ^ (k + 1)) hs7, Nat.mul_le_mul_right (s ^ (k + 1)) hc]

/-- **Theorem 2 (`HSP_3^{k+1} ∉ NBP_k`)**: every syntactic read-`k` nondeterministic branching
program computing `HSP 3 k s hs` has at least `2 ^ (s / hspExpDenom k)` vertices once
`s ≥ th98MinS k`. -/
theorem hsp_nbp_exp_lower_bound {k s : Nat} (hk : 1 ≤ k) (hsMin : th98MinS k ≤ s) (hs : 0 < s)
    (P : SyntacticNBP (s ^ (k + 1))) (hReadK : P.IsReadK k)
    (hComp : P.Computes (HSP 3 k s hs)) :
    2 ^ (s / hspExpDenom k) ≤ P.size := by
  classical
  unfold th98MinS at hsMin
  obtain ⟨hsH, hr48, hs7⟩ := large_side_facts (k := k) (s := s) (by omega)
  rcases exists_box_balanced_partition k s hk hsH with ⟨N, ⟨bp⟩⟩
  have hNMin : 36 * 2 ^ k ≤ N := le_trans (by omega) (bp.N_ge hsH)
  let Acc := Finset.univ.filter fun x : BoolInput (s ^ (k + 1)) => HSP 3 k s hs x = true
  have hAccLB : 2 ^ (s ^ (k + 1)) ≤ 6 * Acc.card :=
    hsp_global_accept_lower_bound hk hsH (by omega) hs
  have hAccPos : 0 < Acc.card := by
    have := Nat.one_le_two_pow (n := s ^ (k + 1)); omega
  obtain ⟨R, hRacc, -, -, hUA, -, -, hWB, hCount⟩ := lemma5_nbp_pseudo_rectangle_cover hk hNMin
    bp.A bp.B bp.hDisj bp.hCardA bp.hCardB P hReadK Acc
    (fun x hx => (hComp x).mpr (Finset.mem_filter.mp hx).2) hAccPos
  obtain ⟨sys, haU, hbW⟩ := exists_identity_pair_system (hs := hs) hk hsH bp (R.U ∩ bp.A)
    (R.W ∩ bp.B) Finset.inter_subset_right Finset.inter_subset_right hUA hWB
  have hRect := hsp_mono_rect_bound hk sys R (fun t => (Finset.mem_inter.mp (haU t)).1)
    (fun t => (Finset.mem_inter.mp (hbW t)).1) (fun x hx => (hComp x).mp (hRacc x hx))
  have hKey := hsp_key_ineq hAccLB hCount hRect
  by_contra hne
  have hlt : P.size < 2 ^ (s / hspExpDenom k) := not_le.mp hne
  have hLle : (if N ≤ pParam k then 2 * k * pParam k + 1 else 2 * pParam k - 1) ≤ hspL0 k := by
    unfold hspL0
    split_ifs
    · exact le_rfl
    · have := Nat.mul_le_mul_right (pParam k) hk
      rw [mul_assoc]; omega
  have hn : 2 * s ^ (k + 1) + 3 ≤ s ^ (k + 2) := by
    simpa using two_n_add_three_le (k := k) hs7 1 (by norm_num)
  have hBud := size_budget_lt (q := 3) (M := 6) (S := P.numVertices) (by norm_num)
    (pairDivisor_pos k) hLle hn (by omega) (by omega) hlt.le
  exact absurd (lt_of_le_of_lt hKey hBud) (lt_irrefl _)

/-! ## Section 2: Two-Block `CHSP` Group Discrepancy and Theorem 16 (`BPBP_k^ε`) -/

/-- Complement of all endpoints of an `IdentityPairSystem`. -/
abbrev pairsCompl {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs) :
    Finset (Fin (s ^ (k + 1))) :=
  Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)

/-- Base input extending a complement assignment `z` by `false` on all pair endpoints. -/
def pairsBase {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs)
    (z : ↥(pairsCompl sys) → Bool) : BoolInput (s ^ (k + 1)) := fun v =>
  if h : v ∈ pairsCompl sys then z ⟨v, h⟩ else false

/-- Left-block coordinate embedding of `[s]^{k+1}` into a `CHSP` input. -/
def chspLeftEmb (k s : Nat) : Fin (s ^ (k + 1)) ↪ Fin (2 * s ^ (k + 1)) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Right-block coordinate embedding of `[s]^{k+1}` into a `CHSP` input. -/
def chspRightEmb (k s : Nat) : Fin (s ^ (k + 1)) ↪ Fin (2 * s ^ (k + 1)) :=
  ⟨fun i => ⟨s ^ (k + 1) + i.val, by omega⟩, fun i j h => Fin.ext (by
    have := congrArg Fin.val h; simp only at this; omega)⟩

/-- Block-split equivalence whose inverse projections are `chspLeft` and `chspRight`. -/
def chspBlockEquiv (k s : Nat) :
    BoolInput (s ^ (k + 1)) × BoolInput (s ^ (k + 1)) ≃ BoolInput (2 * s ^ (k + 1)) where
  toFun p i := if h : i.val < s ^ (k + 1) then p.1 ⟨i.val, h⟩
    else p.2 ⟨i.val - s ^ (k + 1), by omega⟩
  invFun x := (chspLeft x, chspRight x)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [chspLeft, i.isLt]
    · have hNot : ¬ s ^ (k + 1) + i.val < s ^ (k + 1) := by omega
      simp only [chspRight, hNot, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv x := by
    funext i
    by_cases h : i.val < s ^ (k + 1)
    · simp [h, chspLeft]
    · simp only [h, ↓reduceDIte, chspRight]
      congr 1; ext; simp only; omega

/-- Two-block substitution equivalence for a pair of `IdentityPairSystem`s on the left and
right blocks of a `CHSP` input. -/
noncomputable def chspPairsEquiv {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sysL sysR : IdentityPairSystem k s r hs) :
    ((↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool)) ×
      (((Fin r → Bool) × (Fin r → Bool)) × ((Fin r → Bool) × (Fin r → Bool))) ≃
      BoolInput (2 * s ^ (k + 1)) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm _ _ _ _)).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
    ((Equiv.prodCongr (substPairsEquiv hk sysL) (substPairsEquiv hk sysR)).trans
      (chspBlockEquiv k s))

/-- Pointwise formula for `chspPairsEquiv`. -/
theorem chspPairsEquiv_apply {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sysL sysR : IdentityPairSystem k s r hs)
    (z : (↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool))
    (p q : (Fin r → Bool) × (Fin r → Bool)) (i : Fin (2 * s ^ (k + 1))) :
    chspPairsEquiv hk sysL sysR (z, (p, q)) i =
      if h : i.val < s ^ (k + 1) then substPairs sysL (pairsBase sysL z.1) p.1 q.1 ⟨i.val, h⟩
      else substPairs sysR (pairsBase sysR z.2) p.2 q.2 ⟨i.val - s ^ (k + 1), by omega⟩ := rfl

/-- Left block of `chspPairsEquiv` is the left `substPairs` input. -/
theorem chspLeft_chspPairsEquiv {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sysL sysR : IdentityPairSystem k s r hs)
    (z : (↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool))
    (p q : (Fin r → Bool) × (Fin r → Bool)) :
    chspLeft (chspPairsEquiv hk sysL sysR (z, (p, q))) =
      substPairs sysL (pairsBase sysL z.1) p.1 q.1 := by
  funext i; simp [chspLeft, chspPairsEquiv_apply, i.isLt]

/-- Right block of `chspPairsEquiv` is the right `substPairs` input. -/
theorem chspRight_chspPairsEquiv {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sysL sysR : IdentityPairSystem k s r hs)
    (z : (↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool))
    (p q : (Fin r → Bool) × (Fin r → Bool)) :
    chspRight (chspPairsEquiv hk sysL sysR (z, (p, q))) =
      substPairs sysR (pairsBase sysR z.2) p.2 q.2 := by
  funext i
  have hNot : ¬ s ^ (k + 1) + i.val < s ^ (k + 1) := by omega
  simp only [chspRight, chspPairsEquiv_apply, hNot, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem chspPairsEquiv_indep {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sysL sysR : IdentityPairSystem k s r hs)
    (z : (↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool)) (i : Fin (2 * s ^ (k + 1))) :
    ((∀ t, chspLeftEmb k s (sysL.b t) ≠ i) → (∀ t, chspRightEmb k s (sysR.b t) ≠ i) →
      ∀ p q q', chspPairsEquiv hk sysL sysR (z, (p, q)) i =
        chspPairsEquiv hk sysL sysR (z, (p, q')) i) ∧
    ((∀ t, chspLeftEmb k s (sysL.a t) ≠ i) → (∀ t, chspRightEmb k s (sysR.a t) ≠ i) →
      ∀ p p' q, chspPairsEquiv hk sysL sysR (z, (p, q)) i =
        chspPairsEquiv hk sysL sysR (z, (p', q)) i) := by
  constructor
  · intro hL hR p q q'
    rw [chspPairsEquiv_apply, chspPairsEquiv_apply]
    split_ifs with h
    · exact substPairs_indep_beta sysL _ _ _ _ fun t ht => hL t (Fin.ext (by rw [ht]; rfl))
    · exact substPairs_indep_beta sysR _ _ _ _ fun t ht => hR t (Fin.ext (by
        rw [ht]; show s ^ (k + 1) + (i.val - s ^ (k + 1)) = i.val; omega))
  · intro hL hR p p' q
    rw [chspPairsEquiv_apply, chspPairsEquiv_apply]
    split_ifs with h
    · exact substPairs_indep_alpha sysL _ _ _ _ fun t ht => hL t (Fin.ext (by rw [ht]; rfl))
    · exact substPairs_indep_alpha sysR _ _ _ _ fun t ht => hR t (Fin.ext (by
        rw [ht]; show s ^ (k + 1) + (i.val - s ^ (k + 1)) = i.val; omega))

/-- **Group Discrepancy Bound for `CHSP`**: if left/right `IdentityPairSystem`s place all left
endpoints in `g.U` and all right endpoints in `g.W`, then summed over every fiber rectangle of
the group, `|#(R ∩ C₁) - (4/9) * |R||` is at most `2 * (7/8)^r` of the hypercube. -/
theorem chsp_group_disc_bound {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sysL sysR : IdentityPairSystem k s r hs) (g : RectGroup (2 * s ^ (k + 1)))
    (haL : ∀ t, chspLeftEmb k s (sysL.a t) ∈ g.U) (hbL : ∀ t, chspLeftEmb k s (sysL.b t) ∈ g.W)
    (haR : ∀ t, chspRightEmb k s (sysR.a t) ∈ g.U) (hbR : ∀ t, chspRightEmb k s (sysR.b t) ∈ g.W) :
    (Finset.univ : Finset (g.C → Bool)).sum (fun f =>
      |((Finset.univ.filter fun x => (g.rects f).contains x ∧ CHSP 3 k s hs x = true).card : ℚ) -
        4 / 9 * ((Finset.univ.filter (g.rects f).contains).card : ℚ)|) * (16 : ℚ) ^ r ≤
      2 * (14 : ℚ) ^ r * (2 : ℚ) ^ (2 * s ^ (k + 1)) := by
  classical
  let e := chspPairsEquiv hk sysL sysR
  have hDU := g.hDisjUW
  have hCnot : ∀ c ∈ g.C, c ∉ g.U ∧ c ∉ g.W := by
    intro c hc; rw [g.hCEq] at hc; simpa using hc
  have hInd := chspPairsEquiv_indep hk sysL sysR
  have hU' : ∀ f z p q q', ∀ u ∈ (g.rects f).U, e (z, (p, q)) u = e (z, (p, q')) u := by
    intro f z p q q' u hu
    rw [(g.hShape f).1] at hu
    exact (hInd z u).1 (fun t h => Finset.disjoint_left.mp hDU hu (h ▸ hbL t))
      (fun t h => Finset.disjoint_left.mp hDU hu (h ▸ hbR t)) p q q'
  have hW' : ∀ f z p p' q, ∀ w ∈ (g.rects f).W, e (z, (p, q)) w = e (z, (p', q)) w := by
    intro f z p p' q w hw
    rw [(g.hShape f).2.1] at hw
    exact (hInd z w).2 (fun t h => Finset.disjoint_left.mp hDU (h ▸ haL t) hw)
      (fun t h => Finset.disjoint_left.mp hDU (h ▸ haR t) hw) p p' q
  have hC' : ∀ f z p p' q q', ∀ c ∈ (g.rects f).C, e (z, (p, q)) c = e (z, (p', q')) c := by
    intro f z p p' q q' c hc
    rw [(g.hShape f).2.2.1] at hc
    exact ((hInd z c).2 (fun t h => (hCnot c hc).1 (h ▸ haL t))
      (fun t h => (hCnot c hc).1 (h ▸ haR t)) p p' q).trans
      ((hInd z c).1 (fun t h => (hCnot c hc).2 (h ▸ hbL t))
        (fun t h => (hCnot c hc).2 (h ▸ hbR t)) p' q q')
  have hBoxEx : ∀ f z, ∃ Az : Finset ((Fin r → Bool) × (Fin r → Bool)),
      ∃ Bz : Finset ((Fin r → Bool) × (Fin r → Bool)),
      ∀ p q, (g.rects f).contains (e (z, (p, q))) ↔ p ∈ Az ∧ q ∈ Bz := fun f z =>
    rect_slice_is_box (g.rects f) (fun z p q => e (z, (p, q))) (hU' f) (hW' f) (hC' f) z
  choose Az Bz hAB using hBoxEx
  have hChsp : ∀ z, ∃ fL gL fR gR : (Fin r → Bool) → ZMod 3, ∀ p q,
      CHSP 3 k s hs (e (z, (p, q))) = true ↔
        (fL p.1 + gL q.1 + Finset.univ.sum (fun t =>
          (2 : ZMod 3) * (if p.1 t then 1 else 0) * (if q.1 t then 1 else 0))) ≠ 0 ∧
        (fR p.2 + gR q.2 + Finset.univ.sum (fun t =>
          (2 : ZMod 3) * (if p.2 t then 1 else 0) * (if q.2 t then 1 else 0))) ≠ 0 := by
    intro z
    obtain ⟨fL, gL, hL⟩ := hspForm_substPairs_decomp (q := 3) hk sysL (pairsBase sysL z.1)
    obtain ⟨fR, gR, hR⟩ := hspForm_substPairs_decomp (q := 3) hk sysR (pairsBase sysR z.2)
    refine ⟨fL, gL, fR, gR, fun p q => ?_⟩
    dsimp only [CHSP, HSP]
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_false_iff_not, chspLeft_chspPairsEquiv, chspRight_chspPairsEquiv, hL, hR]
  have hCardP : ∀ A : Finset ((Fin r → Bool) × (Fin r → Bool)), (A.card : ℚ) ≤ 4 ^ r := by
    intro A
    have h := Finset.card_le_univ A
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow] at h
    exact_mod_cast h
  have hSlice : ∀ f z, |((((Az f z) ×ˢ (Bz f z)).filter fun pq =>
      CHSP 3 k s hs (e (z, pq)) = true).card : ℚ) - 4 / 9 * (((Az f z).card : ℚ) * (Bz f z).card)| ≤
      if (Az f z).card * (Bz f z).card = 0 then 0 else 2 * (14 : ℚ) ^ r := by
    intro f z
    split_ifs with h0
    · have hE : (Az f z) ×ˢ (Bz f z) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_product]; exact h0
      have h0' : ((Az f z).card : ℚ) * (Bz f z).card = 0 := by exact_mod_cast h0
      rw [hE, h0']; simp
    · obtain ⟨fL, gL, fR, gR, hiff⟩ := hChsp z
      have hF := chsp_box_fourier_bound (fun _ => 2) (fun _ => 2) (fun _ => by decide)
        (fun _ => by decide) (Az f z) (Bz f z) fL gL fR gR
      dsimp only at hF
      have hN1 : ((((Az f z) ×ˢ (Bz f z)).filter fun pq =>
          CHSP 3 k s hs (e (z, pq)) = true).card : ℚ) =
          (Az f z).sum fun α => (Bz f z).sum fun β =>
            if (fL α.1 + gL β.1 + Finset.univ.sum fun t =>
                2 * (if α.1 t then 1 else 0) * (if β.1 t then 1 else 0)) ≠ 0 ∧
              (fR α.2 + gR β.2 + Finset.univ.sum fun t =>
                2 * (if α.2 t then 1 else 0) * (if β.2 t then 1 else 0)) ≠ 0 then (1 : ℚ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact if_congr (hiff α β) rfl rfl
      rw [hN1, ← mul_assoc]
      have hAB16 : ((Az f z).card : ℚ) * (Bz f z).card ≤ 16 ^ r := by
        calc ((Az f z).card : ℚ) * (Bz f z).card ≤ 4 ^ r * 4 ^ r :=
              mul_le_mul (hCardP _) (hCardP _) (Nat.cast_nonneg _) (by positivity)
          _ = 16 ^ r := by rw [← mul_pow]; norm_num
      have e1 : (2 : ℚ) * 12 ^ r * 16 ^ r = 2 * 192 ^ r := by rw [mul_assoc, ← mul_pow]; norm_num
      have e2 : ((2 : ℚ) * 14 ^ r) ^ 2 = 4 * 196 ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have h192 : (192 : ℚ) ^ r ≤ 196 ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      have h1 : 2 * (12 : ℚ) ^ r * ((Az f z).card : ℚ) * (Bz f z).card ≤ 2 * 12 ^ r * 16 ^ r := by
        rw [mul_assoc (2 * (12 : ℚ) ^ r)]
        exact mul_le_mul_of_nonneg_left hAB16 (by positivity)
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h196 : (0 : ℚ) ≤ 196 ^ r := by positivity
      rw [e2]
      linarith
  have hRcard : ∀ f, ((Finset.univ.filter (g.rects f).contains).card : ℚ) =
      Finset.univ.sum (fun z => ((Az f z).card : ℚ) * (Bz f z).card) := by
    intro f
    calc ((Finset.univ.filter (g.rects f).contains).card : ℚ)
        = ((Finset.univ.filter fun x => decide ((g.rects f).contains x) = true).card : ℚ) := by
          congr 2; ext x; simp
      _ = _ := by rw [card_filter_equiv_prod' e, Nat.cast_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Nat.cast_mul, ← Finset.card_product]
          congr 2; ext ⟨p, q⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            decide_eq_true_eq]
          exact hAB f z p q
  have hR1card : ∀ f, ((Finset.univ.filter fun x =>
      (g.rects f).contains x ∧ CHSP 3 k s hs x = true).card : ℚ) =
      Finset.univ.sum (fun z => ((((Az f z) ×ˢ (Bz f z)).filter fun pq =>
        CHSP 3 k s hs (e (z, pq)) = true).card : ℚ)) := by
    intro f
    calc ((Finset.univ.filter fun x => (g.rects f).contains x ∧ CHSP 3 k s hs x = true).card : ℚ)
        = ((Finset.univ.filter fun x =>
            decide ((g.rects f).contains x ∧ CHSP 3 k s hs x = true) = true).card : ℚ) := by
          congr 2; ext x; simp
      _ = _ := by rw [card_filter_equiv_prod' e, Nat.cast_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 2; ext ⟨p, q⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            decide_eq_true_eq]
          rw [hAB f z p q]
  have hPerF : ∀ f, |((Finset.univ.filter fun x =>
      (g.rects f).contains x ∧ CHSP 3 k s hs x = true).card : ℚ) -
        4 / 9 * ((Finset.univ.filter (g.rects f).contains).card : ℚ)| ≤
      Finset.univ.sum (fun z => if (Az f z).card * (Bz f z).card = 0 then 0 else 2 * (14 : ℚ) ^ r) := by
    intro f
    rw [hR1card f, hRcard f, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun z _ => hSlice f z)
  have hCountZ : ∀ z, ((Finset.univ : Finset (g.C → Bool)).filter fun f =>
      ¬ (Az f z).card * (Bz f z).card = 0).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro f hf f' hf'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf hf'
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp (left_ne_zero_of_mul hf)
    obtain ⟨q, hq⟩ := Finset.card_ne_zero.mp (right_ne_zero_of_mul hf)
    obtain ⟨p', hp'⟩ := Finset.card_ne_zero.mp (left_ne_zero_of_mul hf')
    obtain ⟨q', hq'⟩ := Finset.card_ne_zero.mp (right_ne_zero_of_mul hf')
    have h1 := (hAB f z p q).mpr ⟨hp, hq⟩
    have h2 := (hAB f' z p' q').mpr ⟨hp', hq'⟩
    unfold PseudoRectangle.contains at h1 h2
    funext c
    have hc1 : c.val ∈ (g.rects f).C := by rw [(g.hShape f).2.2.1]; exact c.property
    have hc2 : c.val ∈ (g.rects f').C := by rw [(g.hShape f').2.2.1]; exact c.property
    show f ⟨c.val, c.property⟩ = f' ⟨c.val, c.property⟩
    rw [← (g.hShape f).2.2.2 c.val c.property, ← (g.hShape f').2.2.2 c.val c.property,
      ← h1.1 c.val hc1, ← h2.1 c.val hc2]
    exact hC' f z p p' q q' c.val hc1
  have hE0 : (0 : ℚ) ≤ 2 * 14 ^ r := by positivity
  have hTot : (Finset.univ : Finset (g.C → Bool)).sum (fun f =>
      |((Finset.univ.filter fun x => (g.rects f).contains x ∧ CHSP 3 k s hs x = true).card : ℚ) -
        4 / 9 * ((Finset.univ.filter (g.rects f).contains).card : ℚ)|) ≤
      (Finset.univ : Finset ((↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool))).card *
        (2 * 14 ^ r) := by
    calc _ ≤ (Finset.univ : Finset (g.C → Bool)).sum (fun f => Finset.univ.sum (fun z =>
            if (Az f z).card * (Bz f z).card = 0 then 0 else 2 * (14 : ℚ) ^ r)) :=
          Finset.sum_le_sum fun f _ => hPerF f
      _ = Finset.univ.sum (fun z => (Finset.univ : Finset (g.C → Bool)).sum (fun f =>
            if (Az f z).card * (Bz f z).card = 0 then 0 else 2 * (14 : ℚ) ^ r)) := Finset.sum_comm
      _ ≤ Finset.univ.sum (fun _ => 2 * (14 : ℚ) ^ r) := Finset.sum_le_sum fun z _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
          have hq : (((Finset.univ : Finset (g.C → Bool)).filter fun f =>
              ¬ (Az f z).card * (Bz f z).card = 0).card : ℚ) ≤ 1 := by exact_mod_cast hCountZ z
          exact mul_le_of_le_one_left hE0 hq
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZcard : ((Finset.univ : Finset ((↥(pairsCompl sysL) → Bool) ×
      (↥(pairsCompl sysR) → Bool))).card : ℚ) * 16 ^ r = 2 ^ (2 * s ^ (k + 1)) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, Fintype.card_coe]
    have hL : (pairsCompl sysL).card + 2 * r = s ^ (k + 1) := sysL.card_compl hk
    have hR : (pairsCompl sysR).card + 2 * r = s ^ (k + 1) := sysR.card_compl hk
    push_cast
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  calc _ ≤ (Finset.univ : Finset ((↥(pairsCompl sysL) → Bool) × (↥(pairsCompl sysR) → Bool))).card *
        (2 * 14 ^ r) * (16 : ℚ) ^ r := mul_le_mul_of_nonneg_right hTot (by positivity)
    _ = 2 * 14 ^ r * ((Finset.univ : Finset ((↥(pairsCompl sysL) → Bool) ×
        (↥(pairsCompl sysR) → Bool))).card * 16 ^ r) := by ring
    _ = _ := by rw [hZcard]


private theorem preimage_emb_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (emb : α ↪ β) (S : Finset α) (T : Finset β) :
    (S.filter fun v => emb v ∈ T).card = (T ∩ S.map emb).card := by
  rw [← Finset.card_map emb]
  congr 1; ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha, hT⟩, rfl⟩; exact ⟨hT, a, ha, rfl⟩
  · rintro ⟨hT, a, ha, rfl⟩; exact ⟨a, ⟨ha, hT⟩, rfl⟩

private theorem seven_eighths_pow_le_half_div6 (r : Nat) :
    (7 / 8 : ℚ) ^ r ≤ (1 / 2 : ℚ) ^ (r / 6) := by
  have h6 : (7 / 8 : ℚ) ^ 6 ≤ 1 / 2 := by norm_num
  have h1 : (7 / 8 : ℚ) ^ r ≤ ((7 / 8 : ℚ) ^ 6) ^ (r / 6) := by
    have := pow_le_pow_of_le_one (by norm_num) (by norm_num : (7 / 8 : ℚ) ≤ 1)
      (show 6 * (r / 6) ≤ r by omega)
    rwa [pow_mul] at this
  exact le_trans h1 (pow_le_pow_left₀ (by positivity) h6 _)

private theorem yao_rect_sum_le {n : Nat} (f : BoolInput n → Bool) (B : SyntacticBP n)
    (R : Finset (BoolInput n)) (b : Bool) (hMono : ∀ x ∈ R, B.eval x = b)
    (hC1Pos : 0 < (Finset.univ.filter fun x => f x = true).card)
    (hC0Pos : 0 < (Finset.univ.filter fun x => f x = false).card)
    (hC1LB : ((Finset.univ : Finset (BoolInput n)).card : ℚ) ≤
      3 * ((Finset.univ.filter fun x => f x = true).card : ℚ))
    (hC0LB : ((Finset.univ : Finset (BoolInput n)).card : ℚ) ≤
      3 * ((Finset.univ.filter fun x => f x = false).card : ℚ)) :
    let Nall : ℚ := ((Finset.univ : Finset (BoolInput n)).card : ℚ)
    let c1 : ℚ := ((Finset.univ.filter fun x => f x = true).card : ℚ)
    let c0 : ℚ := ((Finset.univ.filter fun x => f x = false).card : ℚ)
    let μ : BoolInput n → ℚ := fun x => if f x = true then 1 / (2 * c1) else 1 / (2 * c0)
    R.sum (fun x => μ x * (if B.eval x = f x then (1 : ℚ) else 0) - μ x * (1 / 2)) ≤
      9 / (4 * Nall) *
        (|((R.filter fun x => f x = true).card : ℚ) - 4 / 9 * (R.card : ℚ)| +
          |c1 / Nall - 4 / 9| * (R.card : ℚ)) := by
  classical
  intro Nall c1 c0 μ
  have hc1p : 0 < c1 := Nat.cast_pos.mpr hC1Pos
  have hc0p : 0 < c0 := Nat.cast_pos.mpr hC0Pos
  have hPartN : c1 + c0 = Nall := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BoolInput n)))
      (fun x => f x = true)
    have h0 : (Finset.univ.filter fun x : BoolInput n => ¬ f x = true) =
        Finset.univ.filter fun x => f x = false := by ext x; simp
    rw [h0] at h
    dsimp only [c1, c0, Nall]
    exact_mod_cast h
  have hNpos : 0 < Nall := by linarith
  let r1 : ℚ := ((R.filter fun x => f x = true).card : ℚ)
  let r0 : ℚ := ((R.filter fun x => f x = false).card : ℚ)
  have hPartR : r1 + r0 = (R.card : ℚ) := by
    have h := Finset.card_filter_add_card_filter_not (s := R) (fun x => f x = true)
    have h0 : (R.filter fun x => ¬ f x = true) = R.filter fun x => f x = false := by ext x; simp
    rw [h0] at h
    dsimp only [r1, r0]
    exact_mod_cast h
  have hSum : R.sum (fun x => μ x * (if B.eval x = f x then (1 : ℚ) else 0) - μ x * (1 / 2)) =
      (if b then (1 : ℚ) else -1) * (r1 / (4 * c1) - r0 / (4 * c0)) := by
    have hSplit := (Finset.sum_filter_add_sum_filter_not R (fun x => f x = true)
      (f := fun x => μ x * (if B.eval x = f x then (1 : ℚ) else 0) - μ x * (1 / 2))).symm
    have hF0 : (R.filter fun x => ¬ f x = true) = R.filter fun x => f x = false := by ext x; simp
    rw [hSplit, hF0]
    have h1 : (R.filter fun x => f x = true).sum
        (fun x => μ x * (if B.eval x = f x then (1 : ℚ) else 0) - μ x * (1 / 2)) =
        r1 * ((if b then (1 : ℚ) else -1) / (4 * c1)) := by
      trans (R.filter fun x => f x = true).sum (fun _ => (if b then (1 : ℚ) else -1) / (4 * c1))
      · refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hxR, hfx⟩ := Finset.mem_filter.mp hx
        rw [hMono x hxR, hfx]
        cases b <;> simp [μ, hfx] <;> ring
      · rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (R.filter fun x => f x = false).sum
        (fun x => μ x * (if B.eval x = f x then (1 : ℚ) else 0) - μ x * (1 / 2)) =
        r0 * (-(if b then (1 : ℚ) else -1) / (4 * c0)) := by
      trans (R.filter fun x => f x = false).sum (fun _ => -(if b then (1 : ℚ) else -1) / (4 * c0))
      · refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hxR, hfx⟩ := Finset.mem_filter.mp hx
        rw [hMono x hxR, hfx]
        cases b <;> simp [μ, hfx] <;> ring
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]; ring
  have hDiff : r1 / (4 * c1) - r0 / (4 * c0) =
      Nall / (4 * c1 * c0) * (r1 - c1 / Nall * (R.card : ℚ)) := by
    have hc1ne : c1 ≠ 0 := ne_of_gt hc1p
    have hc0ne : c0 ≠ 0 := ne_of_gt hc0p
    have hNne : Nall ≠ 0 := ne_of_gt hNpos
    have hr0 : r0 = (R.card : ℚ) - r1 := by linarith
    have hc0 : c0 = Nall - c1 := by linarith
    have hsub : Nall - c1 ≠ 0 := by linarith
    rw [hr0, hc0]; field_simp; ring
  have hLeAbs : (if b then (1 : ℚ) else -1) * (r1 / (4 * c1) - r0 / (4 * c0)) ≤
      |r1 / (4 * c1) - r0 / (4 * c0)| := by
    cases b
    · simpa using neg_le_abs (r1 / (4 * c1) - r0 / (4 * c0))
    · simpa using le_abs_self (r1 / (4 * c1) - r0 / (4 * c0))
  have hCoef : Nall / (4 * c1 * c0) ≤ 9 / (4 * Nall) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hTri : |r1 - c1 / Nall * (R.card : ℚ)| ≤
      |r1 - 4 / 9 * (R.card : ℚ)| + |c1 / Nall - 4 / 9| * (R.card : ℚ) := by
    have hEq : r1 - c1 / Nall * (R.card : ℚ) =
        (r1 - 4 / 9 * (R.card : ℚ)) + -(c1 / Nall - 4 / 9) * (R.card : ℚ) := by ring
    rw [hEq]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) R.card)]
  rw [hSum]
  calc _ ≤ |r1 / (4 * c1) - r0 / (4 * c0)| := hLeAbs
    _ = Nall / (4 * c1 * c0) * |r1 - c1 / Nall * (R.card : ℚ)| := by
        rw [hDiff, abs_mul, abs_of_pos (by positivity)]
    _ ≤ 9 / (4 * Nall) * |r1 - c1 / Nall * (R.card : ℚ)| :=
        mul_le_mul_of_nonneg_right hCoef (abs_nonneg _)
    _ ≤ 9 / (4 * Nall) * (|r1 - 4 / 9 * (R.card : ℚ)| + |c1 / Nall - 4 / 9| * (R.card : ℚ)) :=
        mul_le_mul_of_nonneg_left hTri (by positivity)

/-- Ceiling `4 * k * familyPParam 4 k + 1` on the exponent `L` of the `t = 4` `CHSP` partition. -/
def chspL0 (k : Nat) : Nat := 4 * k * familyPParam 4 k + 1

/-- Exponent denominator `24 * chspL0 k * pairDivisor k` of the `CHSP` lower bound. -/
def chspExpDenom (k : Nat) : Nat := 4 * 6 * chspL0 k * pairDivisor k

/-- Minimum grid side length for `chsp_bpbp_exp_lower_bound`. -/
def chspMinS (k : Nat) (ε : ℚ) : Nat :=
  hoeffdingMinS k + 48 * pairDivisor k + Nat.ceil (14 / (1 / 2 - ε)) +
    budgetMinS 6 (pairDivisor k) (chspL0 k) (k + 2)

/-- **Theorem 16 (`CHSP_3^{k+1} ∉ BPBP_k^ε`)**: for every `k ≥ 1` and error bound `ε < 1/2`,
every syntactic read-`k` bounded-error probabilistic branching program computing `CHSP 3 k s hs`
with error `ε` has size at least `2 ^ (s / chspExpDenom k)` once `s ≥ chspMinS k ε`. -/
theorem chsp_bpbp_exp_lower_bound {k s : Nat} {ε : ℚ} (hk : 1 ≤ k) (hEps : ε < 1 / 2)
    (hsMin : chspMinS k ε ≤ s) (hs : 0 < s)
    (P : SyntacticBPBP (2 * s ^ (k + 1))) (hReadK : P.IsReadK k)
    (hComp : P.ComputesWithError (CHSP 3 k s hs) ε) :
    2 ^ (s / chspExpDenom k) ≤ P.size := by
  classical
  unfold chspMinS at hsMin
  obtain ⟨hsH, hr48, hs7⟩ := large_side_facts (k := k) (s := s) (by omega)
  let n := 2 * s ^ (k + 1)
  have hnPos : 0 < n := by positivity
  let f := CHSP 3 k s hs
  let Nall : ℚ := ((Finset.univ : Finset (BoolInput n)).card : ℚ)
  let C₁ := Finset.univ.filter fun x : BoolInput n => f x = true
  let C₀ := Finset.univ.filter fun x : BoolInput n => f x = false
  have hNallEq : Nall = (2 : ℚ) ^ n := by
    simp [Nall, Fintype.card_bool, Fintype.card_fin]
  have hNallPos : 0 < Nall := by rw [hNallEq]; positivity
  obtain ⟨hBalSq, hC1LB, hC0LB⟩ := chsp_global_balance hk hsH (by omega) hs
  have hC1Pos : 0 < C₁.card := by
    have : (0 : ℚ) < C₁.card := by linarith
    exact_mod_cast this
  have hC0Pos : 0 < C₀.card := by
    have : (0 : ℚ) < C₀.card := by linarith
    exact_mod_cast this
  let μ : BoolInput n → ℚ := fun x =>
    if f x = true then 1 / (2 * (C₁.card : ℚ)) else 1 / (2 * (C₀.card : ℚ))
  have hMuNonneg : ∀ x, 0 ≤ μ x := fun x => by dsimp only [μ]; split_ifs <;> positivity
  have hMuMass : (Finset.univ : Finset (BoolInput n)).sum μ = 1 := by
    have hSp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BoolInput n))
      (fun x => f x = true) (f := μ)).symm
    have hF0 : (Finset.univ.filter fun x : BoolInput n => ¬ f x = true) = C₀ := by ext x; simp [C₀]
    rw [hSp, hF0]
    have h1 : C₁.sum μ = 1 / 2 := by
      have hc1 : (C₁.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC1Pos)
      trans C₁.sum (fun _ => 1 / (2 * (C₁.card : ℚ)))
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [μ, (Finset.mem_filter.mp hx).2]
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hC : ∀ a : ℚ, a ≠ 0 → a * (1 / (2 * a)) = 1 / 2 := fun a ha => by field_simp
        exact hC _ hc1
    have h2 : C₀.sum μ = 1 / 2 := by
      have hc0 : (C₀.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC0Pos)
      trans C₀.sum (fun _ => 1 / (2 * (C₀.card : ℚ)))
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [μ, (Finset.mem_filter.mp hx).2]
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hC : ∀ a : ℚ, a ≠ 0 → a * (1 / (2 * a)) = 1 / 2 := fun a ha => by field_simp
        exact hC _ hc0
    change C₁.sum μ + C₀.sum μ = 1
    linarith
  obtain ⟨ω, hBReadK, hBSize, hYao⟩ := P.yao_derandomize hnPos hReadK hComp μ hMuNonneg hMuMass
  let B := P.collapseCoins hnPos ω
  rcases exists_box_balanced_partition k s hk hsH with ⟨N, ⟨bp⟩⟩
  have hNMin : familyNMin 4 k ≤ N := by
    simpa [familyNMin] using bp.N_ge hsH
  let sets : Fin 4 → Finset (Fin n) := fun i =>
    match i.val with
    | 0 => bp.A.map (chspLeftEmb k s)
    | 1 => bp.B.map (chspLeftEmb k s)
    | 2 => bp.A.map (chspRightEmb k s)
    | _ => bp.B.map (chspRightEmb k s)
  have hLRDisj : ∀ S₁ S₂ : Finset (Fin (s ^ (k + 1))),
      Disjoint (S₁.map (chspLeftEmb k s)) (S₂.map (chspRightEmb k s)) := fun S₁ S₂ => by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨b, _, hb⟩
    have hVal : s ^ (k + 1) + b.val = a.val := congrArg Fin.val hb
    omega
  have hMapDisj : ∀ (emb : Fin (s ^ (k + 1)) ↪ Fin n) {S₁ S₂ : Finset (Fin (s ^ (k + 1)))},
      Disjoint S₁ S₂ → Disjoint (S₁.map emb) (S₂.map emb) := fun emb _ _ hD => by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp hD ha (emb.injective hab ▸ hb)
  have hSetsDisj : ∀ i j : Fin 4, i ≠ j → Disjoint (sets i) (sets j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [sets]
    all_goals first
      | exact absurd rfl hij
      | exact hLRDisj _ _
      | exact (hLRDisj _ _).symm
      | exact hMapDisj _ bp.hDisj
      | exact hMapDisj _ bp.hDisj.symm
  have hSetsCard : ∀ i : Fin 4, (sets i).card = N := by
    intro i; fin_cases i <;> simp [sets, bp.hCardA, bp.hCardB]
  obtain ⟨groups, hLen, hGroups, hPart⟩ :=
    lemma5_family_bp_partition hk (by norm_num : 2 ≤ 4) hNMin sets hSetsDisj hSetsCard B hBReadK
  let r := s / pairDivisor k
  let w : BoolInput n → ℚ := fun x =>
    μ x * (if B.eval x = f x then (1 : ℚ) else 0) - μ x * (1 / 2)
  have hAdv : 1 / 2 - ε ≤ (Finset.univ : Finset (BoolInput n)).sum w := by
    have hSub : (Finset.univ : Finset (BoolInput n)).sum w =
        (Finset.univ : Finset (BoolInput n)).sum
          (fun x => μ x * (if B.eval x = f x then (1 : ℚ) else 0)) - 1 / 2 := by
      simp only [w, Finset.sum_sub_distrib, ← Finset.sum_mul, hMuMass, one_mul]
    linarith
  have hBalAbs : |(C₁.card : ℚ) / Nall - 4 / 9| ≤ 2 * (7 / 8 : ℚ) ^ r := by
    have hNne : Nall ≠ 0 := ne_of_gt hNallPos
    have hDiv : ((C₁.card : ℚ) / Nall - 4 / 9) ^ 2 ≤ 2 * (3 / 4 : ℚ) ^ r := by
      have hMul : ((C₁.card : ℚ) / Nall - 4 / 9) ^ 2 * Nall ^ 2 =
          ((C₁.card : ℚ) - 4 / 9 * Nall) ^ 2 := by
        have hC : ∀ a b : ℚ, b ≠ 0 → (a / b - 4 / 9) ^ 2 * b ^ 2 = (a - 4 / 9 * b) ^ 2 :=
          fun a b hb => by field_simp
        exact hC (C₁.card : ℚ) Nall hNne
      have hPos2 : 0 < Nall ^ 2 := by positivity
      exact le_of_mul_le_mul_right (by linarith) hPos2
    have h34 : (3 / 4 : ℚ) ^ r ≤ ((7 / 8 : ℚ) ^ 2) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have hSq : ((C₁.card : ℚ) / Nall - 4 / 9) ^ 2 ≤ (2 * (7 / 8 : ℚ) ^ r) ^ 2 := by
      have h2 : (2 * (7 / 8 : ℚ) ^ r) ^ 2 = 4 * ((7 / 8 : ℚ) ^ 2) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have hnn : 0 ≤ ((7 / 8 : ℚ) ^ 2) ^ r := by positivity
      linarith
    exact abs_le_of_sq_le_sq hSq (by positivity)
  have hGroupSum : ∀ g ∈ groups,
      (Finset.univ : Finset (g.C → Bool)).sum
        (fun fi => (Finset.univ.filter (g.rects fi).contains).sum w) ≤
      9 / 2 * (7 / 8 : ℚ) ^ r +
        9 / (4 * Nall) * |(C₁.card : ℚ) / Nall - 4 / 9| *
          (Finset.univ : Finset (g.C → Bool)).sum
            (fun fi => ((Finset.univ.filter (g.rects fi).contains).card : ℚ)) := by
    intro g hg
    obtain ⟨hEval, -, -, hU, hW⟩ := hGroups g hg
    have hUL : 2 * N < (g.U ∩ bp.A.map (chspLeftEmb k s)).card * (3 * 2 ^ k) := hU 0
    have hWL : 2 * N < (g.W ∩ bp.B.map (chspLeftEmb k s)).card * (3 * 2 ^ k) := hW 1
    have hUR : 2 * N < (g.U ∩ bp.A.map (chspRightEmb k s)).card * (3 * 2 ^ k) := hU 2
    have hWR : 2 * N < (g.W ∩ bp.B.map (chspRightEmb k s)).card * (3 * 2 ^ k) := hW 3
    rw [← preimage_emb_card (chspLeftEmb k s) bp.A g.U] at hUL
    rw [← preimage_emb_card (chspLeftEmb k s) bp.B g.W] at hWL
    rw [← preimage_emb_card (chspRightEmb k s) bp.A g.U] at hUR
    rw [← preimage_emb_card (chspRightEmb k s) bp.B g.W] at hWR
    obtain ⟨sysL, haL, hbL⟩ := exists_identity_pair_system (hs := hs) hk hsH bp _ _
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hUL hWL
    obtain ⟨sysR, haR, hbR⟩ := exists_identity_pair_system (hs := hs) hk hsH bp _ _
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hUR hWR
    have hDisc := chsp_group_disc_bound hk sysL sysR g
      (fun t => (Finset.mem_filter.mp (haL t)).2) (fun t => (Finset.mem_filter.mp (hbL t)).2)
      (fun t => (Finset.mem_filter.mp (haR t)).2) (fun t => (Finset.mem_filter.mp (hbR t)).2)
    have hDiscDiv : (Finset.univ : Finset (g.C → Bool)).sum (fun fi =>
        |((Finset.univ.filter fun x => (g.rects fi).contains x ∧ f x = true).card : ℚ) -
          4 / 9 * ((Finset.univ.filter (g.rects fi).contains).card : ℚ)|) ≤
        2 * (7 / 8 : ℚ) ^ r * Nall := by
      rw [← hNallEq] at hDisc
      have h16 : (0 : ℚ) < 16 ^ r := by positivity
      refine le_of_mul_le_mul_right ?_ h16
      have h14 : 2 * (7 / 8 : ℚ) ^ r * Nall * 16 ^ r = 2 * (14 : ℚ) ^ r * Nall := by
        have hPow : (7 / 8 : ℚ) ^ r * 16 ^ r = 14 ^ r := by rw [← mul_pow]; norm_num
        calc 2 * (7 / 8 : ℚ) ^ r * Nall * 16 ^ r = 2 * ((7 / 8 : ℚ) ^ r * 16 ^ r) * Nall := by ring
          _ = 2 * (14 : ℚ) ^ r * Nall := by rw [hPow]
      rw [h14]; exact hDisc
    have hPerRect : ∀ fi : g.C → Bool,
        (Finset.univ.filter (g.rects fi).contains).sum w ≤
        9 / (4 * Nall) *
          (|((Finset.univ.filter fun x => (g.rects fi).contains x ∧ f x = true).card : ℚ) -
              4 / 9 * ((Finset.univ.filter (g.rects fi).contains).card : ℚ)| +
            |(C₁.card : ℚ) / Nall - 4 / 9| *
              ((Finset.univ.filter (g.rects fi).contains).card : ℚ)) := by
      intro fi
      have hSub := yao_rect_sum_le f B (Finset.univ.filter (g.rects fi).contains) g.bit
        (fun x hx => by rw [← hEval]; exact g.hMono fi x (Finset.mem_filter.mp hx).2)
        hC1Pos hC0Pos hC1LB hC0LB
      have hFlt : ((Finset.univ.filter (g.rects fi).contains).filter fun x => f x = true) =
          Finset.univ.filter fun x => (g.rects fi).contains x ∧ f x = true := by
        ext x; simp
      simpa only [hFlt] using hSub
    have hCan : ∀ x y : ℚ, x ≠ 0 → 9 / (4 * x) * (2 * y * x) = 9 / 2 * y := fun x y hx => by
      field_simp; ring
    have hCoefNn : 0 ≤ 9 / (4 * Nall) :=
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) hNallPos.le)
    have hT1 : 9 / (4 * Nall) * (Finset.univ : Finset (g.C → Bool)).sum (fun fi =>
        |((Finset.univ.filter fun x => (g.rects fi).contains x ∧ f x = true).card : ℚ) -
          4 / 9 * ((Finset.univ.filter (g.rects fi).contains).card : ℚ)|) ≤
        9 / 2 * (7 / 8 : ℚ) ^ r := by
      rw [← hCan Nall ((7 / 8 : ℚ) ^ r) (ne_of_gt hNallPos)]
      exact mul_le_mul_of_nonneg_left hDiscDiv hCoefNn
    have hS1 : (Finset.univ : Finset (g.C → Bool)).sum
          (fun fi => (Finset.univ.filter (g.rects fi).contains).sum w) ≤
        (Finset.univ : Finset (g.C → Bool)).sum (fun fi => 9 / (4 * Nall) *
          (|((Finset.univ.filter fun x => (g.rects fi).contains x ∧ f x = true).card : ℚ) -
              4 / 9 * ((Finset.univ.filter (g.rects fi).contains).card : ℚ)| +
            |(C₁.card : ℚ) / Nall - 4 / 9| *
              ((Finset.univ.filter (g.rects fi).contains).card : ℚ))) :=
      Finset.sum_le_sum fun fi _ => hPerRect fi
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc] at hS1
    exact le_trans hS1 (add_le_add_left hT1 _)
  have hListLe : ∀ (gs : List (RectGroup n)), (∀ g ∈ gs, g ∈ groups) →
      (gs.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
        (fun fi => (Finset.univ.filter (g.rects fi).contains).sum w)).sum ≤
      (gs.length : ℚ) * (9 / 2 * (7 / 8 : ℚ) ^ r) +
        9 / (4 * Nall) * |(C₁.card : ℚ) / Nall - 4 / 9| *
          (gs.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
            (fun fi => ((Finset.univ.filter (g.rects fi).contains).card : ℚ))).sum := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons g rest ih =>
        intro hmem
        have hg := hGroupSum g (hmem g (List.mem_cons_self))
        have hr := ih fun g' h' => hmem g' (List.mem_cons_of_mem g h')
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  have hSumOne : (groups.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
      (fun fi => ((Finset.univ.filter (g.rects fi).contains).card : ℚ))).sum = Nall := by
    have h1 := (rectGroups_sum_eq groups hPart (fun _ => (1 : ℚ))).symm
    simpa [Nall] using h1
  let L := if N ≤ familyPParam 4 k then 4 * k * familyPParam 4 k + 1
    else 2 * familyPParam 4 k - 1
  let K := (1 + (B.numVertices + 1 + (B.numVertices + 1) * (2 * n + 1))) ^ L
  have hSumAll : (Finset.univ : Finset (BoolInput n)).sum w ≤
      (2 * K : ℚ) * (9 / 2 * (7 / 8 : ℚ) ^ r) + 9 / 2 * (7 / 8 : ℚ) ^ r := by
    rw [rectGroups_sum_eq groups hPart w]
    have h1 := hListLe groups (fun _ h => h)
    rw [hSumOne] at h1
    have hLenQ : (groups.length : ℚ) ≤ 2 * (K : ℚ) := by exact_mod_cast hLen
    have hNne : Nall ≠ 0 := ne_of_gt hNallPos
    have h2 : 9 / (4 * Nall) * |(C₁.card : ℚ) / Nall - 4 / 9| * Nall ≤ 9 / 2 * (7 / 8 : ℚ) ^ r := by
      have hCancel : 9 / (4 * Nall) * |(C₁.card : ℚ) / Nall - 4 / 9| * Nall =
          9 / 4 * |(C₁.card : ℚ) / Nall - 4 / 9| := by
        have hC : ∀ x y : ℚ, x ≠ 0 → 9 / (4 * x) * y * x = 9 / 4 * y := fun x y hx => by
          field_simp
        exact hC Nall _ hNne
      rw [hCancel]; linarith
    have h3 : (groups.length : ℚ) * (9 / 2 * (7 / 8 : ℚ) ^ r) ≤
        (2 * (K : ℚ)) * (9 / 2 * (7 / 8 : ℚ) ^ r) :=
      mul_le_mul_of_nonneg_right hLenQ (by positivity)
    linarith
  have hK1 : (1 : ℚ) ≤ (K : ℚ) := by
    have : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hBoundQ : (1 / 2 - ε) ≤ 14 * (K : ℚ) * (7 / 8 : ℚ) ^ r := by
    have hK14 : (2 * (K : ℚ)) * (9 / 2) + 9 / 2 ≤ 14 * (K : ℚ) := by linarith
    calc 1 / 2 - ε ≤ (Finset.univ : Finset (BoolInput n)).sum w := hAdv
      _ ≤ (2 * (K : ℚ)) * (9 / 2 * (7 / 8 : ℚ) ^ r) + 9 / 2 * (7 / 8 : ℚ) ^ r := hSumAll
      _ = ((2 * (K : ℚ)) * (9 / 2) + 9 / 2) * (7 / 8 : ℚ) ^ r := by ring
      _ ≤ 14 * (K : ℚ) * (7 / 8 : ℚ) ^ r := mul_le_mul_of_nonneg_right hK14 (by positivity)
  have hDiv6 : 2 ^ (r / 6) ≤ Nat.ceil (14 / (1 / 2 - ε)) * K := by
    have h78 := seven_eighths_pow_le_half_div6 r
    have hDelta : 0 < 1 / 2 - ε := by linarith
    have hQ1 : (1 / 2 - ε) ≤ 14 * (K : ℚ) * (1 / 2 : ℚ) ^ (r / 6) :=
      le_trans hBoundQ (mul_le_mul_of_nonneg_left h78 (by positivity))
    have hQ2 : (1 / 2 - ε) * (2 : ℚ) ^ (r / 6) ≤ 14 * (K : ℚ) := by
      have hInv : (1 / 2 : ℚ) ^ (r / 6) * (2 : ℚ) ^ (r / 6) = 1 := by
        rw [← mul_pow]; norm_num
      have := mul_le_mul_of_nonneg_right hQ1 (show (0 : ℚ) ≤ (2 : ℚ) ^ (r / 6) by positivity)
      rw [mul_assoc, hInv, mul_one] at this
      exact this
    have hQ3 : (2 : ℚ) ^ (r / 6) ≤ (14 / (1 / 2 - ε)) * (K : ℚ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hDelta]; linarith
    have hCeil : 14 / (1 / 2 - ε) ≤ (Nat.ceil (14 / (1 / 2 - ε)) : ℚ) := Nat.le_ceil _
    have hQ4 : (2 : ℚ) ^ (r / 6) ≤ (Nat.ceil (14 / (1 / 2 - ε)) : ℚ) * (K : ℚ) :=
      le_trans hQ3 (mul_le_mul_of_nonneg_right hCeil (Nat.cast_nonneg K))
    exact_mod_cast hQ4
  by_contra hne
  have hlt : P.size < 2 ^ (s / chspExpDenom k) := not_le.mp hne
  have hSle : B.numVertices + 1 ≤ 2 ^ (s / chspExpDenom k) := by
    have : B.numVertices ≤ P.size := hBSize
    omega
  have hLle : L ≤ chspL0 k := by
    dsimp only [L, chspL0]
    split_ifs
    · exact le_rfl
    · have := Nat.mul_le_mul_right (familyPParam 4 k) hk
      rw [mul_assoc]; omega
  have hn : 2 * n + 3 ≤ s ^ (k + 2) := two_n_add_three_le (k := k) hs7 2 le_rfl
  have hBud := size_budget_lt (q := 6) (M := Nat.ceil (14 / (1 / 2 - ε)))
    (S := B.numVertices + 1) (by norm_num) (pairDivisor_pos k) hLle hn (by omega) (by omega) hSle
  exact absurd (lt_of_le_of_lt hDiv6 hBud) (lt_irrefl _)

end PNP.Thathachar98
