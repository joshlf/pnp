/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CommunicationComplexityClassesCore
import PNP.GHR25Gamma2AndFourierSeparationTheorem
import PNP.GHR25RankOneEqualityCore
import PNP.XORCommFourierSparsityCore

/-!
# Blocky Covers, `NP^{Eq}`, `P^{HD_k}`, & Patched `FHHH '24 Prop 4.1` (`GHR '25`)

This module formalizes the combinatorial nondeterministic Equality-oracle separation (`Theorem 12`),
the fractional-to-integral blocky cover framework (`Proposition 24` and `Lemma 11`), and the
inlined, patched reduction from arbitrary-dimension `k`-Hamming Distance queries to `Eq` queries
(`Proposition 4.1` of Fang–Hambardzumyan–Harms–Hatami *STOC '24*, `Remark 15`, and `Corollary 5`):

1. **Blocky Matrices, Fractional Blocky Covers, `Proposition 24`, & `Lemma 11` (`Section 1`):**
   - Defines `IsBlockyMatrix`, `HasBlockyCover` (`bc(f) ≤ r`), `FracBlockyCover` (`fbc(f)`), and
     `HasFracBlockyCover`.
   - Proves `Proposition 24`: all-`0`-safe complementation `fbc(¬ B) ≤ 4` using `[k] ⊔ {⊥_A, ⊥_B}`
     (`prop24_1_blocky_comp_fbc`), product closure (`prop24_2_and_fbc`), union closure
     (`prop24_3_or_fbc`), and pure-`ℚ` Bernoulli derandomization `bc(f) ≤ ⌈fbc(f)⌉ · (log₂ N + 1)`
     for nontrivial `f` on `N = |X| · |Y| ≥ 2` (`prop24_4_fbc_to_bc`, zero `Real.exp`).
   - Proves `Lemma 11` (`lemma11_detEq_to_fbc`, `lemma11_ndeq_to_fbc`, `lemma11_ndeq_to_bc`) with
     explicit `depth = 0` (`5^0 = 1`) handling and `2^m · 5^d < 2^{3(m+d)}` for `m + d ≥ 1`.
2. **`Theorem 12` (`bc(RankOne_n) > 2^{n / 200}` for `n ≥ 70` & `BPP₀^{cc} ⊈ NP^{Eq}`, `Section 2`):**
   - Extracts large monochromatic rectangles (`Claim 13`: `R_n ≤ 2 · K · |U|, 2 · K · |V|`) from any
     size-`K` blocky cover of `rankOneComm n` using exact `R_n = (2^n - 1)^2 + 1`.
   - Replaces Shannon entropy in `Claim 14` with elementary `ℕ`-product counting on consecutive pairs
     `m = n / 2` plus `n % 2` (`15^m · 2^{6n} < 16^m · |U|^3` forces `2m < 3 |G_A|`), finding a
     shared `16`-full pair `j₀ ∈ G_A ∩ G_B` and embedding an explicit `2 × 2` identity `I₂`
     contradiction.
   - Concludes `bc(RankOne_n) > 2^{n / 200}` for `n ≥ 70` and `rankOneFamily ∉ InNPEqcc`, separating
     `coRP₀^{cc} ⊆ BPP₀^{cc}` from `NP^{Eq}`.
3. **Inlined Patched `FHHH '24 Proposition 4.1`, `Remark 15`, & `Corollary 5` (`Section 3`):**
   - Proves `Lemma 4.3` (`N ≥ 2` finite-set partition at Hamming threshold `2 · ⌈log₂ N⌉ + 1`),
     `Proposition 4.4` (`GT` binary search on `b`-bit integers in `≤ ⌈log₂ b⌉ + 2` `Eq` queries),
     repaired `BoundedDiameter` (with flipped `Eq(S₁, T₁) = 1 → (S₂, T₂)` branch polarity and
     explicit return `Eq(S, T)` query), and repaired `ThresholdDistance` with exact additive
     constant `A := BD + 10` (`WithinCost 0 (tdCap A k)` yielding `Q_ok(t) ≤ A · t - 6` for `t ≥ 1`
     and `Q_⊥(k) ≤ (A + 3) · k + 6`).
   - Lifts arbitrary-dimension `DetHDkProtocol` depth `q` to `DetEqProtocol` depth `O(q · k log N)`
     (`remark15_detHDk_to_detEq`), proving `D^{HD_k}(RankOne_n) = Ω(n / (k log n))` and
     `rankOneFamily ∉ InPHDkcc k` for every fixed `k` (`Corollary 5`).

## References

- Mika Göös, Nathaniel Harms, and Artur Riazanov (2025), *Equality Is Far Weaker Than
  Constant-Cost Communication*, *APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
  `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`.
- Yuting Fang, Lianna Hambardzumyan, Nathaniel Harms, and Pooya Hatami (2024), *No Complete
  Problem for Constant-Cost Randomized Communication*, *56th ACM STOC* / `arXiv:2404.00812`,
  `https://doi.org/10.48550/arXiv.2404.00812` (`Section 4.1`, `Proposition 4.1`).
-/

set_option autoImplicit false

namespace PNP.GHR25BlockyCoverNDEqAndHDkTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.CHHS23PointLineCRTProtocolCore (DetEqProtocol HasDeqCost)
open PNP.XORCommFourierSparsityCore (vecXor vecXor_comm vecXor_cancel_left)
open PNP.CommunicationComplexityClassesCore (CommFamily PolylogCost)
open PNP.GHR25RankOneEqualityCore (unflatMat flatMat rectMat IsRankOneBoolMat
  isRankOneBoolMat_iff_rows_eq rankOneBool rankOneBool_eq_true_iff rankOneComm
  rankOneCount one_le_rankOneCount thirtyone_mul_two_pow_le_thirtytwo_mul_rankOneCount
  card_rankOneComm_ones HasNDeqCost HasNDeqTotalCost InBPP0cc InCoRP0cc InPEqcc InNPEqcc
  inPEqcc_to_inNPEqcc rankOneFamily rankOneFamily_in_coRP0cc rankOneFamily_in_BPP0cc)
open PNP.GHR25Gamma2AndFourierSeparationTheorem (thm4_deq_rankOne_linear_lb)

/-! ## Section 1: Blocky Matrices, `bc(f)`, Fractional Blocky Covers (`Prop 24`), & `Lemma 11` -/

/-- A Boolean matrix `B : X → Y → Bool` is **blocky** (`IsBlockyMatrix B`) if there exist `k : ℕ`
and maps `a : X → Option (Fin k)`, `b : Y → Option (Fin k)` such that
`B x y = true` iff `a x = some c ∧ b y = some c` for some shared label `c : Fin k`. -/
def IsBlockyMatrix {X Y : Type} (B : X → Y → Bool) : Prop :=
  ∃ (k : ℕ) (a : X → Option (Fin k)) (b : Y → Option (Fin k)),
    ∀ x y, B x y = decide (∃ c : Fin k, a x = some c ∧ b y = some c)

/-- The all-`false` matrix is blocky (`k = 0`). -/
theorem isBlockyMatrix_allFalse (X Y : Type) :
    IsBlockyMatrix (fun (_ : X) (_ : Y) => false) :=
  ⟨0, fun _ => none, fun _ => none, fun _ _ => by simp⟩

/-- The all-`true` matrix is blocky (`k = 1`). -/
theorem isBlockyMatrix_allTrue (X Y : Type) :
    IsBlockyMatrix (fun (_ : X) (_ : Y) => true) :=
  ⟨1, fun _ => some 0, fun _ => some 0, fun _ _ => by simp⟩

/-- Every Boolean `1`-rectangle `u x && v y` is a blocky matrix (`k = 1`). -/
theorem isBlockyMatrix_rect {X Y : Type} (u : X → Bool) (v : Y → Bool) :
    IsBlockyMatrix (fun x y => u x && v y) := by
  refine ⟨1, fun x => if u x then some 0 else none, fun y => if v y then some 0 else none,
    fun x y => ?_⟩
  cases hu : u x <;> cases hv : v y <;> simp

/-- Blocky matrices are closed under entrywise Boolean conjunction (`B₁ && B₂`). -/
theorem isBlockyMatrix_and {X Y : Type} {B₁ B₂ : X → Y → Bool}
    (h1 : IsBlockyMatrix B₁) (h2 : IsBlockyMatrix B₂) :
    IsBlockyMatrix (fun x y => B₁ x y && B₂ x y) := by
  classical
  obtain ⟨k₁, a₁, b₁, hB1⟩ := h1
  obtain ⟨k₂, a₂, b₂, hB2⟩ := h2
  let e : Fin k₁ × Fin k₂ ≃ Fin (Fintype.card (Fin k₁ × Fin k₂)) := Fintype.equivFin _
  refine ⟨Fintype.card (Fin k₁ × Fin k₂),
    fun x => match a₁ x, a₂ x with | some c₁, some c₂ => some (e (c₁, c₂)) | _, _ => none,
    fun y => match b₁ y, b₂ y with | some d₁, some d₂ => some (e (d₁, d₂)) | _, _ => none,
    fun x y => ?_⟩
  dsimp only
  rw [Bool.eq_iff_iff, hB1 x y, hB2 x y]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c, hc, hd⟩, ⟨d, hc2, hd2⟩⟩
    exact ⟨e (c, d), by simp [hc, hc2], by simp [hd, hd2]⟩
  · rintro ⟨w, hw1, hw2⟩
    cases ha1 : a₁ x with
    | none => simp [ha1] at hw1
    | some c₁ =>
        cases ha2 : a₂ x with
        | none => simp [ha1, ha2] at hw1
        | some c₂ =>
            cases hb1 : b₁ y with
            | none => simp [hb1] at hw2
            | some d₁ =>
                cases hb2 : b₂ y with
                | none => simp [hb1, hb2] at hw2
                | some d₂ =>
                    simp only [ha1, ha2] at hw1
                    simp only [hb1, hb2] at hw2
                    have hw : e (c₁, c₂) = e (d₁, d₂) := Option.some.inj (hw1.trans hw2.symm)
                    rcases Prod.mk.inj (e.injective hw) with ⟨rfl, rfl⟩
                    exact ⟨⟨c₁, rfl, rfl⟩, ⟨c₂, rfl, rfl⟩⟩

/-- Every equality-oracle query `decide (a x = b y)` over a finite Alice domain `X` is blocky. -/
theorem isBlockyMatrix_eq {X Y Z : Type} [Fintype X] [DecidableEq Z] (a : X → Z) (b : Y → Z) :
    IsBlockyMatrix (fun x y => decide (a x = b y)) := by
  classical
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let key : Z → Option (Fin (Fintype.card X)) := fun z =>
    if h : ∃ x₀ : X, a x₀ = z then some (eX (Classical.choose h)) else none
  refine ⟨Fintype.card X, fun x => key (a x), fun y => key (b y), fun x y => ?_⟩
  dsimp only
  rw [decide_eq_decide]
  constructor
  · intro heq
    have hx : ∃ x₀ : X, a x₀ = a x := ⟨x, rfl⟩
    refine ⟨eX (Classical.choose hx), ?_, ?_⟩
    · dsimp only [key]; split_ifs; rfl
    · rw [← heq]; dsimp only [key]; split_ifs; rfl
  · rintro ⟨c, ha, hb⟩
    dsimp only [key] at ha hb
    split_ifs at ha with hax
    split_ifs at hb with hby
    have hxc : eX (Classical.choose hax) = eX (Classical.choose hby) :=
      Option.some.inj (ha.trans hb.symm)
    have hch : Classical.choose hax = Classical.choose hby := eX.injective hxc
    exact (Classical.choose_spec hax).symm.trans
      (hch ▸ Classical.choose_spec hby)

/-- Integral blocky cover bound `HasBlockyCover f r` (`bc(f) ≤ r`): there exist `r` blocky
matrices `mats i` supported inside `f⁻¹(true)` whose union equals `f⁻¹(true)`. -/
def HasBlockyCover {X Y : Type} (f : X → Y → Bool) (r : ℕ) : Prop :=
  ∃ mats : Fin r → (X → Y → Bool),
    (∀ i, IsBlockyMatrix (mats i)) ∧
    (∀ i x y, mats i x y = true → f x y = true) ∧
    (∀ x y, f x y = true → ∃ i, mats i x y = true)

/-- Fractional blocky cover `FracBlockyCover f` covering every `1`-entry of `f` with nonnegative
rational weights totaling `totalWeight` while assigning `0` weight to every `0`-entry of `f`. -/
structure FracBlockyCover {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) where
  -- Number of blocky matrices in the fractional cover.
  m : ℕ
  -- Component blocky matrices.
  mats : Fin m → (X → Y → Bool)
  -- Nonnegative rational weights on the component blocky matrices.
  wts : Fin m → ℚ
  -- Blockiness certificate for each component matrix.
  blocky : ∀ i, IsBlockyMatrix (mats i)
  -- Nonnegativity of weights.
  wts_nn : ∀ i, 0 ≤ wts i
  -- Exact zero-weight condition on `f⁻¹(false)`.
  zero_eq : ∀ x y, f x y = false → ∑ i : Fin m, wts i * (if mats i x y then 1 else 0) = 0
  -- Fractional covering condition `≥ 1` on `f⁻¹(true)`.
  one_ge : ∀ x y, f x y = true → 1 ≤ ∑ i : Fin m, wts i * (if mats i x y then 1 else 0)

/-- Total fractional weight `∑ i, C.wts i` of a fractional blocky cover. -/
def FracBlockyCover.totalWeight {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (C : FracBlockyCover f) : ℚ :=
  ∑ i : Fin C.m, C.wts i

/-- Total weight of any fractional blocky cover is nonnegative. -/
theorem FracBlockyCover.totalWeight_nonneg {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (C : FracBlockyCover f) : 0 ≤ C.totalWeight :=
  Finset.sum_nonneg fun i _ => C.wts_nn i

/-- Fractional blocky cover bound `fbc(f) ≤ w`. -/
def HasFracBlockyCover {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (w : ℚ) : Prop :=
  ∃ C : FracBlockyCover f, C.totalWeight ≤ w

private theorem card_fin_fun_fix_two {k : ℕ} (a b : Fin (k + 2)) (hne : a ≠ b) :
    (Finset.univ.filter fun p : Fin (k + 2) → Bool => p a = true ∧ p b = false).card =
      2 ^ k := by
  classical
  let R : Type := {j : Fin (k + 2) // j ≠ a ∧ j ≠ b}
  have hcard_R : Fintype.card R = k := by
    let S : Finset (Fin (k + 2)) := {a, b}
    have hScard : S.card = 2 := Finset.card_pair hne
    have hcomp : Fintype.card R = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext j
      simp [S, not_or]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hScard]
    omega
  have hbij : (Finset.univ.filter fun p : Fin (k + 2) → Bool => p a = true ∧ p b = false).card =
      (Finset.univ : Finset (R → Bool)).card := by
    refine Finset.card_bij (fun p _ j => p j.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ h₁ p₂ h₂ heq
      have hp1 := (Finset.mem_filter.mp h₁).2
      have hp2 := (Finset.mem_filter.mp h₂).2
      funext j
      by_cases hja : j = a
      · subst hja; exact hp1.1.trans hp2.1.symm
      · by_cases hjb : j = b
        · subst hjb; exact hp1.2.trans hp2.2.symm
        · exact congrFun heq ⟨j, hja, hjb⟩
    · intro q _
      refine ⟨fun j => if j = a then true else if j = b then false else
          if h : j ≠ a ∧ j ≠ b then q ⟨j, h⟩ else false, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp
        · simp [hne.symm]
      · funext ⟨j, hja, hjb⟩
        simp [hja, hjb]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard_R]

/-- **Proposition 24(1) (`Claim 25`, `[GHR25-E4]` All-`0`-Safe Blocky Complementation):**
the Boolean complement `!B` of any blocky matrix `B` admits a fractional blocky cover of total
weight at most `4` via embedding into `[k] ⊔ {⊥_A, ⊥_B}` so all-`0` rows and columns stay valid. -/
theorem prop24_1_blocky_comp_fbc {X Y : Type} [Fintype X] [Fintype Y]
    {B : X → Y → Bool} (hB : IsBlockyMatrix B) :
    HasFracBlockyCover (fun x y => !B x y) 4 := by
  classical
  obtain ⟨k, a, b, hBspec⟩ := hB
  let e : (Fin (k + 2) → Bool) ≃ Fin (2 ^ (k + 2)) := by
    have hcard : Fintype.card (Fin (k + 2) → Bool) = 2 ^ (k + 2) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Fintype.equivFin _).trans (Fin.castOrderIso hcard).toEquiv
  let a' : X → Fin (k + 2) := fun x => match a x with
    | some c => c.castAdd 2
    | none => ⟨k, by omega⟩
  let b' : Y → Fin (k + 2) := fun y => match b y with
    | some c => c.castAdd 2
    | none => ⟨k + 1, by omega⟩
  have hdiff : ∀ x y, (!B x y) = true ↔ a' x ≠ b' y := by
    intro x y
    rw [Bool.not_eq_true', hBspec x y, decide_eq_false_iff_not]
    cases ha : a x with
    | none =>
        cases hb : b y with
        | none => simp [a', b', ha, hb, Fin.ext_iff]
        | some d =>
            have hd := d.isLt
            simp [a', b', ha, hb, Fin.ext_iff]
            exact fun _ => by omega
    | some c =>
        have hc := c.isLt
        cases hb : b y with
        | none =>
            simp only [a', b', ha, hb, ne_eq, Fin.ext_iff, Fin.val_castAdd]
            constructor
            · intro _; omega
            · rintro _ ⟨_, _, h⟩; cases h
        | some d =>
            simp only [a', b', ha, hb, ne_eq, Fin.ext_iff, Fin.val_castAdd]
            constructor
            · intro h hcd
              exact h ⟨c, rfl, by rw [Fin.ext hcd]⟩
            · rintro h ⟨x₁, hx1, hx2⟩
              apply h
              injection hx1 with h1
              injection hx2 with h2
              simp [h1, h2]
  let mats : Fin (2 ^ (k + 2)) → (X → Y → Bool) := fun i x y =>
    (e.symm i) (a' x) && !(e.symm i) (b' y)
  let w : ℚ := (1 : ℚ) / (2 ^ k : ℚ)
  have hw_nn : 0 ≤ w := by positivity
  have hsum_eq_one : ∀ x y, a' x ≠ b' y →
      ∑ i : Fin (2 ^ (k + 2)), w * (if mats i x y then 1 else 0) = 1 := by
    intro x y hne
    let S := Finset.univ.filter fun p : Fin (k + 2) → Bool => p (a' x) = true ∧ p (b' y) = false
    have hsum_filt : ∑ i : Fin (2 ^ (k + 2)), (if mats i x y then w else 0) =
        ∑ p ∈ S, w := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => e.symm i) ?_ ?_ ?_ ?_
      · intro i hi
        have hm := (Finset.mem_filter.mp hi).2
        simp only [mats, Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      · intro i₁ _ i₂ _ h; exact e.symm.injective h
      · intro p hp
        have hps := (Finset.mem_filter.mp hp).2
        refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
        simp [mats, hps.1, hps.2]
      · intro _ _; rfl
    have hmul_eq : ∀ i, w * (if mats i x y then (1 : ℚ) else 0) = if mats i x y then w else 0 := by
      intro i; by_cases hm : mats i x y = true <;> simp [hm]
    simp_rw [hmul_eq]
    rw [hsum_filt, Finset.sum_const, nsmul_eq_mul, card_fin_fun_fix_two (a' x) (b' y) hne]
    dsimp only [w]
    have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    field_simp [h2k]
    norm_cast
  refine ⟨⟨2 ^ (k + 2), mats, fun _ => w, ?_, fun _ => hw_nn, ?_, ?_⟩, ?_⟩
  · intro i
    exact isBlockyMatrix_rect (fun x => (e.symm i) (a' x)) (fun y => !(e.symm i) (b' y))
  · intro x y hf
    have heq : a' x = b' y := by
      by_contra hne
      have ht := (hdiff x y).mpr hne
      exact Bool.false_ne_true (hf.symm.trans ht)
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm : mats i x y = false := by
      dsimp only [mats]; rw [heq]; cases (e.symm i) (b' y) <;> rfl
    simp [hm]
  · intro x y ht
    rw [hsum_eq_one x y ((hdiff x y).mp ht)]
  · dsimp only [FracBlockyCover.totalWeight, w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have hpow : ((2 ^ (k + 2) : ℕ) : ℚ) = 4 * ((2 : ℚ) ^ k) := by
      push_cast; rw [pow_add]; ring
    rw [hpow]
    field_simp [h2k]
    norm_num

/-- **Proposition 24(2) (`Claim 26`, Product Closure of Fractional Blocky Covers):**
`HasFracBlockyCover f₁ w₁` and `HasFracBlockyCover f₂ w₂` imply
`HasFracBlockyCover (fun x y => f₁ x y && f₂ x y) (w₁ * w₂)`. -/
theorem prop24_2_and_fbc {X Y : Type} [Fintype X] [Fintype Y]
    {f₁ f₂ : X → Y → Bool} {w₁ w₂ : ℚ}
    (h1 : HasFracBlockyCover f₁ w₁) (h2 : HasFracBlockyCover f₂ w₂) :
    HasFracBlockyCover (fun x y => f₁ x y && f₂ x y) (w₁ * w₂) := by
  obtain ⟨C₁, hw1⟩ := h1
  obtain ⟨C₂, hw2⟩ := h2
  let e : Fin C₁.m × Fin C₂.m ≃ Fin (C₁.m * C₂.m) := finProdFinEquiv
  let mats : Fin (C₁.m * C₂.m) → (X → Y → Bool) := fun i x y =>
    let p := e.symm i
    C₁.mats p.1 x y && C₂.mats p.2 x y
  let wts : Fin (C₁.m * C₂.m) → ℚ := fun i =>
    let p := e.symm i
    C₁.wts p.1 * C₂.wts p.2
  have hcov_sum : ∀ x y,
      ∑ i : Fin (C₁.m * C₂.m), wts i * (if mats i x y then 1 else 0) =
        (∑ i₁ : Fin C₁.m, C₁.wts i₁ * (if C₁.mats i₁ x y then 1 else 0)) *
        (∑ i₂ : Fin C₂.m, C₂.wts i₂ * (if C₂.mats i₂ x y then 1 else 0)) := by
    intro x y
    dsimp only [wts, mats]
    rw [Equiv.sum_comp e.symm (fun p => C₁.wts p.1 * C₂.wts p.2 *
        (if C₁.mats p.1 x y && C₂.mats p.2 x y then 1 else 0)),
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    cases C₁.mats i₁ x y <;> cases C₂.mats i₂ x y <;> simp
  refine ⟨⟨C₁.m * C₂.m, mats, wts, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; exact isBlockyMatrix_and (C₁.blocky _) (C₂.blocky _)
  · intro i; exact mul_nonneg (C₁.wts_nn _) (C₂.wts_nn _)
  · intro x y hf
    rw [hcov_sum x y]
    rcases Bool.and_eq_false_iff.mp hf with h1f | h2f
    · rw [C₁.zero_eq x y h1f, zero_mul]
    · rw [C₂.zero_eq x y h2f, mul_zero]
  · intro x y ht
    rw [hcov_sum x y]
    rcases Bool.and_eq_true _ _ |>.mp ht with ⟨h1t, h2t⟩
    exact one_le_mul_of_one_le_of_one_le (C₁.one_ge x y h1t) (C₂.one_ge x y h2t)
  · dsimp only [FracBlockyCover.totalWeight, wts]
    rw [Equiv.sum_comp e.symm (fun p => C₁.wts p.1 * C₂.wts p.2), Fintype.sum_prod_type]
    have hmul : (∑ i₁ : Fin C₁.m, ∑ i₂ : Fin C₂.m, C₁.wts i₁ * C₂.wts i₂) =
        C₁.totalWeight * C₂.totalWeight := by
      dsimp only [FracBlockyCover.totalWeight]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [← Finset.mul_sum]
    rw [hmul]
    exact mul_le_mul hw1 hw2 C₂.totalWeight_nonneg
      (le_trans C₁.totalWeight_nonneg hw1)

/-- **Proposition 24(3) (`Claim 27`, Union Closure of Fractional Blocky Covers):**
`HasFracBlockyCover f₁ w₁` and `HasFracBlockyCover f₂ w₂` imply
`HasFracBlockyCover (fun x y => f₁ x y || f₂ x y) (w₁ + w₂)`. -/
theorem prop24_3_or_fbc {X Y : Type} [Fintype X] [Fintype Y]
    {f₁ f₂ : X → Y → Bool} {w₁ w₂ : ℚ}
    (h1 : HasFracBlockyCover f₁ w₁) (h2 : HasFracBlockyCover f₂ w₂) :
    HasFracBlockyCover (fun x y => f₁ x y || f₂ x y) (w₁ + w₂) := by
  obtain ⟨C₁, hw1⟩ := h1
  obtain ⟨C₂, hw2⟩ := h2
  let e : Fin C₁.m ⊕ Fin C₂.m ≃ Fin (C₁.m + C₂.m) := finSumFinEquiv
  let mats : Fin (C₁.m + C₂.m) → (X → Y → Bool) := fun i =>
    Sum.elim C₁.mats C₂.mats (e.symm i)
  let wts : Fin (C₁.m + C₂.m) → ℚ := fun i =>
    Sum.elim C₁.wts C₂.wts (e.symm i)
  have hcov_sum : ∀ x y,
      ∑ i : Fin (C₁.m + C₂.m), wts i * (if mats i x y then 1 else 0) =
        (∑ i₁ : Fin C₁.m, C₁.wts i₁ * (if C₁.mats i₁ x y then 1 else 0)) +
        (∑ i₂ : Fin C₂.m, C₂.wts i₂ * (if C₂.mats i₂ x y then 1 else 0)) := by
    intro x y
    dsimp only [mats, wts]
    rw [Equiv.sum_comp e.symm (fun s => Sum.elim C₁.wts C₂.wts s *
        (if Sum.elim C₁.mats C₂.mats s x y then 1 else 0)),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rfl
  refine ⟨⟨C₁.m + C₂.m, mats, wts, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rcases hi : e.symm i with i₁ | i₂
    · simpa [mats, hi] using C₁.blocky i₁
    · simpa [mats, hi] using C₂.blocky i₂
  · intro i
    rcases hi : e.symm i with i₁ | i₂
    · simpa [wts, hi] using C₁.wts_nn i₁
    · simpa [wts, hi] using C₂.wts_nn i₂
  · intro x y hf
    rw [hcov_sum x y]
    rcases Bool.or_eq_false_iff.mp hf with ⟨h1f, h2f⟩
    rw [C₁.zero_eq x y h1f, C₂.zero_eq x y h2f, add_zero]
  · intro x y ht
    rw [hcov_sum x y]
    have hnn1 : 0 ≤ ∑ i₁ : Fin C₁.m, C₁.wts i₁ * (if C₁.mats i₁ x y then 1 else 0) :=
      Finset.sum_nonneg fun i₁ _ => mul_nonneg (C₁.wts_nn i₁) (by split_ifs <;> norm_num)
    have hnn2 : 0 ≤ ∑ i₂ : Fin C₂.m, C₂.wts i₂ * (if C₂.mats i₂ x y then 1 else 0) :=
      Finset.sum_nonneg fun i₂ _ => mul_nonneg (C₂.wts_nn i₂) (by split_ifs <;> norm_num)
    rcases Bool.or_eq_true _ _ |>.mp ht with h1t | h2t
    · linarith [C₁.one_ge x y h1t]
    · linarith [C₂.one_ge x y h2t]
  · dsimp only [FracBlockyCover.totalWeight, wts]
    rw [Equiv.sum_comp e.symm (Sum.elim C₁.wts C₂.wts), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hw1 hw2

private theorem rat_one_sub_inv_pow_ceil_le_half {K : ℚ} (hK : 1 ≤ K) :
    (1 - 1 / K) ^ Nat.ceil K ≤ 1 / 2 := by
  have hK_pos : (0 : ℚ) < K := by linarith
  have h1m_nn : 0 ≤ 1 - 1 / K := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ hK hK_pos.le
  let m : ℕ := Nat.ceil K
  have hm_ge : K ≤ (m : ℚ) := Nat.le_ceil K
  have hbern : 1 + (m : ℚ) * (1 / K) ≤ (1 + 1 / K) ^ m := by
    have h1p : (1 : ℚ) ≤ 1 + 1 / K := by linarith [show (0 : ℚ) ≤ 1 / K by positivity]
    induction m with
    | zero => norm_num
    | succ k ih =>
        have hk1 : (1 : ℚ) ≤ (1 + 1 / K) ^ k := one_le_pow₀ h1p
        rw [pow_succ]; push_cast; nlinarith
  have h2_le : (2 : ℚ) ≤ (1 + 1 / K) ^ m := by
    have h1 : (1 : ℚ) ≤ (m : ℚ) * (1 / K) := by
      rw [mul_one_div, one_le_div hK_pos]
      exact hm_ge
    linarith
  have hprod_le : (1 - 1 / K) ^ m * (1 + 1 / K) ^ m ≤ 1 := by
    rw [← mul_pow]
    have hbase : (1 - 1 / K) * (1 + 1 / K) ≤ 1 := by
      have hsq : (1 - 1 / K) * (1 + 1 / K) = 1 - (1 / K) ^ 2 := by ring
      rw [hsq]
      linarith [sq_nonneg (1 / K)]
    exact pow_le_one₀ (mul_nonneg h1m_nn (by positivity)) hbase
  have h2mul : (1 - 1 / K) ^ m * 2 ≤ (1 - 1 / K) ^ m * (1 + 1 / K) ^ m :=
    mul_le_mul_of_nonneg_left h2_le (pow_nonneg h1m_nn m)
  linarith

private theorem sum_fin_prod_filtered_eq_pow {m t : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (w : Fin m → ℚ) :
    ∑ f : Fin t → Fin m, (if ∀ j, P (f j) then ∏ j : Fin t, w (f j) else 0) =
      (∑ i : Fin m, if P i then w i else 0) ^ t := by
  classical
  induction t with
  | zero =>
      have : Unique (Fin 0 → Fin m) := ⟨⟨Fin.elim0⟩, fun _ => funext fun j => Fin.elim0 j⟩
      simp
  | succ t ih =>
      let e : Fin m × (Fin t → Fin m) ≃ (Fin (t + 1) → Fin m) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, Fin.tail f)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
      rw [Fintype.sum_equiv e.symm (fun f => if ∀ j, P (f j) then ∏ j, w (f j) else 0)
        (fun p => if ∀ j, P (e p j) then ∏ j, w (e p j) else 0) (fun _ => by simp),
        Fintype.sum_prod_type]
      have hterm : ∀ (a : Fin m) (g : Fin t → Fin m),
          (if ∀ j : Fin (t + 1), P (e (a, g) j) then ∏ j : Fin (t + 1), w (e (a, g) j) else 0) =
            (if P a then w a else 0) * (if ∀ j : Fin t, P (g j) then ∏ j : Fin t, w (g j) else 0) := by
        intro a g
        by_cases ha : P a <;> by_cases hg : ∀ j : Fin t, P (g j)
        · have hall : ∀ j : Fin (t + 1), P (e (a, g) j) := Fin.cases ha hg
          have h1 : (if ∀ j : Fin (t + 1), P (e (a, g) j) then ∏ j, w (e (a, g) j) else 0) =
              ∏ j, w (e (a, g) j) := by simp [hall]
          have h2 : (if P a then w a else 0) = w a := by simp [ha]
          have h3 : (if ∀ j : Fin t, P (g j) then ∏ j, w (g j) else 0) = ∏ j, w (g j) := by simp [hg]
          rw [h1, h2, h3]; exact Fin.prod_univ_succ (fun j => w (e (a, g) j))
        · simp [ha, hg, show ¬ ∀ j : Fin (t + 1), P (e (a, g) j) from fun h => hg fun j => h j.succ]
        · simp [ha, hg, show ¬ ∀ j : Fin (t + 1), P (e (a, g) j) from fun h => ha (h 0)]
        · simp [ha, hg, show ¬ ∀ j : Fin (t + 1), P (e (a, g) j) from fun h => ha (h 0)]
      simp_rw [hterm, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

/-- **Proposition 24(4) (`Claim 28`, `[GHR25-E4]` Derandomized Integral Blocky Cover):**
for any finite nonempty `X, Y` with `2 ≤ |X| · |Y|` and `HasFracBlockyCover f w` (`0 ≤ w`),
`f` admits an integral blocky cover of size at most `⌈w⌉ · (log₂ (|X| · |Y|) + 1)` via pure-`ℚ`
Bernoulli rounding without `Real.exp`. -/
theorem prop24_4_fbc_to_bc {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {w : ℚ} (hN2 : 2 ≤ Fintype.card X * Fintype.card Y)
    (hcov : HasFracBlockyCover f w) :
    HasBlockyCover f (Nat.ceil w * (Nat.log 2 (Fintype.card X * Fintype.card Y) + 1)) := by
  classical
  by_cases hf_zero : ∀ x y, f x y = false
  · refine ⟨fun _ _ _ => false, fun _ => isBlockyMatrix_allFalse X Y, ?_, ?_⟩
    · intro _ _ _ h; cases h
    · intro x y ht; rw [hf_zero x y] at ht; cases ht
  push Not at hf_zero
  obtain ⟨x₀, y₀, hfxy⟩ := hf_zero
  have hf_true : f x₀ y₀ = true := Bool.eq_true_of_not_eq_false hfxy
  obtain ⟨C, hCw⟩ := hcov
  let K : ℚ := C.totalWeight
  have h1_le_K : 1 ≤ K := (C.one_ge x₀ y₀ hf_true).trans <| Finset.sum_le_sum fun i _ => by
    by_cases hm : C.mats i x₀ y₀ = true
    · simp [hm]
    · have hmf : C.mats i x₀ y₀ = false := Bool.eq_false_iff.mpr hm
      simp [hmf, C.wts_nn i]
  have hK_pos : 0 < K := by linarith
  let M : ℕ := Nat.ceil K
  have hM_le_ceilw : M ≤ Nat.ceil w := Nat.ceil_mono hCw
  let N : ℕ := Fintype.card X * Fintype.card Y
  let L : ℕ := Nat.log 2 N + 1
  let t : ℕ := M * L
  let p : Fin C.m → ℚ := fun i => C.wts i / K
  let prob : (Fin t → Fin C.m) → ℚ := fun draw => ∏ j : Fin t, p (draw j)
  have hprob_nn : ∀ draw, 0 ≤ prob draw := fun draw =>
    Finset.prod_nonneg fun j _ => div_nonneg (C.wts_nn _) hK_pos.le
  have hp_tot : ∑ i : Fin C.m, p i = 1 := by
    dsimp only [p]; rw [← Finset.sum_div]; exact div_self hK_pos.ne'
  have hsum_all : ∑ draw : Fin t → Fin C.m,
      (if ∀ j, 0 < C.wts (draw j) then prob draw else 0) = 1 := by
    have heq := sum_fin_prod_filtered_eq_pow (t := t) (fun i : Fin C.m => 0 < C.wts i) p
    have hp_sum : ∑ i : Fin C.m, (if 0 < C.wts i then p i else 0) = 1 := by
      have hsub : ∑ i : Fin C.m, (if 0 < C.wts i then p i else 0) = ∑ i : Fin C.m, p i :=
        Finset.sum_congr rfl fun i _ => by
          by_cases hpos : 0 < C.wts i
          · simp [hpos]
          · simp [p, le_antisymm (not_lt.mp hpos) (C.wts_nn i)]
      exact hsub.trans hp_tot
    simp [prob, heq, hp_sum]
  have hpow_lt : (1 - 1 / K) ^ t < 1 / (N : ℚ) := by
    have h1m_nn : 0 ≤ 1 - 1 / K := by rw [sub_nonneg]; exact div_le_one_of_le₀ h1_le_K hK_pos.le
    have hpowL : (1 - 1 / K) ^ t ≤ (1 / 2 : ℚ) ^ L := by
      dsimp only [t]; rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg h1m_nn M) (rat_one_sub_inv_pow_ceil_le_half h1_le_K) L
    have h2L_gt : (N : ℚ) < (2 : ℚ) ^ L := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
    have hN_pos : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
    have hinv : (1 / 2 : ℚ) ^ L < 1 / (N : ℚ) := by
      rw [one_div_pow, one_div_lt_one_div (by positivity) hN_pos]; exact h2L_gt
    exact lt_of_le_of_lt hpowL hinv
  let ones : Finset (X × Y) := Finset.univ.filter fun xy => f xy.1 xy.2 = true
  have hmiss_xy : ∀ xy ∈ ones,
      ∑ draw : Fin t → Fin C.m,
        (if (∀ j, C.mats (draw j) xy.1 xy.2 = false) then prob draw else 0) < 1 / (N : ℚ) := by
    intro ⟨x, y⟩ hxy
    have hf1 : f x y = true := (Finset.mem_filter.mp hxy).2
    have heq := sum_fin_prod_filtered_eq_pow (t := t) (fun i : Fin C.m => C.mats i x y = false) p
    have hmiss_base : ∑ i : Fin C.m, (if C.mats i x y = false then p i else 0) ≤ 1 - 1 / K := by
      have hsplit : ∑ i : Fin C.m, p i =
          (∑ i : Fin C.m, if C.mats i x y = false then p i else 0) +
          (∑ i : Fin C.m, if C.mats i x y = true then p i else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by cases C.mats i x y <;> simp
      have hhit : 1 / K ≤ ∑ i : Fin C.m, (if C.mats i x y = true then p i else 0) := by
        have h1K := div_le_div_of_nonneg_right (C.one_ge x y hf1) hK_pos.le
        have heq_sum : (∑ i : Fin C.m, C.wts i * (if C.mats i x y then 1 else 0)) / K =
            ∑ i : Fin C.m, (if C.mats i x y = true then p i else 0) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by cases C.mats i x y <;> simp [p]
        linarith
      linarith
    have hbase_nn : 0 ≤ ∑ i : Fin C.m, (if C.mats i x y = false then p i else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs; exact div_nonneg (C.wts_nn i) hK_pos.le; rfl
    have hres : ∑ draw : Fin t → Fin C.m,
        (if (∀ j, C.mats (draw j) x y = false) then prob draw else 0) =
        (∑ i : Fin C.m, (if C.mats i x y = false then p i else 0)) ^ t := by simpa [prob] using heq
    rw [hres]
    exact lt_of_le_of_lt (pow_le_pow_left₀ hbase_nn hmiss_base t) hpow_lt
  have hsum_bad : ∑ draw : Fin t → Fin C.m,
      (if ∃ xy ∈ ones, ∀ j, C.mats (draw j) xy.1 xy.2 = false then prob draw else 0) < 1 := by
    have hle_sum : ∑ draw : Fin t → Fin C.m,
        (if ∃ xy ∈ ones, ∀ j, C.mats (draw j) xy.1 xy.2 = false then prob draw else 0) ≤
        ∑ xy ∈ ones, ∑ draw : Fin t → Fin C.m,
          (if ∀ j, C.mats (draw j) xy.1 xy.2 = false then prob draw else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun draw _ => ?_
      by_cases hex : ∃ xy ∈ ones, ∀ j, C.mats (draw j) xy.1 xy.2 = false
      · have hex' := hex; obtain ⟨xy₀, hxy₀, hmiss0⟩ := hex'
        simp only [hex, ↓reduceIte]
        have hmem := Finset.single_le_sum (f := fun xy : X × Y =>
            if ∀ j, C.mats (draw j) xy.1 xy.2 = false then prob draw else 0)
          (fun xy _ => by split_ifs; exact hprob_nn draw; rfl) hxy₀
        simpa [hmiss0] using hmem
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_nonneg fun xy _ => by split_ifs; exact hprob_nn draw; rfl
    have hlt_ones : ∑ xy ∈ ones, ∑ draw : Fin t → Fin C.m,
        (if ∀ j, C.mats (draw j) xy.1 xy.2 = false then prob draw else 0) < 1 := by
      have hones_ne : ones.Nonempty := ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_true⟩⟩
      have hstrict := Finset.sum_lt_sum_of_nonempty hones_ne hmiss_xy
      have hones_card : ones.card ≤ N := by
        simpa [N, Fintype.card_prod] using Finset.card_filter_le (Finset.univ : Finset (X × Y)) _
      have hle1 : ∑ _xy ∈ ones, (1 / (N : ℚ)) ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hN_pos : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
        have hle_q : (ones.card : ℚ) ≤ N := by exact_mod_cast hones_card
        calc (ones.card : ℚ) * (1 / (N : ℚ)) ≤ (N : ℚ) * (1 / (N : ℚ)) :=
              mul_le_mul_of_nonneg_right hle_q (by positivity)
          _ = 1 := mul_one_div_cancel hN_pos.ne'
      exact lt_of_lt_of_le hstrict hle1
    exact lt_of_le_of_lt hle_sum hlt_ones
  have hex_good : ∃ draw : Fin t → Fin C.m, (∀ j, 0 < C.wts (draw j)) ∧
      ¬ (∃ xy ∈ ones, ∀ j, C.mats (draw j) xy.1 xy.2 = false) := by
    by_contra hnone; push Not at hnone
    have hge : ∑ draw : Fin t → Fin C.m, (if ∀ j, 0 < C.wts (draw j) then prob draw else 0) ≤
        ∑ draw : Fin t → Fin C.m,
          (if ∃ xy ∈ ones, ∀ j, C.mats (draw j) xy.1 xy.2 = false then prob draw else 0) :=
      Finset.sum_le_sum fun draw _ => by
        by_cases hpos : ∀ j, 0 < C.wts (draw j)
        · simp [hpos, hnone draw hpos]
        · simp only [hpos, ↓reduceIte]; split_ifs; exact hprob_nn draw; rfl
    linarith
  obtain ⟨draw, hpos_wts, hnot_miss⟩ := hex_good
  have hcov_t : HasBlockyCover f t := by
    refine ⟨fun j => C.mats (draw j), fun j => C.blocky (draw j), ?_, ?_⟩
    · intro j x y hm
      by_contra hf_ne
      have hz := C.zero_eq x y (Bool.eq_false_iff.mpr hf_ne)
      have hle := Finset.single_le_sum (f := fun i => C.wts i * (if C.mats i x y then 1 else 0))
        (fun i _ => mul_nonneg (C.wts_nn i) (by split_ifs <;> norm_num)) (Finset.mem_univ (draw j))
      have hpos_j : 0 < C.wts (draw j) * (if C.mats (draw j) x y then (1 : ℚ) else 0) := by
        simpa [hm] using hpos_wts j
      linarith
    · intro x y hf1; by_contra hno; push Not at hno
      exact hnot_miss ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩,
        fun j => Bool.eq_false_iff.mpr (hno j)⟩
  obtain ⟨mats_t, hm_b, hm_sub, hm_cov⟩ := hcov_t
  have ht_le : t ≤ Nat.ceil w * L := Nat.mul_le_mul_right L hM_le_ceilw
  refine ⟨fun idx => if h : idx.val < t then mats_t ⟨idx.val, h⟩ else fun _ _ => false, ?_, ?_, ?_⟩
  · intro idx
    by_cases hlt : idx.val < t <;> simp only [hlt, ↓reduceDIte]
    · exact hm_b _
    · exact isBlockyMatrix_allFalse X Y
  · intro idx x y hm
    by_cases hlt : idx.val < t
    · simp only [hlt, ↓reduceDIte] at hm; exact hm_sub ⟨idx.val, hlt⟩ x y hm
    · simp only [hlt, ↓reduceDIte] at hm; cases hm
  · intro x y hf1
    obtain ⟨⟨j, hj⟩, hj_mem⟩ := hm_cov x y hf1
    exact ⟨⟨j, lt_of_lt_of_le hj ht_le⟩, by simpa [hj] using hj_mem⟩

/-- **Lemma 11 (DetEq-to-FBC Induction, `[GHR25-E4]` `depth = 0` Guarded):**
every deterministic Equality-oracle protocol `π : DetEqProtocol X Y` has a fractional blocky cover
of total weight at most `(5 : ℚ) ^ π.depth` (`depth = 0` gives `1 = 5 ^ 0`). -/
theorem lemma11_detEq_to_fbc {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ π : DetEqProtocol X Y, HasFracBlockyCover (fun x y => π.eval x y) ((5 : ℚ) ^ π.depth) := by
  intro π
  induction π with
  | leaf out =>
      cases out
      · refine ⟨⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
          fun _ _ _ => by simp, fun _ _ h => by simp [DetEqProtocol.eval] at h⟩,
          by simp [FracBlockyCover.totalWeight, DetEqProtocol.depth]⟩
      · refine ⟨⟨1, fun _ _ _ => true, fun _ => 1, fun _ => isBlockyMatrix_allTrue X Y,
          fun _ => by norm_num, fun _ _ h => by simp [DetEqProtocol.eval] at h,
          fun _ _ _ => by norm_num⟩,
          by simp [FracBlockyCover.totalWeight, DetEqProtocol.depth]⟩
  | eqNode a b onNe onEq ihNe ihEq =>
      classical
      let E : X → Y → Bool := fun x y => @decide (a x = b y) (Classical.propDecidable _)
      have hE_blk : IsBlockyMatrix E :=
        @isBlockyMatrix_eq X Y _ _ (fun u v => Classical.propDecidable (u = v)) a b
      have hE_fbc : HasFracBlockyCover E 1 := by
        refine ⟨⟨1, fun _ => E, fun _ => 1, fun _ => hE_blk,
          fun _ => by norm_num, fun _ _ hf => by simp [hf], fun _ _ ht => by simp [ht]⟩,
          by simp [FracBlockyCover.totalWeight]⟩
      have hnE_fbc : HasFracBlockyCover (fun x y => !E x y) 4 := prop24_1_blocky_comp_fbc hE_blk
      let d := max onNe.depth onEq.depth
      have hNe_mono : HasFracBlockyCover (fun x y => onNe.eval x y) ((5 : ℚ) ^ d) :=
        ⟨ihNe.choose, ihNe.choose_spec.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))⟩
      have hEq_mono : HasFracBlockyCover (fun x y => onEq.eval x y) ((5 : ℚ) ^ d) :=
        ⟨ihEq.choose, ihEq.choose_spec.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))⟩
      obtain ⟨C, hCw⟩ := prop24_3_or_fbc (prop24_2_and_fbc hE_fbc hEq_mono)
        (prop24_2_and_fbc hnE_fbc hNe_mono)
      have heval_eq : (fun x y => (E x y && onEq.eval x y) || (!E x y && onNe.eval x y)) =
          (fun x y => (DetEqProtocol.eqNode a b onNe onEq).eval x y) := by
        funext x y; dsimp only [DetEqProtocol.eval, E]; by_cases h : a x = b y <;> simp [h]
      let C' : FracBlockyCover (fun x y => (DetEqProtocol.eqNode a b onNe onEq).eval x y) :=
        { m := C.m, mats := C.mats, wts := C.wts, blocky := C.blocky, wts_nn := C.wts_nn,
          zero_eq := fun x y hf => C.zero_eq x y
            (by rw [← congrFun (congrFun heval_eq x) y] at hf; exact hf),
          one_ge := fun x y ht => C.one_ge x y
            (by rw [← congrFun (congrFun heval_eq x) y] at ht; exact ht) }
      refine ⟨C', ?_⟩
      change C.totalWeight ≤ (5 : ℚ) ^ (max onNe.depth onEq.depth + 1)
      have hpow : 1 * (5 : ℚ) ^ d + 4 * (5 : ℚ) ^ d = (5 : ℚ) ^ (max onNe.depth onEq.depth + 1) := by
        dsimp only [d]; rw [pow_succ']; ring
      linarith

/-- Helper reducing a finite `Fin k` union of `HasFracBlockyCover` subcovers. -/
private theorem fbc_fin_or {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ (k : ℕ) (f : Fin k → X → Y → Bool) (w : ℚ),
      (∀ i, HasFracBlockyCover (f i) w) →
      HasFracBlockyCover (fun x y => decide (∃ i : Fin k, f i x y = true)) ((k : ℚ) * w)
  | 0, f, _, _ => by
      refine ⟨⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩, ?_⟩
      · intro _ _ _; simp
      · intro _ _ h; simp at h
      · simp [FracBlockyCover.totalWeight]
  | k + 1, f, w, h => by
      have ih := fbc_fin_or k (fun i => f i.castSucc) w (fun i => h i.castSucc)
      have hlast := h (Fin.last k)
      obtain ⟨C, hCw⟩ := prop24_3_or_fbc ih hlast
      have heq_f : (fun x y => decide (∃ i : Fin k, f i.castSucc x y = true) || f (Fin.last k) x y) =
          (fun x y => decide (∃ i : Fin (k + 1), f i x y = true)) := by
        funext x y; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.exists_fin_succ']
      let C' : FracBlockyCover (fun x y => decide (∃ i : Fin (k + 1), f i x y = true)) :=
        { m := C.m, mats := C.mats, wts := C.wts, blocky := C.blocky, wts_nn := C.wts_nn,
          zero_eq := fun x y hf => C.zero_eq x y
            (by rw [← congrFun (congrFun heq_f x) y] at hf; exact hf),
          one_ge := fun x y ht => C.one_ge x y
            (by rw [← congrFun (congrFun heq_f x) y] at ht; exact ht) }
      refine ⟨C', ?_⟩
      change C.totalWeight ≤ ((k + 1 : ℕ) : ℚ) * w
      have hmul : (k : ℚ) * w + w = ((k + 1 : ℕ) : ℚ) * w := by push_cast; ring
      linarith

/-- **Lemma 11 (`NDEq` to Fractional Blocky Cover):**
any function with `HasNDeqCost f m d` satisfies `HasFracBlockyCover f (2^m · 5^d)`, and any
function with `HasNDeqTotalCost f t` satisfies `HasFracBlockyCover f (5^t)`. -/
theorem lemma11_ndeq_to_fbc {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {m d : ℕ} (h : HasNDeqCost f m d) :
    HasFracBlockyCover f ((2 : ℚ) ^ m * (5 : ℚ) ^ d) := by
  obtain ⟨prots, hdep, hiff⟩ := h
  obtain ⟨C, hCw⟩ := fbc_fin_or (2 ^ m) (fun i x y => (prots i).eval x y) ((5 : ℚ) ^ d) fun i => by
    obtain ⟨C, hCw⟩ := lemma11_detEq_to_fbc (prots i)
    exact ⟨C, hCw.trans (pow_le_pow_right₀ (by norm_num) (hdep i))⟩
  have heq : (fun x y => decide (∃ i : Fin (2 ^ m), (prots i).eval x y = true)) = f := by
    funext x y; rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hiff x y]
  let C' : FracBlockyCover f :=
    { m := C.m, mats := C.mats, wts := C.wts, blocky := C.blocky, wts_nn := C.wts_nn,
      zero_eq := fun x y hf => C.zero_eq x y
        (by rw [← congrFun (congrFun heq x) y] at hf; exact hf),
      one_ge := fun x y ht => C.one_ge x y
        (by rw [← congrFun (congrFun heq x) y] at ht; exact ht) }
  refine ⟨C', ?_⟩
  change C.totalWeight ≤ (2 : ℚ) ^ m * (5 : ℚ) ^ d
  simpa [Nat.cast_pow] using hCw

/-- **Lemma 11 (Integral Blocky Cover Bound `bc(f) ≤ ⌈2^m 5^d⌉ · (log₂ N + 1)`):**
for `2 ≤ |X| · |Y|` and `HasNDeqCost f m d`, `f` admits an integral blocky cover of size at most
`2^m · 5^d · (log₂(|X| · |Y|) + 1)` (which is strictly `< 2^{3(m+d)} · (log₂(|X| · |Y|) + 1)`
whenever `1 ≤ m + d`, `[GHR25-E4]`). -/
theorem lemma11_ndeq_to_bc {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {m d : ℕ} (hN2 : 2 ≤ Fintype.card X * Fintype.card Y)
    (h : HasNDeqCost f m d) :
    HasBlockyCover f (2 ^ m * 5 ^ d * (Nat.log 2 (Fintype.card X * Fintype.card Y) + 1)) ∧
    (1 ≤ m + d → 2 ^ m * 5 ^ d < 2 ^ (3 * (m + d))) := by
  have hfbc := lemma11_ndeq_to_fbc h
  have hbc := prop24_4_fbc_to_bc hN2 hfbc
  have hceil : Nat.ceil ((2 : ℚ) ^ m * (5 : ℚ) ^ d) = 2 ^ m * 5 ^ d := by
    have heq : (2 : ℚ) ^ m * (5 : ℚ) ^ d = ((2 ^ m * 5 ^ d : ℕ) : ℚ) := by push_cast; rfl
    rw [heq, Nat.ceil_natCast]
  rw [hceil] at hbc
  refine ⟨hbc, fun hmd => ?_⟩
  have h8 : 2 ^ m * 5 ^ d ≤ 2 ^ (3 * m) * 5 ^ d := by
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt : 2 ^ (3 * m) * 5 ^ d < 2 ^ (3 * m) * 2 ^ (3 * d) ∨ 1 ≤ m := by
    by_cases hd0 : d = 0
    · exact Or.inr (by omega)
    · left
      refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by decide))
      have h58 : ∀ t : ℕ, 1 ≤ t → 5 ^ t < 8 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => decide
        | succ k _ ih =>
            calc 5 ^ (k + 1) = 5 ^ k * 5 := by ring
              _ < 8 ^ k * 5 := Nat.mul_lt_mul_of_pos_right ih (by decide)
              _ < 8 ^ k * 8 := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
              _ = 8 ^ (k + 1) := by ring
      have h1 := h58 d (by omega)
      calc 5 ^ d < 8 ^ d := h1
        _ = 2 ^ (3 * d) := by rw [show 8 = 2 ^ 3 by decide, ← pow_mul]
  rcases hlt with h_d | hm1
  · calc 2 ^ m * 5 ^ d ≤ 2 ^ (3 * m) * 5 ^ d := h8
      _ < 2 ^ (3 * m) * 2 ^ (3 * d) := h_d
      _ = 2 ^ (3 * (m + d)) := by rw [← pow_add]; congr 1; omega
  · have h2m : 2 ^ m < 2 ^ (3 * m) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h5d : 5 ^ d ≤ 2 ^ (3 * d) := by
      have h58 : 5 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by decide) d
      calc 5 ^ d ≤ 8 ^ d := h58
        _ = 2 ^ (3 * d) := by rw [show 8 = 2 ^ 3 by decide, ← pow_mul]
    calc 2 ^ m * 5 ^ d ≤ 2 ^ m * 2 ^ (3 * d) := Nat.mul_le_mul_left _ h5d
      _ < 2 ^ (3 * m) * 2 ^ (3 * d) := Nat.mul_lt_mul_of_pos_right h2m (Nat.pow_pos (by decide))
      _ = 2 ^ (3 * (m + d)) := by rw [← pow_add]; congr 1; omega

/-! ## Section 2: `Theorem 12` (`bc(RankOne_n) > 2^{n / 200}` for `n ≥ 70` & `BPP₀^{cc} ⊈ NP^{Eq}`) -/

private abbrev BoolMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) Bool

private def xorBoolMat {n : ℕ} (A B : BoolMat n) : BoolMat n :=
  fun i j => xor (A i j) (B i j)

private def rowSupp {n : ℕ} (R : BoolMat n) : Fin n → Bool :=
  fun i => decide (∃ c : Fin n, R i c = true)

private def colSupp {n : ℕ} (R : BoolMat n) : Fin n → Bool :=
  fun j => decide (∃ r : Fin n, R r j = true)

private theorem isRankOneBoolMat_eq_rectMat_supp {n : ℕ} {R : BoolMat n}
    (hR : IsRankOneBoolMat R) :
    R = rectMat (rowSupp R) (colSupp R) := by
  obtain ⟨a, b, hab⟩ := hR
  ext i j
  dsimp only [rectMat]
  rw [hab i j]
  cases ha : a i <;> cases hb : b j
  · simp [hab, ha, hb, rowSupp, colSupp]
  · simp [hab, ha, hb, rowSupp, colSupp]
  · simp [hab, ha, hb, rowSupp, colSupp]
  · have hr : rowSupp R i = true := decide_eq_true ⟨j, by rw [hab, ha, hb]; rfl⟩
    have hc : colSupp R j = true := decide_eq_true ⟨i, by rw [hab, ha, hb]; rfl⟩
    rw [hr, hc]

private theorem two_by_two_rank_le_one_xor_id_decomp (M : Matrix (Fin 2) (Fin 2) Bool)
    (_hM : ∃ a b : Fin 2 → Bool, ∀ r c, M r c = (a r && b c)) :
    ∃ (a₁ b₁ a₂ b₂ : Fin 2 → Bool), ∀ r c : Fin 2,
      xor (M r c) (xor (a₁ r && b₁ c) (a₂ r && b₂ c)) = decide (r = c) := by
  refine ⟨fun r => decide (r = 0), fun c => if c = 0 then !(M 0 0) else M 0 1,
    fun r => decide (r = 1), fun c => if c = 0 then M 1 0 else !(M 1 1), fun r c => ?_⟩
  fin_cases r <;> fin_cases c <;> simp

/-- **`Theorem 12` (`Claim 13`, `[GHR25-E1]` Repaired Monochromatic Rectangle Extraction):**
any blocky cover of `rankOneComm n` of size `K` yields nonempty monochromatic `U × V ⊆ RankOne_n⁻¹(1)`
satisfying `R_n ≤ 2 · K · |U|` and `R_n ≤ 2 · K · |V|`, where `R_n = (2^n - 1)^2 + 1`. -/
theorem thm12_claim13_monochromatic_rect {n K : ℕ}
    (hcov : HasBlockyCover (rankOneComm n) K) :
    ∃ U V : Finset (Assignment (n * n)),
      U.Nonempty ∧ V.Nonempty ∧
      (∀ u ∈ U, ∀ v ∈ V, rankOneComm n u v = true) ∧
      rankOneCount n ≤ 2 * K * U.card ∧
      rankOneCount n ≤ 2 * K * V.card := by
  classical
  obtain ⟨mats, hm_b, hm_sub, hm_cov⟩ := hcov
  let ones : Finset (Assignment (n * n) × Assignment (n * n)) :=
    Finset.univ.filter fun p => rankOneComm n p.1 p.2 = true
  have hones_card : ones.card = 2 ^ (n * n) * rankOneCount n := by
    rw [← card_rankOneComm_ones n]
    have heq : ones = (Finset.univ : Finset (Assignment (n * n))).biUnion fun x =>
        (Finset.univ.filter fun y => rankOneComm n x y = true).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨x, y⟩
      simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨a, b, hb, hab⟩ => by
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; exact hb⟩
    rw [heq, Finset.card_biUnion]
    · simp [Finset.card_map]
    · intro x₁ _ x₂ _ hne s h1 h2 ⟨_, _⟩ hm
      rcases Finset.mem_map.mp (h1 hm) with ⟨_, _, h1e⟩
      rcases Finset.mem_map.mp (h2 hm) with ⟨_, _, h2e⟩
      exact absurd ((Prod.mk.inj (h1e.trans h2e.symm)).1) hne
  have h1_lt_ones : 0 < ones.card := by
    rw [hones_card]
    exact Nat.mul_pos (Nat.two_pow_pos _) (one_le_rankOneCount n)
  let rectOf : Fin K → Finset (Assignment (n * n) × Assignment (n * n)) := fun i =>
    Finset.univ.filter fun p => mats i p.1 p.2 = true
  have hunion : ones ⊆ Finset.univ.biUnion rectOf := by
    intro p hp
    have ht := (Finset.mem_filter.mp hp).2
    obtain ⟨i, hi⟩ := hm_cov p.1 p.2 ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsum_ge : ones.card ≤ ∑ i : Fin K, (rectOf i).card :=
    (Finset.card_le_card hunion).trans Finset.card_biUnion_le
  have hex_i : ∃ i : Fin K, ones.card ≤ K * (rectOf i).card := by
    by_contra hnone
    push Not at hnone
    by_cases hK0 : K = 0
    · subst hK0; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum_ge; omega
    · have hsum_lt : ∑ i : Fin K, (rectOf i).card * K < ∑ _i : Fin K, ones.card :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hK0⟩, Finset.mem_univ _⟩
          fun i _ => by rw [Nat.mul_comm]; exact hnone i
      have htot : (∑ i : Fin K, (rectOf i).card) * K < ones.card * K := by
        rw [Finset.sum_mul]
        calc ∑ i : Fin K, (rectOf i).card * K < ∑ _i : Fin K, ones.card := hsum_lt
          _ = K * ones.card := by simp
          _ = ones.card * K := by ring
      have hlt' : ∑ i : Fin K, (rectOf i).card < ones.card :=
        Nat.lt_of_mul_lt_mul_right htot
      omega
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨k, a, b, hBspec⟩ := hm_b i₀
  let U : Fin k → Finset (Assignment (n * n)) := fun c =>
    Finset.univ.filter fun x => a x = some c
  let V : Fin k → Finset (Assignment (n * n)) := fun c =>
    Finset.univ.filter fun y => b y = some c
  have hrect_eq : (rectOf i₀).card = ∑ c : Fin k, (U c).card * (V c).card := by
    have heq_set : rectOf i₀ = (Finset.univ : Finset (Fin k)).biUnion fun c => U c ×ˢ V c := by
      ext ⟨x, y⟩
      simp only [rectOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, U, V, hBspec x y, decide_eq_true_eq]
    rw [heq_set, Finset.card_biUnion]
    · simp [Finset.card_product]
    · intro c₁ _ c₂ _ hne s hs₁ hs₂ ⟨x, y⟩ hmem
      have h1 := Finset.mem_product.mp (hs₁ hmem)
      have h2 := Finset.mem_product.mp (hs₂ hmem)
      have ha1 := (Finset.mem_filter.mp h1.1).2
      have ha2 := (Finset.mem_filter.mp h2.1).2
      exact absurd (Option.some.inj (ha1.symm.trans ha2)) hne
  have hsumUV : ∀ f : Assignment (n * n) → Option (Fin k),
      ∑ c : Fin k, (Finset.univ.filter fun z => f z = some c).card ≤ 2 ^ (n * n) := by
    intro f
    let W := fun c => Finset.univ.filter fun z => f z = some c
    have hcard : ((Finset.univ : Finset (Fin k)).biUnion W).card = ∑ c : Fin k, (W c).card :=
      Finset.card_biUnion fun c₁ _ c₂ _ hne s hs₁ hs₂ z hz => by
        have h1 := (Finset.mem_filter.mp (hs₁ hz)).2
        have h2 := (Finset.mem_filter.mp (hs₂ hz)).2
        exact absurd (Option.some.inj (h1.symm.trans h2)) hne
    calc ∑ c : Fin k, (W c).card = ((Finset.univ : Finset (Fin k)).biUnion W).card := hcard.symm
      _ ≤ (Finset.univ : Finset (Assignment (n * n))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (n * n) := by rw [Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment]
  have hsumU : ∑ c : Fin k, (U c).card ≤ 2 ^ (n * n) := hsumUV a
  have hsumV : ∑ c : Fin k, (V c).card ≤ 2 ^ (n * n) := hsumUV b
  have hex_c : ∃ c : Fin k,
      rankOneCount n ≤ 2 * K * (U c).card ∧ rankOneCount n ≤ 2 * K * (V c).card := by
    by_contra hnone
    push Not at hnone
    let C1 := (Finset.univ : Finset (Fin k)).filter fun c => 2 * K * (U c).card < rankOneCount n
    let C2 := (Finset.univ : Finset (Fin k)).filter fun c => 2 * K * (V c).card < rankOneCount n
    have hSide : ∀ (S : Finset (Fin k)) (A B : Fin k → ℕ),
        (∀ c ∈ S, 2 * K * A c < rankOneCount n) → ∑ c : Fin k, B c ≤ 2 ^ (n * n) →
        ∑ c ∈ S, 2 * K * A c * B c < rankOneCount n * 2 ^ (n * n) := by
      intro S A B hlt hsumB
      by_cases hB0 : ∑ c ∈ S, B c = 0
      · have hz : ∑ c ∈ S, 2 * K * A c * B c = 0 := Finset.sum_eq_zero fun c hc => by
          have := Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) hc
          have hc0 : B c = 0 := by omega
          simp [hc0]
        rw [hz]; exact Nat.mul_pos (one_le_rankOneCount n) (Nat.two_pow_pos _)
      · have hex_pos : ∃ c ∈ S, 0 < B c := by
          by_contra hno; push Not at hno; apply hB0
          exact Finset.sum_eq_zero fun c hc => Nat.eq_zero_of_le_zero (hno c hc)
        obtain ⟨c_pos, hc_pos, hBc_pos⟩ := hex_pos
        calc ∑ c ∈ S, 2 * K * A c * B c
            < ∑ c ∈ S, rankOneCount n * B c := Finset.sum_lt_sum
                (fun c hc => Nat.mul_le_mul_right _ (hlt c hc).le)
                ⟨c_pos, hc_pos, Nat.mul_lt_mul_of_pos_right (hlt c_pos hc_pos) hBc_pos⟩
          _ = rankOneCount n * ∑ c ∈ S, B c := by rw [← Finset.mul_sum]
          _ ≤ rankOneCount n * ∑ c : Fin k, B c :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          _ ≤ rankOneCount n * 2 ^ (n * n) := Nat.mul_le_mul_left _ hsumB
    have hC1_le := hSide C1 (fun c => (U c).card) (fun c => (V c).card)
      (fun c hc => (Finset.mem_filter.mp hc).2) hsumV
    have hC2_le : ∑ c ∈ C2, 2 * K * (U c).card * (V c).card < rankOneCount n * 2 ^ (n * n) := by
      simpa only [show ∀ c, 2 * K * (U c).card * (V c).card =
        2 * K * (V c).card * (U c).card from fun c => by ring] using
        hSide C2 (fun c => (V c).card) (fun c => (U c).card)
          (fun c hc => (Finset.mem_filter.mp hc).2) hsumU
    have huniv_sub : Finset.univ ⊆ C1 ∪ C2 := by
      intro c _
      by_cases hc1 : 2 * K * (U c).card < rankOneCount n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone c (Nat.le_of_not_lt hc1)⟩)
    have hlt_tot : 2 * K * (rectOf i₀).card < 2 * (rankOneCount n * 2 ^ (n * n)) := by
      calc 2 * K * (rectOf i₀).card
          = ∑ c : Fin k, 2 * K * (U c).card * (V c).card := by
              rw [hrect_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ ≤ ∑ c ∈ C1 ∪ C2, 2 * K * (U c).card * (V c).card :=
              Finset.sum_le_sum_of_subset huniv_sub
        _ ≤ (∑ c ∈ C1, 2 * K * (U c).card * (V c).card) +
              (∑ c ∈ C2, 2 * K * (U c).card * (V c).card) := by
              have hdisj : Disjoint C1 (C2 \ C1) := Finset.disjoint_left.mpr fun _ h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 h1
              rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
              exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
        _ < rankOneCount n * 2 ^ (n * n) + rankOneCount n * 2 ^ (n * n) :=
              add_lt_add hC1_le hC2_le
        _ = 2 * (rankOneCount n * 2 ^ (n * n)) := by ring
    have hge_tot : 2 * (rankOneCount n * 2 ^ (n * n)) ≤ 2 * K * (rectOf i₀).card := by
      calc 2 * (rankOneCount n * 2 ^ (n * n))
          = 2 * ones.card := by rw [hones_card]; ring
        _ ≤ 2 * (K * (rectOf i₀).card) := Nat.mul_le_mul_left 2 hi₀
        _ = 2 * K * (rectOf i₀).card := by ring
    omega
  obtain ⟨c₀, hcU, hcV⟩ := hex_c
  have h1R := one_le_rankOneCount n
  have hUne : (U c₀).Nonempty := Finset.card_pos.mp (by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hcU; omega)
  have hVne : (V c₀).Nonempty := Finset.card_pos.mp (by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hcV; omega)
  refine ⟨U c₀, V c₀, hUne, hVne, ?_, hcU, hcV⟩
  intro u hu v hv
  have hua := (Finset.mem_filter.mp hu).2
  have hvb := (Finset.mem_filter.mp hv).2
  have hm : mats i₀ u v = true := by
    rw [hBspec u v, decide_eq_true_eq]
    exact ⟨c₀, hua, hvb⟩
  exact hm_sub i₀ u v hm

private theorem two_le_card_pairs_of_full {n : ℕ}
    (w : Assignment (n * n)) (U : Finset (Assignment (n * n)))
    (hU : ∀ u ∈ U, IsRankOneBoolMat (unflatMat (vecXor u w)))
    (hbig : 15 ^ (n / 2) * 2 ^ (6 * n) < 16 ^ (n / 2) * U.card ^ 3) :
    let m : ℕ := n / 2
    let quadOf : Assignment (n * n) → Fin m → Bool × Bool × Bool × Bool := fun u j =>
      let M := unflatMat (vecXor u w)
      let ℓ := rowSupp M
      let r := colSupp M
      (ℓ ⟨2 * j.val, by omega⟩, ℓ ⟨2 * j.val + 1, by omega⟩,
       r ⟨2 * j.val, by omega⟩, r ⟨2 * j.val + 1, by omega⟩)
    let G : Finset (Fin m) := Finset.univ.filter fun j => (U.image fun u => quadOf u j).card = 16
    2 * m < 3 * G.card := by
  classical
  intro m quadOf G
  let rem : ℕ := n % 2
  have hmn : 2 * m + rem = n := Nat.div_add_mod n 2
  let remBit : Assignment (n * n) → Fin rem → Bool × Bool := fun u j =>
    let M := unflatMat (vecXor u w)
    (rowSupp M ⟨2 * m + j.val, by omega⟩, colSupp M ⟨2 * m + j.val, by omega⟩)
  let enc : Assignment (n * n) →
      (Fin m → Bool × Bool × Bool × Bool) × (Fin rem → Bool × Bool) :=
    fun u => (quadOf u, remBit u)
  have hinj : Set.InjOn enc U := by
    intro u₁ hu1 u₂ hu2 heq
    have hM1 := hU u₁ hu1
    have hM2 := hU u₂ hu2
    have hsupp_eq : ∀ (sup : BoolMat n → Fin n → Bool)
        (hq : ∀ j : Fin m, sup (unflatMat (vecXor u₁ w)) ⟨2 * j.val, by omega⟩ =
            sup (unflatMat (vecXor u₂ w)) ⟨2 * j.val, by omega⟩ ∧
          sup (unflatMat (vecXor u₁ w)) ⟨2 * j.val + 1, by omega⟩ =
            sup (unflatMat (vecXor u₂ w)) ⟨2 * j.val + 1, by omega⟩)
        (hr : ∀ j : Fin rem, sup (unflatMat (vecXor u₁ w)) ⟨2 * m + j.val, by omega⟩ =
            sup (unflatMat (vecXor u₂ w)) ⟨2 * m + j.val, by omega⟩),
        sup (unflatMat (vecXor u₁ w)) = sup (unflatMat (vecXor u₂ w)) := by
      intro sup hq hr
      funext idx
      by_cases hlt : idx.val < 2 * m
      · let j : Fin m := ⟨idx.val / 2, Nat.div_lt_of_lt_mul hlt⟩
        rcases Nat.mod_two_eq_zero_or_one idx.val with h0 | h1
        · have hi : idx = ⟨2 * j.val, by dsimp only [j]; omega⟩ := Fin.ext (by dsimp only [j]; omega)
          rw [hi]; exact (hq j).1
        · have hi : idx = ⟨2 * j.val + 1, by dsimp only [j]; omega⟩ := Fin.ext (by dsimp only [j]; omega)
          rw [hi]; exact (hq j).2
      · have hrem1 : rem = 1 := by omega
        let j : Fin rem := ⟨0, by omega⟩
        have hi : idx = ⟨2 * m + j.val, by dsimp only [j]; omega⟩ := Fin.ext (by dsimp only [j]; omega)
        rw [hi]; exact hr j
    have hrow_eq := hsupp_eq rowSupp
      (fun j => have hq := congrFun (congrArg Prod.fst heq) j
        ⟨congrArg Prod.fst hq, congrArg (fun q => q.2.1) hq⟩)
      (fun j => congrArg Prod.fst (congrFun (congrArg Prod.snd heq) j))
    have hcol_eq := hsupp_eq colSupp
      (fun j => have hq := congrFun (congrArg Prod.fst heq) j
        ⟨congrArg (fun q => q.2.2.1) hq, congrArg (fun q => q.2.2.2) hq⟩)
      (fun j => congrArg Prod.snd (congrFun (congrArg Prod.snd heq) j))
    have eMat : unflatMat (vecXor u₁ w) = unflatMat (vecXor u₂ w) := by
      rw [isRankOneBoolMat_eq_rectMat_supp hM1, isRankOneBoolMat_eq_rectMat_supp hM2,
        hrow_eq, hcol_eq]
    have eVec := congrArg flatMat eMat
    simp only [PNP.GHR25RankOneEqualityCore.flatMat_unflatMat] at eVec
    have eFin := congrArg (fun v => vecXor v w) eVec
    simpa [vecXor_cancel_left] using eFin
  let imgs : Fin m → Finset (Bool × Bool × Bool × Bool) := fun j => U.image fun u => quadOf u j
  let PiSet : Finset (Fin m → Bool × Bool × Bool × Bool) :=
    Fintype.piFinset imgs
  have hmem : ∀ u ∈ U, enc u ∈ PiSet ×ˢ (Finset.univ : Finset (Fin rem → Bool × Bool)) := by
    intro u hu
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hcard_le : U.card ≤
      (∏ j : Fin m, (imgs j).card) * (Finset.univ : Finset (Fin rem → Bool × Bool)).card := by
    have h1 := Finset.card_le_card_of_injOn enc hmem hinj
    rwa [Finset.card_product, Fintype.card_piFinset] at h1
  have himg_le : ∀ j : Fin m, (imgs j).card ≤ if j ∈ G then 16 else 15 := by
    intro j
    have hle16 : (imgs j).card ≤ 16 := by
      calc (imgs j).card ≤ (Finset.univ : Finset (Bool × Bool × Bool × Bool)).card :=
            Finset.card_le_univ _
        _ = 16 := by decide
    by_cases hj : j ∈ G
    · simp only [hj, ↓reduceIte]; exact hle16
    · simp only [hj, ↓reduceIte]
      have hne : (imgs j).card ≠ 16 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  have hprod_le : ∏ j : Fin m, (imgs j).card ≤ 16 ^ G.card * 15 ^ (m - G.card) := by
    have h1 : ∏ j : Fin m, (imgs j).card ≤ ∏ j : Fin m, (if j ∈ G then 16 else 15) :=
      Finset.prod_le_prod fun j _ => himg_le j
    have h2 : ∏ j : Fin m, (if j ∈ G then 16 else 15) = 16 ^ G.card * 15 ^ (m - G.card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hG : (Finset.univ.filter fun x : Fin m => x ∈ G) = G := by ext x; simp
      have hcG : (Finset.univ.filter fun x : Fin m => x ∉ G) = Finset.univ \ G := by
        ext x; simp
      rw [hG, hcG, Finset.card_sdiff_of_subset (Finset.subset_univ G),
        Finset.card_univ, Fintype.card_fin]
    exact h1.trans_eq h2
  have hrem_card : (Finset.univ : Finset (Fin rem → Bool × Bool)).card = 4 ^ rem := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hU_le : U.card ≤ 16 ^ G.card * 15 ^ (m - G.card) * 4 ^ rem := by
    rw [hrem_card] at hcard_le
    exact hcard_le.trans (Nat.mul_le_mul_right _ hprod_le)
  by_contra hbad
  have h3G : 3 * G.card ≤ 2 * m := by omega
  have hGm : G.card ≤ m := (Finset.card_le_univ G).trans_eq (Fintype.card_fin m)
  let eExp : ℕ := 3 * (m - G.card) - m
  have he_eq : 3 * (m - G.card) = m + eExp := by dsimp only [eExp]; omega
  have he_sum : m + 3 * G.card + eExp = 3 * m := by dsimp only [eExp]; omega
  have hU3 : 16 ^ m * U.card ^ 3 ≤ 15 ^ m * 2 ^ (6 * n) := by
    have hp1 : U.card ^ 3 ≤ (16 ^ G.card * 15 ^ (m - G.card) * 4 ^ rem) ^ 3 :=
      Nat.pow_le_pow_left hU_le 3
    have hp2 : (16 ^ G.card * 15 ^ (m - G.card) * 4 ^ rem) ^ 3 =
        16 ^ (3 * G.card) * 15 ^ (3 * (m - G.card)) * 4 ^ (3 * rem) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm G.card 3,
        mul_comm (m - G.card) 3, mul_comm rem 3]
    have h15_split : 15 ^ (3 * (m - G.card)) ≤ 15 ^ m * 16 ^ eExp := by
      rw [he_eq, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) eExp)
    have h6n : 16 ^ (3 * m) * 4 ^ (3 * rem) = 2 ^ (6 * n) := by
      rw [show 16 = 2 ^ 4 by decide, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega
    calc 16 ^ m * U.card ^ 3
        ≤ 16 ^ m * (16 ^ (3 * G.card) * 15 ^ (3 * (m - G.card)) * 4 ^ (3 * rem)) :=
          Nat.mul_le_mul_left _ (hp1.trans_eq hp2)
      _ ≤ 16 ^ m * (16 ^ (3 * G.card) * (15 ^ m * 16 ^ eExp) * 4 ^ (3 * rem)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ h15_split))
      _ = 15 ^ m * (16 ^ (m + 3 * G.card + eExp) * 4 ^ (3 * rem)) := by
          rw [pow_add, pow_add]; ring
      _ = 15 ^ m * (16 ^ (3 * m) * 4 ^ (3 * rem)) := by rw [he_sum]
      _ = 15 ^ m * 2 ^ (6 * n) := by rw [h6n]
  dsimp only [m] at hU3; omega

/-- **`Theorem 12` (`Claim 14`, `[GHR25-E2]` Pure-`ℕ` Entropy-Free Contradiction):**
no monochromatic rectangle `U × V ⊆ RankOne_n⁻¹(1)` can satisfy both
`15^{n/2} · 2^{6n} < 16^{n/2} · |U|^3` and `15^{n/2} · 2^{6n} < 16^{n/2} · |V|^3`. -/
theorem thm12_claim14_large_rect_impossible {n : ℕ}
    (U V : Finset (Assignment (n * n))) (hU_ne : U.Nonempty) (hV_ne : V.Nonempty)
    (hmono : ∀ u ∈ U, ∀ v ∈ V, rankOneComm n u v = true)
    (hU_big : 15 ^ (n / 2) * 2 ^ (6 * n) < 16 ^ (n / 2) * U.card ^ 3)
    (hV_big : 15 ^ (n / 2) * 2 ^ (6 * n) < 16 ^ (n / 2) * V.card ^ 3) :
    False := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨v₀, hv₀⟩ := hV_ne
  let m : ℕ := n / 2
  let quadA : Assignment (n * n) → Fin m → Bool × Bool × Bool × Bool := fun u j =>
    let M := unflatMat (vecXor u v₀)
    (rowSupp M ⟨2 * j.val, by omega⟩, rowSupp M ⟨2 * j.val + 1, by omega⟩,
     colSupp M ⟨2 * j.val, by omega⟩, colSupp M ⟨2 * j.val + 1, by omega⟩)
  let quadB : Assignment (n * n) → Fin m → Bool × Bool × Bool × Bool := fun v j =>
    let M := unflatMat (vecXor v u₀)
    (rowSupp M ⟨2 * j.val, by omega⟩, rowSupp M ⟨2 * j.val + 1, by omega⟩,
     colSupp M ⟨2 * j.val, by omega⟩, colSupp M ⟨2 * j.val + 1, by omega⟩)
  let GA : Finset (Fin m) := Finset.univ.filter fun j => (U.image fun u => quadA u j).card = 16
  let GB : Finset (Fin m) := Finset.univ.filter fun j => (V.image fun v => quadB v j).card = 16
  have hGA : 2 * m < 3 * GA.card :=
    two_le_card_pairs_of_full v₀ U (fun u hu => by
      have h := hmono u hu v₀ hv₀
      simpa [rankOneComm, PNP.XORCommFourierSparsityCore.xorLift, rankOneBool_eq_true_iff] using h)
      hU_big
  have hGB : 2 * m < 3 * GB.card :=
    two_le_card_pairs_of_full u₀ V (fun v hv => by
      have h := hmono u₀ hu₀ v hv
      simp only [rankOneComm, PNP.XORCommFourierSparsityCore.xorLift, rankOneBool_eq_true_iff] at h
      rwa [vecXor_comm u₀ v] at h) hV_big
  have hInter : (GA ∩ GB).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint GA GB := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard : GA.card + GB.card ≤ m := by
      calc GA.card + GB.card = (GA ∪ GB).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    omega
  obtain ⟨j₀, hj₀⟩ := hInter
  have hj₀A : (U.image fun u => quadA u j₀).card = 16 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).1).2
  have hj₀B : (V.image fun v => quadB v j₀).card = 16 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).2).2
  have himgA : U.image (fun u => quadA u j₀) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hj₀A]; decide)
  have himgB : (V.image fun v => quadB v j₀).card =
      (Finset.univ : Finset (Bool × Bool × Bool × Bool)).card := by
    rw [hj₀B]; decide
  have himgB_eq : V.image (fun v => quadB v j₀) = Finset.univ := Finset.eq_univ_of_card _ himgB
  let rIdx : Fin 2 → Fin n := fun r => if r = 0 then ⟨2 * j₀.val, by omega⟩ else ⟨2 * j₀.val + 1, by omega⟩
  let M₀ : Matrix (Fin 2) (Fin 2) Bool := fun r c => unflatMat (vecXor u₀ v₀) (rIdx r) (rIdx c)
  have hM0_rk1 : ∃ a b : Fin 2 → Bool, ∀ r c, M₀ r c = (a r && b c) := by
    have h0 := hmono u₀ hu₀ v₀ hv₀
    simp only [rankOneComm, PNP.XORCommFourierSparsityCore.xorLift, rankOneBool_eq_true_iff] at h0
    obtain ⟨α, β, hαβ⟩ := h0
    exact ⟨fun r => α (rIdx r), fun c => β (rIdx c), fun r c => hαβ (rIdx r) (rIdx c)⟩
  obtain ⟨a₁, b₁, a₂, b₂, hdecomp⟩ := two_by_two_rank_le_one_xor_id_decomp M₀ hM0_rk1
  have hu_ex : ∃ u ∈ U, quadA u j₀ = (a₁ 0, a₁ 1, b₁ 0, b₁ 1) := by
    have hmem : (a₁ 0, a₁ 1, b₁ 0, b₁ 1) ∈ U.image (fun u => quadA u j₀) := by
      rw [himgA]; exact Finset.mem_univ _
    exact Finset.mem_image.mp hmem
  have hv_ex : ∃ v ∈ V, quadB v j₀ = (a₂ 0, a₂ 1, b₂ 0, b₂ 1) := by
    have hmem : (a₂ 0, a₂ 1, b₂ 0, b₂ 1) ∈ V.image (fun v => quadB v j₀) := by
      rw [himgB_eq]; exact Finset.mem_univ _
    exact Finset.mem_image.mp hmem
  obtain ⟨u, hu, hqu⟩ := hu_ex
  obtain ⟨v, hv, hqv⟩ := hv_ex
  have hsubRect : ∀ (x y : Assignment (n * n)) (aa bb : Fin 2 → Bool),
      rankOneComm n x y = true →
      (rowSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val, by omega⟩,
       rowSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val + 1, by omega⟩,
       colSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val, by omega⟩,
       colSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val + 1, by omega⟩) =
        (aa 0, aa 1, bb 0, bb 1) →
      ∀ r c : Fin 2, unflatMat (vecXor x y) (rIdx r) (rIdx c) = (aa r && bb c) := by
    intro x y aa bb hxy hq r c
    have hM : IsRankOneBoolMat (unflatMat (vecXor x y)) := by
      simpa [rankOneComm, PNP.XORCommFourierSparsityCore.xorLift, rankOneBool_eq_true_iff] using hxy
    conv_lhs => rw [isRankOneBoolMat_eq_rectMat_supp hM]
    dsimp only [rectMat]
    have ha0 : rowSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val, _⟩ = aa 0 := congrArg Prod.fst hq
    have ha1 : rowSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val + 1, _⟩ = aa 1 :=
      congrArg (fun q => q.2.1) hq
    have hb0 : colSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val, _⟩ = bb 0 :=
      congrArg (fun q => q.2.2.1) hq
    have hb1 : colSupp (unflatMat (vecXor x y)) ⟨2 * j₀.val + 1, _⟩ = bb 1 :=
      congrArg (fun q => q.2.2.2) hq
    fin_cases r <;> fin_cases c
    · simp [rIdx, ha0, hb0]
    · simp [rIdx, ha0, hb1]
    · simp [rIdx, ha1, hb0]
    · simp [rIdx, ha1, hb1]
  have hsubA : ∀ r c : Fin 2, unflatMat (vecXor u v₀) (rIdx r) (rIdx c) = (a₁ r && b₁ c) :=
    hsubRect u v₀ a₁ b₁ (hmono u hu v₀ hv₀) hqu
  have hsubB : ∀ r c : Fin 2, unflatMat (vecXor v u₀) (rIdx r) (rIdx c) = (a₂ r && b₂ c) := by
    refine hsubRect v u₀ a₂ b₂ ?_ hqv
    have h := hmono u₀ hu₀ v hv
    simp only [rankOneComm, PNP.XORCommFourierSparsityCore.xorLift] at h ⊢
    rwa [vecXor_comm u₀ v] at h
  have hxor_uv : ∀ r c : Fin 2,
      unflatMat (vecXor u v) (rIdx r) (rIdx c) =
        xor (M₀ r c) (xor (a₁ r && b₁ c) (a₂ r && b₂ c)) := by
    intro r c
    rw [← hsubA r c, ← hsubB r c]
    dsimp only [M₀, unflatMat, vecXor]
    cases u _ <;> cases v _ <;> cases u₀ _ <;> cases v₀ _ <;> decide
  have hI2 : ∀ r c : Fin 2, unflatMat (vecXor u v) (rIdx r) (rIdx c) = decide (r = c) := fun r c =>
    (hxor_uv r c).trans (hdecomp r c)
  have hMuv : IsRankOneBoolMat (unflatMat (vecXor u v)) := by
    have h := hmono u hu v hv
    simpa [rankOneComm, PNP.XORCommFourierSparsityCore.xorLift, rankOneBool_eq_true_iff] using h
  obtain ⟨α, β, hαβ⟩ := hMuv
  have h00 : (α (rIdx 0) && β (rIdx 0)) = true := by rw [← hαβ, hI2 0 0]; decide
  have h11 : (α (rIdx 1) && β (rIdx 1)) = true := by rw [← hαβ, hI2 1 1]; decide
  have h01 : (α (rIdx 0) && β (rIdx 1)) = false := by rw [← hαβ, hI2 0 1]; decide
  have ha0 : α (rIdx 0) = true := ((Bool.and_eq_true _ _).mp h00).1
  have hb1 : β (rIdx 1) = true := ((Bool.and_eq_true _ _).mp h11).2
  rw [ha0, hb1] at h01
  cases h01

private theorem pow_16_11_ge_two_mul_15_11 (k : ℕ) :
    2 ^ k * 15 ^ (11 * k) ≤ 16 ^ (11 * k) := by
  have hbase : 2 * 15 ^ 11 ≤ 16 ^ 11 := by decide
  induction k with
  | zero => simp
  | succ k ih =>
      calc 2 ^ (k + 1) * 15 ^ (11 * (k + 1))
          = (2 ^ k * 15 ^ (11 * k)) * (2 * 15 ^ 11) := by
              rw [pow_succ, show 11 * (k + 1) = 11 * k + 11 by omega, pow_add]; ring
        _ ≤ 16 ^ (11 * k) * (2 * 15 ^ 11) := Nat.mul_le_mul_right _ ih
        _ ≤ 16 ^ (11 * k) * 16 ^ 11 := Nat.mul_le_mul_left _ hbase
        _ = 16 ^ (11 * (k + 1)) := by
            rw [show 11 * (k + 1) = 11 * k + 11 by omega, pow_add]

/-- **`Theorem 12` (`bc(RankOne_n) > 2^{n / 200}` for `n ≥ 70`, `[GHR25-E1, E2]`):**
for all `n ≥ 70`, `rankOneComm n` admits no blocky cover of size at most `2 ^ (n / 200)`. -/
theorem thm12_bc_rankOne_exp_lb {n : ℕ} (hn : 70 ≤ n) :
    ¬ HasBlockyCover (rankOneComm n) (2 ^ (n / 200)) := by
  intro hcov
  obtain ⟨U, V, hUne, hVne, hmono, hcU, hcV⟩ := thm12_claim13_monochromatic_rect hcov
  let K : ℕ := 2 ^ (n / 200)
  have h31 : 31 * 2 ^ (2 * n) ≤ 32 * rankOneCount n :=
    thirtyone_mul_two_pow_le_thirtytwo_mul_rankOneCount (by omega)
  have hpow3 : 31 ^ 3 * 2 ^ (6 * n) ≤ 32 ^ 3 * rankOneCount n ^ 3 := by
    have h1 := Nat.pow_le_pow_left h31 3
    have h6 : (2 ^ (2 * n)) ^ 3 = 2 ^ (6 * n) := by rw [← pow_mul]; congr 1; ring
    calc 31 ^ 3 * 2 ^ (6 * n) = (31 * 2 ^ (2 * n)) ^ 3 := by rw [mul_pow, h6]
      _ ≤ (32 * rankOneCount n) ^ 3 := h1
      _ = 32 ^ 3 * rankOneCount n ^ 3 := by ring
  have hgap : 32 ^ 3 * (8 * K ^ 3) * 15 ^ (n / 2) < 31 ^ 3 * 16 ^ (n / 2) := by
    have h2K : 8 * K ^ 3 = 2 ^ (3 * (n / 200) + 3) := by
      dsimp only [K]
      rw [← pow_mul, mul_comm (n / 200) 3, pow_add, Nat.mul_comm]
      norm_num
    have hexp : 11 * (3 * (n / 200) + 3) + 2 ≤ n / 2 := by
      by_cases hlt : n < 200
      · rw [Nat.div_eq_of_lt hlt]; omega
      · have := Nat.div_pos (by omega : 200 ≤ n) (by decide)
        have := Nat.div_add_mod n 200; omega
    let t := 3 * (n / 200) + 3; let remM := n / 2 - (11 * t + 2)
    have hm_eq : n / 2 = 11 * t + 2 + remM := by dsimp only [remM]; omega
    have hlhs : 32 ^ 3 * (8 * K ^ 3) = 32 ^ 3 * 2 ^ t := by rw [h2K]
    have h15 : 15 ^ (n / 2) = 15 ^ (11 * t) * 15 ^ 2 * 15 ^ remM := by rw [hm_eq, pow_add, pow_add]
    have h16 : 16 ^ (n / 2) = 16 ^ (11 * t) * 16 ^ 2 * 16 ^ remM := by rw [hm_eq, pow_add, pow_add]
    rw [hlhs, h15, h16]
    calc 32 ^ 3 * 2 ^ t * (15 ^ (11 * t) * 15 ^ 2 * 15 ^ remM)
        = (32 ^ 3 * 15 ^ 2) * (2 ^ t * 15 ^ (11 * t)) * 15 ^ remM := by ring
      _ ≤ (32 ^ 3 * 15 ^ 2) * 16 ^ (11 * t) * 15 ^ remM :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_16_11_ge_two_mul_15_11 t))
      _ ≤ (32 ^ 3 * 15 ^ 2) * 16 ^ (11 * t) * 16 ^ remM :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) remM)
      _ < (31 ^ 3 * 16 ^ 2) * 16 ^ (11 * t) * 16 ^ remM := Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
      _ = 31 ^ 3 * (16 ^ (11 * t) * 16 ^ 2 * 16 ^ remM) := by ring
  have hR_lt : 8 * K ^ 3 * 15 ^ (n / 2) * 2 ^ (6 * n) < 16 ^ (n / 2) * rankOneCount n ^ 3 :=
    Nat.lt_of_mul_lt_mul_left <| calc 32 ^ 3 * (8 * K ^ 3 * 15 ^ (n / 2) * 2 ^ (6 * n))
        = (32 ^ 3 * (8 * K ^ 3) * 15 ^ (n / 2)) * 2 ^ (6 * n) := by ring
      _ < (31 ^ 3 * 16 ^ (n / 2)) * 2 ^ (6 * n) := Nat.mul_lt_mul_of_pos_right hgap (Nat.two_pow_pos _)
      _ = 16 ^ (n / 2) * (31 ^ 3 * 2 ^ (6 * n)) := by ring
      _ ≤ 16 ^ (n / 2) * (32 ^ 3 * rankOneCount n ^ 3) := Nat.mul_le_mul_left _ hpow3
      _ = 32 ^ 3 * (16 ^ (n / 2) * rankOneCount n ^ 3) := by ring
  have hSide_big : ∀ c : ℕ, rankOneCount n ≤ 2 * K * c →
      15 ^ (n / 2) * 2 ^ (6 * n) < 16 ^ (n / 2) * c ^ 3 := by
    intro c hcc
    have hc3 : rankOneCount n ^ 3 ≤ 8 * K ^ 3 * c ^ 3 :=
      (Nat.pow_le_pow_left hcc 3).trans_eq (by ring)
    have hKpos : 0 < 8 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
    exact Nat.lt_of_mul_lt_mul_left <| calc (8 * K ^ 3) * (15 ^ (n / 2) * 2 ^ (6 * n))
        = 8 * K ^ 3 * 15 ^ (n / 2) * 2 ^ (6 * n) := by ring
      _ < 16 ^ (n / 2) * rankOneCount n ^ 3 := hR_lt
      _ ≤ 16 ^ (n / 2) * (8 * K ^ 3 * c ^ 3) := Nat.mul_le_mul_left _ hc3
      _ = (8 * K ^ 3) * (16 ^ (n / 2) * c ^ 3) := by ring
  exact thm12_claim14_large_rect_impossible U V hUne hVne hmono
    (hSide_big U.card hcU) (hSide_big V.card hcV)

/-- **`Theorem 12` (`NDEq(RankOne_n) = Ω(n)`):**
for all `n ≥ 70` and every `HasNDeqTotalCost (rankOneComm n) t`,
`2 ^ (n / 200) < 2 ^ (3 * t) * (2 * (n * n) + 2)` (forcing `n ≤ 600 · t + 200 · log₂(2n² + 2) + 200`). -/
theorem thm12_ndeq_rankOne_linear_lb {n t : ℕ} (hn : 70 ≤ n)
    (hnd : HasNDeqTotalCost (rankOneComm n) t) :
    2 ^ (n / 200) < 2 ^ (3 * t) * (2 * (n * n) + 2) := by
  obtain ⟨m, d, hmd, hcost⟩ := hnd
  have hN2 : 2 ≤ Fintype.card (Assignment (n * n)) * Fintype.card (Assignment (n * n)) := by
    rw [PNP.XORCommFourierSparsityCore.card_assignment]
    have hnn1 : 1 ≤ n * n := by nlinarith
    have h2 : 2 ≤ 2 ^ (n * n) := (show 2 = 2 ^ 1 by rfl).symm ▸ Nat.pow_le_pow_right (by decide) hnn1
    have h1 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
    nlinarith
  have hlog_le : Nat.log 2 (Fintype.card (Assignment (n * n)) * Fintype.card (Assignment (n * n))) + 1 ≤
      2 * (n * n) + 2 := by
    rw [PNP.XORCommFourierSparsityCore.card_assignment, ← pow_add, ← Nat.two_mul]
    have hlt : Nat.log 2 (2 ^ (2 * (n * n))) = 2 * (n * n) := Nat.log_pow (by decide) _
    omega
  have hbc := (lemma11_ndeq_to_bc hN2 hcost).1
  by_contra hle
  push Not at hle
  have hle_bc : 2 ^ m * 5 ^ d *
      (Nat.log 2 (Fintype.card (Assignment (n * n)) * Fintype.card (Assignment (n * n))) + 1) ≤
      2 ^ (n / 200) := by
    have h52 : 2 ^ m * 5 ^ d ≤ 2 ^ (3 * t) := by
      calc 2 ^ m * 5 ^ d ≤ 2 ^ m * (2 ^ 3) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
        _ ≤ 2 ^ (3 * m) * 2 ^ (3 * d) := by
            rw [← pow_mul]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (3 * (m + d)) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 ^ m * 5 ^ d *
          (Nat.log 2 (Fintype.card (Assignment (n * n)) * Fintype.card (Assignment (n * n))) + 1)
        ≤ 2 ^ (3 * t) * (2 * (n * n) + 2) := Nat.mul_le_mul h52 hlog_le
      _ ≤ 2 ^ (n / 200) := hle
  obtain ⟨mats, hm_b, hm_sub, hm_cov⟩ := hbc
  let r₀ := 2 ^ m * 5 ^ d *
    (Nat.log 2 (Fintype.card (Assignment (n * n)) * Fintype.card (Assignment (n * n))) + 1)
  have hcov_big : HasBlockyCover (rankOneComm n) (2 ^ (n / 200)) := by
    by_cases hr0 : r₀ = 0
    · refine ⟨fun _ _ _ => false, fun _ => isBlockyMatrix_allFalse _ _, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro x y ht
        obtain ⟨⟨j, hj⟩, _⟩ := hm_cov x y ht
        omega
    · refine ⟨fun i => if h : i.val < r₀ then mats ⟨i.val, h⟩ else fun _ _ => false, ?_, ?_, ?_⟩
      · intro i
        by_cases hlt : i.val < r₀ <;> simp only [hlt, ↓reduceDIte]
        · exact hm_b _
        · exact isBlockyMatrix_allFalse _ _
      · intro i x y h
        by_cases hlt : i.val < r₀ <;> simp only [hlt, ↓reduceDIte] at h
        · exact hm_sub _ x y h
        · cases h
      · intro x y ht
        obtain ⟨⟨j, hj⟩, hjm⟩ := hm_cov x y ht
        have hj' : j < r₀ := hj
        refine ⟨⟨j, lt_of_lt_of_le hj hle_bc⟩, ?_⟩
        change (if h : j < r₀ then mats ⟨j, h⟩ else fun _ _ => false) x y = true
        simp only [hj', ↓reduceDIte]; exact hjm
  exact thm12_bc_rankOne_exp_lb hn hcov_big

private theorem exists_two_pow_gt_npeq_rhs (C k : ℕ) :
    ∃ n : ℕ, 70 ≤ n ∧ 2 ^ (3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k)) * (2 * (n * n) + 2) ≤
      2 ^ (n / 200) := by
  let L₁ := 3 * C * 3 ^ k + 3
  let q := L₁ + k + 12
  have hq12 : 12 ≤ q := by dsimp only [q]; omega
  have hq_sq : q * q ≤ 2 ^ q := by
    have hind : ∀ p : ℕ, 4 ≤ p → p * p ≤ 2 ^ p := by
      intro p hp
      induction p, hp using Nat.le_induction with
      | base => decide
      | succ p _ ih => rw [pow_succ]; nlinarith
    exact hind q (by omega)
  let M := 2 ^ q
  have hM12 : 4096 ≤ M := by
    dsimp only [M]
    calc 4096 = 2 ^ 12 := by decide
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq12
  let n := 2 ^ M
  have hn70 : 70 ≤ n := by
    dsimp only [n]
    calc 70 ≤ 2 ^ 7 := by decide
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog_n : Nat.log 2 (n * n + 2) + 1 ≤ 3 * M := by
    have hnn : n * n + 2 < 2 ^ (2 * M + 1) := by
      have h1 : n * n = 2 ^ (2 * M) := by dsimp only [n]; rw [← pow_add, Nat.two_mul]
      have h2 : 2 ^ (2 * M + 1) = 2 * 2 ^ (2 * M) := by rw [pow_succ, Nat.mul_comm]
      have h4 : 4 ≤ 2 ^ (2 * M) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlg : Nat.log 2 (n * n + 2) ≤ 2 * M := by
      by_contra hgt
      have hge : 2 * M + 1 ≤ Nat.log 2 (n * n + 2) := by omega
      have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge)
        (Nat.pow_log_le_self 2 (by omega : n * n + 2 ≠ 0))
      omega
    omega
  have hLHS_exp : 3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k) + (2 * M + 2) ≤ n / 200 := by
    have hpoly : 3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k) ≤ 3 * C * 3 ^ k * M ^ k := by
      have hp := Nat.pow_le_pow_left hlog_n k
      calc 3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k)
          ≤ 3 * (C * (3 * M) ^ k) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C hp)
        _ = 3 * C * 3 ^ k * M ^ k := by rw [mul_pow]; ring
    have h2M_le : 2 * M + 2 ≤ 3 * M ^ k + 2 * M := by
      have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
      omega
    have hsum_le : 3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k) + (2 * M + 2) ≤ L₁ * M ^ (k + 1) := by
      have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
      have hM_ge1 : 1 ≤ M := by omega
      have hL1_ge3 : 3 ≤ L₁ := by dsimp only [L₁]; omega
      calc 3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k) + (2 * M + 2)
          ≤ 3 * C * 3 ^ k * M ^ k + (3 * M ^ k + 2 * M) := Nat.add_le_add hpoly h2M_le
        _ ≤ (3 * C * 3 ^ k + 3) * M ^ k + 2 * M := by nlinarith
        _ = L₁ * M ^ k + 2 * M := rfl
        _ ≤ L₁ * M ^ k + 3 * (M - 1) := Nat.add_le_add_left (by omega) _
        _ ≤ L₁ * M ^ k + L₁ * M ^ k * (M - 1) := by
            have h3 : 3 ≤ L₁ * M ^ k := by nlinarith
            exact Nat.add_le_add_left (Nat.mul_le_mul_right (M - 1) h3) _
        _ = L₁ * (M ^ k * M) := by
            have hMm1 : 1 + (M - 1) = M := by omega
            calc L₁ * M ^ k + L₁ * M ^ k * (M - 1)
                = L₁ * M ^ k * (1 + (M - 1)) := by ring
              _ = L₁ * M ^ k * M := by rw [hMm1]
              _ = L₁ * (M ^ k * M) := by ring
        _ = L₁ * M ^ (k + 1) := by rw [pow_succ]
    have hL1_le : L₁ * M ^ (k + 1) ≤ 2 ^ (M - 8) := by
      have hCB : L₁ < 2 ^ L₁ := Nat.lt_two_pow_self
      have hpow_exp : L₁ + (k + 1) * q + 8 ≤ 2 ^ q := by
        have hqq : L₁ + (k + 1) * q + 8 ≤ q * q := by dsimp only [q]; nlinarith
        exact hqq.trans hq_sq
      have hsum8 : L₁ * M ^ (k + 1) * 2 ^ 8 < 2 ^ M := by
        calc L₁ * M ^ (k + 1) * 2 ^ 8
            < 2 ^ L₁ * (2 ^ q) ^ (k + 1) * 2 ^ 8 :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right hCB (Nat.pow_pos (Nat.two_pow_pos q)))
                (by decide)
          _ = 2 ^ (L₁ + (k + 1) * q + 8) := by
              rw [← pow_mul, Nat.mul_comm q (k + 1), ← pow_add, ← pow_add]
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hpow_exp
      have h28 : 2 ^ M = 2 ^ (M - 8) * 2 ^ 8 := by
        rw [← pow_add]; congr 1; omega
      rw [h28] at hsum8
      exact (Nat.lt_of_mul_lt_mul_right hsum8).le
    have h256 : 2 ^ (M - 8) ≤ n / 200 := by
      have hmul : 2 ^ (M - 8) * 200 ≤ 2 ^ (M - 8) * 256 := Nat.mul_le_mul_left _ (by decide)
      have hpow : 2 ^ (M - 8) * 256 = n := by
        change 2 ^ (M - 8) * 2 ^ 8 = 2 ^ M
        rw [← pow_add]; congr 1; omega
      rw [hpow] at hmul
      exact Nat.le_div_iff_mul_le (by decide) |>.mpr hmul
    exact hsum_le.trans (hL1_le.trans h256)
  have h2nn2 : 2 * (n * n) + 2 ≤ 2 ^ (2 * M + 2) := by
    have h1 : n * n = 2 ^ (2 * M) := by dsimp only [n]; rw [← pow_add, Nat.two_mul]
    have h2 : 2 ^ (2 * M + 2) = 4 * 2 ^ (2 * M) := by rw [pow_add, Nat.mul_comm]; norm_num
    have h4 : 2 ≤ 2 ^ (2 * M) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨n, hn70, ?_⟩
  calc 2 ^ (3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k)) * (2 * (n * n) + 2)
      ≤ 2 ^ (3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k)) * 2 ^ (2 * M + 2) :=
        Nat.mul_le_mul_left _ h2nn2
    _ = 2 ^ (3 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k) + (2 * M + 2)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (n / 200) := Nat.pow_le_pow_right (by decide) hLHS_exp

/-- **`Theorem 12` (`BPP₀^{cc} ⊈ NP^{Eq}` & `rankOneFamily ∉ NP^{Eq}`):**
`rankOneFamily` separates constant-cost randomized communication (`coRP₀^{cc} ⊆ BPP₀^{cc}`) from
polylogarithmic nondeterministic Equality-oracle communication (`NP^{Eq}`). -/
theorem thm12_bpp0_not_subset_npeq :
    InCoRP0cc rankOneFamily ∧ InBPP0cc rankOneFamily ∧ ¬ InNPEqcc rankOneFamily ∧
    ∃ F : CommFamily, InBPP0cc F ∧ ¬ InNPEqcc F := by
  have hnot : ¬ InNPEqcc rankOneFamily := by
    rintro ⟨cost, ⟨C, k, hpoly⟩, hnd⟩
    obtain ⟨n, hn70, hn_le⟩ := exists_two_pow_gt_npeq_rhs C k
    have hlb := thm12_ndeq_rankOne_linear_lb hn70 (hnd n)
    have hc : cost n ≤ C * (Nat.log 2 (n * n + 2) + 1) ^ k := hpoly n
    have hpow := Nat.mul_le_mul_right (2 * (n * n) + 2)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_left 3 hc))
    omega
  exact ⟨rankOneFamily_in_coRP0cc, rankOneFamily_in_BPP0cc, hnot,
    rankOneFamily, rankOneFamily_in_BPP0cc, hnot⟩

/-! ## Section 3: Inlined Patched `FHHH '24 Proposition 4.1`, `Remark 15`, & `Corollary 5` -/

/-- Value-returning deterministic Equality-oracle protocol tree (`DetEqValProtocol X Y α`) for
subroutines such as `BoundedDiameter` and `ThresholdDistance`. -/
inductive DetEqValProtocol (X Y α : Type) : Type 1
  | leaf (out : α) : DetEqValProtocol X Y α
  | eqNode {Z : Type} (a : X → Z) (b : Y → Z)
      (onNe onEq : DetEqValProtocol X Y α) : DetEqValProtocol X Y α

/-- Evaluate a `DetEqValProtocol` on `(x, y)`. -/
noncomputable def DetEqValProtocol.eval {X Y α : Type} :
    DetEqValProtocol X Y α → X → Y → α
  | .leaf out, _, _ => out
  | .eqNode a b onNe onEq, x, y => by
      classical
      exact if a x = b y then onEq.eval x y else onNe.eval x y

/-- Worst-case Equality-query depth of a `DetEqValProtocol`. -/
def DetEqValProtocol.depth {X Y α : Type} : DetEqValProtocol X Y α → ℕ
  | .leaf _ => 0
  | .eqNode _ _ onNe onEq => max onNe.depth onEq.depth + 1

/-- Sequential composition (`bind`) on `DetEqValProtocol`. -/
def DetEqValProtocol.bind {X Y α β : Type} :
    DetEqValProtocol X Y α → (α → DetEqValProtocol X Y β) → DetEqValProtocol X Y β
  | .leaf a, k => k a
  | .eqNode a b onNe onEq, k => .eqNode a b (onNe.bind k) (onEq.bind k)

private theorem detEqVal_bind_eval {X Y α β : Type}
    (p : DetEqValProtocol X Y α) (k : α → DetEqValProtocol X Y β) (x : X) (y : Y) :
    (p.bind k).eval x y = (k (p.eval x y)).eval x y := by
  induction p with
  | leaf a => rfl
  | eqNode a b onNe onEq ihNe ihEq =>
      dsimp only [DetEqValProtocol.bind, DetEqValProtocol.eval]
      split_ifs <;> simp [ihNe, ihEq]

/-- Convert a Boolean-valued `DetEqValProtocol` to a standard `DetEqProtocol`. -/
def DetEqValProtocol.toDetEqProtocol {X Y : Type} :
    DetEqValProtocol X Y Bool → DetEqProtocol X Y
  | .leaf b => .leaf b
  | .eqNode a b onNe onEq => .eqNode a b onNe.toDetEqProtocol onEq.toDetEqProtocol

private theorem detEqVal_toDetEqProtocol_eval {X Y : Type}
    (p : DetEqValProtocol X Y Bool) (x : X) (y : Y) :
    p.toDetEqProtocol.eval x y = p.eval x y := by
  induction p with
  | leaf b => rfl
  | eqNode a b onNe onEq ihNe ihEq =>
      dsimp only [DetEqValProtocol.toDetEqProtocol, DetEqValProtocol.eval, DetEqProtocol.eval]
      split_ifs <;> simp [ihNe, ihEq]

private theorem detEqVal_toDetEqProtocol_depth {X Y : Type} (p : DetEqValProtocol X Y Bool) :
    p.toDetEqProtocol.depth = p.depth := by
  induction p with
  | leaf _ => rfl
  | eqNode _ _ _ _ ihNe ihEq =>
      dsimp only [DetEqValProtocol.toDetEqProtocol, DetEqValProtocol.depth, DetEqProtocol.depth]
      omega

/-- Syntactic path-depth certificate: every leaf `a` reached at query depth `≥ d` has total
accumulated depth at most `cost a`. -/
def WithinCost {X Y α : Type} : ℕ → (α → ℕ) → DetEqValProtocol X Y α → Prop
  | d, cost, .leaf a => d ≤ cost a
  | d, cost, .eqNode _ _ onNe onEq =>
      WithinCost (d + 1) cost onNe ∧ WithinCost (d + 1) cost onEq

private theorem withinCost_depth_le {X Y α : Type} {M : ℕ} {cost : α → ℕ}
    (hmax : ∀ a, cost a ≤ M) :
    ∀ {d : ℕ} (p : DetEqValProtocol X Y α), WithinCost d cost p → d + p.depth ≤ M
  | _, .leaf a, hw => hw.trans (hmax a)
  | d, .eqNode _ _ onNe onEq, ⟨hne, heq⟩ => by
      have h1 := withinCost_depth_le hmax onNe hne
      have h2 := withinCost_depth_le hmax onEq heq
      dsimp only [DetEqValProtocol.depth]
      omega

private theorem withinCost_mono {X Y α : Type} {c₁ c₂ : α → ℕ}
    (hle : ∀ a, c₁ a ≤ c₂ a) :
    ∀ {d : ℕ} {p : DetEqValProtocol X Y α}, WithinCost d c₁ p → WithinCost d c₂ p
  | _, .leaf a, hw => hw.trans (hle a)
  | _, .eqNode _ _ _ _, ⟨h1, h2⟩ => ⟨withinCost_mono hle h1, withinCost_mono hle h2⟩

private theorem withinCost_shift {X Y α : Type} (s : ℕ) {cost : α → ℕ} :
    ∀ {d : ℕ} {p : DetEqValProtocol X Y α},
      WithinCost d cost p → WithinCost (d + s) (fun a => s + cost a) p
  | _, .leaf a, hw => by dsimp only [WithinCost] at hw ⊢; omega
  | d, .eqNode _ _ onNe onEq, ⟨h1, h2⟩ => by
      have s1 := withinCost_shift s h1
      have s2 := withinCost_shift s h2
      dsimp only [WithinCost]
      rw [show d + s + 1 = d + 1 + s by omega]
      exact ⟨s1, s2⟩

private theorem withinCost_bind {X Y α β : Type} {cost : α → ℕ} {cost' : β → ℕ}
    {k : α → DetEqValProtocol X Y β}
    (hk : ∀ a, WithinCost (cost a) cost' (k a)) :
    ∀ {d : ℕ} {p : DetEqValProtocol X Y α}, WithinCost d cost p → WithinCost d cost' (p.bind k)
  | d, .leaf a, hw => by
      have hstep : ∀ (p' : DetEqValProtocol X Y β) {d₁ d₂ : ℕ},
          d₁ ≤ d₂ → WithinCost d₂ cost' p' → WithinCost d₁ cost' p' := by
        intro p'
        induction p' with
        | leaf b => intro d₁ d₂ hle h2; exact le_trans hle h2
        | eqNode _ _ _ _ ih1 ih2 =>
            intro d₁ d₂ hle ⟨ha, hb⟩
            exact ⟨ih1 (by omega) ha, ih2 (by omega) hb⟩
      exact hstep (k a) hw (hk a)
  | _, .eqNode _ _ _ _, ⟨h1, h2⟩ => ⟨withinCost_bind hk h1, withinCost_bind hk h2⟩

/-- Deterministic `k`-Hamming-Distance oracle protocol tree (`DetHDkProtocol k X Y`): each internal
node queries `decide (hammingDist (a x) (b y) ≤ k)` for arbitrary witness dimension `d : ℕ`. -/
inductive DetHDkProtocol (k : ℕ) (X Y : Type) : Type 1
  | leaf (out : Bool) : DetHDkProtocol k X Y
  | hdkNode {d : ℕ} (a : X → Fin d → Bool) (b : Y → Fin d → Bool)
      (onGt onLe : DetHDkProtocol k X Y) : DetHDkProtocol k X Y

/-- Finite Hamming distance between two bitvectors of length `d`. -/
def hammingDistFin {d : ℕ} (u v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => u i ≠ v i).card

/-- Evaluate a `DetHDkProtocol k` on `(x, y)`. -/
noncomputable def DetHDkProtocol.eval {k : ℕ} {X Y : Type} :
    DetHDkProtocol k X Y → X → Y → Bool
  | .leaf out, _, _ => out
  | .hdkNode a b onGt onLe, x, y =>
      if hammingDistFin (a x) (b y) ≤ k then onLe.eval x y else onGt.eval x y

/-- Query depth of a `DetHDkProtocol`. -/
def DetHDkProtocol.depth {k : ℕ} {X Y : Type} : DetHDkProtocol k X Y → ℕ
  | .leaf _ => 0
  | .hdkNode _ _ onGt onLe => max onGt.depth onLe.depth + 1

/-- Deterministic `k`-Hamming-Distance oracle complexity bound `D^{HD_k}(f) ≤ q`. -/
def HasHDkCost {X Y : Type} (k : ℕ) (f : X → Y → Bool) (q : ℕ) : Prop :=
  ∃ π : DetHDkProtocol k X Y, π.depth ≤ q ∧ ∀ x y, π.eval x y = f x y

/-- Efficient deterministic `k`-Hamming-Distance oracle communication class `P^{HD_k}`. -/
def InPHDkcc (k : ℕ) (F : CommFamily) : Prop :=
  ∃ cost : ℕ → ℕ, PolylogCost F.inputBits cost ∧ ∀ n : ℕ, HasHDkCost k (F.fn n) (cost n)

/-- **`FHHH '24 Lemma 4.3` (`[FHHH24-E3]` Partition Lemma with `N ≥ 2` & `2 · ⌈log₂ N⌉ + 1`):**
every finite set `Z ⊆ {0, 1}^d` of cardinality `N ≥ 2` admits a bipartition `A : Fin d → Bool`
such that matching on either side forces Hamming distance on the complementary side to be at most
`2 · ⌈log₂ N⌉ + 1`. -/
theorem fhhh24_lemma4_3_partition {d : ℕ} (Z : Finset (Fin d → Bool)) (hN2 : 2 ≤ Z.card) :
    let L := 2 * Nat.clog 2 Z.card + 1
    ∃ A : Fin d → Bool, ∀ u ∈ Z, ∀ v ∈ Z,
      ((∀ i, A i = true → u i = v i) →
        (Finset.univ.filter fun i => A i = false ∧ u i ≠ v i).card ≤ L) ∧
      ((∀ i, A i = false → u i = v i) →
        (Finset.univ.filter fun i => A i = true ∧ u i ≠ v i).card ≤ L) := by
  classical
  intro L
  by_cases hd : d ≤ L
  · refine ⟨fun _ => true, fun u _ v _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · exact (Finset.card_le_univ _).trans (by simp [hd])
    · exact (Finset.card_le_univ _).trans (by simp [hd])
  have hLd : L + 1 ≤ d := by omega
  let FarPairs := (Z ×ˢ Z).filter fun p => L + 1 ≤ hammingDistFin p.1 p.2
  let badSide (A : Fin d → Bool) (u v : Fin d → Bool) : Prop :=
    (∀ i, A i = true → u i = v i) ∨ (∀ i, A i = false → u i = v i)
  have hcard_for_pair : ∀ p ∈ FarPairs,
      (Finset.univ.filter fun A : Fin d → Bool => badSide A p.1 p.2).card ≤
        2 * 2 ^ (d - (L + 1)) := by
    intro ⟨u, v⟩ hp
    have hfar := (Finset.mem_filter.mp hp).2
    let diff : Finset (Fin d) := Finset.univ.filter fun i => u i ≠ v i
    have hdiff_ge : L + 1 ≤ diff.card := hfar
    have hdiff_le : diff.card ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    let C1 := Finset.univ.filter fun A : Fin d → Bool => ∀ i, A i = true → u i = v i
    let C2 := Finset.univ.filter fun A : Fin d → Bool => ∀ i, A i = false → u i = v i
    have hsub : (Finset.univ.filter fun A : Fin d → Bool => badSide A u v) ⊆ C1 ∪ C2 := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    let R : Type := {i : Fin d // i ∉ diff}
    have hR : Fintype.card R = d - diff.card := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter fun i : Fin d => i ∉ diff) = Finset.univ \ diff := by
        ext i; simp
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ diff),
        Finset.card_univ, Fintype.card_fin]
    have hSide : ∀ b : Bool,
        (Finset.univ.filter fun A : Fin d → Bool => ∀ i, A i = b → u i = v i).card ≤
          2 ^ (d - (L + 1)) := by
      intro b
      let Cb := Finset.univ.filter fun A : Fin d → Bool => ∀ i, A i = b → u i = v i
      have hinj : Set.InjOn (fun (A : Fin d → Bool) (r : R) => A r.1) Cb := by
        intro A₁ h1 A₂ h2 heq
        have ha1 := (Finset.mem_filter.mp h1).2
        have ha2 := (Finset.mem_filter.mp h2).2
        funext i
        by_cases hid : i ∈ diff
        · have huv : u i ≠ v i := (Finset.mem_filter.mp hid).2
          have hA1 : A₁ i = !b := by
            cases hbv : A₁ i <;> cases b <;> simp at * <;>
              first | rfl | exact absurd (ha1 i hbv) huv
          have hA2 : A₂ i = !b := by
            cases hbv : A₂ i <;> cases b <;> simp at * <;>
              first | rfl | exact absurd (ha2 i hbv) huv
          exact hA1.trans hA2.symm
        · exact congrFun heq ⟨i, hid⟩
      have hle := Finset.card_le_card_of_injOn (fun (A : Fin d → Bool) (r : R) => A r.1)
        (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hR] at hle
      exact hle.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdiff_ge d))
    have hC1 : C1.card ≤ 2 ^ (d - (L + 1)) := hSide true
    have hC2 : C2.card ≤ 2 ^ (d - (L + 1)) := hSide false
    calc (Finset.univ.filter fun A : Fin d → Bool => badSide A u v).card
        ≤ (C1 ∪ C2).card := Finset.card_le_card hsub
      _ ≤ C1.card + C2.card := Finset.card_union_le _ _
      _ ≤ 2 ^ (d - (L + 1)) + 2 ^ (d - (L + 1)) := add_le_add hC1 hC2
      _ = 2 * 2 ^ (d - (L + 1)) := by ring
  have hBad_A_lt : (Finset.univ.filter fun A : Fin d → Bool =>
      ∃ p ∈ FarPairs, badSide A p.1 p.2).card < 2 ^ d := by
    let Pairs := (Finset.univ : Finset (Fin d → Bool)) ×ˢ FarPairs |>.filter fun x =>
      badSide x.1 x.2.1 x.2.2
    have hA_le_Pairs : (Finset.univ.filter fun A : Fin d → Bool =>
        ∃ p ∈ FarPairs, badSide A p.1 p.2).card ≤ Pairs.card := by
      refine Finset.card_le_card_of_injOn
        (fun A => if h : ∃ p ∈ FarPairs, badSide A p.1 p.2 then (A, h.choose)
          else (A, (fun _ => false, fun _ => false)))
        ?_ ?_
      · intro A hA
        have hex := (Finset.mem_filter.mp hA).2
        simp only [hex, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hex.choose_spec.1⟩,
          hex.choose_spec.2⟩
      · intro A₁ h1 A₂ h2 heq
        have hex1 := (Finset.mem_filter.mp h1).2
        have hex2 := (Finset.mem_filter.mp h2).2
        simp only [hex1, hex2, ↓reduceDIte] at heq
        exact (Prod.mk.inj heq).1
    have hPairs_eq : Pairs.card =
        ∑ p ∈ FarPairs, (Finset.univ.filter fun A : Fin d → Bool => badSide A p.1 p.2).card := by
      let swap : (Fin d → Bool) × ((Fin d → Bool) × (Fin d → Bool)) ≃
          ((Fin d → Bool) × (Fin d → Bool)) × (Fin d → Bool) := Equiv.prodComm _ _
      have heq_set : Pairs.card = (FarPairs.biUnion fun p =>
          (Finset.univ.filter fun A : Fin d → Bool => badSide A p.1 p.2).map
            ⟨fun A => (A, p), fun _ _ h => (Prod.mk.inj h).1⟩).card := by
        congr 1
        ext ⟨A, p⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨hp, hbad⟩
          exact ⟨p, hp, A, hbad, rfl⟩
        · rintro ⟨p', hp', A', hbad, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨hp', hbad⟩
      rw [heq_set, Finset.card_biUnion]
      · simp [Finset.card_map]
      · intro p₁ _ p₂ _ hne s hs1 hs2 x hx
        rcases Finset.mem_map.mp (hs1 hx) with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp (hs2 hx) with ⟨_, _, hpair⟩
        exact absurd (Prod.mk.inj hpair).2.symm hne
    have hFar_le : FarPairs.card ≤ Z.card * (Z.card - 1) := by
      have hdiag : FarPairs ⊆ Z ×ˢ Z \ (Z.image fun z => (z, z)) := by
        intro ⟨u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hzz, hfar⟩
        refine Finset.mem_sdiff.mpr ⟨hzz, ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
        rcases Prod.mk.inj hz with ⟨rfl, rfl⟩
        have hz0 : hammingDistFin z z = 0 := by simp [hammingDistFin]
        dsimp only at hfar; rw [hz0] at hfar; omega
      have himg : (Z.image fun z => (z, z)).card = Z.card :=
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
      have hle := Finset.card_le_card hdiag
      rw [Finset.card_sdiff_of_subset, Finset.card_product, himg] at hle
      · have hsq : Z.card * Z.card - Z.card = Z.card * (Z.card - 1) := by
          cases hc : Z.card with
          | zero => simp
          | succ m => rw [Nat.succ_sub_one, Nat.mul_succ]; omega
        omega
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        exact Finset.mem_product.mpr ⟨hz, hz⟩
    have hcard_lt_2d : Z.card * (Z.card - 1) * (2 * 2 ^ (d - (L + 1))) < 2 ^ d := by
      have hZ_le : Z.card ≤ 2 ^ Nat.clog 2 Z.card := Nat.le_pow_clog (by decide) Z.card
      have hZ2 : Z.card * (Z.card - 1) < 2 ^ (2 * Nat.clog 2 Z.card) := by
        have hpos : 0 < Z.card := by omega
        have h1 : Z.card * (Z.card - 1) < Z.card * Z.card :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpos (by decide)) hpos
        have h2 : Z.card * Z.card ≤ 2 ^ (2 * Nat.clog 2 Z.card) := by
          calc Z.card * Z.card ≤ 2 ^ Nat.clog 2 Z.card * 2 ^ Nat.clog 2 Z.card :=
                Nat.mul_le_mul hZ_le hZ_le
            _ = 2 ^ (2 * Nat.clog 2 Z.card) := by rw [← pow_add, Nat.two_mul]
        exact lt_of_lt_of_le h1 h2
      have hpow_d : 2 ^ (2 * Nat.clog 2 Z.card) * (2 * 2 ^ (d - (L + 1))) = 2 ^ (d - 1) := by
        have h1 : 2 * 2 ^ (d - (L + 1)) = 2 ^ (d - (L + 1) + 1) := by rw [pow_succ, Nat.mul_comm]
        rw [h1, ← pow_add]
        congr 1
        dsimp only [L] at hLd ⊢
        omega
      have hd_pos : 1 ≤ d := by omega
      have hlt_d : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
      calc Z.card * (Z.card - 1) * (2 * 2 ^ (d - (L + 1)))
          < 2 ^ (2 * Nat.clog 2 Z.card) * (2 * 2 ^ (d - (L + 1))) :=
            Nat.mul_lt_mul_of_pos_right hZ2 (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
        _ = 2 ^ (d - 1) := hpow_d
        _ < 2 ^ d := hlt_d
    calc (Finset.univ.filter fun A : Fin d → Bool => ∃ p ∈ FarPairs, badSide A p.1 p.2).card
        ≤ Pairs.card := hA_le_Pairs
      _ = ∑ p ∈ FarPairs, (Finset.univ.filter fun A : Fin d → Bool => badSide A p.1 p.2).card :=
          hPairs_eq
      _ ≤ ∑ _p ∈ FarPairs, 2 * 2 ^ (d - (L + 1)) := Finset.sum_le_sum hcard_for_pair
      _ = FarPairs.card * (2 * 2 ^ (d - (L + 1))) := by simp
      _ ≤ Z.card * (Z.card - 1) * (2 * 2 ^ (d - (L + 1))) := Nat.mul_le_mul_right _ hFar_le
      _ < 2 ^ d := hcard_lt_2d
  have hex_good : ∃ A : Fin d → Bool, ¬ (∃ p ∈ FarPairs, badSide A p.1 p.2) := by
    by_contra hnone
    push Not at hnone
    have hall : (Finset.univ.filter fun A : Fin d → Bool =>
        ∃ p ∈ FarPairs, badSide A p.1 p.2) = Finset.univ := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hnone A
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hBad_A_lt
    exact Nat.lt_irrefl (2 ^ d) hBad_A_lt
  obtain ⟨A, hA⟩ := hex_good
  refine ⟨A, fun u hu v hv => ?_⟩
  have hle_L : ∀ h : badSide A u v, hammingDistFin u v ≤ L := by
    intro hbad
    by_contra hgt
    exact hA ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, by dsimp only; omega⟩, hbad⟩
  constructor
  · intro hA_eq
    have h1 := hle_L (Or.inl hA_eq)
    exact (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩).trans h1
  · intro hB_eq
    have h2 := hle_L (Or.inr hB_eq)
    exact (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩).trans h2

/-- Binary MSB-first representation of a natural number `v` of bit-length `len`. -/
def bitsMSB : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => bitsMSB n (v / 2) ++ [decide (v % 2 = 1)]

private theorem bitsMSB_length : ∀ len v : ℕ, (bitsMSB len v).length = len
  | 0, _ => rfl
  | n + 1, v => by simp [bitsMSB, bitsMSB_length n (v / 2)]

/-- Strict lexicographical comparison of equal-length Boolean lists. -/
def lexLT : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLT as bs else (!a && b)

private theorem lexLT_append {xs₁ xs₂ ys₁ ys₂ : List Bool} (hlen : xs₁.length = ys₁.length) :
    lexLT (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
      if xs₁ == ys₁ then lexLT xs₂ ys₂ else lexLT xs₁ ys₁ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
      cases ys₁ with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases ys₁ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons] at hlen
          simp only [List.cons_append, lexLT]
          have hcons : ∀ (x y : Bool) (xs ys : List Bool),
              ((x :: xs) == (y :: ys)) = ((x == y) && (xs == ys)) := fun _ _ _ _ => rfl
          rw [hcons a b as bs]
          by_cases hab : (a == b) = true
          · simp only [hab, Bool.true_and, ↓reduceIte]
            exact ih (by omega)
          · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
            simp [habf]

private theorem lexLT_replicate_prefix (p : ℕ) (xs ys : List Bool) :
    lexLT (List.replicate p false ++ xs) (List.replicate p false ++ ys) = lexLT xs ys := by
  rw [lexLT_append (by simp)]
  simp

private theorem bitsMSB_inj : ∀ len x y : ℕ, x < 2 ^ len → y < 2 ^ len →
    bitsMSB len x = bitsMSB len y → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | n + 1, x, y, hx, hy, heq => by
      dsimp only [bitsMSB] at heq
      have heq_len : (bitsMSB n (x / 2)).length = (bitsMSB n (y / 2)).length := by
        simp [bitsMSB_length]
      have hsplit := List.append_inj heq heq_len
      have hdiv : x / 2 = y / 2 :=
        bitsMSB_inj n (x / 2) (y / 2) (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ] at hx; omega)
          (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ] at hy; omega) hsplit.1
      have hmod : decide (x % 2 = 1) = decide (y % 2 = 1) := by
        simpa using hsplit.2
      have hm : x % 2 = y % 2 := by
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with h0 | h0 <;> rcases hy2 with j0 | j0 <;> simp [h0, j0] at hmod ⊢
      have := Nat.div_add_mod x 2
      have := Nat.div_add_mod y 2
      omega

private theorem lexLT_bitsMSB : ∀ len x y : ℕ, x < 2 ^ len → y < 2 ^ len →
    lexLT (bitsMSB len x) (bitsMSB len y) = decide (x < y)
  | 0, x, y, hx, hy => by simp at hx hy; subst hx hy; decide
  | n + 1, x, y, hx, hy => by
      dsimp only [bitsMSB]
      rw [lexLT_append (by simp [bitsMSB_length])]
      have hx2 : x / 2 < 2 ^ n := by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ] at hx; omega
      have hy2 : y / 2 < 2 ^ n := by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ] at hy; omega
      have ih := lexLT_bitsMSB n (x / 2) (y / 2) hx2 hy2
      have := Nat.div_add_mod x 2
      have := Nat.div_add_mod y 2
      have : x % 2 < 2 := Nat.mod_lt _ (by decide)
      have : y % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hdiv : x / 2 = y / 2
      · have hbe : (bitsMSB n (x / 2) == bitsMSB n (y / 2)) = true := by simp [hdiv]
        simp only [hbe, ↓reduceIte, lexLT]
        rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx0 <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy0
        · simp [hx0, hy0, decide_eq_false (by omega : ¬ x < y)]
        · simp [hx0, hy0, decide_eq_true (by omega : x < y)]
        · simp [hx0, hy0, decide_eq_false (by omega : ¬ x < y)]
        · simp [hx0, hy0, decide_eq_false (by omega : ¬ x < y)]
      · have hne : bitsMSB n (x / 2) ≠ bitsMSB n (y / 2) := fun h => hdiv (bitsMSB_inj n _ _ hx2 hy2 h)
        have hbf : (bitsMSB n (x / 2) == bitsMSB n (y / 2)) = false := by simp [hne]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        omega

/-- Binary-search `GT` (`lexLT`) `DetEqValProtocol` on `2^w`-length bitlists (`Proposition 4.4`). -/
private def gtListProtocol {X Y : Type} :
    ℕ → (X → List Bool) → (Y → List Bool) → DetEqValProtocol X Y Bool
  | 0, fA, fB =>
      .eqNode fA (fun _ => [false]) (.leaf false)
        (.eqNode (fun _ => [true]) fB (.leaf false) (.leaf true))
  | w + 1, fA, fB =>
      .eqNode (fun x => (fA x).take (2 ^ w)) (fun y => (fB y).take (2 ^ w))
        (gtListProtocol w (fun x => (fA x).take (2 ^ w)) (fun y => (fB y).take (2 ^ w)))
        (gtListProtocol w (fun x => (fA x).drop (2 ^ w)) (fun y => (fB y).drop (2 ^ w)))

private theorem gtListProtocol_depth_le {X Y : Type} :
    ∀ (w : ℕ) (fA : X → List Bool) (fB : Y → List Bool),
      (gtListProtocol w fA fB).depth ≤ w + 2
  | 0, _, _ => by simp [gtListProtocol, DetEqValProtocol.depth]
  | w + 1, fA, fB => by
      have ih1 := gtListProtocol_depth_le w (fun x => (fA x).take (2 ^ w)) (fun y => (fB y).take (2 ^ w))
      have ih2 := gtListProtocol_depth_le w (fun x => (fA x).drop (2 ^ w)) (fun y => (fB y).drop (2 ^ w))
      dsimp only [gtListProtocol, DetEqValProtocol.depth]
      omega

private theorem gtListProtocol_eval {X Y : Type} :
    ∀ (w : ℕ) (fA : X → List Bool) (fB : Y → List Bool) (x : X) (y : Y),
      (fA x).length = 2 ^ w → (fB y).length = 2 ^ w →
      (gtListProtocol w fA fB).eval x y = lexLT (fA x) (fB y)
  | 0, fA, fB, x, y, hx, hy => by
      dsimp only [gtListProtocol, DetEqValProtocol.eval]
      simp only [Nat.pow_zero] at hx hy
      rcases List.length_eq_one_iff.mp hx with ⟨a, ha⟩
      rcases List.length_eq_one_iff.mp hy with ⟨b, hb⟩
      rw [ha, hb]
      cases a <;> cases b <;> simp [lexLT]
  | w + 1, fA, fB, x, y, hx, hy => by
      dsimp only [gtListProtocol, DetEqValProtocol.eval]
      have hx_len : ((fA x).take (2 ^ w)).length = 2 ^ w := by
        rw [List.length_take, hx, min_eq_left (Nat.pow_le_pow_right (by decide) (by omega))]
      have hy_len : ((fB y).take (2 ^ w)).length = 2 ^ w := by
        rw [List.length_take, hy, min_eq_left (Nat.pow_le_pow_right (by decide) (by omega))]
      have hxd_len : ((fA x).drop (2 ^ w)).length = 2 ^ w := by
        rw [List.length_drop, hx, pow_succ]; omega
      have hyd_len : ((fB y).drop (2 ^ w)).length = 2 ^ w := by
        rw [List.length_drop, hy, pow_succ]; omega
      have ih_t := gtListProtocol_eval w (fun x => (fA x).take (2 ^ w))
        (fun y => (fB y).take (2 ^ w)) x y hx_len hy_len
      have ih_d := gtListProtocol_eval w (fun x => (fA x).drop (2 ^ w))
        (fun y => (fB y).drop (2 ^ w)) x y hxd_len hyd_len
      have hfx : fA x = (fA x).take (2 ^ w) ++ (fA x).drop (2 ^ w) := (List.take_append_drop _ _).symm
      have hfy : fB y = (fB y).take (2 ^ w) ++ (fB y).drop (2 ^ w) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hfx, hfy, lexLT_append (hx_len.trans hy_len.symm)]
      by_cases hteq : (fA x).take (2 ^ w) = (fB y).take (2 ^ w)
      · simp only [hteq, ↓reduceIte, beq_self_eq_true, ih_d]
      · simp only [hteq, ↓reduceIte, ih_t]
        have hbf : ((fA x).take (2 ^ w) == (fB y).take (2 ^ w)) = false := by simp [hteq]
        simp [hbf]

/-- **`FHHH '24 Proposition 4.4` (`D^{Eq}(GT_M) ≤ ⌈log₂(⌈log₂ M⌉)⌉ + 2`):**
deterministic Equality-oracle protocol comparing `a x < b y` for `a x, b y < M`. -/
theorem fhhh24_prop4_4_gt_protocol {X Y : Type} {M : ℕ}
    (a : X → Fin M) (b : Y → Fin M) :
    ∃ π : DetEqProtocol X Y,
      π.depth ≤ Nat.clog 2 (Nat.clog 2 M) + 2 ∧
      ∀ x y, π.eval x y = decide ((a x).val < (b y).val) := by
  let bLen := Nat.clog 2 M
  let w := Nat.clog 2 bLen
  have hbw : bLen ≤ 2 ^ w := Nat.le_pow_clog (by decide) bLen
  let encA : X → List Bool := fun x => List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen (a x).val
  let encB : Y → List Bool := fun y => List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen (b y).val
  let P := gtListProtocol w encA encB
  refine ⟨P.toDetEqProtocol, ?_, ?_⟩
  · rw [detEqVal_toDetEqProtocol_depth]
    exact gtListProtocol_depth_le w encA encB
  · intro x y
    rw [detEqVal_toDetEqProtocol_eval]
    have hx_len : (encA x).length = 2 ^ w := by
      simp [encA, bitsMSB_length]; omega
    have hy_len : (encB y).length = 2 ^ w := by
      simp [encB, bitsMSB_length]; omega
    rw [gtListProtocol_eval w encA encB x y hx_len hy_len, lexLT_replicate_prefix]
    exact lexLT_bitsMSB bLen (a x).val (b y).val
      (lt_of_lt_of_le (a x).isLt (Nat.le_pow_clog (by decide) M))
      (lt_of_lt_of_le (b y).isLt (Nat.le_pow_clog (by decide) M))

/-- Canonical padded bitlist encoding of a coordinate index `i : Fin M` for `Prop 4.4`. -/
private def idxToBits (M : ℕ) (i : Fin M) : List Bool :=
  let bLen := Nat.clog 2 M
  let w := Nat.clog 2 bLen
  List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen i.val

/-- Sorted symmetric-difference cardinality on strictly sorted `Fin M` lists. -/
private def symDiffCard {M : ℕ} (S T : List (Fin M)) : ℕ :=
  (S.filter fun a => !(T.contains a)).length + (T.filter fun b => !(S.contains b)).length

private theorem pairwise_lt_take {M : ℕ} {L : List (Fin M)} (k : ℕ)
    (hL : L.Pairwise (· < ·)) : (L.take k).Pairwise (· < ·) := by
  exact hL.sublist (List.take_sublist k L)

private theorem pairwise_lt_drop {M : ℕ} {L : List (Fin M)} (k : ℕ)
    (hL : L.Pairwise (· < ·)) : (L.drop k).Pairwise (· < ·) := by
  exact hL.sublist (List.drop_sublist k L)

private theorem pairwise_lt_filter {M : ℕ} {L : List (Fin M)} (p : Fin M → Bool)
    (hL : L.Pairwise (· < ·)) : (L.filter p).Pairwise (· < ·) :=
  hL.sublist (List.filter_sublist)

private theorem withinCost_of_depth {X Y α : Type} {M : ℕ} {cost : α → ℕ}
    (hmin : ∀ a, M ≤ cost a) :
    ∀ (p : DetEqValProtocol X Y α) (d : ℕ), d + p.depth ≤ M → WithinCost d cost p
  | .leaf a, d, h => h.trans (hmin a)
  | .eqNode _ _ onNe onEq, d, h => by
      dsimp only [DetEqValProtocol.depth] at h
      exact ⟨withinCost_of_depth hmin onNe (d + 1) (by omega),
        withinCost_of_depth hmin onEq (d + 1) (by omega)⟩

/-- Smallest index `m` in `S Δ T` tagged with `true` if `m ∈ S \ T` (`false` if `m ∈ T \ S`),
or `none` if `S = T` (assuming `S, T : List (Fin M)` are strictly increasing). -/
private def firstDiffElem {M : ℕ} : List (Fin M) → List (Fin M) → Option (Fin M × Bool)
  | [], [] => none
  | [], b :: _ => some (b, false)
  | a :: _, [] => some (a, true)
  | a :: as, b :: bs =>
      if a = b then firstDiffElem as bs
      else if a < b then some (a, true) else some (b, false)

private theorem firstDiffElem_eq_none_iff {M : ℕ} :
    ∀ S T : List (Fin M), firstDiffElem S T = none ↔ S = T
  | [], [] => by simp [firstDiffElem]
  | [], _ :: _ => by simp [firstDiffElem]
  | _ :: _, [] => by simp [firstDiffElem]
  | a :: as, b :: bs => by
      dsimp only [firstDiffElem]
      split_ifs with hab hlt
      · subst hab; simp [firstDiffElem_eq_none_iff as bs]
      · simp [hab]
      · simp [hab]

private theorem firstDiffElem_split_eq {M : ℕ} :
    ∀ (K : ℕ) (S T : List (Fin M)),
      S.take K = T.take K → firstDiffElem S T = firstDiffElem (S.drop K) (T.drop K)
  | 0, _, _, _ => rfl
  | K + 1, [], [], _ => rfl
  | K + 1, [], _ :: _, h => by simp at h
  | K + 1, _ :: _, [], h => by simp at h
  | K + 1, a :: as, b :: bs, h => by
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons.injEq] at h ⊢
      dsimp only [firstDiffElem]
      simp only [h.1, ↓reduceIte]
      exact firstDiffElem_split_eq K as bs h.2

private theorem firstDiffElem_split_ne {M : ℕ} :
    ∀ (K : ℕ) (S T : List (Fin M)),
      S.take K ≠ T.take K → firstDiffElem S T = firstDiffElem (S.take K) (T.take K)
  | 0, _, _, h => False.elim (h rfl)
  | K + 1, [], [], h => False.elim (h rfl)
  | K + 1, [], _ :: _, _ => rfl
  | K + 1, _ :: _, [], _ => rfl
  | K + 1, a :: as, b :: bs, h => by
      simp only [List.take_succ_cons]
      dsimp only [firstDiffElem]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        apply firstDiffElem_split_ne K as bs
        intro heq
        apply h
        simp [List.take_succ_cons, hab, heq]
      · simp [hab]

private theorem firstDiffElem_mem_spec {M : ℕ} :
    ∀ (S T : List (Fin M)), S.Pairwise (· < ·) → T.Pairwise (· < ·) →
      ∀ p, firstDiffElem S T = some p →
        if p.2 then p.1 ∈ S ∧ p.1 ∉ T
        else p.1 ∈ T ∧ p.1 ∉ S
  | [], [], _, _, _, h => by cases h
  | [], b :: _, _, _, _, h => by dsimp only [firstDiffElem] at h; cases h; simp
  | a :: _, [], _, _, _, h => by dsimp only [firstDiffElem] at h; cases h; simp
  | a :: as, b :: bs, hS, hT, p, h => by
      dsimp only [firstDiffElem] at h
      have hsa := (List.pairwise_cons.mp hS).1
      have htb := (List.pairwise_cons.mp hT).1
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte] at h
        have ih := firstDiffElem_mem_spec as bs (List.pairwise_cons.mp hS).2
          (List.pairwise_cons.mp hT).2 p h
        cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        · refine ⟨List.mem_cons_of_mem _ ih.1, ?_⟩
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmas
          · exact absurd (htb p.1 ih.1) (by subst hab; exact lt_irrefl _)
          · exact ih.2 hmas
        · refine ⟨List.mem_cons_of_mem _ ih.1, ?_⟩
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmbs
          · exact absurd (hsa p.1 ih.1) (by subst hab; exact lt_irrefl _)
          · exact ih.2 hmbs
      · simp only [hab, ↓reduceIte] at h
        split_ifs at h with hlt
        · cases h
          refine ⟨List.mem_cons_self, ?_⟩
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmbs
          · exact hab rfl
          · exact ne_of_lt (lt_trans hlt (htb a hmbs)) rfl
        · cases h
          have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
          refine ⟨List.mem_cons_self, ?_⟩
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmas
          · exact hab rfl
          · exact ne_of_lt (lt_trans hba (hsa b hmas)) rfl

private theorem pairwise_lt_erase {M : ℕ} {L : List (Fin M)} (x : Fin M)
    (hL : L.Pairwise (· < ·)) : (L.erase x).Pairwise (· < ·) :=
  hL.sublist List.erase_sublist

private theorem length_filter_erase_mem {M : ℕ} {L : List (Fin M)} (hnd : L.Nodup)
    (p : Fin M → Bool) (x : Fin M) (hx : x ∈ L) (hpx : p x = true) :
    (L.filter p).length = ((L.erase x).filter p).length + 1 := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
      rcases List.mem_cons.mp hx with rfl | hxas
      · simp [List.erase_cons_head, hpx]
      · have hne : a ≠ x := fun h => ha (h ▸ hxas)
        rw [List.erase_cons_tail (by simp [hne])]
        by_cases hpa : p a = true
        · simp [hpa, ih has hxas]
        · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
          simp [hpf, ih has hxas]

private theorem contains_erase_of_nodup {M : ℕ} {L : List (Fin M)} (hnd : L.Nodup)
    (x y : Fin M) : (L.erase x).contains y = (L.contains y && !(y == x)) := by
  by_cases hxy : y = x
  · subst hxy
    have hn : y ∉ L.erase y := hnd.not_mem_erase
    simp [hn]
  · have hb : (y == x) = false := by simp [hxy]
    have hmem : y ∈ L.erase x ↔ y ∈ L := List.mem_erase_of_ne hxy
    simp [hb, hmem]

private theorem symDiffCard_erase_left {M : ℕ} {S T : List (Fin M)}
    (hS : S.Pairwise (· < ·)) (_hT : T.Pairwise (· < ·))
    {m : Fin M} (hmS : m ∈ S) (hmT : m ∉ T) :
    symDiffCard S T = symDiffCard (S.erase m) T + 1 := by
  have hSnd : S.Nodup := hS.imp Fin.ne_of_lt
  have hL1 : (S.filter fun a => !(T.contains a)).length =
      ((S.erase m).filter fun a => !(T.contains a)).length + 1 := by
    refine length_filter_erase_mem hSnd _ m hmS ?_
    simp [hmT]
  have hL2 : (T.filter fun b => !((S.erase m).contains b)) =
      T.filter fun b => !(S.contains b) := by
    refine List.filter_congr fun b hb => ?_
    have hne : b ≠ m := fun h => hmT (h ▸ hb)
    have hbne : (b == m) = false := by simp [hne]
    rw [contains_erase_of_nodup hSnd m b, hbne]
    simp
  dsimp only [symDiffCard]
  rw [hL1, hL2]
  omega

private theorem symDiffCard_erase_right {M : ℕ} {S T : List (Fin M)}
    (_hS : S.Pairwise (· < ·)) (hT : T.Pairwise (· < ·))
    {m : Fin M} (hmT : m ∈ T) (hmS : m ∉ S) :
    symDiffCard S T = symDiffCard S (T.erase m) + 1 := by
  have hTnd : T.Nodup := hT.imp Fin.ne_of_lt
  have hL2 : (T.filter fun b => !(S.contains b)).length =
      ((T.erase m).filter fun b => !(S.contains b)).length + 1 := by
    refine length_filter_erase_mem hTnd _ m hmT ?_
    simp [hmS]
  have hL1 : (S.filter fun a => !((T.erase m).contains a)) =
      S.filter fun a => !(T.contains a) := by
    refine List.filter_congr fun a ha => ?_
    have hne : a ≠ m := fun h => hmS (h ▸ ha)
    have hbne : (a == m) = false := by simp [hne]
    rw [contains_erase_of_nodup hTnd m a, hbne]
    simp
  dsimp only [symDiffCard]
  rw [hL1, hL2]
  omega

private theorem symDiffCard_eq_zero_iff {M : ℕ} {S T : List (Fin M)}
    (hS : S.Pairwise (· < ·)) (hT : T.Pairwise (· < ·)) :
    symDiffCard S T = 0 ↔ S = T := by
  constructor
  · intro h0
    by_contra hne
    have hnd := (firstDiffElem_eq_none_iff S T).not.mpr hne
    cases hfd : firstDiffElem S T with
    | none => exact hnd hfd
    | some p =>
        have hs := firstDiffElem_mem_spec S T hS hT p hfd
        cases hp : p.2 <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hs
        · rw [symDiffCard_erase_right hS hT hs.1 hs.2] at h0; omega
        · rw [symDiffCard_erase_left hS hT hs.1 hs.2] at h0; omega
  · intro h
    subst h
    dsimp only [symDiffCard]
    have hnil : S.filter (fun a => !(S.contains a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp [ha]
    rw [hnil, List.length_nil]

private def gtListFin {X Y : Type} (K_dom : ℕ)
    (a : X → Fin K_dom) (b : Y → Fin K_dom) : DetEqValProtocol X Y Bool :=
  let bLen := Nat.clog 2 K_dom
  let w := Nat.clog 2 bLen
  let encA : X → List Bool := fun x => List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen (a x).val
  let encB : Y → List Bool := fun y => List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen (b y).val
  gtListProtocol w encA encB

private theorem gtListFin_depth_le {X Y : Type} (K_dom : ℕ)
    (a : X → Fin K_dom) (b : Y → Fin K_dom) :
    (gtListFin K_dom a b).depth ≤ Nat.clog 2 (Nat.clog 2 K_dom) + 2 :=
  gtListProtocol_depth_le _ _ _

private theorem gtListFin_eval {X Y : Type} (K_dom : ℕ)
    (a : X → Fin K_dom) (b : Y → Fin K_dom) (x : X) (y : Y) :
    (gtListFin K_dom a b).eval x y = decide ((a x).val < (b y).val) := by
  let bLen := Nat.clog 2 K_dom
  let w := Nat.clog 2 bLen
  have hbw : bLen ≤ 2 ^ w := Nat.le_pow_clog (by decide) bLen
  have hx_len : (List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen (a x).val).length = 2 ^ w := by
    simp [bitsMSB_length]; omega
  have hy_len : (List.replicate (2 ^ w - bLen) false ++ bitsMSB bLen (b y).val).length = 2 ^ w := by
    simp [bitsMSB_length]; omega
  dsimp only [gtListFin]
  rw [gtListProtocol_eval w _ _ x y hx_len hy_len, lexLT_replicate_prefix]
  exact lexLT_bitsMSB bLen (a x).val (b y).val
    (lt_of_lt_of_le (a x).isLt (Nat.le_pow_clog (by decide) K_dom))
    (lt_of_lt_of_le (b y).isLt (Nat.le_pow_clog (by decide) K_dom))

private def peelStepCost (r K_dom : ℕ) : ℕ :=
  r + (Nat.clog 2 (Nat.clog 2 K_dom) + 2) + 2

private def bdPeelStep {X Y α : Type} (K_dom : ℕ) (hK : 0 < K_dom) :
    ℕ → ((X → List (Fin K_dom)) → (Y → List (Fin K_dom)) → DetEqValProtocol X Y α) →
      (X → List (Fin K_dom)) → (Y → List (Fin K_dom)) →
      (X → List (Fin K_dom)) → (Y → List (Fin K_dom)) → DetEqValProtocol X Y α
  | 0, k, S₀, T₀, S₁, T₁ =>
      .eqNode S₁ (fun _ => [])
        (.eqNode (fun _ => []) T₁
          ((gtListFin K_dom
            (fun x => match S₁ x with | [] => ⟨0, hK⟩ | i :: _ => i)
            (fun y => match T₁ y with | [] => ⟨0, hK⟩ | j :: _ => j)).bind fun lt =>
            if lt then
              k (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀
            else
              k S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j))
          (k (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀))
        (k S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j))
  | r + 1, k, S₀, T₀, S₁, T₁ =>
      .eqNode (fun x => (S₁ x).take (2 ^ r)) (fun y => (T₁ y).take (2 ^ r))
        (bdPeelStep K_dom hK r k S₀ T₀ (fun x => (S₁ x).take (2 ^ r)) (fun y => (T₁ y).take (2 ^ r)))
        (bdPeelStep K_dom hK r k S₀ T₀ (fun x => (S₁ x).drop (2 ^ r)) (fun y => (T₁ y).drop (2 ^ r)))

private theorem bdPeelStep_withinCost {X Y α : Type} (K_dom : ℕ) (hK : 0 < K_dom) {cost : α → ℕ} :
    ∀ (r : ℕ) (k : (X → List (Fin K_dom)) → (Y → List (Fin K_dom)) → DetEqValProtocol X Y α),
      (∀ S T, WithinCost 0 cost (k S T)) →
      ∀ (S₀ : X → List (Fin K_dom)) (T₀ : Y → List (Fin K_dom))
        (S₁ : X → List (Fin K_dom)) (T₁ : Y → List (Fin K_dom)),
        WithinCost 0 (fun a => peelStepCost r K_dom + cost a) (bdPeelStep K_dom hK r k S₀ T₀ S₁ T₁)
  | 0, k, hk, S₀, T₀, S₁, T₁ => by
      dsimp only [bdPeelStep, peelStepCost, WithinCost]
      have hsub1 : WithinCost 1 (fun a => (0 + (Nat.clog 2 (Nat.clog 2 K_dom) + 2) + 2) + cost a)
          (k S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j)) := by
        have hs : WithinCost 1 (fun a => 1 + cost a)
            (k S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j)) := by
          simpa using withinCost_shift 1
            (hk S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j))
        exact withinCost_mono (fun a => by omega) hs
      have hsub2 : WithinCost 2 (fun a => (0 + (Nat.clog 2 (Nat.clog 2 K_dom) + 2) + 2) + cost a)
          (k (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀) := by
        have hs : WithinCost 2 (fun a => 2 + cost a)
            (k (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀) := by
          simpa using withinCost_shift 2
            (hk (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀)
        exact withinCost_mono (fun a => by omega) hs
      let getS : X → Fin K_dom := fun x => match S₁ x with | [] => ⟨0, hK⟩ | i :: _ => i
      let getT : Y → Fin K_dom := fun y => match T₁ y with | [] => ⟨0, hK⟩ | j :: _ => j
      have hgt : WithinCost 2 (fun a => (0 + (Nat.clog 2 (Nat.clog 2 K_dom) + 2) + 2) + cost a)
          ((gtListFin K_dom getS getT).bind fun lt =>
            if lt then
              k (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀
            else
              k S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j)) := by
        let M_gt := Nat.clog 2 (Nat.clog 2 K_dom) + 2
        have hw_gt : WithinCost 2 (fun _ => 2 + M_gt) (gtListFin K_dom getS getT) :=
          withinCost_of_depth (fun _ => le_rfl) _ 2 (by have := gtListFin_depth_le K_dom getS getT; omega)
        refine withinCost_bind (fun lt => ?_) hw_gt
        have hmono : ∀ a, (2 + M_gt) + cost a ≤ (0 + (Nat.clog 2 (Nat.clog 2 K_dom) + 2) + 2) + cost a :=
          fun a => by dsimp only [M_gt]; omega
        cases lt <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have hs := withinCost_shift (2 + M_gt)
            (hk S₀ (fun y => match T₁ y with | [] => T₀ y | j :: _ => (T₀ y).erase j))
          exact withinCost_mono hmono (by simpa using hs)
        · have hs := withinCost_shift (2 + M_gt)
            (hk (fun x => match S₁ x with | [] => S₀ x | i :: _ => (S₀ x).erase i) T₀)
          exact withinCost_mono hmono (by simpa using hs)
      exact ⟨⟨hgt, hsub2⟩, hsub1⟩
  | r + 1, k, hk, S₀, T₀, S₁, T₁ => by
      dsimp only [bdPeelStep, WithinCost]
      have hL := withinCost_shift 1 (bdPeelStep_withinCost K_dom hK r k hk S₀ T₀
        (fun x => (S₁ x).take (2 ^ r)) (fun y => (T₁ y).take (2 ^ r)))
      have hR := withinCost_shift 1 (bdPeelStep_withinCost K_dom hK r k hk S₀ T₀
        (fun x => (S₁ x).drop (2 ^ r)) (fun y => (T₁ y).drop (2 ^ r)))
      have hc : ∀ a, 1 + (peelStepCost r K_dom + cost a) ≤ peelStepCost (r + 1) K_dom + cost a := by
        intro a; dsimp only [peelStepCost]; omega
      exact ⟨withinCost_mono hc (by simpa using hL), withinCost_mono hc (by simpa using hR)⟩

private theorem bdPeelStep_eval_rel {X Y α : Type} (K_dom : ℕ) (hK : 0 < K_dom)
    (k : (X → List (Fin K_dom)) → (Y → List (Fin K_dom)) → DetEqValProtocol X Y α)
    (P : List (Fin K_dom) → List (Fin K_dom) → α → Prop)
    (x : X) (y : Y)
    (lenMax : ℕ)
    (hk : ∀ (S' : X → List (Fin K_dom)) (T' : Y → List (Fin K_dom)),
      (S' x).Pairwise (· < ·) → (T' y).Pairwise (· < ·) →
      (S' x).length ≤ lenMax → (T' y).length ≤ lenMax →
      P (S' x) (T' y) ((k S' T').eval x y)) :
    ∀ (r : ℕ) (S₀ : X → List (Fin K_dom)) (T₀ : Y → List (Fin K_dom))
      (S₁ : X → List (Fin K_dom)) (T₁ : Y → List (Fin K_dom)),
      (S₀ x).Pairwise (· < ·) → (T₀ y).Pairwise (· < ·) →
      (S₀ x).length ≤ lenMax → (T₀ y).length ≤ lenMax →
      (S₁ x).length ≤ 2 ^ r → (T₁ y).length ≤ 2 ^ r →
      firstDiffElem (S₀ x) (T₀ y) = firstDiffElem (S₁ x) (T₁ y) →
      S₁ x ≠ T₁ y →
      match firstDiffElem (S₀ x) (T₀ y) with
      | none => P (S₀ x) (T₀ y) ((bdPeelStep K_dom hK r k S₀ T₀ S₁ T₁).eval x y)
      | some (m, true) => P ((S₀ x).erase m) (T₀ y) ((bdPeelStep K_dom hK r k S₀ T₀ S₁ T₁).eval x y)
      | some (m, false) => P (S₀ x) ((T₀ y).erase m) ((bdPeelStep K_dom hK r k S₀ T₀ S₁ T₁).eval x y)
  | 0, S₀, T₀, S₁, T₁, hS₀, hT₀, hS₀L, hT₀L, hS1, hT1, hfd, hne => by
      dsimp only [bdPeelStep, DetEqValProtocol.eval]
      simp only [Nat.pow_zero] at hS1 hT1
      by_cases hsE : S₁ x = []
      · simp only [hsE, ↓reduceIte]
        rcases hT1_cases : T₁ y with _ | ⟨j, tTail⟩
        · exact False.elim (hne (hsE.trans hT1_cases.symm))
        · have htl_nil : tTail = [] := by
            rw [hT1_cases, List.length_cons] at hT1; exact List.length_eq_zero_iff.mp (by omega)
          subst htl_nil
          rw [hfd, hsE, hT1_cases]
          dsimp only [firstDiffElem]
          have hT_er := pairwise_lt_erase j hT₀
          have hT_len : ((T₀ y).erase j).length ≤ lenMax :=
            (List.Sublist.length_le List.erase_sublist).trans hT₀L
          have hret := hk S₀ (fun y' => match T₁ y' with | [] => T₀ y' | j' :: _ => (T₀ y').erase j')
            hS₀ (by simp [hT1_cases, hT_er]) hS₀L (by simp [hT1_cases, hT_len])
          simpa [hT1_cases] using hret
      · simp only [hsE, ↓reduceIte]
        rcases hS1_cases : S₁ x with _ | ⟨i, sTail⟩
        · exact False.elim (hsE hS1_cases)
        · have hsl_nil : sTail = [] := by
            rw [hS1_cases, List.length_cons] at hS1; exact List.length_eq_zero_iff.mp (by omega)
          subst hsl_nil
          by_cases htE : [] = T₁ y
          · have hTy : T₁ y = [] := htE.symm
            simp only [htE, ↓reduceIte]
            rw [hfd, hS1_cases, hTy]
            dsimp only [firstDiffElem]
            have hS_er := pairwise_lt_erase i hS₀
            have hS_len : ((S₀ x).erase i).length ≤ lenMax :=
              (List.Sublist.length_le List.erase_sublist).trans hS₀L
            have hret := hk (fun x' => match S₁ x' with | [] => S₀ x' | i' :: _ => (S₀ x').erase i')
              T₀ (by simp [hS1_cases, hS_er]) hT₀ (by simp [hS1_cases, hS_len]) hT₀L
            simpa [hS1_cases] using hret
          · simp only [htE, ↓reduceIte, detEqVal_bind_eval, gtListFin_eval]
            rcases hT1_cases : T₁ y with _ | ⟨j, tTail⟩
            · exact False.elim (htE hT1_cases.symm)
            · have htl_nil : tTail = [] := by
                rw [hT1_cases, List.length_cons] at hT1
                exact List.length_eq_zero_iff.mp (by omega)
              subst htl_nil
              have hij : i ≠ j := fun h => hne (by rw [hS1_cases, hT1_cases, h])
              rw [hfd, hS1_cases, hT1_cases]
              dsimp only [firstDiffElem]
              simp only [hij, ↓reduceIte]
              by_cases hlt : i < j
              · have hdv : decide ((i : ℕ) < j) = true := decide_eq_true hlt
                simp only [hdv, hlt, ↓reduceIte]
                have hS_er := pairwise_lt_erase i hS₀
                have hS_len : ((S₀ x).erase i).length ≤ lenMax :=
                  (List.Sublist.length_le List.erase_sublist).trans hS₀L
                have hret := hk
                  (fun x' => match S₁ x' with | [] => S₀ x' | i' :: _ => (S₀ x').erase i') T₀
                  (by simp [hS1_cases, hS_er]) hT₀ (by simp [hS1_cases, hS_len]) hT₀L
                simpa [hS1_cases] using hret
              · have hdv : decide ((i : ℕ) < j) = false := decide_eq_false hlt
                simp only [hdv, hlt, Bool.false_eq_true, ↓reduceIte]
                have hT_er := pairwise_lt_erase j hT₀
                have hT_len : ((T₀ y).erase j).length ≤ lenMax :=
                  (List.Sublist.length_le List.erase_sublist).trans hT₀L
                have hret := hk S₀
                  (fun y' => match T₁ y' with | [] => T₀ y' | j' :: _ => (T₀ y').erase j')
                  hS₀ (by simp [hT1_cases, hT_er]) hS₀L (by simp [hT1_cases, hT_len])
                simpa [hT1_cases] using hret
  | r + 1, S₀, T₀, S₁, T₁, hS₀, hT₀, hS₀L, hT₀L, hS1, hT1, hfd, hne => by
      dsimp only [bdPeelStep, DetEqValProtocol.eval]
      by_cases hteq : (S₁ x).take (2 ^ r) = (T₁ y).take (2 ^ r)
      · simp only [hteq, ↓reduceIte]
        exact bdPeelStep_eval_rel K_dom hK k P x y lenMax hk r S₀ T₀
          (fun x' => (S₁ x').drop (2 ^ r)) (fun y' => (T₁ y').drop (2 ^ r))
          hS₀ hT₀ hS₀L hT₀L
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
          (by rw [hfd]; exact firstDiffElem_split_eq (2 ^ r) (S₁ x) (T₁ y) hteq)
          (fun hdrop => hne (by
            rw [← List.take_append_drop (2 ^ r) (S₁ x), ← List.take_append_drop (2 ^ r) (T₁ y),
              hteq, hdrop]))
      · simp only [hteq, ↓reduceIte]
        exact bdPeelStep_eval_rel K_dom hK k P x y lenMax hk r S₀ T₀
          (fun x' => (S₁ x').take (2 ^ r)) (fun y' => (T₁ y').take (2 ^ r))
          hS₀ hT₀ hS₀L hT₀L
          (by rw [List.length_take]; exact min_le_left _ _)
          (by rw [List.length_take]; exact min_le_left _ _)
          (by rw [hfd]; exact firstDiffElem_split_ne (2 ^ r) (S₁ x) (T₁ y) hteq)
          hteq

private def bdLoopPos {X Y : Type} (K_dom r : ℕ) (hK : 0 < K_dom) :
    ℕ → (X → List (Fin K_dom)) → (Y → List (Fin K_dom)) → DetEqValProtocol X Y ℕ
  | 0, _, _ => .leaf 0
  | rem + 1, S₀, T₀ =>
      bdPeelStep K_dom hK r
        (fun S' T' =>
          .eqNode S' T' ((bdLoopPos K_dom r hK rem S' T').bind fun v => .leaf (v + 1)) (.leaf 0))
        S₀ T₀ S₀ T₀

private theorem bdLoopPos_withinCost {X Y : Type} (K_dom r : ℕ) (hK : 0 < K_dom) :
    ∀ (rem : ℕ) (S₀ : X → List (Fin K_dom)) (T₀ : Y → List (Fin K_dom)),
      WithinCost 0 (fun u => (peelStepCost r K_dom + 1) * min (u + 1) rem)
        (bdLoopPos K_dom r hK rem S₀ T₀)
  | 0, _, _ => by simp [bdLoopPos, WithinCost]
  | rem + 1, S₀, T₀ => by
      let BD := peelStepCost r K_dom + 1
      let cost₁ : ℕ → ℕ
        | 0 => 1
        | v + 1 => 1 + BD * min (v + 1) rem
      have hk : ∀ (S' : X → List (Fin K_dom)) (T' : Y → List (Fin K_dom)),
          WithinCost 0 cost₁ (.eqNode S' T'
            ((bdLoopPos K_dom r hK rem S' T').bind fun v => .leaf (v + 1)) (.leaf 0)) := by
        intro S' T'
        dsimp only [WithinCost]
        refine ⟨?_, by simp [cost₁]⟩
        have ih := withinCost_shift 1 (bdLoopPos_withinCost K_dom r hK rem S' T')
        exact withinCost_bind (cost := fun v => 1 + BD * min (v + 1) rem)
          (fun v => by simp [WithinCost, cost₁]) (by simpa using ih)
      have hpeel := bdPeelStep_withinCost K_dom hK r
        (fun S' T' => .eqNode S' T'
          ((bdLoopPos K_dom r hK rem S' T').bind fun v => .leaf (v + 1)) (.leaf 0))
        hk S₀ T₀ S₀ T₀
      refine withinCost_mono (fun u => ?_) hpeel
      cases u with
      | zero => simp [cost₁, BD]
      | succ v =>
          have hmin : min (v + 1) rem + 1 = min (v + 2) (rem + 1) := by omega
          apply le_of_eq
          calc peelStepCost r K_dom + cost₁ (v + 1)
              = BD + BD * min (v + 1) rem := by dsimp only [cost₁, BD]; omega
            _ = BD * (min (v + 1) rem + 1) := by ring
            _ = BD * min (v + 2) (rem + 1) := by rw [hmin]
            _ = (peelStepCost r K_dom + 1) * min (v + 1 + 1) (rem + 1) := by
                dsimp only [BD]

private theorem bdLoopPos_eval {X Y : Type} (K_dom r : ℕ) (hK : 0 < K_dom) (x : X) (y : Y) :
    ∀ (rem : ℕ) (S₀ : X → List (Fin K_dom)) (T₀ : Y → List (Fin K_dom)),
      (S₀ x).Pairwise (· < ·) → (T₀ y).Pairwise (· < ·) →
      (S₀ x).length ≤ 2 ^ r → (T₀ y).length ≤ 2 ^ r → S₀ x ≠ T₀ y →
      if symDiffCard (S₀ x) (T₀ y) ≤ rem then
        (bdLoopPos K_dom r hK rem S₀ T₀).eval x y = symDiffCard (S₀ x) (T₀ y) - 1
      else
        rem ≤ (bdLoopPos K_dom r hK rem S₀ T₀).eval x y
  | 0, _, _, _, _, _, _, _ => by
      dsimp only [bdLoopPos, DetEqValProtocol.eval]
      split_ifs <;> omega
  | rem + 1, S₀, T₀, hS₀, hT₀, hlenS, hlenT, hne => by
      let P (S' T' : List (Fin K_dom)) (v : ℕ) : Prop :=
        if symDiffCard S' T' ≤ rem then v = symDiffCard S' T' else rem + 1 ≤ v
      let kNext (S' : X → List (Fin K_dom)) (T' : Y → List (Fin K_dom)) :
          DetEqValProtocol X Y ℕ :=
        .eqNode S' T' ((bdLoopPos K_dom r hK rem S' T').bind fun v => .leaf (v + 1)) (.leaf 0)
      have hk : ∀ S' T',
          (S' x).Pairwise (· < ·) → (T' y).Pairwise (· < ·) →
          (S' x).length ≤ 2 ^ r → (T' y).length ≤ 2 ^ r →
          P (S' x) (T' y) ((kNext S' T').eval x y) := by
        intro S' T' hS' hT' hlS' hlT'
        dsimp only [kNext, P, DetEqValProtocol.eval]
        by_cases heq : S' x = T' y
        · have hTT : symDiffCard (T' y) (T' y) = 0 := (symDiffCard_eq_zero_iff hT' hT').mpr rfl
          simp only [heq, ↓reduceIte]; simp [hTT]
        · simp only [heq, ↓reduceIte, detEqVal_bind_eval, DetEqValProtocol.eval]
          have ih := bdLoopPos_eval K_dom r hK x y rem S' T' hS' hT' hlS' hlT' heq
          have hpos : 1 ≤ symDiffCard (S' x) (T' y) := by
            by_contra h0
            exact heq ((symDiffCard_eq_zero_iff hS' hT').mp (by omega))
          by_cases hle : symDiffCard (S' x) (T' y) ≤ rem
          · simp only [hle, ↓reduceIte] at ih ⊢
            omega
          · simp only [hle, ↓reduceIte] at ih ⊢
            omega
      have hpeel := bdPeelStep_eval_rel K_dom hK kNext P x y (2 ^ r) hk r
        S₀ T₀ S₀ T₀ hS₀ hT₀ hlenS hlenT hlenS hlenT rfl hne
      dsimp only [bdLoopPos]
      cases hfd : firstDiffElem (S₀ x) (T₀ y) with
      | none => exact False.elim (hne ((firstDiffElem_eq_none_iff _ _).mp hfd))
      | some p =>
          have hspec := firstDiffElem_mem_spec (S₀ x) (T₀ y) hS₀ hT₀ p hfd
          rcases p with ⟨m, b⟩
          cases b
          · simp only [hfd] at hpeel; simp only [Bool.false_eq_true, ↓reduceIte] at hspec
            have hsd := symDiffCard_erase_right hS₀ hT₀ hspec.1 hspec.2
            dsimp only [P, kNext] at hpeel; rw [hsd]
            by_cases hle : symDiffCard (S₀ x) ((T₀ y).erase m) ≤ rem
            · simp only [hle, ↓reduceIte] at hpeel
              simp only [show symDiffCard (S₀ x) ((T₀ y).erase m) + 1 ≤ rem + 1 from
                by omega, ↓reduceIte]; omega
            · simp only [hle, ↓reduceIte] at hpeel
              simp only [show ¬ (symDiffCard (S₀ x) ((T₀ y).erase m) + 1 ≤ rem + 1) from
                by omega, ↓reduceIte]; exact hpeel
          · simp only [hfd] at hpeel; simp only [↓reduceIte] at hspec
            have hsd := symDiffCard_erase_left hS₀ hT₀ hspec.1 hspec.2
            dsimp only [P, kNext] at hpeel; rw [hsd]
            by_cases hle : symDiffCard ((S₀ x).erase m) (T₀ y) ≤ rem
            · simp only [hle, ↓reduceIte] at hpeel
              simp only [show symDiffCard ((S₀ x).erase m) (T₀ y) + 1 ≤ rem + 1 from
                by omega, ↓reduceIte]; omega
            · simp only [hle, ↓reduceIte] at hpeel
              simp only [show ¬ (symDiffCard ((S₀ x).erase m) (T₀ y) + 1 ≤ rem + 1) from
                by omega, ↓reduceIte]; exact hpeel

private def restrictVec {M : ℕ} (m v : Fin M → Bool) : Fin M → Bool :=
  fun i => if m i then v i else false

private def hammingDistOn {M : ℕ} (m u v : Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin M => m i = true ∧ u i ≠ v i).card

private theorem hammingDistOn_eq_zero_iff {M : ℕ} (m u v : Fin M → Bool) :
    hammingDistOn m u v = 0 ↔ restrictVec m u = restrictVec m v := by
  rw [hammingDistOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i
    cases hm : m i <;> simp only [restrictVec, hm, Bool.false_eq_true, ↓reduceIte]
    by_contra hne; exact h (Finset.mem_univ i) ⟨hm, hne⟩
  · intro heq i _ ⟨hm, hne⟩
    have hci := congrFun heq i
    simp only [restrictVec, hm, ↓reduceIte] at hci
    exact hne hci

private theorem hammingDistOn_split {M : ℕ} (m A u v : Fin M → Bool) :
    hammingDistOn m u v =
      hammingDistOn (fun i => m i && A i) u v +
      hammingDistOn (fun i => m i && !(A i)) u v := by
  dsimp only [hammingDistOn]
  let S₁ := Finset.univ.filter fun i : Fin M => (m i && A i) = true ∧ u i ≠ v i
  let S₂ := Finset.univ.filter fun i : Fin M => (m i && !(A i)) = true ∧ u i ≠ v i
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2.1
    have h2 := (Finset.mem_filter.mp hi2).2.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  have hunion : Finset.univ.filter (fun i : Fin M => m i = true ∧ u i ≠ v i) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro ⟨hm, huv⟩
      cases hA : A i
      · exact Or.inr ⟨⟨hm, rfl⟩, huv⟩
      · exact Or.inl ⟨⟨hm, rfl⟩, huv⟩
    · rintro (⟨⟨hm, _⟩, huv⟩ | ⟨⟨hm, _⟩, huv⟩) <;> exact ⟨hm, huv⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem hammingDistOn_univ {M : ℕ} (u v : Fin M → Bool) :
    hammingDistOn (fun _ => true) u v = hammingDistFin u v := by
  simp [hammingDistOn, hammingDistFin]

private def bdZBase {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (a : X → Fin M → Bool) (b : Y → Fin M → Bool) : Finset (Fin M → Bool) :=
  Finset.univ.image a ∪ Finset.univ.image b

private def bdZMask {M : ℕ} (Z₀ : Finset (Fin M → Bool)) (mask : Fin M → Bool) :
    Finset (Fin M → Bool) :=
  Z₀.image (restrictVec mask)

private theorem bdZBase_card_le {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (a : X → Fin M → Bool) (b : Y → Fin M → Bool) :
    (bdZBase a b).card ≤ Fintype.card X + Fintype.card Y := by
  dsimp only [bdZBase]
  calc (Finset.univ.image a ∪ Finset.univ.image b).card
      ≤ (Finset.univ.image a).card + (Finset.univ.image b).card := Finset.card_union_le _ _
    _ ≤ Finset.univ.card + Finset.univ.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = Fintype.card X + Fintype.card Y := by simp

private theorem bdZMask_card_le {M : ℕ} (Z₀ : Finset (Fin M → Bool)) (mask : Fin M → Bool) :
    (bdZMask Z₀ mask).card ≤ Z₀.card :=
  Finset.card_image_le

open Classical in
private noncomputable def bdClass {M : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask v : Fin M → Bool) : Finset (Fin M → Bool) :=
  Z_mask.filter fun z => restrictVec matchMask z = restrictVec matchMask v

open Classical in
private noncomputable def bdPickRep {M : ℕ} (C : Finset (Fin M → Bool)) : Fin M → Bool :=
  if h : C.Nonempty then h.choose else fun _ => false

open Classical in
private noncomputable def bdSupportCoords {M : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask diffMask v : Fin M → Bool) : List (Fin M) :=
  let C := bdClass Z_mask matchMask v
  let z₀ := bdPickRep C
  (Finset.univ.filter fun i : Fin M => diffMask i = true ∧ ∃ z ∈ C, z i ≠ z₀ i).sort (· ≤ ·)

open Classical in
private noncomputable def bdEncodedSupport {M : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask diffMask : Fin M → Bool) (K_dom : ℕ) (v : Fin M → Bool) : List (Fin K_dom) :=
  let C := bdClass Z_mask matchMask v
  let z₀ := bdPickRep C
  let I := bdSupportCoords Z_mask matchMask diffMask v
  (Finset.univ.filter fun k : Fin K_dom =>
    ∃ hk : k.val < I.length, diffMask I[k.val] = true ∧ v I[k.val] ≠ z₀ I[k.val]).sort (· ≤ ·)

private theorem finset_sort_pairwise_lt {α : Type} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hgen : ∀ (l : List α), l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
        intro hp hnd
        rcases List.pairwise_cons.mp hp with ⟨ha, ht⟩
        rcases List.nodup_cons.mp hnd with ⟨hmem, hndt⟩
        exact List.pairwise_cons.mpr
          ⟨fun b hb => lt_of_le_of_ne (ha b hb) (fun h => hmem (h ▸ hb)), ih ht hndt⟩
  exact hgen (s.sort (· ≤ ·)) (s.pairwise_sort (· ≤ ·)) (s.sort_nodup (· ≤ ·))

private theorem bdEncodedSupport_pairwise {M : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask diffMask : Fin M → Bool) (K_dom : ℕ) (v : Fin M → Bool) :
    (bdEncodedSupport Z_mask matchMask diffMask K_dom v).Pairwise (· < ·) :=
  finset_sort_pairwise_lt _

private theorem bdPickRep_mem {M : ℕ} {C : Finset (Fin M → Bool)} (hC : C.Nonempty) :
    bdPickRep C ∈ C := by
  dsimp only [bdPickRep]
  simp [hC, hC.choose_spec]

private theorem bdSupportCoords_length_lt {M N_sum L : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask diffMask v : Fin M → Bool)
    (hv : v ∈ Z_mask) (hZ : Z_mask.card ≤ N_sum)
    (hdiam : ∀ u ∈ bdClass Z_mask matchMask v, ∀ w ∈ bdClass Z_mask matchMask v,
      hammingDistOn diffMask u w ≤ L) :
    (bdSupportCoords Z_mask matchMask diffMask v).length < N_sum * L + 1 := by
  classical
  dsimp only [bdSupportCoords]
  set C := bdClass Z_mask matchMask v
  set z₀ := bdPickRep C
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hv, rfl⟩
  have hCne : C.Nonempty := ⟨v, hvC⟩
  have hz₀ : z₀ ∈ C := bdPickRep_mem hCne
  have hsub : Finset.univ.filter (fun i : Fin M => diffMask i = true ∧ ∃ z ∈ C, z i ≠ z₀ i) ⊆
      C.biUnion fun z => Finset.univ.filter fun i : Fin M => diffMask i = true ∧ z i ≠ z₀ i := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hd, z, hz, hne⟩
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hne⟩⟩
  have hcard : (Finset.univ.filter (fun i : Fin M => diffMask i = true ∧ ∃ z ∈ C, z i ≠ z₀ i)).card ≤
      C.card * L := by
    calc (Finset.univ.filter (fun i : Fin M => diffMask i = true ∧ ∃ z ∈ C, z i ≠ z₀ i)).card
        ≤ (C.biUnion fun z => Finset.univ.filter fun i : Fin M => diffMask i = true ∧ z i ≠ z₀ i).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ C, (Finset.univ.filter fun i : Fin M => diffMask i = true ∧ z i ≠ z₀ i).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ C, L := Finset.sum_le_sum fun z hz => hdiam z hz z₀ hz₀
      _ = C.card * L := by simp
  have hC_le : C.card ≤ N_sum := (Finset.card_filter_le _ _).trans hZ
  rw [Finset.length_sort]
  calc (Finset.univ.filter (fun i : Fin M => diffMask i = true ∧ ∃ z ∈ C, z i ≠ z₀ i)).card
      ≤ C.card * L := hcard
    _ ≤ N_sum * L := Nat.mul_le_mul_right L hC_le
    _ < N_sum * L + 1 := Nat.lt_succ_self _

private theorem bdEncodedSupport_length_le {M L K_dom : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask diffMask v : Fin M → Bool) (hv : v ∈ Z_mask)
    (hdiam : ∀ u ∈ bdClass Z_mask matchMask v, ∀ w ∈ bdClass Z_mask matchMask v,
      hammingDistOn diffMask u w ≤ L) :
    (bdEncodedSupport Z_mask matchMask diffMask K_dom v).length ≤ L := by
  classical
  dsimp only [bdEncodedSupport]
  set C := bdClass Z_mask matchMask v
  set z₀ := bdPickRep C
  set I := bdSupportCoords Z_mask matchMask diffMask v
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hv, rfl⟩
  have hCne : C.Nonempty := ⟨v, hvC⟩
  have hz₀ : z₀ ∈ C := bdPickRep_mem hCne
  have hI_nd : I.Nodup := Finset.sort_nodup _ (· ≤ ·)
  rw [Finset.length_sort]
  by_cases hI0 : I.length = 0
  · have hemp : Finset.univ.filter (fun k : Fin K_dom =>
        ∃ hk : k.val < I.length, diffMask I[k.val] = true ∧ v I[k.val] ≠ z₀ I[k.val]) = ∅ := by
      ext k; simp [hI0]
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le L
  · have hIpos : 0 < I.length := Nat.pos_of_ne_zero hI0
    let dflt : Fin M := I[0]
    have hinj : (Finset.univ.filter fun k : Fin K_dom =>
        ∃ hk : k.val < I.length, diffMask I[k.val] = true ∧ v I[k.val] ≠ z₀ I[k.val]).card ≤
        (Finset.univ.filter fun i : Fin M => diffMask i = true ∧ v i ≠ z₀ i).card := by
      refine Finset.card_le_card_of_injOn
        (fun k => if hk : k.val < I.length then I[k.val] else dflt) ?_ ?_
      · intro k hk
        obtain ⟨hkL, hd, hne⟩ := (Finset.mem_filter.mp hk).2
        simp only [hkL, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hne⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨h1, _, _⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨h2, _, _⟩ := (Finset.mem_filter.mp hk₂).2
        simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj
          ((List.nodup_iff_injective_getElem.mp hI_nd) (a₁ := ⟨k₁.val, h1⟩) (a₂ := ⟨k₂.val, h2⟩) heq))
    exact hinj.trans (hdiam v hvC z₀ hz₀)

private theorem bdEncodedSupport_symDiffCard {M N_sum L : ℕ} (Z_mask : Finset (Fin M → Bool))
    (matchMask diffMask u w : Fin M → Bool)
    (hu : u ∈ Z_mask) (hw : w ∈ Z_mask) (hZ : Z_mask.card ≤ N_sum)
    (hm_eq : restrictVec matchMask u = restrictVec matchMask w)
    (hdiam : ∀ p ∈ bdClass Z_mask matchMask u, ∀ q ∈ bdClass Z_mask matchMask u,
      hammingDistOn diffMask p q ≤ L) :
    symDiffCard
      (bdEncodedSupport Z_mask matchMask diffMask (N_sum * L + 1) u)
      (bdEncodedSupport Z_mask matchMask diffMask (N_sum * L + 1) w) =
      hammingDistOn diffMask u w := by
  classical
  let K_dom := N_sum * L + 1
  have hCeq : bdClass Z_mask matchMask u = bdClass Z_mask matchMask w := by
    dsimp only [bdClass]; simp only [hm_eq]
  set C := bdClass Z_mask matchMask u
  set z₀ := bdPickRep C
  set I := bdSupportCoords Z_mask matchMask diffMask u
  have hI_eq : bdSupportCoords Z_mask matchMask diffMask w = I := by
    dsimp only [I, bdSupportCoords]; rw [← hCeq]
  have hz₀_eq : bdPickRep (bdClass Z_mask matchMask w) = z₀ := by
    dsimp only [z₀]; rw [← hCeq]
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨hu, rfl⟩
  have hwC : w ∈ C := by rw [hCeq]; exact Finset.mem_filter.mpr ⟨hw, rfl⟩
  have hz₀C : z₀ ∈ C := bdPickRep_mem ⟨u, huC⟩
  have hI_len : I.length < K_dom := bdSupportCoords_length_lt Z_mask matchMask diffMask u hu hZ hdiam
  have hI_nd : I.Nodup := Finset.sort_nodup _ (· ≤ ·)
  set S := bdEncodedSupport Z_mask matchMask diffMask K_dom u
  set T := bdEncodedSupport Z_mask matchMask diffMask K_dom w
  have hS_nd : S.Nodup := (bdEncodedSupport_pairwise Z_mask matchMask diffMask K_dom u).imp Fin.ne_of_lt
  have hT_nd : T.Nodup := (bdEncodedSupport_pairwise Z_mask matchMask diffMask K_dom w).imp Fin.ne_of_lt
  have hS_mem : ∀ k : Fin K_dom, k ∈ S ↔
      ∃ hk : k.val < I.length, diffMask I[k.val] = true ∧ u I[k.val] ≠ z₀ I[k.val] := fun k => by
    dsimp only [S, bdEncodedSupport]
    rw [Finset.mem_sort, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]; rfl
  have hT_mem : ∀ k : Fin K_dom, k ∈ T ↔
      ∃ hk : k.val < I.length, diffMask I[k.val] = true ∧ w I[k.val] ≠ z₀ I[k.val] := fun k => by
    dsimp only [T, bdEncodedSupport]; rw [Finset.mem_sort, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hI_eq, hz₀_eq]
  let FS := Finset.univ.filter fun k : Fin K_dom => k ∈ S ∧ k ∉ T
  let FT := Finset.univ.filter fun k : Fin K_dom => k ∈ T ∧ k ∉ S
  have hLenF : ∀ (A B : List (Fin K_dom)), A.Nodup → (A.filter fun a => !(B.contains a)).length =
      (Finset.univ.filter fun k : Fin K_dom => k ∈ A ∧ k ∉ B).card := fun A B hnd => by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]; congr 1; ext k
    simp [List.mem_toFinset]
  have hdisj : Disjoint FS FT := Finset.disjoint_left.mpr fun _ hk1 hk2 =>
    (Finset.mem_filter.mp hk2).2.2 (Finset.mem_filter.mp hk1).2.1
  have hunion : FS ∪ FT = Finset.univ.filter fun k : Fin K_dom =>
      ∃ hk : k.val < I.length, diffMask I[k.val] = true ∧ u I[k.val] ≠ w I[k.val] := by
    ext k
    simp only [FS, FT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hS_mem, hT_mem]
    constructor
    · rintro (⟨⟨hk, hd, _⟩, hnt⟩ | ⟨⟨hk, hd, _⟩, hns⟩)
      · exact ⟨hk, hd, fun heq => hnt ⟨hk, hd, by rwa [← heq]⟩⟩
      · exact ⟨hk, hd, fun heq => hns ⟨hk, hd, by rwa [heq]⟩⟩
    · rintro ⟨hk, hd, huw⟩
      by_cases hzu : u I[k.val] = z₀ I[k.val]
      · exact Or.inr ⟨⟨hk, hd, fun heq => huw (hzu.trans heq.symm)⟩, fun ⟨_, _, hneq⟩ => hneq hzu⟩
      · exact Or.inl ⟨⟨hk, hd, hzu⟩, fun ⟨_, _, hneq⟩ => hneq (by
          cases hu' : u I[k.val] <;> cases hw' : w I[k.val] <;> cases hz' : z₀ I[k.val] <;> simp_all)⟩
  dsimp only [symDiffCard, hammingDistOn]
  rw [hLenF S T hS_nd, hLenF T S hT_nd, ← Finset.card_union_of_disjoint hdisj, hunion]
  refine Finset.card_bij (fun k hk => I[k.val]'((Finset.mem_filter.mp hk).2.1))
    (fun k hk => by obtain ⟨_, hd, huw⟩ := (Finset.mem_filter.mp hk).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, huw⟩)
    (fun k₁ hk₁ k₂ hk₂ heq => Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hI_nd)
      (a₁ := ⟨k₁.val, (Finset.mem_filter.mp hk₁).2.1⟩)
      (a₂ := ⟨k₂.val, (Finset.mem_filter.mp hk₂).2.1⟩) heq)))
    (fun i hi => by
      obtain ⟨hd, huw⟩ := (Finset.mem_filter.mp hi).2
      have hex_z : ∃ z ∈ C, z i ≠ z₀ i := by
        by_cases hzu : u i = z₀ i
        · exact ⟨w, hwC, fun h => huw (hzu.trans h.symm)⟩
        · exact ⟨u, huC, hzu⟩
      have hiI : i ∈ I := by
        dsimp only [I, bdSupportCoords]; rw [Finset.mem_sort, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hd, hex_z⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hiI
      exact ⟨⟨idx, lt_trans hidx hI_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx, hd, huw⟩, rfl⟩)

/-- Single-peel query budget inside `FHHH '24` `BoundedDiameter` as a function of
`N_sum = |X| + |Y|`. -/
def fhhh24BDBound (N_sum : ℕ) : ℕ :=
  let L := 2 * Nat.clog 2 N_sum + 1
  let K := N_sum * L + 1
  Nat.clog 2 L + Nat.clog 2 (Nat.clog 2 K) + 5

private def tdCap (BD k : ℕ) : Option ℕ → ℕ
  | none => (BD + 13) * k + 6
  | some 0 => 1
  | some (t + 1) => if t + 1 ≤ k then (BD + 10) * (t + 1) - 6 else (BD + 13) * k + 6

private theorem restrictVec_restrictVec_of_imp {M : ℕ} (m₀ m₁ v : Fin M → Bool)
    (himp : ∀ i, m₁ i = true → m₀ i = true) :
    restrictVec m₁ (restrictVec m₀ v) = restrictVec m₁ v := by
  funext i
  dsimp only [restrictVec]
  by_cases h1 : m₁ i = true
  · simp [h1, himp i h1]
  · have h1f : m₁ i = false := Bool.eq_false_iff.mpr h1
    simp [h1f]

private theorem hammingDistOn_restrict_of_imp {M : ℕ} (m₀ m₁ u v : Fin M → Bool)
    (himp : ∀ i, m₁ i = true → m₀ i = true) :
    hammingDistOn m₁ (restrictVec m₀ u) (restrictVec m₀ v) = hammingDistOn m₁ u v := by
  dsimp only [hammingDistOn]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  dsimp only [restrictVec]
  constructor <;> rintro ⟨h1, hne⟩ <;> refine ⟨h1, ?_⟩
  · simpa [himp i h1] using hne
  · simpa [himp i h1] using hne

private theorem fhhh24_clog_mono {a b : ℕ} (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  Nat.clog_mono_right 2 h

private theorem fhhh24_bd_ge_five (N_sum : ℕ) : 5 ≤ fhhh24BDBound N_sum := by
  dsimp only [fhhh24BDBound]; omega

open Classical in
private noncomputable def tdProtocol {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (a : X → Fin M → Bool) (b : Y → Fin M → Bool) :
    ℕ → (Fin M → Bool) → DetEqValProtocol X Y (Option ℕ)
  | 0, mask =>
      .eqNode (fun x => restrictVec mask (a x)) (fun y => restrictVec mask (b y))
        (.leaf none) (.leaf (some 0))
  | k + 1, mask =>
      let Z_mask := bdZMask (bdZBase a b) mask
      if hZ2 : 2 ≤ Z_mask.card then
        let N_sum := Fintype.card X + Fintype.card Y
        let L := 2 * Nat.clog 2 N_sum + 1
        let K_dom := N_sum * L + 1
        let r := Nat.clog 2 L
        let hK : 0 < K_dom := Nat.succ_pos _
        let A_p := (fhhh24_lemma4_3_partition Z_mask hZ2).choose
        let mask₁ : Fin M → Bool := fun i => mask i && A_p i
        let mask₂ : Fin M → Bool := fun i => mask i && !(A_p i)
        let bdWrapB := (bdLoopPos K_dom r hK (k + 1)
          (fun x => bdEncodedSupport Z_mask mask₁ mask₂ K_dom (restrictVec mask (a x)))
          (fun y => bdEncodedSupport Z_mask mask₁ mask₂ K_dom (restrictVec mask (b y)))).bind
          fun u => if u < k + 1 then .leaf (some (u + 1)) else .leaf none
        let bdWrapA := (bdLoopPos K_dom r hK (k + 1)
          (fun x => bdEncodedSupport Z_mask mask₂ mask₁ K_dom (restrictVec mask (a x)))
          (fun y => bdEncodedSupport Z_mask mask₂ mask₁ K_dom (restrictVec mask (b y)))).bind
          fun u => if u < k + 1 then .leaf (some (u + 1)) else .leaf none
        let recSub := (tdProtocol a b k mask₁).bind fun r₁ =>
          match r₁ with
          | none => .leaf none
          | some 0 => .leaf none
          | some (t₁ + 1) =>
              if _h1 : t₁ + 1 ≤ k then
                (tdProtocol a b (k + 1 - (t₁ + 1)) mask₂).bind fun r₂ =>
                  match r₂ with
                  | none => .leaf none
                  | some 0 => .leaf none
                  | some (t₂ + 1) =>
                      if t₂ + 1 ≤ k + 1 - (t₁ + 1) then
                        .leaf (some ((t₁ + 1) + (t₂ + 1)))
                      else .leaf none
              else .leaf none
        .eqNode (fun x => restrictVec mask (a x)) (fun y => restrictVec mask (b y))
          (.eqNode (fun x => restrictVec mask₁ (a x)) (fun y => restrictVec mask₁ (b y))
            (.eqNode (fun x => restrictVec mask₂ (a x)) (fun y => restrictVec mask₂ (b y))
              recSub bdWrapA)
            bdWrapB)
          (.leaf (some 0))
      else .leaf (some 0)
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · omega

private theorem tdProtocol_withinCost {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (a : X → Fin M → Bool) (b : Y → Fin M → Bool) (k : ℕ) (mask : Fin M → Bool) :
    WithinCost 0 (tdCap (fhhh24BDBound (Fintype.card X + Fintype.card Y)) k)
      (tdProtocol a b k mask) := by
  classical
  induction k using Nat.strong_induction_on generalizing mask with
  | h k ih =>
    cases k with
    | zero =>
        rw [tdProtocol]; dsimp only [WithinCost, tdCap]; exact ⟨by omega, by omega⟩
    | succ k =>
        let N_sum := Fintype.card X + Fintype.card Y
        let BD := fhhh24BDBound N_sum
        have hBD5 : 5 ≤ BD := fhhh24_bd_ge_five N_sum
        rw [tdProtocol]
        by_cases hZ2 : 2 ≤ (bdZMask (bdZBase a b) mask).card
        · simp only [hZ2, ↓reduceDIte, WithinCost]
          have hleaf0 : WithinCost 1 (tdCap BD (k + 1))
              (.leaf (some 0) : DetEqValProtocol X Y (Option ℕ)) := by simp [WithinCost, tdCap]
          let L := 2 * Nat.clog 2 N_sum + 1
          let K_dom := N_sum * L + 1
          let r := Nat.clog 2 L
          have hBD_eq : peelStepCost r K_dom + 1 = BD := rfl
          have hwrapCost : ∀ (s : ℕ), s ≤ 3 → ∀ (S₀ : X → List (Fin K_dom))
              (T₀ : Y → List (Fin K_dom)), WithinCost s (tdCap BD (k + 1))
              ((bdLoopPos K_dom r (Nat.succ_pos _) (k + 1) S₀ T₀).bind
                fun u => if u < k + 1 then .leaf (some (u + 1)) else .leaf none) := by
            intro s hs S₀ T₀
            have hloop := withinCost_shift s (bdLoopPos_withinCost K_dom r (Nat.succ_pos _) (k + 1) S₀ T₀)
            rw [hBD_eq] at hloop
            refine withinCost_bind (fun u => ?_) (by simpa using hloop)
            by_cases hu : u < k + 1
            · simp only [hu, ↓reduceIte, WithinCost, tdCap]
              have hle : u + 1 ≤ k + 1 := hu
              have hmin : min u k = u := min_eq_left (by omega)
              simp only [hle, ↓reduceIte]; rw [hmin]
              have h10 : 10 * (u + 1) ≥ 10 := by omega
              have hmul : (BD + 10) * (u + 1) = BD * (u + 1) + 10 * (u + 1) := by ring
              omega
            · simp only [hu, ↓reduceIte, WithinCost, tdCap]
              rw [min_eq_right (by omega : k ≤ u)]; nlinarith
          let A_p := (fhhh24_lemma4_3_partition _ hZ2).choose
          let mask₁ : Fin M → Bool := fun i => mask i && A_p i
          let mask₂ : Fin M → Bool := fun i => mask i && !(A_p i)
          have hwrapB := hwrapCost 2 (by omega)
            (fun x => bdEncodedSupport (bdZMask (bdZBase a b) mask) mask₁ mask₂ K_dom (restrictVec mask (a x)))
            (fun y => bdEncodedSupport (bdZMask (bdZBase a b) mask) mask₁ mask₂ K_dom (restrictVec mask (b y)))
          have hwrapA := hwrapCost 3 (by omega)
            (fun x => bdEncodedSupport (bdZMask (bdZBase a b) mask) mask₂ mask₁ K_dom (restrictVec mask (a x)))
            (fun y => bdEncodedSupport (bdZMask (bdZBase a b) mask) mask₂ mask₁ K_dom (restrictVec mask (b y)))
          refine ⟨⟨⟨?_, hwrapA⟩, hwrapB⟩, hleaf0⟩
          refine withinCost_bind (fun r₁ => ?_) (by simpa using withinCost_shift 3 (ih k (Nat.lt_succ_self k) mask₁))
          cases r₁ with
          | none => simp [WithinCost, tdCap]; nlinarith
          | some t₁ =>
              cases t₁ with
              | zero => simp [WithinCost, tdCap]
              | succ t₁' =>
                  by_cases h1 : t₁' + 1 ≤ k
                  · simp only [h1, ↓reduceDIte]
                    have h1' : 3 + tdCap BD k (some (t₁' + 1)) = 3 + ((BD + 10) * (t₁' + 1) - 6) := by
                      simp [tdCap, h1]
                    have ih2 := withinCost_shift (3 + tdCap BD k (some (t₁' + 1)))
                      (ih (k + 1 - (t₁' + 1)) (by omega) mask₂)
                    refine withinCost_bind (fun r₂ => ?_) (by simpa using ih2)
                    rw [h1']; dsimp only [BD, N_sum] at hBD5 ⊢
                    have h6 : 6 ≤ (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 10) * (t₁' + 1) := by nlinarith
                    have hsub := Nat.sub_add_cancel h6
                    have hsplit : (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * (k + 1) =
                        (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * (t₁' + 1) +
                        (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * (k - t₁') := by
                      rw [← Nat.mul_add]; congr 1; omega
                    cases r₂ with
                    | none => dsimp only [WithinCost, tdCap]; nlinarith
                    | some t₂ =>
                        cases t₂ with
                        | zero => dsimp only [WithinCost, tdCap]; nlinarith
                        | succ t₂' =>
                            by_cases h2 : t₂' + 1 ≤ k + 1 - (t₁' + 1)
                            · simp only [h2, ↓reduceIte]; dsimp only [WithinCost, tdCap]
                              have hadd : (t₁' + 1).add t₂' + 1 = t₁' + 1 + t₂' + 1 := rfl
                              try rw [hadd]
                              split_ifs <;> try omega
                              dsimp only [BD, N_sum] at *
                              have hge2 : 6 ≤ (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 10) * (t₂' + 1) := by
                                nlinarith
                              have hge3 : 6 ≤ (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 10) *
                                  (t₁' + 1 + t₂' + 1) := by nlinarith
                              have hsub2 := Nat.sub_add_cancel hge2; have hsub3 := Nat.sub_add_cancel hge3
                              have hmul : (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 10) *
                                  (t₁' + 1 + t₂' + 1) =
                                  (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 10) * (t₁' + 1) +
                                  (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 10) * (t₂' + 1) := by ring
                              nlinarith
                            · simp only [h2, ↓reduceIte]; dsimp only [WithinCost, tdCap]
                              have h2' : ¬ t₂' + 1 ≤ k - t₁' := by omega
                              simp only [h2', ↓reduceIte]
                              nlinarith
                  · simp only [h1, ↓reduceDIte]; dsimp only [WithinCost, tdCap]
                    simp only [h1, ↓reduceIte]; dsimp only [BD, N_sum] at hBD5 ⊢; nlinarith
        · simp only [hZ2, ↓reduceDIte]; simp [WithinCost, tdCap]

private theorem tdProtocol_eval {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (a : X → Fin M → Bool) (b : Y → Fin M → Bool) (x : X) (y : Y)
    (k : ℕ) (mask : Fin M → Bool) :
    let dist := hammingDistOn mask (a x) (b y)
    (tdProtocol a b k mask).eval x y = if dist ≤ k then some dist else none := by
  classical
  induction k using Nat.strong_induction_on generalizing mask with
  | h k ih =>
    cases k with
    | zero =>
        rw [tdProtocol]
        dsimp only [DetEqValProtocol.eval]
        by_cases heq : restrictVec mask (a x) = restrictVec mask (b y)
        · have h0 : hammingDistOn mask (a x) (b y) = 0 :=
            (hammingDistOn_eq_zero_iff mask (a x) (b y)).mpr heq
          simp [heq, h0]
        · have hpos : ¬ (hammingDistOn mask (a x) (b y) ≤ 0) := by
            intro hle; exact heq ((hammingDistOn_eq_zero_iff mask (a x) (b y)).mp (by omega))
          simp [heq, hpos]
    | succ k =>
        let Z₀ := bdZBase a b
        let Z_mask := bdZMask Z₀ mask
        have ha_mem : restrictVec mask (a x) ∈ Z_mask :=
          Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        have hb_mem : restrictVec mask (b y) ∈ Z_mask :=
          Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        rw [tdProtocol]
        by_cases hZ2 : 2 ≤ (bdZMask (bdZBase a b) mask).card
        · simp only [hZ2, ↓reduceDIte, DetEqValProtocol.eval]
          set rhs := if hammingDistOn mask (a x) (b y) ≤ k + 1 then
            some (hammingDistOn mask (a x) (b y)) else none
          change _ = rhs
          let N_sum := Fintype.card X + Fintype.card Y
          let L := 2 * Nat.clog 2 N_sum + 1
          let K_dom := N_sum * L + 1
          let r := Nat.clog 2 L
          let A_p := (fhhh24_lemma4_3_partition Z_mask hZ2).choose
          have hA_spec := (fhhh24_lemma4_3_partition Z_mask hZ2).choose_spec
          let mask₁ : Fin M → Bool := fun i => mask i && A_p i
          let mask₂ : Fin M → Bool := fun i => mask i && !(A_p i)
          have himp1 : ∀ i, mask₁ i = true → mask i = true := fun i hi => (Bool.and_eq_true _ _ |>.mp hi).1
          have himp2 : ∀ i, mask₂ i = true → mask i = true := fun i hi => (Bool.and_eq_true _ _ |>.mp hi).1
          have hsplit := hammingDistOn_split mask A_p (a x) (b y)
          have hZ_le : Z_mask.card ≤ N_sum := (bdZMask_card_le Z₀ mask).trans (bdZBase_card_le a b)
          have hL_le : 2 * Nat.clog 2 Z_mask.card + 1 ≤ L := by
            have := fhhh24_clog_mono hZ_le; omega
          have hL_pow : L ≤ 2 ^ r := Nat.le_pow_clog (by decide) L
          have hdiamSide : ∀ (bval : Bool) (matchM diffM : Fin M → Bool),
              (∀ i, matchM i = true ↔ mask i = true ∧ A_p i = bval) →
              (∀ i, diffM i = true → A_p i = !bval) →
              ∀ u ∈ bdClass Z_mask matchM (restrictVec mask (a x)),
              ∀ w ∈ bdClass Z_mask matchM (restrictVec mask (a x)),
              hammingDistOn diffM u w ≤ L := by
            intro bval matchM diffM hm_iff hd_imp u hu w hw
            rcases Finset.mem_filter.mp hu with ⟨huZ, huEq⟩
            rcases Finset.mem_filter.mp hw with ⟨hwZ, hwEq⟩
            have hAg : ∀ i, A_p i = bval → u i = w i := by
              intro i hAi
              by_cases hm : mask i = true
              · have hmt := (hm_iff i).mpr ⟨hm, hAi⟩
                have hc := congrFun (huEq.trans hwEq.symm) i
                dsimp only [restrictVec] at hc
                simpa [hmt] using hc
              · rcases Finset.mem_image.mp huZ with ⟨u0, _, rfl⟩
                rcases Finset.mem_image.mp hwZ with ⟨w0, _, rfl⟩
                simp [restrictVec, Bool.eq_false_iff.mpr hm]
            have hle : (Finset.univ.filter fun i : Fin M => A_p i = !bval ∧ u i ≠ w i).card ≤ L := by
              have hb := hA_spec u huZ w hwZ
              cases bval with
              | true => exact hb.1 hAg |>.trans hL_le
              | false => exact hb.2 hAg |>.trans hL_le
            refine (Finset.card_le_card fun i hi => ?_).trans hle
            rcases (Finset.mem_filter.mp hi).2 with ⟨hdi, hne⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_imp i hdi, hne⟩
          have hdiamB := hdiamSide true mask₁ mask₂
            (fun i => by simp [mask₁]) (fun i h => by simp [mask₂] at h; exact h.2)
          have hdiamA := hdiamSide false mask₂ mask₁
            (fun i => by simp [mask₂]) (fun i h => by simp [mask₁] at h; exact h.2)
          have hbdBranch : ∀ (matchM diffM : Fin M → Bool),
              (∀ i, matchM i = true → mask i = true) →
              (∀ i, diffM i = true → mask i = true) →
              restrictVec matchM (a x) = restrictVec matchM (b y) →
              (∀ u ∈ bdClass Z_mask matchM (restrictVec mask (a x)),
                ∀ w ∈ bdClass Z_mask matchM (restrictVec mask (a x)),
                hammingDistOn diffM u w ≤ L) →
              1 ≤ hammingDistOn diffM (a x) (b y) →
              ((bdLoopPos K_dom r (Nat.succ_pos _) (k + 1)
                (fun x' => bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (a x')))
                (fun y' => bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (b y')))).bind
                fun u => if u < k + 1 then .leaf (some (u + 1)) else .leaf none).eval x y =
              (if hammingDistOn diffM (a x) (b y) ≤ k + 1 then
                some (hammingDistOn diffM (a x) (b y)) else none) := by
            intro matchM diffM hm_imp hd_imp heq_m hdiam hpos_d
            rw [detEqVal_bind_eval]
            have heq_res : restrictVec matchM (restrictVec mask (a x)) =
                restrictVec matchM (restrictVec mask (b y)) := by
              rw [restrictVec_restrictVec_of_imp _ _ _ hm_imp,
                restrictVec_restrictVec_of_imp _ _ _ hm_imp, heq_m]
            let S := bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (a x))
            let T := bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (b y))
            have hsym : symDiffCard S T = hammingDistOn diffM (a x) (b y) := by
              rw [← hammingDistOn_restrict_of_imp mask diffM (a x) (b y) hd_imp]
              exact bdEncodedSupport_symDiffCard Z_mask matchM diffM _ _ ha_mem hb_mem hZ_le
                heq_res hdiam
            have hneST : (fun x' => bdEncodedSupport Z_mask matchM diffM K_dom
                  (restrictVec mask (a x'))) x ≠
                (fun y' => bdEncodedSupport Z_mask matchM diffM K_dom
                  (restrictVec mask (b y'))) y := by
              intro heqST
              have h0 := (symDiffCard_eq_zero_iff (bdEncodedSupport_pairwise _ _ _ _ _)
                (bdEncodedSupport_pairwise _ _ _ _ _)).mpr heqST
              change symDiffCard S T = 0 at h0
              rw [hsym] at h0
              omega
            have hloop := bdLoopPos_eval K_dom r (Nat.succ_pos _) x y (k + 1)
              (fun x' => bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (a x')))
              (fun y' => bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (b y')))
              (bdEncodedSupport_pairwise _ _ _ _ _) (bdEncodedSupport_pairwise _ _ _ _ _)
              ((bdEncodedSupport_length_le Z_mask matchM diffM _ ha_mem hdiam).trans hL_pow)
              ((bdEncodedSupport_length_le Z_mask matchM diffM _ hb_mem
                (by simpa only [bdClass, heq_res] using hdiam)).trans hL_pow)
              hneST
            change (if _ < k + 1 then DetEqValProtocol.leaf (some _) else
              DetEqValProtocol.leaf none).eval x y = _
            change if symDiffCard S T ≤ k + 1 then _ else _ at hloop
            rw [hsym] at hloop
            by_cases hle : hammingDistOn diffM (a x) (b y) ≤ k + 1
            · simp only [hle, ↓reduceIte] at hloop ⊢
              have hlt_n : hammingDistOn diffM (a x) (b y) - 1 < k + 1 := by omega
              rw [hloop]
              simp only [hlt_n, ↓reduceIte, DetEqValProtocol.eval]
              congr 1; omega
            · simp only [hle, ↓reduceIte] at hloop ⊢
              have hu_ge : ¬ ((bdLoopPos K_dom r (Nat.succ_pos _) (k + 1)
                  (fun x' => bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (a x')))
                  (fun y' => bdEncodedSupport Z_mask matchM diffM K_dom (restrictVec mask (b y')))).eval
                  x y < k + 1) := by omega
              simp [hu_ge, DetEqValProtocol.eval]
          split_ifs with heq0 heq1 heq2
          · have h0 : hammingDistOn mask (a x) (b y) = 0 :=
              (hammingDistOn_eq_zero_iff mask (a x) (b y)).mpr heq0
            simp [rhs, h0]
          · have hpos0 : 1 ≤ hammingDistOn mask (a x) (b y) := by
              by_contra h0; exact heq0 ((hammingDistOn_eq_zero_iff mask (a x) (b y)).mp (by omega))
            have h1_0 : hammingDistOn mask₁ (a x) (b y) = 0 :=
              (hammingDistOn_eq_zero_iff mask₁ (a x) (b y)).mpr heq1
            have hd_eq : hammingDistOn mask (a x) (b y) = hammingDistOn mask₂ (a x) (b y) := by
              dsimp only [mask₁, mask₂] at h1_0 ⊢; omega
            dsimp only [rhs]; rw [hd_eq]
            exact hbdBranch mask₁ mask₂ himp1 himp2 heq1 hdiamB (by omega)
          · have hpos0 : 1 ≤ hammingDistOn mask (a x) (b y) := by
              by_contra h0; exact heq0 ((hammingDistOn_eq_zero_iff mask (a x) (b y)).mp (by omega))
            have h2_0 : hammingDistOn mask₂ (a x) (b y) = 0 :=
              (hammingDistOn_eq_zero_iff mask₂ (a x) (b y)).mpr heq2
            have hd_eq : hammingDistOn mask (a x) (b y) = hammingDistOn mask₁ (a x) (b y) := by
              dsimp only [mask₁, mask₂] at h2_0 ⊢; omega
            dsimp only [rhs]; rw [hd_eq]
            exact hbdBranch mask₂ mask₁ himp2 himp1 heq2 hdiamA (by omega)
          · have h1_pos : 1 ≤ hammingDistOn mask₁ (a x) (b y) := by
              by_contra h0; exact heq1 ((hammingDistOn_eq_zero_iff mask₁ (a x) (b y)).mp (by omega))
            have h2_pos : 1 ≤ hammingDistOn mask₂ (a x) (b y) := by
              by_contra h0; exact heq2 ((hammingDistOn_eq_zero_iff mask₂ (a x) (b y)).mp (by omega))
            rw [detEqVal_bind_eval]
            have ih1 := ih k (Nat.lt_succ_self k) mask₁
            change _ = if hammingDistOn mask₁ (a x) (b y) ≤ k then
              some (hammingDistOn mask₁ (a x) (b y)) else none at ih1
            dsimp only [mask₁] at ih1 h1_pos
            dsimp only [mask₂] at h2_pos
            rw [ih1]
            by_cases h1le : hammingDistOn (fun i => mask i && A_p i) (a x) (b y) ≤ k
            · simp only [h1le, ↓reduceIte]
              rcases Nat.exists_eq_succ_of_ne_zero (by omega :
                  hammingDistOn (fun i => mask i && A_p i) (a x) (b y) ≠ 0) with ⟨t₁, ht1⟩
              rw [ht1]
              have h1chk : t₁ + 1 ≤ k := by omega
              simp only [h1chk, ↓reduceDIte, detEqVal_bind_eval]
              have ih2 := ih (k + 1 - (t₁ + 1)) (by omega) mask₂
              change _ = if hammingDistOn mask₂ (a x) (b y) ≤ k + 1 - (t₁ + 1) then
                some (hammingDistOn mask₂ (a x) (b y)) else none at ih2
              dsimp only [mask₂] at ih2
              rw [ih2]
              by_cases h2le : hammingDistOn (fun i => mask i && !(A_p i)) (a x) (b y) ≤
                  k + 1 - (t₁ + 1)
              · simp only [h2le, ↓reduceIte]
                rcases Nat.exists_eq_succ_of_ne_zero (by omega :
                    hammingDistOn (fun i => mask i && !(A_p i)) (a x) (b y) ≠ 0) with ⟨t₂, ht2⟩
                rw [ht2]
                have h2chk : t₂ + 1 ≤ k + 1 - (t₁ + 1) := by omega
                simp only [h2chk, ↓reduceIte, DetEqValProtocol.eval, rhs]
                have htot : hammingDistOn mask (a x) (b y) ≤ k + 1 := by omega
                simp [htot]; omega
              · simp only [h2le, ↓reduceIte, DetEqValProtocol.eval, rhs]
                have hgt : ¬ (hammingDistOn mask (a x) (b y) ≤ k + 1) := by omega
                simp [hgt]
            · simp only [h1le, ↓reduceIte, DetEqValProtocol.eval, rhs]
              have hgt : ¬ (hammingDistOn mask (a x) (b y) ≤ k + 1) := by omega
              simp [hgt]
        · simp only [hZ2, ↓reduceDIte, DetEqValProtocol.eval]
          have hcard1 : Z_mask.card ≤ 1 := by
            have : ¬ (2 ≤ Z_mask.card) := hZ2
            omega
          have heq_m : restrictVec mask (a x) = restrictVec mask (b y) :=
            Finset.card_le_one.mp hcard1 _ ha_mem _ hb_mem
          have h0 : hammingDistOn mask (a x) (b y) = 0 :=
            (hammingDistOn_eq_zero_iff mask (a x) (b y)).mpr heq_m
          simp [h0]

/-- **`FHHH '24 Proposition 4.1` (`D^{Eq}(Q) ≤ (BD(N) + 13) · k + 6 = O(k log log(|X| + |Y|))`):**
any `k`-Hamming Distance query `x, y ↦ decide (hammingDistFin (a x) (b y) ≤ k)` over finite domains
`X, Y` (regardless of ambient bitvector dimension `M : ℕ`) admits a deterministic Equality-oracle
protocol of depth at most `(fhhh24BDBound (|X| + |Y|) + 13) * k + 6`. -/
theorem fhhh24_prop4_1_submatrix_hdk_to_deq {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    (k : ℕ) (a : X → Fin M → Bool) (b : Y → Fin M → Bool) :
    HasDeqCost (fun x y => decide (hammingDistFin (a x) (b y) ≤ k))
      ((fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * k + 6) := by
  let N_sum := Fintype.card X + Fintype.card Y
  let BD := fhhh24BDBound N_sum
  let P := (tdProtocol a b k (fun _ => true)).bind fun o => .leaf o.isSome
  refine ⟨P.toDetEqProtocol, ?_, fun x y => ?_⟩
  · rw [detEqVal_toDetEqProtocol_depth]
    have hw := withinCost_bind (k := fun o : Option ℕ => .leaf o.isSome)
      (cost' := fun _ : Bool => (BD + 13) * k + 6)
      (fun o => by
        cases o with
        | none => simp [WithinCost, tdCap, BD, N_sum]
        | some t =>
            cases t with
            | zero => simp [WithinCost, tdCap]
            | succ t' =>
                dsimp only [WithinCost, tdCap]
                by_cases ht : t' + 1 ≤ k
                · simp only [ht, ↓reduceIte]
                  have h1 : (BD + 10) * (t' + 1) ≤ (BD + 13) * k :=
                    Nat.mul_le_mul (by omega) ht
                  exact (Nat.sub_le _ 6).trans (h1.trans (Nat.le_add_right _ 6))
                · simp only [ht, ↓reduceIte]
                  dsimp only [BD, N_sum]
                  exact le_rfl)
      (tdProtocol_withinCost a b k (fun _ => true))
    have hd := withinCost_depth_le (M := (BD + 13) * k + 6) (fun _ => le_rfl) P hw
    dsimp only [BD, N_sum] at hd
    simpa [Nat.zero_add] using hd
  · rw [detEqVal_toDetEqProtocol_eval]
    dsimp only [P]
    rw [detEqVal_bind_eval, tdProtocol_eval a b x y k (fun _ => true), hammingDistOn_univ]
    dsimp only [DetEqValProtocol.eval]
    split_ifs with hle <;> simp [hle]

/-- Sequential Boolean branching composition on `DetEqProtocol`. -/
def detEqBindBool {X Y : Type} :
    DetEqProtocol X Y → DetEqProtocol X Y → DetEqProtocol X Y → DetEqProtocol X Y
  | .leaf false, onFalse, _ => onFalse
  | .leaf true, _, onTrue => onTrue
  | .eqNode a b onNe onEq, onFalse, onTrue =>
      .eqNode a b (detEqBindBool onNe onFalse onTrue) (detEqBindBool onEq onFalse onTrue)

private theorem detEqBindBool_eval {X Y : Type}
    (p onFalse onTrue : DetEqProtocol X Y) (x : X) (y : Y) :
    (detEqBindBool p onFalse onTrue).eval x y =
      if p.eval x y then onTrue.eval x y else onFalse.eval x y := by
  induction p with
  | leaf b => cases b <;> rfl
  | eqNode a b onNe onEq ihNe ihEq =>
      dsimp only [detEqBindBool, DetEqProtocol.eval]
      rw [ihNe, ihEq]
      by_cases h : a x = b y <;> simp [h]

private theorem detEqBindBool_depth_le {X Y : Type}
    (p onFalse onTrue : DetEqProtocol X Y) :
    (detEqBindBool p onFalse onTrue).depth ≤ p.depth + max onFalse.depth onTrue.depth := by
  induction p with
  | leaf b =>
      cases b <;> dsimp only [detEqBindBool, DetEqProtocol.depth] <;> omega
  | eqNode _ _ _ _ ihNe ihEq =>
      dsimp only [detEqBindBool, DetEqProtocol.depth]
      omega

private noncomputable def hdkToEqProtocol {k : ℕ} {X Y : Type} [Fintype X] [Fintype Y] :
    DetHDkProtocol k X Y → DetEqProtocol X Y
  | .leaf out => .leaf out
  | .hdkNode a b onGt onLe =>
      let hq := fhhh24_prop4_1_submatrix_hdk_to_deq k a b
      detEqBindBool hq.choose (hdkToEqProtocol onGt) (hdkToEqProtocol onLe)

private theorem hdkToEqProtocol_eval {k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (π : DetHDkProtocol k X Y) (x : X) (y : Y) :
    (hdkToEqProtocol π).eval x y = π.eval x y := by
  induction π with
  | leaf out => rfl
  | hdkNode a b onGt onLe ihGt ihLe =>
      dsimp only [hdkToEqProtocol, DetHDkProtocol.eval]
      rw [detEqBindBool_eval]
      have hspec := (fhhh24_prop4_1_submatrix_hdk_to_deq k a b).choose_spec.2 x y
      rw [hspec]
      by_cases hle : hammingDistFin (a x) (b y) ≤ k
      · simp [hle, ihLe]
      · simp [hle, ihGt]

private theorem hdkToEqProtocol_depth_le {k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (π : DetHDkProtocol k X Y) :
    (hdkToEqProtocol π).depth ≤
      π.depth * ((fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * k + 6) := by
  let stepCost := (fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * k + 6
  induction π with
  | leaf _ => simp [hdkToEqProtocol, DetEqProtocol.depth, DetHDkProtocol.depth]
  | hdkNode a b onGt onLe ihGt ihLe =>
      dsimp only [hdkToEqProtocol, DetHDkProtocol.depth]
      have hq := (fhhh24_prop4_1_submatrix_hdk_to_deq k a b).choose_spec.1
      have hbind := detEqBindBool_depth_le
        (fhhh24_prop4_1_submatrix_hdk_to_deq k a b).choose
        (hdkToEqProtocol onGt) (hdkToEqProtocol onLe)
      have hmax : max (hdkToEqProtocol onGt).depth (hdkToEqProtocol onLe).depth ≤
          max onGt.depth onLe.depth * stepCost :=
        max_le (ihGt.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
          (ihLe.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
      have hstep : stepCost + max onGt.depth onLe.depth * stepCost =
          (max onGt.depth onLe.depth + 1) * stepCost := by ring
      calc DetEqProtocol.depth (detEqBindBool (fhhh24_prop4_1_submatrix_hdk_to_deq k a b).choose
              (hdkToEqProtocol onGt) (hdkToEqProtocol onLe))
          ≤ (fhhh24_prop4_1_submatrix_hdk_to_deq k a b).choose.depth +
              max (hdkToEqProtocol onGt).depth (hdkToEqProtocol onLe).depth := hbind
        _ ≤ stepCost + max onGt.depth onLe.depth * stepCost := Nat.add_le_add hq hmax
        _ = (max onGt.depth onLe.depth + 1) * stepCost := hstep

/-- **`GHR '25 Remark 15` (`D^{Eq}(f) ≤ D^{HD_k}(f) · ((BD(|X| + |Y|) + 13) · k + 6)`):**
every `DetHDkProtocol` of query depth `q` compiles to a `DetEqProtocol` of depth at most
`q · ((fhhh24BDBound (|X| + |Y|) + 13) · k + 6)`. -/
theorem remark15_detHDk_to_detEq {k q : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (h : HasHDkCost k f q) :
    HasDeqCost f (q * ((fhhh24BDBound (Fintype.card X + Fintype.card Y) + 13) * k + 6)) := by
  obtain ⟨π, hdep, hev⟩ := h
  refine ⟨hdkToEqProtocol π, ?_, fun x y => (hdkToEqProtocol_eval π x y).trans (hev x y)⟩
  exact (hdkToEqProtocol_depth_le π).trans (Nat.mul_le_mul_right _ hdep)

private theorem bd_rankOne_le (n : ℕ) :
    fhhh24BDBound (Fintype.card (Assignment (n * n)) + Fintype.card (Assignment (n * n))) + 13 ≤
      2 * Nat.clog 2 (n * n + 1) + 22 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [PNP.XORCommFourierSparsityCore.card_assignment]
    decide
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rw [PNP.XORCommFourierSparsityCore.card_assignment]
  set N_sum := 2 ^ (n * n) + 2 ^ (n * n)
  have hN_pow : N_sum ≤ 2 ^ (n * n + 1) := by
    dsimp only [N_sum]; rw [pow_succ]; omega
  have hclogN : Nat.clog 2 N_sum ≤ n * n + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hN_pow
  set L := 2 * Nat.clog 2 N_sum + 1
  have hL_le : L ≤ 4 * (n * n + 1) := by dsimp only [L]; omega
  have hc_nn := Nat.le_pow_clog (by decide : 1 < 2) (n * n + 1)
  have hL_pow : L ≤ 2 ^ (Nat.clog 2 (n * n + 1) + 2) := calc L ≤ 4 * (n * n + 1) := hL_le
    _ ≤ 4 * 2 ^ Nat.clog 2 (n * n + 1) := Nat.mul_le_mul_left 4 hc_nn
    _ = 2 ^ (Nat.clog 2 (n * n + 1) + 2) := by rw [pow_add]; ring
  have hclogL : Nat.clog 2 L ≤ Nat.clog 2 (n * n + 1) + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hL_pow
  have hnn_pow : n * n + 1 ≤ 2 ^ (n * n + 1) := by
    induction n * n with | zero => decide | succ _ ih => rw [pow_succ]; omega
  have hK_pow : N_sum * L + 1 ≤ 2 ^ (4 * (n * n + 1)) := by
    have hL2 : L ≤ 2 ^ (n * n + 3) := calc L ≤ 4 * (n * n + 1) := hL_le
      _ ≤ 4 * 2 ^ (n * n + 1) := Nat.mul_le_mul_left 4 hnn_pow
      _ = 2 ^ (n * n + 3) := by rw [pow_add]; ring
    have hprod : N_sum * L ≤ 2 ^ (2 * (n * n) + 4) := calc N_sum * L
        ≤ 2 ^ (n * n + 1) * 2 ^ (n * n + 3) := Nat.mul_le_mul hN_pow hL2
      _ = 2 ^ (2 * (n * n) + 4) := by rw [← pow_add]; congr 1; ring
    have hge1 : 2 ^ (2 * (n * n) + 4) + 1 ≤ 2 ^ (2 * (n * n) + 5) := by
      have : 1 ≤ 2 ^ (2 * (n * n) + 4) := Nat.one_le_two_pow
      rw [show 2 * (n * n) + 5 = (2 * (n * n) + 4) + 1 by omega, pow_succ 2 (2 * (n * n) + 4)]; omega
    calc N_sum * L + 1 ≤ 2 ^ (2 * (n * n) + 4) + 1 := Nat.add_le_add_right hprod 1
      _ ≤ 2 ^ (2 * (n * n) + 5) := hge1
      _ ≤ 2 ^ (4 * (n * n + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hclogK := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hK_pow
  have hclog2K : Nat.clog 2 (Nat.clog 2 (N_sum * L + 1)) ≤ Nat.clog 2 (n * n + 1) + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr <| calc Nat.clog 2 (N_sum * L + 1)
        ≤ 4 * (n * n + 1) := hclogK
      _ ≤ 4 * 2 ^ Nat.clog 2 (n * n + 1) := Nat.mul_le_mul_left 4 hc_nn
      _ = 2 ^ (Nat.clog 2 (n * n + 1) + 2) := by rw [pow_add]; ring
  dsimp only [fhhh24BDBound]
  change Nat.clog 2 L + Nat.clog 2 (Nat.clog 2 (N_sum * L + 1)) + 5 + 13 ≤
    2 * Nat.clog 2 (n * n + 1) + 22
  linarith [hclogL, hclog2K]

/-- **`GHR '25 Corollary 5` (`D^{HD_k}(RankOne_n) = Ω(n / (k log n))`):**
for all `k` and `n ≥ 70`, every `DetHDkProtocol k` computing `rankOneComm n` of depth `q` satisfies
`2 ^ (n / 200) < 2 ^ (3 * (q * ((2 * Nat.clog 2 (n * n + 1) + 22) * k + 6))) * (2 * (n * n) + 2)`. -/
theorem cor5_rankOne_hdk_lower {k n q : ℕ} (hn : 70 ≤ n)
    (hq : HasHDkCost k (rankOneComm n) q) :
    2 ^ (n / 200) < 2 ^ (3 * (q * ((2 * Nat.clog 2 (n * n + 1) + 22) * k + 6))) * (2 * (n * n) + 2) := by
  have hnd : HasNDeqTotalCost (rankOneComm n) (q * ((2 * Nat.clog 2 (n * n + 1) + 22) * k + 6)) := by
    refine ⟨0, q * ((fhhh24BDBound (Fintype.card (Assignment (n * n)) +
      Fintype.card (Assignment (n * n))) + 13) * k + 6), ?_,
      PNP.GHR25RankOneEqualityCore.hasDeqCost_to_hasNDeqCost (remark15_detHDk_to_detEq hq)⟩
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_left q (Nat.add_le_add_right (Nat.mul_le_mul_right k (bd_rankOne_le n)) 6)
  exact thm12_ndeq_rankOne_linear_lb hn hnd

/-- **`GHR '25 Corollary 5` (`BPP₀^{cc} ⊈ P^{HD_k}` for every fixed `k : ℕ`):**
`rankOneFamily` separates `coRP₀^{cc} ⊆ BPP₀^{cc}` from `P^{HD_k}` (`InPHDkcc k`). -/
theorem cor5_rankOne_not_in_PHDkcc (k : ℕ) :
    InCoRP0cc rankOneFamily ∧ InBPP0cc rankOneFamily ∧ ¬ InPHDkcc k rankOneFamily ∧
    ∃ F : CommFamily, InBPP0cc F ∧ ¬ InPHDkcc k F := by
  have hnot : ¬ InPHDkcc k rankOneFamily := by
    rintro ⟨cost, ⟨C, d, hpoly⟩, hdk⟩
    obtain ⟨n, hn70, hn_le⟩ := exists_two_pow_gt_npeq_rhs (C * (26 * k + 6)) (d + 1)
    have hlb := cor5_rankOne_hdk_lower hn70 (hdk n)
    have hclog_le : Nat.clog 2 (n * n + 1) ≤ Nat.log 2 (n * n + 2) + 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr <| by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n * n + 2); omega
    have hstep : (2 * Nat.clog 2 (n * n + 1) + 22) * k + 6 ≤
        (26 * k + 6) * (Nat.log 2 (n * n + 2) + 1) := by
      have hlog_pos : 1 ≤ Nat.log 2 (n * n + 2) + 1 := by omega
      have h24 : 2 * Nat.clog 2 (n * n + 1) + 22 ≤ 26 * (Nat.log 2 (n * n + 2) + 1) := by nlinarith
      calc (2 * Nat.clog 2 (n * n + 1) + 22) * k + 6
          ≤ 26 * (Nat.log 2 (n * n + 2) + 1) * k + 6 * (Nat.log 2 (n * n + 2) + 1) := by nlinarith
        _ = (26 * k + 6) * (Nat.log 2 (n * n + 2) + 1) := by ring
    have hp : cost n ≤ C * (Nat.log 2 (n * n + 2) + 1) ^ d := hpoly n
    have htot : cost n * ((2 * Nat.clog 2 (n * n + 1) + 22) * k + 6) ≤
        C * (26 * k + 6) * (Nat.log 2 (n * n + 2) + 1) ^ (d + 1) := by
      calc cost n * ((2 * Nat.clog 2 (n * n + 1) + 22) * k + 6)
          ≤ (C * (Nat.log 2 (n * n + 2) + 1) ^ d) * ((26 * k + 6) * (Nat.log 2 (n * n + 2) + 1)) :=
            Nat.mul_le_mul hp hstep
        _ = C * (26 * k + 6) * (Nat.log 2 (n * n + 2) + 1) ^ (d + 1) := by rw [pow_succ]; ring
    have hpow := Nat.mul_le_mul_right (2 * (n * n) + 2)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_left 3 htot))
    omega
  exact ⟨rankOneFamily_in_coRP0cc, rankOneFamily_in_BPP0cc, hnot, rankOneFamily, rankOneFamily_in_BPP0cc, hnot⟩

end PNP.GHR25BlockyCoverNDEqAndHDkTheorem
